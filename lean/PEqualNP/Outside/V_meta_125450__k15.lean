import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125450__k15_aux
open Bool renaming rec → AA, or_true → CA, and_true → CH
open Nat renaming beq → AD, land → AE, lor → AF, rec → AG, sub → AI, succ → AJ, xor → AK, ble → AQ, testBit_mod_two_pow → AX, testBit_div_two_pow → AY, zero_lt_succ → BF, succ_lt_succ → BG, xor_assoc → BL, testBit_shiftRight → BO, and_zero → BX, xor_self → BY, le_succ_of_le → CC, add → CF
open List renaming append_nil → AH, length_append → AL, contains_cons → AM, rec → AN, length_reverse → AO, toFinset_cons → AP, eq_nil_of_length_eq_zero → AR, map_append → AU, range → AV, reverse_nil → AZ, contains_reverse → BB, contains_append → BD, getD_cons_zero → BH, getD_cons_succ → BI, filter_sublist → BK, append_of_mem → BM, length → BN, getElem?_eq_none → BP, mem_flatMap → BQ, map_reverse → BR, filter_cons → BS, perm_middle → BT, mem_append_left → BU, mem_map_of_mem → BW, map_nil → BZ, getElem?_map → CD, contains_nil → CE, any_eq_false → CG
open Finset renaming insert_eq_of_mem → AS, disjoint_empty_right → AT, union_subset_union_right → AW, mem_image_of_mem → BA, filter_insert → BC, mem_union → BE, empty_subset → BJ, insert_erase → BV, insert_comm → CB
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma ar(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma au{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma aw(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ax(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ay{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma az{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma bc{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bj{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bk{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bl(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bm(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma br(b:Bool):(b||false)=b:=Bool.or_false b
lemma bs(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma ca{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma cb{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma cc{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cd{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma ce{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cf{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma cg{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma ch{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma ci{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma cj{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ck{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cl(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cm{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cn(x:ℕ):x&&&x=x:=Nat.and_self x
lemma co(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cp(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cq(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cr{α:Type*}(l:List α):[]++l=l:=rfl
lemma cs{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma ct{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma cu(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cv(x:ℕ):0|||x=x:=Nat.zero_or x
lemma cw{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cx{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cy{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cz{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma da{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma db{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma dc{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma dd{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma de{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma df{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dg{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma dh{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma di(b:Bool):(b&&b)=b:=Bool.and_self b
lemma dj{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (xor beq ble sub add succ)
open Nat renaming lor->oQ, land->aQ, shiftRight->rQ
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def i0:ℕ->ad α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>i0 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i0 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,i0 k (insert z av))
def i9:ℕ->ad α->ad α->Prop
 | 0,d,av=>av ⊆ d
 | u+1,d,av=>i9 u d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,i9 u (insert z d) av) \/
   (∃ a ∈ d,∃ z ∈ uop a,i9 u (insert z d) av)
def Mf (A:ad α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def s5 (s:ad α) (z:α) (s':ad α):Prop :=
 ∃ A d:ad α,Mf bop uop A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def g6:W α->ad α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',s5 bop uop s z s'/\g6 zs s'
variable {bop uop goal}
lemma La {k n:ℕ} {av:ad α} (h:i0 bop uop goal k av) (d:k <= n) :
  i0 bop uop goal n av:=by
 induction d with
 | refl=>exact h
 | step _ ih=>exact inl ih
lemma V4 {k:ℕ} {av1 av2:ad α} (h:i0 bop uop goal k av1) (d:av1 ⊆ av2) :
  i0 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,f,z,hz,ih tail (cg z d)⟩)
  . exact inr (inr ⟨a,d ha,z,hz,ih tail (cg z d)⟩)
lemma Cj {u:ℕ} {d av1 av2:ad α}
  (h:i9 bop uop u d av1) (f:av2 ⊆ av1):i9 bop uop u d av2:=by
 induction u generalizing d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Ko {u m:ℕ} {d av:ad α}
  (hr:i9 bop uop u d av) (hb:i0 bop uop goal m av) :
  i0 bop uop goal (u+m) d:=by
 induction u generalizing d with
 | zero=>simpa using V4 hb hr
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Jk {u:ℕ} {d av:ad α} (h:i9 bop uop u d av) :
 i9 bop uop (u+1) d av:=inl h
lemma Js {u:ℕ} {d av:ad α} (h:i9 bop uop u d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (g:a≠b) (hz:z ∈ bop a b) :
  i9 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,g,z,hz,cg z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Jt {u:ℕ} {d av:ad α} (h:i9 bop uop u d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  i9 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inr ⟨a,h ha,z,hz,cg z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Wh {u:ℕ} {g s s':ad α} {z:α}
  (hr:i9 bop uop u g s) (hs:s5 bop uop s z s') :
  i9 bop uop (u+1) g s':=by
 rcases hs with ⟨A,f,h,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cs;rcases h with ⟨a,b,i,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);exact Cj (Js hr ha hb i hz) (cg z e)
 . have ha:a ∈ s:=d ▸ bx _ (by simp);exact Cj (Jt hr ha hz) (cg z e)
lemma Kd {k:ℕ} {av:ad α} (h:i0 bop uop goal k av) :
  ∃ zs:W α,zs.length <= k/\∃ s ⊆ av,g6 bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with m | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,j⟩:=ih m;exact ⟨zs,CC f,s,hs,j⟩
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CC f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cx.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a,b},d,inl ⟨a,b,n,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BV i] using j
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CC f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cx.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a},d,inr ⟨a,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BV i] using j
lemma Vl {zs:W α} {s:ad α} (h:g6 bop uop goal zs s) :
  i0 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw[h];exact dg goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,f,i,_,d,rfl⟩,g⟩;have hb:=ih g;have e:insert z f ⊆ insert z s:=cg z (d ▸ cs);rcases i with ⟨a,b,j,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),j,z,hz,V4 hb e⟩)
  . exact inr (inr ⟨a,d ▸ bx _ (by simp),z,hz,V4 hb e⟩)
lemma t9 {zs:W α} {s:ad α} (h:g6 bop uop goal zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,i,e,rfl,rfl⟩,g⟩;have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=ch A d;rcases i with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=cw a {b};simp only[cf] at h1;simp only[bg];omega
  . simp only[cf,bg] at hu ⊢;omega
lemma Ve (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (d:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:W α} {s:ad α} (h:g6 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,g,_,rfl,rfl⟩,f⟩;obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
  . rcases g with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨a,bx _ (by simp),d a w hz hD⟩
  . exact ⟨w,bw _ hw,hD⟩
lemma Cs (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:g6 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,j,g,rfl,rfl⟩,f⟩;have e:z ∉ d:=fun hm=>g (bw _ hm);have ht:=t9 f;rw[bv e] at ht;have hu:=ch A d;rcases j with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=cw a {b};simp only[cf] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv e];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih f hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . simp only[cf,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def Dk (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop :=
 ∃ A d:ad ℕ,Mf bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ d/\s'=insert z d
def q1:ℕ->W ℕ->ad ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',Dk bop uop ls s z s'/\q1 z zs s'
variable {bop uop goal}
lemma A9 {ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:q1 bop uop goal ls zs s) :
  g6 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,f,_,hz,hs,hs'⟩,e⟩;exact ⟨s',⟨A,d,f,hz,hs,hs'⟩,ih e⟩
lemma Wx {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:s5 bop uop s0 z1 s1) (h2:s5 bop uop s1 z2 s2)
  (t:¬ Dk bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0,s5 bop uop s' z1 s2) \/
  (z2 < z1/\∃ sm,s5 bop uop s0 z2 sm/\s5 bop uop sm z1 s2):=by
 rcases h1 with ⟨A1,r1,r,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,q,g,hs1',s⟩;have v:z1≠z2:=fun he=>g (hs1 ▸ he ▸ ci _ _)
 have m:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  t ⟨A2,r2,q,hc,g,hs1',s⟩
 have f:z1 ∉ A2:=fun hm=>m (inr (inl hm))
 have w:z2 < z1:=by
  have hle:z2 <= z1:=db (fun h=>m (inr (inr h)));omega
 have o:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ ci _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have p:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BV o).symm;have l:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have u:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[l,f,p]
  . simpa[bh,hx] using u
 by_cases k:z2 ∈ s0
 . left;have j:z2 ∉ r1:=fun hm=>g (hs1 ▸ cy hm);have n:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ k)).resolve_right j;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,r,?_,?_,?_⟩
   . rw[hs0,d];exact AW cs
   . intro hm;exact i (hs0 ▸ (AW (d ▸ cs)) hm)
   . ext x;simp only[BE,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl n
       . exact inr h
   . rw[s,e,CB]
 . right
   refine ⟨w,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,q,k,?_,rfl⟩,
    ⟨A1,insert z2 Q,r,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[BE];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact v he
     . exact i (hs0 ▸ (AW (d ▸ cs)) hm')
   . rw[Finset.union_insert]
   . rw[s,e,CB]
def K4:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\K4 xs ys)
 | _,_=>False
lemma Vd (d:W ℕ) {xs ys:W ℕ} (h:K4 xs ys) :
  K4 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Xd:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ K4 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AR e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AR h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,Nat.succ.inj h,k⟩
   . exact f yt (Nat.succ.inj h) k hlex'
def l6 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):W ℕ->ad ℕ->ad ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,s5 bop uop s0 z sm/\l6 bop uop zs sm s
lemma Vz {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:l6 bop uop p s0 s1) (h2:l6 bop uop q s1 s2) :
  l6 bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Wz {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:l6 bop uop p s0 s1) (h2:s5 bop uop s1 z s2) :
  l6 bop uop (p++[z]) s0 s2 :=
 Vz h1 ⟨s2,h2,rfl⟩
lemma Uw {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:l6 bop uop p s0 s1) (h2:g6 bop uop goal q s1) :
  g6 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Vu {p:W ℕ} {d s0 s:ad ℕ}
  (e:s0 ⊆ d) (h:l6 bop uop p s0 s) :
  i9 bop uop p.length d s:=by
 have h0:i9 bop uop 0 d s0:=e
 have go:∀ (p:W ℕ) (u:ℕ) (s1 s2:ad ℕ),
   i9 bop uop u d s1->l6 bop uop p s1 s2->i9 bop uop (u+p.length) d s2:=by
  intro p;induction p with
  | nil=>intro u s1 s2 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm,i,g⟩;have hr':=Wh hr i;have f:=ih (u+1) sm s2 hr' g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f
 simpa using go p 0 s0 s h0 h
lemma Vy {t:ℕ} {z s0:ad ℕ} {e:W ℕ} (hs0:s0 ⊆ z)
  (v:∀ zs,zs.length < t->∀ s ⊆ z,¬ g6 bop uop goal zs s)
  (r:∀ ys,ys.length=t->(∃ s' ⊆ z,g6 bop uop goal ys s')->¬ K4 ys e) :
  ∀ (j:W ℕ) (h:W ℕ) (s:ad ℕ),
   h++j=e ->
   e.length=t ->
   l6 bop uop h s0 s ->
   g6 bop uop goal j s ->
   q1 bop uop goal (h.getLastD 0) j s:=by
 intro j;induction j with
 | nil=>intro h s _ _ _ zg;exact zg
 | cons z2 j ih =>
  intro h s g o l zg;rcases zg with ⟨f,w,k⟩
  have zk:Dk bop uop (h.getLastD 0) s z2 f:=by
   cases zc:h.reverse with
   | nil =>
    have hp:h=[]:=List.reverse_eq_nil_iff.mp zc;subst hp;rcases w with ⟨A,zo,zv,hz,hs,hs'⟩;exact ⟨A,zo,zv,inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:h=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse zc;simpa using this
    have zm:h.getLastD 0=z1:=by rw[hp];simp
    rw[zm];by_contra zr
    have za:∃ d,l6 bop uop prev_rev.reverse s0 d/\s5 bop uop d z1 s:=by
     rw[hp] at l
     have go:∀ L i,l6 bop uop (L++[z1]) i s ->
       ∃ d,l6 bop uop L i d/\s5 bop uop d z1 s:=by
      intro L;induction L with
      | nil =>
       intro i hr;simp only[cr] at hr;unfold l6 at hr;rcases hr with ⟨sm,hs1,zp⟩;unfold l6 at zp;subst zp;exact ⟨i,rfl,hs1⟩
      | cons u us ihp =>
       intro i hr;change ∃ sm,s5 bop uop i u sm/\l6 bop uop (us++[z1]) sm s at hr;rcases hr with ⟨sm,zu,ze⟩;obtain ⟨d,zf,x⟩:=ihp sm ze;exact ⟨d,⟨sm,zu,zf⟩,x⟩
     exact go prev_rev.reverse s0 l
    obtain ⟨d,n,x⟩:=za;rcases Wx x w zr with ⟨s',hs'sub,q⟩ | ⟨zw,sm,zi,zh⟩
    . have zj:i9 bop uop prev_rev.reverse.length z s' :=
       Cj (Vu hs0 n) hs'sub
      have p:g6 bop uop goal (z1::j) s':=⟨f,q,k⟩
      have zn:i0 bop uop goal (1+j.length) s':=by
       simpa[Nat.add_comm] using Vl p
      have zb:i0 bop uop goal (prev_rev.reverse.length+(1+j.length)) z :=
       Ko zj zn
      obtain ⟨zs',hzs'_le,s_w,zq,zd⟩:=Kd zb
      have zl:zs'.length < t:=by
       rw[<- g,hp] at o;simp only[AL,bg,List.length_nil] at o;omega
      exact v zs' zl s_w zq zd
    . let ys:=prev_rev.reverse++(z2::z1::j)
      have z0:g6 bop uop goal ys s0 :=
       Uw n ⟨sm,zi,⟨f,zh,k⟩⟩
      have y:ys.length=t:=by
       rw[<- g,hp] at o;simp only[ys,AL,bg,List.length_nil] at o ⊢;omega
      have zt:K4 ys e:=by
       have zx:e=prev_rev.reverse++(z1::z2::j):=by rw[<- g,hp];simp
       rw[zx];exact Vd prev_rev.reverse (inl zw)
      exact r ys y ⟨s0,hs0,z0⟩ zt
  have hreach':l6 bop uop (h++[z2]) s0 f:=Wz l w;have heq':(h++[z2])++j=e:=by simpa[bd] using g
  have hlast':(h++[z2]).getLastD 0=z2:=by simp
  have m:=ih (h++[z2]) f heq' o hreach' k;rw[hlast'] at m;exact ⟨f,zk,m⟩
lemma Xe {k:ℕ} {g:ad ℕ} (h:i0 bop uop goal k g) :
  ∃ zs:W ℕ,zs.length <= k/\∃ s ⊆ g,q1 bop uop goal 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Kd h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,g6 bop uop goal zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t <= k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,g6 bop uop goal zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ g6 bop uop goal zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Xd t (fun xs=>∃ s ⊆ g,g6 bop uop goal xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Vy hs e f zs [] s rfl d rfl n;simpa using p
end Por
section Lists
lemma I9 {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,List.all_append,h1,h2];rfl
lemma j9 {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
lemma N {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aI {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(bc.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma U9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=cb hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Lr {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[bc] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=BM hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=BM ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma f6 (a b:ℕ):AE a b=a&&&b:=rfl
lemma d5 (a b:ℕ):AF a b=a|||b:=rfl
lemma s8 (a b:ℕ):AK a b=a^^^b:=rfl
lemma k5 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def a8 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma X3 (x l:ℕ):a8 x l=(x/64^l) % 64:=by
 unfold a8;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma m6 (x:ℕ):a8 x 0=x % 64:=by rw[X3];simp
lemma m5 (x l:ℕ):a8 x (l+1)=a8 (x/64) l:=by
 rw[X3,X3,Nat.div_div_eq_div_mul,co,cp]
lemma u0 (x y l:ℕ):a8 (x&&&y) l=a8 x l&&&a8 y l:=by
 unfold a8;apply au;intro r;simp only[ap,BO]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma n3 (x y l:ℕ):a8 (x|||y) l=a8 x l|||a8 y l:=by
 unfold a8;apply au;intro r;simp only[ap,ar,BO]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Cm:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 x l+a8 y l < 64) ->
  x+y < 64^L/\∀ l < L,a8 (x+y) l=a8 x l+a8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cm (by simpa[co,cp] using hx);have hy':y/64 < 64^L:=cm (by simpa[co,cp] using hy);have h0:x % 64+y % 64 < 64:=by simpa[m6] using d 0 (BF L)
  have e:∀ l < L,a8 (x/64) l+a8 (y/64) l < 64:=fun l hl=>by
   simpa[m5] using d (l+1) (BG hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[co,cp]
    omega
  . cases l with
    | zero=>rw[m6,m6,m6,g]
    | succ l=>rw[m5,m5,m5,h];exact f l (df hl)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 y l <= a8 x l) ->
  x - y < 64^L/\∀ l < L,a8 (x - y) l=a8 x l - a8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cm (by simpa[co,cp] using hx);have hy':y/64 < 64^L:=cm (by simpa[co,cp] using hy);have h0:y % 64 <= x % 64:=by simpa[m6] using g 0 (BF L)
  have d:∀ l < L,a8 (y/64) l <= a8 (x/64) l:=fun l hl=>by
   simpa[m5] using g (l+1) (BG hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64 <= x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a8 b l <= a8 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cm (by simpa[co,cp] using ha);have hb':b/64 < 64^k:=cm (by simpa[co,cp] using hb);have hhd:b % 64 <= a % 64:=by simpa[m6] using h 0 (BF k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[m5] using h (l+1) (BG hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[m6,m6,m6,f]
  | succ l=>rw[m5,m5,m5,i];exact e l (df hl)
def f1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f1 L
def i7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*i7 K rest
lemma D8:∀ (L x:ℕ),x < 64^L ->
  (x&&&f1 L=f1 L<->∀ l < L,32 <= a8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f1]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cm (by simpa[co,cp] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply au;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AX,AX]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ap,h]
       . simp[hr]
     . apply au;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AY,AY,<- ap,h]
   . rintro ⟨hlo,hhi⟩;apply au;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ap,d,AX,AX] at h1;simp only[hr,decide_true,ak] at h1;rw[ap];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ap,d,AY,AY] at h1;rw[hr',ap];exact h1
  rw[e];unfold f1;have hm:(32+64*f1 L) % 64=32:=by omega
  have hd:(32+64*f1 L)/64=f1 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[m6];exact h0
    | succ l=>rw[m5];exact i l (df hl)
  . intro h;exact ⟨by simpa[m6] using h 0 (BF L),
     fun l hl=>by simpa[m5] using h (l+1) (BG hl)⟩
lemma Jj (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K <= 30) (h:∀ p ∈ d,1 <= p.2/\p.2 <= 19+K) :
  i7 K d < 64^d.length /\
  ∀ l < d.length,a8 (i7 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[i7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (cj _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold i7;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];omega
  . cases l with
    | zero=>rw[m6];simp only[BH];omega
    | succ l =>
     rw[m5];have g:((32+K - p.2)+64*i7 K e)/64=i7 K e:=by omega
     rw[g];simpa[BI] using f l (df hl)
lemma q8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Eg {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma X4 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Xl {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Wd {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Wr {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Xm {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Yb {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma o6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def k9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*k9 n
lemma Jx (L:ℕ):k9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold k9;rw[co,cp];omega
lemma U8 (L l:ℕ) (hl:l < L):a8 (k9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold k9
  cases l with
  | zero=>rw[m6];omega
  | succ l =>
   rw[m5];have d:(1+64*k9 L)/64=k9 L:=by omega
   rw[d];exact ih l (df hl)
lemma Uv (L:ℕ):f1 L=32*k9 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f1 k9;rw[ih];omega
lemma Wj (L:ℕ):Nat.shiftRight (f1 L) 5=k9 L:=by
 change (f1 L)>>>5=k9 L;rw[Nat.shiftRight_eq_div_pow,Uv];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma W7 (x y l:ℕ):a8 (x^^^y) l=a8 x l^^^a8 y l:=by
 unfold a8;apply au;intro r;simp only[ap,ax,BO]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Kn {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Jp:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 x l=a8 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cm (by simpa[co,cp] using hx);have hy':y/64 < 64^L:=cm (by simpa[co,cp] using hy);have h0:x % 64=y % 64:=by simpa[m6] using d 0 (BF L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[m5] using d (l+1) (BG hl))
  omega
lemma Yc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases de.mp h1 with rfl | rfl <;>
 rcases de.mp h2 with rfl | rfl <;>
 rcases de.mp h3 with rfl | rfl <;>
 rcases de.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zk {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases de.mp h1 with rfl | rfl <;>
 rcases de.mp h2 with rfl | rfl <;>
 rcases de.mp h3 with rfl | rfl <;>
 rcases de.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V2 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cm (by simpa[co,cp] using hx);have hy':y/2 < 2^k:=cm (by simpa[co,cp] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply au;intro r;simp only[Nat.testBit_div_two,ar]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply au;intro r;simp only[Nat.testBit_div_two,ap,ax,ar]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,ar,ap,ax,ar]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma H8 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,ap]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V2 (a&&&b) a
lemma Cp (a b:ℕ):a&&&b <= b:=by
 rw[bo];exact H8 b a
end BitPacked
section MaskOps
def c9 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def e6 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Lf (M a b:ℕ):c9 M a b=c9 M b a:=by
 simp[c9,bo,bm,Finset.pair_comm]
lemma n8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply au;intro r;simp only[ap]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma o8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply au;intro r;simp only[ap,ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma O6 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply au;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ap,ax] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma B4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply au;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ap,ar] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Jl {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:g7 M' av (a&&&M')) (hb:g7 M' av (b&&&M'))
  (hz:z ∈ c9 M a b) :
  g7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c9 M' a' b'):=by
 simp only[c9,bj,bh,bk] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[n8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,n8];simpa[cn] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cn];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cn];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bj.mpr ⟨by simp,h0,h1⟩⟩
     . rw[o8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,cv];exact hb
       . rw[ha1,bm,B4 (by rw[bn,cn])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cu];exact inr (inr e)
         . rw[hb1,B4 (by rw[bn,cn])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bj.mpr ⟨by simp,h0,h1⟩⟩
lemma Jm {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:g7 M' av (a&&&M')) (hz:z ∈ e6 M a) :
  g7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e6 M' a'):=by
 simp only[e6,bj,bk] at hz;rcases hz with ⟨rfl,_⟩;rw[O6 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bj.mpr ⟨dg _,h0,h1⟩⟩
def d8 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma r6 (M' w:ℕ):d8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d8;simp
lemma Ux {M M' f:ℕ} (z1:M'&&&M=M')
  (zc:f&&&M'≠0) (zb:f&&&M'≠M') :
  ∀ (zs:W ℕ) (s:ad ℕ) (av:ad ℕ),
   g6 (c9 M) (e6 M) f zs s ->
   (∀ w ∈ s,g7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d8 M' w=true)).card <= zs.length /\
    i0 (c9 M') (e6 M') (f&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av y n;change s={f} at y;subst y
  have zf:d8 M' f=false:=by
   cases h:d8 M' f
   . rfl
   . rcases (r6 M' f).mp h with h0 | h1
     . exact absurd h0 zc
     . exact absurd h1 zb
  have zg:({f}:ad ℕ).filter (fun w=>d8 M' w=true)=∅:=by
   ext x;simp only[bj,bk,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dg _) with h0 | h1 | hm
  . exact absurd h0 zc
  . exact absurd h1 zb
  . exact hm
 | cons z zs ih =>
  intro s av y n;rcases y with ⟨s',⟨A,d,ze,zd,hs,rfl⟩,u⟩;have z2:z ∉ d:=fun hm=>zd (hs ▸ bw _ hm)
  have e:∀ w ∈ d,g7 M' av (w&&&M'):=fun w hw =>
   n w (hs ▸ bw _ hw)
  rcases ze with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have q:a ∈ s:=hs ▸ bx _ (by simp);have z0:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z0
    have g:(s.filter (fun w=>d8 M' w=true)).card <=
      (d.filter (fun w=>d8 M' w=true)).card +
      (if d8 M' a=true then 1 else 0)+(if d8 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=ch (({a,b}:ad ℕ).filter (fun w=>d8 M' w=true))
      (d.filter (fun w=>d8 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>d8 M' w=true)).card <=
       (if d8 M' a=true then 1 else 0)+(if d8 M' b=true then 1 else 0):=by
      rw[BC,Finset.filter_singleton];split_ifs
      . exact le_trans (cw _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>d8 M' w=true)).card =
      (d.filter (fun w=>d8 M' w=true)).card+(if d8 M' z=true then 1 else 0):=by
     rw[BC];split_ifs with hf
     . rw[bv (fun hm=>z2 (bj.mp hm).1)]
     . simp
    have r:d8 M' a=true->d8 M' b=true->d8 M' z=true:=by
     intro j l;rw[r6] at j l ⊢;simp only[c9,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
     . rw[n8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[o8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:d8 M' a=true\/d8 M' b=true\/d8 M' z=true
    . have i:g7 M' av (z&&&M'):=by
       rcases t with j | l | v
       . rcases (r6 M' a).mp j with h0 | h1
         . simp only[c9,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[n8,h0];left;simp
           . rw[o8,h0,cv];exact p
         . simp only[c9,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[n8,h1,bo,bn,cn];exact p
           . rw[o8,h1,bm,B4 (by rw[bn,cn])];right;left;rfl
       . rcases (r6 M' b).mp l with h0 | h1
         . simp only[c9,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[n8,h0];left;simp
           . rw[o8,h0,cu];exact k
         . simp only[c9,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[n8,h1,bn,cn];exact k
           . rw[o8,h1,B4 (by rw[bn,cn])];right;left;rfl
       . rcases (r6 M' z).mp v with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,g7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:d8 M' a<;>cases l:d8 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have v:=r j l;simp only[j,l,v,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,v⟩:=t;have hfa':d8 M' a=false:=dj.mpr j;have hfb':d8 M' b=false:=dj.mpr l;have hfz':d8 M' z=false:=dj.mpr v;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Jl av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,g7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,g7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (ci _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cy hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have za:z=M^^^a:=(bk.mp (bj.mp hz).1)
    have o:d8 M' z=d8 M' a:=by
     rw[za,Bool.eq_iff_iff,r6,r6,O6 z1];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BL] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BL] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>d8 M' w=true)).card <=
      (d.filter (fun w=>d8 M' w=true)).card+(if d8 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=ch (if d8 M' a=true then {a} else ∅)
      (d.filter (fun w=>d8 M' w=true))
     split_ifs at hu ⊢<;>simp only[cf,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>d8 M' w=true)).card =
      (d.filter (fun w=>d8 M' w=true)).card+(if d8 M' a=true then 1 else 0):=by
     rw[BC,o];split_ifs with hf
     . rw[bv (fun hm=>z2 (bj.mp hm).1)]
     . simp
    by_cases j:d8 M' a=true
    . have i:g7 M' av (z&&&M'):=by
       rcases (r6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,g7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hb'⟩
    . rcases Jm z1 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,g7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hb'⟩
      . have hinv':∀ w ∈ insert z d,g7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (ci _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cy hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def A3:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*A3 l
lemma Dl (l:W ac) (i:ℕ):(A3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[A3]
 | cons b l ih =>
  cases i with
  | zero=>simp only[A3,Nat.testBit_zero,BH];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BI,<- ih i];congr 1;simp only[A3];cases b
   . simp
   . simp;omega
def q5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=A3 (d.map fun pq=>w.testBit pq.1)
def q4 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=A3 (d.map fun pq=>w.testBit pq.2)
lemma Kl {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cz,CD]
 by_cases h:r < l.length
 . simp[h]
 . simp[h]
lemma n9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q5 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[q5,Dl,Kl]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q4 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[q4,Dl,Kl]
lemma aX (d:W (ℕ×ℕ)) (a b:ℕ):q5 d (a&&&b)=q5 d a&&&q5 d b:=by
 apply au;intro r;rw[ap,n9,n9,n9];split_ifs<;>simp
lemma bI (d:W (ℕ×ℕ)) (a b:ℕ):q5 d (a|||b)=q5 d a|||q5 d b:=by
 apply au;intro r;rw[ar,n9,n9,n9];split_ifs<;>simp
lemma aV (d:W (ℕ×ℕ)) (a b:ℕ):q4 d (a&&&b)=q4 d a&&&q4 d b:=by
 apply au;intro r;rw[ap,r7,r7,r7];split_ifs<;>simp
lemma bH (d:W (ℕ×ℕ)) (a b:ℕ):q4 d (a|||b)=q4 d a|||q4 d b:=by
 apply au;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma aY {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q5 d (M^^^a)=(2^d.length - 1)^^^q5 d a:=by
 apply au;intro r;rw[ax,aw,n9,n9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (ce hr)]
 . simp[hr]
lemma aW {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q4 d (M^^^a)=(2^d.length - 1)^^^q4 d a:=by
 apply au;intro r;rw[ax,aw,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (ce hr)]
 . simp[hr]
def P2 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Eb (pq:ℕ×ℕ):ac :=
 AD (pq.1/6) (pq.2/6)||AD (pq.1 % 6) (pq.2 % 6)
def v3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Eb (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Eb (p,q)).map fun q=>(p,q))
lemma Ct (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ v3 M d cells<->pq ∈ P2 M d cells:=by
 simp only[v3,P2,bp,BQ,ay,cc];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Eb (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Kq (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ v3 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Ct] at e;simp only[P2,BQ,ay,cc,ah,cl] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure F where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure e7 where
 ls:ℕ
 pz:ℕ
 ws:W F
 deriving DecidableEq
inductive Y where
 | nil:Y
 | cons:F->ℕ->ℕ->ℕ->ℕ->Y->Y
section FastEval
def A8 (n:ℕ) (f:ℕ->ac):ac:=f n
lemma Fb (n:ℕ) (f:ℕ->ac):A8 n f=f n:=rfl
def i1 (x y:ac):ac:=AA (motive:=fun _=>ac) y true x
lemma x8 (x y:ac):i1 x y=(x||y):=by cases x<;>rfl
lemma e8 (x y:ac):AA (motive:=fun _=>ac) y true x=(x||y):=by cases x<;>rfl
lemma Dt {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact V2 a b
lemma Z4 {α}(a b:α):(if false=true then a else b)=b:=rfl
lemma bG (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Yd {c t:ac}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma Ye {c t:ac}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def i3 (a b c d:ℕ):ac:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def l9 (a b c:ℕ):ac:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma aZ (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):i3 c a b s=true:=by unfold i3;simp only[k5];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma aM (c a s:ℕ)(h:c=0\/c=a\/c < s):l9 c a s=true:=by unfold l9;simp only[k5];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Y0 (c a b s:ℕ):i3 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold i3;simp only[k5];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,Z4];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,Z4];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,Z4];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def b9 (b:ac)(a:F):ℕ:=AA a.s0 a.s1 b
def b5 (c:ac)(b:W F):ℕ:=AN 0 (fun d _ a=>oQ (b9 c d) a) b
lemma C0 (d:ac):b5 d []=0:=rfl
lemma g3 (d:ac)(w:F)(c:W F):b5 d (w::c)=(b9 d w)|||b5 d c:=rfl
lemma i8 (d:ac)(c e:W F):b5 d (c++e)=b5 d c|||b5 d e:=by induction c with | nil=>simp[C0] | cons x xs f=>simp[g3,f,bl]
lemma j6 (d:ac)(l:W F):b5 d l.reverse=b5 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[be,i8,c,g3,g3,C0,cu,bm]
lemma k8 (d:ac)(c:W F)(r:ℕ):(b5 d c).testBit r=c.any (fun w=>(b9 d w).testBit r):=by induction c with | nil=>simp[C0] | cons w c e=>simp[g3,e]
def a5 (b:W F):ℕ:=AN 0 (fun c _ a=>oQ c.s0 a) b
def a6 (b:W F):ℕ:=AN 0 (fun c _ a=>oQ c.s1 a) b
lemma g2 (c:W F):a5 c=b5 false c:=by induction c with | nil=>rfl | cons w c d=>change oQ w.s0 (a5 c)=oQ w.s0 (b5 false c);rw[d]
lemma J8 (c:W F):a6 c=b5 true c:=by induction c with | nil=>rfl | cons w c d=>change oQ w.s1 (a6 c)=oQ w.s1 (b5 true c);rw[d]
def e0:W F->ℕ | []=>0 | w::tl=>oQ w.tt (e0 tl)
lemma O0 {w:F}{c:W F}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(e0 c).testBit r=true:=by induction c with | nil=>cases e | cons x tl f =>{simp only[e0,d5,ar,af];rcases bc.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Ke {w:F}{e:W F}(d:w ∈ e):w.tt<=e0 e :=
 Dt (fun _ c=>O0 d c)
lemma Wu {x:ℕ}{w:F}{f:W F}(e:w ∈ f):oQ x w.tt<=oQ x (e0 f) :=
 Dt fun r h=>by
  simp only[d5,ar,af] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (O0 e d)
lemma Wv {a b:F}{g:W F}(d:a ∈ g)(c:b ∈ g):oQ a.tt b.tt<=e0 g :=
 Dt fun r h=>by
  simp only[d5,ar,af] at h
  rcases h with f | e
  . exact O0 d f
  . exact O0 c e
def c4:W F->ℕ | []=>0 | w::tl=>w.s1|||c4 tl
def a9:W F->ℕ | []=>0 | w::tl=>(w.s1&&&c4 tl)|||a9 tl
lemma W3 (c d:W F):c4 (c++d)=c4 c|||c4 d:=by induction c with | nil=>simp[c4] | cons w tl e=>simp[c4,e,bl]
lemma Di (d c:W F):a9 (d++c)=(c4 d&&&c4 c)|||a9 d|||a9 c:=by induction d with | nil=>simp[c4,a9] | cons w e f=>simp only[ck,a9,c4,W3,f];apply au;intro r;simp only[ar,ap];cases w.s1.testBit r<;>cases (c4 e).testBit r<;>cases (c4 c).testBit r<;>cases (a9 e).testBit r<;>cases (a9 c).testBit r<;>rfl
lemma Df (l:W F):c4 l.reverse=c4 l:=by induction l with | nil=>rfl | cons w tl c=>rw[be,W3,c];simp[c4,bm]
lemma q9 (c:W F):c4 c=a6 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||c4 d=oQ w.s1 (a6 d);rw[e];rfl
lemma Ku (l:W F):a9 l.reverse=a9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[be,Di,Df,c];simp only[c4,a9,cu,BX];rw[bo,bm]
lemma Dg (c:W F)(r:ℕ):(c4 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[c4] | cons w tl d=>simp[c4,d]
lemma O2 (i:W F)(r:ℕ):(a9 i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[a9,ar,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases bc.mp l with rfl | d<;>rcases bc.mp j with rfl | c;{rfl};{exfalso;have m:(c4 q).testBit r=true:=by{rw[Dg,bz];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(c4 q).testBit r=true:=by{rw[Dg,bz];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def s4 (d:W F)(a b:ℕ)(f:ℕ->ℕ->ac):ac:=AN (fun a b=>f a b) (fun e _ c a b=>c (oQ a e.s1) (oQ b (aQ a e.s1))) d a b
lemma y5 (c:W F):∀ s d k,s4 c s d k=k (s|||c4 c) (d|||(s&&&c4 c)|||a9 c):=by induction c with | nil=>intro s d k;simp[s4,c4,a9] | cons w e f =>{intro s d k;change s4 e (oQ s w.s1) (oQ d (aQ s w.s1)) k=_;rw[f];congr 1;{simp only[c4,d5,bl]};{simp only[c4,a9,d5,f6];apply au;intro r;simp only[ar,ap];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (c4 e).testBit r<;>cases (a9 e).testBit r<;>rfl}}
def g5 (a:ℕ)(b:F):ac:=beq (aQ a b.s0) 0||beq (aQ a b.a0) 0
def x3 (a:ℕ)(b:F):ℕ:=if beq (aQ a b.s0) 0 then (if beq (aQ a b.a0) 0 then b.s1 else b.a0) else b.s0
def h8 (d:ℕ):W F->ℕ | []=>0 | w::tl=>x3 d w|||h8 d tl
lemma Kc (c:ℕ)(d e:W F):h8 c (d++e)=h8 c d|||h8 c e:=by induction d with | nil=>simp[h8] | cons w tl f=>simp[h8,f,bl]
lemma Ws (c:ℕ)(l:W F):h8 c l.reverse=h8 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[be,Kc,d];simp[h8,bm]
lemma Wy (c:ℕ)(d:W F)(r:ℕ):(h8 c d).testBit r=d.any (fun w=>(x3 c w).testBit r):=by induction d with | nil=>simp[h8] | cons w tl e=>simp[h8,e]
def h7 (b:ℕ)(e:W F)(a:ℕ)(f:ℕ->ac):ac:=AN f (fun d _ c a=>AA (AA false (c (oQ a d.s0)) (beq (aQ b d.a0) 0)) (AA (c (oQ a d.a0)) (c (oQ a d.s1)) (beq (aQ b d.a0) 0)) (beq (aQ b d.s0) 0)) e a
lemma Dh (c:ℕ)(e:W F):∀ d k,h7 c e d k=(e.all (g5 c)&&k (d|||h8 c e)):=by induction e with | nil=>intro d k;simp[h7,h8] | cons w f g =>{intro d k;change AA (motive:=fun _=>ac) (AA false (h7 c f (oQ d w.s0) k) (beq (aQ c w.a0) 0)) (AA (h7 c f (oQ d w.a0) k) (h7 c f (oQ d w.s1) k) (beq (aQ c w.a0) 0)) (beq (aQ c w.s0) 0)=_;simp only[k5,g,all_cons,g5,x3,h8,d5,bl];cases beq (aQ c w.s0) 0<;>cases beq (aQ c w.a0) 0<;>simp}
def f5 (a:ℕ)(c:W F):ac:=s4 c 0 0 fun _ e=>let b:=xor a e;h7 b c 0 fun d=>beq d a
lemma I6 (c:ℕ)(d:W F):f5 c d=(d.all (g5 (c^^^a9 d))&&beq (h8 (c^^^a9 d) d) c):=by unfold f5;rw[y5,Dh];simp
def s7 (b a h g d c:ℕ):ac:=let e:=oQ a h;AA (AA (let f:=oQ a g;AA (beq (oQ f c) b) true (beq (oQ f d) b)) true (beq (oQ e c) b)) true (beq (oQ e d) b)
def a7 (c b a:W F):W F:=c.reverse++(b.reverse++a)
def F9 (d:ℕ)(b:W F):ac:=AN false (fun c _ a=>AA a true (beq d c.tt)) b
lemma K5 (z:ℕ)(c:W F):F9 z c=(c.map F.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>ac) (F9 z d) true (beq z x.tt)=_;rw[k5,e,ca,AM];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def k4 (a b:ℕ)(c:W F):ac:=AA (AA (AA true false (F9 b c)) false (beq b a)) false (beq b 0)
def E8 (b:ℕ)(a:W F):ac:=AA (AA true false (F9 b a)) false (beq b 0)
def F3 (a c:ℕ)(b:W F):ac:=AA (AA true false (F9 c b)) false (beq c a)
lemma Km {c z:ℕ}{d:W F}(g:z≠0)(f:z≠c)(e:z ∉ d.map F.tt):k4 c z d=true:=by unfold k4;simp only[k5,K5];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map F.tt).contains z=false:=by{cases h:(d.map F.tt).contains z;{rfl};{exact absurd (bu.mp h) e}};simp only[l,j,i,Z4]
lemma Vb {c z:ℕ}{d:W F}(h:k4 c z d=true):E8 z d=true:=by unfold k4 at h;unfold E8;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:F9 z d<;>simp_all
lemma Vj {c z:ℕ}{d:W F}(h:k4 c z d=true):F3 c z d=true:=by unfold k4 at h;unfold F3;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:F9 z d<;>simp_all
def It (c a:W F)(d:W F->ac):ac:=AN (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma gG (d:W F):∀ c k,It d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change It d (x::c) k=_;rw[e];simp
def g8 (a:ℕ)(b:W F):ac:=AN false (fun c d _=>AN (beq c.tt a) (fun _ _ _=>false) d) b
lemma I7 (c:ℕ)(d:W F):g8 c d=(d.map F.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[g8];rfl | cons _ _=>simp[g8]}
def Z8 (b:W F):ℕ:=AN 0 (fun _ _ a=>succ a) b
lemma x4 (c:W F):Z8 c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Z8 _+1=_+1;rw[d]
def o2 (a g d c e f b:ℕ)(j k:F)(n:F->ac):ac:=AG false (fun g _=>AG false (fun d _=>AG false (fun c _=>AG false (fun e _=>AG false (fun f _=>AG false (fun b _=>AG false (fun l _=>AG false (fun m _=>AG false (fun h _=>AG false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (oQ l m) 1)) (add (aQ j.b k.b) 1)) (add (oQ j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def o3 (a g d c e f b:ℕ)(j k:F)(n:F->ac):ac:=AG false (fun g _=>AG false (fun d _=>AG false (fun c _=>AG false (fun e _=>AG false (fun f _=>AG false (fun b _=>AG false (fun l _=>AG false (fun m _=>AG false (fun h _=>AG false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (oQ l m) 1)) (add (oQ j.b k.b) 1)) (add (aQ j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def v4 (d e:ℕ) (ws:W F):ac :=
 AN (motive:=fun _=>ac) false
  (fun a t _=>AN (motive:=fun _=>ac)
   (i1 (AD a.tt d) (AD a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (i1 (AD (AE a.tt b.tt) d) (AD (AF a.tt b.tt) d))
    (fun _ _ _=>false) t2)
   t)
  ws
def x5 (f d e:ℕ) (ws:W F):ac :=
 AN (motive:=fun _=>ac) false
  (fun a t _=>AN (motive:=fun _=>ac)
   (i1 (AD a.tt d) (AD a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (A8 (AE a.tt b.tt) fun ab =>
     A8 (AF a.tt b.tt) fun aob =>
      i1 (AD a.tt d)
      (i1 (AD b.tt d)
      (i1 (AD ab d)
      (i1 (AD aob d)
      (i1 (AD ab e)
      (i1 (AD aob e)
       (A8 (AK f a.tt) fun na =>
       A8 (AK f b.tt) fun nb =>
        i1 (AD (AE na b.tt) d)
        (i1 (AD (AF na b.tt) d)
        (i1 (AD (AE a.tt nb) d)
           (AD (AF a.tt nb) d))))))))))
    (fun c t3 _=>AN (motive:=fun _=>ac)
     (A8 (AE a.tt b.tt) fun ab =>
      A8 (AF a.tt b.tt) fun aob =>
       i1 (AD a.tt d)
       (i1 (AD b.tt d)
       (i1 (AD c.tt d)
       (i1 (AD (AE ab c.tt) d)
       (i1 (AD (AF aob c.tt) d)
       (i1 (AD (AF ab c.tt) d)
       (i1 (AD (AE aob c.tt) d)
       (i1 (AD (AF (AE a.tt c.tt) b.tt) d)
       (i1 (AD (AE (AF a.tt c.tt) b.tt) d)
       (i1 (AD (AF (AE b.tt c.tt) a.tt) d)
         (AD (AE (AF b.tt c.tt) a.tt) d)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def U:W F->Y
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (a5 tl) (a9 tl) (oQ w.tt (e0 tl)) (U tl)
def Ee (l:Y):W F:=Y.rec (motive:=fun _=>W F) [] (fun w _ _ _ _ _ ih=>w::ih) l
lemma Jy (c:W F):Ee (U c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::Ee (U d)=w::d;rw[e]
def Y8 (ws:W F) (s1 s0 dup q:ℕ) (sl:Y) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 AN (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->Y->ac) k
  (fun w _ ih s1 s0 dup q sl =>
   ih (oQ w.s1 s1) (oQ w.s0 s0) (oQ dup (aQ w.s1 s1)) (oQ w.tt q)
    (.cons w s1 s0 dup (oQ w.tt q) sl))
  ws s1 s0 dup q sl
def Eq (ws:W F) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 It ws [] fun rws=>Y8 rws 0 0 0 0 .nil k
def y7 (z:ℕ) (ws:W F) (s1 s0 dup q:ℕ) (sl:Y) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 AN (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->Y->ac) k
  (fun w _ ih s1 s0 dup q sl =>
   AA
    (ih (oQ w.s1 s1) (oQ w.s0 s0) (oQ dup (aQ w.s1 s1)) (oQ w.tt q)
     (.cons w s1 s0 dup (oQ w.tt q) sl))
    false (beq z w.tt))
  ws s1 s0 dup q sl
def F8 (z:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) false
  (fun x _ _ _ q _ ih =>
   AA false (AA ih true (beq z x.tt)) (beq (aQ z q) z))
  sl
def D9 (z:ℕ) (g h:W F) (e:Y) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 Y.rec (motive:=fun _=>ac)
  (y7 z h 0 0 0 0 .nil fun s1 s0 dup q sl1 =>
   y7 z g s1 s0 dup q sl1 k)
  (fun w d f dup q _ _ =>
   y7 z h (oQ w.s1 d) (oQ w.s0 f) (oQ dup (aQ w.s1 d)) q e fun s1 s0 dup' q' sl1 =>
    y7 z g s1 s0 dup' q' sl1 k)
  e
def t6 (z:ℕ) (a b:F) (e f:W F) (d:Y) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 AA
  (AA
   (AA
    (AA (D9 z e f d k) false (F8 z d))
    false (beq z b.tt))
   false (beq z a.tt))
  false (beq z 0)
def t8 (e z:ℕ) (a b:F) (f g:W F) (d:Y) (k:ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
 AA
  (AA
   (AA
    (AA (D9 z f g d k) false (F8 z d))
    false (beq z b.tt))
   false (beq z a.tt))
  false (beq z e)
lemma Zw (d:W F):∀ c k,
  Y8 d (a6 c) (a5 c) (a9 c) (e0 c) (U c) k =
  k (a6 (d.reverse++c)) (a5 (d.reverse++c)) (a9 (d.reverse++c)) (e0 (d.reverse++c)) (U (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:oQ (a9 c) (aQ w.s1 (a6 c))=a9 (w::c):=by
   rw[<- q9];change a9 c|||(w.s1&&&c4 c)=(w.s1&&&c4 c)|||a9 c;exact bm _ _
  change Y8 e (a6 (w::c)) (a5 (w::c)) (oQ (a9 c) (aQ w.s1 (a6 c))) (e0 (w::c)) (U (w::c)) k=_;rw[g,f];simp only[be,bd,List.singleton_append]
lemma I8 (ws:W F) (k:ℕ->ℕ->ℕ->ℕ->Y->ac) :
  Eq ws k=k (a6 ws) (a5 ws) (a9 ws) (e0 ws) (U ws):=by
 unfold Eq;rw[gG];simp only[AH];change Y8 ws.reverse (a6 []) (a5 []) (a9 []) (e0 []) (U []) k=_;rw[Zw];simp only[List.reverse_reverse,AH]
lemma Kg (z:ℕ) (d:W F):∀ c k,
  y7 z d (a6 c) (a5 c) (a9 c) (e0 c) (U c) k =
  (!(d.map F.tt).contains z&&k (a6 (d.reverse++c)) (a5 (d.reverse++c)) (a9 (d.reverse++c)) (e0 (d.reverse++c)) (U (d.reverse++c))):=by
 induction d with
 | nil=>intro _ _;simp[y7]
 | cons w e f =>
  intro c k
  have g:oQ (a9 c) (aQ w.s1 (a6 c))=a9 (w::c):=by
   rw[<- q9];change a9 c|||(w.s1&&&c4 c)=(w.s1&&&c4 c)|||a9 c;exact bm _ _
  change AA (motive:=fun _=>ac)
   (y7 z e (a6 (w::c)) (a5 (w::c)) (oQ (a9 c) (aQ w.s1 (a6 c))) (e0 (w::c)) (U (w::c)) k)
   false (beq z w.tt)=_
  rw[g,f];simp only[be,bd,List.singleton_append,ca,AM];have hq:beq z w.tt=(z==w.tt):=rfl;rw[hq];cases z==w.tt<;>simp
lemma Q2 (z:ℕ) (c:W F):F8 z (U c)=(c.map F.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d ih =>
  change AA (motive:=fun _=>ac) false (AA (F8 z (U d)) true (beq z x.tt)) (beq (aQ z (oQ x.tt (e0 d))) z)=_;rw[ih,ca,AM]
  cases hq:beq (aQ z (oQ x.tt (e0 d))) z
  . dsimp only;cases hm:(List.map F.tt (x::d)).contains z
    . simp only[ca,AM] at hm;exact hm.symm
    . exfalso;obtain ⟨w,hw,rfl⟩:=ay.mp (bu.mp hm)
      have hb:aQ w.tt (oQ x.tt (e0 d))=w.tt:=au fun r=>by
       rw[f6,ap];cases e:w.tt.testBit r
       . simp
       . have h1:=O0 (c:=x::d) hw e;simp only[e0,d5] at h1 ⊢;rw[ak];exact h1
      rw[beq_eq.mpr hb] at hq;cases hq
  . have f:beq z x.tt=(z==x.tt):=rfl;simp only[f];cases z==x.tt<;>simp
lemma N9 (z:ℕ) (f g e:W F) (k:ℕ->ℕ->ℕ->ℕ->Y->ac) :
  D9 z f g (U e) k =
  (!((f.map F.tt).contains z||(g.map F.tt).contains z) &&
   k (a6 (a7 f g e)) (a5 (a7 f g e)) (a9 (a7 f g e)) (e0 (a7 f g e)) (U (a7 f g e))):=by
 have h1:∀ s1 s0 d q sl,
   s1=a6 e->s0=a5 e->d=a9 e->q=e0 e->sl=U e ->
   (y7 z g s1 s0 d q sl fun s1' s0' d' q' sl1=>y7 z f s1' s0' d' q' sl1 k) =
   (!((f.map F.tt).contains z||(g.map F.tt).contains z) &&
    k (a6 (a7 f g e)) (a5 (a7 f g e)) (a9 (a7 f g e)) (e0 (a7 f g e)) (U (a7 f g e))):=by
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Kg];simp only[Kg,a7]
  cases (f.map F.tt).contains z<;>cases (g.map F.tt).contains z<;>simp
 unfold D9;cases e with
 | nil=>exact h1 0 0 0 0 .nil rfl rfl rfl rfl rfl
 | cons w tl =>
  dsimp only[U]
  have gd:oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
   rw[<- q9];change a9 tl|||(w.s1&&&c4 tl)=(w.s1&&&c4 tl)|||a9 tl;exact bm _ _
  exact h1 (oQ w.s1 (a6 tl)) (oQ w.s0 (a5 tl)) (oQ (a9 tl) (aQ w.s1 (a6 tl))) (oQ w.tt (e0 tl)) (U (w::tl)) rfl rfl gd rfl rfl
lemma Jf (z:ℕ) {ws e f d:W F} {a b:F}
  (h:ws=e.reverse++a::(f.reverse++b::d)) :
  (ws.map F.tt).contains z =
  (beq z a.tt||beq z b.tt||(e.map F.tt).contains z||(f.map F.tt).contains z||(d.map F.tt).contains z):=by
 have g:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[g];rw[h];simp only[AU,BR,ca,BD,AM,BB]
 cases z==a.tt<;>cases z==b.tt<;>cases (e.map F.tt).contains z<;>cases (f.map F.tt).contains z<;>cases (d.map F.tt).contains z<;>rfl
lemma O1 (z:ℕ) {ws e f d:W F} {a b:F}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->Y->ac) :
  t6 z a b e f (U d) k =
  (E8 z ws&&k (a6 (a7 e f d)) (a5 (a7 e f d)) (a9 (a7 e f d)) (e0 (a7 e f d)) (U (a7 e f d))):=by
 unfold t6 E8;rw[Q2,N9,K5,Jf z h]
 cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map F.tt).contains z<;>cases (f.map F.tt).contains z<;>cases (d.map F.tt).contains z<;>simp
lemma O3 (g z:ℕ) {ws e f d:W F} {a b:F}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->Y->ac) :
  t8 g z a b e f (U d) k =
  (F3 g z ws&&k (a6 (a7 e f d)) (a5 (a7 e f d)) (a9 (a7 e f d)) (e0 (a7 e f d)) (U (a7 e f d))):=by
 unfold t8 F3;rw[Q2,N9,K5,Jf z h]
 cases beq z g<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map F.tt).contains z<;>cases (f.map F.tt).contains z<;>cases (d.map F.tt).contains z<;>simp
def n4 (d:ℕ) (ws:Y) (e:ℕ) (k:ℕ->ac):ac :=
 Y.rec (motive:=fun _=>ℕ->ac) k
  (fun w _ _ _ _ _ ih e =>
   AA
    (AA false (ih (oQ e w.s0)) (beq (aQ d w.a0) 0))
    (AA (ih (oQ e w.a0)) (ih (oQ e w.s1)) (beq (aQ d w.a0) 0))
    (beq (aQ d w.s0) 0))
  ws e
lemma Kj (c:ℕ) (e:Y):∀ d k,n4 c e d k=h7 c (Ee e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>ac)
   (AA false (n4 c f (oQ d w.s0) k) (beq (aQ c w.a0) 0))
   (AA (n4 c f (oQ d w.a0) k) (n4 c f (oQ d w.s1) k) (beq (aQ c w.a0) 0))
   (beq (aQ c w.s0) 0)=_
  simp only[g];rfl
def O7 (e:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) (beq 0 e)
  (fun w s1 _ d _ _ _ =>
   let d':=oQ d (aQ w.s1 s1)
   AA (n4 (xor e d') sl 0 fun f=>beq f e) (beq (oQ w.s1 s1) e) (beq d' e)) sl
lemma Jg (d:ℕ) (ws:W F) (h:a9 ws=d):f5 d ws=beq (a6 ws) d:=by
 rw[I6,h,BY];have ha:ws.all (g5 0)=true:=bt.mpr fun w _=>by simp[g5]
 have hv:∀ l:W F,h8 0 l=a6 l:=fun l=>by
  induction l with
  | nil=>rfl
  | cons w tl ih=>simp only[h8,x3,f6,Nat.zero_and,Nat.beq_refl,↓reduceIte,ih];rfl
 rw[ha,hv ws];simp
lemma Xc (d:ℕ) (ws:W F) :
  O7 d (U ws)=f5 d ws:=by
 cases ws with
 | nil=>unfold O7 U;rw[I6];simp[h8]
 | cons w tl =>
  unfold O7;dsimp only[U]
  have hd:oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
   rw[<- q9];change a9 tl|||(w.s1&&&c4 tl)=(w.s1&&&c4 tl)|||a9 tl;exact bm _ _
  rw[hd];cases hq:beq (a9 (w::tl)) d
  . change n4 (xor d (a9 (w::tl))) (U (w::tl)) 0 (fun e=>beq e d)=_;rw[Kj,Jy,Dh,I6];simp
  . exact (Jg d (w::tl) (beq_eq.mp hq)).symm
def D7 (g l f i:ℕ) (j k:W F) (h:Y):ac :=
 let finish (s3 d3:ℕ):ac :=
  AA
   (let d:=xor g d3
    let go (m:ℕ):ac :=
     h7 d j m fun c1 =>
     h7 d k c1 fun c2 =>
     n4 d h c2 fun c3=>beq c3 g
    AA
     (AA false (go l) (beq (aQ d i) 0))
     (AA (go i) (go f) (beq (aQ d i) 0))
     (beq (aQ d l) 0))
   (beq s3 g) (beq d3 g)
 Y.rec (motive:=fun _=>ac)
  (s4 j f 0 fun s1 d1=>s4 k s1 d1 fun s2 d2=>finish s2 d2)
  (fun w e _ pdup _ _ _ =>
   s4 j (oQ f (oQ w.s1 e)) (oQ (oQ pdup (aQ w.s1 e)) (aQ f (oQ w.s1 e))) fun s1 d1 =>
    s4 k s1 d1 fun s2 d2=>finish s2 d2)
  h
lemma Le (h x:ℕ):beq (aQ h x) 0=decide (h&&&x=0):=by
 by_cases hx:h&&&x=0
 . simp[hx]
 . simp only[hx,decide_false,f6];cases hb:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp hb) hx
lemma r3 (w:F) (tl:W F):oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
 rw[<- q9];change a9 tl|||(w.s1&&&c4 tl)=(w.s1&&&c4 tl)|||a9 tl;exact bm _ _
lemma Kt (h g:ℕ) (e f d:W F) (c0:ℕ) :
  (h7 h e c0 fun c1=>h7 h f c1 fun c2=>n4 h (U d) c2 fun c3=>beq c3 g) =
  ((a7 e f d).all (g5 h)&&beq (c0|||h8 h (a7 e f d)) g):=by
 simp only[a7,Kj,Jy,Dh,all_append,all_reverse,Kc,Ws,bl,Bool.and_assoc]
lemma V0 (d s3 d3:ℕ) (ws:W F) (go:ℕ->ac) (hs:s3=a6 ws) (hd:d3=a9 ws)
  (hg:∀ h,h=d^^^a9 ws->go h=(ws.all (g5 h)&&beq (h8 h ws) d)) :
  AA (go (xor d d3)) (beq s3 d) (beq d3 d)=f5 d ws:=by
 subst hs hd;cases hq:beq (a9 ws) d
 . rw[I6,s8,hg _ rfl]
 . exact (Jg d ws (beq_eq.mp hq)).symm
lemma Ch (i:ℕ) (f:F) (e g d:W F) :
  D7 i f.s0 f.s1 f.a0 e g (U d)=f5 i (f::a7 e g d):=by
 let goF (h:ℕ):ac :=
  let go c0:=h7 h e c0 fun c1=>h7 h g c1 fun c2=>n4 h (U d) c2 fun c3=>beq c3 i
  AA (AA false (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^a9 (f::a7 e g d)->goF h=((f::a7 e g d).all (g5 h)&&beq (h8 h (f::a7 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Kt,Le,g5,x3,all_cons,h8]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>simp[hs0,ha0]
 have j:∀ ps pd,ps=c4 d->pd=a9 d ->
   (((f.s1|||ps)|||c4 e)|||c4 g)=a6 (f::a7 e g d) /\
   (((pd|||(f.s1&&&ps))|||((f.s1|||ps)&&&c4 e)|||a9 e)|||(((f.s1|||ps)|||c4 e)&&&c4 g)|||a9 g)=a9 (f::a7 e g d):=by
  rintro _ _ rfl rfl;rw[<- q9];simp only[a7,a9,c4,Di,W3,Ku,Df];constructor
  . apply au;intro r;simp only[ar];cases f.s1.testBit r<;>cases (c4 e).testBit r<;>cases (c4 g).testBit r<;>cases (c4 d).testBit r<;>rfl
  . apply au;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases (c4 e).testBit r<;>cases (a9 e).testBit r<;>cases (c4 g).testBit r<;>cases (a9 g).testBit r<;>cases (c4 d).testBit r<;>cases (a9 d).testBit r<;>rfl
 unfold D7;cases d with
 | nil=>dsimp only[U];rw[y5,y5];have ⟨a,b⟩:=j 0 0 rfl rfl;exact V0 i _ _ (f::a7 e g []) goF (by simpa[cu] using a) (by simpa[cu,BX,cv] using b) k
 | cons w tl=>dsimp only[U];rw[y5,y5];have hp:oQ w.s1 (a6 tl)=c4 (w::tl):=(q9 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (r3 w tl);exact V0 i _ _ (f::a7 e g (w::tl)) goF a b k
def H5 (h n g m:ℕ) (e:F) (j k:W F) (f:Y):ac :=
 let finish (s3 d3:ℕ):ac :=
  AA
   (let d:=xor h d3
    let go (l:ℕ):ac :=
     AA
      (AA false
       (h7 d j (oQ l e.s0) fun c1 =>
       h7 d k c1 fun c2 =>
       n4 d f c2 fun c3=>beq c3 h)
       (beq (aQ d e.a0) 0))
      (AA
       (h7 d j (oQ l e.a0) fun c1 =>
       h7 d k c1 fun c2 =>
       n4 d f c2 fun c3=>beq c3 h)
       (h7 d j (oQ l e.s1) fun c1 =>
       h7 d k c1 fun c2 =>
       n4 d f c2 fun c3=>beq c3 h)
       (beq (aQ d e.a0) 0))
      (beq (aQ d e.s0) 0)
    AA
     (AA false (go n) (beq (aQ d m) 0))
     (AA (go m) (go g) (beq (aQ d m) 0))
     (beq (aQ d n) 0))
   (beq s3 h) (beq d3 h)
 Y.rec (motive:=fun _=>ac)
  (s4 j (oQ g e.s1) (aQ g e.s1) fun s1 d1=>s4 k s1 d1 fun s2 d2=>finish s2 d2)
  (fun w i _ pdup _ _ _ =>
   s4 j (oQ (oQ g e.s1) (oQ w.s1 i)) (oQ (oQ (aQ g e.s1) (oQ pdup (aQ w.s1 i))) (aQ (oQ g e.s1) (oQ w.s1 i))) fun s1 d1 =>
    s4 k s1 d1 fun s2 d2=>finish s2 d2)
  f
lemma Ci (i:ℕ) (f c:F) (e g d:W F) :
  H5 i f.s0 f.s1 f.a0 c e g (U d)=f5 i (f::c::a7 e g d):=by
 let goF (h:ℕ):ac :=
  let go c0:=AA
   (AA false (h7 h e (oQ c0 c.s0) fun c1=>h7 h g c1 fun c2=>n4 h (U d) c2 fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (AA (h7 h e (oQ c0 c.a0) fun c1=>h7 h g c1 fun c2=>n4 h (U d) c2 fun c3=>beq c3 i)
    (h7 h e (oQ c0 c.s1) fun c1=>h7 h g c1 fun c2=>n4 h (U d) c2 fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (beq (aQ h c.s0) 0)
  AA (AA false (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^a9 (f::c::a7 e g d)->goF h=((f::c::a7 e g d).all (g5 h)&&beq (h8 h (f::c::a7 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Kt,Le,g5,x3,all_cons,h8]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>by_cases cs0:h&&&c.s0=0<;>by_cases ca0:h&&&c.a0=0<;>simp[hs0,ha0,cs0,ca0,bl]
 have j:∀ ps pd,ps=c4 d->pd=a9 d ->
   ((((f.s1|||c.s1)|||ps)|||c4 e)|||c4 g)=a6 (f::c::a7 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&ps))|||(((f.s1|||c.s1)|||ps)&&&c4 e)|||a9 e)|||((((f.s1|||c.s1)|||ps)|||c4 e)&&&c4 g)|||a9 g)=a9 (f::c::a7 e g d):=by
  rintro _ _ rfl rfl;rw[<- q9];simp only[a7,a9,c4,Di,W3,Ku,Df];constructor
  . apply au;intro r;simp only[ar];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (c4 e).testBit r<;>cases (c4 g).testBit r<;>cases (c4 d).testBit r<;>rfl
  . apply au;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (c4 e).testBit r<;>cases (a9 e).testBit r<;>cases (c4 g).testBit r<;>cases (a9 g).testBit r<;>cases (c4 d).testBit r<;>cases (a9 d).testBit r<;>rfl
 unfold H5;cases d with
 | nil=>dsimp only[U];rw[y5,y5];have ⟨a,b⟩:=j 0 0 rfl rfl;exact V0 i _ _ (f::c::a7 e g []) goF (by simpa[d5,cu] using a) (by simpa[d5,f6,cu,BX,cv] using b) k
 | cons w tl=>dsimp only[U];rw[y5,y5];have hp:oQ w.s1 (a6 tl)=c4 (w::tl):=(q9 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (r3 w tl);exact V0 i _ _ (f::c::a7 e g (w::tl)) goF a b k
def U6 (d:ℕ) (k2:ℕ->ℕ->ac) (k3:ac) (v1 v2:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) (k2 v1 v2)
  (fun w _ _ _ _ _ ih =>
   AA (AA k3 ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
def U5 (d:ℕ) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (v1:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) (k1 v1)
  (fun w _ _ _ _ tl ih =>
   AA (AA (U6 d k2 k3 v1 w.tt tl) ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
def Ce (d:ℕ) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) k0
  (fun w _ _ _ _ tl ih =>
   AA (AA (U5 d k1 k2 k3 w.tt tl) ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
lemma bB (d:ℕ) (k2:ℕ->ℕ->ac) (k3:ac) (v1 v2:ℕ) (ws:W F) :
  U6 d k2 k3 v1 v2 (U ws)=match ws.filter (fun w=>!g5 d w) with | []=>k2 v1 v2 | _::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA k3 (U6 d k2 k3 v1 v2 (U tl)) (beq (aQ d w.a0) 0)) (U6 d k2 k3 v1 v2 (U tl)) (beq (aQ d w.s0) 0)=_;have hc:(!g5 d w)=!(beq (aQ d w.s0) 0||beq (aQ d w.a0) 0):=rfl;rw[BS,ih,hc];cases beq (aQ d w.s0) 0<;>cases beq (aQ d w.a0) 0<;>simp
lemma bA (e:ℕ) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (v1:ℕ) (ws:W F) :
  U5 e k1 k2 k3 v1 (U ws)=match ws.filter (fun w=>!g5 e w) with | []=>k1 v1 | [d]=>k2 v1 d.tt | _::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (U6 e k2 k3 v1 w.tt (U tl)) (U5 e k1 k2 k3 v1 (U tl)) (beq (aQ e w.a0) 0)) (U5 e k1 k2 k3 v1 (U tl)) (beq (aQ e w.s0) 0)=_;have hc:(!g5 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BS,ih,bB,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!g5 e w)<;>rfl
lemma Ma (e:ℕ) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (ws:W F) :
  Ce e k0 k1 k2 k3 (U ws)=match ws.filter (fun w=>!g5 e w) with | []=>k0 | [d]=>k1 d.tt | [d,j]=>k2 d.tt j.tt | _::_::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (U5 e k1 k2 k3 w.tt (U tl)) (Ce e k0 k1 k2 k3 (U tl)) (beq (aQ e w.a0) 0)) (Ce e k0 k1 k2 k3 (U tl)) (beq (aQ e w.s0) 0)=_;have hc:(!g5 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BS,ih,bA,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!g5 e w) with
  | nil=>rfl
  | cons a l1=>cases l1<;>rfl
def P1 (d:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) false (fun a _ _ _ _ _ _=>beq a.tt d) sl
lemma Db (d:ℕ) {ws:W F} (h:ws.length=1):P1 d (U ws)=g8 d ws:=by
 cases ws with
 | nil=>simp at h
 | cons a tl=>cases tl with | nil=>rfl | cons _ _=>simp at h
def F4 (f d e:ℕ) (sl:Y):ac :=
 Y.rec (motive:=fun _=>ac) false
  (fun a _ _ _ _ t _ =>
   Y.rec (motive:=fun _=>ac)
    (AA (beq a.tt e) true (beq a.tt d))
    (fun b _ _ _ _ t2 _ =>
     Y.rec (motive:=fun _=>ac)
      (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
       AA (AA (AA (AA (AA (AA
        (let na:=xor f a.tt;let nbw:=xor f b.tt
        AA (AA (AA (beq (oQ a.tt nbw) d) true (beq (aQ a.tt nbw) d))
         true (beq (oQ na b.tt) d)) true (beq (aQ na b.tt) d))
        true (beq aob e)) true (beq ab e))
        true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d))
      (fun c _ _ _ _ t3 _ =>
       Y.rec (motive:=fun _=>ac)
        (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
         AA (AA (AA (AA (AA (AA (AA (AA (AA (AA
          (beq (aQ (oQ b.tt c.tt) a.tt) d) true (beq (oQ (aQ b.tt c.tt) a.tt) d))
          true (beq (aQ (oQ a.tt c.tt) b.tt) d)) true (beq (oQ (aQ a.tt c.tt) b.tt) d))
          true (beq (aQ aob c.tt) d)) true (beq (oQ ab c.tt) d))
          true (beq (oQ aob c.tt) d)) true (beq (aQ ab c.tt) d))
          true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d))
        (fun _ _ _ _ _ _ _=>false) t3)
      t2)
    t) sl
lemma V5 (f d e:ℕ) (ws:W F) :
  F4 f d e (U ws)=x5 f d e ws:=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>rfl
  | cons b t2 =>
   cases t2 with
   | nil =>
    simp only[F4,x5,U,A8,i1,e8,f6,d5,s8]
   | cons c t3 =>
    cases t3 with
    | nil =>
     simp only[F4,x5,U,A8,i1,e8,f6,d5,s8]
    | cons _ _=>rfl
def V7 (g h d ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac)
  (a:F) (m:W F) (j i:ℕ) (f:Y):ac :=
 let tt:=xor g a.tt
 AA false
  (let e:=sub pz a.c
   AA false
    (AA false
     (AA false
      (AA false
       (AA false
        (AA false
         (D9 tt m [] f fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false (fun tt _ =>
          AG (motive:=fun _=>ac) false (fun k _ =>
          AG (motive:=fun _=>ac) false (fun l _ =>
           let nw:F:=⟨tt,k,l,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
           AG (motive:=fun _=>ac) false
            (fun e _=>kX tt e (oQ a.a0 s0) (.cons nw s1 s0 dup (oQ tt q) slr))
            (add e 1))
          (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
         (AA true false (F8 tt f)))
        (AA true false (beq tt a.tt)))
       (AA true false (beq tt g)))
      (AA true false (beq tt 0)))
     (beq (aQ e d) d))
    (l9 ls a.tt tt))
  (beq (oQ (oQ j i) a.a0) h)
def V8 (j i f kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac) (sl:Y) (d:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ g _ _ h ih e d =>
   AA (ih (a::e) (oQ d a.s0))
    (AA (ih (a::e) (oQ d a.s0)) true (V7 j i f ls pz kX a e d g h))
    (beq (oQ kQ a.s1) i))
  sl d b8
def Y1 (e f d kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac) (sl:Y):ac :=
 V8 e f d kQ ls pz kX sl [] 0
def V9 (i e d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->Y->ac)
  (a:F) (m:W F) (l j:ℕ) (g:Y):ac :=
 let tt:=xor i a.tt
 AA false
  (let f:=sub pz a.c
   AA false
    (let mkU (k:F->ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
     AA false
      (AA false
       (AA false
        (AA false
         (D9 tt m [] g fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false (fun tt _ =>
          AG (motive:=fun _=>ac) false (fun n _ =>
          AG (motive:=fun _=>ac) false (fun o _ =>
           k ⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩ s1 s0 dup q slr)
          (add (xor e a.hi) 1)) (add (xor e a.lo) 1)) (add tt 1))
         (AA true false (F8 tt g)))
        (AA true false (beq tt a.tt)))
       (AA true false (beq tt i)))
      (AA true false (beq tt 0))
    AA
     (AA false
      (let h:=sub f a.c
       AA false
        (mkU fun nw s1 s0 dup q slr =>
         let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
         AG (motive:=fun _=>ac) false
          (fun h _=>kX nw.tt h e (.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)))
          (add h 1))
        (beq (aQ h d) d))
      (beq (oQ kQ a.a0) e))
     true
     (let lY:=oQ l j
      AA false
       (AA false
        (AA false
         (mkU fun nw s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false
           (fun f _=>kY nw.tt f (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
           (add f 1))
         (D7 e a.a0 a.s1 a.s0 m [] g))
        (AA (beq (oQ lY a.s0) e) true (beq (oQ lY a.a0) e)))
       (beq (oQ lY a.s1) e)))
    (beq (aQ f d) d))
  (l9 ls a.tt tt)
def W0 (j k e kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->Y->ac) (sl:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) true
    (V9 j k e kQ ls pz kX kY a h d f i))
  sl g X
def Y2 (e f d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->Y->ac) (sl:Y):ac :=
 W0 e f d kQ ls pz kX kY sl [] 0
def W1 (i h d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (a:F) (l:W F) (k j:ℕ) (g:Y):ac :=
 let tt:=xor i a.tt
 AA false
  (let f:=sub pz a.c
   AA false
    (AA false
     (AA false
      (AA false
       (AA false
        (D9 tt l [] g fun s1 s0 dup q slr =>
         AG (motive:=fun _=>ac) false (fun tt _ =>
         AG (motive:=fun _=>ac) false (fun m _ =>
         AG (motive:=fun _=>ac) false (fun n _ =>
          let nw:F:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
          AA
           (let e:=sub f a.c
           AA false
            (let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
             let ndup:=oQ adup (aQ nw.s1 as1)
             let nsl:=Y.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)
             AG (motive:=fun _=>ac) false (fun e _ =>
              AA
               (AA (kP tt e (succ sz) (oQ nw.s0 as0) nsl) (kZ tt e (oQ nw.s0 as0) ndup nsl) lX)
               (AA false (kY tt e (oQ nw.s0 as0) nsl) (H5 h a.a0 a.s1 a.s0 a l [] g))
               kU) (add e 1))
            (beq (aQ e d) d))
           true
           (AA false
            (let ndup:=oQ dup (aQ nw.s1 s1)
            let nsl:=Y.cons nw s1 s0 dup (oQ nw.tt q) slr
            AG (motive:=fun _=>ac) false (fun f _ =>
             AA (kP tt f sz (oQ nw.s0 s0) nsl) (kZ tt f (oQ nw.s0 s0) ndup nsl) kU) (add f 1))
            (beq (oQ (oQ k j) a.s1) h)))
         (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
        (AA true false (F8 tt g)))
       (AA true false (beq tt a.tt)))
      (AA true false (beq tt i)))
     (AA true false (beq tt 0)))
    (beq (aQ f d) d))
  (l9 ls a.tt tt)
def W2 (j k e sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (sl:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) true
    (W1 j k e sz kU lX ls pz kY kZ kP a h d f i))
  sl g X
def Y3 (e f d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (sl:Y):ac :=
 W2 e f d sz kU lX ls pz kY kZ kP sl [] 0
abbrev d4:=F->F->ℕ->ℕ->W F->W F->Y->ℕ->ac
abbrev m3:=F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->Y->ℕ->ac
abbrev C4:=F->F->W F->W F->Y->ℕ->ac
def A0 (i:ℕ) (hA hO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ g ih f e =>
   AA
    (AA (ih (b::f) (oQ e b.s1))
     (AA (ih (b::f) (oQ e b.s1)) true (hO a b e d h f g (oQ att b.tt)))
     (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
    true
    (AA false (hA a b e d h f g (aQ att b.tt))
     (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
  j m0 X
def K9 (j ls:ℕ) (hO:d4) (a:F) (att alo ahi:ℕ) (i:W F) (h:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b f _ _ q g ih e d =>
   AA
    (AA
     (AA (ih (b::e) (oQ d b.s1))
      (AA (ih (b::e) (oQ d b.s1)) true (hO a b d f i e g (oQ att b.tt)))
      (beq (oQ (oQ d f) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
     (ih (b::e) (oQ d b.s1)) (ble (oQ att b.tt) ls))
    false (ble (oQ att q) ls))
  h m0 X
def Y9 (j:ℕ) (hO:d4) (a:F) (att alo ahi:ℕ) (i:W F) (h:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ _ g ih f d =>
   AA (ih (b::f) (oQ d b.s1))
    (AA (ih (b::f) (oQ d b.s1)) true (hO a b d e i f g (oQ att b.tt)))
    (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
  h m0 X
def K8 (i ls:ℕ) (hA hO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ q f ih g d =>
   AA
    (AA
     (AA (ih (b::g) (oQ d b.s1))
      (AA (ih (b::g) (oQ d b.s1)) true (hO a b d e h g f (oQ att b.tt)))
      (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
     true
     (AA
      (AA
       (AA false (hA a b d e h g f (aQ att b.tt))
        (beq (oQ (oQ d e) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
       false (ble (aQ att b.tt) ls))
      false (ble b.tt ls)))
    (AA (Y9 i hO a att alo ahi h f (b::g) (oQ d b.s1))
     (AA (Y9 i hO a att alo ahi h f (b::g) (oQ d b.s1)) true (hO a b d e h g f (oQ att b.tt)))
     (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
    (ble q ls))
  j m0 X
def q5Y (i ls:ℕ) (hA hO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      false (ble (oQ att b.tt) ls))
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      true
      (AA false (hA a b e d h g f (aQ att b.tt))
       (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
     (beq b.tt ls)))
  j m0 X
def q5X (i ls:ℕ) (hA hO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA
    (AA (ih (b::g) (oQ e b.s1)) true
     (AA false (hO a b e d h g f (oQ att b.tt))
      (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i)))
    true
    (AA
     (AA
      (AA
       (AA false (hA a b e d h g f (aQ att b.tt))
        (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
       false (ble (aQ att b.tt) ls))
      false (ble b.tt ls))
     (AA false (hA a b e d h g f (aQ att b.tt))
      (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
     (beq b.tt ls)))
  j m0 X
def Fc (h:ℕ) (hA hO:d4) (sl:Y) (f:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih g d =>
   AA (ih (a::g) (oQ d a.s1)) true (A0 h hA hO a a.tt a.lo a.hi g e [] d))
  sl f X
def Fd (g ls:ℕ) (hA hO:d4) (sl:Y) (h:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA
     (AA (q5X g ls hA hO a a.tt a.lo a.hi f e [] d)
      (q5Y g ls hA hO a a.tt a.lo a.hi f e [] d) (ble a.tt ls))
     (A0 g hA hO a a.tt a.lo a.hi f e [] d) (beq a.tt ls)))
  sl h X
def Fe (h ls:ℕ) (hA hO:d4) (sl:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA (K8 h ls hA hO a2 a2.tt a2.lo a2.hi f d [] e)
      (K9 h ls hO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    false (ble q ls))
  sl g X
def Z3 (d ls:ℕ) (hA hO:d4) (sl:Y):ac :=
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ e _ =>
    AA (Fd d ls hA hO sl [] 0)
     (AA (Fe d ls hA hO e [a] a.s1) true (A0 d hA hO a a.tt a.lo a.hi [] e [] 0))
     (beq a.tt ls))
   sl)
  (Fc d hA hO sl [] 0) (beq ls 0)
def i4 (h j:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (AA (ih (b::g) (oQ f b.s1)) true (j a b f d i g e (oQ a.tt b.tt))) true
    (h a b f d i g e (aQ a.tt b.tt)))
  l m0 X
def Iw (ls:ℕ) (j h:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (ih (b::g) (oQ f b.s1)) true
    (AA
     (AA (h a b f d i g e (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls))
     (AA (h a b f d i g e (oQ a.tt b.tt)) true (j a b f d i g e (aQ a.tt b.tt)))
     (beq b.tt ls)))
  l m0 X
def Iv (ls:ℕ) (f j:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih h g =>
   AA (AA (ih (b::h) (oQ g b.s1)) true (j a b g d i h e (oQ a.tt b.tt))) true
    (AA
     (AA (AA (f a b g d i h e (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls))
     (f a b g d i h e (aQ a.tt b.tt))
     (beq b.tt ls)))
  l m0 X
def k6 (ls:ℕ) (h:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s1)) true
     (AA (h a b f d i g e (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls)))
    false (ble (oQ a.tt q) ls))
  l m0 X
def C2 (h:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (ih (b::g) (oQ f b.s1)) true (h a b f d i g e (oQ a.tt b.tt)))
  l m0 X
def j3 (ls:ℕ) (j h:d4) (a:F) (i:W F) (l:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ q d ih g f =>
   AA
    (AA (AA (ih (b::g) (oQ f b.s1)) true (h a b f e i g d (oQ a.tt b.tt))) true
     (AA (AA (j a b f e i g d (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls)))
    (AA (C2 h a i d (b::g) (oQ f b.s1)) true (h a b f e i g d (oQ a.tt b.tt)))
    (ble q ls))
  l m0 X
def z6 (e i:d4) (l:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ f ih h d=>AA (ih (a::h) (oQ d a.s1)) true (i4 e i a h f [] d))
  l g X
def R2 (ls:ℕ) (d g:d4) (l:Y) (i:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ f ih h e =>
   AA (ih (a::h) (oQ e a.s1)) true
    (AA (AA (Iv ls d g a h f [] e) (Iw ls d g a h f [] e) (ble a.tt ls))
     (i4 d g a h f [] e) (beq a.tt ls)))
  l i X
def z7 (ls:ℕ) (h f:d4) (l:Y) (i:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih g e =>
   AA
    (AA (ih (a2::g) (oQ e a2.s1)) true
     (AA (j3 ls h f a2 g d [] e) (k6 ls f a2 g d [] e) (ble a2.tt ls)))
    false (ble q ls))
  l i X
def o7 (ls:ℕ) (d e:d4) (l:Y):ac :=
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ f _ =>
    AA (R2 ls d e l [] 0)
     (AA (z7 ls d e f [a] a.s1) true (i4 d e a [] f [] 0))
     (beq a.tt ls))
   l)
  (z6 d e l [] 0) (beq ls 0)
def y3 (j m:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (m a b g d h e k i f (oQ a.tt b.tt))) true
    (j a b g d h e k i f (aQ a.tt b.tt)))
  l m0 X b8
def N8 (ls:ℕ) (m j:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true
    (AA
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls))
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) true (m a b g d h e k i f (aQ a.tt b.tt)))
     (beq b.tt ls)))
  l m0 X b8
def N7 (ls:ℕ) (g m:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih j h i =>
   AA (AA (ih (b::j) (oQ h b.s1) (oQ i b.s0)) true (m a b h d i e k j f (oQ a.tt b.tt))) true
    (AA
     (AA (AA (g a b h d i e k j f (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls))
     (g a b h d i e k j f (aQ a.tt b.tt))
     (beq b.tt ls)))
  l m0 X b8
def D0 (ls:ℕ) (j:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ q f ih i g h =>
   AA
    (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls)))
    false (ble (oQ a.tt q) ls))
  l m0 X b8
def C3 (j:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g d h e k i f (oQ a.tt b.tt)))
  l m0 X b8
def C9 (ls:ℕ) (m j:m3) (a:F) (k:W F) (l:Y) (m0:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b e f _ q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g e h f k i d (oQ a.tt b.tt))) true
     (AA (AA (m a b g e h f k i d (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls)))
    (AA (C3 j a k d (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g e h f k i d (oQ a.tt b.tt)))
    (ble q ls))
  l m0 X b8
def D1 (f i:m3) (l2:Y) (d:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ _ _ g ih h e d=>AA (ih (a::h) (oQ e a.s1) (oQ d a.s0)) true (y3 f i a h g [] e d))
  l2 d X b8
def N0 (ls:ℕ) (e h:m3) (l2:Y) (d:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ _ _ g ih i f d =>
   AA (ih (a::i) (oQ f a.s1) (oQ d a.s0)) true
    (AA (AA (N7 ls e h a i g [] f d) (N8 ls e h a i g [] f d) (ble a.tt ls))
     (y3 e h a i g [] f d) (beq a.tt ls)))
  l2 d X b8
def D2 (ls:ℕ) (i g:m3) (l2:Y) (d:W F) (X b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (oQ f a2.s1) (oQ d a2.s0)) true
     (AA (C9 ls i g a2 h e [] f d) (D0 ls g a2 h e [] f d) (ble a2.tt ls)))
    false (ble q ls))
  l2 d X b8
def r8 (ls:ℕ) (d e:m3) (l2:Y):ac :=
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ f _ =>
    AA (N0 ls d e l2 [] 0 0)
     (AA (D2 ls d e f [a] a.s1 a.s0) true (y3 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (D1 d e l2 [] 0 0) (beq ls 0)
def s9 (i v2:ℕ) (hA hO kA kO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      true
      (AA false (hA a b e d h g f (aQ att b.tt))
       (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
     (AA (kO a b e d h g f (oQ att b.tt)) true (kA a b e d h g f (aQ att b.tt)))
     (beq b.tt v2)))
  j m0 X
def F7 (j ls v2:ℕ) (hO kO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (i:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q f ih g e =>
   AA
    (AA (ih (b::g) (oQ e b.s1)) true
     (AA
      (AA
       (AA false (hO a b e d h g f (oQ att b.tt))
        (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
       (kO a b e d h g f (oQ att b.tt))
       (beq b.tt v2))
      false (ble (oQ att b.tt) ls)))
    false (ble (oQ att q) ls))
  i m0 X
def aK (j v2:ℕ) (hO kO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (i:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA false (hO a b e d h g f (oQ att b.tt))
      (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
     (kO a b e d h g f (oQ att b.tt))
     (beq b.tt v2)))
  i m0 X
def z5 (i ls v2:ℕ) (hA hO kA kO:d4) (a:F) (att alo ahi:ℕ) (h:W F) (j:Y) (m0:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s1)) true
     (AA
      (AA
       (AA false (hO a b f d h g e (oQ att b.tt))
        (beq (oQ (oQ f d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
       true
       (AA
        (AA
         (AA false (hA a b f d h g e (aQ att b.tt))
          (beq (oQ (oQ f d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
         false (ble (aQ att b.tt) ls))
        false (ble b.tt ls)))
      (AA (kO a b f d h g e (oQ att b.tt)) true
       (AA (AA (kA a b f d h g e (aQ att b.tt)) false (ble (aQ att b.tt) ls)) false (ble b.tt ls)))
      (beq b.tt v2)))
    (AA (aK i v2 hO kO a att alo ahi h e (b::g) (oQ f b.s1)) true
     (AA
      (AA false (hO a b f d h g e (oQ att b.tt))
       (beq (oQ (oQ f d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      (kO a b f d h g e (oQ att b.tt))
      (beq b.tt v2)))
    (ble q ls))
  j m0 X
def Ev (g ls v1 v2:ℕ) (hA hO kA kO:d4) (sl:Y) (h:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA
      (AA
       (AA (K8 g ls hA hO a2 a2.tt a2.lo a2.hi f d [] e)
        (K9 g ls hO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
       (AA (z5 g ls v1 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
        (F7 g ls v1 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
       (beq a2.tt v2))
      (AA (z5 g ls v2 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
       (F7 g ls v2 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
      (beq a2.tt v1)))
    false (ble q ls))
  sl h X
def Eu (g v1 v2:ℕ) (hA hO kA kO:d4) (sl:Y) (h:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA
     (AA (A0 g hA hO a a.tt a.lo a.hi f e [] d)
      (s9 g v1 hA hO kA kO a a.tt a.lo a.hi f e [] d) (beq a.tt v2))
     (s9 g v2 hA hO kA kO a a.tt a.lo a.hi f e [] d) (beq a.tt v1)))
  sl h X
def Ej (i ls v1 v2:ℕ) (hA hO kA kO:d4) (sl:Y):ac :=
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ j _ =>
    AA
     (o7 ls
      (fun a b f d g h e tt =>
       AA
        (AA
         (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i))
         (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i)) (kA a b f d g h e tt) (beq b.tt v1))
         (beq a.tt v2))
        (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i)) (kA a b f d g h e tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a b f d g h e tt =>
       AA
        (AA
         (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i))
         (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i)) (kO a b f d g h e tt) (beq b.tt v1))
         (beq a.tt v2))
        (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i)) (kO a b f d g h e tt) (beq b.tt v2))
        (beq a.tt v1))
      sl)
     (AA (Ev i ls v1 v2 hA hO kA kO j [a] a.s1) true
      (AA
       (AA (A0 i hA hO a a.tt a.lo a.hi [] j [] 0)
        (s9 i v1 hA hO kA kO a a.tt a.lo a.hi [] j [] 0) (beq a.tt v2))
       (s9 i v2 hA hO kA kO a a.tt a.lo a.hi [] j [] 0) (beq a.tt v1)))
     (beq a.tt ls))
   sl)
  (Eu i v1 v2 hA hO kA kO sl [] 0) (beq ls 0)
def Et (h ls v1:ℕ) (hA hO kA kO:d4) (sl:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA
      (AA (z5 h ls v1 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
       (F7 h ls v1 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
      (AA (j3 ls kA kO a2 f d [] e)
       (k6 ls kO a2 f d [] e) (ble a2.tt ls))
      (beq a2.tt v1)))
    false (ble q ls))
  sl g X
def Es (h v1:ℕ) (hA hO kA kO:d4) (sl:Y) (g:W F) (X:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA (s9 h v1 hA hO kA kO a a.tt a.lo a.hi f e [] d)
     (i4 kA kO a f e [] d) (beq a.tt v1)))
  sl g X
def Ei (j ls v1:ℕ) (hA hO kA kO:d4) (sl:Y):ac :=
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ i _ =>
    AA
     (o7 ls
      (fun a b f d g h e tt =>
       AA (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) j)) (kA a b f d g h e tt) (beq b.tt v1))
        (kA a b f d g h e tt) (beq a.tt v1))
      (fun a b f d g h e tt =>
       AA (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) j)) (kO a b f d g h e tt) (beq b.tt v1))
        (kO a b f d g h e tt) (beq a.tt v1))
      sl)
     (AA (Et j ls v1 hA hO kA kO i [a] a.s1) true
      (AA (s9 j v1 hA hO kA kO a a.tt a.lo a.hi [] i [] 0)
       (i4 kA kO a [] i [] 0) (beq a.tt v1)))
     (beq a.tt ls))
   sl)
  (Es j v1 hA hO kA kO sl [] 0) (beq ls 0)
def Z7 (i:ℕ) (dA dO:C4) (a:F) (zt zl zh:ℕ) (h:W F) (j:Y) (m0:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b _ d _ _ e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s0)) true
     (AA false (dO a b h g e (oQ zt b.tt))
      (beq (oQ (oQ f d) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
    true
    (AA false (dA a b h g e (aQ zt b.tt))
     (beq (oQ (oQ f d) (aQ (aQ zl b.lo) (xor (aQ zl b.lo) (aQ zh b.hi)))) i)))
  j m0 b8
def Ey (j ls:ℕ) (dO:C4) (a:F) (zt zl zh:ℕ) (i:W F) (h:Y) (m0:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b _ f _ q g ih e d =>
   AA
    (AA
     (AA (ih (b::e) (oQ d b.s0))
      (AA (ih (b::e) (oQ d b.s0)) true (dO a b i e g (oQ zt b.tt)))
      (beq (oQ (oQ d f) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) j))
     (ih (b::e) (oQ d b.s0)) (ble (oQ zt b.tt) ls))
    false (ble (oQ zt q) ls))
  h m0 b8
def Eh (j:ℕ) (dO:C4) (a:F) (zt zl zh:ℕ) (i:W F) (h:Y) (m0:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b _ f _ _ g ih e d =>
   AA (ih (b::e) (oQ d b.s0))
    (AA (ih (b::e) (oQ d b.s0)) true (dO a b i e g (oQ zt b.tt)))
    (beq (oQ (oQ d f) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) j))
  h m0 b8
def Ew (i ls:ℕ) (dA dO:C4) (a:F) (zt zl zh:ℕ) (h:W F) (j:Y) (m0:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b _ e _ q d ih g f =>
   AA
    (AA
     (AA (ih (b::g) (oQ f b.s0)) true
      (AA false (dO a b h g d (oQ zt b.tt))
       (beq (oQ (oQ f e) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
     true
     (AA
      (AA
       (AA false (dA a b h g d (aQ zt b.tt))
        (beq (oQ (oQ f e) (aQ (aQ zl b.lo) (xor (aQ zl b.lo) (aQ zh b.hi)))) i))
       false (ble (aQ zt b.tt) ls))
      false (ble b.tt ls)))
    (AA (Eh i dO a zt zl zh h d (b::g) (oQ f b.s0)) true
     (AA false (dO a b h g d (oQ zt b.tt))
      (beq (oQ (oQ f e) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
    (ble q ls))
  j m0 b8
def Fa (g ls:ℕ) (dA dO:C4) (l1:Y) (d:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q e ih f d =>
   AA
    (AA (ih (a2::f) (oQ d a2.s0)) true
     (AA (Ew g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Ey g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    false (ble q ls))
  l1 d b8
def Ez (g:ℕ) (dA dO:C4) (l1:Y) (d:W F) (b8:ℕ):ac :=
 Y.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s0)) true (Z7 g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d b8
def O8 (m d kR pz:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac):C4 :=
 fun a b k l j tt =>
  let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (t6 tt a b k l j fun s1 s0 dup q slr =>
    let g:=aQ a.lo b.lo;let i:=aQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    o2 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kX nw.tt e m (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def P0 (k n d kR pz:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac):C4 :=
 fun a b l m j tt =>
  let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (t8 k tt a b l m j fun s1 s0 dup q slr =>
    let g:=oQ a.lo b.lo;let i:=oQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    o3 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kX nw.tt e n (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def V1 (l d g kR ls pz:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac) (sl:Y):ac :=
 let dA:=O8 d g kR pz kX
 let dO:=P0 l d g kR pz kX
 AA
  (Y.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ h _ =>
    AA
     (r8 ls
      (fun a b _ _ j e i k f tt =>
       AA false (dA a b i k f tt) (beq (oQ (oQ j e) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) d))
      (fun a b _ _ j e i k f tt =>
       AA false (dO a b i k f tt) (beq (oQ (oQ j e) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) d))
      sl)
     (AA (Fa d ls dA dO h [a] a.s0) true (Z7 d dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   sl)
  (Ez d dA dO sl [] 0) (beq ls 0)
def Q5 (d kR pz:ℕ) (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b _ _ k l j tt =>
  let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (t6 tt a b k l j fun s1 s0 dup q slr =>
    let g:=aQ a.lo b.lo;let i:=aQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    o2 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kZ nw.tt e (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def Q7 (k d kR pz:ℕ) (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b _ _ l m j tt =>
  let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (t8 k tt a b l m j fun s1 s0 dup q slr =>
    let g:=oQ a.lo b.lo;let i:=oQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    o3 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kZ nw.tt e (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def Dm (n e kR:ℕ) (kY:ℕ->ℕ->ℕ->Y->ac)
  (a b d:F) (lY:ℕ) (l m:W F) (i:Y) (tt p k o f:ℕ):ac :=
 let h:=sub p d.c
 AA false
  (let g:=aQ k f;let j:=xor f g
   AA false
    (AA false
     (t6 tt a b l m i fun s1 s0 dup q slr =>
      o2 kR tt k o g f j a b fun nw =>
       let ks1:=oQ d.s1 s1;let ks0:=oQ d.s0 s0
       let kdup:=oQ dup (aQ d.s1 s1);let kq:=oQ d.tt q
       AG (motive:=fun _=>ac) false
        (fun h _=>kY nw.tt h (oQ nw.s0 ks0) (.cons nw ks1 ks0 kdup (oQ nw.tt kq) (.cons d s1 s0 dup kq slr)))
        (add h 1))
     (H5 n g f j d l m i))
    (s7 n lY g j d.s0 d.a0))
  (beq (aQ h e) e)
def Du (o n e kR:ℕ) (kY:ℕ->ℕ->ℕ->Y->ac)
  (a b d:F) (lY:ℕ) (l m:W F) (i:Y) (tt r k p f:ℕ):ac :=
 let h:=sub r d.c
 AA false
  (let g:=aQ k f;let j:=xor f g
   AA false
    (AA false
     (t8 o tt a b l m i fun s1 s0 dup q slr =>
      o3 kR tt k p g f j a b fun nw =>
       let ks1:=oQ d.s1 s1;let ks0:=oQ d.s0 s0
       let kdup:=oQ dup (aQ d.s1 s1);let kq:=oQ d.tt q
       AG (motive:=fun _=>ac) false
        (fun h _=>kY nw.tt h (oQ nw.s0 ks0) (.cons nw ks1 ks0 kdup (oQ nw.tt kq) (.cons d s1 s0 dup kq slr)))
        (add h 1))
     (H5 n g f j d l m i))
    (s7 n lY g j d.s0 d.a0))
  (beq (aQ h e) e)
def Kr (h e kR:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac)
  (a b:F) (m n:W F) (j:Y) (tt l i k f:ℕ):ac :=
 let d:=sub (sub l a.c) b.c
 AA false
  (let g:=aQ i f
   AA false
    (t6 tt a b m n j fun s1 s0 dup q slr =>
     o2 kR tt i k g f (xor f g) a b fun nw =>
      let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
      let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
      AG (motive:=fun _=>ac) false
       (fun d _=>kX nw.tt d h (.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))))
       (add d 1))
    (beq (oQ h g) h))
  (beq (aQ d e) e)
def Kv (k h e kR:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac)
  (a b:F) (n o:W F) (j:Y) (tt m i l f:ℕ):ac :=
 let d:=sub (sub m a.c) b.c
 AA false
  (let g:=aQ i f
   AA false
    (t8 k tt a b n o j fun s1 s0 dup q slr =>
     o3 kR tt i l g f (xor f g) a b fun nw =>
      let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
      let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
      AG (motive:=fun _=>ac) false
       (fun d _=>kX nw.tt d h (.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))))
       (add d 1))
    (beq (oQ h g) h))
  (beq (aQ d e) e)
def I1 (j d kR pz:ℕ) (l:ac)
  (kX:ℕ->ℕ->ℕ->Y->ac) (kY:ℕ->ℕ->ℕ->Y->ac) (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b r p m n h tt =>
  let f:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (let i:=aQ a.lo b.lo;let k:=aQ a.hi b.hi;let e:=xor i k
    let lY:=oQ r p;let g:=oQ lY e
    AA
     (AA
      (AA
       (AA false (Kr j d kR kX a b m n h tt f i k e) l)
       true
       (AA false (Dm j d kR kY a b b lY m n h tt f i k e) (beq (oQ g b.s1) j)))
      true
      (AA false (Dm j d kR kY a b a lY m n h tt f i k e) (beq (oQ g a.s1) j)))
     true
     (AA false
      (t6 tt a b m n h fun s1 s0 dup q slr =>
       let o:=aQ i e
       o2 kR tt i k o e (xor e o) a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun f _=>kZ nw.tt f (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add f 1))
      (beq g j)))
   (beq (aQ f d) d)
def I3 (i k d kR pz:ℕ) (m:ac)
  (kX:ℕ->ℕ->ℕ->Y->ac) (kY:ℕ->ℕ->ℕ->Y->ac) (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b s r n o h tt =>
  let f:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (let j:=oQ a.lo b.lo;let l:=oQ a.hi b.hi;let e:=xor j l
    let lY:=oQ s r;let g:=oQ lY e
    AA
     (AA
      (AA
       (AA false (Kv i k d kR kX a b n o h tt f j l e) m)
       true
       (AA false (Du i k d kR kY a b b lY n o h tt f j l e) (beq (oQ g b.s1) k)))
      true
      (AA false (Du i k d kR kY a b a lY n o h tt f j l e) (beq (oQ g a.s1) k)))
     true
     (AA false
      (t8 i tt a b n o h fun s1 s0 dup q slr =>
       let p:=aQ j e
       o3 kR tt j l p e (xor e p) a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun f _=>kZ nw.tt f (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add f 1))
      (beq g k)))
   (beq (aQ f d) d)
def El (k d kR pz:ℕ) (kY:ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b p m n o h tt =>
  let g:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (let i:=aQ a.lo b.lo;let l:=aQ a.hi b.hi;let e:=xor i l
    let f:=aQ i e;let j:=xor e f;let lY:=oQ p m
    AA false
     (AA false
      (t6 tt a b n o h fun s1 s0 dup q slr =>
       o2 kR tt i l f e j a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun g _=>kY nw.tt g (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add g 1))
      (D7 k f e j n o h))
     (AA (beq (oQ lY j) k) true (beq (oQ lY f) k)))
   (beq (aQ g d) d)
def Eo (p k d kR pz:ℕ) (kY:ℕ->ℕ->ℕ->Y->ac):d4 :=
 fun a b r m n o h tt =>
  let g:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (let i:=oQ a.lo b.lo;let l:=oQ a.hi b.hi;let e:=xor i l
    let f:=aQ i e;let j:=xor e f;let lY:=oQ r m
    AA false
     (AA false
      (t8 p tt a b n o h fun s1 s0 dup q slr =>
       o3 kR tt i l f e j a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun g _=>kY nw.tt g (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add g 1))
      (D7 k f e j n o h))
     (AA (beq (oQ lY j) k) true (beq (oQ lY f) k)))
   (beq (aQ g d) d)
def V6 (z l d kR ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac) (kY:ℕ->ℕ->ℕ->Y->ac) (sl:Y):ac :=
 let bOneG (y:ac) (a b:F) (p i r j:ℕ) (m n:W F) (f:Y) (tt e t w:ℕ):ac :=
  let g:=xor t w;let h:=aQ t g;let s:=oQ (oQ r j) h
  let x (o:ℕ) (k:F->ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
   AA
    (t6 tt a b m n f fun s1 s0 dup q slr =>
     o2 kR tt t w h g o a b fun nw=>k nw s1 s0 dup q slr)
    (t8 z tt a b m n f fun s1 s0 dup q slr =>
     o3 kR tt t w h g o a b fun nw=>k nw s1 s0 dup q slr)
    y
  AA
   (AA
    (AA false
     (let u:=sub e b.c
      AA false (x (xor g h) fun nw s1 s0 dup q slr =>
       let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
       AG (motive:=fun _=>ac) false (fun u _=>kX nw.tt u l (.cons nw bs1 bs0 bdup (oQ nw.tt bq) (.cons b s1 s0 dup bq slr))) (add u 1))
       (beq (aQ u d) d))
     (beq (oQ s b.s0) l))
    true
    (AA false
     (let v:=sub e a.c
      AA false (x (xor g h) fun nw s1 s0 dup q slr =>
       let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
       AG (motive:=fun _=>ac) false (fun v _=>kX nw.tt v l (.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr))) (add v 1))
       (beq (aQ v d) d))
     (beq (oQ s a.s0) l)))
   true
   (let lY:=oQ p i
    AA false
     (let o:=xor g h
     AA false
      (AA false
       (x o fun nw s1 s0 dup q slr =>
        AG (motive:=fun _=>ac) false (fun e _=>kY nw.tt e (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr)) (add e 1))
       (D7 l h g o m n f))
      (AA (beq (oQ lY o) l) true (beq (oQ lY h) l)))
     (beq (oQ lY g) l))
 r8 ls
  (fun a b p i r j m n f tt =>
   let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
   AA false (bOneG false a b p i r j m n f tt e (aQ a.lo b.lo) (aQ a.hi b.hi)) (beq (aQ e d) d))
  (fun a b p i r j m n f tt =>
   let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
   AA false (bOneG true a b p i r j m n f tt e (oQ a.lo b.lo) (oQ a.hi b.hi)) (beq (aQ e d) d))
  sl
def Z2 (x n d kR sz:ℕ) (kU lX:ac)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (w:ac) (a b:F) (y t:ℕ) (u v:W F) (o:Y) (tt g l r:ℕ):ac :=
 let h:=xor l r;let f:=oQ (oQ y t) h
 let m (k:F->ℕ->ℕ->ℕ->ℕ->Y->ac):ac :=
  let p:=aQ l h;let s:=xor h p
  AA
   (t6 tt a b u v o fun s1 s0 dup q slr =>
    o2 kR tt l r p h s a b fun nw=>k nw s1 s0 dup q slr)
   (t8 x tt a b u v o fun s1 s0 dup q slr =>
    o3 kR tt l r p h s a b fun nw=>k nw s1 s0 dup q slr)
   w
 AA
  (AA
   (AA
    (let e:=sub (sub g a.c) b.c
     AA false
      (m fun nw s1 s0 dup q slr =>
       let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
       let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
       let ndup:=oQ abdup (aQ nw.s1 abs1)
       let nsl:=Y.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))
       AG (motive:=fun _=>ac) false (fun e _ =>
        AA (AA (kP nw.tt e (succ sz) (oQ nw.s0 abs0) nsl) (kZ nw.tt e (oQ nw.s0 abs0) ndup nsl) lX)
         (AA false (kY nw.tt e (oQ nw.s0 abs0) nsl) (O7 n nsl)) kU) (add e 1))
      (beq (aQ e d) d))
    true
    (AA false
     (let i:=sub g b.c
      AA false
       (m fun nw s1 s0 dup q slr =>
        let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
        let ndup:=oQ bdup (aQ nw.s1 bs1)
        let nsl:=Y.cons nw bs1 bs0 bdup (oQ nw.tt bq) (.cons b s1 s0 dup bq slr)
        AG (motive:=fun _=>ac) false (fun i _ =>
         AA (kP nw.tt i sz (oQ nw.s0 bs0) nsl) (kZ nw.tt i (oQ nw.s0 bs0) ndup nsl) kU) (add i 1))
       (beq (aQ i d) d))
     (beq (oQ f b.s1) n)))
   true
   (AA false
    (let j:=sub g a.c
     AA false
      (m fun nw s1 s0 dup q slr =>
       let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
       let ndup:=oQ adup (aQ nw.s1 as1)
       let nsl:=Y.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)
       AG (motive:=fun _=>ac) false (fun j _ =>
        AA (kP nw.tt j sz (oQ nw.s0 as0) nsl) (kZ nw.tt j (oQ nw.s0 as0) ndup nsl) kU) (add j 1))
      (beq (aQ j d) d))
    (beq (oQ f a.s1) n)))
  true
  (AA false
   (m fun nw s1 s0 dup q slr =>
    AG (motive:=fun _=>ac) false (fun g _ =>
     kP nw.tt g (sub sz 1) (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr)) (add g 1))
   (beq f n))
def Y6 (f e d kR kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac) (kY:ℕ->ℕ->ℕ->Y->ac) (sl:Y):ac :=
 AA
  (Y1 f e d kQ ls pz kX sl)
  true
  (AA
   (Z3 e ls (El e d kR pz kY) (Eo f e d kR pz kY) sl)
   (V6 f e d kR ls pz kX kY sl)
   (beq kQ e))
def Y7 (f e d kR kQ dup ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (sl:Y):ac :=
 let hA:=Q5 d kR pz kZ
 let hO:=Q7 f d kR pz kZ
 AA
  (Y2 f e d kQ ls pz kX kY sl)
  true
  (AA
   (let kA:=I1 e d kR pz false kX kY kZ
    let kO:=I3 f e d kR pz false kX kY kZ
    AG (motive:=fun _=>ac) false (fun g _=>Ce g
     (o7 ls kA kO sl)
     (fun v1=>Ei e ls v1 hA hO kA kO sl)
     (fun v1 v2=>Ej e ls v1 v2 hA hO kA kO sl)
     (Z3 e ls hA hO sl)
     sl) (add (xor e dup) 1))
   (o7 ls
    (I1 e d kR pz true kX kY kZ)
    (I3 f e d kR pz true kX kY kZ) sl)
   (beq kQ e))
def K3 (h l d kR kT sz ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  (sl:Y):ac :=
 let kU:=beq (succ (succ sz)) kT
 let lX:=beq (succ (succ (succ sz))) kT
 AA
  (Y3 h l d sz kU lX ls pz kY kZ kP sl)
  true
  (o7 ls
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
    AA false (Z2 h l d kR sz kU lX kY kZ kP false a b j e i k g tt f (aQ a.lo b.lo) (aQ a.hi b.hi)) (beq (aQ f d) d))
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
    AA false (Z2 h l d kR sz kU lX kY kZ kP true a b j e i k g tt f (oQ a.lo b.lo) (oQ a.hi b.hi)) (beq (aQ f d) d))
   sl)
structure Mg where
 fTight:ℕ->ℕ->ℕ->Y->ac
 fD0   :ℕ->ℕ->ℕ->Y->ac
 fD1   :ℕ->ℕ->ℕ->ℕ->Y->ac
 fD2   :ℕ->ℕ->ℕ->ℕ->Y->ac
def d9 (e d g h f:ℕ):ℕ->Mg :=
 let kR:=rQ f 5
 AG (motive:=fun _=>Mg)
  ⟨fun _ _ _ sl=>F4 e d g sl,
   fun _ _ _ sl=>F4 e d g sl,
   fun _ _ _ _ sl=>F4 e d g sl,
   fun _ _ _ _ sl=>F4 e d g sl⟩
  (fun m ih =>
   let nk:=succ (succ m)
   let kT:=succ nk
   ⟨fun ls pz kQ sl=>AA false (V1 e h f kR ls pz ih.fTight sl) (beq kQ h),
    fun ls pz kQ sl=>Y6 e h f kR kQ ls pz ih.fTight ih.fD0 sl,
    fun ls pz kQ dup sl=>Y7 e h f kR kQ dup ls pz ih.fTight ih.fD0 ih.fD1 sl,
    fun ls pz sz _ sl =>
     AA (K3 e h f kR kT sz ls pz ih.fD0 ih.fD1 ih.fD2 sl)
      true (AA false (P1 d sl) (beq sz 1))⟩)
def c6 (f d e h g:ℕ) (k ls pz:ℕ) (ws:W F):ac :=
 AG (motive:=fun _=>ac) (g8 d ws)
  (fun k0 _=>AG (motive:=fun _=>ac) (v4 d e ws)
   (fun k1 _=>AG (motive:=fun _=>ac) (x5 f d e ws)
    (fun m _ =>
     let r4:=d9 f d e h g (succ m)
     let sz:=Z8 ws
     let kT:=succ (succ (succ m))
     AA
      (AA false
       (Eq ws fun _ kQ dup _ sl =>
        AA
         (AA
          (AA (r4.fD2 ls pz sz kQ sl) (r4.fD1 ls pz kQ dup sl) (beq (succ sz) kT))
          (r4.fD0 ls pz kQ sl) (beq sz kT))
         (r4.fTight ls pz kQ sl) (beq sz (succ kT)))
       (ble sz (succ kT)))
      true (g8 d ws))
    k1) k0) k
def v0 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F):W e7 :=
 if chkT then (if AD (b5 false c) d then [⟨ls,pz,c⟩] else [])
 else if chkS then (if f5 d c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def l8 (t f e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F)
  (a b:F) (sa sb pmCut:ℕ) (r s:W F) (g:ac):W e7 :=
 let tt:=if g then AF a.tt b.tt else AE a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let j:=if g then AI pz (AF (AE a.b b.nc) (AE b.b a.nc))
       else AI pz (AF (AE a.a b.nc) (AE b.a a.nc))
 if !AD (AE j e) e then [] else
 if !(if g then F3 t tt ws else E8 tt ws) then [] else
 let x:=if g then AE a.a b.a else AF a.a b.a
 let y:=if g then AF a.b b.b else AE a.b b.b
 let zc:=AF x y
 let kR:=Nat.shiftRight e 5
 let znc:=AK kR zc
 let n:=if g then AF a.lo b.lo else AE a.lo b.lo
 let o:=if g then AF a.hi b.hi else AE a.hi b.hi
 let k:=AK n o
 let i:=AE n k
 let l:=AK k i
 let nw:F:=⟨tt,n,o,i,k,l,x,y,zc,znc⟩
 let other:=AF pmCut (b5 d s)
 let h:=AF other (if d then k else i)
 (if AQ (AI sz 1) kT&&AD h f &&
   (!(d&&AD sz kT)||(AD (AF other i) f||AD (AF other l) f))
  then v0 f false (d&&AD sz kT) tt j (nw::r) else []) ++
 (let q:=AI j a.c
  if AQ sz kT&&AD (AE q e) e &&
   ((d&&AD sz kT)||AD (AF h sa) f) &&
   (!(d&&AD (AJ sz) kT)||s7 f other i l a.s0 a.a0)
  then v0 f (d&&AD sz kT) (d&&AD (AJ sz) kT) tt q (nw::a::r) else []) ++
 (let p:=AI j b.c
  if AQ sz kT&&AD (AE p e) e &&
   ((d&&AD sz kT)||AD (AF h sb) f) &&
   (!(d&&AD (AJ sz) kT)||s7 f other i l b.s0 b.a0)
  then v0 f (d&&AD sz kT) (d&&AD (AJ sz) kT) tt p (nw::b::r) else []) ++
 (let m:=AI (AI j a.c) b.c
  if AQ (AJ sz) kT&&AD (AE m e) e
  then v0 f (d&&AD (AJ sz) kT) (d&&AD (AJ (AJ sz)) kT) tt m (nw::a::b::r) else [])
def B7 (g h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F) (a:F) (sa:ℕ) (i:W F) :
  W F->W F->ℕ->W e7
 | [],_,_=>[]
 | b::f,j,pmCut =>
  let sb:=b9 d b
  let r:=a7 i j f
  l8 g h e d kT sz ls pz ws a b sa sb pmCut r f false ++
  l8 g h e d kT sz ls pz ws a b sa sb pmCut r f true ++
  B7 g h e d kT sz ls pz ws a sa i f (b::j) (AF pmCut sb)
def o9 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W e7
 | [],_,_=>[]
 | a::rest,g,preCut =>
  let sa:=b9 d a
  B7 f h e d kT sz ls pz ws a sa g rest [] preCut ++
  o9 f h e d kT sz ls pz ws rest (a::g) (AF preCut sa)
def u9 (g f e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F) (a:F) (preCut:ℕ) (r k:W F):W e7 :=
 let tt:=AK g a.tt
 if !l9 ls a.tt tt then [] else
 let h:=AI pz a.c
 if !AD (AE h e) e then [] else
 if !k4 g tt ws then [] else
 let l:=AK f a.lo
 let m:=AK f a.hi
 let nw:F:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let other:=AF preCut (b5 d k)
 let i:=AF other (if d then a.s1 else a.a0)
 (if AQ sz kT &&
   ((d&&AD sz kT)||AD i f) &&
   (!(d&&AD (AJ sz) kT)||(AD (AF other a.a0) f||AD (AF other a.s0) f))
  then v0 f (d&&AD sz kT) (d&&AD (AJ sz) kT) tt h (nw::r) else []) ++
 (let j:=AI h a.c
  if AQ (AJ sz) kT&&AD (AE j e) e
  then v0 f (d&&AD (AJ sz) kT) (d&&AD (AJ (AJ sz)) kT) tt j (nw::a::r) else [])
def q3 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W e7
 | [],_,_=>[]
 | a::post,g,preCut =>
  u9 f h e d kT sz ls pz ws a preCut (g.reverse++post) post ++
  q3 f h e d kT sz ls pz ws post (a::g) (AF preCut (b9 d a))
def m2 (e f d:ℕ) (nk:ℕ) (st0:e7):W e7 :=
 let sz:=Z8 st0.ws
 let kT:=AJ nk
 if AD sz (AJ kT) then
  if AD (b5 false st0.ws) f then o9 e f d false kT sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  o9 e f d true kT sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  q3 e f d true kT sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma W6 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma E4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F) (f:e7->ac) :
  (v0 d chkT chkS ls pz c).any f =
   if chkT then (AD (b5 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (f5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold v0;cases chkT<;>cases chkS<;>cases AD (b5 false c) d<;>cases f5 d c<;>simp
lemma Cn (f a b:F)(d e c:W F):b5 false (f::a::b::a7 d e c)=oQ (a5 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[a7,g2,g3,i8,j6,b9,d5];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b5 false d).testBit r<;>cases (b5 false e).testBit r<;>cases (b5 false c).testBit r<;>rfl
lemma H6 (f a:F)(d e c:W F):b5 false (f::a::a7 d e c)=oQ (oQ (oQ (oQ (a5 d) (a5 e)) (a5 c)) f.s0) a.s0:=by
 simp only[a7,g2,g3,i8,j6,b9,d5];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b5 false d).testBit r<;>cases (b5 false e).testBit r<;>cases (b5 false c).testBit r<;>rfl
lemma v9 {x:F}{c m r:W F}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[ck,ct] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[be,h.1] using this,by simpa using h.2⟩
lemma o5 {c a b z:ℕ}(h:i3 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (Y0 ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma K2 {c a b z:ℕ}(h:c < z):i3 c a b z=true:=(Y0 ..).mpr (inr (inr (inr h)))
lemma Lq {c a b z:ℕ}(h:b=c):i3 c a b z=true:=(Y0 ..).mpr (inr (inr (inl h)))
lemma Ur (q v i:ℕ)(d:ac)(e sz ls pz:ℕ)(ws:W F)(a:F)(l:W F)(P:e7->ac):∀ j g,(B7 q v i d e sz ls pz ws a (b9 d a) l j g (oQ (b5 d l) (b5 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:ac,(l8 q v i d e sz ls pz ws a b (b9 d a) (b9 d b) (oQ (b5 d l) (b5 d (o++g))) (a7 l (o++g) c) c t).any P=true:=by have z:∀ (p m:W F) (b:F),oQ (oQ (b5 d p) (b5 d m)) (b9 d b)=oQ (b5 d p) (b5 d (b::m)):=fun p m b=>by{change (b5 d p|||b5 d m)|||b9 d b=b5 d p|||(b9 d b|||b5 d m);rw[bl,bm (b5 d m) (b9 d b)]};intro j;induction j with | nil=>intro _;simp only[B7,any_nil,ae,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[B7,any_append,af,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,bd] using s,t,by simpa[bd] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases v9 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[bd] using y⟩}}}
lemma H3 (p r j:ℕ)(d:ac)(i sz ls pz:ℕ)(ws:W F)(P:e7->ac):∀ l f,(o9 p r j d i sz ls pz ws l f (b5 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:ac,(l8 p r j d i sz ls pz ws a b (b9 d a) (b9 d b) (oQ (b5 d (m++f)) (b5 d g)) (a7 (m++f) g c) c o).any P=true:=by have q:∀ (x:F) (v:W F),oQ (b5 d v) (b9 d x)=b5 d (x::v):=fun x v=>bm _ _;have h0:∀ f:W F,b5 d f=oQ (b5 d f) (b5 d []):=fun f=>by{change b5 d f=b5 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[o9,any_nil,ae,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[o9,any_append,af,q,ih (a::f)];rw[h0 f,Ur];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,bd] using congrArg (a::·) e,o,by simpa[bd] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases v9 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ct] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[bd] using t⟩}}}
lemma K7 (x:F)(c:W F):oQ (a6 c) x.s1=a6 (x::c):=bm _ _
lemma R0 (x:F)(c:W F):oQ (a5 c) x.s0=a5 (x::c):=bm _ _
lemma x7 (p m:W F)(x:F):oQ (oQ (a6 p) (a6 m)) x.s1=oQ (a6 p) (a6 (x::m)):=by change (a6 p|||a6 m)|||x.s1=a6 p|||(x.s1|||a6 m);rw[bl,bm (a6 m) x.s1]
lemma x6 (p m:W F)(x:F):oQ (oQ (a5 p) (a5 m)) x.s0=oQ (a5 p) (a5 (x::m)):=by change (a5 p|||a5 m)|||x.s0=a5 p|||(x.s0|||a5 m);rw[bl,bm (a5 m) x.s0]
lemma Z6 (p:W F):a6 p=oQ (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma Z5 (p:W F):a5 p=oQ (a5 p) (a5 []):=by change a5 p=a5 p|||0;simp
lemma zF (a:F):a.s1=a6 [a]:=by change a.s1=a.s1|||0;simp
lemma zE (a:F):a.s0=a5 [a]:=by change a.s0=a.s0|||0;simp
lemma F5 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (db d)] at h;cases h
lemma x0 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma g4 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma Y4 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
lemma w9 (c t:ac):AA false t c=(c&&t):=by cases c<;>rfl
abbrev c5 (guard:ℕ) (isOr:ac) (a b:F):F :=
 let tt:=if isOr then oQ a.tt b.tt else aQ a.tt b.tt
 let lo:=if isOr then oQ a.lo b.lo else aQ a.lo b.lo
 let hi:=if isOr then oQ a.hi b.hi else aQ a.hi b.hi
 let s1:=xor lo hi
 let s0:=aQ lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then aQ a.a b.a else oQ a.a b.a
 let yb:=if isOr then oQ a.b b.b else aQ a.b b.b
 let zc:=oQ xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (rQ guard 5) zc⟩
lemma E1 (g d e i f m ls pz:ℕ) (ws:W F) (h:ws.length=m+3) :
  (d9 g d e i f m).fTight ls pz (a5 ws) (U ws)=c6 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact V5 g d e ws
 | succ m =>
  have hg:g8 d ws=false:=by
   rw[I7];cases ws with
   | nil=>simp at h
   | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have j:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);unfold c6;dsimp only;rw[I8,x4,hg,j,k]
lemma y4 (g d e i f m ls pz:ℕ) (ws:W F) (h:ws.length=m+2) :
  (d9 g d e i f m).fD0 ls pz (a5 ws) (U ws)=c6 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact V5 g d e ws
 | succ m =>
  have hg:g8 d ws=false:=by
   rw[I7];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have k:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq ws.length (succ (succ (succ (succ m))))=false:=g4 (by omega);have l:beq ws.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold c6;dsimp only;rw[I8,x4,hg,k,j,l]
lemma E3 (g d e i f m ls pz:ℕ) (ws:W F) (h:ws.length=m+1) :
  (d9 g d e i f m).fD1 ls pz (a5 ws) (a9 ws) (U ws)=c6 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact V5 g d e ws
 | succ m =>
  have hg:g8 d ws=false:=by
   rw[I7];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have l:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=false:=g4 (by omega);have j:beq ws.length (succ (succ (succ m)))=false:=g4 (by omega);have n:beq (succ ws.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold c6;dsimp only;rw[I8,x4,hg,l,k,j,n]
lemma I4 (g d e i f m ls pz:ℕ) (ws:W F) (h:ws.length<=m) :
  (d9 g d e i f m).fD2 ls pz ws.length (a5 ws) (U ws)=c6 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact V5 g d e ws
 | succ m =>
  have o:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq ws.length (succ (succ (succ (succ m))))=false:=g4 (by omega);have k:beq ws.length (succ (succ (succ m)))=false:=g4 (by omega);have j:beq (succ ws.length) (succ (succ (succ m)))=false:=g4 (by omega);unfold c6;dsimp only;rw[I8,x4,o,l,k,j];dsimp only
  by_cases h1:ws.length=1
  . have n:beq ws.length 1=true:=beq_eq.mpr h1
    change AA (motive:=fun _=>ac) _ true (AA (motive:=fun _=>ac) false (P1 d (U ws)) (beq ws.length 1)) =
        AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (AA (motive:=fun _=>ac) false (P1 d (U ws)) (beq ws.length 1))) true (g8 d ws)
    rw[n];dsimp only;rw[Db d h1]
    cases g8 d ws<;>rfl
  . have n:beq ws.length 1=false:=g4 h1
    have hg:g8 d ws=false:=by
     rw[I7];cases ws with
     | nil=>rfl
     | cons _ tl=>cases tl with | nil=>exact absurd rfl h1 | cons _ _=>simp
    rw[hg]
lemma v8 (o:ℕ) (k2:W F) (y v:m3) :
  let S1 p m:=oQ (a6 p) (a6 m)
  let S0 p m:=oQ (a5 p) (a5 m)
  let Hit a b e c d :=
   (i3 o a.tt b.tt (aQ a.tt b.tt)=true /\
    y a b (S1 e c) (a6 d) (S0 e c) (a5 d) e c (U d) (aQ a.tt b.tt)=true) \/
   (i3 o a.tt b.tt (oQ a.tt b.tt)=true /\
    v a b (S1 e c) (a6 d) (S0 e c) (a5 d) e c (U d) (oQ a.tt b.tt)=true)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (r8 o y v (U k2)=true->Ex) /\
  ((k2.map F.tt).Nodup->Ex->r8 o y v (U k2)=true):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ X a c b d,f=X.reverse++a::(c.reverse++b::d)/\Hit a b (X++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨X,_,_,_,_,hr,_⟩;cases X<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[bd] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[be,bd] using c1,by simpa[bd] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨X,r1,c,b,d,hr,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[bd] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[be,bd] using c1,by simpa[bd] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o)->(y3 y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[y3,U,d2]
  | cons b d ih =>
   intro c o0;unfold y3 at ih ⊢;dsimp only[U];rw[e8,e8,af,af,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) o0];have hp:∀ t,i3 o a.tt b.tt t=true:=fun t=>(Y0 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(N8 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N8,U,d2]
  | cons b d ih =>
   intro c g l e1;unfold N8 at ih ⊢;dsimp only[U];rw[e8,af,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) g l e1];apply or_congr_left;simp only[k5,bG,Hit,S1,S0];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,af,Lq (beq_eq.mp e4),true_and]
   . simp only[e4,ae,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (oQ a.tt b.tt) o
     . simp only[ae,↓reduceIte,K2 (F5 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (o5 i g l e2) (Nat.not_lt.mpr (le_trans (H8 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ae,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (o5 i g l e2) (Nat.not_lt.mpr (le_trans (H8 a.tt b.tt) e1))
       . exact absurd (o5 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(N7 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N7,U,d2]
  | cons b d ih =>
   intro c g l e3;unfold N7 at ih ⊢;dsimp only[U];rw[e8,e8,af,af,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i3 o a.tt b.tt (oQ a.tt b.tt)=true:=K2 (lt_of_lt_of_le e3 (V2 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k5];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,Lq (beq_eq.mp e4),true_and]
   . simp only[e4,ae,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases A7:ble b.tt o
     . simp only[ae,↓reduceIte];cases l1:ble (aQ a.tt b.tt) o
       . simp only[ae,↓reduceIte,K2 (F5 l1),true_and]
       . simp only[↓reduceIte,ae,false_iff];rintro ⟨i,_⟩;exact absurd (o5 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ae,false_iff];rintro ⟨i,_⟩;exact absurd (o5 i g l e2) (Nat.not_lt.mpr (le_trans (Cp a.tt b.tt) (ble_eq.mp A7)))
 have t2:∀ a e f c,
   (D0 o v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D0 o v a e (U f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D0;simp only[U];constructor
   . intro h;cases c3:ble (oQ a.tt (oQ b.tt (e0 d))) o
     . simp only[c3,e8,af,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[k5] at h1;cases q:ble (oQ a.tt b.tt) o
         . simp only[q,ae,↓reduceIte] at h1;exact inr ⟨K2 (F5 q),h1⟩
         . simp only[q,↓reduceIte,ae] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[x7,x6] at h2;exact inr (ih1 h2)
     . simp only[c3,k5,ae] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < oQ a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (o5 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (H8 a.tt c2.tt) e1))
      . exact o5 i g l (b1 c2 b2)
     have c3:ble (oQ a.tt (oQ b.tt (e0 d))) o=false:=x0 (lt_of_lt_of_le m0 (Wu b2));simp only[c3,e8,af];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[k5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (o5 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (H8 a.tt b.tt) e1))
       . simp only[x0 (o5 i g l (b1 b (by simp))),ae,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[x7,x6];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (C3 v a e (U f) c (S1 e c) (S0 e c)=true <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (a6 d) (S0 e (m1++c)) (a5 d) e (m1++c) (U d) (oQ a.tt b.tt)=true):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[C3,U,ae,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold C3 at ih ⊢;dsimp only[U];rw[e8,af];dsimp only[S1,S0];rw[x7,x6,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[be,bd] using c1,by simpa[S1,S0,bd] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,bd] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (C9 o y v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->C9 o y v a e (U f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:F,i3 o a.tt x.tt (oQ a.tt x.tt)=true:=fun x=>K2 (lt_of_lt_of_le e3 (V2 a.tt x.tt));unfold C9;simp only[U];constructor
   . intro h;cases c3:ble (oQ b.tt (e0 d)) o
     . simp only[c3,e8,af,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[k5] at h1;cases A7:ble b.tt o
         . simp only[A7,ae,↓reduceIte] at h1;cases l1:ble (aQ a.tt b.tt) o
           . simp only[l1,ae,↓reduceIte] at h1;exact inl ⟨K2 (F5 l1),h1⟩
           . simp only[l1,↓reduceIte,ae] at h1
         . simp only[A7,↓reduceIte,ae] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[x7,x6] at h3;exact inr (ih1 h3)
     . simp only[c3,e8,af,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[x7,x6] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (oQ b.tt (e0 d)) o
     . simp only[e8,af];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[k5];have s1:=o5 i g l (b1 b (by simp));simp only[x0 (lt_of_lt_of_le s1 (Cp a.tt b.tt)),x0 s1,ae,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[x7,x6];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Ke b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (a6 j) (S0 e (m1++c)) (a5 j) e (m1++c) (U j) (oQ a.tt c2.tt)=true:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (o5 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cp a.tt c2.tt) hble_b'))
        . exact h2
       simp only[e8,af];rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[x7,x6];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[bd] using o1⟩
 have w0:∀ f r,o=0->(D1 y v (U f) r (a6 r) (a5 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[D1,U,d1]
  | cons a a1 ih=>intro r o0;unfold D1 at ih ⊢;dsimp only[U];rw[e8,af,b0,K7,R0,ih (a::r) o0,Z6 r,Z5 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(N0 o y v (U f) r (a6 r) (a5 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[N0,U,d1]
  | cons a a1 ih =>
   intro r g;unfold N0 at ih ⊢;dsimp only[U];rw[e8,af,b0,K7,R0,ih (a::r) g,Z6 r,Z5 r,k5];apply or_congr_left;by_cases h4:beq a.tt o=true
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ae,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (F5 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (D2 o y v (U f) r (a6 r) (a5 r)=true->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->D2 o y v (U f) r (a6 r) (a5 r)=true):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D2;simp only[U];constructor
   . intro h;cases c3:ble (oQ a2.tt (e0 a0)) o
     . simp only[c3,e8,af,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Z6 r,Z5 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (F5 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[K7,R0] at h2;exact inr (ih1 h2)
     . simp only[c3,k5,ae] at h
   . intro b1 l0;obtain ⟨X,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (oQ a2.tt (e0 a0)) o=false:=by
      apply x0;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (o5 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (H8 r1.tt c2.tt) (Ke k0))
      . exact lt_of_lt_of_le (o5 i g (b1 r1 k0) (b1 c2 k3)) (Wv k0 k3)
     simp only[c3,e8,af];rcases (b0 a2 a0 r).mp ⟨X,r1,c,c2,j,hr,hh⟩ with s2 | s0
     . left;rw[Z6 r,Z5 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (F5 q)).2 (fun z hz=>b1 z (by simp[hz])) s2
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) s2
     . right;rw[K7,R0];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AH]
 unfold r8;rw[k5];by_cases h0:beq o 0=true
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ae,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[U];rw[k5];by_cases h4:beq a.tt o=true
    . simp only[h4,↓reduceIte];rw[e8,af,<- r0,b0,zF,zE];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨u,n⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ u),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (n (fun z hz k=>(bf.mp u2).1 (ay.mpr ⟨z,hz,k.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ae,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma n7 (ls:ℕ) (hA hO:d4) (ws:W F) :
  o7 ls hA hO (U ws) =
  r8 ls (fun a b X s1 _ _ e h f tt=>hA a b X s1 e h f tt)
         (fun a b X s1 _ _ e h f tt=>hO a b X s1 e h f tt) (U ws):=by
 let fA:m3:=fun a b X s1 _ _ e h f tt=>hA a b X s1 e h f tt;let fO:m3:=fun a b X s1 _ _ e h f tt=>hO a b X s1 e h f tt
 have hF:∀ a e d m X b8,i4 hA hO a e (U d) m X=y3 fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[i4,y3,U] at ih ⊢;rw[ih]
 have hL:∀ a e d m X b8,Iw ls hA hO a e (U d) m X=N8 ls fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Iw,N8,U] at ih ⊢;rw[ih]
 have hG:∀ a e d m X b8,Iv ls hA hO a e (U d) m X=N7 ls fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Iv,N7,U] at ih ⊢;rw[ih]
 have n:∀ a e d m X b8,k6 ls hO a e (U d) m X=D0 ls fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[k6,D0,U] at ih ⊢;rw[ih]
 have i:∀ a e d m X b8,C2 hO a e (U d) m X=C3 fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[C2,C3,U] at ih ⊢;rw[ih]
 have o:∀ a e d m X b8,j3 ls hA hO a e (U d) m X=C9 ls fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[j3,C9,U] at ih ⊢;rw[ih,i]
 have l:∀ d e X b8,z6 hA hO (U d) e X=D1 fA fO (U d) e X b8:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[z6,D1,U] at ih ⊢;rw[ih,hF]
 have k:∀ d e X b8,R2 ls hA hO (U d) e X=N0 ls fA fO (U d) e X b8:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[R2,N0,U] at ih ⊢;rw[ih,hG,hL,hF]
 have j:∀ d e X b8,z7 ls hA hO (U d) e X=D2 ls fA fO (U d) e X b8:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[z7,D2,U] at ih ⊢;rw[ih,o,n]
 unfold o7 r8;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt ls;exact k (a::q) [] 0 0;dsimp only;rw[j q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact l ws [] 0 0
lemma B0 (nx cond d:ac):AA (motive:=fun _=>ac) nx (AA nx true d) cond=AA (motive:=fun _=>ac) nx true (AA false d cond):=by
 cases cond<;>cases d<;>cases nx<;>rfl
lemma Jo (nx b c:ac):AA (motive:=fun _=>ac) (AA nx true c) nx b=AA (motive:=fun _=>ac) nx true (AA c false b):=by
 cases b<;>cases c<;>cases nx<;>rfl
abbrev f2 (m60:ℕ) (isOr:ac) (h:d4):d4 :=
 fun a b X s1 pre mid post tt=>AA false (h a b X s1 pre mid post tt) (beq (oQ (oQ X s1) (xor (AA (aQ a.lo b.lo) (oQ a.lo b.lo) isOr) (AA (aQ a.hi b.hi) (oQ a.hi b.hi) isOr))) m60)
abbrev v5 (m60 v1:ℕ) (isOr:ac) (h k:d4):d4 :=
 fun a b X s1 pre mid post tt=>AA (AA (f2 m60 isOr h a b X s1 pre mid post tt) (k a b X s1 pre mid post tt) (beq b.tt v1)) (k a b X s1 pre mid post tt) (beq a.tt v1)
abbrev q2 (m60 v1 v2:ℕ) (isOr:ac) (h k:d4):d4 :=
 fun a b X s1 pre mid post tt=>AA (AA (f2 m60 isOr h a b X s1 pre mid post tt) (AA (f2 m60 isOr h a b X s1 pre mid post tt) (k a b X s1 pre mid post tt) (beq b.tt v1)) (beq a.tt v2)) (AA (f2 m60 isOr h a b X s1 pre mid post tt) (k a b X s1 pre mid post tt) (beq b.tt v2)) (beq a.tt v1)
lemma Q8 (ls:ℕ) (a:F) (gA1 gO1 gA2 gO2:d4) (f d m:W F) (X:ℕ)
  (h1:∀ b p s e c q t,gA1 a b p s e c q t=gA2 a b p s e c q t)
  (h2:∀ b p s e c q t,gO1 a b p s e c q t=gO2 a b p s e c q t) :
  (i4 gA1 gO1 a f (U d) m X=i4 gA2 gO2 a f (U d) m X) /\
  (k6 ls gO1 a f (U d) m X=k6 ls gO2 a f (U d) m X) /\
  (j3 ls gA1 gO1 a f (U d) m X=j3 ls gA2 gO2 a f (U d) m X):=by
 have cF:∀ d m X,i4 gA1 gO1 a f (U d) m X=i4 gA2 gO2 a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[i4,U] at ih ⊢;rw[ih,h1,h2]
 have cLN:∀ d m X,k6 ls gO1 a f (U d) m X=k6 ls gO2 a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[k6,U] at ih ⊢;rw[ih,h2]
 have cGNo:∀ d m X,C2 gO1 a f (U d) m X=C2 gO2 a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[C2,U] at ih ⊢;rw[ih,h2]
 have cGN:∀ d m X,j3 ls gA1 gO1 a f (U d) m X=j3 ls gA2 gO2 a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[j3,U] at ih ⊢;rw[ih,cGNo,h1,h2]
 exact ⟨cF d m X,cLN d m X,cGN d m X⟩
lemma I5 (e ls:ℕ) (hA hO:d4) (a:F) (f d m:W F) (X:ℕ) :
  (A0 e hA hO a a.tt a.lo a.hi f (U d) m X=i4 (f2 e false hA) (f2 e true hO) a f (U d) m X) /\
  (K9 e ls hO a a.tt a.lo a.hi f (U d) m X=k6 ls (f2 e true hO) a f (U d) m X) /\
  (K8 e ls hA hO a a.tt a.lo a.hi f (U d) m X=j3 ls (f2 e false hA) (f2 e true hO) a f (U d) m X):=by
 have cF:∀ d m X,A0 e hA hO a a.tt a.lo a.hi f (U d) m X=i4 (f2 e false hA) (f2 e true hO) a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[A0,i4,U,f2] at ih ⊢;rw[ih,B0]
 have cLN:∀ d m X,K9 e ls hO a a.tt a.lo a.hi f (U d) m X=k6 ls (f2 e true hO) a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[K9,k6,U,f2] at ih ⊢;rw[ih,B0,Jo]
 have cGNo:∀ d m X,Y9 e hO a a.tt a.lo a.hi f (U d) m X=C2 (f2 e true hO) a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Y9,C2,U,f2] at ih ⊢;rw[ih,B0]
 have cGN:∀ d m X,K8 e ls hA hO a a.tt a.lo a.hi f (U d) m X=j3 ls (f2 e false hA) (f2 e true hO) a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[K8,j3,U,f2] at ih ⊢;rw[ih,cGNo,B0,B0]
 exact ⟨cF d m X,cLN d m X,cGN d m X⟩
lemma X5 (e ls:ℕ) (hA hO:d4) (ws:W F) :
  Z3 e ls hA hO (U ws)=o7 ls (f2 e false hA) (f2 e true hO) (U ws):=by
 have j:∀ d f X,Fc e hA hO (U d) f X=z6 (f2 e false hA) (f2 e true hO) (U d) f X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fc,z6,U] at ih ⊢;rw[ih,(I5 e ls hA hO a _ g [] _).1]
 have i:∀ d f X,Fd e ls hA hO (U d) f X=R2 ls (f2 e false hA) (f2 e true hO) (U d) f X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fd,R2,U] at ih ⊢;rw[ih,(I5 e ls hA hO a _ g [] _).1];rfl
 have h:∀ d f X,Fe e ls hA hO (U d) f X=z7 ls (f2 e false hA) (f2 e true hO) (U d) f X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fe,z7,U] at ih ⊢;rw[ih,(I5 e ls hA hO a _ g [] _).2.1,(I5 e ls hA hO a _ g [] _).2.2]
 unfold Z3 o7;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt ls;exact i (a::q) [] 0;dsimp only;rw[h q [a] a.s1,(I5 e ls hA hO a [] q [] 0).1]
 . exact j ws [] 0
lemma Cy (h ls v:ℕ) (hA hO kA kO:d4) (a:F) (f d m:W F) (X:ℕ) :
  let gA:d4:=fun x b pm s e c q t=>AA (f2 h false hA x b pm s e c q t) (kA x b pm s e c q t) (beq b.tt v)
  let gO:d4:=fun x b pm s e c q t=>AA (f2 h true hO x b pm s e c q t) (kO x b pm s e c q t) (beq b.tt v)
  (s9 h v hA hO kA kO a a.tt a.lo a.hi f (U d) m X=i4 gA gO a f (U d) m X) /\
  (F7 h ls v hO kO a a.tt a.lo a.hi f (U d) m X=k6 ls gO a f (U d) m X) /\
  (z5 h ls v hA hO kA kO a a.tt a.lo a.hi f (U d) m X=j3 ls gA gO a f (U d) m X):=by
 intro gA gO
 have hF:∀ d m X,s9 h v hA hO kA kO a a.tt a.lo a.hi f (U d) m X=i4 gA gO a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[s9,i4,U,gA,gO,f2] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[e8,Bool.or_assoc]
 have i:∀ d m X,z5 h ls v hA hO kA kO a a.tt a.lo a.hi f (U d) m X=j3 ls gA gO a f (U d) m X:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih =>
   intros;dsimp only[z5,j3,U,gA,gO,f2] at ih ⊢;rw[ih]
   cases ble (oQ b.tt (e0 g)) ls;cases beq b.tt v<;>cases ble b.tt ls<;>cases ble (aQ a.tt b.tt) ls<;>simp only[e8,Bool.or_assoc];rfl
 exact ⟨hF d m X,rfl,i d m X⟩
lemma Kx (f ls v1 v2:ℕ) (hA hO kA kO:d4) (ws:W F) :
  Ej f ls v1 v2 hA hO kA kO (U ws)=o7 ls (q2 f v1 v2 false hA kA) (q2 f v1 v2 true hO kO) (U ws):=by
 set fA:=q2 f v1 v2 false hA kA;set fO:=q2 f v1 v2 true hO kO
 have hC:∀ a e d X,
   (beq a.tt v1=false->beq a.tt v2=false->A0 f hA hO a a.tt a.lo a.hi e (U d) [] X=i4 fA fO a e (U d) [] X/\K9 f ls hO a a.tt a.lo a.hi e (U d) [] X=k6 ls fO a e (U d) [] X/\K8 f ls hA hO a a.tt a.lo a.hi e (U d) [] X=j3 ls fA fO a e (U d) [] X) /\
   (beq a.tt v1=false->beq a.tt v2=true->s9 f v1 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=i4 fA fO a e (U d) [] X/\F7 f ls v1 hO kO a a.tt a.lo a.hi e (U d) [] X=k6 ls fO a e (U d) [] X/\z5 f ls v1 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=j3 ls fA fO a e (U d) [] X) /\
   (beq a.tt v1=true->s9 f v2 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=i4 fA fO a e (U d) [] X/\F7 f ls v2 hO kO a a.tt a.lo a.hi e (U d) [] X=k6 ls fO a e (U d) [] X/\z5 f ls v2 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=j3 ls fA fO a e (U d) [] X):=fun a e d X =>
  ⟨fun h1 h2=>let hd:=I5 f ls hA hO a e d [] X;let hc:=Q8 ls a _ _ fA fO e d [] X (fun _ _ _ _ _ _ _=>by dsimp only[fA,q2];rw[h1,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,q2];rw[h1,h2]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1 h2=>let hd:=Cy f ls v1 hA hO kA kO a e d [] X;let hc:=Q8 ls a _ _ fA fO e d [] X (fun _ _ _ _ _ _ _=>by dsimp only[fA,q2];rw[h1,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,q2];rw[h1,h2]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1=>let hd:=Cy f ls v2 hA hO kA kO a e d [] X;let hc:=Q8 ls a _ _ fA fO e d [] X (fun _ _ _ _ _ _ _=>by dsimp only[fA,q2];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,q2];rw[h1]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩⟩
 have i:∀ d e X,Eu f v1 v2 hA hO kA kO (U d) e X=z6 fA fO (U d) e X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Eu,z6,U] at ih ⊢;rw[ih];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[(hC a _ g _).1 h1 h2 |>.1];rw[(hC a _ g _).2.1 h1 h2 |>.1];rw[(hC a _ g _).2.2 h1 |>.1]
 have h:∀ d e X,Ev f ls v1 v2 hA hO kA kO (U d) e X=z7 ls fA fO (U d) e X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ev,z7,U] at ih ⊢;rw[ih];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[((hC a _ g _).1 h1 h2).2.1,((hC a _ g _).1 h1 h2).2.2];rw[((hC a _ g _).2.1 h1 h2).2.1,((hC a _ g _).2.1 h1 h2).2.2];rw[((hC a _ g _).2.2 h1).2.1,((hC a _ g _).2.2 h1).2.2]
 unfold Ej o7;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt ls;rfl;dsimp only;rw[h q [a] a.s1];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[(hC a [] q 0).1 h1 h2 |>.1];rw[(hC a [] q 0).2.1 h1 h2 |>.1];rw[(hC a [] q 0).2.2 h1 |>.1]
 . exact i ws [] 0
lemma Kw (f ls v1:ℕ) (hA hO kA kO:d4) (ws:W F) :
  Ei f ls v1 hA hO kA kO (U ws)=o7 ls (v5 f v1 false hA kA) (v5 f v1 true hO kO) (U ws):=by
 set fA:=v5 f v1 false hA kA;set fO:=v5 f v1 true hO kO
 have hC:∀ a e d X,
   (beq a.tt v1=false->s9 f v1 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=i4 fA fO a e (U d) [] X/\F7 f ls v1 hO kO a a.tt a.lo a.hi e (U d) [] X=k6 ls fO a e (U d) [] X/\z5 f ls v1 hA hO kA kO a a.tt a.lo a.hi e (U d) [] X=j3 ls fA fO a e (U d) [] X) /\
   (beq a.tt v1=true->i4 kA kO a e (U d) [] X=i4 fA fO a e (U d) [] X/\k6 ls kO a e (U d) [] X=k6 ls fO a e (U d) [] X/\j3 ls kA kO a e (U d) [] X=j3 ls fA fO a e (U d) [] X):=fun a e d X =>
  ⟨fun h1=>let hd:=Cy f ls v1 hA hO kA kO a e d [] X;let hc:=Q8 ls a _ _ fA fO e d [] X (fun _ _ _ _ _ _ _=>by dsimp only[fA,v5];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,v5];rw[h1]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1=>Q8 ls a kA kO fA fO e d [] X (fun _ _ _ _ _ _ _=>by dsimp only[fA,v5];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,v5];rw[h1])⟩
 have i:∀ d e X,Es f v1 hA hO kA kO (U d) e X=z6 fA fO (U d) e X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Es,z6,U] at ih ⊢;rw[ih];cases h1:beq a.tt v1;rw[(hC a _ g _).1 h1 |>.1];rw[(hC a _ g _).2 h1 |>.1]
 have h:∀ d e X,Et f ls v1 hA hO kA kO (U d) e X=z7 ls fA fO (U d) e X:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Et,z7,U] at ih ⊢;rw[ih];cases h1:beq a.tt v1;rw[((hC a _ g _).1 h1).2.1,((hC a _ g _).1 h1).2.2];rw[((hC a _ g _).2 h1).2.1,((hC a _ g _).2 h1).2.2]
 unfold Ei o7;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt ls;rfl;dsimp only;rw[h q [a] a.s1];cases h1:beq a.tt v1;rw[(hC a [] q 0).1 h1 |>.1];rw[(hC a [] q 0).2 h1 |>.1]
 . exact i ws [] 0
lemma Jh (n f j kR ls pz:ℕ) (kX:ℕ->ℕ->ℕ->Y->ac) (ws:W F) :
  V1 n f j kR ls pz kX (U ws) =
  r8 ls
   (fun a b _ _ k h e l i tt=>AA false (O8 f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f))
   (fun a b _ _ k h e l i tt=>AA false (P0 n f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f))
   (U ws):=by
 let dA:=O8 f j kR pz kX;let dO:=P0 n f j kR pz kX;let fA:m3:=fun a b _ _ k h e l i tt=>AA false (dA a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f);let fO:m3:=fun a b _ _ k h e l i tt=>AA false (dO a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f)
 have hF:∀ a e d m X b8,Z7 f dA dO a a.tt a.lo a.hi e (U d) m b8=y3 fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Z7,y3,U] at ih ⊢;rw[ih]
 have s:∀ a e d m X b8,Ey f ls dO a a.tt a.lo a.hi e (U d) m b8=D0 ls fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Ey,D0,U] at ih ⊢;rw[ih,B0,Jo]
 have o:∀ a e d m X b8,Eh f dO a a.tt a.lo a.hi e (U d) m b8=C3 fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Eh,C3,U] at ih ⊢;rw[ih,B0]
 have t:∀ a e d m X b8,Ew f ls dA dO a a.tt a.lo a.hi e (U d) m b8=C9 ls fA fO a e (U d) m X b8:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Ew,C9,U] at ih ⊢;rw[ih,o]
 have r:∀ d e X b8,Ez f dA dO (U d) e b8=D1 fA fO (U d) e X b8:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ez,D1,U] at ih ⊢;rw[ih,hF]
 have p:∀ d e X b8,Fa f ls dA dO (U d) e b8=D2 ls fA fO (U d) e X b8:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fa,D2,U] at ih ⊢;rw[ih,t,s]
 unfold V1 r8;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt ls;rfl;dsimp only;rw[p q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact r ws [] 0 0
lemma Ju (i j g kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac):∀ f e,
  V8 i j g kQ ls pz kX (U f) e (a5 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   beq (oQ kQ a.s1) j=true /\
   V7 i j g ls pz kX a (d++e) (a5 (d++e)) (a5 post1) (U post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[V8,U,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold V8 at ih ⊢;dsimp only[U];rw[B0,e8,af,R0,ih (a::e)];constructor
  . rintro (h1 | ⟨d,a',post1,hr,hc,hh⟩)
    . obtain ⟨hc,hh⟩:=Yd h1;exact ⟨[],a,tl,rfl,hc,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,hc,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hc,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Ye hc hh)
    . exact inr ⟨l3,a',post1,c1,hc,by simpa[bd] using hh⟩
lemma Jz (d i f ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->Y->ac) {ws g e:W F} {a:F}
  (h:ws=g.reverse++a::e) :
  V7 d i f ls pz kX a g (a5 g) (a5 e) (U e) =
  (let tt:=xor d a.tt;let j:=sub pz a.c;let baseZ0:=oQ (oQ (a5 g) (a5 e)) a.a0
   let r:=g.reverse++e
   let nw:F:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   beq baseZ0 i&&l9 ls a.tt tt&&beq (aQ j f) f&&k4 d tt ws &&
   kX tt j (a5 (nw::r)) (U (nw::r))):=by
 have hc:(ws.map F.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(g.map F.tt).contains (xor d a.tt)||(e.map F.tt).contains (xor d a.tt)):=by
  have k:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[k];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor d a.tt)==a.tt<;>cases (g.map F.tt).contains (xor d a.tt)<;>cases (e.map F.tt).contains (xor d a.tt)<;>rfl
 unfold V7 k4;dsimp only;rw[Q2,N9,K5,hc];simp only[a7,AZ,cr,BZ,CE,br]
 cases beq (oQ (oQ (a5 g) (a5 e)) a.a0) i <;>
 cases l9 ls a.tt (xor d a.tt)<;>cases beq (aQ (sub pz a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (g.map F.tt).contains (xor d a.tt)<;>cases (e.map F.tt).contains (xor d a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . rfl
lemma Jv (i j g kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->Y->ac):∀ f e,
  W0 i j g kQ ls pz kX kY (U f) e (a6 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   V9 i j g kQ ls pz kX kY a (d++e) (a6 (d++e)) (a6 post1) (U post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[W0,U,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold W0 at ih ⊢;dsimp only[U];rw[e8,af,K7,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma Ka (e g i kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->Y->ac) {ws f d:W F} {a:F}
  (h:ws=f.reverse++a::d) :
  V9 e g i kQ ls pz kX kY a f (a6 f) (a6 d) (U d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (a6 f) (a6 d)
   let r:=f.reverse++d
   let nw:F:=⟨tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   l9 ls a.tt tt&&beq (aQ j i) i&&k4 e tt ws &&
   ((beq (oQ lY a.s1) g&&(beq (oQ lY a.a0) g||beq (oQ lY a.s0) g) &&
    f5 g (nw::r)&&kY tt j (a5 (nw::r)) (U (nw::r))) ||
   (beq (oQ kQ a.a0) g&&beq (aQ (sub j a.c) i) i &&
    kX tt (sub j a.c) g (U (nw::a::r))))):=by
 have hc:(ws.map F.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map F.tt).contains (xor e a.tt)||(d.map F.tt).contains (xor e a.tt)):=by
  have l:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[l];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor e a.tt)==a.tt<;>cases (f.map F.tt).contains (xor e a.tt)<;>cases (d.map F.tt).contains (xor e a.tt)<;>rfl
 let nw0:F:=⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have m:D7 g a.a0 a.s1 a.s0 f [] (U d)=f5 g (nw0::(f.reverse++d)):=by
  simpa[a7,nw0] using Ch g nw0 f [] d
 unfold V9 k4;dsimp only;simp only[Q2,N9,K5,hc,m];simp only[a7,AZ,cr,BZ,CE,br]
 cases l9 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) i) i <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map F.tt).contains (xor e a.tt)<;>cases (d.map F.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj,e8,w9,bs,br]
 . have hs1:oQ a.s1 (a6 (f.reverse++d))=a6 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (a5 (f.reverse++d))=a5 (a::(f.reverse++d)):=rfl
   have k:oQ (a9 (f.reverse++d)) (aQ a.s1 (a6 (f.reverse++d)))=a9 (a::(f.reverse++d)):=by
    rw[<- q9];change a9 _|||(a.s1&&&c4 _)=(a.s1&&&c4 _)|||a9 _;exact bm _ _
   have hq:oQ a.tt (e0 (f.reverse++d))=e0 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,k,hq,nw0]
   cases beq (oQ (oQ (a6 f) (a6 d)) a.s1) g <;>
   cases beq (oQ (oQ (a6 f) (a6 d)) a.a0) g <;>
   cases beq (oQ (oQ (a6 f) (a6 d)) a.s0) g <;>
   cases f5 g (⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(f.reverse++d)) <;>
   cases beq (oQ kQ a.a0) g <;>
   cases beq (aQ (sub (sub pz a.c) a.c) i) i <;>
   simp only[bs,al,br,ao,CH,ak,CA]<;>rfl
lemma Jw (i j g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->Y->ac):∀ f e,
  W2 i j g sz kU lX ls pz kY kZ kP (U f) e (a6 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   W1 i j g sz kU lX ls pz kY kZ kP a (d++e) (a6 (d++e)) (a6 post1) (U post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[W2,U,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold W2 at ih ⊢;dsimp only[U];rw[e8,af,K7,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma Kb (e i g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->Y->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->Y->ac)
  {ws f d:W F} {a:F} (h:ws=f.reverse++a::d) :
  W1 e i g sz kU lX ls pz kY kZ kP a f (a6 f) (a6 d) (U d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (a6 f) (a6 d)
   let r:=f.reverse++d
   let nw:F:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   l9 ls a.tt tt&&beq (aQ j g) g&&k4 e tt ws &&
   ((beq (oQ lY a.s1) i &&
    (if kU then kZ tt j (a5 (nw::r)) (a9 (nw::r)) (U (nw::r))
    else kP tt j sz (a5 (nw::r)) (U (nw::r)))) ||
   (beq (aQ (sub j a.c) g) g &&
    (if kU then f5 i (nw::a::r)&&kY tt (sub j a.c) (a5 (nw::a::r)) (U (nw::a::r))
    else if lX then kZ tt (sub j a.c) (a5 (nw::a::r)) (a9 (nw::a::r)) (U (nw::a::r))
    else kP tt (sub j a.c) (succ sz) (a5 (nw::a::r)) (U (nw::a::r)))))):=by
 have hc:(ws.map F.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map F.tt).contains (xor e a.tt)||(d.map F.tt).contains (xor e a.tt)):=by
  have m:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[m];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor e a.tt)==a.tt<;>cases (f.map F.tt).contains (xor e a.tt)<;>cases (d.map F.tt).contains (xor e a.tt)<;>rfl
 let nw0:F:=⟨xor e a.tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have n:H5 i a.a0 a.s1 a.s0 a f [] (U d)=f5 i (nw0::a::(f.reverse++d)):=by
  simpa[a7,nw0] using Ci i nw0 a f [] d
 unfold W1 k4;dsimp only;rw[Q2,N9,K5,hc,n];simp only[a7,AZ,cr,BZ,CE,br]
 cases l9 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) g) g <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map F.tt).contains (xor e a.tt)<;>cases (d.map F.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . have hs1:oQ a.s1 (a6 (f.reverse++d))=a6 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (a5 (f.reverse++d))=a5 (a::(f.reverse++d)):=rfl
   have l:oQ (a9 (f.reverse++d)) (aQ a.s1 (a6 (f.reverse++d)))=a9 (a::(f.reverse++d)):=by
    rw[<- q9];change a9 _|||(a.s1&&&c4 _)=(a.s1&&&c4 _)|||a9 _;exact bm _ _
   have k:oQ (a9 (a::(f.reverse++d))) (aQ a.s1 (a6 (a::(f.reverse++d))))=a9 (nw0::a::(f.reverse++d)):=by
    rw[<- q9];change a9 _|||(a.s1&&&c4 _)=(a.s1&&&c4 _)|||a9 _;exact bm _ _
   have hq:oQ a.tt (e0 (f.reverse++d))=e0 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,l,k,hq,e8,w9]
   cases kU<;>cases lX<;>cases beq (oQ (oQ (a6 f) (a6 d)) a.s1) i <;>
   cases beq (aQ (sub (sub pz a.c) a.c) g) g<;>simp only[al,ak,ao,↓reduceIte,ae]<;>rfl
lemma w3 {e f d:W F}:oQ (oQ (a6 e) (a6 f)) (a6 d)=a6 (a7 e f d):=by
 simp only[a7,J8,i8,j6,d5,bl]
lemma u4 {e f d:W F}:oQ (oQ (a5 e) (a5 f)) (a5 d)=a5 (a7 e f d):=by
 simp only[a7,g2,i8,j6,d5,bl]
def h9 (pz:ℕ) (d:ac) (a b:F):ℕ :=
 if d then sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc)) else sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
def g9 (f e:ℕ) (d:ac) (a b:F) (ws:W F):ac :=
 if d then F3 f (c5 e d a b).tt ws else E8 (c5 e d a b).tt ws
lemma Mh (a1 a2 a3 a4 b1 b2 b3 b4:ac) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) :
 (a1||(a2||(a3||a4)))=(((b1||b2)||b3)||b4):=by subst h1 h2 h3 h4;ac_rfl
lemma B3 (w:F) (r:W F):Y.cons w (a6 r) (a5 r) (a9 r) (oQ w.tt (e0 r)) (U r)=U (w::r):=rfl
lemma Kk (w x:F) (r:W F):oQ (oQ (a9 r) (aQ x.s1 (a6 r))) (aQ w.s1 (oQ x.s1 (a6 r)))=a9 (w::x::r):=by
 change oQ (oQ (a9 r) (aQ x.s1 (a6 r))) (aQ w.s1 (a6 (x::r)))=_;rw[r3,r3]
lemma Xn (w a b:F) (r:W F) :
  oQ (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (oQ b.s1 (a6 r)))) (aQ w.s1 (oQ a.s1 (oQ b.s1 (a6 r))))=a9 (w::a::b::r):=by
 change oQ (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (a6 (b::r)))) (aQ w.s1 (a6 (a::b::r)))=_;rw[r3,r3,r3]
lemma K0 {ws e f d:W F} {a b:F} (h:ws=e.reverse++a::(f.reverse++b::d)) :
 (a7 e f d).length+2=ws.length:=by rw[h];unfold a7;simp only[length_append,AO,bg];omega
lemma I0 (nw x:F) (r:W F) :
  Y.cons nw (oQ x.s1 (a6 r)) (oQ x.s0 (a5 r)) (oQ (a9 r) (aQ x.s1 (a6 r))) (oQ nw.tt (oQ x.tt (e0 r)))
   (Y.cons x (a6 r) (a5 r) (a9 r) (oQ x.tt (e0 r)) (U r))=U (nw::x::r):=by simp only[U,r3];rfl
lemma Kf (nw a b:F) (r:W F) :
  Y.cons nw (oQ a.s1 (oQ b.s1 (a6 r))) (oQ a.s0 (oQ b.s0 (a5 r)))
   (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (oQ b.s1 (a6 r)))) (oQ nw.tt (oQ a.tt (oQ b.tt (e0 r))))
   (Y.cons a (oQ b.s1 (a6 r)) (oQ b.s0 (a5 r)) (oQ (a9 r) (aQ b.s1 (a6 r))) (oQ a.tt (oQ b.tt (e0 r)))
    (Y.cons b (a6 r) (a5 r) (a9 r) (oQ b.tt (e0 r)) (U r)))=U (nw::a::b::r):=by
 have h1:oQ (a9 r) (aQ b.s1 (a6 r))=a9 (b::r):=r3 b r;have h2:oQ (a9 (b::r)) (aQ a.s1 (oQ b.s1 (a6 r)))=a9 (a::b::r):=r3 a (b::r);simp only[h1,h2];rfl
lemma Vo {d:ℕ} {w x:F} {r:W F} (h:beq (oQ (oQ (a5 r) w.s0) x.s0) d=true):a5 (w::x::r)=d:=by
 rw[<- beq_eq.mp h];change _|||(x.s0|||a5 _)=(a5 _|||_)|||x.s0;rw[bm x.s0 (a5 _),<- bl,bm _ (a5 _)]
lemma Do {g d e i f m ls pz sz:ℕ} {r:W F} (hl:r.length=sz) (hle:sz<=m+1) :
  AA ((d9 g d e i f m).fD2 ls pz sz (a5 r) (U r))
       ((d9 g d e i f m).fD1 ls pz (a5 r) (a9 r) (U r)) (beq (succ (succ sz)) (succ (succ (succ m)))) =
  c6 g d e i f (m+2) ls pz r:=by
 cases hk:beq (succ (succ sz)) (succ (succ (succ m)))
 . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hk;cases hk
   rw[<- hl];exact I4 g d e i f m ls pz r (by omega)
 . have:=beq_eq.mp hk;exact E3 g d e i f m ls pz r (by omega)
lemma Md (l f:ℕ) (e:ac) {ws g h d:W F} {a b:F}
  (p:ws=g.reverse++a::(h.reverse++b::d)) (k:F->ℕ->ℕ->ℕ->ℕ->Y->ac) :
  (let j:=if e then oQ a.lo b.lo else aQ a.lo b.lo
   let n:=if e then oQ a.hi b.hi else aQ a.hi b.hi
   let i:=xor j n;let m:=aQ j i;let o:=xor i m
   let tt:=if e then oQ a.tt b.tt else aQ a.tt b.tt
   AA (t6 tt a b g h (U d) fun s1 s0 dup q slr=>o2 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr)
    (t8 l tt a b g h (U d) fun s1 s0 dup q slr=>o3 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr) e) =
  (g9 l f e a b ws &&
   k (c5 f e a b) (a6 (a7 g h d)) (a5 (a7 g h d)) (a9 (a7 g h d)) (e0 (a7 g h d)) (U (a7 g h d))):=by
 cases e
 . simp only[g9,c5,o2,ae,↓reduceIte];rw[O1 _ p]
 . simp only[g9,c5,o3,↓reduceIte];rw[O3 _ _ p]
lemma Vq (ls:ℕ) (ws:W F) (y v:m3) (P:ac->F->F->W F->ac)
  (h:∀ g e a f b d,ws=e.reverse++a::(f.reverse++b::d) ->
   (if g then v else y) a b (oQ (a6 e) (a6 f)) (a6 d) (oQ (a5 e) (a5 f)) (a5 d) e f (U d) (if g then oQ a.tt b.tt else aQ a.tt b.tt)=P g a b (a7 e f d)) :
  let Ex:=∃ e a f b d,ws=e.reverse++a::(f.reverse++b::d)/\∃ g:ac,i3 ls a.tt b.tt (if g then oQ a.tt b.tt else aQ a.tt b.tt)=true/\P g a b (a7 e f d)=true
  (r8 ls y v (U ws)=true->Ex)/\((ws.map F.tt).Nodup->Ex->r8 ls y v (U ws)=true):=by
 intro Ex;have ⟨h1,h2⟩:=v8 ls ws y v;constructor
 . intro hr;obtain ⟨e,a,f,b,d,hs,hh⟩:=h1 hr;refine ⟨e,a,f,b,d,hs,?_⟩;rcases hh with ⟨hp,hy⟩ | ⟨hp,hv⟩
   . exact ⟨false,hp,(h false e a f b d hs).symm.trans hy⟩
   . exact ⟨true,hp,(h true e a f b d hs).symm.trans hv⟩
 . intro hnd ⟨e,a,f,b,d,hs,g,hp,hr⟩;apply h2 hnd;refine ⟨e,a,f,b,d,hs,?_⟩
   cases g
   . exact inl ⟨hp,(h false e a f b d hs).trans hr⟩
   . exact inr ⟨hp,(h true e a f b d hs).trans hr⟩
def P3 (g f h j d m pz:ℕ) (e:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d e a b;let i:=h9 pz e a b
 beq (oQ (a5 r) nw.s0) j&&beq (aQ i d) d&&g9 g d e a b ws &&
 c6 g f h j d (m+2) nw.tt i (nw::r)
def E5 (h g i e d m pz:ℕ) (f:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d f a b;let j:=h9 pz f a b;let o1:=a6 r
 beq (oQ o1 nw.s1) e&&beq (aQ j d) d&&(beq (oQ o1 nw.s0) e||beq (oQ o1 nw.a0) e) &&
 f5 e (nw::r)&&g9 h d f a b ws&&c6 h g i e d (m+2) nw.tt j (nw::r)
def y6 (h e g f d m pz:ℕ) (j:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d j a b;let i:=h9 pz j a b;let o1:=a6 r;let b0:=oQ (a5 r) nw.s0;let fr:=g9 h d j a b ws
 beq (aQ i d) d &&
 ((beq (oQ o1 nw.s1) f&&(beq (oQ o1 nw.s0) f||beq (oQ o1 nw.a0) f)&&f5 f (nw::r)&&fr&&c6 h e g f d (m+2) nw.tt i (nw::r)) ||
  (beq (oQ b0 a.s0) f&&beq (aQ (sub i a.c) d) d&&fr&&c6 h e g f d (m+2) nw.tt (sub i a.c) (nw::a::r)) ||
  (beq (oQ b0 b.s0) f&&beq (aQ (sub i b.c) d) d&&fr&&c6 h e g f d (m+2) nw.tt (sub i b.c) (nw::b::r)))
def m7 (g f h j d m pz:ℕ) (e:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d e a b;let i:=h9 pz e a b
 beq (oQ (a6 r) nw.s1) j&&beq (aQ i d) d&&g9 g d e a b ws &&
 c6 g f h j d (m+2) nw.tt i (nw::r)
def j7 (i f g e d m pz:ℕ) (j k:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d k a b;let h:=h9 pz k a b;let o1:=a6 r;let b1:=oQ o1 nw.s1;let fr:=g9 i d k a b ws
 beq (aQ h d) d &&
 ((beq b1 e&&fr&&c6 i f g e d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) e&&beq (aQ (sub h a.c) d) d&&s7 e o1 nw.s0 nw.a0 a.s0 a.a0&&f5 e (nw::a::r)&&fr&&c6 i f g e d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) e&&beq (aQ (sub h b.c) d) d&&s7 e o1 nw.s0 nw.a0 b.s0 b.a0&&f5 e (nw::b::r)&&fr&&c6 i f g e d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (j&&beq (aQ (sub (sub h a.c) b.c) d) d&&beq (oQ e nw.s0) e&&fr&&c6 i f g e d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)))
def Z0 (g e f i d m sz pz:ℕ) (j:ac) (a b:F) (ws r:W F):ac :=
 let nw:=c5 d j a b;let h:=h9 pz j a b;let b1:=oQ (a6 r) nw.s1;let fr:=g9 g d j a b ws
 beq (aQ h d) d &&
 ((beq b1 i&&fr&&c6 g e f i d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) i&&beq (aQ (sub h a.c) d) d&&fr&&c6 g e f i d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) i&&beq (aQ (sub h b.c) d) d&&fr&&c6 g e f i d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (beq (aQ (sub (sub h a.c) b.c) d) d&&fr &&
   (if beq (succ (succ sz)) (succ (succ (succ m))) then f5 i (nw::a::b::r)&&c6 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)
   else c6 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r))))
lemma Cz {l g j h d m pz:ℕ} (e:ac) {ws i k f:W F} {a b:F}
  (hsz:ws.length=m+4) (n:ws=i.reverse++a::(k.reverse++b::f)) :
  AA false ((if e then P0 l h d (rQ d 5) pz (d9 l g j h d m).fTight else O8 h d (rQ d 5) pz (d9 l g j h d m).fTight) a b i k (U f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (a5 i) (a5 k)) (a5 f)) (aQ (if e then oQ a.lo b.lo else aQ a.lo b.lo) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi)))) h) =
  P3 l g j h d m pz e a b ws (a7 i k f):=by
 have hr:=K0 n;have hf:=E1 l g j h d m (c5 d e a b).tt (h9 pz e a b) (c5 d e a b::a7 i k f) (by simp;omega)
 cases e
 . simp only[P3,g9,h9,c5,O8,ae,↓reduceIte] at hf ⊢;rw[u4]
   cases h1:beq (oQ (a5 (a7 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[O1 _ n];dsimp only[o2,CF];have hm:a5 (c5 d false a b::a7 i k f)=h:=(bm _ _).trans (beq_eq.mp h1);simp only[c5,ae,↓reduceIte] at hm;rw[hm] at hf;rw[B3,hf];simp
 . simp only[P3,g9,h9,c5,P0,↓reduceIte] at hf ⊢;rw[u4]
   cases h1:beq (oQ (a5 (a7 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[O3 _ _ n];dsimp only[o3,CF];have hm:a5 (c5 d true a b::a7 i k f)=h:=(bm _ _).trans (beq_eq.mp h1);simp only[c5,↓reduceIte] at hm;rw[hm] at hf;rw[B3,hf];simp
lemma O5 {k g j l d m pz:ℕ} (e:ac) {ws h i f:W F} {a b:F}
  (hsz:ws.length=m+2) (n:ws=h.reverse++a::(i.reverse++b::f)) :
  AA false ((if e then Q7 k d (rQ d 5) pz (d9 k g j l d m).fD1 else Q5 d (rQ d 5) pz (d9 k g j l d m).fD1) a b (oQ (a6 h) (a6 i)) (a6 f) h i (U f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (a6 h) (a6 i)) (a6 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) l) =
  m7 k g j l d m pz e a b ws (a7 h i f):=by
 have hr:=K0 n;have hd:=r3 (c5 d e a b) (a7 h i f);have h0:oQ (c5 d e a b).s0 (a5 (a7 h i f))=a5 (c5 d e a b::a7 h i f):=rfl;have hf:=E3 k g j l d m (c5 d e a b).tt (h9 pz e a b) (c5 d e a b::a7 h i f) (by simp;omega)
 cases e
 . simp only[m7,g9,h9,c5,Q5,ae,↓reduceIte] at hd h0 hf ⊢;rw[w3]
   cases beq (oQ (a6 (a7 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[O1 _ n];dsimp only[o2,CF];rw[hd,h0,B3,hf];simp
 . simp only[m7,g9,h9,c5,Q7,↓reduceIte] at hd h0 hf ⊢;rw[w3]
   cases beq (oQ (a6 (a7 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[O3 _ _ n];dsimp only[o3,CF];rw[hd,h0,B3,hf];simp
lemma B1 {h e f g d m pz:ℕ} (i j:ac) {ws n o k:W F} {a b:F}
  (hsz:ws.length=m+2) (z0:ws=n.reverse++a::(o.reverse++b::k)) (zd:i=true->a5 ws=g) :
  (if j then I3 h g d (rQ d 5) pz i (d9 h e f g d m).fTight (d9 h e f g d m).fD0 (d9 h e f g d m).fD1
   else I1 g d (rQ d 5) pz i (d9 h e f g d m).fTight (d9 h e f g d m).fD0 (d9 h e f g d m).fD1)
   a b (oQ (a6 n) (a6 o)) (a6 k) n o (U k) (if j then oQ a.tt b.tt else aQ a.tt b.tt) =
  j7 h e f g d m pz i j a b ws (a7 n o k):=by
 have hrl:=K0 z0;set w:=c5 d j a b;set r:=a7 n o k;set l:=h9 pz j a b;have y:=Ci g w a n o k;have x:=Ci g w b n o k;have z1:=r3 w r;have za:oQ w.s0 (a5 r)=a5 (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (a5 r))=a5 (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (a5 r))=a5 (w::b::r):=rfl;have v:=E3 h e f g d m w.tt l (w::r) (by simp;omega);have u:=y4 h e f g d m w.tt (sub l a.c) (w::a::r) (by simp;omega);have t:=y4 h e f g d m w.tt (sub l b.c) (w::b::r) (by simp;omega);have z:=B3 w r;have q:=I0 w a r;have p:=I0 w b r;have s:=Kf w a b r
 have z2:(i&&(beq (aQ (sub (sub l a.c) b.c) d) d&&(beq (oQ g w.s0) g&&(g9 h d j a b ws&&(d9 h e f g d m).fTight w.tt (sub (sub l a.c) b.c) g (U (w::a::b::r)))))) =
   (i&&beq (aQ (sub (sub l a.c) b.c) d) d&&beq (oQ g w.s0) g&&g9 h d j a b ws&&c6 h e f g d (m+2) w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by
  cases zf:i;simp;cases ze:beq (oQ g w.s0) g;simp
  have hm:a5 (w::a::b::r)=g:=by rw[g2,Cn,<- z0,zd zf];exact beq_eq.mp ze
  have hf:=E1 h e f g d m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega);rw[hm] at hf;rw[hf];ac_rfl
 cases j
 . simp only[w,r,l,j7,g9,h9,c5,I1,Dm,Kr,ae,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[w3];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,e8,w9,O1 _ z0,o2,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Mh _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
 . simp only[w,r,l,j7,g9,h9,c5,I3,Du,Kv,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[w3];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,e8,w9,O3 _ _ z0,o3,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Mh _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
lemma Cu {l g j k d m pz:ℕ} (e:ac) {ws h i f:W F} {a b:F}
  (hsz:ws.length=m+3) (q:ws=h.reverse++a::(i.reverse++b::f)) :
  AA false ((if e then Eo l k d (rQ d 5) pz (d9 l g j k d m).fD0 else El k d (rQ d 5) pz (d9 l g j k d m).fD0) a b (oQ (a6 h) (a6 i)) (a6 f) h i (U f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (a6 h) (a6 i)) (a6 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) k) =
  E5 l g j k d m pz e a b ws (a7 h i f):=by
 have hr:=K0 q;have p:=Ch k (c5 d e a b) h i f;have h0:oQ (c5 d e a b).s0 (a5 (a7 h i f))=a5 (c5 d e a b::a7 h i f):=rfl;have o:=B3 (c5 d e a b) (a7 h i f);have n:=y4 l g j k d m (c5 d e a b).tt (h9 pz e a b) (c5 d e a b::a7 h i f) (by simp;omega)
 cases e
 . simp only[E5,g9,h9,c5,El,ae,↓reduceIte] at p h0 o n ⊢;rw[w3,p,O1 _ q];simp only[o2,h0,o,n,e8,w9];ac_rfl
 . simp only[E5,g9,h9,c5,Eo,↓reduceIte] at p h0 o n ⊢;rw[w3,p,O3 _ _ q];simp only[o3,h0,o,n,e8,w9];ac_rfl
lemma Jn {f e g h d m ls pz:ℕ} {ws:W F} (hsz:ws.length=m+3) :
  let Ex:=∃ p a q b j,ws=p.reverse++a::(q.reverse++b::j)/\∃ i:ac,i3 ls a.tt b.tt (c5 d i a b).tt=true/\y6 f e g h d m pz i a b ws (a7 p q j)=true;
  (V6 f h d (rQ d 5) ls pz (d9 f e g h d m).fTight (d9 f e g h d m).fD0 (U ws)=true->Ex) /\
  ((ws.map F.tt).Nodup->Ex->V6 f h d (rQ d 5) ls pz (d9 f e g h d m).fTight (d9 f e g h d m).fD0 (U ws)=true):=by
 unfold V6;apply Vq ls ws _ _ (fun i a b r=>y6 f e g h d m pz i a b ws r);intro i p a q b j z;have:=K0 z;set w:=c5 d i a b;set r:=a7 p q j;set o:=h9 pz i a b;set fr:=g9 f d i a b ws
 have z0:∀ (x:F) (px:ℕ),AA false (AA false (fr&&(d9 f e g h d m).fTight w.tt px h (U (w::x::r))) (beq (aQ px d) d)) (beq (oQ (oQ (a5 r) w.s0) x.s0) h) =
   (beq (oQ (oQ (a5 r) w.s0) x.s0) h&&beq (aQ px d) d&&fr&&c6 f e g h d (m+2) w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (oQ (oQ (a5 r) w.s0) x.s0) h;simp;cases beq (aQ px d) d;simp
  have hf:=E1 f e g h d m w.tt px (w::x::r) (by simp;omega);rw[Vo hb] at hf;rw[hf];simp
 have y:=Ch h w p q j;have v:=z0 a (sub o a.c);have u:=z0 b (sub o b.c);have n:=y4 f e g h d m w.tt o (w::r) (by simp;omega);have s:=B3 w r;have l:=I0 w a r;have k:=I0 w b r;have h0:oQ w.s0 (a5 r)=a5 (w::r):=rfl;have t:=Md f d i z
 cases i
 . simp only[y6,w,r,o,fr,g9,h9,c5,ae,↓reduceIte] at y v u n s l k h0 t ⊢;rw[w3,u4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,e8,t,s,l,k];rw[h0,v,u,y,n];simp only[w9];ac_rfl
 . simp only[y6,w,r,o,fr,g9,h9,c5,↓reduceIte] at y v u n s l k h0 t ⊢;rw[w3,u4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,e8,t,s,l,k];rw[h0,v,u,y,n];simp only[w9];ac_rfl
lemma Dn {g e f j d m sz pz:ℕ} (i:ac) {ws n o l:W F} {a b:F}
  (hsz:ws.length=sz) (hlt:succ sz < m+3) (y:ws=n.reverse++a::(o.reverse++b::l)) :
  (let b8:=h9 pz i a b;let r5:=d9 g e f j d m
   AA false (Z2 g j d (rQ d 5) sz (beq (succ (succ sz)) (succ (succ (succ m)))) (beq (succ (succ (succ sz))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 i a b (oQ (a6 n) (a6 o)) (a6 l) n o (U l) (if i then oQ a.tt b.tt else aQ a.tt b.tt) b8 (if i then oQ a.lo b.lo else aQ a.lo b.lo) (if i then oQ a.hi b.hi else aQ a.hi b.hi)) (beq (aQ b8 d) d)) =
  Z0 g e f j d m sz pz i a b ws (a7 n o l):=by
 have hrl:=K0 y;set w:=c5 d i a b;set r:=a7 n o l;set k:=h9 pz i a b;set fr:=g9 g d i a b ws;have hD:=I4 g e f j d m w.tt k (w::r) (by simp;omega);rw[(by change _=sz - 1;simp;omega:(w::r).length=sub sz 1)] at hD;have z2:=@Do g e f j d m w.tt (sub k a.c) sz (w::a::r) (by simp;omega) (by omega);have z1:=@Do g e f j d m w.tt (sub k b.c) sz (w::b::r) (by simp;omega) (by omega)
 have u:AA (AA ((d9 g e f j d m).fD2 w.tt (sub (sub k a.c) b.c) (succ sz) (a5 (w::a::b::r)) (U (w::a::b::r))) ((d9 g e f j d m).fD1 w.tt (sub (sub k a.c) b.c) (a5 (w::a::b::r)) (a9 (w::a::b::r)) (U (w::a::b::r))) (beq (succ (succ (succ sz))) (succ (succ (succ m))))) (AA false ((d9 g e f j d m).fD0 w.tt (sub (sub k a.c) b.c) (a5 (w::a::b::r)) (U (w::a::b::r))) (O7 j (U (w::a::b::r)))) (beq (succ (succ sz)) (succ (succ (succ m)))) =
   (if beq (succ (succ sz)) (succ (succ (succ m))) then f5 j (w::a::b::r)&&c6 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r) else c6 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r)):=by
  cases hc:beq (succ (succ sz)) (succ (succ (succ m)))
  . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hc;cases hc
    simp only[ae,↓reduceIte];exact Do (by simp;omega) (by omega)
  . have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Xc,w9,y4 g e f j d m _ _ _ (by simp;omega)]
 dsimp only[Z0,Z2];rw[w3];cases beq (aQ k d) d;simp;simp only[ak,e8,Md g d i y];have x:=B3 w r;have q:=I0 w a r;have p:=I0 w b r;have s:=Kf w a b r;have za:oQ w.s0 (a5 r)=a5 (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (a5 r))=a5 (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (a5 r))=a5 (w::b::r):=rfl;have v:oQ w.s0 (oQ a.s0 (oQ b.s0 (a5 r)))=a5 (w::a::b::r):=rfl;have z0:=Kk w a r;have z:=Kk w b r;have t:=Xn w a b r;dsimp only[w,r,k,fr,c5] at hD z2 z1 u x q p s za zc zb v z0 z t ⊢;simp only[x,q,p,s,za,zc,zb,v,z0,z,t];rw[hD,z2,z1,u];simp only[w9];ac_rfl
lemma Zv (d:ac) {f g e:W F}:oQ (oQ (b5 d f) (b5 d g)) (b5 d e)=b5 d (a7 f g e):=by
 cases d;rw[<- g2,<- g2,<- g2,<- g2];exact u4
 rw[<- J8,<- J8,<- J8,<- J8];exact w3
lemma H7 (o j f:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws p q n:W F) (a b:F) (m:ac) (P:e7->ac) :
  (l8 o j f d kT sz ls pz ws a b (b9 d a) (b9 d b) (oQ (b5 d p) (b5 d q)) (a7 p q n) n m).any P=true <->
  let w:=c5 f m a b;let k:=h9 pz m a b;let r:=a7 p q n
  let oD:=b5 d r;let bD:=oQ oD (b9 d w)
  i3 ls a.tt b.tt w.tt=true/\beq (aQ k f) f=true/\g9 o f m a b ws=true /\
  ((ble (sub sz 1) kT=true/\beq bD j=true/\(!(d&&beq sz kT)||(beq (oQ oD w.s0) j||beq (oQ oD w.a0) j))=true /\
    (if d&&beq sz kT then f5 j (w::r)=true/\P ⟨w.tt,k,w::r⟩=true else P ⟨w.tt,k,w::r⟩=true)) \/
   (ble sz kT=true/\beq (aQ (sub k a.c) f) f=true/\((d&&beq sz kT)||beq (oQ bD (b9 d a)) j)=true /\
    (!(d&&beq (succ sz) kT)||s7 j oD w.s0 w.a0 a.s0 a.a0)=true /\
    (if d&&beq sz kT then beq (b5 false (w::a::r)) j=true/\P ⟨w.tt,sub k a.c,w::a::r⟩=true
     else if d&&beq (succ sz) kT then f5 j (w::a::r)=true/\P ⟨w.tt,sub k a.c,w::a::r⟩=true
     else P ⟨w.tt,sub k a.c,w::a::r⟩=true)) \/
   (ble sz kT=true/\beq (aQ (sub k b.c) f) f=true/\((d&&beq sz kT)||beq (oQ bD (b9 d b)) j)=true /\
    (!(d&&beq (succ sz) kT)||s7 j oD w.s0 w.a0 b.s0 b.a0)=true /\
    (if d&&beq sz kT then beq (b5 false (w::b::r)) j=true/\P ⟨w.tt,sub k b.c,w::b::r⟩=true
     else if d&&beq (succ sz) kT then f5 j (w::b::r)=true/\P ⟨w.tt,sub k b.c,w::b::r⟩=true
     else P ⟨w.tt,sub k b.c,w::b::r⟩=true)) \/
   (ble (succ sz) kT=true/\beq (aQ (sub (sub k a.c) b.c) f) f=true /\
    (if d&&beq (succ sz) kT then beq (b5 false (w::a::b::r)) j=true/\P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true
     else if d&&beq (succ (succ sz)) kT then f5 j (w::a::b::r)=true/\P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true
     else P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true))):=by
 dsimp only;unfold l8;have h1:∀ (c:ac) (l:W e7),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by cases c<;>simp
 have h2:∀ (c e g:ac) (i h:ℕ) (l:W F),(if c then v0 j e g i h l else []).any P=true <->
   c=true/\(if e then beq (b5 false l) j=true/\P ⟨i,h,l⟩=true else if g then f5 j l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by
  cases c<;>cases e<;>cases g<;>simp[E4]
 cases m<;>(
  simp only[c5,h9,g9,ae,↓reduceIte,h1,any_append,af,h2,Zv]
  cases d<;>simp only[b9,ae,↓reduceIte,al,ak,aj,an,ao,ah,af,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Je {i e g l d m ls pz:ℕ} {ws j k f:W F} {a b:F} (h:ac)
  (heq4:ws.length=m+4) :
  (i3 ls a.tt b.tt (c5 d h a b).tt=true/\P3 i e g l d m pz h a b ws (a7 j k f)=true) <->
  (l8 i l d false (succ (succ (succ m))) ws.length ls pz ws a b (b9 false a) (b9 false b) (oQ (b5 false j) (b5 false k)) (a7 j k f) f h).any
   (fun s=>c6 i e g l d (m+2) s.ls s.pz s.ws)=true:=by
 rw[H7];dsimp only
 simp only[P3,ble_eq.mpr (by change ws.length - 1<=m+3;omega:sub ws.length 1<=succ (succ (succ m))),x0 (by omega:succ (succ (succ m)) < ws.length),x0 (by omega:succ (succ (succ m)) < succ ws.length),
  b9,g2,ae,↓reduceIte,al,aj,an,true_and,false_and,or_false,ah];tauto
lemma Jq {i e g l d m ls pz:ℕ} {ws j k f:W F} {a b:F} (h:ac)
  (hlt2:succ ws.length < m+3) :
  (i3 ls a.tt b.tt (c5 d h a b).tt=true/\Z0 i e g l d m ws.length pz h a b ws (a7 j k f)=true) <->
  (l8 i l d true (succ (succ (succ m))) ws.length ls pz ws a b (b9 true a) (b9 true b) (oQ (b5 true j) (b5 true k)) (a7 j k f) f h).any
   (fun s=>c6 i e g l d (m+2) s.ls s.pz s.ws)=true:=by
 rw[H7];dsimp only
 simp only[Z0,Y4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  g4 (by omega:ws.length≠succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
  b9,J8,ae,↓reduceIte,ak,aj,an,ao,true_and,ah,af]
 cases beq (succ (succ ws.length)) (succ (succ (succ m)))<;>(simp only[ae,↓reduceIte,ah];tauto)
lemma E0 {i d e j f m pz:ℕ} {ws0f g:ac} {a b:F} {ws r:W F}
  (h:m7 i d e j f m pz g a b ws r=true) :
  j7 i d e j f m pz ws0f g a b ws r=true:=by
 unfold m7 at h;unfold j7;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨hb,k⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl (inl ⟨⟨hb,hf⟩,he⟩))⟩
lemma Wi {i d e j f m pz:ℕ} {g:ac} {a b:F} {ws r:W F}
  (h:E5 i d e j f m pz g a b ws r=true) :
  y6 i d e j f m pz g a b ws r=true:=by
 unfold E5 at h;unfold y6;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨⟨⟨hb,k⟩,h0⟩,hd⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl ⟨⟨⟨⟨hb,h0⟩,hd⟩,hf⟩,he⟩)⟩
lemma Dd {i e g j d m pz v1:ℕ} (f:ac) {ws k l h:W F} {a b:F}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=d9 i e g j d m;let lo:=rQ d 5
   v5 j v1 f (if f then Q7 i d lo pz r5.fD1 else Q5 d lo pz r5.fD1)
    (if f then I3 i j d lo pz false r5.fTight r5.fD0 r5.fD1 else I1 j d lo pz false r5.fTight r5.fD0 r5.fD1)
    a b (oQ (a6 k) (a6 l)) (a6 h) k l (U h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (m7 i e g j d m pz f a b ws (a7 k l h))
   (j7 i e g j d m pz false f a b ws (a7 k l h)) (beq b.tt v1))
   (j7 i e g j d m pz false f a b ws (a7 k l h)) (beq a.tt v1):=by
 have hd:=@O5 i e g j d m pz f ws k l h a b n o;have hk:=@B1 i e g j d m pz false f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[v5,f2];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[v5,f2];rw[hd,hk]
lemma De {i e g j d m pz v1 v2:ℕ} (f:ac) {ws k l h:W F} {a b:F}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=d9 i e g j d m;let lo:=rQ d 5
   q2 j v1 v2 f (if f then Q7 i d lo pz r5.fD1 else Q5 d lo pz r5.fD1)
    (if f then I3 i j d lo pz false r5.fTight r5.fD0 r5.fD1 else I1 j d lo pz false r5.fTight r5.fD0 r5.fD1)
    a b (oQ (a6 k) (a6 l)) (a6 h) k l (U h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (m7 i e g j d m pz f a b ws (a7 k l h))
   (AA (m7 i e g j d m pz f a b ws (a7 k l h)) (j7 i e g j d m pz false f a b ws (a7 k l h)) (beq b.tt v1)) (beq a.tt v2))
   (AA (m7 i e g j d m pz f a b ws (a7 k l h)) (j7 i e g j d m pz false f a b ws (a7 k l h)) (beq b.tt v2)) (beq a.tt v1):=by
 have hd:=@O5 i e g j d m pz f ws k l h a b n o;have hk:=@B1 i e g j d m pz false f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[q2,f2];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[q2,f2];rw[hd,hk]
lemma H4 (j k i:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W F) (P:e7->ac) :
  ∀ g f,(q3 j k i d kT sz ls pz ws g f (b5 d f)).any P=true <->
  ∃ e a post1,g=e.reverse++a::post1 /\
   (u9 j k i d kT sz ls pz ws a (b5 d (e++f)) ((e++f).reverse++post1) post1).any P=true:=by
 intro g;induction g with
 | nil=>intro f;simp only[q3,any_nil,ae,false_iff];rintro ⟨e,_,_,h,_⟩;cases e.reverse<;>simp at h
 | cons a tl ih =>
  intro f;simp only[q3,any_append,af];have hnc:oQ (b5 d f) (b9 d a)=b5 d (a::f):=by rw[g3,d5,bm]
  rw[hnc,ih (a::f)];constructor
  . rintro (h1 | ⟨e,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,by simpa using h1⟩
    . exact ⟨e++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨e,a',post1,hr,hh⟩;rcases v9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (by simpa using hh)
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma aN (j n p l g m:ℕ) (s0:e7) :
  c6 j n p l g (succ (succ (succ m))) s0.ls s0.pz s0.ws=true ->
  (g8 n s0.ws||(m2 j l g (succ (succ m)) s0).any (fun q=>c6 j n p l g (succ (succ m)) q.ls q.pz q.ws))=true:=by
 rcases s0 with ⟨ls,pz,ws⟩;intro h;unfold c6 at h;dsimp only at h;rw[I8,x4] at h;rw[af]
 cases zf:g8 n ws;swap;left;exact rfl
 right;rw[zf] at h;dsimp only at h
 cases zr:ble ws.length (succ (succ (succ (succ m))));rw[zr] at h;cases h
 rw[zr] at h;dsimp only at h;have hle4:ws.length<=m+4:=ble_eq.mp zr
 set r4:=d9 j n p l g m
 have u:∀ (d:ac) (y v:m3),
   (∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e)->i3 ls a.tt b.tt (c5 g f a b).tt=true ->
    (if f then v else y) a b (oQ (a6 i) (a6 k)) (a6 e) (oQ (a5 i) (a5 k)) (a5 e) i k (U e) (c5 g f a b).tt=true ->
    (l8 j l g d (succ (succ (succ m))) ws.length ls pz ws a b (b9 d a) (b9 d b) (oQ (b5 d i) (b5 d k)) (a7 i k e) e f).any (fun s=>c6 j n p l g (m+2) s.ls s.pz s.ws)=true) ->
   r8 ls y v (U ws)=true ->
   (o9 j l g d (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>c6 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun d y v zm zy=>by
  obtain ⟨i,a,k,b,e,hs,x1⟩:=(v8 ..).1 zy;apply (H3 ..).mpr;simp only[AH];refine ⟨i,a,k,b,e,hs,?_⟩;rcases x1 with ⟨o,hy⟩ | ⟨o,hv⟩;exact ⟨false,zm false a b i k e hs o hy⟩;exact ⟨true,zm true a b i k e hs o hv⟩
 unfold m2;dsimp only;rw[x4]
 cases h4:beq ws.length (succ (succ (succ (succ m))))
 . rw[h4] at h;simp only[ae,↓reduceIte,any_append,af];have hne4:ws.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have ze:ws.length<=m+3:=by omega
   cases h3:beq ws.length (succ (succ (succ m)))
   . rw[h3] at h;have hne3:ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ ws.length) (succ (succ (succ m)))
     . rw[h2] at h;dsimp only[d9] at h;have hne2:succ ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zj:succ ws.length < m+3:=by omega
       have zs:K3 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (U ws)=true:=by
        change AA (K3 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (U ws)) true (AA false (P1 n (U ws)) (beq ws.length 1))=true at h
        by_cases h1:ws.length=1;simp only[beq_eq.mpr h1,Db n h1,zf] at h;exact h;simp only[g4 h1] at h;exact h
       unfold K3 at zs;rw[e8,af] at zs;rcases zs with hb | hu
       . left;rw[n7] at hb;exact u true _ _ (fun f a b i k e hs o h1=>(Jq f zj).mp ⟨o,by cases f<;>exact (Dn _ rfl zj hs).symm.trans h1⟩) hb
       . right;unfold Y3 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Jw ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
         simp only[AH] at hh;rw[Kb (h:=hs)] at hh;apply (H4 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold u9;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,W6,E4,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          g4 (by omega:ws.length≠succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
          ak,aj,an,ao]
         simp only[af,ah,and_true];rcases z2 with ⟨zi,hd⟩ | ⟨x,hk⟩
         . left;refine ⟨zi,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hd;simp only[↓reduceIte] at hd;rw[E3 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
           . rw[g4 zh] at hd;simp only[ae,↓reduceIte] at hd;have zq:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e)).length=ws.length:=by simp;omega
             rw[<- zq] at hd;rw[I4 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
         . right;refine ⟨x,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[y4 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
           . rw[g4 zh] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
             by_cases xa:succ (succ (succ ws.length))=m+3
             . rw[beq_eq.mpr xa] at hk;simp only[↓reduceIte] at hk;rw[E3 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
             . rw[g4 xa] at hk;simp only[ae,↓reduceIte] at hk;have zp:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)).length=succ ws.length:=by simp;omega
               rw[<- zp] at hk;rw[I4 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
     . rw[h2] at h;have z0:ws.length=m+2:=by have:=beq_eq.mp h2;omega
       change Y7 j l g (rQ g 5) (a5 ws) (a9 ws) ls pz r4.fTight r4.fD0 r4.fD1 (U ws)=true at h
       have t:∀ (ws0f:ac),(ws0f=true->a5 ws=l)->∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         i3 ls a.tt b.tt (c5 g f a b).tt=true->j7 j n p l g m pz ws0f f a b ws (a7 i k e)=true ->
         (l8 j l g true (succ (succ (succ m))) ws.length ls pz ws a b (b9 true a) (b9 true b) (oQ (b5 true i) (b5 true k)) (a7 i k e) e f).any (fun s=>c6 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun ws0f zx f a b i k e hs o hP=>by
        rw[H7];dsimp only;simp only[j7,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[Y4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
         g4 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
         b9,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with ((⟨⟨zv,hf⟩,he⟩ | ⟨⟨⟨⟨⟨zu,x⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨zt,zd⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨xd,zo⟩,hncab⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zv,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,zu,zn,z1,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,zt,zn,z1,he⟩))⟩
        . exact ⟨o,r,hf,inr (inr (inr ⟨zo,by rwa [Cn,<- hs,zx xd],he⟩))⟩
       unfold Y7 at h;rw[e8,af] at h;rcases h with hb | hu
       . left;cases z:beq (a5 ws) l
         . rw[z] at hb;dsimp only[CF] at hb;rw[Ma] at hb
           cases hf:ws.filter (fun w=>!g5 (xor l (a9 ws)) w) with
           | nil =>
            rw[hf] at hb;dsimp only at hb;rw[n7] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by cases f<;>exact (B1 false _ z0 hs (by simp)).symm.trans h1)) hb
           | cons u1 xc=>cases xc with
            | nil =>
             rw[hf] at hb;dsimp only at hb;rw[Kw,n7] at hb
             exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by
              cases f<;>(have h1':=(Dd _ z0 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h1'<;>first | exact E0 h1' | exact h1'))) hb
            | cons u2 xb=>cases xb with
             | nil =>
              rw[hf] at hb;dsimp only at hb;rw[Kx,n7] at hb
              exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by
               cases f<;>(have h1':=(De _ z0 hs).symm.trans h1;cases xh:beq a.tt u1.tt<;>cases xg:beq b.tt u2.tt<;>cases xf:beq a.tt u2.tt<;>cases xe:beq b.tt u1.tt<;>simp only[xh,xg,xf,xe] at h1'<;>first | exact E0 h1' | exact h1'))) hb
             | cons _ _ =>
              rw[hf] at hb;dsimp only at hb;rw[X5,n7] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (E0 (by cases f<;>exact (O5 _ z0 hs).symm.trans h1))) hb
         . rw[z] at hb;rw[n7] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t true (fun _=>beq_eq.mp z) f a b i k e hs o (by cases f<;>exact (B1 true _ z0 hs (fun _=>beq_eq.mp z)).symm.trans h1)) hb
       . right;unfold Y2 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Jv ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
         simp only[AH] at hh;rw[Ka (h:=hs)] at hh;apply (H4 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold u9;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,W6,E4,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          g4 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
          ak,ai,ao]
         simp only[af,ah];rcases z2 with ⟨⟨⟨zi,zw⟩,z1⟩,hd⟩ | ⟨⟨qa,x⟩,hk⟩
         . left;rw[y4 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨⟨zi,zw⟩,z1,hd⟩
         . right
           have za:b5 false (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=oQ (a5 ws) a.a0:=by
            rw[hs,g3,g3,i8,j6,g2,i8,j6,g3];simp only[b9,d5];ac_rfl
           have zz:a5 (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=l:=by
            rw[g2,za];exact beq_eq.mp qa
           have x2:=E1 j n p l g m (xor j a.tt) (sub (sub pz a.c) a.c)
            (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)) (by simp;omega)
           rw[zz] at x2;rw[x2] at hk;exact ⟨x,by rw[za];exact qa,hk⟩
   . rw[h3] at h;have zl:=beq_eq.mp h3;change Y6 j l g (rQ g 5) (a5 ws) ls pz r4.fTight r4.fD0 (U ws)=true at h;unfold Y6 at h;rw[e8,af] at h;rcases h with hb | hu
     . left
       have zc:∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         i3 ls a.tt b.tt (c5 g f a b).tt=true->y6 j n p l g m pz f a b ws (a7 i k e)=true ->
         (l8 j l g true (succ (succ (succ m))) ws.length ls pz ws a b (b9 true a) (b9 true b) (oQ (b5 true i) (b5 true k)) (a7 i k e) e f).any (fun s=>c6 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun f a b i k e _ o hP=>by
        rw[H7];dsimp only;simp only[y6,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[Y4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),
         beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
         b9,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with (⟨⟨⟨⟨zi,zw⟩,z1⟩,hf⟩,he⟩ | ⟨⟨⟨zu,x⟩,hf⟩,he⟩) | ⟨⟨⟨zt,zd⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zi,(af ..).mpr zw,z1,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,by rw[H6,u4];exact zu,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,by rw[H6,u4];exact zt,he⟩))⟩
       cases z:beq (a5 ws) l
       . rw[z] at hb;rw[X5,n7] at hb;exact u true _ _ (fun f a b i k e hs o h1=>zc f a b i k e hs o (Wi (by cases f<;>exact (Cu _ zl hs).symm.trans h1))) hb
       . rw[z] at hb;obtain ⟨i,a,k,b,e,hs,f,o,hP⟩:=(Jn zl).1 hb;apply (H3 ..).mpr;exact ⟨i,a,k,b,e,hs,f,by simpa using zc f a b i k e hs o hP⟩
     . right;unfold Y1 at hu;obtain ⟨i,a,e,hs,_,hh⟩:=(Ju ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
       simp only[AH] at hh;rw[Jz (h:=hs)] at hh;apply (H4 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah] at hh;obtain ⟨⟨⟨⟨zv,o⟩,r⟩,zg⟩,hd⟩:=hh
       unfold u9;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,E4,any_nil,
        ble_eq.mpr ze,x0 (by omega:succ (succ (succ m)) < succ ws.length),
        beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
        ak,al,aj,an,br]
       simp only[ah]
       have za:b5 false (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e))=oQ (oQ (a5 i) (a5 e)) a.a0:=by
        rw[g3,i8,j6,g2,g2];simp only[b9,d5];ac_rfl
       rw[E1 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨by rw[za];exact zv,hd⟩
 . rw[h4] at h;simp only[↓reduceIte];have zk:=beq_eq.mp h4;change AA false (V1 j l g (rQ g 5) ls pz r4.fTight (U ws)) (beq (a5 ws) l)=true at h
   cases z:beq (a5 ws) l;rw[z] at h;cases h
   rw[z] at h;dsimp only at h;rw[Jh] at h;rw[<- g2,z];simp only[↓reduceIte];exact u false _ _ (fun f a b i k e hs o h1=>(Je f zk).mp ⟨o,by cases f<;>exact (Cz _ zk hs).symm.trans h1⟩) h
lemma Da (g d f i e k:ℕ) (L:W e7)
  (h1:L.all (fun s=>!g8 d s.ws)=true)
  (h2:(L.flatMap (m2 g i e (k+2))).all
   (fun s=>!c6 g d f i e (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!c6 g d f i e (k+3) s.ls s.pz s.ws)=true:=by
 rw[bt] at h1 h2 ⊢;intro s hs;have hg:g8 d s.ws=false:=by simpa using h1 s hs
 rw[cl];cases h:c6 g d f i e (k+3) s.ls s.pz s.ws
 . rfl
 . exfalso;have j:=aN g d f i e k s h;rw[hg,ao,bz] at j;obtain ⟨c,hc,l⟩:=j;have:=h2 c (List.mem_flatMap.mpr ⟨s,hs,hc⟩);simp[l] at this
def f3 (ws:W F):ℕ :=
 AN (motive:=fun _=>ℕ) 0 (fun x _ ih=>CF x.c ih) ws
def j4 (f d e k:ℕ) (l:W F):ac :=
 !l.isEmpty&&AQ l.length (k+1) &&
 AD (AE (AI e (f3 l)) d) d &&
 AD (b5 (!AD l.length (k+1)) l) f &&
 (if AD l.length k then f5 f l else true)
end FastEval
section Soundness
def Q6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a8 x l <= 1/\(a8 x l=1->P l)
structure c8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:F):Prop where
 hsubw:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:Q6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:Q6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=k9 lanes.length^^^w.c
lemma n2 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (hw:c8 M e d w) :
  Q6 w.c d.length (fun l=>d8 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ o6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,n3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Eg i g;refine ⟨h1,fun he=>(r6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma j5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:c8 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,ax,n9,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma j2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:c8 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ax,n9,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma t7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:c8 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ax,ap,ax,n9,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Ya {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:c8 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply au;intro r;simp only[ar,ax,ap]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
  (ha:c8 M e d a) (hb:c8 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,k9 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[n8,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,aX]
 . rw[ha.hhi,hb.hhi,aV]
 . refine ⟨o6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[n3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Eg u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[n8];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,BX]
 . refine ⟨q8 ha.hb.1,fun l hl=>?_⟩;rw[u0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=X4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[n8,uP (h2 he).1,vP (h2 he).2,cn]
lemma gH {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
  (ha:c8 M e d a) (hb:c8 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,k9 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[o8,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,bI]
 . rw[ha.hhi,hb.hhi,bH]
 . refine ⟨q8 ha.ha.1,fun l hl=>?_⟩;rw[u0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=X4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[o8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨o6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[n3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Eg u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[o8];rcases h2 he with h | h
   . rw[uP h,bm,B4 (by rw[bn,cn])]
   . rw[vP h,B4 (by rw[bn,cn])]
lemma bF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:F}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:c8 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  c8 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) ha.hsubw;simp only[ap,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,aY (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,aW (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply au;intro r;simp only[ax]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply au;intro r;simp only[ap,ax,aw,n9,r7]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply au;intro r;simp only[ax]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cz,da hl];exact ce hl
   dsimp only;rw[O6 (f _ g),hP he,BY]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cz,da hl];exact ce hl
   dsimp only;rw[O6 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bm]
 . exact ha.hnc
lemma Zs {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:F} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:c8 M o e a) (hb:c8 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32 <= a8 pz l)
  (v:∀ l < e.length,a8 pz l <= 62)
  (r:ac) :
  (if r then AI pz (AF (AE a.b b.nc) (AE b.b a.nc))
   else AI pz (AF (AE a.a b.nc) (AE b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:F),c8 M o e w->∀ l < e.length,¬(a8 w.a l=1/\a8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cz,da hl];exact ce hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Kn (Jx _) (n2 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Kn (Jx _) (n2 hb).1;have x:a.c < 64^e.length:=(n2 ha).1;have hbc_lt:b.c < 64^e.length:=(n2 hb).1
 have j:=Cm e.length pz (a.c&&&b.c) m (q8 x) (fun l hl=>by
  rw[u0];have:=v l hl;have:=((n2 ha).2 l hl).1;have:=((n2 hb).2 l hl).1;have:=(X4 (by omega:a8 a.c l <= 1) (by omega:a8 b.c l <= 1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,f6,d5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=o6 (q8 ha.ha.1) (q8 hb.ha.1);have k:zc < 64^e.length:=o6 (o6 ha.ha.1 hb.ha.1) (q8 ha.hb.1)
   have f:∀ l < e.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Yc h1 h2 h3 h4 h5 h6
    have t:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw[ha.hnc,ha.hc,W7,U8 _ _ hl,n3]
    have s:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw[hb.hnc,hb.hc,W7,U8 _ _ hl,n3]
    have z:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw[ha.hc,n3]
    have y:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw[hb.hc,n3]
    simpa[d,zc,n3,u0,t,s,z,y] using u
   have i:=k7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=k7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Jp e.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=o6 (q8 ha.hb.1) (q8 hb.hb.1);have k:zc < 64^e.length:=o6 (q8 ha.ha.1) (o6 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zk h1 h2 h3 h4 h5 h6
    have t:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw[ha.hnc,ha.hc,W7,U8 _ _ hl,n3]
    have s:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw[hb.hnc,hb.hc,W7,U8 _ _ hl,n3]
    have z:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw[ha.hc,n3]
    have y:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw[hb.hc,n3]
    simpa[d,zc,n3,u0,t,s,z,y] using u
   have i:=k7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=k7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Jp e.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Vh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
  (ha:c8 M e d a) (hb:c8 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a8 (a.c&&&b.c) l <= a8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u0,n3]
 . exact Wd h1 h2 h3 h4
 . exact Wr h1 h2 h3 h4
lemma aS (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[c9,bj,bh,bk] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bC (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e6 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[e6,bj,bk] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ax,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma Q3 (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[c9,bj,bh,bk] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aJ (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[c9,bj,bh,bk] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E2 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W F} (j:∀ w ∈ ws,c8 M d g w)
  (h:g6 (c9 M) (e6 M) e zs (ws.map F.tt).toFinset) :
  b5 true ws=2^d.length - 1:=by
 apply au;intro r;rw[k8,aw]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have f:=hp _ (ce hr);have k:e.testBit d[r].1≠e.testBit d[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ve (fun w=>w.testBit d[r].1≠w.testBit d[r].2)
    k (aS M d[r].1 d[r].2) (bC M d[r].1 d[r].2 f.1 f.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[j2 (j w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(b9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s1.testBit r=true at i;rw[j2 (j w hw)] at i;simp[hr] at i
lemma B2 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {ws:W F} (n:(ws.map F.tt).Nodup)
  (l:∀ w ∈ ws,c8 M d g w)
  (h:g6 (c9 M) (e6 M) e zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b5 false ws=2^d.length - 1:=by
 have f:=t9 h;rw[cb n,cd,hc] at f;have j:zs.length=k:=by omega
 apply au;intro r;rw[k8,aw]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (ce hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Cs (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (Q3 M d[r].1 d[r].2) h (by rw[cb n,cd,hc,j])
   obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[j5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(b9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[j5 (l w hw)] at i;simp[hr] at i
lemma Cg {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (s:ad ℕ),g6 (c9 M) (e6 M) j zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro s zj hc;rcases zj with ⟨s',⟨A,e,zl,zi,hs,rfl⟩,z0⟩;have t:z ∉ e:=fun hm=>zi (hs ▸ bw _ hm);have z1:=t9 z0;rw[bv t] at z1;rcases zl with ⟨a,b,zm,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases l:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases l with ha' | hb'
       . rw[CB,AS ha'] at hc;have:=cw b e;omega
       . rw[AS hb'] at hc;have:=cw a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv t];omega
      refine ⟨s,∅,dh _,BJ _,AT _,fun r hr=>?_⟩;have n:=hp _ (ce hr)
      obtain ⟨w,hw,hd⟩:=Cs (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨n.2.1,n.2.2.2⟩ (Q3 M d[r].1 d[r].2) z0 k
      rcases bh.mp hw with rfl | hw'
      . rcases Q3 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at l;obtain ⟨i,o⟩:=l
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zm,i]),bv o]
      have k:(insert z e).card=zs.length:=by
       rw[bv t];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',m,q⟩:=ih (insert z e) z0 k
      have zg:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cx.mp hu).2)).resolve_left (cx.mp hu).1
      have zf:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cx.mp hu).2)).resolve_left (cx.mp hu).1
      by_cases za:z ∈ R'
      . have z2:z ∉ S':=dc.mp m za;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ cg a (cg b zg),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[dc];intro u hu zb;rcases bh.mp hu with rfl | ze
          . exact i (f zb)
          . rcases bh.mp ze with rfl | zd
            . exact o (f zb)
            . exact dc.mp m (cx.mp zd).2 zb
        . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
          . by_cases p:w=z
            . subst p;rcases Q3 M d[r].1 d[r].2 a b w hz y with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[p,hw],y⟩
          . exact inr ⟨w,hw,v⟩
      . by_cases z2:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ cg a (cg b zf),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zc;rcases bh.mp hu with rfl | ze
            . exact i (g zc)
            . rcases bh.mp ze with rfl | zd
              . exact o (g zc)
              . exact Finset.disjoint_right.mp m (cx.mp zd).2 zc
          . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
            . exact inl ⟨w,hw,y⟩
            . by_cases p:w=z
              . subst p;rcases aJ M d[r].1 d[r].2 a b w hz v with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[p,hw],v⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),m,q⟩
  . have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AS hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv t];simp only[bg] at hc;omega
    have zh:z=M^^^a:=bk.mp (bj.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have n:=hp _ (ce hr)
    obtain ⟨w,hw,hd⟩:=Cs (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨n.2.1,n.2.2.2⟩ (Q3 M d[r].1 d[r].2) z0 k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dg _,?_⟩;rw[zh,ax,ax,n.1,n.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ji {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W F) (h:∀ w ∈ ws,c8 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map F.tt).toFinset) (hS:S ⊆ (ws.map F.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  f5 (2^e.length - 1) ws=true:=by
 rw[I6,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^a9 ws
 have y:∀ w ∈ ws,AE d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply au;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[f6,cq,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have l:=f.2;rw[j5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cl] at l;have j:w.s1.testBit r=true:=by rw[j2 (h w hw)];simp[hr,l.1,l.2]
  have k:(a9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ax,aw,hr,decide_true] at ho
   cases hd:(a9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[j2 (h w' hw')];simp[hr,g,i]
    have p:=O2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[j2 (h w' hw')];simp[hr,g,i]
    have p:=O2 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,AE d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply au;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[f6,cq,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have m:=f.2;rw[t7 (h w hw)] at m;split_ifs at m with hr;rw[ah,cl] at m;have j:w.s1.testBit r=true:=by rw[j2 (h w hw)];simp[hr,m.1,m.2]
  have k:(a9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ax,aw,hr,decide_true] at ho
   cases hd:(a9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[j2 (h w' hw')];simp[hr,g,i]
    have p:=O2 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[j2 (h w' hw')];simp[hr,g,i]
    have p:=O2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold g5;rw[af]
   by_cases h1:AE d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact dc.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply au;intro r;rw[Wy,aw]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:AD (AE d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact dc.mp q hu (x w hw o))
       unfold x3;simp only[s,↓reduceIte]
       by_cases t:AD (AE d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[j2 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[j5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:AD (AE d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x3;simp only[t,↓reduceIte]
       by_cases s:AD (AE d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[j2 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[t7 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x3 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x3 at n;split_ifs at n
       . rw[j2 (h w hw)] at n;simp[hr] at n
       . rw[t7 (h w hw)] at n;simp[hr] at n
       . rw[j5 (h w hw)] at n;simp[hr] at n
lemma Co {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {ws:W F} (m:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,c8 M f l w)
  (h:g6 (c9 M) (e6 M) d zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  f5 (2^f.length - 1) ws=true:=by
 have g:=t9 h;rw[cb m,cd,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B2 hp m j h (Nat.le_refl _) (by omega);refine Ji ws j (ws.map F.tt).toFinset ∅ (dh _) (BJ _) (AT _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[k8,aw] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[j5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cl] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Cg hp zs (ws.map F.tt).toFinset h (by rw[cb m,cd,hc,p])
   exact Ji ws j R S hR hS n q
lemma Kh {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {nw:F} {r:W F} (z0:((nw::r).map F.tt).Nodup)
  (s:∀ w ∈ nw::r,c8 M d p w)
  (h:g6 (c9 M) (e6 M) j zs ((nw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (AD (AF (b5 true r) nw.s0) (2^d.length - 1) ||
   AD (AF (b5 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=t9 h;rw[cb z0,cd,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map F.tt).toFinset/\S ⊆ ((nw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B2 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map F.tt).toFinset,∅,dh _,BJ _,AT _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[k8,aw] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[j5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cl] at n;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Cg hp zs _ h (by rw[cb z0,cd,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,c8 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw[k8];simp only[CG];intro w hw;change ¬ w.s1.testBit i=true;rw[j2 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply au;intro i;rw[d5,ar,aw]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | f
       . right;rw[j5 e];simp[hi,m,l]
       . left;rw[k8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[j2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | f
       . exact absurd hu (dc.mp z1 v)
       . left;rw[k8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[j2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[j5 e];simp[hi]
 . right;apply au;intro i;rw[d5,ar,aw]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[k8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[j2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | f
       . right;rw[t7 e];simp[hi,m,l]
       . left;rw[k8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[j2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[t7 e];simp[hi]
lemma Ki {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {nw kw:F} {r:W F} (z2:((nw::kw::r).map F.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,c8 M d s w)
  (h:g6 (c9 M) (e6 M) j zs ((nw::kw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  s7 (2^d.length - 1) (b5 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=t9 h;rw[cb z2,cd,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map F.tt).toFinset/\S ⊆ ((nw::kw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B2 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map F.tt).toFinset,∅,dh _,BJ _,AT _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[k8,aw] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[j5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cl] at m;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Cg hp zs _ h (by rw[cb z2,cd,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,c8 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw[k8];simp only[CG];intro w hw;change ¬ w.s1.testBit i=true;rw[j2 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   AF (AF (b5 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply au;intro i;rw[d5,d5,ar,ar,aw]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[j5 e];simp[hi,p,o]
      . rcases bc.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[j5 f];simp[hi,p,o]
        . left;left;rw[k8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[j2 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[t7 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases bc.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[t7 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[k8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[j2 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (db hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[t7 e,t7 f];simp[hi]
    . rw[t7 e,j5 f];simp[hi]
    . rw[j5 e,t7 f];simp[hi]
    . rw[j5 e,j5 f];simp[hi]
 unfold s7;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>dc.mp l z0) (by simp) (fun _=>dc.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>dc.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>dc.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Jr {M d:ℕ} {zs:W ℕ} {ws:W F}
  (g:(ws.map F.tt).Nodup)
  (h:g6 (c9 M) (e6 M) d zs (ws.map F.tt).toFinset) (s:zs.length <= 1) :
  v4 d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=U9 g h;simp[v4,x8,ha]
 | cons z zs =>
  have n:zs=[]:=AR (by simp only[bg] at s;omega);subst n;rcases h with ⟨s',⟨A,f,q,j,hs,rfl⟩,i⟩;change insert z f={d} at i;have l:z ∉ f:=fun hm=>j (hs ▸ bw _ hm)
  have p:f=∅:=by
   have hc:=congrArg Finset.card i;rw[bv l,cf] at hc;exact Finset.card_eq_zero.mp (by omega)
  subst p;have m:z=d:=Finset.singleton_injective (by simpa using i);subst m;rcases q with ⟨a,b,u,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
    have k:ws.length=2:=by
     rw[<- cd F.tt,<- cb g,hs',Finset.card_pair u]
    match ws,k,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have o:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      simp only[bh,bk] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp g).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[c9,bj,bh,bk] at hz;rcases o with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,x8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,x8,af,beq_eq,f6];left;rw[h1,h2,bo,<- he]
       . simp only[v4,x8,af,beq_eq,d5];right;rw[h1,h2,bm,<- he]
  . have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=U9 g hs';simp only[e6,bj,bk] at hz
    have t:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa[<- BL] using this.symm
    simp[v4,x8,hx,t]
lemma Wo {M e:ℕ} {zs:W ℕ} {ws:W F}
  (x2:(ws.map F.tt).Nodup) (zp:∀ w ∈ ws,w.tt&&&M=w.tt) (qa:e≠0) (zz:e≠M)
  (h:g6 (c9 M) (e6 M) e zs (ws.map F.tt).toFinset) (hle:zs.length <= 2) :
  x5 M e (M^^^e) ws=true:=by
 have l:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ax,cq] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ar,ax] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length <= 1
 . have zr:=Jr x2 h h1
   cases ws with
   | nil=>simp[v4] at zr
   | cons a t =>
    cases t with
    | nil=>simpa[x5,v4] using zr
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,x8,af,beq_eq] at zr;simp only[x5,Fb,x8,af,beq_eq];rcases zr with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zr
 . have zu:zs.length=2:=by omega
   have zb:=t9 h;rw[cb x2,cd,zu] at zb
   match zs,zu with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,d,zm,xh,hs0,rfl⟩,⟨s2,⟨A2,zg,zf,xg,hs1,rfl⟩,xf⟩⟩;change insert z2 zg={e} at xf;have xn:z2 ∉ zg:=fun hm=>xg (hs1 ▸ bw _ hm)
    have xo:zg=∅:=by
     have hc:=congrArg Finset.card xf;rw[bv xn,cf] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xo;have hz2g:z2=e:=Finset.singleton_injective (by simpa using xf);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zi:z1 ∉ d:=fun hm=>xh (hs0 ▸ bw _ hm)
    have zy:ws≠[]:=by
     intro he;subst he;simp only[BZ,List.toFinset_nil] at hs0
     rcases zm with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,zb,zy with
    | [x],_,_ =>
     have zk:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . exfalso;have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);simp only[bk] at ha hb;exact zw (ha.trans hb.symm)
     . have xe:x.tt=a:=by
        have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);exact (bk.mp ha).symm
       have f:z1=M^^^a:=bk.mp (bj.mp z).1
       have zq:d ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:ad ℕ):=zk ▸ bw _ hu;simpa[xe] using this
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . exfalso;have zo:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ cg z1 zq;have hu:u=z1\/u=a:=by simpa using zo (by simp)
         have hv:v=z1\/v=a:=by simpa using zo (by simp)
         have o:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have za:=l a (xe ▸ zp x (by simp));simp only[c9,bj,bh,bk] at j;rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases j.1 with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases j.1 with h | h
           . exact qa (h.trans (bo _ _ ▸ f ▸ za.1))
           . exact zz (h.trans (bm _ _ ▸ f ▸ za.2))
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:e=M^^^z1:=by
          have:=bk.mp (bj.mp j).1
          rwa [<- z0] at this
         have xq:x.tt=e:=by rw[m,f,<- BL,BY,Nat.zero_xor,xe]
         simp[x5,x8,xq]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp x2).1
     have xd:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     simp only[x5,Fb,x8,af,beq_eq,f6,d5,s8]
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xd] at hu;simpa only[bh,bk] using hu
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . have xb:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
        rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
         first | exact absurd rfl zw | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zj:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only[c9,bj,bh,bk] at z;rcases xb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact z.1
        . rcases z.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bm]
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ ci _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[c9,bj,bh,bk] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩<;>(apply au;intro r;simp only[ap,ar];cases p.testBit r<;>cases q.testBit r<;>rfl)
         rcases zj with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases ze with h | h
         . right;right;left;rw[h,(g x.tt y.tt).1]
         . left;rw[h,(g x.tt y.tt).2.1]
         . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
         . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
         . left;rw[h,(g x.tt y.tt).2.2.1]
         . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
         . right;left;rw[h,bm x.tt y.tt,(g y.tt x.tt).2.2.1]
         . right;right;right;left;rw[h,bm x.tt y.tt,(g y.tt x.tt).2.2.2,bm]
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:z1=M^^^e:=by
          have h1:=bk.mp (bj.mp j).1;rw[<- z0] at h1;have:=congrArg (M^^^·) h1;simpa[<- BL] using this.symm
         rcases zj with he | he
         . right;right;right;right;left;exact he.symm.trans m
         . right;right;right;right;right;left;exact he.symm.trans m
     . have zx:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bk.mp (bj.mp z).1;rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ ci _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[c9,bj,bh,bk] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         rcases zx with rfl | rfl<;>rcases hw with rfl | rfl
         . exfalso;have za:=l x.tt (zp x (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases ze with h | h
           . right;right;right;right;right;right;left;exact (f ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
         . rcases ze with h | h
           . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw[bm];exact (f ▸ h).symm
         . exfalso;have za:=l y.tt (zp y (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:e=M^^^z1:=by
          have h1:=bk.mp (bj.mp j).1
          rwa [<- z0] at h1
         have xp:a=e:=by rw[m,f,<- BL,BY,Nat.zero_xor]
         rcases zx with rfl | rfl
         . left;exact xp
         . right;left;exact xp
    | [x,y,w],_,_ =>
     have zt:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp x2;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xc:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zn:(A1 ∪ d).card=3:=by
      rw[<- xc,bv (by simp[zt.1,zt.2.1]),
        bv (by simp[zt.2.2]),cf]
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,_⟩
     . rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,_⟩
       . have zl:d.card=1:=by
          have xj:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bv zi] at xj;omega
         obtain ⟨c,xi⟩:=Finset.card_eq_one.mp zl;subst xi
         have o:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          simp only[bh,bk] at h1 h2
          rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have zv:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
          rw[xc];ext q;simp only[BE,bh,bk];tauto
         have xm:a≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cw a {b};simp at this;omega
         have xl:b≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cw a {b};simp at this;omega
         have x1:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          simp only[bh,bk] at ha hb hc'
          rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl zw
           | exact absurd rfl xm
           | exact absurd rfl xl
           | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
           | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
           | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         simp only[c9,bj,bh,bk] at z j
         have ze:e=z1&&&c\/e=z1|||c:=by
          rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         simp only[x5,Fb,x8,af,beq_eq,f6,d5]
         have xa:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply au;intro k;simp only[ap,ar];
            cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
         rcases x1 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases z.1 with rfl | rfl<;>rcases ze with h | h
         all_goals
          try (rw[bo y.tt x.tt] at h)
          try (rw[bm y.tt x.tt] at h)
          try (rw[bo w.tt x.tt] at h)
          try (rw[bm w.tt x.tt] at h)
          try (rw[bo w.tt y.tt] at h)
          try (rw[bm w.tt y.tt] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp[<- h]
       . exfalso;have xk:(insert z1 d).card=1:=by rw[hs1',cf]
         rw[bv zi] at xk;have hr0:d.card=0:=by omega
         have hu:=ch ({a,b}:ad ℕ) d;have h2:=cw a {b};simp at h2;omega
     . exfalso
       have zl:d.card <= 1:=by
        rcases zf with ⟨u,v,s,rfl,_⟩ | ⟨u,rfl,_⟩
        . have xj:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bv zi] at xj;omega
        . have xk:(insert z1 d).card=1:=by rw[hs1',cf]
          rw[bv zi] at xk;omega
       have hu:=ch ({a}:ad ℕ) d;rw[cf] at hu;omega
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def e9 (ws:W F) (l:ℕ):ℕ:=(ws.map fun w=>a8 w.c l).sum
lemma Vt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (k:(ws.map F.tt).Nodup) (i:∀ w ∈ ws,c8 M e d w)
  {l:ℕ} (hl:l < d.length) :
  e9 ws l <= ((ws.map F.tt).toFinset.filter (fun t=>d8 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[e9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,c8 M e d x:=fun x hx=>i x (cj _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n2 g).2 l hl;simp only[e9,ca,dd,AP,BC]
  have j:w.tt ∉ (f.map F.tt).toFinset.filter (fun t=>d8 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (az.mp (bj.mp hm).1)
  by_cases hf:d8 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold e9 at iht;omega
  . have n:a8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def s6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k pz:ℕ) (ws:W F):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  a8 pz l <= 62 /\
  ∃ u:ℕ,∃ av:ad ℕ,
   i9 (c9 e) (e6 e) u (f e) av /\
   (∀ w ∈ ws,g7 e av (w.tt&&&e)) /\
   a8 pz l+lb_l+e9 ws l=32+u+k
lemma I2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1 <= p.2/\¬ i0 (c9 p.1) (e6 p.1) (e&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:W ℕ} {ws:W F}
  (z1:(ws.map F.tt).Nodup) (y:∀ w ∈ ws,c8 M n d w)
  (j:s6 avM_fn d k pz ws)
  (z:g6 (c9 M) (e6 M) e zs (ws.map F.tt).toFinset) (hle:zs.length <= k) :
  pz&&&f1 d.length=f1 d.length:=by
 rw[D8 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cz,da hl];exact ce hl
 obtain ⟨f,q,o,hlb1,z0⟩:=s _ v;obtain ⟨_,u,av,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map F.tt).toFinset,g7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ux f q o zs (ws.map F.tt).toFinset av z i;have g:=Ko r x
 have hge_lb:(d.getD l (0,0)).2 <= u+m:=by
  by_contra hlt;exact z0 (La g (by omega))
 have hfc:=Vt z1 y hl;omega
lemma Vm {j l g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws k:W F} {a b:F} :
  ∀ (l1 i:W F) (e:ℕ) (f:W F) (c:e7),
   (c ∈ l8 j l g d kT sz ls pz ws a b (b9 d a) (b9 d b)
      (AF e (b5 d l1)) (a7 k (l1.reverse++i) f) f false \/
    c ∈ l8 j l g d kT sz ls pz ws a b (b9 d a) (b9 d b)
      (AF e (b5 d l1)) (a7 k (l1.reverse++i) f) f true) ->
   c ∈ B7 j l g d kT sz ls pz ws a (b9 d a) k (l1++(b::f)) i e:=by
 intro l1;induction l1 with
 | nil =>
  intro i e f c hc;simp only[cr,B7,bp,AZ,C0,d5,cu] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro i e f c hc;simp only[ck,B7,bp];right;apply ih (y::i) (AF e (b9 d y)) f c;simpa[be,bd,g3,d5,bl] using hc
lemma Vn {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W F} {a b:F} :
  ∀ (l0 h:W F) (e:ℕ) (l1 f:W F) (c:e7),
   (c ∈ l8 i j g d kT sz ls pz ws a b (b9 d a) (b9 d b)
      (AF (AF e (b5 d l0)) (b5 d l1)) (a7 (l0.reverse++h) l1.reverse f) f false \/
    c ∈ l8 i j g d kT sz ls pz ws a b (b9 d a) (b9 d b)
      (AF (AF e (b5 d l0)) (b5 d l1)) (a7 (l0.reverse++h) l1.reverse f) f true) ->
   c ∈ o9 i j g d kT sz ls pz ws (l0++(a::(l1++(b::f)))) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e l1 f c hc;simp only[cr,o9,bp,AZ,C0,d5,cu] at hc ⊢;left;exact Vm l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro h e l1 f c hc;simp only[ck,o9,bp];right;apply ih (y::h) (AF e (b9 d y)) l1 f c;simpa[be,bd,g3,d5,bl] using hc
lemma Xx {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W F} {a:F} :
  ∀ (l0 h:W F) (e:ℕ) (f:W F) (c:e7),
   c ∈ u9 i j g d kT sz ls pz ws a (AF e (b5 d l0)) ((l0.reverse++h).reverse++f) f ->
   c ∈ q3 i j g d kT sz ls pz ws (l0++(a::f)) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e f c hc;simp only[cr,q3,bp,AZ,C0,d5,cu] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h e f c hc;simp only[ck,q3,bp];right;apply ih (y::h) (AF e (b9 d y)) f c;simpa[be,bd,g3,d5,bl] using hc
lemma Kp {l1 l2:W F} (hp:l1.Perm l2) (l:ℕ):e9 l1 l=e9 l2 l :=
 (hp.map _).sum_eq
lemma Vc {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k pz:ℕ} {ws r:W F} {a b nw:F} (m:ac)
  (j:c8 M zh e a) (n:c8 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ c9 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:s6 y e (k+1) pz ws)
  (zl:∀ l < e.length,32 <= a8 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let x2:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  s6 y e k pz' x2 /\
  (z0 < 64^e.length/\∀ l < e.length,a8 z0 l <= 62 /\
   a8 z0 l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l):=by
 have g:=n2 j;have h:=n2 n;have zn:a.c&&&b.c < 64^e.length:=q8 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact o6 (o6 j.ha.1 n.ha.1) (q8 j.hb.1)
  . exact o6 (q8 j.ha.1) (o6 j.hb.1 n.hb.1)
 have z:∀ l < e.length,a8 nw.c l <= 1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u0,n3]
  . exact Xm h1 h2 h3 h4
  . exact Yb h1 h2 h3 h4
 have zg:∀ l < e.length,a8 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw[u0];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (X4 h1 h2).1
 have zm:=Cm e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=k7 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x1:=Vh j n m
 have d:∀ l < e.length,a8 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= a8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a8 ((pz+(a.c&&&b.c)) - nw.c) l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zv:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:a8 (a.c&&&b.c) l <= a8 nw.c l:=by rw[zd];exact x1 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    i9 (c9 zo) (e6 zo) u' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),g7 zo av' (w.tt&&&zo)) /\
    a8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e9 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,av,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:e9 ws l=a8 a.c l+a8 b.c l+e9 r l:=by
   rw[Kp v l];simp only[e9,ca,dd];omega
  have hsum_nwr:e9 (nw::r) l=a8 nw.c l+e9 r l:=by
   simp only[e9,ca,dd]
  have ⟨_,_,zk⟩:=d l hl;have zy:=(g.2 l hl).1;have zx:=(h.2 l hl).1
  by_cases t:a8 a.c l=0/\a8 b.c l=0
  . rcases Jl av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,Jk zc,?_,?_⟩
      . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have zz:a8 (a.c&&&b.c) l=0:=by rw[u0,t.1,t.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(e.getD l (0,0)).1) av,Js zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (ci _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
      . have zz:a8 (a.c&&&b.c) l=0:=by rw[u0,t.1,t.2];rfl
        omega
  . have zs:a8 a.c l=1\/a8 b.c l=1:=by omega
    have za:g7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zu | zt
     . rcases (r6 _ _).mp ((g.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[n8,h0];left;simp
         . rw[o8,h0,cv];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[n8,h1,bo,bn,cn];exact f b p
         . rw[o8,h1,bm,B4 (by rw[bn,cn])];right;left;rfl
     . rcases (r6 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[n8,h0];left;simp
         . rw[o8,h0,cu];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[n8,h1,bn,cn];exact f a q
         . rw[o8,h1,B4 (by rw[bn,cn])];right;left;rfl
    refine ⟨u,av,zc,?_,?_⟩
    . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Xl zy zx).2 zs;rw[u0] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),heq'⟩
 . have zw:=k7 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zw.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zt:=(h.2 l hl).1;rw[zw.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),?_⟩
   have zi:e9 (nw::b::r) l=a8 b.c l+e9 (nw::r) l:=by
    simp only[e9,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=k7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),?_⟩
   have zi:e9 (nw::a::r) l=a8 a.c l+e9 (nw::r) l:=by
    simp only[e9,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=k7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=k7 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;have zt:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have zi:e9 (nw::a::b::r) l=a8 a.c l+a8 b.c l+e9 (nw::r) l:=by
    simp only[e9,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Vk {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W F} {a nw:F}
  (zd:c8 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ e6 M a.tt)
  (v:ws.Perm (a::r))
  (n:s6 m d (k+1) pz ws)
  (i:∀ l < d.length,32 <= a8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  s6 m d k pz' zh /\
  (z < 64^d.length/\∀ l < d.length,a8 z l <= 62/\a8 z l=a8 pz l - a8 a.c l):=by
 have g:=n2 zd
 have e:=k7 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    i9 (c9 z1) (e6 z1) u' (m z1) av' /\
    (∀ w ∈ (nw::a::r),g7 z1 av' (w.tt&&&z1)) /\
    a8 (pz - a.c) l+lb_l+e9 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cz,da hl];exact ce hl
  obtain ⟨_,u,av,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:e9 ws l=a8 a.c l+e9 r l:=by
   rw[Kp v l];simp only[e9,ca,dd]
  have hsum_nwr:e9 (nw::r) l=a8 a.c l+e9 r l:=by
   simp only[e9,ca,dd,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:a8 a.c l=0
  . rcases Jm (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,Jk t,?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,Jt t ha' hz',?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (ci _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cy hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cy hm))
  . have hca1':a8 a.c l=1:=by omega
    have q:g7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,O6 (y _ zb)];rcases (r6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,BY]
    refine ⟨u,av,t,?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),heq'⟩
 . have zf:=k7 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:e9 (nw::a::r) l=a8 a.c l+e9 (nw::r) l:=by
    simp only[e9,ca,dd];omega
   rw[e.2 l hl] at heq';omega
lemma Cl {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W F} {a b:F} (f:ac)
  (k:∀ w ∈ ws,c8 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:AF (a5 ws) (AE (if f then AF a.lo b.lo else AE a.lo b.lo)
   (AK (if f then AF a.lo b.lo else AE a.lo b.lo)
        (if f then AF a.hi b.hi else AE a.hi b.hi)))=2^e.length - 1) :
  a5 ws=2^e.length - 1:=by
 apply au;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[d5,f6,s8,ar,ap,ax] at g;rw[<- g]
 cases d:(a5 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a5 ws).testBit r=true:=by
     rw[g2,k8,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a5 ws).testBit r=true:=by
     rw[g2,k8,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ap,ax] at m;rw[hb'.hs0,hb'.hs1,ap,ax] at l
   cases f<;>simp only[ae,↓reduceIte,f6,d5,ap,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Xj {M:ℕ} {d e:W (ℕ×ℕ)} {a b:F}
  (ha:c8 M d e a) (hb:c8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then AF a.lo b.lo else AE a.lo b.lo
   let h:=if f then AF a.hi b.hi else AE a.hi b.hi
   AK g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   f6,d5,s8,ap,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Cw {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ a7 e f d):w ∈ ws:=by
 rw[g];unfold a7 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Ut (ws:W F) (r:ℕ) :
  (a9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[a9,cq,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[a9,ar,ap,af,ah,Dg,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BM f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cr] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ck,ct] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma Jc {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W F} {a b i w:F} {p:ac}
  (zt:(ws.map F.tt).Nodup) (zh:∀ u ∈ ws,c8 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ a7 k l d)
  (v:g5 ((2^e.length - 1)^^^a9 ws) w=false) :
  f5 (2^e.length - 1) (c5 n p a b::i::a7 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:c8 M e q a:=zh a (z ▸ by simp)
 have hb:c8 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=Cw z t;have s:c8 M e q w:=zh w zc
 have j:(a::b::a7 k l d).map F.tt |>.Nodup:=by
  have hp:List.Perm (a::b::a7 k l d) ws:=by
   rw[z];unfold a7;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BT
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map F.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ ay.mpr ⟨w,cj _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ ay.mpr ⟨w,t,rfl⟩);have z1:(a7 k l d).map F.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=c5 n p a b::i::a7 k l d
 have za:∀ r,w.s1.testBit r=true->(a9 ws).testBit r=false->(a9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(a9 g).testBit r=true:=by cases h:(a9 g).testBit r<;>simp_all
  rw[Ut] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>O2 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(c5 n p a b).s1.testBit r=false:=by
   cases h:(c5 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Xj ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=c5 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cr] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ck,cr] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ck] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ck,ct] at y;have z0:a7 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (Cw z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (Cw z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AU,ca,List.nodup_append,bf,bp,bc] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:g5 (o^^^a9 g) w=false:=by
  unfold g5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    AD (AE (o^^^a9 ws) f) 0=false->AD (AE (o^^^a9 g) f) 0=false:=by
   intro f zu zm;have zs:AE (o^^^a9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':AE (o^^^a9 g) f=0:=beq_eq.mp (by cases h:AD (AE (o^^^a9 g) f) 0<;>simp_all);apply zs;apply au;intro r;rw[cq,f6,ap]
   cases hm:f.testBit r
   . simp
   . simp only[CH];have z2:=zu r hm;have zv:r < e.length:=by have hs:=j2 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^a9 g)&&&f).testBit r=false:=by rw[<- f6,hz',cq]
     rw[ap,hm,CH,ax,zg] at h0'
     cases hd:(a9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ax,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ap,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ax,ap] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[I6]
 have zf:g.all (g5 (o^^^a9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,cj _ (cj _ t),by simp[zb]⟩
 simp[zf]
lemma H9 {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ a7 e f d:=by
 rw[g] at hw;unfold a7;simp only[bp,bc] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Jd {ws:W F} (d:(ws.map F.tt).Nodup)
  {x y:F} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[ca,bf,ay] at d;rcases bc.mp hx with rfl | hx'<;>rcases bc.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Wf {ws l n j:W F} {a b u1 u2:F}
  (g:(ws.map F.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:F->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ a7 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H9 h (cc.mp e).1 h1.1 h1.2,(cc.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H9 h (cc.mp d).1 h2.1 h2.2,(cc.mp d).2⟩
 exfalso;have f:((ws.filter P).map F.tt).Nodup:=g.sublist (List.filter_sublist.map F.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[ca,BZ,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AU,ca,AU,ca] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Jd g (h ▸ (cc.mp d).1) (by simp) q];exact (cc.mp d).2
   have r:P b=true:=by rw[<- Jd g (h ▸ (cc.mp e).1) (by simp) m];exact (cc.mp e).2
   simp only[List.filter_append,BS,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cr] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ck] at hf;have p:=congrArg BN hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma We {ws k l i:W F} {a b u1 u2 u3:F} {us:W F}
  (m:(ws.map F.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:F->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ a7 k l i,P w=true:=by
 have d:((ws.filter P).map F.tt).Nodup:=m.sublist (List.filter_sublist.map F.tt);rw[hf] at d;simp only[ca,bf,bc,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H9 j (cc.mp g).1 c1.1 c1.2,(cc.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H9 j (cc.mp f).1 c2.1 c2.2,(cc.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,H9 j (cc.mp e).1 c3.1 c3.2,(cc.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Wa {M i:ℕ} {d t:W (ℕ×ℕ)} (k e ls pz m:ℕ)
  (ws:W F) (v:∀ w ∈ ws,c8 M d t w) (hsz:ws.length=m+3)
  (h:(q3 M (2^d.length - 1) e true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>c6 M i k (2^d.length - 1) e (m+2) s.ls s.pz s.ws)=true) :
  Y1 M (2^d.length - 1) e (a5 ws) ls pz (d9 M i k (2^d.length - 1) e m).fTight (U ws)=true:=by
 set q:=2^d.length - 1
 obtain ⟨g,a,f,hs,h1⟩:=(H4 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold u9 at h1;dsimp only at h1
 cases l:l9 ls a.tt (xor M a.tt)
 . rw[l] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) e) e
 . rw[l,p] at h1;simp at h1
 cases u:k4 M (xor M a.tt) ws
 . rw[l,p,u] at h1;simp at h1
 simp only[l,p,u,ai,ae,↓reduceIte,any_append,E4,any_nil,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),x0 (by omega:succ (succ (succ m)) < succ ws.length),
  beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,al,aj,an,br,ah] at h1
 obtain ⟨o,hn⟩:=h1
 have n:b5 false (⟨xor M a.tt,xor q a.lo,xor q a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(g.reverse++f))=oQ (oQ (a5 g) (a5 f)) a.a0:=by
  rw[g3,i8,j6,g2,g2];simp only[b9,d5];ac_rfl
 rw[n] at o
 have x:beq (oQ (a5 ws) a.s1) q=true:=by
  have qa:=v a (hs ▸ by simp)
  apply beq_eq.mpr;rw[g2];apply au;intro r;rw[d5,aw];by_cases hr:r < d.length
  . simp only[hr,decide_true]
    have y:(oQ (oQ (a5 g) (a5 f)) a.a0|||a.s0).testBit r=true:=by
     rw[beq_eq.mp o,ar,aw];simp[hr]
    have ha0:b5 false ws|||a.s1=((b5 false g|||b5 false f)|||a.a0)|||a.s0:=by
     rw[hs,i8,j6,g3,<- Ya qa];apply au;intro j;simp only[ar,b9];cases (b5 false g).testBit j<;>cases (b5 false f).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
    rw[ha0];simpa[g2,d5] using y
  . simp only[hr,decide_false];rw[ar,k8,j2 qa];have h0:ws.any (fun w=>(b9 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[j5 (v w hw)];simp[hr]
    simp[h0,hr]
 have hlen_r:g.length+f.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 unfold Y1;apply (Ju ..).mpr;refine ⟨g,a,f,hs,x,?_⟩;simp only[AH];rw[Jz (h:=hs)];simp only[o,l,p,u,ak];rw[E1 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hn
lemma Wb {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W F) (hsz:ws.length=m+2)
  (h:(q3 M (2^e.length - 1) d true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>c6 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=true) :
  Y2 M (2^e.length - 1) d (a5 ws) ls pz
   (d9 M f g (2^e.length - 1) d m).fTight
   (d9 M f g (2^e.length - 1) d m).fD0 (U ws)=true:=by
 set j:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(H4 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold u9 at h1;dsimp only at h1
 cases n:l9 ls a.tt (xor M a.tt)
 . rw[n] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) d) d
 . rw[n,p] at h1;simp at h1
 cases q:k4 M (xor M a.tt) ws
 . rw[n,p,q] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 simp only[n,p,q,ai,ae,↓reduceIte,any_append,W6,E4,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  g4 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
  ak,ao] at h1
 simp only[af,ah] at h1;unfold Y2;apply (Jv ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Ka (h:=hs)];simp only[n,p,q,ak,af,ah];rcases h1 with ⟨⟨w,x⟩,v,hd⟩ | ⟨r,o,hk⟩
 . left;refine ⟨⟨⟨w,x⟩,v⟩,?_⟩;rw[y4 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right
   have k:b5 false (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=oQ (a5 ws) a.a0:=by
    rw[hs,g3,g3,i8,j6,g2,i8,j6,g3];simp only[b9,d5];ac_rfl
   rw[k] at o
   have t:a5 (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=j:=by
    rw[g2,k];exact beq_eq.mp o
   have u:=E1 M f g j d m (xor M a.tt) (sub (sub pz a.c) a.c)
    (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)) (by simp;omega)
   rw[t] at u;exact ⟨⟨o,r⟩,u.trans hk⟩
lemma Wc {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W F) (hlt:succ ws.length < m+3)
  (h:(q3 M (2^e.length - 1) d true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>c6 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=true) :
  Y3 M (2^e.length - 1) d ws.length (beq (succ (succ ws.length)) (succ (succ (succ m)))) (beq (succ (succ (succ ws.length))) (succ (succ (succ m)))) ls pz
   (d9 M f g (2^e.length - 1) d m).fD0
   (d9 M f g (2^e.length - 1) d m).fD1
   (d9 M f g (2^e.length - 1) d m).fD2 (U ws)=true:=by
 set n:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(H4 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold u9 at h1;dsimp only at h1
 cases j:l9 ls a.tt (xor M a.tt)
 . rw[j] at h1;simp at h1
 cases o:beq (aQ (sub pz a.c) d) d
 . rw[j,o] at h1;simp at h1
 cases r:k4 M (xor M a.tt) ws
 . rw[j,o,r] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 simp only[j,o,r,ai,ae,↓reduceIte,any_append,W6,E4,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  g4 (by omega:ws.length≠succ (succ (succ m))),g4 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,aj,an,ao] at h1
 simp only[af,ah,and_true] at h1;unfold Y3;apply (Jw ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Kb (h:=hs)];simp only[j,o,r,ak,af,ah];rcases h1 with ⟨v,hd⟩ | ⟨t,hk⟩
 . left;refine ⟨v,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k];simp only[↓reduceIte];rw[E3 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
   . rw[g4 k];simp only[ae,↓reduceIte];have q:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(l.reverse++i)).length=ws.length:=by simp;omega
     rw[<- q];rw[I4 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right;refine ⟨t,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[y4 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
   . rw[g4 k] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
     by_cases u:succ (succ (succ ws.length))=m+3
     . rw[beq_eq.mpr u];simp only[↓reduceIte];rw[E3 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
     . rw[g4 u];simp only[ae,↓reduceIte];have p:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)).length=succ ws.length:=by simp;omega
       rw[<- p];rw[I4 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
lemma Xz {M j:ℕ} {y z:W (ℕ×ℕ)} (g k:ℕ) (c:e7)
  (f:(c.ws.map F.tt).Nodup) (i:∀ w ∈ c.ws,c8 M y z w)
  (_p:c.pz < 64^z.length) (_s:∀ l < z.length,32<=a8 c.pz l) (a1:c.ws.length<=k+4) :
  (g8 j c.ws||(m2 M (2^y.length - 1) (f1 z.length) (k+2) c).any (fun q=>c6 M j g (2^y.length - 1) (f1 z.length) (k+2) q.ls q.pz q.ws))=true ->
  c6 M j g (2^y.length - 1) (f1 z.length) (k+3) c.ls c.pz c.ws=true:=by
 intro h;set p:=2^y.length - 1;set gd:=f1 z.length;set r4:=d9 M j g p gd k;unfold c6;dsimp only;rw[I8,x4];rw[af] at h
 cases zm:g8 j c.ws;swap;rfl
 rw[zm] at h;rcases h with h0 | o;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold m2 at o;dsimp only at o;rw[x4] at o
 cases h4:beq c.ws.length (succ (succ (succ (succ k))))
 . rw[h4] at o;simp only[ae,↓reduceIte,any_append,af] at o;have hne4:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have hle3:c.ws.length<=k+3:=by omega
   cases h3:beq c.ws.length (succ (succ (succ k)))
   . have hne3:c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ c.ws.length) (succ (succ (succ k)))
     . dsimp only[d9];have hne2:succ c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zh:succ c.ws.length < k+3:=by omega
       have zo:K3 M p gd (rQ gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r4.fD0 r4.fD1 r4.fD2 (U c.ws)=true:=by
        unfold K3;rw[e8,af];rcases o with hB | hU
        . left;rw[n7];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(H3 ..).mp hB;simp only[AH] at s;obtain ⟨t,hP⟩:=(Jq d zh).mpr s;apply (v8 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
          cases d;exact inl ⟨t,(Dn false rfl zh hs).trans hP⟩;exact inr ⟨t,(Dn true rfl zh hs).trans hP⟩
        . right;exact Wc g gd c.ls c.pz k c.ws zh hU
       by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,Db j h1,zm];exact zo
       simp only[g4 h1];exact zo
     . dsimp only[d9];have x:c.ws.length=k+2:=by have:=beq_eq.mp h2;omega
       unfold Y7;rw[e8,af];rcases o with hB | hU
       . left
         have zc:∀ (ws0f:ac),ws0f=beq (a5 c.ws) p ->
           ∃ m a n b e,c.ws=m.reverse++a::(n.reverse++b::e)/\∃ d:ac,i3 c.ls a.tt b.tt (c5 gd d a b).tt=true /\
            (m7 M j g p gd k c.pz d a b c.ws (a7 m n e)=true \/
             (j7 M j g p gd k c.pz ws0f d a b c.ws (a7 m n e)=true /\
             (ws0f=true\/f5 p (c5 gd d a b::a::a7 m n e)=true\/f5 p (c5 gd d a b::b::a7 m n e)=true))):=fun ws0f zx=>by
          obtain ⟨m,a,n,b,e,hs,d,s⟩:=(H3 ..).mp hB;simp only[AH] at s;rw[H7] at s;dsimp only at s;simp only[g4 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),b9,ae,↓reduceIte,ak,ai,aj,an,ao,true_and] at s;obtain ⟨t,zd,hf,zq⟩:=s;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;rcases zq with ⟨_,zf,hn⟩ | ⟨_,zl,xc,zt,zb,hn⟩ | ⟨_,zk,xb,zt,zb,hn⟩ | ⟨_,zu,v,hn⟩
          . left;unfold m7;simp only[ah];exact ⟨⟨⟨zf,zd⟩,hf⟩,hn⟩
          . right;refine ⟨by unfold j7;simp only[ah,af];exact ⟨zd,inl (inl (inr ⟨⟨⟨⟨⟨xc,zl⟩,zt⟩,zb⟩,hf⟩,hn⟩))⟩,inr (inl zb)⟩
          . right;refine ⟨by unfold j7;simp only[ah,af];exact ⟨zd,inl (inr ⟨⟨⟨⟨⟨xb,zk⟩,zt⟩,zb⟩,hf⟩,hn⟩)⟩,inr (inr zb)⟩
          . right;have zr:b5 false (c5 gd d a b::a::b::a7 m n e)=oQ (a5 c.ws) (c5 gd d a b).s0:=by rw[Cn,<- hs]
            have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have zp:a5 c.ws=p:=Cl d i zg ze (beq_eq.mp (by rwa [<- zr]));have zy:ws0f=true:=by rw[zx,beq_eq.mpr zp]
            have h0eq':oQ p (c5 gd d a b).s0=b5 false (c5 gd d a b::a::b::a7 m n e):=by rw[<- zp,<- zr]
            refine ⟨by unfold j7;simp only[ah,af];exact ⟨zd,inr ⟨⟨⟨⟨zy,zu⟩,by rw[h0eq'];exact v⟩,hf⟩,hn⟩⟩,inl zy⟩
         have z1:∀ {d a b m n e w},c.ws=m.reverse++a::(n.reverse++b::e)->w ∈ a7 m n e->g5 (p^^^a9 c.ws) w=false ->
           ¬ (f5 p (c5 gd d a b::a::a7 m n e)=true\/f5 p (c5 gd d a b::b::a7 m n e)=true):=fun hs hw hv hd=>by
          rcases hd with hd1 | zo
          . rw[Jc f i hs (inl rfl) hw hv] at hd1;cases hd1
          . rw[Jc f i hs (inr rfl) hw hv] at zo;cases zo
         cases z0:beq (a5 c.ws) p
         . dsimp only[CF];rw[Ma]
           cases hf:c.ws.filter (fun w=>!g5 (xor p (a9 c.ws)) w) with
           | nil =>
            rw[n7];apply (v8 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm;have hK:=u.elim E0 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
            cases d;exact inl ⟨t,(B1 false false x hs (by simp)).trans hK⟩;exact inr ⟨t,(B1 false true x hs (by simp)).trans hK⟩
           | cons u1 x2=>cases x2 with
            | nil =>
             dsimp only;rw[Kw,n7];apply (v8 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm;refine ⟨m,a,n,b,e,hs,?_⟩
             have za:AA (AA (m7 M j g p gd k c.pz d a b c.ws (a7 m n e)) (j7 M j g p gd k c.pz false d a b c.ws (a7 m n e)) (beq b.tt u1.tt)) (j7 M j g p gd k c.pz false d a b c.ws (a7 m n e)) (beq a.tt u1.tt)=true:=by
              rcases u with hd | ⟨hk,h0 | z2⟩
              . cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact E0 hd
              . cases h0
              . have xa:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by
                 by_contra hnot;push Not at hnot;have zz:=cc.mp (hf ▸ (by simp:u1 ∈ [u1]));exact z1 hs (H9 hs zz.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using zz.2) z2
                rcases xa with ha1 | zf;rw[ha1];exact hk;rw[zf];cases beq a.tt u1.tt<;>exact hk
             cases d;exact inl ⟨t,(Dd false x hs).trans za⟩;exact inr ⟨t,(Dd true x hs).trans za⟩
            | cons u2 x1 =>
             obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm
             cases x1 with
             | nil =>
              dsimp only;rw[Kx,n7];apply (v8 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have za:AA (AA (m7 M j g p gd k c.pz d a b c.ws (a7 m n e)) (AA (m7 M j g p gd k c.pz d a b c.ws (a7 m n e)) (j7 M j g p gd k c.pz false d a b c.ws (a7 m n e)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (m7 M j g p gd k c.pz d a b c.ws (a7 m n e)) (j7 M j g p gd k c.pz false d a b c.ws (a7 m n e)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by
               rcases u with hd | ⟨hk,h0 | z2⟩
               . cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact E0 hd
               . cases h0
               . have qa:a.tt=u1.tt/\b.tt=u2.tt:=by by_contra hnot;obtain ⟨w,hw,hv⟩:=Wf f hs (fun w=>!g5 (p^^^a9 c.ws) w) hf hnot;exact z1 hs hw (by simpa using hv) z2
                 rw[beq_eq.mpr qa.1,beq_eq.mpr qa.2];exact hk
              cases d;exact inl ⟨t,(De false x hs).trans za⟩;exact inr ⟨t,(De true x hs).trans za⟩
             | cons u3 tl3 =>
              dsimp only;rw[X5,n7];apply (v8 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have hd:m7 M j g p gd k c.pz d a b c.ws (a7 m n e)=true:=by
               rcases u with hd | ⟨_,h0 | z2⟩;exact hd;cases h0;obtain ⟨w,hw,hv⟩:=We f hs (fun w=>!g5 (p^^^a9 c.ws) w) hf;exact (z1 hs hw (by simpa using hv) z2).elim
              cases d;exact inl ⟨t,(O5 false x hs).trans hd⟩;exact inr ⟨t,(O5 true x hs).trans hd⟩
         . rw[n7];apply (v8 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc true z0.symm;have hK:=u.elim E0 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
           cases d;exact inl ⟨t,(B1 true false x hs (fun _=>beq_eq.mp z0)).trans hK⟩;exact inr ⟨t,(B1 true true x hs (fun _=>beq_eq.mp z0)).trans hK⟩
       . exact inr (Wb g gd c.ls c.pz k c.ws x hU)
   . dsimp only[d9];have zi:=beq_eq.mp h3;unfold Y6;rw[e8,af];rcases o with hB | hU
     . left;obtain ⟨m,a,n,b,e,hs,d,s⟩:=(H3 ..).mp hB;simp only[AH] at s;rw[H7] at s;dsimp only at s;simp only[Y4 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),x0 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,g4 (by omega:succ c.ws.length≠succ (succ (succ k))),b9,ae,↓reduceIte,ak,ai,aj,an,ao,true_and,false_and,or_false] at s;obtain ⟨t,zd,hf,zq⟩:=s
       cases z0:beq (a5 c.ws) p
       . rw[X5,n7];apply (v8 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
         have hD:E5 M j g p gd k c.pz d a b c.ws (a7 m n e)=true:=by
          rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨_,v,_⟩ | ⟨_,v,_⟩
          . unfold E5;simp only[ah];exact ⟨⟨⟨⟨⟨zf,zd⟩,zw⟩,zb⟩,hf⟩,hn⟩
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:a5 c.ws=p:=Cl d i zg ze (by
             apply au;intro r;rw[d5,ar,aw]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[H6,u4,aw,decide_eq_true hr] at h1
               have zj:(oQ (oQ (a5 (a7 m n e)) (c5 gd d a b).s0) a.s0).testBit r=true->((a5 c.ws).testBit r||(c5 gd d a b).s0.testBit r)=true:=by
                intro ht;rw[g2,hs,i8,j6,g3,i8,j6,g3];rw[g2,a7,i8,j6,i8,j6] at ht;simp only[d5,b9,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(a5 c.ws).testBit r=false:=by rw[g2,k8];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[j5 (i w hw)];simp[hr]
               have zs:(c5 gd d a b).s0.testBit r=false:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,n9,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:a5 c.ws=p:=Cl d i zg ze (by
             apply au;intro r;rw[d5,ar,aw]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[H6,u4,aw,decide_eq_true hr] at h1
               have zj:(oQ (oQ (a5 (a7 m n e)) (c5 gd d a b).s0) b.s0).testBit r=true->((a5 c.ws).testBit r||(c5 gd d a b).s0.testBit r)=true:=by
                intro ht;rw[g2,hs,i8,j6,g3,i8,j6,g3];rw[g2,a7,i8,j6,i8,j6] at ht;simp only[d5,b9,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(a5 c.ws).testBit r=false:=by rw[g2,k8];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[j5 (i w hw)];simp[hr]
               have zs:(c5 gd d a b).s0.testBit r=false:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,n9,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
         cases d;exact inl ⟨t,(Cu false zi hs).trans hD⟩;exact inr ⟨t,(Cu true zi hs).trans hD⟩
       . apply (Jn zi).2 f;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;unfold y6;simp only[ah,af];refine ⟨zd,?_⟩;rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨zl,v,hn⟩ | ⟨zk,v,hn⟩
         . exact inl (inl ⟨⟨⟨⟨zf,(af ..).mp zw⟩,zb⟩,hf⟩,hn⟩)
         . exact inl (inr ⟨⟨⟨by rw[H6,u4] at v;exact v,zl⟩,hf⟩,hn⟩)
         . exact inr ⟨⟨⟨by rw[H6,u4] at v;exact v,zk⟩,hf⟩,hn⟩
     . exact inr (Wa g gd c.ls c.pz k c.ws i zi hU)
 . rw[h4] at o;simp only[↓reduceIte] at o;dsimp only[d9];have zn:=beq_eq.mp h4
   cases z0:beq (a5 c.ws) p;rw[<- g2,z0] at o;simp at o
   dsimp only;rw[<- g2,z0] at o;simp only[↓reduceIte] at o;rw[Jh];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(H3 ..).mp o;simp only[AH] at s;obtain ⟨t,hP⟩:=(Je d zn).mpr s;apply (v8 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
   cases d;exact inl ⟨t,(Cz false zn hs).trans hP⟩;exact inr ⟨t,(Cz true zn hs).trans hP⟩
lemma aE {M zi:ℕ} {xd:ℕ->ad ℕ} {t:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ t,M.testBit pq.1=true/\zi.testBit pq.1=true /\
            M.testBit pq.2=true/\zi.testBit pq.2=false)
  (xh:∀ p ∈ f,p.1&&&M=p.1/\zi&&&p.1≠0/\zi&&&p.1≠p.1 /\
   1 <= p.2/\¬ i0 (c9 p.1) (e6 p.1) (zi&&&p.1) (p.2 - 1) (xd p.1))
  {k ls pz:ℕ} {zs:W ℕ} {ws:W F}
  (ya:(ws.map F.tt).Nodup) (xz:∀ w ∈ ws,c8 M t f w)
  (xq:s6 xd f (k+3) pz ws)
  (ua:q1 (c9 M) (e6 M) zi ls zs (ws.map F.tt).toFinset)
  (uv:zs.length <= k+3) (vc:ws.map F.tt≠[zi]) :
  ∃ c ∈ m2 M (2^t.length - 1) (f1 f.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,c8 M t f w) /\
    s6 xd f (k+2) c.pz c.ws /\
    q1 (c9 M) (e6 M) zi c.ls zs' (c.ws.map F.tt).toFinset:=by
 have uy:=A9 ua
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=U9 ya ua;exact absurd (by simp[hx]) vc
 | cons z zs' =>
  rcases ua with ⟨s',⟨A,m,vb,xu,xp,hs,rfl⟩,xk⟩;have y:=A9 xk;have xs:z ∉ m:=fun hm=>xp (hs ▸ bw _ hm);have hle':zs'.length <= k+2:=by simp only[bg] at uv;omega
  have yo:=t9 y;rw[bv xs] at yo
  have xm:∀ l < f.length,32 <= a8 pz l :=
   (D8 f.length pz xq.1).mp (I2 xh ya xz xq uy uv)
  let z2:=2^t.length - 1;let gd:=f1 f.length
  have zj:∀ (chkT chkS:ac) (cls zh:ℕ) (g:W F),
    (g.map F.tt).Nodup->(∀ w ∈ g,c8 M t f w) ->
    (g.map F.tt).toFinset=insert z m ->
    (chkT=true->g.length=k+3)->(chkS=true->g.length=k+2) ->
    ⟨cls,zh,g⟩ ∈ v0 z2 chkT chkS cls zh g:=by
   intro chkT chkS cls zh g hnc o z1 hT hS;unfold v0;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Co hp hnc o (z1 ▸ y) hle' (hS rfl);simp[hd,z2]
   . have h0:=B2 hp hnc o (z1 ▸ y) hle' (hT rfl);simp[h0,z2]
  rcases vb with ⟨a_tt,b_tt,un,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have xx:a_tt ∈ ws.map F.tt:=az.mp (hs ▸ bx _ (by simp));have um:b_tt ∈ ws.map F.tt:=az.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yi,rfl⟩:=ay.mp xx;obtain ⟨wb,yh,rfl⟩:=ay.mp um;have up:wa≠wb:=fun he=>un (congrArg F.tt he)
    have go:∀ {d:ac} {a b:F} {l0 l1 u:W F},
      ws=l0++(a::(l1++(b::u))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ m ->
      z ∈ c9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ g:W F,(g.map F.tt).Nodup->(∀ w ∈ g,c8 M t f w) ->
       (g.map F.tt).toFinset=insert z m->b5 d g=z2) ->
      ∃ c ∈ o9 M z2 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,c8 M t f w) /\
        s6 xd f (k+2) c.pz c.ws /\
        q1 (c9 M) (e6 M) zi c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d a b l0 l1 u xe yz hz' u3 ul;let r:=l0++l1++u
     have ze:ws.Perm (a::b::r):=by
      rw[xe];have X:(l0++(a::(l1++(b::u)))).Perm (a::(l0++(l1++(b::u)))):=BT
      have A7:(l0++(l1++(b::u))).Perm (b::(l0++l1++u)):=by
       simpa[bd] using (BT (l₁:=l0++l1) (a:=b) (l₂:=u))
      exact X.trans (A7.cons a)
     have xc:((a::b::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp ya;have xg:a.tt ∉ r.map F.tt:=fun hm=>(bf.mp xc).1 (cj _ hm);have yf:b.tt ∉ r.map F.tt:=(bf.mp (bf.mp xc).2).1;have x2:(r.map F.tt).Nodup:=(bf.mp (bf.mp xc).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xc).1 (by simp[he]);have ug:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:c8 M t f a:=xz a (ze.mem_iff.mpr (by simp));have x1:c8 M t f b:=xz b (ze.mem_iff.mpr (by simp));have qa:∀ w ∈ r,c8 M t f w:=fun w hw=>xz w (ze.mem_iff.mpr (by simp[hw]));have z0:=bj.mp hz'
     have uk:k4 M z ws=true :=
      Km z0.2.1 z0.2.2 (fun hm=>xp (az.mpr hm))
     have ui:i3 ls a.tt b.tt z=true:=aZ ls a.tt b.tt z u3
     have us:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bk] at z0;rcases z0.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zv⟩:=us;let yn:=if e then a.lo|||b.lo else a.lo&&&b.lo;let ys:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xy:=yn^^^ys;let ym:=yn&&&xy;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let ur:=xy^^^ym;let znc:=k9 f.length^^^zc;let nw:F:=⟨z,yn,ys,ym,xy,ur,za,zb,zc,znc⟩
     have zq:c8 M t f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zv yn ys xy ym ur za zb zc znc nw ⊢
      . subst zv;exact bE zg x1
      . subst zv;exact gH zg x1
     have zw:∀ v,v ∈ r.map F.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by
       ext x;simp[(ze.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ m:=by
       rw[<- ye,<- yz]
      simp only[bh,BE,bk,az] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xg (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let n:ac:=decide (a.tt ∈ m);let zt:ac:=decide (b.tt ∈ m);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yb:=Vc (nw:=nw) e zg x1 zv rfl hz' ze xq xm n zt;have zk:=yb.1;have zl:=yb.2.1
     have yg:∃ g zh,
       g=(match n,zt with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zh=(match n,zt with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (g.map F.tt).Nodup/\(∀ w ∈ g,c8 M t f w) /\
       (g.map F.tt).toFinset=insert z m/\g.length <= k+3:=by
      have zz:z ∉ r.map F.tt:=fun hm=>xs (zw z |>.mp hm).1;have xt:z≠a.tt:=fun he=>xp (yz ▸ by simp[he])
      have yv:z≠b.tt:=fun he=>xp (yz ▸ by simp[he])
      cases zy:n<;>cases yq:zt
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using yq
        have q:((nw::r).map F.tt).Nodup:=bf.mpr ⟨zz,x2⟩
        have zn:((nw::r).map F.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length <= k+3:=by
         rw[<- cd F.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::r,zd,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;exact qa w hw,zn,s⟩
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using yq
        have q:((nw::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yv,zz],bf.mpr ⟨yf,x2⟩⟩
        have zn:((nw::b::r).map F.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length <= k+3:=by
         rw[<- cd F.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact x1;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using yq
        have q:((nw::a::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xt,zz],bf.mpr ⟨xg,x2⟩⟩
        have zn:((nw::a::r).map F.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length <= k+3:=by
         rw[<- cd F.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using yq
        have q:((nw::a::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xt,yv,zz],bf.mpr ⟨by simp[hab',xg],bf.mpr ⟨yf,x2⟩⟩⟩
        have zn:((nw::a::b::r).map F.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length <= k+3:=by
         rw[<- cd F.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;rcases bc.mp hw with rfl | hw;exact x1;exact qa w hw,zn,s⟩
     obtain ⟨g,zh,zu,zo,hnc,o,z1,s⟩:=yg;have hstep_inv':s6 xd f (k+2) zh g:=by rw[zu,zo];exact zk
     have zf:zh&&&gd=gd:=I2 xh hnc o hstep_inv' (z1 ▸ y) hle'
     have xl:zd&&&gd=gd:=by
      rw[D8 f.length zd zl];intro l hl;have yl:=(D8 f.length zh hstep_inv'.1).mp zf l hl
      have hsub_le:a8 zh l <= a8 zd l:=by
       rw[zo];have zr:=n2 zg;have xj:=n2 x1
       have uo:∀ j < f.length,31 <= a8 zd j:=by
        intro j hj;have hq:a8 zd j+a8 nw.c j=a8 pz j+a8 (a.c&&&b.c) j:=(yb.2.2 j hj).2;have:=xm j hj;have:=(n2 zq).2 j hj |>.1;omega
       cases n<;>cases zt
       . exact le_refl _
       . rw[(k7 f.length zd b.c zl xj.1 (fun j hj=>by
          have:=uo j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw[(k7 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=uo j hj;have:=(zr.2 j hj).1;omega)).2 l hl];omega
       . have u1:=k7 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=uo j hj;have:=(zr.2 j hj).1;omega)
         have v1:=k7 f.length (zd - a.c) b.c u1.1 xj.1 (fun j hj=>by
          rw[u1.2 j hj];have:=uo j hj;have:=(zr.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw[v1.2 l hl,u1.2 l hl];omega
      omega
     have xr:b5 d g=z2:=ul g hnc o z1
     have zp:AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u)=b5 d r:=by
      simp[r,i8,bl]
     have uq:⟨z,zh,g⟩ ∈ l8 M z2 gd d (k+3) ws.length ls pz ws a b (b9 d a) (b9 d b)
       (AF (AF 0 (b5 d l0)) (b5 d l1)) r u e:=by
      unfold l8
      have hpor':i3 ls a.tt b.tt (if e then AF a.tt b.tt else AE a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simpa[f6,d5,<- zv] using ui
      have hfr':(if e then F3 M z ws else E8 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Vb uk
       . exact Vj uk
      have ux:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xh p hp).2.1 (by rw[h0,BX])
      have u2:(if e then AI pz (AF (AE a.b b.nc) (AE b.b a.nc))
        else AI pz (AF (AE a.a b.nc) (AE b.a a.nc)))=zd:=by
       have h1:=Zs ux zg x1 xq.1 xm (fun l hl=>(xq.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yc:AD (AE zd gd) gd=true:=beq_eq.mpr xl;simp only[hpor',u2,yc,ai,ae,↓reduceIte]
      have xf:AF (AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u)) (if d then xy else ym) =
        b9 d nw|||b5 d r:=by
       rw[zp,d5,bm];cases d<;>rfl
      have xv:(⟨if e then AF a.tt b.tt else AE a.tt b.tt,
        if e then AF a.lo b.lo else AE a.lo b.lo,
        if e then AF a.hi b.hi else AE a.hi b.hi,
        AE (if e then AF a.lo b.lo else AE a.lo b.lo) (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi)),
        AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi),
        AK (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi)) (AE (if e then AF a.lo b.lo else AE a.lo b.lo) (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi))),
        if e then AE a.a b.a else AF a.a b.a,
        if e then AF a.b b.b else AE a.b b.b,
        AF (if e then AE a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AE a.b b.b),
        AK (Nat.shiftRight gd 5) (AF (if e then AE a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AE a.b b.b))⟩:F)=nw:=by
       have uz:gd>>>5=k9 f.length:=Wj f.length
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simp[nw,zv,yn,ys,xy,ym,ur,za,zb,zc,znc,uz]
      have ut:(if e then AF a.tt b.tt else AE a.tt b.tt)=z:=by
       cases e<;>simp[zv]
      have yt:AE (if e then AF a.lo b.lo else AE a.lo b.lo)
        (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yu:AK (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi))
        (AE (if e then AF a.lo b.lo else AE a.lo b.lo) (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yr:AF (AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u))
        (if d then AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi)
         else AE (if e then AF a.lo b.lo else AE a.lo b.lo) (AK (if e then AF a.lo b.lo else AE a.lo b.lo) (if e then AF a.hi b.hi else AE a.hi b.hi))) =
        b9 d nw|||b5 d r:=by
       cases e<;>simpa[yn,ys,xy,ym,f6,d5,s8] using xf
      rw[xv,ut,yr,zp,yu,yt];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases zy:n<;>cases yq:zt<;>simp only[zy,yq] at zu zo
      . subst zu;subst zo;left;left;left;have zm:AQ (AI ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1 <= k+3;simp at s;omega);have zx:AD (b9 d nw|||b5 d r) z2=true:=by simpa[beq_eq,g3] using xr
        have yx:(!(d&&AD ws.length (k+3))||(AD (AF (b5 d r) nw.s0) z2||AD (AF (b5 d r) nw.a0) z2))=true:=by
         cases yd:d&&AD ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uu⟩:=ag.mp yd;have hlen0':=beq_eq.mp uu;exact Kh hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,zx,yx,di,↓reduceIte]
        exact zj false (d&&AD ws.length (k+3)) z zd (nw::r) hnc o z1 (by simp)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;right;have zm:AQ ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xb:AD (AE (AI zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zx:AD (AF (b9 d nw|||b5 d r) (b9 d b)) z2=true:=by
         rw[beq_eq,d5,<- xr,g3,g3];apply au;intro i;simp only[ar]
         cases (b9 d nw).testBit i<;>cases (b5 d r).testBit i<;>cases (b9 d b).testBit i<;>rfl
        have yw:(!(d&&AD (AJ ws.length) (k+3))||s7 z2 (b5 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yd:d&&AD (AJ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xw⟩:=ag.mp yd;have hlen1':=beq_eq.mp xw;exact Ki hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,xb,zx,yw,CA,di,↓reduceIte]
        exact zj (d&&AD ws.length (k+3)) (d&&AD (AJ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;left;right;have zm:AQ ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xb:AD (AE (AI zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zx:AD (AF (b9 d nw|||b5 d r) (b9 d a)) z2=true:=by
         rw[beq_eq,d5,<- xr,g3,g3];apply au;intro i;simp only[ar]
         cases (b9 d nw).testBit i<;>cases (b5 d r).testBit i<;>cases (b9 d a).testBit i<;>rfl
        have yw:(!(d&&AD (AJ ws.length) (k+3))||s7 z2 (b5 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yd:d&&AD (AJ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xw⟩:=ag.mp yd;have hlen1':=beq_eq.mp xw;exact Ki hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,xb,zx,yw,CA,di,↓reduceIte]
        exact zj (d&&AD ws.length (k+3)) (d&&AD (AJ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;right;have zm:AQ (AJ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xb:AD (AE (AI (AI zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zm,xb,di,↓reduceIte]
        exact zj (d&&AD (AJ ws.length) (k+3)) (d&&AD (AJ (AJ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yp:⟨z,zh,g⟩ ∈ o9 M z2 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yy:⟨z,zh,g⟩ ∈ o9 M z2 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::u)))) [] 0:=by
       apply Vn l0 [] 0 l1 u ⟨z,zh,g⟩;have v2:a7 (l0.reverse++[]) l1.reverse u=r:=by simp[a7,r]
       rw[v2]
       cases e
       . exact inl uq
       . exact inr uq
      rwa [<- xe] at yy
     exact ⟨⟨z,zh,g⟩,yp,zs',hle',hnc,o,hstep_inv',z1 ▸ xk⟩
    unfold m2;simp only[x4];split_ifs with yj hcut0
    . have hlen_t:ws.length=k+4:=beq_eq.mp yj
      have xi:∀ (g:W F),(g.map F.tt).Nodup->(∀ w ∈ g,c8 M t f w) ->
        (g.map F.tt).toFinset=insert z m->b5 false g=z2:=by
       intro g hnc o z1
       have hwr:ws.length <= m.card+2:=by
        rw[<- cd F.tt,<- cb ya,hs];have h1:=ch ({wa.tt,wb.tt}:ad ℕ) m;have h2:=cw wa.tt {wb.tt};simp at h2;omega
       have uw:g.length=k+3:=by
        rw[<- cd F.tt,<- cb hnc,z1,bv xs];omega
       exact B2 hp hnc o (z1 ▸ y) hle' uw
      have xa:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xu with h0 | hm | ud
       . exact inl h0
       . simp only[bh,bk] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr ud))
      obtain ⟨l0,l1,u,xe | xe⟩:=Lr yi yh up
      . exact go xe hs hz xa xi
      . exact go xe (by rw[hs,Finset.pair_comm]) (Lf M wa.tt wb.tt ▸ hz) (by tauto) xi
    . exfalso;have h0:=B2 hp ya xz uy uv (beq_eq.mp yj);simp[h0] at hcut0
    . have xa:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xu with h0 | hm | ud
       . exact inl h0
       . simp only[bh,bk] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr ud))
      obtain ⟨l0,l1,u,xe | xe⟩:=Lr yi yh up
      . obtain ⟨c,hc,rest_ex⟩:=go xe hs hz xa (fun _ _ o z1=>E2 hp o (z1 ▸ y));exact ⟨c,BU _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go xe (by rw[hs,Finset.pair_comm]) (Lf M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ o z1=>E2 hp o (z1 ▸ y))
        exact ⟨c,BU _ hc,rest_ex⟩
  . have xx:a_tt ∈ ws.map F.tt:=az.mp (hs ▸ bx _ (by simp));obtain ⟨a,ue,rfl⟩:=ay.mp xx;have z0:=bj.mp hz;have xo:z=M^^^a.tt:=bk.mp z0.1
    have uf:ws.length <= k+3:=by
     rw[<- cd F.tt,<- cb ya,hs];have:=ch ({a.tt}:ad ℕ) m;rw[cf] at this;omega
    have uk:k4 M z ws=true :=
     Km z0.2.1 z0.2.2 (fun hm=>xp (az.mpr hm))
    have uh:l9 ls a.tt z=true:=aM ls a.tt z (by
     rcases xu with h0 | hm | ud
     . exact inl h0
     . exact inr (inl (bk.mp hm))
     . exact inr (inr ud))
    obtain ⟨l0,u,xe⟩:=BM ue;let r:=l0++u;have ze:ws.Perm (a::r):=by rw[xe];exact BT
    have yk:((a::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp ya;have xg:a.tt ∉ r.map F.tt:=(bf.mp yk).1;have x2:(r.map F.tt).Nodup:=(bf.mp yk).2;have ug:ws.length=r.length+1:=by simpa using ze.length_eq
    have zg:c8 M t f a:=xz a ue;have qa:∀ w ∈ r,c8 M t f w:=fun w hw=>xz w (ze.mem_iff.mpr (by simp[hw]));let nw:F:=⟨z,z2^^^a.lo,z2^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
    have zq:c8 M t f nw:=by
     subst xo;exact bF (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xh p h).1) zg
    have zw:∀ v,v ∈ r.map F.tt<->v ∈ m/\v≠a.tt:=by
     intro v
     have ye:(ws.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by
      ext x;simp[(ze.map F.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ m:=by rw[<- ye,<- hs]
     simp only[bh,BE,bk,az] at he;constructor
     . intro hv;have uj:v≠a.tt:=fun h=>xg (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
       . exact absurd h1 uj
       . exact ⟨hr,uj⟩
     . rintro ⟨hv,uj⟩;rcases he.mpr (inr hv) with h1 | hr
       . exact absurd h1 uj
       . exact hr
    let n:ac:=decide (a.tt ∈ m);have yb:=Vk (nw:=nw) (fun p h=>(xh p h).1) zg xo rfl hz ze xq xm n;have zk:=yb.1;have zl:=yb.2.1;have zz:z ∉ r.map F.tt:=fun hm=>xs (zw z |>.mp hm).1;have xt:z≠a.tt:=fun he=>xp (hs ▸ by simp[he])
    let g:=if n then nw::a::r else nw::r;let zh:=if n then (pz - a.c) - a.c else pz - a.c
    have q:(g.map F.tt).Nodup:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . exact bf.mpr ⟨zz,x2⟩
     . exact bf.mpr ⟨by simp[nw,xt,zz],bf.mpr ⟨xg,x2⟩⟩
    have o:∀ w ∈ g,c8 M t f w:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . intro w hw;rcases bc.mp hw with rfl | hw;exact zq;exact qa w hw
     . intro w hw;rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;exact qa w hw
    have z1:(g.map F.tt).toFinset=insert z m:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . have ha':a.tt ∉ m:=by simpa[n] using zy
       ext v;simp only[ca,AP,bh,az,zw,nw];constructor
       . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
       . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ m:=by simpa[n] using zy
       ext v;simp only[ca,AP,bh,az,zw,nw];constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
       . rintro (rfl | hv);exact inl rfl
         by_cases h1:v=a.tt
         . exact inr (inl h1)
         . exact inr (inr ⟨hv,h1⟩)
    have s:g.length <= k+3:=by
     rw[<- cd F.tt,<- cb q,z1,bv xs];omega
    have zf:zh&&&gd=gd:=I2 xh q o zk (z1 ▸ y) hle'
    have xl:(pz - a.c)&&&gd=gd:=by
     rw[D8 f.length (pz - a.c) zl];intro l hl;have yl:=(D8 f.length zh zk.1).mp zf l hl
     cases zy:n<;>simp only[zh,zy,↓reduceIte,ae] at yl
     . exact yl
     . have zr:=n2 zg
       have u1:=k7 f.length (pz - a.c) a.c zl zr.1
        (fun j hj=>by rw[(yb.2.2 j hj).2];have:=xm j hj;have:=(zr.2 j hj).1;omega)
       rw[u1.2 l hl] at yl;omega
    have xr:b5 true g=z2:=E2 hp o (z1 ▸ y)
    have zp:AF (AF 0 (b5 true l0)) (b5 true u)=b5 true r:=by
     simp[r,i8]
    have va:⟨z,zh,g⟩ ∈ u9 M z2 gd true (k+3) ws.length ls pz ws a (AF 0 (b5 true l0)) r u:=by
     unfold u9;have hpor':l9 ls a.tt (AK M a.tt)=true:=by simpa[s8,<- xo] using uh
     have hpz0':AD (AE (AI pz a.c) gd) gd=true:=beq_eq.mpr xl;have hfr':k4 M (AK M a.tt) ws=true:=by simpa[s8,<- xo] using uk
     simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
     have xv:(⟨AK M a.tt,AK z2 a.lo,AK z2 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw:=by
      simp[nw,xo]
     have xf:AF (AF (AF 0 (b5 true l0)) (b5 true u)) a.s1=b9 true nw|||b5 true r:=by
      rw[zp,d5,bm];rfl
     rw[xv,xf,zp,show AK M a.tt=z from xo.symm]
     cases zy:n<;>simp only[g,zh,zy,↓reduceIte,ae] at q o z1 s zf xr ⊢
     . left;have zm:AQ ws.length (k+3)=true:=ble_eq.mpr uf;have zx:AD (b9 true nw|||b5 true r) z2=true:=by simpa[beq_eq,g3] using xr
       have yx:(!(true&&AD (AJ ws.length) (k+3))||(AD (AF (b5 true r) a.a0) z2||AD (AF (b5 true r) a.s0) z2))=true:=by
        cases yd:AD (AJ ws.length) (k+3)
        . simp
        . simp only[ak,ai,ao];have xw:=beq_eq.mp yd;simpa[nw] using Kh hp q o (z1 ▸ y) hle' (by simp;omega)
       simp only[zm,zx,yx,CA,di,↓reduceIte]
       exact zj (true&&AD ws.length (k+3)) (true&&AD (AJ ws.length) (k+3)) z (pz - a.c) (nw::r) q o z1
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
     . right;have zm:AQ (AJ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xb:AD (AE (AI (AI pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf;simp only[zm,xb,di,↓reduceIte]
       exact zj (true&&AD (AJ ws.length) (k+3)) (true&&AD (AJ (AJ ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) q o z1
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
    have uc:⟨z,zh,g⟩ ∈ q3 M z2 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have yy:⟨z,zh,g⟩ ∈ q3 M z2 gd true (k+3) ws.length ls pz ws (l0++(a::u)) [] 0:=by
      apply Xx l0 [] 0 u ⟨z,zh,g⟩;simpa[r] using va
     rwa [<- xe] at yy
    unfold m2;simp only[x4]
    have ub:AD ws.length (k+4)=false:=by
     cases hb:AD ws.length (k+4)
     . rfl
     . have:=beq_eq.mp hb;omega
    simp only[ub,ae,↓reduceIte];exact ⟨⟨z,zh,g⟩,List.mem_append_right _ uc,zs',hle',q,o,zk,z1 ▸ xk⟩
lemma Xg {M d:ℕ} {avM_fn:ℕ->ad ℕ} {h:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  (y:d≠0) (v:d≠M)
  (hp:∀ pq ∈ h,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  (o:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ i0 (c9 p.1) (e6 p.1) (d&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:W ℕ) (ws:W F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,c8 M h e w) ->
   s6 avM_fn e k pz ws ->
   q1 (c9 M) (e6 M) d ls zs (ws.map F.tt).toFinset ->
   zs.length <= k ->
   c6 M d (M^^^d) (2^h.length - 1) (f1 e.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws g _ _ f i;have u:zs=[]:=AR (by omega);subst u;obtain ⟨x,rfl,hx⟩:=U9 g f;simp[c6,I7,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws g _ _ f i;exact Jr g (A9 f) i
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws g n _ f i;exact Wo g (fun w hw=>(n w hw).hsubw) y v (A9 f) i
   | succ k =>
    intro ls pz zs ws g n j f i
    have m:ws.length <= k+4:=by
     have hc:=t9 (A9 f);rw[cb g,cd] at hc;omega
    have s:∀ l < e.length,32 <= a8 pz l :=
     (D8 e.length pz j.1).mp (I2 o g n j (A9 f) i)
    apply @Xz M d h e (M^^^d) k ⟨ls,pz,ws⟩
     g n j.1 s m
    rw[af]
    by_cases hg:ws.map F.tt=[d]
    . left;simp[I7,hg]
    . right;rw[bz];obtain ⟨c,hc,zs',hle',hnc,t,r,q⟩:=aE hp o g n j f i hg;exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc t r q hle'⟩
def w7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AD (AE tt m) 0 then 1 else 0)+64*w7 tt rest
def w8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AD (AE tt m) m then 1 else 0)+64*w8 tt rest
lemma Vv (tt:ℕ) (d:W (ℕ×ℕ)) :
  Q6 (w7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[w7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w7;have f:(if AD (AE tt p.1) 0 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[m6];simp only[BH]
     have hm:((if AD (AE tt p.1) 0 then 1 else 0)+64*w7 tt e) % 64 =
       (if AD (AE tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,f6] using he
    | succ l =>
     rw[m5]
     have hd:((if AD (AE tt p.1) 0 then 1 else 0)+64*w7 tt e)/64 =
       w7 tt e:=by omega
     rw[hd];simpa[BI] using ih.2 l (df hl)
lemma Vw (tt:ℕ) (d:W (ℕ×ℕ)) :
  Q6 (w8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[w8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w8;have f:(if AD (AE tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[m6];simp only[BH]
     have hm:((if AD (AE tt p.1) p.1 then 1 else 0)+64*w8 tt e) % 64 =
       (if AD (AE tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,f6] using he
    | succ l =>
     rw[m5]
     have hd:((if AD (AE tt p.1) p.1 then 1 else 0)+64*w8 tt e)/64 =
       w8 tt e:=by omega
     rw[hd];simpa[BI] using ih.2 l (df hl)
lemma Ld {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (o:∀ w ∈ ws,c8 M h d w) (i:ws.length <= 63) :
  f3 ws < 64^d.length /\
  ∀ l < d.length,a8 (f3 ws) l=e9 ws l/\e9 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f3,e9,X3],by simp[e9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,c8 M h d x:=fun x hx=>o x (cj _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n2 k
  have j:=Cm d.length w.c (f3 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change a8 (w.c+f3 e) l=a8 w.c l+e9 e l /\
   a8 w.c l+e9 e l <= e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def f4:ℕ:=36
def e5:ℕ:=68719476735
def g1:ℕ:=15985091105
lemma aL:e5=2^f4 - 1:=by decide +kernel
lemma B6 (r:ℕ):e5.testBit r=decide (r < f4):=by
 rw[aL,aw]
def Ls:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def gJ (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def z4:W (W ac):=Ls.map gJ
def C1:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Iu (M:ℕ):ad ℕ:=(C1.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Ds (M k:ℕ):Prop:=¬ i0 (c9 M) (e6 M) (g1&&&M) k (Iu M)
def K6 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:F):ac :=
 AD (AE w.tt M) w.tt&&!AD w.tt 0&&!AD w.tt M &&
 AD w.lo (q5 e w.tt)&&AD w.hi (q4 e w.tt) &&
 AD w.s1 (AK w.lo w.hi)&&AD w.s0 (AE w.lo w.s1) &&
 AD w.a0 (AK w.s1 w.s0) &&
 AD w.a (w7 w.tt d)&&AD w.b (w8 w.tt d) &&
 AD w.c (AF w.a w.b)&&AD w.nc (AK (k9 d.length) w.c)
def y1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=q5 e w
 let hi:=q4 e w
 let s1:=AK lo hi
 let s0:=AE lo s1
 let a0:=AK s1 s0
 let a:=w7 w d
 let b:=w8 w d
 let c:=AF a b
 let nc:=AK (k9 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then q0 xs d else q0 xs (x::d)
lemma Lb {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (h:K6 M e d w=true):c8 M e d w:=by
 unfold K6 at h;simp only[ah,cl,beq_eq,f6,d5,s8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Vv w.tt d
 . rw[hb];exact Vw w.tt d
def l4 (w:W ac) (g:Gate):W ac :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d6 (F:W (W ac)) (i:ℕ):ℕ:=A3 (F.map fun w=>w.getD i false)
lemma Yg (F:W (W ac)) (i r:ℕ) :
  (F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by
 simp only[cz,CD];cases F[r]?<;>simp
lemma u5 (F:W (W ac)) (i r:ℕ) :
  (d6 F i).testBit r=(F.getD r []).getD i false:=by
 rw[d6,Dl,Yg]
lemma Ed {F:W (W ac)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only[cz,da h,Option.getD_some];exact ce h
lemma Ec {F:W (W ac)} {r:ℕ} (h:F.length <= r):F.getD r []=[]:=by
 simp[BP h]
lemma Yi {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (l4 w g).getD i false=w.getD i false:=by
 simp only[l4,cz];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BP (by simp;omega),BP (by omega)]
lemma Yh {w:W ac} {g:Gate} :
  (l4 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[l4]
lemma Ky (F:W (W ac)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>l4 w g)).getD r []=if r < F.length then l4 (F.getD r []) g else []:=by
 simp only[cz,CD]
 by_cases h:r < F.length
 . simp[h]
 . simp[h]
lemma En {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d6 (F.map (fun w=>l4 w g)) i=d6 F i:=by
 apply au;intro r;rw[u5,u5,Ky]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];rw[Yi (by rw[hl _ (Ed h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ec (db h)]
lemma Zx {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L <= i):d6 F i=0:=by
 apply au;intro r;rw[u5,cq]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Ed h)];exact hi)
 . rw[Ec (db h)];rfl
lemma aR {F:W (W ac)} (hN:F.length=f4) (i r:ℕ) (hr:f4 <= r) :
  (d6 F i).testBit r=false:=by
 rw[u5,Ec (by omega)];rfl
lemma Lp {x:ℕ} (hx:∀ r,f4 <= r->x.testBit r=false):x&&&e5=x:=by
 apply au;intro r;rw[ap,B6]
 by_cases h:r < f4<;>simp[h];exact hx r (db h)
lemma Lz {x:ℕ} (hx:∀ r,f4 <= r->x.testBit r=false):x|||e5=e5:=by
 apply au;intro r;rw[ar,B6]
 by_cases h:r < f4<;>simp[h];exact hx r (db h)
def Ep (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
lemma z3 {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=f4) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < f4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false)) /\
   (f4 <= r->z.testBit r=false)) :
  d6 (F.map (fun w=>l4 w g)) L=z:=by
 apply au;intro r;rw[u5,Ky]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];have:=Yh (w:=F.getD r []) (g:=g);rw[hl _ (Ed h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
lemma aA {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=f4) (av:ad ℕ) (d:∀ i,g7 e5 av (d6 F i))
  (g:Gate) (hg:Ep g) :
  ∃ z,(g7 e5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c9 e5 a b) \/
    (∃ a ∈ av,z ∈ e6 e5 a)) /\
   d6 (F.map (fun w=>l4 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aR hN;have m:∀ r,f4 <= r->e5.testBit r=false:=fun r hr=>by rw[B6];simp;omega
 have hmk':∀ r,r < f4->e5.testBit r=true:=fun r hr=>by rw[B6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨e5,inl (inr (inl rfl)),z3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),z3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨e5,inl (inr (inl rfl)),z3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨d6 F i,inl (d i),z3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u5,GateOp.eval],hi i r⟩
  . refine ⟨d6 F i,inl (d i),z3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u5,GateOp.eval],hi i r⟩
  . refine ⟨e5^^^d6 F i,?_,z3 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:e5^^^d6 F i=0
        . exact inl (inl f)
        . by_cases e:e5^^^d6 F i=e5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨d6 F i,k,bj.mpr ⟨dg _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨d6 F i&&&d6 F j,?_,z3 hl hN _ _ ?_⟩
    . by_cases f:d6 F i&&&d6 F j=0
      . exact inl (inl f)
      . by_cases e:d6 F i&&&d6 F j=e5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Lp (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Lp (hi i)];exact d i
            . by_cases he:d6 F i=d6 F j
              . left;rw[he,cn];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bj.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u5,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨d6 F i|||d6 F j,?_,z3 hl hN _ _ ?_⟩
    . by_cases f:d6 F i|||d6 F j=0
      . exact inl (inl f)
      . by_cases e:d6 F i|||d6 F j=e5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,cv];exact d j
          . rw[hi1,bm,Lz (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cu];exact d i
            . rw[hj1,Lz (hi i)] at e;exact absurd rfl e
            . by_cases he:d6 F i=d6 F j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bj.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u5,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨e5^^^d6 F i,?_,z3 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:e5^^^d6 F i=0
        . exact inl (inl f)
        . by_cases e:e5^^^d6 F i=e5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨d6 F i,k,bj.mpr ⟨dg _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def Q9 (gs:W Gate) (F:W (W ac)):W (W ac) :=
 gs.foldl (fun F g=>F.map (fun w=>l4 w g)) F
lemma aD (gs:W Gate) :
  ∀ F,Q9 gs F=F.map (fun w=>gs.foldl l4 w):=by
 induction gs with
 | nil=>intro F;simp[Q9]
 | cons g gs ih=>intro F;show Q9 gs (F.map (fun w=>l4 w g))=_;rw[ih,List.map_map];rfl
lemma aO (gs:W Gate) (hg:∀ g ∈ gs,Ep g)
  (j:g1≠0) (h:g1≠e5) :
  ∀ (L:ℕ) (F:W (W ac)) (av:ad ℕ),(∀ w ∈ F,w.length=L)->F.length=f4 ->
   (∀ i,g7 e5 av (d6 F i))->∀ o,d6 (Q9 gs F) o=g1 ->
   i0 (c9 e5) (e6 e5) g1 gs.length av:=by
 induction gs with
 | nil =>
  intro L F av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 j
  . exact absurd h1 h
  . exact hmem
 | cons g gs ih =>
  intro L F av hl hN d o ho;obtain ⟨z,hz,e⟩:=aA hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>l4 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,f,rfl⟩:=ay.mp hw;simp[l4,hl w0 f]
  have hN':(F.map (fun w=>l4 w g)).length=f4:=by simp[hN]
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,k,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,g7 e5 av (d6 (F.map (fun w=>l4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact hin
     . rw[En hl g hi];exact d i
    exact inl (ih (fun g hg'=>hg g (cj _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,g7 e5 (insert z av) (d6 (F.map (fun w=>l4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact inr (inr (ci _ _))
     . rw[En hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cy hm))
    exact inr (inl ⟨a,ha,b,hb,k,z,hz,
     ih (fun g hg'=>hg g (cj _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,g7 e5 (insert z av) (d6 (F.map (fun w=>l4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact inr (inr (ci _ _))
     . rw[En hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cy hm))
    exact inr (inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (cj _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma gI:z4.length=f4:=by decide +kernel
lemma Mc:∀ w ∈ z4,w.length=12:=by decide +kernel
lemma Cv:g1≠0/\g1≠e5/\g1&&&e5=g1:=by decide +kernel
lemma aU:(AV 12).all (fun i =>
 let x:=d6 z4 i
 AD x 0||AD x e5||(C1.map (fun u=>AE u e5)).contains x)=true:=by decide +kernel
lemma aT:A3 (Ls.map (fun p=>(15985091105:ℕ).testBit (6*p.1.val+p.2.val)))=g1:=by decide +kernel
def B5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
lemma Wq (i j w k:Nat) :
  (B5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j;simp[B5]
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[B5,ite_eq_left h] using h
   . simp only[B5,ite_eq_right h,ax,ar,
      Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[B5,ite_eq_left h] using h.symm
   . simp only[B5,ite_eq_right h,ax,ar,
      Nat.testBit_two_pow_self,CA]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj];unfold B5
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def i2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>B5 i j (i2 xs w)
def Dc:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Dc xs)
lemma O4 (xs:W (Nat×Nat)) (w k:Nat) :
  (i2 xs w).testBit k=w.testBit (Dc xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Wq i j _ k).trans (ih _)
lemma Wl (xs:W (Nat×Nat)):Function.Injective (i2 xs):=by
 intro x y eq;apply au;intro k;obtain ⟨j,rfl⟩:=(Dc xs).surjective k;simpa only[O4] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Wk (xs:W (Nat×Nat)) (a b:Nat) :
  i2 xs (a&&&b)=i2 xs a&&&i2 xs b:=by
 apply au;intro j;simp only[O4,ap]
lemma Ww (xs:W (Nat×Nat)) (a b:Nat) :
  i2 xs (a|||b)=i2 xs a|||i2 xs b:=by
 apply au;intro j;simp only[O4,ar]
lemma Wm (xs:W (Nat×Nat)) (a b:Nat) :
  i2 xs (a^^^b)=i2 xs a^^^i2 xs b:=by
 apply au;intro j;simp only[O4,ax]
lemma Vx (xs:W (Nat×Nat)):i2 xs 0=0:=by
 apply au;intro j;simp[O4]
lemma Vp (xs:W (Nat×Nat)) (m g:Nat) (k:Nat) (s:ad Nat) :
  i0 (c9 m) (e6 m) g k s ->
  i0 (c9 (i2 xs m)) (e6 (i2 xs m))
   (i2 xs g) k (s.image (i2 xs)):=by
 let f:=i2 xs;have fi:Function.Injective f:=Wl xs;have z0:f 0=0:=Vx xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h;exact BA f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨a,ha,z,hz,d⟩)
  . exact inl (ih s i)
  . obtain ⟨member,pr⟩:=bj.mp hz
    refine inr (inl ⟨f a,BA f ha,f b,BA f hb,
     fun e=>ne (fi e),f z,bj.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Wk xs a b))
      . rcases bk.mp h with rfl;exact bh.mpr (inr (bk.mpr (Ww xs a b)))
    . simpa only[Finset.image_insert] using ih _ d
  . obtain ⟨member,pr⟩:=bj.mp hz
    refine inr (inr ⟨f a,BA f ha,f z,bj.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bk.mp member with rfl;exact bk.mpr (Wm xs m a)
    . simpa only[Finset.image_insert] using ih _ d
def j0 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def f7 (M:ℕ) (A:W ℕ) (k:ℕ):Prop :=
 ¬ i0 (c9 M) (e6 M) (g1&&&M) k (j0 M A)
def K1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::K1 xs (am/2) else K1 xs (am/2)
def b7 (am:ℕ):W ℕ:=K1 C1 am
lemma Wp {M k:ℕ} (h:f7 M C1 k):Ds M k:=h
lemma aH {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):j0 M A ⊆ j0 M A':=by
 intro x hx;simp only[j0,bj,az,ay] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Vg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':f7 M A' k):f7 M A k :=
 fun hb=>h' (V4 hb (aH h))
lemma Vs {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':f7 M A' k):f7 M A k :=
 Vg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma Zh (L:W ℕ):∀ (am a:ℕ),a ∈ K1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[K1] at ha
 | cons x xs ih =>
  intro am a ha;simp only[K1] at ha;split_ifs at ha
  . rcases bc.mp ha with rfl | h'
    . exact bc.mpr (inl rfl)
    . exact bc.mpr (inr (ih _ _ h'))
  . exact bc.mpr (inr (ih _ _ ha))
def J (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop :=
 ∀ (zs:W ℕ) (S:ad ℕ),zs.length <= K->S ⊆ j0 M A->(∀ r ∈ d,r&&&M ∈ S) ->
  ¬ q1 (c9 M) (e6 M) (g1&&&M) 0 zs S
lemma d0 {M K:ℕ} {A:W ℕ} (h:J M A K []) :
  f7 M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Xe hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Xi (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:J M A' K f) (h2:J M A K (w::f)):J M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases bc.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[j0,bj,az,ay] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def l5 (M:ℕ) (d:W ℕ) (l:W F):ac :=
 d.all (fun r=>(l.map F.tt).contains (AE r M))
def g0 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W F :=
 let e:=v3 M d (AV f4)
 let raw:=(A.map (fun x=>AE x M)).filter (fun y=>!AD y 0&&!AD y M)
 (q0 raw []).map (y1 e f)
def w4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W F)
  (A:W ℕ):ac :=
 let g:=v3 M d (AV f4)
 AD (AE M e5) M &&
 AD d (AE g1 M)&&!AD d 0&&!AD d M &&
 AD h (AK M d) &&
 AD k (2^g.length - 1) &&
 AD i (f1 e.length) &&
 AD j (i7 K e) &&
 AQ K 18 &&
 e.all (fun p=>AD (AE p.1 M) p.1 &&
  !AD (AE g1 p.1) 0&&!AD (AE g1 p.1) p.1 &&
  AQ 1 p.2&&AQ p.2 (13+K)) &&
 decide (f.map F.tt).Nodup &&
 f.all (K6 M g e) &&
 A.all (fun x=>let y:=AE x M;AD y 0||AD y M||(f.map F.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>AE x M)).contains w.tt)
lemma Cx {M d ze zn i f K:ℕ} {e:W (ℕ×ℕ)} {z1:W F}
  {A req:W ℕ}
  (zy:w4 M d ze zn i f K e z1 A=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (xd:((z1.sublists.filter (fun l=>l5 M req l&&j4 zn i f K l)).map
   (fun l=>(⟨0,AI f (f3 l),l⟩:e7))).all
   (fun s=>!c6 M d ze zn i K s.ls s.pz s.ws)=true) :
  J M A K req:=by
 unfold w4 at zy
 simp only[ah,cl,beq_eq,ble_eq,f6,s8,
  decide_eq_true_eq,bt,af,bu] at zy
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zl,t⟩,xi⟩,xh⟩,x2⟩,zv⟩,zk⟩,xb⟩,hK13⟩,zm⟩,
  zp⟩,zo⟩,zh⟩,zg⟩:=zy
 have xs:d≠0:=fun he=>by simp[he] at xi
 have xr:d≠M:=fun he=>by simp[he] at xh
 let o:=v3 M d (AV f4)
 have m:∀ pq ∈ o,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Kq M d (AV f4)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ i0 (c9 p.1) (e6 p.1) (d&&&p.1) (p.2 - 1) (j0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zi,xq⟩,xp⟩,xk⟩,_⟩:=zm p hp
  have zb:d&&&p.1=g1&&&p.1:=by
   rw[t,bn,bo M p.1,zi]
  refine ⟨zi,?_,?_,xk,?_⟩
  . rw[zb];intro he;simp[he] at xq
  . rw[zb];intro he;simp[he] at xp
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zm p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z xc xt xe;rw[<- t] at xe;let l:=z1.filter (fun w=>decide (w.tt ∈ S));have xa:l ∈ z1.sublists:=List.mem_sublists.mpr BK
 have z2:(l.map F.tt).Nodup:=by
  have xj:(l.map F.tt).Sublist (z1.map F.tt):=List.Sublist.map F.tt BK;exact zp.sublist xj
 have k:∀ w ∈ l,c8 M o e w:=fun w hw =>
  Lb (zo w (cc.mp hw).1)
 have zx:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,cc,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,yb⟩,rfl⟩;exact yb
  . intro xo;have zq:=xc xo;simp only[j0,bj,az,ay] at zq;rcases zq with ⟨⟨u,zf,rfl⟩,xz,xy⟩;rcases zh u zf with (h0 | h1) | y
    . exact absurd h0 xz
    . exact absurd h1 xy
    . obtain ⟨w,xf,zr⟩:=ay.mp y;exact ⟨w,⟨xf,zr.symm ▸ xo⟩,zr⟩
 have hpor':q1 (c9 M) (e6 M) d 0 zs (l.map F.tt).toFinset:=zx ▸ xe;have htr':=A9 hpor'
 have zz:l.length <= K+1:=by
  have:=t9 htr';rw[cb z2,cd] at this;omega
 have xn:=Jj K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zu:=Ld k (by omega)
 have zc:=k7 e.length (i7 K e) (f3 l) xn.1 zu.1 (fun j g=>by
  have y:e.getD j (0,0) ∈ e:=by
   rw[cz,da g];exact ce g
  have:=z0 _ y;rw[xn.2 j g,(zu.2 j g).1];have:=(zu.2 j g).2;omega)
 have zj:s6 (fun M'=>j0 M' A) e K (f - f3 l) l:=by
  rw[xb];refine ⟨zc.1,fun j g=>?_⟩
  have y:e.getD j (0,0) ∈ e:=by
   rw[cz,da g];exact ce g
  have yk:=v _ y;have hlb:=z0 _ y;rw[zc.2 j g,xn.2 j g,(zu.2 j g).1];have hsl:=(zu.2 j g).2;refine ⟨by omega,0,j0 (e.getD j (0,0)).1 A,dh _,?_,by omega⟩;intro w hw;have zt:w ∈ z1:=(cc.mp hw).1;obtain ⟨u,zf,xg⟩:=ay.mp (zg w zt)
  have ya:w.tt&&&(e.getD j (0,0)).1=u&&&(e.getD j (0,0)).1:=by
   rw[<- xg,bn,bo M _,yk.1]
  rw[ya]
  by_cases h0:u&&&(e.getD j (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD j (0,0)).1=(e.getD j (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bj.mpr ⟨az.mpr (ay.mpr ⟨u,zf,rfl⟩),h0,h1⟩))
 have xm:(f - f3 l)&&&i=i:=by
  rw[zk];exact I2 (avM_fn:=fun M'=>j0 M' A) v z2 k zj htr' z
 have yj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E2 m k htr';rw[hl,C0] at h1
    have x1:0 < o.length:=by
     have xv:∃ b < f4,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xs;apply au;intro b;rw[cq]
      by_cases hb':b < f4
      . by_cases za:M.testBit b=true
        . exact dj.mpr (zd b hb' za)
        . have xl:M.testBit b=false:=dj.mpr za;rw[t,ap,xl,bs]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zl;rw[ap,B6] at this;simp[hb'] at this;exact this
        rw[t,ap,za,bs]
     have xw:∃ b < f4,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xr;apply au;intro b
      by_cases hb':b < f4
      . by_cases za:M.testBit b=true
        . have yc:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[yc,za]
        . have xl:M.testBit b=false:=dj.mpr za;rw[t,ap,xl,bs]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zl;rw[ap,B6] at this;simp[hb'] at this;exact this
        rw[t,ap,za,bs]
     obtain ⟨p,xk,yh,yg⟩:=xv;obtain ⟨q,yf,ye,yd⟩:=xw
     have y:(p,q) ∈ o:=by
      simp only[o,Ct,P2,BQ,ay,cc,List.mem_range,
       ah,cl]
      exact ⟨p,⟨xk,yh,yg⟩,q,⟨yf,ye,yd⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^o.length:=Nat.one_lt_pow (Nat.ne_of_gt x1) (by decide);omega
  . rfl
 have yi:j4 zn i f K l=true:=by
  unfold j4;simp only[yj,aj,ak,ah,ble_eq,beq_eq,f6];refine ⟨⟨⟨zz,xm⟩,?_⟩,?_⟩
  . rw[zv]
    cases xx:AD l.length (K+1)
    . simp only[aj];exact E2 m k htr'
    . simp only[ai];exact B2 m z2 k htr' z (beq_eq.mp xx)
  . split_ifs with h
    . rw[zv];exact Co m z2 k htr' z h
    . rfl
 have qa:l5 M req l=true:=by
  simp only[l5,bt,f6,bu];intro r hr;have xu:=xt r hr;rw[<- zx] at xu;exact az.mp xu
 have zw:l ∈ z1.sublists.filter (fun l=>l5 M req l&&j4 zn i f K l) :=
  cc.mpr ⟨xa,by simp[qa,yi]⟩
 have h1:=Xg (avM_fn:=fun M'=>j0 M' A) xs xr m v K 0
  (f - f3 l) zs l z2 k zj hpor' z
 rw[<- x2,<- zv,<- zk] at h1;have h2:=bt.mp xd ⟨0,AI f (f3 l),l⟩ (ay.mpr ⟨l,zw,rfl⟩);change !c6 M d ze zn i K 0 (f - f3 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Wg (M:ℕ) (p:W F->ac) (L:W (W F)) :
  L.filter (fun l=>l5 M [] l&&p l)=L.filter p:=by
 have h:(fun l=>l5 M [] l&&p l)=p:=by
  funext l;simp[l5]
 rw[h]
lemma Xy {M f g k d e K:ℕ} {h:W (ℕ×ℕ)} {j:W F}
  {A:W ℕ}
  (m:w4 M f g k d e K h j A=true)
  (hL:∀ p ∈ h,f7 p.1 A (p.2 - 1))
  (i:((j.sublists.filter (j4 k d e K)).map
   (fun l=>(⟨0,AI e (f3 l),l⟩:e7))).all
   (fun s=>!c6 M f g k d K s.ls s.pz s.ws)=true) :
  f7 M A K:=by
 refine d0 (Cx (req:=[]) m hL ?_);rw[Wg];exact i
lemma aF (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
  (hM:i2 xs M=M')
  (hT:i2 xs (g1&&&M)=g1&&&M')
  (hA:(j0 M A).image (i2 xs)=j0 M' A')
  (h:f7 M' A' k):f7 M A k:=by
 intro hb;have hb':=Vp xs M (g1&&&M) k (j0 M A) hb;rw[hM,hT,hA] at hb';exact h hb'
def m8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=v3 M d (AV f4)
 AD (AE M e5) M &&
 AD d (AE g1 M)&&!AD d 0&&!AD d M &&
 AD g (AK M d) &&
 AD j (2^f.length - 1) &&
 AD h (f1 e.length) &&
 AD i (i7 K e) &&
 AQ K 18 &&
 e.all (fun p=>AD (AE p.1 M) p.1 &&
  !AD (AE g1 p.1) 0&&!AD (AE g1 p.1) p.1 &&
  AQ 1 p.2&&AQ p.2 (13+K))
lemma Xa (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W F)
  (A:W ℕ) :
  w4 M d g j h i K f e A =
   (m8 M d g j h i K f &&
   decide (e.map F.tt).Nodup &&
   e.all (K6 M (v3 M d (AV f4)) f) &&
   A.all (fun x=>let y:=AE x M;AD y 0||AD y M||(e.map F.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>AE x M)).contains w.tt)):=rfl
lemma Ks:∀ (xs d:W ℕ) (y:ℕ),y ∈ q0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[q0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[q0,ite_eq_left hc,ih,bc];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[q0,ite_eq_right hc,ih,bc,bc];tauto
lemma Xb:∀ (xs d:W ℕ),d.Nodup->(q0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[q0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[q0,ite_eq_left hc];exact ih d h
  . rw[q0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Me (d e:W (ℕ×ℕ)) (w:ℕ):(y1 d e w).tt=w:=by simp[y1]
lemma aC (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (y1 d e)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[ca,ih,Me]
lemma Lc (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (g0 M d e A).map F.tt =
   q0 ((A.map (fun x=>AE x M)).filter (fun y=>!AD y 0&&!AD y M)) [] :=
 aC _ _ _
lemma Zy {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:AE y M=y)
  (h0:AD y 0=false) (h1:AD y M=false) :
  K6 M d e (y1 d e y)=true:=by
 unfold K6 y1;simp only[hy,h0,h1,aj,Nat.beq_refl,CH]
lemma Kz {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:F}
  (hw:w ∈ g0 M d e A) :
  ∃ x ∈ A,w=y1 (v3 M d (AV f4)) e (AE x M) /\
   AD (AE x M) 0=false/\AD (AE x M) M=false:=by
 simp only[g0,ay] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ks _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,cc,ay,ah,
  cl] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma V3 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:m8 M d f j g i K e=true) :
  w4 M d f j g i K e (g0 M d e A) A=true:=by
 rw[Xa,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Lc];exact Xb _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Kz hw;exact Zy (by rw[f6,f6,bn,cn]) h0 h1
 . intro x hx
   show (AD (AE x M) 0||AD (AE x M) M ||
    ((g0 M d e A).map F.tt).contains (AE x M))=true
   rw[Lc]
   cases h0:AD (AE x M) 0
   . cases h1:AD (AE x M) M
     . simp only[ao];apply bu.mpr;apply (Ks _ _ _).mpr;left;simp only[cc,ay,ah,cl];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Kz hw;exact bu.mpr (ay.mpr ⟨x,hx,(Me _ _ _).symm⟩)
lemma Xh {M d h j f g K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:m8 M d h j f g K e=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (i:(((g0 M d e A).sublists.filter (j4 j f g K)).map
   (fun l=>(⟨0,AI g (f3 l),l⟩:e7))).all
   (fun s=>!c6 M d h j f K s.ls s.pz s.ws)=true) :
  f7 M A K :=
 Xy (V3 k) hL i
def u6 (M:ℕ) (e:W ℕ):W F->W (W F)
 | []=>[[]]
 | w::ws =>
  let d:=u6 M e ws
  if e.any (fun r=>AE r M==w.tt) then
   d.map (w::·)
  else
   d++d.map (w::·)
lemma Vf {M:ℕ} {g:W ℕ} {I l:W F}
  (k:List.Sublist l I) (e:(I.map F.tt).Nodup)
  (f:∀ r ∈ g,AE r M ∈ I.map F.tt->AE r M ∈ l.map F.tt) :
  l ∈ u6 M g I:=by
 induction k with
 | slnil=>simp[u6]
 | @cons l ws w hsub' ih =>
  simp only[ca,bf] at e
  have j:g.any (fun r=>AE r M==w.tt)=false:=by
   rw[CG];intro r hr o;have n:AE r M=w.tt:=beq_iff_eq.mp o;have d:w.tt ∈ l.map F.tt:=n ▸ f r hr (by rw[n];exact List.mem_cons_self);exact e.1 ((hsub'.map F.tt).subset d)
  simp only[u6,j,ae,↓reduceIte];exact BU _ (ih e.2 (fun r hr i=>f r hr (cj _ i)))
 | @cons_cons l ws w hsub' ih =>
  simp only[ca,bf] at e
  have m:l ∈ u6 M g ws:=ih e.2 (fun r hr i=>by
   have p:AE r M≠w.tt:=fun h=>e.1 (h ▸ i);have d:=f r hr (cj _ i);simp only[ca,bc] at d;exact d.resolve_left p)
  simp only[u6]
  split
  . exact BW m
  . exact List.mem_append_right _ (BW m)
lemma Wn {M d k n g h K:ℕ} {e:W (ℕ×ℕ)}
  {A j:W ℕ}
  (t:m8 M d k n g h K e=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (i:(((u6 M j (g0 M d e A)).filter
   (fun l=>l5 M j l&&j4 n g h K l)).map
   (fun l=>(⟨0,AI h (f3 l),l⟩:e7))).all
   (fun s=>!c6 M d k n g K s.ls s.pz s.ws)=true) :
  J M A K j:=by
 have f:=V3 (A:=A) t;apply Cx f hL;rw[bt];intro s hs;obtain ⟨l,hl,rfl⟩:=ay.mp hs;rw[cc,List.mem_sublists,ah] at hl;obtain ⟨o,m,u⟩:=hl
 have v:((g0 M d e A).map F.tt).Nodup:=by
  unfold w4 at f;simp only[ah,decide_eq_true_eq] at f;exact f.1.1.1.2
 have hreq':∀ r ∈ j,AE r M ∈ (g0 M d e A).map F.tt->AE r M ∈ l.map F.tt:=by
  simp only[l5,bt,bu] at m;exact fun r hr _=>m r hr
 have q:l ∈ u6 M j (g0 M d e A):=Vf o v hreq';rw[bt] at i;exact i _ (BW (cc.mpr ⟨q,(ah _ _).mpr ⟨m,u⟩⟩))
lemma B {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aI ha hl
lemma Yf {M d xd zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W F}
  {A zu:W ℕ}
  (zr:w4 M d xd zv m o K e z A=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (xa:∀ l ∈ z.sublists.filter (fun l=>l5 M zu l&&j4 zv m o K l),
   ∀ zs:W ℕ,zs.length <= K->¬ q1 (c9 M) (e6 M) d 0 zs (l.map F.tt).toFinset) :
  J M A K zu:=by
 unfold w4 at zr
 simp only[ah,cl,beq_eq,ble_eq,f6,s8,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xh⟩,xg⟩,hngoal⟩,xc⟩,qa⟩,x1⟩,hK13⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have yb:d≠0:=fun he=>by simp[he] at xh
 have ya:d≠M:=fun he=>by simp[he] at xg
 let i:=v3 M d (AV f4)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Kq M d (AV f4)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ i0 (c9 p.1) (e6 p.1) (d&&&p.1) (p.2 - 1) (j0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xp⟩,xo⟩,xj⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g1&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xj,?_⟩
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x2 xq xb;rw[<- k] at xb;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr BK
 have za:(l.map F.tt).Nodup:=by
  have xi:(l.map F.tt).Sublist (z.map F.tt):=List.Sublist.map F.tt BK;exact zk.sublist xi
 have j:∀ w ∈ l,c8 M i e w:=fun w hw =>
  Lb (zj w (cc.mp hw).1)
 have zq:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,cc,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xy⟩,rfl⟩;exact xy
  . intro xn;have zl:=x2 xn;simp only[j0,bj,az,ay] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xw,xv⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xw
    . exact absurd h1 xv
    . obtain ⟨w,xe,zm⟩:=ay.mp s;exact ⟨w,⟨xe,zm.symm ▸ xn⟩,zm⟩
 have hpor':q1 (c9 M) (e6 M) d 0 zs (l.map F.tt).toFinset:=zq ▸ xb;have htr':=A9 hpor'
 have zt:l.length <= K+1:=by
  have:=t9 htr';rw[cb za,cd] at this;omega
 have xm:=Jj K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=Ld j (by omega)
 have zb:=k7 e.length (i7 K e) (f3 l) xm.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cz,da f];exact ce f
  have:=y _ s;rw[xm.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:s6 (fun M'=>j0 M' A) e K (o - f3 l) l:=by
  rw[x1];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cz,da f];exact ce f
  have yj:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xm.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,j0 (e.getD g (0,0)).1 A,dh _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(cc.mp hw).1;obtain ⟨u,zd,xf⟩:=ay.mp (ze w zn)
  have xx:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xf,bn,bo M _,yj.1]
  rw[xx]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bj.mpr ⟨az.mpr (ay.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xl:(o - f3 l)&&&m=m:=by
  rw[qa];exact I2 (avM_fn:=fun M'=>j0 M' A) z1 za j zz htr' t
 have yi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E2 v j htr';rw[hl,C0] at h1
    have zx:0 < i.length:=by
     have xs:∃ b < f4,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply yb;apply au;intro b;rw[cq]
      by_cases hb':b < f4
      . by_cases z0:M.testBit b=true
        . exact dj.mpr (zc b hb' z0)
        . have xk:M.testBit b=false:=dj.mpr z0;rw[k,ap,xk,bs]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ap,B6] at this;simp[hb'] at this;exact this
        rw[k,ap,z0,bs]
     have xt:∃ b < f4,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply ya;apply au;intro b
      by_cases hb':b < f4
      . by_cases z0:M.testBit b=true
        . have xz:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xz,z0]
        . have xk:M.testBit b=false:=dj.mpr z0;rw[k,ap,xk,bs]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ap,B6] at this;simp[hb'] at this;exact this
        rw[k,ap,z0,bs]
     obtain ⟨p,xj,yg,yf⟩:=xs;obtain ⟨q,ye,yd,yc⟩:=xt
     have s:(p,q) ∈ i:=by
      simp only[i,Ct,P2,BQ,ay,cc,List.mem_range,
       ah,cl]
      exact ⟨p,⟨xj,yg,yf⟩,q,⟨ye,yd,yc⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yh:j4 zv m o K l=true:=by
  unfold j4;simp only[yi,aj,ak,ah,ble_eq,beq_eq,f6];refine ⟨⟨⟨zt,xl⟩,?_⟩,?_⟩
  . rw[xc]
    cases xu:AD l.length (K+1)
    . simp only[aj];exact E2 v j htr'
    . simp only[ai];exact B2 v za j htr' t (beq_eq.mp xu)
  . split_ifs with h
    . rw[xc];exact Co v za j htr' t h
    . rfl
 have zw:l5 M zu l=true:=by
  simp only[l5,bt,f6,bu];intro r hr;have xr:=xq r hr;rw[<- zq] at xr;exact az.mp xr
 have zp:l ∈ z.sublists.filter (fun l=>l5 M zu l&&j4 zv m o K l) :=
  cc.mpr ⟨zy,by simp[zw,yh]⟩
 exact xa l zp zs t hpor'
def Z1 (M:ℕ) (A:W ℕ):W ℕ :=
 (A.map (fun x=>AE x M)).filter (fun y=>!AD y 0&&!AD y M)
def Cr (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac :=
 AD (i2 xs M) M' &&
 AD (i2 xs (AE g1 M)) (AE g1 M') &&
 let L1:=(Z1 M A).map (i2 xs)
 let L2:=Z1 M' A'
 L1.all (fun x=>L2.contains x)&&L2.all (fun x=>L1.contains x)
lemma Uu {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Z1 M A<->x ∈ j0 M A:=by
 simp only[Z1,j0,cc,ay,bj,az,
  ah,cl,f6]
 have d:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (beq_eq.mp hb) h
 simp only[d]
lemma Xk (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
  (d:Cr xs M M' A A'=true)
  (h:f7 M' A' k):f7 M A k:=by
 unfold Cr at d;simp only[ah,beq_eq,f6,bt,bu] at d;obtain ⟨⟨hM,hT⟩,f,e⟩:=d;apply aF xs hM hT ?_ h;ext y;simp only[Finset.mem_image,<- Uu];constructor
 . rintro ⟨x,hx,rfl⟩;exact f _ (ay.mpr ⟨x,hx,rfl⟩)
 . intro hy;obtain ⟨x,hx,rfl⟩:=ay.mp (e y hy);exact ⟨x,hx,rfl⟩
lemma Uz {l d:W F}
  (f:l.Sublist d) (h:(d.map F.tt).Nodup)
  (g:∀ x ∈ d,x.tt ∈ l.map F.tt):l=d:=by
 have i:d.length <= l.length:=by
  have e:(d.map F.tt).toFinset.card <= (l.map F.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>az.mpr (by
    obtain ⟨x,hx,rfl⟩:=ay.mp (az.mp hy);exact g x hx))
  rw[cb h,cd] at e;exact e.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length f (Nat.le_antisymm f.length_le i)
lemma Ck {M d i m g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (u:m8 M d i m g h K e=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (v:(let j:=g0 M d e A
       if j4 m g h K j then
        !c6 M d i m g K 0 (AI h (f3 j)) j
       else true)=true) :
  J M A K A:=by
 have f:=V3 (A:=A) u;apply Cx f hL;rw[bt];intro s hs;obtain ⟨l,hl,rfl⟩:=ay.mp hs;rw[cc,List.mem_sublists,ah] at hl;obtain ⟨o,k,y⟩:=hl
 have z:((g0 M d e A).map F.tt).Nodup:=by
  unfold w4 at f;simp only[ah,decide_eq_true_eq] at f;exact f.1.1.1.2
 have n:∀ w ∈ g0 M d e A,w.tt ∈ A.map (fun x=>AE x M):=by
  unfold w4 at f;simp only[ah,bt,bu] at f;exact f.2
 have hreq':∀ r ∈ A,AE r M ∈ l.map F.tt:=by
  simp only[l5,bt,bu] at k;exact k
 have t:∀ w ∈ g0 M d e A,w.tt ∈ l.map F.tt:=fun w hw=>by
  obtain ⟨r,hr,z0⟩:=ay.mp (n w hw);exact z0 ▸ hreq' r hr
 have q:l=g0 M d e A:=Uz o z t;subst q;simpa[y] using v
def c7 (M d f g:ℕ):ac :=
 let e:=v3 M d (AV f4)
 AD (AE M e5) M &&
 AD d (AE g1 M)&&!AD d 0&&!AD d M &&
 AD f (AK M d) &&
 AD g (2^e.length - 1)
def Cq (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 AD e (f1 d.length) &&
 AD f (i7 K d) &&
 AQ K 18 &&
 d.all (fun p=>AD (AE p.1 M) p.1 &&
  !AD (AE g1 p.1) 0&&!AD (AE g1 p.1) p.1 &&
  AQ 1 p.2&&AQ p.2 (13+K))
lemma Va {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:c7 M d e i=true)
  (hl:Cq M g h K f=true) :
  m8 M d e i g h K f=true:=by
 unfold m8;unfold c7 at hb;unfold Cq at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
def Ef (d:W (ℕ×ℕ)):W ℕ->ℕ
 | []=>0
 | tt::ts=>CF (AF (w7 tt d) (w8 tt d)) (Ef d ts)
lemma Zj (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (xs:W ℕ) :
  f3 (xs.map (y1 e d))=Ef d xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  change CF (y1 e d x).c (f3 (xs.map (y1 e d)))=_;rw[ih];rfl
def Em (M:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):ℕ :=
 let raw:=(A.map (fun x=>AE x M)).filter (fun y=>!AD y 0&&!AD y M)
 Ef d (q0 raw [])
lemma Uy {m60 d e k:ℕ} {l:W F}
  (hf:AD (AE (AI e (f3 l)) d) d=false) :
  j4 m60 d e k l=false:=by
 unfold j4;rw[hf];simp
lemma Vr {M g j m60 d f K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (l:m8 M g j m60 d f K e=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (i:!AD (AE (AI f (Em M e A)) d) d=true) :
  J M A K A:=by
 apply Ck l hL
 have hf:AD (AE (AI f (f3 (g0 M g e A))) d) d=false:=by
  unfold g0;rw[Zj]
  cases h:AD (AE (AI f (Em M e A)) d) d
  . exact h
  . rw[h] at i;cases i
 have m:=Uy (m60:=m60) (k:=K) hf;dsimp only;rw[m];rfl
lemma Zu (g d f i e k:ℕ) (st0:e7)
  (h1:!g8 d st0.ws=true)
  (h2:(m2 g i e (k+2) st0).all
   (fun s=>!c6 g d f i e (k+2) s.ls s.pz s.ws)=true) :
  !c6 g d f i e (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=Da g d f i e k [st0] (by simpa using h1) (by simpa using h2);simpa using h
lemma Us {M d g i f h k:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (j:m8 M d g i f h (k+3) e=true)
  (hL:∀ p ∈ e,f7 p.1 A (p.2 - 1))
  (h1:!g8 d (g0 M d e A)=true)
  (h2:(m2 M i f (k+2) ⟨0,AI h (f3 (g0 M d e A)),g0 M d e A⟩).all
   (fun s=>!c6 M d g i f (k+2) s.ls s.pz s.ws)=true) :
  J M A (k+3) A:=by
 apply Ck j hL;dsimp only;split_ifs
 . exact Zu M d g i f k _ h1 h2
 . rfl
lemma U7 {M target ngoal m60 guard binit k:ℕ} {lanes:W (ℕ×ℕ)} {A:W ℕ} {inpw:W F}
  (hI:inpw=g0 M target lanes A)
  (d:m8 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,f7 p.1 A (p.2 - 1))
  (h1:!g8 target inpw=true)
  (h2:(m2 M m60 guard (k+2) ⟨0,AI binit (f3 inpw),inpw⟩).all
   (fun s=>!c6 M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  J M A (k+3) A:=by
 subst hI;exact Us d hL h1 h2
lemma T {M t ng pm gd bi k:ℕ} {ps:W (ℕ×ℕ)}
 (base:c7 M t ng pm=true)
 (d:Cq M gd bi k ps=true:=by decide +kernel) :
 m8 M t ng pm gd bi k ps=true:=Va base d
lemma Lu:c7 30534647808 13287620608 17247027200 0xfffff=true:=by decide +kernel
abbrev dk:=[(41886154791,8),(436315776,6),(46892318763,8),(715827840,8),(58888249344,8),(869216307,9),(49404185518,9),(49073359725,9),(63265546240,9),(65447116800,9),(50176125824,10),(31632654365,9),(15179385,9),(31625170973,9),(11451115,9),(62277267130,9),(61218459705,9),(56922427445,9),(453097179,9),(28998108891,9),(28991141595,9),(25087967255,9),(460064475,9),(732868651,9),(64340865083,11),(59978772535,11),(46903593707,11),(67628691328,12),(67628433470,11),(67662512127,13),(783998976,7),(51266715695,11),(67612434494,11),(66521915261,12),(54539264000,7),(971480640,8),(511182720,7),(721599211,9),(1056698240,10),(889409589,7),(1022611200,8),(956538489,9),(25082032128,7),(869219571,10),(460064448,7),(973319866,9),(49085153325,9),(1005567680,10),(57996438912,8),(62174760960,8),(58902183990,9),(31632654336,7),(58902408576,10),(62292471424,9),(30534649628,8),(47994552320,7),(30072112896,6),(55848419328,6),(39738146853,6),(23991508992,6),(323747859,6),(11184768,6)]
abbrev dl:=[(988524160,9),(62159818809,10),(64440487680,10),(32715694080,9),(59978772535,11),(23991508992,7),(63265546240,9),(805503024,5),(62292471424,9),(7341824,5),(469878556,7),(23997186048,7),(1023663997,11),(12779568,5),(13045809,7),(20724843712,7),(460062747,8),(31146116957,10),(988286650,9),(973319866,9),(54526160000,7),(460064475,9),(55848422656,7),(62174760960,8),(971480640,8),(460064448,7)]
abbrev dm:=[(460064475,9),(49404373888,9),(64440487680,9),(11274987,9),(715827840,8),(14913024,7),(14913080,9),(869219571,10),(63265549952,11),(29451093723,11),(63250345658,11),(67628437438,12),(58902405174,11),(56922427445,9),(62415,7),(511182720,7),(54774411315,9),(839068850,7),(25087967255,9),(41449687424,7),(822287473,7),(41886314535,9),(57996438912,8)]
abbrev dn:=[(32723437440,9),(56707203124,9),(1006882620,9),(65431146300,9),(32715696000,9),(66521665405,11),(64440487680,10),(48330181485,10),(65446874940,11),(50176125824,10),(62415,7),(1022611260,11),(56922430837,11),(869219571,10),(22900901205,7),(528222175,10),(249660,7),(715827840,8),(25087968727,10),(30534649628,8),(64424513340,7),(41449687424,7)]
abbrev dp:=[(40812150784,5),(57797509173,9),(67628433470,11),(50175934464,8),(32723435520,8),(55848206388,7),(56706990132,7),(56922210357,9),(55834574900,5),(55848206336,5),(22554083328,5),(47982837760,5),(39738146816,5),(56706990080,5),(40349204480,5),(33814216735,11),(51266715695,11)]
abbrev dq:=[(443023386,5),(54525952050,6),(41449684992,6),(45812809728,6),(65446871100,9),(58902183990,9),(28360310784,6),(30541873152,6),(23997186048,6),(28353495066,5),(45801799722,6),(60144222264,6),(45108166698,6),(47994372096,6),(27924103194,5),(30541873180,7),(63265308730,9)]
abbrev dr:=[(63250341946,10)]
abbrev ds:=[(63265308730,10)]
abbrev dt:=[(67628433470,11)]
abbrev du:=[(54774411315,11)]
abbrev dv:=[(67612434432,11)]
abbrev dw:=[(65446874940,11)]
abbrev dx:=[(64440487680,10)]
abbrev dy:=[(55616679987,10)]
abbrev dz:=[(62277263418,9)]
abbrev ea:=[(45812809728,8)]
abbrev eb:=[(28353601536,8)]
abbrev ec:=[(22900899861,8)]
abbrev ed:=[(22548664341,8)]
abbrev ee:=[(20719939603,9)]
abbrev ef:=[(55616679987,10),(58888249398,10)]
abbrev eg:=[(59070218295,11)]
abbrev eh:=[(58902405174,12)]
abbrev ei:=[(46903590955,10)]
abbrev ej:=[(45801974442,11)]
abbrev ek:=[(31138633565,10)]
abbrev el:=[(63250341888,9)]
abbrev em:=[(54526156800,8)]
abbrev en:=[(30534647808,7)]
abbrev eo:=[(855846963,9)]
abbrev ep:=[(732692523,9)]
abbrev er:=[(596520995,9)]
abbrev es:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev et:=1056964608
abbrev eu:=34905131040
abbrev ev:=67645734912
abbrev ew:=2181570690
abbrev ex:=8726282760
abbrev ey:=17452565520
abbrev ez:=16515072
abbrev fa:=258048
abbrev fb:=0x7ffffffffffffffffffffffff
abbrev fc:=0x7fffffffffffffff
abbrev fd:=68719476735
abbrev fe:=0xfffffffffffffffffffffffff
abbrev ff:=0xffffffffffffffffffffffffffffffffffff
abbrev fg:=4363141380
abbrev fh:=0xffffffffffffffff
abbrev fj:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fk:=1090785345
abbrev fl:=63250341946
abbrev fm:=0xffffffffffffffffffffffff
abbrev fo:=67628433470
abbrev fp:=63265308730
abbrev fq:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fs:=66521915261
abbrev ft:=55630049331
abbrev fu:=0xfffffffffffffff
abbrev fv:=0x7fffffffffffffffffffffffffffffffffff
abbrev fw:=67662512127
abbrev fx:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fy:=62159818809
abbrev fz:=67628691328
abbrev ga:=0x7ffffffff
abbrev gb:=59978772535
abbrev gc:=31625170973
abbrev gf:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gg:=58902405120
abbrev gh:=58888249398
abbrev gi:=0xfffffffff
abbrev gj:=51266715695
abbrev gk:=55616679987
abbrev gl:=68719214655
abbrev gm:=31625052189
abbrev gn:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev gp:=0x20820820820820820820820820
abbrev gq:=67628437438
abbrev gr:=65446874940
abbrev gu:=63250345658
abbrev gv:=64440487680
abbrev gw:=46903590955
abbrev gx:=15985091105
abbrev gy:=67612438462
abbrev gz:=54774411315
abbrev ia:=33806219231
abbrev ib:=28353603200
abbrev ic:=0x7ffffffffffffffffffffff
abbrev ie:=869216307
abbrev ig:=67612434494
abbrev ii:=64340865083
abbrev ij:=29444124699
abbrev ik:=31138633565
abbrev il:=41886154791
abbrev im:=33806217247
abbrev io:=732868651
abbrev ip:=14176747533
abbrev iq:=58888249344
abbrev ir:=30064887552
abbrev it:=26172555264
abbrev iu:=988286650
abbrev iv:=1005567680
abbrev iw:=67628687360
abbrev ix:=32715696000
abbrev iy:=32715694080
abbrev iz:=0x168780950a08b70d50e88f5901117530948d55d61576df8e20e3
abbrev ja:=30534647808
abbrev jb:=27262976025
abbrev jc:=0xffffffffffffff
abbrev jd:=0xa28a28a289e69649e59a69259679279669e49679a78a38e78638a38e39659659659659659659649659659669a6a26
abbrev je:=0x41000000000040000040040041040040000040041000000000001001041001041001041001000001000040041040
abbrev jf:=0x41000000000000000000040041040041041041040000001000000000041000001000001001000000000040040040
abbrev jg:=0x40040041041041001001000040000001001001001001001001040000000000000000040000001041001001040040
abbrev jh:=0x40040041040041040041040001001001001001041000001000040000000000000000000000001041000001040040
abbrev ji:=0x40001041000040000001000000000000000000000000000040000000000001040041041001000000001000000001
abbrev jj:=0x40001000040000000000001000000000000040000000041000001000040000000000001000001000041000041001
abbrev jk:=419532825
abbrev jl:=0x1041040040000041040001000001000040000001001041001000041040040000041000040040041000041001001
abbrev jm:=0x1041040000001001001000000041000040000001000000000000040000040000040000000000000000041000001
abbrev jn:=0x1040001001000040000000001001000000001000000000000000000001041041000000040040000000000000040
abbrev jo:=0x1001001000000041000001001000000000001000000040001001000001040040000000000040000041000001001
abbrev jp:=54526156800
abbrev jq:=54525952050
abbrev jr:=50175934464
abbrev js:=30072112896
abbrev jt:=28353601536
abbrev ju:=13958644557
abbrev jv:=0x40000001000000000000040001040040040000041000000000041000001001000040040000000040001001040
abbrev jw:=0x1041041000040040001000000041040000040040000000000000000000000041000041040040040000000000
abbrev jx:=715653120
abbrev jy:=63265546240
abbrev jz:=53687296050
abbrev ka:=52734385630
abbrev kb:=37590138915
abbrev kc:=28360310784
abbrev kd:=23622410240
abbrev ke:=20401172499
abbrev kf:=0x820820820820820820820820820820820820820
abbrev kg:=990097467
abbrev kh:=822284337
abbrev kk:=805503024
abbrev kl:=63250341888
abbrev km:=62292471424
abbrev kn:=60144451584
abbrev ko:=56706990132
abbrev kp:=55848419328
abbrev kr:=54526156850
abbrev ks:=45812812416
abbrev kt:=45108169344
abbrev ku:=43620761640
abbrev kv:=40802344998
abbrev kx:=32723435520
abbrev ky:=31625170944
abbrev kz:=27917395584
abbrev la:=23997186048
abbrev lc:=20719939603
abbrev ld:=14913024
abbrev lf:=436315776
abbrev lg:=0x7fffffffffffff
abbrev lh:=0x20820820820820820820820820820820820
abbrev li:=0x820820820820820820820820820820820
abbrev lj:=1006882620
abbrev lk:=67612438400
abbrev ll:=65446871100
abbrev lm:=64424759100
abbrev ln:=54774202419
abbrev lp:=54539264000
abbrev lq:=48330181485
abbrev lr:=45812809770
abbrev lu:=45108169386
abbrev lv:=41449684992
abbrev lw:=402753024
abbrev lx:=32723437440
abbrev ly:=31625172829
abbrev lz:=30534533120
abbrev ma:=28353601562
abbrev mb:=20724842515
abbrev mc:=19629416448
abbrev md:=0x148700930a78b58d10f8910557d7161
abbrev me:=0x150738880968a38b5cd44e8cf7505598da85b85c81d4df5e04e1562523
abbrev mf:=9318435
abbrev mg:=63265312442
abbrev mh:=62277263418
abbrev mi:=60144222264
abbrev mj:=57982279734
abbrev ml:=56707203072
abbrev mm:=46182173419
abbrev mn:=45812809728
abbrev mo:=45108166698
abbrev mq:=45097159338
abbrev mr:=44711280681
abbrev ms:=41439879168
abbrev mt:=40812150784
abbrev mu:=40349204517
abbrev mv:=39738146853
abbrev mw:=28360310810
abbrev mx:=27917393920
abbrev my:=23991508992
abbrev mz:=22548578325
abbrev nd:=20406075411
abbrev nf:=10905231360
abbrev nh:=579477504
abbrev ni:=443025024
abbrev nj:=318844947
abbrev nl:=218103821
abbrev nm:=7516221447
abbrev nn:=13045809
abbrev np:=0x13406430444c560f35049149875b4dc5dd49e5e1662563
abbrev nq:=65431388220
abbrev nr:=62277267130
abbrev ns:=60129771520
abbrev nt:=57996435456
abbrev nu:=57797509173
abbrev nv:=55848206388
abbrev ny:=55616471091
abbrev nz:=49073356845
abbrev oa:=41886314535
abbrev ob:=40812150822
abbrev oc:=37086560256
abbrev od:=28353495040
abbrev oe:=26843545625
abbrev og:=25769902104
abbrev oh:=25082033623
abbrev oi:=25082032151
abbrev oj:=22900901205
abbrev ol:=0xfffff
abbrev om:=732692523
abbrev oo:=0xfffffffffffffffffffff
abbrev oq:=0xffffffff
abbrev os:=0x9e69a79679659269e7a639e7a65a659e3964925
abbrev ot:=0x18008c18847c568c74d7106515125d339809e
abbrev ou:=66521661501
abbrev ov:=65431392060
abbrev ow:=62292230202
abbrev ox:=56707203124
abbrev oy:=53435633713
abbrev oz:=45801971712
abbrev pa:=45801799722
abbrev pb:=38168166435
abbrev pc:=37580963875
abbrev pe:=33286125535
abbrev pf:=28991141595
abbrev pg:=28360312448
abbrev ph:=27924104832
abbrev pi:=27924103168
abbrev pj:=27263078425
abbrev pk:=27263078400
abbrev pl:=26178748416
abbrev pn:=21810462720
abbrev po:=20724842496
abbrev pp:=18253680657
abbrev pt:=15985016865
abbrev pu:=15985016864
abbrev pv:=13958643725
abbrev pw:=12845105
abbrev py:=11184768
abbrev p0:=10737459840
abbrev p1:=988524160
abbrev p2:=9052194
abbrev p3:=855846963
abbrev p4:=839065650
abbrev p5:=715827882
abbrev p6:=715655808
abbrev p7:=671091240
abbrev p8:=587345955
abbrev p9:=460064448
abbrev ra:=419432025
abbrev rb:=0x269679e59e59e79638a38e39259e6965965
abbrev rc:=0x174d60e7106515d349431a15f020122063
abbrev rd:=0x13400426431c43d865a25c45e1607612e2
abbrev re:=0x11402c28c34440581da7db35c8de2603e2
abbrev rf:=0x9e79a49a79279238e79239248e5965965
abbrev rg:=0x148c4cd50e54f590
abbrev rh:=0x18c17828847c574d60e71065131a020
abbrev ri:=0x18008c17827c568c74d60e6515125d3
abbrev rj:=0x17c07828c388465865a75b05e7e0161
abbrev rk:=0x168780950a70d50e88f5907db4dc562
abbrev rl:=0x12405446c51cc04f4d06512927172d8
abbrev rm:=0x12403c15446c51cc4d06512927172d8
abbrev rn:=0x11400c20434583da35b41c8de8607e1
abbrev ro:=9175075
abbrev rp:=15179385
abbrev rq:=0x3ffff
abbrev rr:=0x14cd54f590
abbrev rs:=988520448
abbrev rt:=956538489
abbrev ru:=732868608
abbrev rv:=715825152
abbrev rx:=687865897
abbrev ry:=453097152
abbrev rz:=443023386
abbrev sc:=443023360
abbrev sd:=436314138
abbrev se:=323747859
abbrev sf:=0x178248360489a59b05e7e04e1662
abbrev sg:=0x178230360489a41b05e7e0361662
abbrev sh:=0x14483493ca2ce1cf3505e04e1562
abbrev si:=0x130e44f35049a5db4dc020161062
abbrev sj:=66588503936
abbrev sk:=65447116800
abbrev sn:=65431388160
abbrev so:=59070218295
abbrev sp:=57797726261
abbrev sq:=55848422656
abbrev sr:=54539264050
abbrev ss:=53700403250
abbrev su:=50176125824
abbrev sv:=47982837760
abbrev sw:=47244643116
abbrev sx:=46892318763
abbrev sy:=45812981802
abbrev ta:=45108341418
abbrev tb:=45097331370
abbrev tc:=42949836840
abbrev td:=42530402343
abbrev te:=36516134946
abbrev tf:=32723435550
abbrev tg:=31632654365
abbrev th:=30534649600
abbrev ti:=30534647836
abbrev tj:=30064885760
abbrev tk:=26843648025
abbrev tm:=24696156183
abbrev tn:=23991510400
abbrev tp:=22548665685
abbrev tq:=19634061312
abbrev tr:=18258067473
abbrev tu:=0x218e5924924964924861924925
abbrev tv:=0x218679e79e79e78e59649218e7
abbrev tw:=0x14cd50e54f590
abbrev tx:=0x119e2612a22e3
abbrev ty:=0x14413c33452c75d38d985b7dd
abbrev tz:=0x110204379889a7db49e5a04e1
abbrev ua:=0x10c21033183da41b31e420721
abbrev ub:=14945913
abbrev uc:=102425
abbrev ud:=1022611200
abbrev ue:=0x18408c18847c55525d30de
abbrev uf:=0x18007828c351849a5db161
abbrev ug:=0x168e64f71051a4db59c7e1
abbrev uh:=0x140d44e8998da85b7dc760
abbrev ui:=0x130e44f61a75b020161122
abbrev uj:=0x108e0cf1501115d675c8e2
abbrev uk:=0x104e0cf15065a75c7e08e2
abbrev ul:=971480640
abbrev um:=721596459
abbrev un:=715827840
abbrev uo:=704817834
abbrev uq:=687868521
abbrev ur:=453095451
abbrev ut:=443025050
abbrev uu:=0x178c7cd8d1
abbrev uv:=0x150e54f590
abbrev uw:=0x108169981f
abbrev ux:=0x105909a15d
abbrev uy:=0x104265a7e0
abbrev uz:=0x168780938a70d88f7db
lemma Q4:c7 gz 2160664609 52613746706 fh=true:=by decide +kernel
lemma Lv:c7 ip 13019119617 1157627916 ol=true:=by decide +kernel
lemma Ek:c7 km 10750599680 51541871744 fh=true:=by decide +kernel
lemma Lw:c7 nz 13555990561 35517366284 gi=true:=by decide +kernel
lemma J9:c7 gm 13287555073 18337497116 ga=true:=by decide +kernel
lemma Lx:c7 nt 6455631872 51540803584 ga=true:=by decide +kernel
lemma Y5:c7 il 6451363873 35434790918 gi=true:=by decide +kernel
lemma n1:c7 ft 2965970977 52664078354 fe=true:=by decide +kernel
lemma Ly:c7 om 680001569 52690954 gi=true:=by decide +kernel
lemma Lg:c7 jt 11140145152 17213456384 rq=true:=by decide +kernel
lemma J0:c7 gw 11417419809 35486171146 fh=true:=by decide +kernel
lemma Dv:c7 ln 2160590881 52613611538 gi=true:=by decide +kernel
lemma P4:c7 ib 11140145664 17213457536 ga=true:=by decide +kernel
lemma P5:c7 gv 12897550848 51542936832 fu=true:=by decide +kernel
lemma P6:c7 ie 818487329 50728978 fc=true:=by decide +kernel
lemma w5:c7 fy 9529524257 52630294552 fc=true:=by decide +kernel
lemma X6:c7 kg 939597857 50499610 jc=true:=by decide +kernel
lemma P7:c7 io 680009761 52858890 fc=true:=by decide +kernel
lemma Lh:c7 ky 13287620608 18337550336 ga=true:=by decide +kernel
lemma F0:c7 gg 7260938240 51641466880 fc=true:=by decide +kernel
lemma Dw:c7 iy 15435112448 17280581632 ga=true:=by decide +kernel
lemma P8:c7 gk 2952863777 52663816210 fc=true:=by decide +kernel
lemma J1:c7 gh 7247831072 51640418326 fc=true:=by decide +kernel
lemma B8:c7 gc 13287620609 18337550364 fu=true:=by decide +kernel
lemma w6:c7 gb 7247831073 52730941462 fm=true:=by decide +kernel
lemma Dx:c7 jy 11690123264 51575422976 fu=true:=by decide +kernel
lemma P9:c7 ik 12884967937 18253665628 lg=true:=by decide +kernel
lemma Li:c7 971477049 952172577 19304472 fh=true:=by decide +kernel
lemma X7:c7 iu 952631840 35654810 fh=true:=by decide +kernel
lemma Dy:c7 ix 15435112960 17280583040 fh=true:=by decide +kernel
lemma Lj:c7 lj 939590176 67292444 fu=true:=by decide +kernel
lemma Lk:c7 th 13287621120 17247028480 gi=true:=by decide +kernel
lemma Ll:c7 oa 6451372065 35434942470 fc=true:=by decide +kernel
lemma Dz:c7 sj 15045566976 51542936960 fb=true:=by decide +kernel
lemma Ea:c7 lk 15971983872 51640454528 fb=true:=by decide +kernel
lemma Q0:c7 iv 952705536 52862144 fb=true:=by decide +kernel
lemma l7:c7 fp 11690049568 51575259162 fc=true:=by decide +kernel
lemma m9:c7 fo pu 51643416606 fe=true:=by decide +kernel
lemma J2:c7 im 15435112449 18371104798 fm=true:=by decide +kernel
lemma j8:c7 fl 11677016096 51573325850 fh=true:=by decide +kernel
lemma B9:c7 gj 15712387105 35554328590 fb=true:=by decide +kernel
lemma X8:c7 gl pt 52734197790 fv=true:=by decide +kernel
lemma Q1:c7 ij 11140145153 18303979546 fc=true:=by decide +kernel
lemma J3:c7 ia 15435112961 18371106270 ff=true:=by decide +kernel
lemma J4:c7 ig 15971983392 51640451102 fb=true:=by decide +kernel
lemma J5:c7 gy 15971983904 51640454558 gf=true:=by decide +kernel
lemma X9:c7 iw 15985090560 51643596800 fb=true:=by decide +kernel
lemma F1:c7 gu 11677016608 51573329050 fb=true:=by decide +kernel
lemma Lm:c7 mg 11690050080 51575262362 fe=true:=by decide +kernel
lemma J6:c7 gr 13837009440 51609865500 fb=true:=by decide +kernel
lemma F2:c7 gq 15985017376 51643420062 fx=true:=by decide +kernel
lemma J7:c7 ii 11677016097 52663848986 fb=true:=by decide +kernel
lemma u8:c7 fz 15985091072 51643600256 fq=true:=by decide +kernel
lemma Ln:c7 ly 13287621121 18337551708 ic=true:=by decide +kernel
lemma r9:c7 fw 15045567009 52616945118 fj=true:=by decide +kernel
lemma Lo:c7 ov 13824492064 51606899996 fm=true:=by decide +kernel
lemma n0:c7 fs 13824492065 52697423196 ff=true:=by decide +kernel
lemma d7:c7 fd gx ka es=true:=by decide +kernel
def Mb:ℕ->ℕ->List (ℕ×ℕ)
 | 0,_=>[]
 | n+1,w=>(w % 64,(w/64) % 64)::Mb n (w/4096)
abbrev H (a:ℕ):=b7 a
abbrev u7 (m:ℕ):=AE g1 m
abbrev F6 (m:ℕ):=AK m (u7 m)
theorem O (a:ℕ) {m b k:ℕ} (h:f7 m (H b) k)
  (hc:(H a).all (fun x=>(H b).contains x)=true):f7 m (H a) k :=
 Vs hc h
abbrev E (m a k:ℕ):=f7 m (H a) k
theorem Z (w m k a b:ℕ) (req:List ℕ) (h1:J m (H b) k req) (h2:J m (H a) k (w::req)) (hA:(H a).all (fun x=>x==w||(H b).contains x)=true:=by decide +kernel):J m (H a) k req:=Xi w hA h1 h2
theorem G {m a:ℕ} (code:ℕ) {src b k:ℕ} (h:f7 src (H b) k)
  (hc:Cr (Mb (code.log2/12) code) m src (H a) (H b)=true:=by decide +kernel) :
  f7 m (H a) k:=Xk _ hc h
theorem b6 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:m8 m (u7 m) (F6 m) bitMask (f1 ps.length) (i7 k ps) k ps=true) (hL:∀ p ∈ ps,f7 p.1 (H a) (p.2 - 1)) (hR:(((g0 m (u7 m) ps (H a)).sublists.filter (fun l=>j4 bitMask (f1 ps.length) (i7 k ps) k l)).map (fun l=>(⟨0,AI (i7 k ps) (f3 l),l⟩:e7))).all (fun s=>!c6 m (u7 m) (F6 m) bitMask (f1 ps.length) k s.ls s.pz s.ws)=true:=by decide +kernel):f7 m (H a) k:=Xh hchk hL hR
theorem V {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (req:List ℕ) (hchk:m8 m (u7 m) (F6 m) bitMask (f1 ps.length) (i7 k ps) k ps=true) (hL:∀ p ∈ ps,f7 p.1 (H a) (p.2 - 1)) (hR:(((u6 m req (g0 m (u7 m) ps (H a))).filter (fun l=>l5 m req l&&j4 bitMask (f1 ps.length) (i7 k ps) k l)).map (fun l=>(⟨0,AI (i7 k ps) (f3 l),l⟩:e7))).all (fun s=>!c6 m (u7 m) (F6 m) bitMask (f1 ps.length) k s.ls s.pz s.ws)=true:=by decide +kernel):J m (H a) k req:=Wn hchk hL hR
theorem E9 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:m8 m (u7 m) (F6 m) bitMask (f1 ps.length) (i7 k ps) k ps=true) (hL:∀ p ∈ ps,f7 p.1 (H a) (p.2 - 1)) (hOne:(let inpw:=g0 m (u7 m) ps (H a);if j4 bitMask (f1 ps.length) (i7 k ps) k inpw then !c6 m (u7 m) (F6 m) bitMask (f1 ps.length) k 0 (AI (i7 k ps) (f3 inpw)) inpw else true)=true:=by decide +kernel):J m (H a) k (H a):=Ck hchk hL hOne
theorem f0 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:m8 m (u7 m) (F6 m) bitMask (f1 ps.length) (i7 k ps) k ps=true) (hL:∀ p ∈ ps,f7 p.1 (H a) (p.2 - 1)) (hFail:!AD (AE (AI (i7 k ps) (Em m ps (H a))) (f1 ps.length)) (f1 ps.length)=true:=by decide +kernel):J m (H a) k (H a):=Vr hchk hL hFail
lemma b8:E it 3071 4:=b6 255 []  (by decide +kernel) N
lemma X:E oc 3967 4:=G 0x18cf7d05db4dc761662 b8
lemma A7:E p2 2047 4:=G 0x15d345935d15f063 X
lemma v7:E 21480161280 4095 3:=b6 511 []  (by decide +kernel) N
lemma Uq:E 143395 4095 3:=G 0x130e010454156360062 v7
lemma Cf:E 570566784 4079 4:=b6 255 []  (by decide +kernel) N
lemma D6:E 21810382080 4079 4:=G 0x120728b80d89169971d Cf
lemma m4:E 22548664320 3071 4:=G 0x178830a89a41c3a2 D6
lemma H2:E 39738146816 3839 4:=G 0x178c8ce81049e5e0522 m4
lemma Jb:E 637689856 3967 4:=G 0x169265475739e360463 H2
lemma q5Z:E 587345920 3967 4:=G 0x130e61a Jb
lemma H0:E 704815104 3967 4:=b6 511 []  (by decide +kernel) N
lemma q60:E 143395 3967 4:=G 0x130f05901b15d H0
lemma t5:E 6293016 4093 4:=G 0x11080ca0da25c5a0562 D6
lemma q61:E 19629342738 4063 4:=G 0x10437c988a655716 t5
lemma q62:E 50343939 4091 4:=G 0x164160401c35f322 q61
lemma Ts:E p8 3963 7:=b6 ol [(587345920,5),(143395,5),(50343939,5)]  (by decide +kernel) (B (O 3963 q5Z rfl) (B (O 3963 q60 rfl) (B (O 3963 q62 rfl) N)))
lemma Cb:E pb 3935 7:=G uu Ts
lemma T8:E ir 3067 7:=G 0x180088184521829925d39e41f3e3 Cb
lemma q63:E jz 2046 7:=G 0x18887c98ca10e04f150160361462 T8
lemma Cc:E 40802189350 4095 3:=G 0x108e8100547d61608e2 v7
lemma Tt:E 53687091250 3967 4:=G 0x17cd88e8d105911a15d Jb
lemma q64:E 23628087296 4063 4:=G 0x150f8104db7dc5a1 b8
lemma Cd:E pn 4095 3:=G 0x1694716 v7
lemma A4:E pw 4031 4:=b6 255 []  (by decide +kernel) N
lemma D3:E mt 3839 4:=G 0x18008c47c55125d64d7 A4
lemma y2:E lz 3071 4:=G 0x18538948176df7206a3 D3
lemma i5:E ja 3071 6:=b6 ol [(pn,4),(lz,5)]  (T Lu) (B (O 3071 Cd rfl) (B y2 N))
lemma q65:E ob 4063 6:=G 0x108e50f81005a4db7dc1605e18e2 i5
lemma Tu:E mt 4063 4:=G 0x150f8104db7dc5e18e2 b8
lemma T9:E p7 4093 4:=G 0x10da25c1607612e2 y2
lemma Ix:E te 4063 4:=G 0x10437c98cb4db5dd T9
lemma Tv:E 57996214326 3935 8:=b6 gi [(40802189350,4),(53687091250,5),(23628087296,5),(ob,7),(mt,5),(te,5)]  (by decide +kernel) (B (O 3935 Cc rfl) (B (O 3935 Tt rfl) (B (O 3935 q64 rfl) (B (O 3935 q65 rfl) (B (O 3935 Tu rfl) (B (O 3935 Ix rfl) N))))))
lemma q66:E ln 2046 8:=G 0x18c17828847c55d3494020 Tv
lemma N1:E ku 4063 4:=G 0x18498cb T9
lemma N2:E jx 3967 4:=G 0x15436c55db4e1663 N1
lemma q67:E 783810560 3967 5:=b6 65535 [(jx,5)]  (by decide +kernel) (B N2 N)
lemma Tw:E 51552387120 4094 5:=G 0x11538d445511989a41b59d q67
lemma q68:E 204850 2047 4:=G 0x114d10f05105941b15d H0
lemma Tx:E nn 4094 6:=G 0x130e48f01045a5db15c0205a1122 i5
lemma N3:E mf 3967 6:=G si i5
lemma Ty:E mf 4094 6:=G 0x13404c5491 N3
lemma U0:E sc 4079 4:=G 0x171359771d6df563 X
lemma q69:E ro 4094 4:=G 0x14955d605901b15c U0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:E gz 2046 10:=b6 fh [(p2,5),(143395,4),(jz,8),(ln,9),(51552387120,6),(204850,5),(nn,7),(mf,7),(ro,5)]  (T Q4) (B (O 2046 A7 rfl) (B (O 2046 Uq rfl) (B q63 (B q66 (B (O 2046 Tw rfl) (B (O 2046 q68 rfl) (B (O 2046 Tx rfl) (B (O 2046 Ty rfl) (B (O 2046 q69 rfl) N)))))))))
lemma Ua:E pi 4087 4:=G 0x188f5907db4dc562 b8
lemma U1:E nh 3967 4:=G 0x135f463 X
lemma Ub:E rv 3951 7:=b6 ol [(jx,5),(704815104,5),(nh,5)]  (by decide +kernel) (B (O 3951 N2 rfl) (B (O 3951 H0 rfl) (B (O 3951 U1 rfl) N)))
lemma D4:E jp 3951 7:=G 0x17cd8cf8917d389541775b71d Ub
lemma q6a:E ph 3575 7:=G 0x184d7d08915594dc59d25f1e22a3 D4
lemma q6b:E kt 3575 7:=G 0x184d7d08d15594dc5dd25f1e22e3 D4
lemma H1:E pv 4031 4:=b6 511 []  (by decide +kernel) N
lemma A5:E tj 3071 4:=G 0x14003823c389e H1
lemma q6c:E 25776096768 4087 4:=G 0x188e28f590860261562 A5
lemma i6:E mz 4031 4:=G 0x110c08e01089e m4
lemma U2:E nl 4031 4:=G 0x10c20c461e6e06a2 i6
lemma j1:E ip 4031 6:=b6 ol [(nl,5)]  (T Lv) (B U2 N)
lemma A6:E ir 3071 6:=G 0x14003823c329821a25b89e j1
lemma Uc:E ld 3583 6:=G 0x14484093ca2ce5e05a1562 A6
lemma Iy:E kn 3583 6:=G 0x14484093ca8ce88f8505e05a1562 A6
lemma q6d:E 42960161280 4087 4:=G 0x15c08c22c355e860261 H1
lemma q6e:E 14683648 3583 4:=G 0x12402822c355e5a05e1 H1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:E km 3575 10:=b6 fh [(pi,5),(ph,8),(kt,8),(25776096768,5),(ld,7),(kn,7),(42960161280,5),(14683648,5)]  (T Ek) (B (O 3575 Ua rfl) (B q6a (B q6b (B (O 3575 q6c rfl) (B (O 3575 Uc rfl) (B (O 3575 Iy rfl) (B (O 3575 q6d rfl) (B (O 3575 q6e rfl) N))))))))
lemma Ue:E gz 3966 10:=G md Ud
lemma Uf:E pc 3967 4:=G 0x17cd78f8d105901b15d H0
lemma Ug:E 6555200 3071 4:=G 0x1483184589 t5
lemma N4:E 6555225 3069 7:=b6 rq [(6293016,5),(6555200,5)]  (by decide +kernel) (B (O 3069 t5 rfl) (B (O 3069 Ug rfl) N))
lemma q6f:E 2884299 3966 7:=G 0x12401831c404a5524d6 N4
lemma q6g:E kb 3966 7:=G 0x14cd5d049105915c01d8e27a3 D4
lemma q6h:E rx 4031 4:=G 0x16c500960b T9
lemma Uh:E 39728447525 4095 3:=G 0x178e0108d41560a2 v7
lemma Ui:E pv 4095 3:=G 0x18407828050de8600e3 Uh
lemma q7:E ip 4095 5:=b6 ol [(pv,4)]  (T Lv) (B Ui N)
lemma Uj:E mu 4095 5:=G 0x18007828c369875b161 q7
lemma q6i:E nz 4015 8:=b6 gi [(rx,5),(mu,6),(ip,7),(nl,5)]  (T Lw) (B (O 4015 q6h rfl) (B (O 4015 Uj rfl) (B (O 4015 j1 rfl) (B (O 4015 U2 rfl) N))))
lemma U3:E iq 3835 8:=G 0x18008c28837c539845a41b35d45e360721663 q6i
lemma q6j:E lu 3966 8:=G 0x14cd04e7d01d15590da85c25d5df1608e22e3 U3
lemma q6k:E mq 4094 6:=G 0x11402c28c30581da7db8de260 j1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6l:E mm 3966 10:=b6 fc [(pc,5),(2884299,8),(kb,8),(lu,9),(mq,7)]  (by decide +kernel) (B (O 3966 Uf rfl) (B q6f (B q6g (B q6j (B (O 3966 q6k rfl) N)))))
lemma Uk:E gk 3070 10:=G 0x11011037868877c98cb61271365575731e41f361463 q6l
lemma U4:E kz 3583 6:=G 0x128e1cf25089a7db85c2603611e2 i5
lemma q6m:E ld 3581 7:=G 0x15c05415854583d941d2de25f2a3 Cb
lemma q6n:E py 3581 7:=G sh T8
lemma q6o:E 31138631680 3071 5:=b6 32767 [(tj,5)]  (by decide +kernel) (B A5 N)
lemma q6p:E 241280 3583 5:=G 0x12cc28e1cf25045e2603611e2 q6o
lemma q6q:E 6391296 4093 4:=G 0x12403c254329e4205a1 H1
lemma q6r:E 2663040 4093 4:=G 0x13ce54f2503604e11e2 A5
lemma Ul:E ph 3583 6:=G 0x128e1cf25089a7db85c5a04e1562 i5
lemma Um:E 6817408 3583 4:=G 0x128e1cf2505a04e1562 A5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:E km 3581 10:=b6 fh [(kz,7),(ld,8),(py,8),(241280,6),(6391296,5),(2663040,5),(ph,7),(6817408,5)]  (T Ek) (B (O 3581 U4 rfl) (B q6m (B q6n (B (O 3581 q6p rfl) (B (O 3581 q6q rfl) (B (O 3581 q6r rfl) (B (O 3581 Ul rfl) (B (O 3581 Um rfl) N))))))))
lemma Un:E gz 4030 10:=G md Iz
lemma Ja:E oe 4031 4:=G 0x10c2860 i6
lemma Uo:E 352321557 4031 4:=G 0x110261e7206a2 i6
lemma q6s:E jb 4031 6:=G 0x110279889a85b720 j1
lemma o4:E gm 4031 8:=b6 ga [(mz,5),(nl,5),(oe,5),(352321557,5),(ip,7),(jb,7)]  (T J9) (B i6 (B U2 (B Ja (B Uo (B j1 (B q6s N))))))
lemma Up:E mb 4094 8:=G sf o4
lemma D5:E js 4095 5:=G 0x158050254329821a25b89e q7
lemma v6:E sw 4095 5:=G 0x12ca0940d51568e2 D5
lemma N5:E kp 4095 5:=G 0x18c288380544840938b5e05a1523 v6
lemma N6:E nt 4095 6:=b6 ga [(kp,6)]  (T Lx) (B N5 N)
lemma Ff:E ss 4095 6:=G 0x158d10e8910547d7160 N6
lemma n5:E ja 4095 5:=b6 ol [(pn,4)]  (T Lu) (B Cd N)
lemma C5:E mf 4095 5:=G si n5
lemma Fg:E rv 4095 5:=G 0x16c06417453cc552 C5
lemma Fh:E rs 4095 6:=b6 oq [(rv,6)]  (by decide +kernel) (B Fg N)
lemma Fi:E 852172850 4095 6:=G 0x104f4d065111571715b Fh
lemma L0:E lp 4095 6:=G 0x18c18847c574d7106515d3 Fi
lemma Fj:E kb 3967 6:=G uu N3
lemma q6:E mv 3839 6:=G uf j1
lemma zG:E pc 4095 3:=G 0x18c17827c5020 Cc
lemma x9:E lv 4095 5:=G 0x18008c17c568c74d6515125d3 C5
lemma Fk:E ob 4095 5:=G ux x9
lemma Fl:E kb 4095 5:=G uu C5
lemma Mi:E mv 4095 5:=G uf q7
lemma R1:E nm 4095 5:=G 0x104331839a35b7e1 q7
lemma Mj:E 7518027783 4095 5:=G 0x148c4cd50e R1
lemma gK:J il (H 3967) 7 []:=V gi [(kb,7)] [] (T Y5) (B Fj N)
lemma gL:J il (H 3839) 7 [ew]:=V gi [(mv,7)] [ew] (T Y5) (B q6 N)
lemma gM:J il (H 4095) 7 [fg,ew]:=V gi [(pc,4),(39728447525,4),(ob,6),(kb,6),(mv,6),(7518027783,6)] [fg,ew] (T Y5) (B zG (B Uh (B Fk (B Fl (B Mi (B Mj N))))))
lemma gN:J il (H 4095) 7 [ew]:=Z fg il 7 4095 3839 [ew] gL gM
lemma gP:J il (H 4095) 7 []:=Z ew il 7 4095 3967 [] gK gN
lemma C6:E il 4095 7:=d0 gP
lemma Mk:E nz 4095 7:=G 0x10c16126d369475785f C6
lemma Fm:E sx 4095 7:=G uy Mk
lemma Z9:E p3 4095 7:=G 0x110371b31e35f421463 Fm
lemma L3:E kr 4095 7:=G 0x17c06443458cc750898 Z9
lemma Fn:E 54539059250 4095 6:=G 0x158d88e7101115d38d475615715f160662063 N6
lemma Fo:E sr 4095 8:=b6 0x3fffffffffffff [(ss,7),(lp,7),(kr,8),(54539059250,7),(852172850,7)]  (by decide +kernel) (B Ff (B L0 (B L3 (B Fn (B Fi N)))))
lemma L4:E lc 4094 8:=G sg o4
lemma zH:E pp 4094 4:=G 0x1302784420 i6
lemma zI:E 50343939 4094 4:=G 0x130260405e360662 i6
lemma zJ:E 3222011907 4094 4:=G 0x178e48f0107e04e1062 A5
lemma zK:E p2 4094 4:=G 0x115345505935b15d N2
lemma zL:E ke 4094 6:=G 0x178230311889a41b05e7e0361 j1
lemma Ml:E py 3583 6:=G sh A6
lemma zM:E kt 3583 6:=G 0x12ce1cf2508da7db85c5e04e1562 i5
lemma zN:E km 3583 9:=b6 fh [(ld,7),(kn,7),(ph,7),(kz,7),(py,7),(kt,7)]  (T Ek) (B Uc (B Iy (B Ul (B U4 (B Ml (B zM N))))))
lemma zO:E gz 4094 9:=G md zN
lemma Mm:E 436314112 3583 4:=G 0x165a71b3604213e2 y2
lemma Fp:E jx 3583 4:=G 0x16d3655757 N2
lemma Fq:E lf 3583 6:=G 0x11ce28f25065a71b3602612a2 i5
lemma Mn:E p6 3583 6:=G 0x11ce2cf25065a75b75c4e05e1562 i5
lemma zP:E 108160 3583 4:=G 0x124d28f1d129941b25d H0
lemma zQ:E ni 3583 6:=G 0x11ce28f25065a71b4e05a1562 i5
lemma Aa:E ku 3583 4:=G 0x18cf85075b75c1610e2 b8
lemma Mo:E pl 3583 4:=G 0x188f85071b5a1562 b8
lemma zR:E mi 3583 6:=G 0x15805425c51120d489e860 q6
lemma Fr:E 61083746360 3583 7:=b6 ga [(ku,5),(pl,5),(mi,7)]  (by decide +kernel) (B Aa (B Mo (B zR N)))
lemma zS:E 954437120 3583 7:=G 0x13c34444055d675c2612e22a3 Fr
lemma zT:E p1 3583 9:=b6 fc [(py,7),(436314112,5),(6817408,5),(jx,5),(lf,7),(p6,7),(108160,5),(ni,7),(954437120,8)]  (by decide +kernel) (B Ml (B Mm (B Um (B Fp (B Fq (B Mn (B zP (B zQ (B zS N)))))))))
lemma zU:E ie 4094 9:=G 0x130700948a60b04f4d065111571715b zT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:J ft (H 2046) 11 []:=V fe du [] (T n1) (B Tz N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:J ft (H 3966) 11 [eu]:=V fe du [eu] (T n1) (B Ue N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:J ft (H 3070) 11 [ew,eu]:=V fe [(gk,11)] [ew,eu] (T n1) (B Uk N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:J ft (H 4030) 11 [ey,ew,eu]:=V fe du [ey,ew,eu] (T n1) (B Un N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:J ft (H 4094) 11 [fk,ey,ew,eu]:=V fe [(mb,9),(sr,9),(lc,9),(51552387120,6),(mf,7),(nn,7),(pp,5),(50343939,5),(3222011907,5),(p2,5),(ke,7),(gz,10),(ie,10)] [fk,ey,ew,eu] (T n1) (B Up (B (O 4094 Fo rfl) (B L4 (B Tw (B Ty (B Tx (B zH (B zI (B zJ (B zK (B zL (B zO (B zU N)))))))))))))
lemma gV:J ft (H 4094) 11 [ey,ew,eu]:=Z fk ft 11 4094 4030 [ey,ew,eu] gT gU
lemma gW:J ft (H 4094) 11 [ew,eu]:=Z ey ft 11 4094 3070 [ew,eu] gS gV
lemma gX:J ft (H 4094) 11 [eu]:=Z ew ft 11 4094 3966 [eu] gR gW
lemma gY:J ft (H 4094) 11 []:=Z eu ft 11 4094 2046 [] gQ gX
lemma zV:E ft 4094 11:=d0 gY
lemma Fs:E 58902405174 4063 11:=G ot zV
lemma Ab:E 704817792 4095 5:=G 0x14423c33452c81cb7606e1663 v6
lemma t0:E jq 4095 5:=G 0x104714910b7cd8cf89175b71d Ab
lemma Ft:E pb 4095 5:=G 0x164160474501c7a2 t0
lemma Mp:E jx 4079 4:=G 0x17536df563 X
lemma Mq:E jx 4087 4:=G 0x16d36557565dc U0
lemma Mr:E ro 4087 4:=G 0x15d315749901d15f063 X
lemma Ms:E 20401172480 3935 3:=b6 511 []  (by decide +kernel) N
lemma zW:E 698613760 2039 3:=G 0x160c74d6d049e5df562 Ms
lemma Ac:E om 2039 8:=b6 gi [(jx,5),(ro,5),(698613760,4)]  (T Ly) (B (O 2039 Mq rfl) (B (O 2039 Mr rfl) (B zW N)))
lemma Mt:E om 2031 8:=G 0x10c16126d3655757 Ac
lemma zX:E od 3967 4:=G 0x17d389585771b71d N2
lemma zY:E nf 3967 4:=G 0x17d38576dd35f3e3 X
lemma Mu:E mc 3967 4:=G 0x188f7d07db35c361662 b8
lemma G0:E jt 3935 7:=b6 rq [(od,5),(nf,5),(mc,5)]  (T Lg) (B (O 3935 zX rfl) (B (O 3935 zY rfl) (B (O 3935 Mu rfl) N)))
lemma zZ:E mn 2031 7:=G 0x15cd54f4d08d985b7dc75f8e2 G0
lemma Ad:E kz 3935 6:=b6 ol []  (by decide +kernel) N
lemma qb:E mr 2031 6:=G 0x18c784978a14d0cf01075f6e1622 Ad
lemma qc:E 36507224226 4063 4:=G 0x11c32c47c98ca055156 t5
lemma Mv:E mo 4063 6:=G 0x10ce54f85005a4db7dc1605e18e2 i5
lemma qd:E kt 3935 6:=G 0x12ca4cd54f5d08e2 Ad
lemma Mw:E 10740040320 3967 4:=G 0x17d38571d925d563 X
lemma qe:E 45097156650 4095 3:=G 0x10c2860 Cc
lemma qf:E lu 3935 8:=b6 gi [(36507224226,5),(mo,7),(kt,7),(10740040320,5),(te,5),(45097156650,4)]  (by decide +kernel) (B (O 3935 qc rfl) (B (O 3935 Mv rfl) (B qd (B (O 3935 Mw rfl) (B (O 3935 Ix rfl) (B (O 3935 qe rfl) N))))))
lemma Ae:E iq 3067 8:=G 0x13816838054477498cb3536557d741f7218a3 qf
lemma Mx:E iq 3963 8:=G 0x140d44e8998da7dc81d Ae
lemma qg:E sx 2031 8:=G 0x174d60e6d06518d979a85c7dd15f0200e2063 Mx
lemma qh:E oc 4079 4:=G 0x16547d7760 D3
lemma qi:E 43631247360 2047 4:=G 0x18536d68d95db75c U0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:E gw 2031 10:=b6 fh [(pb,6),(jx,5),(om,9),(mn,8),(mr,7),(sx,9),(oc,5),(43631247360,5)]  (T J0) (B (O 2031 Ft rfl) (B (O 2031 Mp rfl) (B Mt (B zZ (B qb (B qg (B (O 2031 qh rfl) (B (O 2031 qi rfl) N))))))))
lemma qj:E kd 4091 4:=G 0x188f7db35c8213a2 b8
lemma Fu:E mx 3071 4:=G 0x13da35b41c8607e1 y2
lemma Af:E jt 3067 7:=G 0x170d64f6d08997db85c G0
lemma qk:E 20406075392 3935 3:=G 0x148c4cd590 Ms
lemma Mz:E 20401094675 3967 4:=G 0x17c078288405e7e0 i6
lemma Na:E ln 3935 8:=b6 gi [(53687091250,5),(pc,5),(20406075392,4),(20401094675,5),(kb,7),(te,5)]  (T Dv) (B (O 3935 Tt rfl) (B (O 3935 Uf rfl) (B qk (B (O 3935 Mz rfl) (B (O 3935 Fj rfl) (B (O 3935 Ix rfl) N))))))
lemma Fv:E 956534841 3067 8:=G 0x11010c46127136d675731e41f3e2463 Na
lemma ql:E sn 3067 8:=G 0x18008c388484538c44f69875b Fv
lemma Nb:E kd 4063 4:=G 0x138f81035b7dc821 b8
lemma qm:E 24696156160 3935 5:=b6 65535 [(kd,5)]  (by decide +kernel) (B (O 3935 Nb rfl) N)
lemma qn:E 503439360 3067 5:=G 0x168c70d64e6d065e6df7203e2 qm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fw:E 67612434432 3067 10:=b6 jc [(tj,5),(kd,5),(mx,5),(jt,8),(sn,9),(iq,9),(503439360,6)]  (by decide +kernel) (B (O 3067 A5 rfl) (B (O 3067 qj rfl) (B (O 3067 Fu rfl) (B Af (B ql (B Ae (B qn N)))))))
lemma Fx:E 67612434432 3963 10:=G 0x140d44e8998da85b7dc81d Fw
lemma Fy:E 45812812458 3959 10:=G 0x14cd04e64f7d01d15590da85c25d5df1602618e22e3 Fx
lemma Nc:E 45812984448 2039 10:=G ty Fy
lemma Fz:E 232960 3071 4:=G 0x14432c44093d5416 t5
lemma Ag:E ld 4093 6:=G 0x12403c25432d845a5db29e4205a1 j1
lemma qo:E 419430425 4095 3:=G 0x110e7100d46d6020622 v7
lemma Ah:E ip 4094 6:=G 0x160278381b j1
lemma qp:E nl 3583 4:=G 0x168c60e6d009e0200e2 m4
lemma Ga:E jb 4094 6:=G 0x178260311889a71b11e860721 j1
lemma qq:E oe 3583 4:=G 0x11120d401789e8608a3 H2
lemma Gb:E 20719861779 3951 7:=G 0x110304460670964a7928957d6 N4
lemma Nd:E 22900899861 3838 7:=G 0x170068160409989e81f Gb
lemma G1:E 22548664341 4027 7:=G 0x180078188439831941c09e81f Gb
lemma qr:E 22900899861 3070 7:=G 0x170068260460c68e71089e G1
lemma qs:E 5452595205 4094 4:=G 0x168760b80d79109901d Cf
lemma qt:E 18538823697 4094 4:=G 0x1602784720 i6
lemma gZ:J gm (H 3582) 8 []:=V ga [(419430425,4),(ip,7),(nl,5),(jb,7),(oe,5),(pv,4)] [] (T J9) (B (O 3582 qo rfl) (B (O 3582 Ah rfl) (B (O 3582 qp rfl) (B (O 3582 Ga rfl) (B (O 3582 qq rfl) (B (O 3582 Ui rfl) N))))))
lemma hE:J gm (H 3838) 8 [ex]:=V ga ec [ex] (T J9) (B Nd N)
lemma hH:J gm (H 3070) 8 [fg,ex]:=V ga ec [fg,ex] (T J9) (B qr N)
lemma hJ:J gm (H 4030) 8 [ey,fg,ex]:=V ga [(jb,7),(ip,7),(5452595205,5),(18538823697,5),(mz,5),(nl,5),(oe,5),(352321557,5)] [ey,fg,ex] (T J9) (B (O 4030 Ga rfl) (B (O 4030 Ah rfl) (B (O 4030 qs rfl) (B (O 4030 qt rfl) (B (O 4030 i6 rfl) (B (O 4030 U2 rfl) (B (O 4030 Ja rfl) (B (O 4030 Uo rfl) N))))))))
lemma hQ:J gm (H 4094) 8 [fk,ey,fg,ex]:=V ga [(jb,7),(ip,7)] [fk,ey,fg,ex] (T J9) (B Ga (B Ah N))
lemma hV:J gm (H 4094) 8 [ey,fg,ex]:=Z fk gm 8 4094 4030 [ey,fg,ex] hJ hQ
lemma hW:J gm (H 4094) 8 [fg,ex]:=Z ey gm 8 4094 3070 [fg,ex] hH hV
lemma hX:J gm (H 4094) 8 [ex]:=Z fg gm 8 4094 3838 [ex] hE hW
lemma hY:J gm (H 4094) 8 []:=Z ex gm 8 4094 3582 [] gZ hX
lemma t1:E gm 4094 8:=d0 hY
lemma Nf:E ub 4093 8:=G 0x12401822c328455849a5db59c2de2601612a2 t1
lemma L5:E 56922210357 3839 8:=G 0x18007828c388451849a5db59c161 o4
lemma L6:E 14913080 4093 8:=G 0x14002825854522d43de2600e2563 L5
lemma Ng:E 104025 3069 7:=G 0x13123d5416 N4
lemma z8:E ti 3071 7:=b6 ga en  (by decide +kernel) (B i5 N)
lemma qu:E 13048945 3071 7:=G 0x11822c328430e44f49a5db59c0201612a2 z8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gc:E rp 3069 10:=b6 fu [(232960,5),(ld,7),(ub,9),(14913080,9),(104025,8),(6555200,5),(13048945,8)]  (by decide +kernel) (B (O 3069 Fz rfl) (B (O 3069 Ag rfl) (B (O 3069 Nf rfl) (B (O 3069 L6 rfl) (B Ng (B (O 3069 Ug rfl) (B (O 3069 qu rfl) N)))))))
lemma Nh:E nr 2043 10:=G 0x12403c48452c684944a8cb44c8911d20553567d7 Gc
lemma Ni:E nd 4031 6:=G tz j1
lemma qv:E 4980755 4031 4:=G 0x110204349e5a04e1 H1
lemma Gd:E tr 4087 4:=G 0x178888a49a59c020122 D6
lemma R3:E ln 4023 8:=b6 gi [(ro,5),(pw,5),(nd,7),(4980755,5),(tr,5)]  (T Dv) (B (O 4023 Mr rfl) (B (O 4023 A4 rfl) (B (O 4023 Ni rfl) (B (O 4023 qv rfl) (B (O 4023 Gd rfl) N)))))
lemma qw:E 22554083349 4023 7:=G 0x148c50e590 G1
lemma qx:E il 4023 8:=G 0x15cd48e4d05118d979a7dc81d15f0200620a3 U3
lemma qy:E 1835015 4031 4:=G 0x104204449e4e0522 i6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ge:E so 4023 10:=b6 jc [(pw,5),(ln,9),(22554083349,8),(il,9),(1835015,5)]  (by decide +kernel) (B (O 4023 A4 rfl) (B R3 (B qw (B qx (B (O 4023 qy rfl) N)))))
lemma Ai:E so 3831 10:=G 0x18008c17828847c55125d3 Ge
lemma Gf:E p5 2045 10:=G 0x13406411c26444c54527532d47563de6df2600e2563 Ai
lemma Nj:E p0 4093 4:=G 0x13da85b25c3607e11e2 y2
lemma Nk:E lw 3583 4:=G 0x128f25071b2612a2 b8
lemma qz:E 25769903616 4095 3:=G 0x188e8502942568603e2 v7
lemma q10:E jt 3567 7:=G 0x184d88f7d08997db85c G0
lemma q11:E jt 3551 7:=G 0x16cd64f71085f G0
lemma Nl:E mx 3583 4:=G 0x18408847c53d2416357 A4
lemma Nm:E it 3583 4:=G 0x188f85071b b8
lemma Nn:E nf 3583 4:=G 0x164f6d07db85c361662 b8
lemma q12:E p0 3583 4:=G 0x11cf2507db85c3611e2 b8
lemma hZ:J ib (H 3581) 8 []:=V ga [(p0,5),(lf,7),(kz,7),(lw,5),(25769903616,4)] [] (T P4) (B (O 3581 Nj rfl) (B (O 3581 Fq rfl) (B (O 3581 U4 rfl) (B (O 3581 Nk rfl) (B (O 3581 qz rfl) N)))))
lemma iA:J ib (H 3567) 8 [4032]:=V ga eb [4032] (T P4) (B q10 N)
lemma iB:J ib (H 3551) 8 [et,4032]:=V ga eb [et,4032] (T P4) (B q11 N)
lemma iC:J ib (H 3583) 8 [ev,et,4032]:=V ga [(kz,7),(lf,7),(436314112,5),(mx,5),(it,5),(nf,5),(p0,5),(lw,5)] [ev,et,4032] (T P4) (B U4 (B Fq (B Mm (B Nl (B Nm (B Nn (B q12 (B Nk N))))))))
lemma iD:J ib (H 3583) 8 [et,4032]:=Z ev ib 8 3583 3551 [et,4032] iB iC
lemma iE:J ib (H 3583) 8 [4032]:=Z et ib 8 3583 3567 [4032] iA iD
lemma iF:J ib (H 3583) 8 []:=Z 4032 ib 8 3583 3581 [] hZ iE
lemma R4:E ib 3583 8:=d0 iF
lemma L7:E kl 4079 8:=G 0x14477498ca64f7d085c R4
lemma G2:E kx 4063 8:=G 0x158d54f4d051189985b7dc81d6a3 L7
lemma Gg:E lr 2047 8:=G 0x10546557d60da85c5df1607618e2 G2
lemma Gh:E 116480 3071 4:=G 0x138c3ce21e2602a2 m4
lemma Gi:E js 3071 6:=G uv A6
lemma Aj:E js 3063 7:=G uv T8
lemma No:E jk 4031 6:=G ua j1
lemma q13:E 486658077 4031 7:=b6 oq [(jk,7)]  (by decide +kernel) (B No N)
lemma q14:E sq 4063 7:=G 0x18002023835048cc2ce44f5d089829a5db59c q13
lemma Np:E kn 4063 6:=G 0x14008825854528d43de860563 q6
lemma Gj:E ns 3071 4:=G 0x144c3ce8de860 m4
lemma Gk:E 7341824 3071 4:=G 0x150c54e59021e2602a2 m4
lemma q15:E 30072111104 3071 4:=G 0x158050254389e H1
lemma t4:E jk 4095 5:=G ua q7
lemma R5:E nj 4095 5:=G 0x104360c64f71035b t4
lemma Gl:E 318846163 3071 6:=b6 oq [(nj,6)]  (by decide +kernel) (B (O 3071 R5 rfl) N)
lemma Nq:E sq 3071 6:=G 0x18008c18842062c750c5cd59039845959c Gl
lemma iG:J gv (H 3069) 9 []:=V fu [(ir,7),(116480,5),(ld,7),(js,7)] [] (T P5) (B (O 3069 A6 rfl) (B (O 3069 Gh rfl) (B (O 3069 Ag rfl) (B (O 3069 Gi rfl) N))))
lemma iH:J gv (H 3063) 9 [4032]:=V fu [(js,8)] [4032] (T P5) (B Aj N)
lemma iI:J gv (H 3039) 9 [ez,4032]:=V fu [(js,7),(sq,8),(ir,7),(kn,7)] [ez,4032] (T P5) (B (O 3039 Gi rfl) (B (O 3039 q14 rfl) (B (O 3039 A6 rfl) (B (O 3039 Np rfl) N))))
lemma iJ:J gv (H 3067) 9 [ev,ez,4032]:=V fu [(ir,8)] [ev,ez,4032] (T P5) (B T8 N)
lemma iK:J gv (H 3071) 9 [fa,ev,ez,4032]:=V fu [(ir,7),(js,7),(116480,5),(232960,5),(ns,5),(7341824,5),(30072111104,5),(tj,5),(sq,7)] [fa,ev,ez,4032] (T P5) (B A6 (B Gi (B Gh (B Fz (B Gj (B Gk (B q15 (B A5 (B Nq N)))))))))
lemma iL:J gv (H 3071) 9 [ev,ez,4032]:=Z fa gv 9 3071 3067 [ev,ez,4032] iJ iK
lemma iM:J gv (H 3071) 9 [ez,4032]:=Z ev gv 9 3071 3039 [ez,4032] iI iL
lemma iN:J gv (H 3071) 9 [4032]:=Z ez gv 9 3071 3063 [4032] iH iM
lemma iO:J gv (H 3071) 9 []:=Z 4032 gv 9 3071 3069 [] iG iN
lemma C7:E gv 3071 9:=d0 iO
lemma Nr:E td 2047 9:=G 0x138834944a30b68e64f7506110940551560177e18e27a3 C7
lemma q16:E p3 3951 8:=G 0x170d64e75061111905a15c01d01f160622323 U3
lemma q17:E 596520995 3959 8:=G 0x14813026040055d345475601701f3606624a3 Tv
lemma q18:E 596520995 3963 8:=b6 gi [(p8,8)]  (by decide +kernel) (B Ts N)
lemma q19:E mf 3966 7:=G 0x130f49505901b15d Ub
lemma Ns:E p2 3967 4:=G 0x144f3505db4dc161062 b8
lemma q1a:E ro 3967 4:=G 0x149505901b15d N2
lemma q1b:E p8 3967 6:=G 0x104261265475731e360463 q6
lemma Gm:E se 4095 5:=G 0x104360c64f7104984db59c t4
lemma iP:J ie (H 3951) 9 []:=V fc eo [] (T P6) (B q16 N)
lemma iQ:J ie (H 3959) 9 [et]:=V fc er [et] (T P6) (B q17 N)
lemma iR:J ie (H 3963) 9 [ez,et]:=V fc er [ez,et] (T P6) (B q18 N)
lemma iS:J ie (H 3966) 9 [fa,ez,et]:=V fc [(mf,8)] [fa,ez,et] (T P6) (B q19 N)
lemma iT:J ie (H 3967) 9 [63,fa,ez,et]:=V fc [(mf,7),(nh,5),(p2,5),(ro,5),(p8,7),(nj,6),(se,6)] [63,fa,ez,et] (T P6) (B N3 (B U1 (B Ns (B q1a (B q1b (B (O 3967 R5 rfl) (B (O 3967 Gm rfl) N)))))))
lemma iU:J ie (H 3967) 9 [fa,ez,et]:=Z 63 ie 9 3967 3966 [fa,ez,et] iS iT
lemma iV:J ie (H 3967) 9 [ez,et]:=Z fa ie 9 3967 3963 [ez,et] iR iU
lemma iW:J ie (H 3967) 9 [et]:=Z ez ie 9 3967 3959 [et] iQ iV
lemma iX:J ie (H 3967) 9 []:=Z et ie 9 3967 3951 [] iP iW
lemma Ak:E ie 3967 9:=d0 iX
lemma Nt:E gg 2047 9:=G 0x18008c18847c568c74d7106515125d3398 Ak
lemma q1c:E lq 2047 9:=G 0x12ca18b50e54f5d04910940d51560178e27a3 C7
lemma q1d:E 61069295672 3055 8:=G 0x18403c16c58924131157178d8459 Ac
lemma q1e:E 60129771576 3039 7:=G 0x11408c684988a4523d5416 N4
lemma q1f:E 55616679936 3951 8:=b6 ga em  (by decide +kernel) (B D4 N)
lemma Nu:E oy 3070 8:=G 0x18cc14d75089811901f q1f
lemma Al:E kh 3071 6:=G ui i5
lemma R6:E kk 3071 4:=G 0x144f75b161122 b8
lemma Nv:E 200753 3071 4:=G 0x130e44f020161122 A5
lemma Gn:E uc 3071 4:=G 0x13cc3ce0de020122 m4
lemma Nw:E 26843648000 3071 4:=G 0x13ce860 m4
lemma R7:E jb 4095 5:=G 0x110279889a85b720 q7
lemma iY:J fy (H 3055) 9 []:=V fc [(61069295672,9)] [] (T w5) (B q1d N)
lemma iZ:J fy (H 3067) 9 [et]:=V fc [(956534841,9)] [et] (T w5) (B Fv N)
lemma jA:J fy (H 3039) 9 [fa,et]:=V fc [(60129771576,8)] [fa,et] (T w5) (B q1e N)
lemma jB:J fy (H 3070) 9 [ev,fa,et]:=V fc [(oy,9)] [ev,fa,et] (T w5) (B Nu N)
lemma jC:J fy (H 3071) 9 [63,ev,fa,et]:=V fc [(kh,7),(kk,5),(200753,5),(ns,5),(uc,5),(26843648000,5),(jk,6),(jb,6)] [63,ev,fa,et] (T w5) (B Al (B R6 (B Nv (B Gj (B Gn (B Nw (B (O 3071 t4 rfl) (B (O 3071 R7 rfl) N))))))))
lemma jD:J fy (H 3071) 9 [ev,fa,et]:=Z 63 fy 9 3071 3070 [ev,fa,et] jB jC
lemma jE:J fy (H 3071) 9 [fa,et]:=Z ev fy 9 3071 3039 [fa,et] jA jD
lemma jF:J fy (H 3071) 9 [et]:=Z fa fy 9 3071 3067 [et] iZ jE
lemma jG:J fy (H 3071) 9 []:=Z et fy 9 3071 3055 [] iY jF
lemma Am:E fy 3071 9:=d0 jG
lemma q1g:E rt 3071 9:=G tx Am
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:E 1023663997 3071 10:=b6 ic [(rt,10)]  (by decide +kernel) (B q1g N)
lemma q1h:E 1040445374 2047 10:=G 0x13403823c34444051c62ca04c65875c Nx
lemma Ny:E p3 3055 8:=G 0x174d60e71065131a15f020122063 Ae
lemma q1i:E kh 3070 7:=G 0x170d75061111915c01d01f622323 D4
lemma Nz:E 318767123 3071 4:=G 0x164c60e71005e020122 m4
lemma C8:E 30534533148 4095 4:=b6 ol []  (by decide +kernel) N
lemma An:E sd 4095 4:=G 0x104210365a71b3604213e2 C8
lemma y0:E ur 3071 7:=b6 ga [(318767123,5),(uc,5),(jk,6),(nj,6),(sd,5)]  (by decide +kernel) (B Nz (B Gn (B (O 3071 t4 rfl) (B (O 3071 R5 rfl) (B (O 3071 An rfl) N)))))
lemma Oa:E 822083633 3071 4:=G 0x1700604745612716757 A4
lemma jH:J kg (H 3055) 9 []:=V jc eo [] (T X6) (B Ny N)
lemma jI:J kg (H 3067) 9 [et]:=V jc [(956534841,9)] [et] (T X6) (B Fv N)
lemma jJ:J kg (H 3070) 9 [fa,et]:=V jc [(kh,8)] [fa,et] (T X6) (B q1i N)
lemma jK:J kg (H 3071) 9 [63,fa,et]:=V jc [(kh,7),(ur,8),(kk,5),(822083633,5),(200753,5),(uc,5),(sd,5)] [63,fa,et] (T X6) (B Al (B y0 (B R6 (B Oa (B Nv (B Gn (B (O 3071 An rfl) N)))))))
lemma jL:J kg (H 3071) 9 [fa,et]:=Z 63 kg 9 3071 3070 [fa,et] jJ jK
lemma jM:J kg (H 3071) 9 [et]:=Z fa kg 9 3071 3067 [et] jI jL
lemma jN:J kg (H 3071) 9 []:=Z et kg 9 3071 3055 [] jH jM
lemma R8:E kg 3071 9:=d0 jN
lemma Ob:E ou 2047 9:=G 0x18007818838c484508c80d8cf85089169869971b75c R8
lemma q1j:E so 2047 9:=G 0x18007818838c47c508c80d8cf7d079151849959b5dc4dd R8
lemma q1k:E 596520995 2043 8:=G 0x13406444c545275631e35f622463 R3
lemma q1l:E om 2046 8:=G 0x14c04815435c5658 Ac
lemma q1m:E nh 2047 4:=G 0x164f7504db5dc361462 b8
lemma q1n:E um 2047 7:=G 0x13403013c344415065875c y0
lemma q1o:E om 2047 7:=b6 gi []  (T Ly) N
lemma Go:E 30534534940 4095 5:=b6 ga [(30534533148,5)]  (by decide +kernel) (B C8 N)
lemma q1p:E 698781737 4095 5:=G 0x13024433c44885c954a61a75b75c020161462 Go
lemma jO:J io (H 2031) 9 []:=V fc ep [] (T P7) (B Mt N)
lemma jP:J io (H 2039) 9 [et]:=V fc ep [et] (T P7) (B Ac N)
lemma jQ:J io (H 2043) 9 [ez,et]:=V fc er [ez,et] (T P7) (B q1k N)
lemma jR:J io (H 2046) 9 [fa,ez,et]:=V fc ep [fa,ez,et] (T P7) (B q1l N)
lemma jS:J io (H 2047) 9 [63,fa,ez,et]:=V fc [(nh,5),(p2,5),(um,8),(om,8),(698781737,6)] [63,fa,ez,et] (T P7) (B q1m (B A7 (B q1n (B q1o (B (O 2047 q1p rfl) N)))))
lemma jT:J io (H 2047) 9 [fa,ez,et]:=Z 63 io 9 2047 2046 [fa,ez,et] jR jS
lemma jU:J io (H 2047) 9 [ez,et]:=Z fa io 9 2047 2043 [ez,et] jQ jT
lemma jV:J io (H 2047) 9 [et]:=Z ez io 9 2047 2039 [et] jP jU
lemma jW:J io (H 2047) 9 []:=Z et io 9 2047 2031 [] jO jV
lemma Gp:E io 2047 9:=d0 jW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1q:E 801042479 2047 10:=b6 ic [(io,10)]  (by decide +kernel) (B Gp N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1r:E 58902408630 4063 12:=b6 0xfffffffffffffffffffffffffffffffffff eh  (by decide +kernel) (B Fs N)
lemma q1s:E fl 3055 10:=G 0x11408c14437454528533d56d711889941b71d8de3618a3 My
lemma Oc:E sc 4087 4:=G 0x164f4d071b59c5a1562 b8
lemma Od:E p9 4087 7:=G 0x11826034841ce64f4d029a71b59c2605a1562 z8
lemma Oe:E kc 3063 7:=G rr Af
lemma Of:E uc 4031 4:=G 0x11020c431e4203e2 i6
lemma Ao:E 118813 4031 5:=b6 4095 [(uc,5)]  (by decide +kernel) (B Of N)
lemma q1t:E 21480080660 4087 5:=G 0x158010228388450c88e20f810 Ao
lemma q1u:E 7602205 3071 5:=G 0x158050254348448c50e54f590 Ao
lemma q1v:E pk 3071 5:=b6 ol [(it,5)]  (by decide +kernel) (B b8 N)
lemma Og:E po 3071 5:=G 0x160c64f7104984db59c7e1 q1v
lemma Gq:E 20401095891 3935 5:=b6 16383 [(20401094675,5)]  (by decide +kernel) (B (O 3935 Mz rfl) N)
lemma q1w:E 5506389 3063 5:=G 0x110108428720a49e59f522 Gq
lemma q1x:E 22554084672 3063 5:=G 0x180088178420628720a51e59f4a2 Gq
lemma q1y:E ky 3071 7:=b6 ga en  (T Lh) (B i5 N)
lemma q1z:E ut 4087 7:=G 0x104c1ce64f4d011829a71b59c0de2605a1562 q1y
lemma Oh:E 520220703 3071 8:=b6 0x3ffffffffffff [(ur,8)]  (by decide +kernel) (B y0 N)
lemma Oi:E 20724843731 4087 8:=G 0x160118278348448c70d28e88f5901da7db4dc Oh
lemma Gr:E la 3071 6:=G ug i5
lemma q1A:E 528220191 3071 8:=G rg Oh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1B:E 33814218719 3063 12:=b6 ff [(sc,5),(p9,8),(7341824,5),(kc,8),(tr,5),(js,8),(21480080660,6),(7602205,6),(po,6),(5506389,6),(22554084672,6),(ut,8),(20724843731,9),(la,7),(528220191,9)]  (by decide +kernel) (B (O 3063 Oc rfl) (B (O 3063 Od rfl) (B (O 3063 Gk rfl) (B Oe (B (O 3063 Gd rfl) (B Aj (B (O 3063 q1t rfl) (B (O 3063 q1u rfl) (B (O 3063 Og rfl) (B q1w (B q1x (B (O 3063 q1z rfl) (B (O 3063 Oi rfl) (B (O 3063 Gr rfl) (B (O 3063 q1A rfl) N)))))))))))))))
lemma G3:E iq 4095 7:=G 0x17406416827054523533944178de8a3 C6
lemma Ap:E la 4095 5:=G ug n5
lemma jX:J gg (H 3071) 8 []:=V fc [(iq,8),(la,7)] [] (T F0) (B (O 3071 G3 rfl) (B Gr N))
lemma jY:J gg (H 4095) 8 [ey]:=V fc [(iq,8),(lv,6),(la,6),(kp,6),(nt,7),(lp,7)] [ey] (T F0) (B G3 (B x9 (B Ap (B N5 (B N6 (B L0 N))))))
lemma jZ:J gg (H 4095) 8 []:=Z ey gg 8 4095 3071 [] jX jY
lemma Gs:E gg 4095 8:=d0 jZ
lemma Gt:E ie 4095 8:=G rc Gs
lemma Gu:E p1 4095 8:=G rm Gt
lemma Aq:E mc 3071 4:=G 0x164f71035b7e1 b8
lemma q1C:E kd 3071 4:=G 0x139a35b41c7e1 y2
lemma q1D:E od 3071 4:=G 0x165a7e0 y2
lemma Oj:E my 3071 6:=G 0x168e64f71035b7e1 i5
lemma kB:J iy (H 3067) 8 []:=V ga eb [] (T Dw) (B Af N)
lemma kC:J iy (H 3071) 8 [fa]:=V ga [(ja,7),(lz,5),(it,5),(mc,5),(kd,5),(mx,5),(od,5),(my,7)] [fa] (T Dw) (B i5 (B y2 (B b8 (B Aq (B q1C (B Fu (B q1D (B Oj N))))))))
lemma kD:J iy (H 3071) 8 []:=Z fa iy 8 3071 3067 [] kB kC
lemma L8:E iy 3071 8:=d0 kD
lemma q1E:E kr 3067 8:=G 0x170d10e89105a7dd160 Ae
lemma R9:E 22548664341 3835 7:=G 0x180078288438c G1
lemma q1F:E tm 3835 8:=b6 ga ed  (by decide +kernel) (B R9 N)
lemma Ok:E lc 3039 8:=G 0x130178260460c40d88e71061e71f720662 q1F
lemma Ar:E ke 4095 5:=G 0x110304478c88f7d07987db35c t4
lemma kE:J gk (H 3067) 9 []:=V fc [(kr,9)] [] (T P8) (B q1E N)
lemma kF:J gk (H 3070) 9 [fa]:=V fc [(oy,9)] [fa] (T P8) (B Nu N)
lemma kG:J gk (H 3055) 9 [63,fa]:=V fc eo [63,fa] (T P8) (B Ny N)
lemma kH:J gk (H 3039) 9 [et,63,fa]:=V fc ee [et,63,fa] (T P8) (B Ok N)
lemma kI:J gk (H 3071) 9 [ev,et,63,fa]:=V fc [(318767123,5),(kk,5),(822083633,5),(mc,5),(kh,7),(kr,8),(ke,6),(nj,6)] [ev,et,63,fa] (T P8) (B Nz (B R6 (B Oa (B Aq (B Al (B (O 3071 L3 rfl) (B (O 3071 Ar rfl) (B (O 3071 R5 rfl) N))))))))
lemma kJ:J gk (H 3071) 9 [et,63,fa]:=Z ev gk 9 3071 3039 [et,63,fa] kH kI
lemma kK:J gk (H 3071) 9 [63,fa]:=Z et gk 9 3071 3055 [63,fa] kG kJ
lemma kL:J gk (H 3071) 9 [fa]:=Z 63 gk 9 3071 3070 [fa] kF kK
lemma kM:J gk (H 3071) 9 []:=Z fa gk 9 3071 3067 [] kE kL
lemma S2:E gk 3071 9:=d0 kM
lemma Gv:E 46892494891 4079 9:=G 0x13406447c544c7cd7508d13d80d96dc85d8de3e2 S2
lemma As:E gk 4079 9:=G 0x110378c7cd88f8d171b421 Gv
lemma At:E gh 4091 9:=G 0x18008c18847c568c74d71065139809e As
lemma Gw:E mj 4094 8:=G 0x114004345839a35b41c8de7e1 t1
lemma q1G:E jq 3935 7:=G 0x170064174511889e Cb
lemma Ol:E jq 3967 6:=G 0x170064274511205475789e7e0 q6
lemma G4:E ms 4095 5:=G 0x174064168244c8de R1
lemma L9:E kv 4095 5:=G ux G4
lemma G5:E jz 4095 5:=G 0x18c18847c545941c35d t0
lemma Au:E jp 3967 6:=G 0x17406417058cc7cd8918927d3417 N3
lemma Om:E mj 3967 7:=G 0x114010108344c40d38f8d889981b7dc y0
lemma Av:E uq 4095 5:=G 0x10c118c24d2d16126d3757 C5
lemma Aw:E ni 4095 5:=G 0x14c05435851c628b65871d Av
lemma G6:E lf 4095 5:=G 0x13533d5416 Aw
lemma Gx:E p4 4095 5:=G 0x104714910a44f75b G6
lemma kN:J gh (H 3963) 9 []:=V fc [(gh,10)] [] (T J1) (B (O 3963 At rfl) N)
lemma kS:J gh (H 3966) 9 [fa]:=V fc [(mj,9)] [fa] (T J1) (B (O 3966 Gw rfl) N)
lemma kV:J gh (H 3935) 9 [63,fa]:=V fc [(jq,8)] [63,fa] (T J1) (B q1G N)
lemma kW:J gh (H 3951) 9 [ev,63,fa]:=V fc em [ev,63,fa] (T J1) (B D4 N)
lemma lA:J gh (H 3967) 9 [et,ev,63,fa]:=V fc [(jq,7),(40802189350,4),(kv,6),(jz,6),(ms,6),(mc,5),(637689856,5),(jp,7),(mj,8),(p4,6)] [et,ev,63,fa] (T J1) (B Ol (B (O 3967 Cc rfl) (B (O 3967 L9 rfl) (B (O 3967 G5 rfl) (B (O 3967 G4 rfl) (B Mu (B Jb (B Au (B Om (B (O 3967 Gx rfl) N))))))))))
lemma lB:J gh (H 3967) 9 [ev,63,fa]:=Z et gh 9 3967 3951 [ev,63,fa] kW lA
lemma lC:J gh (H 3967) 9 [63,fa]:=Z ev gh 9 3967 3935 [63,fa] kV lB
lemma lD:J gh (H 3967) 9 [fa]:=Z 63 gh 9 3967 3966 [fa] kS lC
lemma lE:J gh (H 3967) 9 []:=Z fa gh 9 3967 3963 [] kN lD
lemma Gy:E gh 3967 9:=d0 lE
lemma Gz:E gh 4079 9:=G 0x168138480570d8917dd Gy
lemma On:E gk 4091 9:=G rh Gz
lemma Ax:E ox 4063 8:=G 0x108380988a8cb38f695716757 L6
lemma Ay:E nu 3839 8:=G 0x188270578e0106118da Ax
lemma Oo:E tm 4031 8:=G 0x104331839a35b41c7e1 o4
lemma Ha:E ny 4063 8:=G rj t1
lemma q1H:E p8 4095 5:=G 0x164160474501c35f322463 t0
lemma Az:E jp 4095 5:=G 0x18c77c988a74d64f71045975b G6
lemma Hb:E ml 4095 5:=G 0x18008c388438c44f69875b t4
lemma Op:E ko 4095 5:=G uw t0
lemma Hc:E 11995754496 4095 4:=G 0x13027836043da85b85c3607e1662 C8
lemma Ba:E pk 4095 4:=G 0x140d79889985b71f Hc
lemma Hd:E 14176800768 4095 3:=b6 rq []  (by decide +kernel) N
lemma n6:E ky 4095 6:=b6 ga [(ja,6),(pk,5),(14176800768,4)]  (T Lh) (B n5 (B Ba (B Hd N)))
lemma He:E og 4091 4:=G 0x11034093ca895856 t5
lemma Oq:E it 4091 4:=G 0x188384571b71d4213e3 N1
lemma Os:E pp 4091 4:=G 0x188c10e020 m4
lemma q1I:E 21810380820 4079 4:=G 0x108810a D6
lemma q1J:E 486658077 4079 6:=G 0x130160408638768a60c40d7100d83d96dc Gl
lemma Ot:E pj 4079 7:=G 0x178130360484d6d0899 y0
lemma Ou:E jk 4094 6:=G 0x13026033da11e420721 j1
lemma q1K:E gm 3583 7:=G 0x108110378c80d88f85069971b y0
lemma q1L:E ky 4063 7:=G 0x130260378468f81085c z8
lemma lF:J gc (H 3835) 8 []:=V fu ed [] (T B8) (B R9 N)
lemma lG:J gc (H 4091) 8 [fg]:=V fu [(jk,6),(ky,7),(pn,4),(og,5),(it,5),(pp,5)] [fg] (T B8) (B (O 4091 t4 rfl) (B (O 4091 n6 rfl) (B (O 4091 Cd rfl) (B He (B Oq (B Os N))))))
lemma lH:J gc (H 4091) 8 []:=Z fg gc 8 4091 3835 [] lF lG
lemma lI:J gc (H 4079) 8 [fa]:=V fu [(ip,6),(ja,6),(21810380820,5),(486658077,7),(pj,8)] [fa] (T B8) (B (O 4079 q7 rfl) (B (O 4079 n5 rfl) (B q1I (B q1J (B Ot N)))))
lemma lJ:J gc (H 4094) 8 [et,fa]:=V fu [(jk,7),(ip,7)] [et,fa] (T B8) (B Ou (B Ah N))
lemma lK:J gc (H 3583) 8 [63,et,fa]:=V fu [(gm,8)] [63,et,fa] (T B8) (B q1K N)
lemma lL:J gc (H 3071) 8 [ex,63,et,fa]:=V fu en [ex,63,et,fa] (T B8) (B i5 N)
lemma lM:J gc (H 4063) 8 [ey,ex,63,et,fa]:=V fu [(ky,8)] [ey,ex,63,et,fa] (T B8) (B q1L N)
lemma lN:J gc (H 4095) 8 [ev,ey,ex,63,et,fa]:=V fu [(ja,6),(ky,7),(jk,6),(ip,6),(jb,6)] [ev,ey,ex,63,et,fa] (T B8) (B n5 (B n6 (B t4 (B q7 (B R7 N)))))
lemma lO:J gc (H 4095) 8 [ey,ex,63,et,fa]:=Z ev gc 8 4095 4063 [ey,ex,63,et,fa] lM lN
lemma bJ:J gc (H 4095) 8 [ex,63,et,fa]:=Z ey gc 8 4095 3071 [ex,63,et,fa] lL lO
lemma bK:J gc (H 4095) 8 [63,et,fa]:=Z ex gc 8 4095 3583 [63,et,fa] lK bJ
lemma bL:J gc (H 4095) 8 [et,fa]:=Z 63 gc 8 4095 4094 [et,fa] lJ bK
lemma bM:J gc (H 4095) 8 [fa]:=Z et gc 8 4095 4079 [fa] lI bL
lemma bN:J gc (H 4095) 8 []:=Z fa gc 8 4095 4091 [] lH bM
lemma M0:E gc 4095 8:=d0 bN
lemma Bb:E tg 4095 8:=G 0x148c50e54f590 M0
lemma Hf:E 25087967255 4095 8:=G 0x10436126946557164db7e1 Bb
lemma S3:E oi 4095 8:=G 0x1312353394416 Hf
lemma Hg:E sp 4095 8:=G 0x18007828c388439231445541669875b161 Bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:J gb (H 4079) 10 []:=V fm ef [] (T w6) (B As (B Gz N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:J gb (H 4091) 10 [et]:=V fm ef [et] (T w6) (B On (B At N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:J gb (H 4094) 10 [fa,et]:=V fm [(lc,9),(mj,9)] [fa,et] (T w6) (B L4 (B Gw N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:J gb (H 2047) 10 [63,fa,et]:=V fm [(td,10)] [63,fa,et] (T w6) (B Nr N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:J gb (H 3967) 10 [eu,63,fa,et]:=V fm [(gh,10)] [eu,63,fa,et] (T w6) (B Gy N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:J gb (H 3839) 10 [ew,eu,63,fa,et]:=V fm [(nu,9)] [ew,eu,63,fa,et] (T w6) (B Ay N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:J gb (H 4031) 10 [fg,ew,eu,63,fa,et]:=V fm [(tm,9)] [fg,ew,eu,63,fa,et] (T w6) (B Oo N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:J gb (H 4063) 10 [fk,fg,ew,eu,63,fa,et]:=V fm [(ny,9)] [fk,fg,ew,eu,63,fa,et] (T w6) (B Ha N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:J gb (H 3071) 10 [ev,fk,fg,ew,eu,63,fa,et]:=V fm dy [ev,fk,fg,ew,eu,63,fa,et] (T w6) (B S2 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mA:J gb (H 4095) 10 [ey,ev,fk,fg,ew,eu,63,fa,et]:=V fm [(kv,6),(nj,6),(ke,6),(p3,8),(kr,8),(p8,6),(jp,6),(ms,6),(iq,8),(pb,6),(p4,6),(ml,6),(ko,6),(oi,9),(sp,9)] [ey,ev,fk,fg,ew,eu,63,fa,et] (T w6) (B L9 (B R5 (B Ar (B Z9 (B L3 (B q1H (B Az (B G4 (B G3 (B Ft (B Gx (B Hb (B Op (B S3 (B Hg N)))))))))))))))
lemma bO:J gb (H 4095) 10 [ev,fk,fg,ew,eu,63,fa,et]:=Z ey gb 10 4095 3071 [ev,fk,fg,ew,eu,63,fa,et] lZ mA
lemma bP:J gb (H 4095) 10 [fk,fg,ew,eu,63,fa,et]:=Z ev gb 10 4095 4063 [fk,fg,ew,eu,63,fa,et] lW bO
lemma bQ:J gb (H 4095) 10 [fg,ew,eu,63,fa,et]:=Z fk gb 10 4095 4031 [fg,ew,eu,63,fa,et] lV bP
lemma bR:J gb (H 4095) 10 [ew,eu,63,fa,et]:=Z fg gb 10 4095 3839 [ew,eu,63,fa,et] lU bQ
lemma bS:J gb (H 4095) 10 [eu,63,fa,et]:=Z ew gb 10 4095 3967 [eu,63,fa,et] lT bR
lemma bT:J gb (H 4095) 10 [63,fa,et]:=Z eu gb 10 4095 2047 [63,fa,et] lS bS
lemma bU:J gb (H 4095) 10 [fa,et]:=Z 63 gb 10 4095 4094 [fa,et] lR bT
lemma bV:J gb (H 4095) 10 [et]:=Z fa gb 10 4095 4091 [et] lQ bU
lemma bW:J gb (H 4095) 10 []:=Z et gb 10 4095 4079 [] lP bV
lemma Ov:E gb 4095 10:=d0 bW
lemma S4:E jt 4095 5:=b6 rq []  (T Lg) N
lemma M1:E kc 4095 5:=G rr S4
lemma Bc:E oz 4095 5:=G 0x144e3508da85b7dc760662 n5
lemma Hh:E mn 4095 5:=G 0x15d675c8e2 M1
lemma Ow:E 61083975680 4095 6:=G 0x174d8ce5d07138946df8605623e3 N6
lemma q1M:E 62292467712 4095 6:=G 0x13ce554860 N6
lemma mB:J jy (H 3583) 8 []:=V fu [(rv,6),(jt,6),(kc,6),(kn,7)] [] (T Dx) (B (O 3583 Fg rfl) (B (O 3583 S4 rfl) (B (O 3583 M1 rfl) (B Iy N))))
lemma mC:J jy (H 4063) 8 [ex]:=V fu [(kc,6),(jp,6),(oz,6),(kn,7)] [ex] (T Dx) (B (O 4063 M1 rfl) (B (O 4063 Az rfl) (B (O 4063 Bc rfl) (B Np N))))
lemma mD:J jy (H 4095) 8 [ev,ex]:=V fu [(rv,6),(jt,6),(lp,7),(rs,7),(mn,6),(kc,6),(jp,6),(oz,6),(61083975680,7),(62292467712,7)] [ev,ex] (T Dx) (B Fg (B S4 (B L0 (B Fh (B Hh (B M1 (B Az (B Bc (B Ow (B q1M N))))))))))
lemma mE:J jy (H 4095) 8 [ex]:=Z ev jy 8 4095 4063 [ex] mC mD
lemma mF:J jy (H 4095) 8 []:=Z ex jy 8 4095 3583 [] mB mE
lemma Hi:E jy 4095 8:=d0 mF
lemma Hj:E nd 4095 5:=G tz q7
lemma Bd:E nn 3071 6:=G 0x110140d593 N3
lemma Ox:E ke 4031 6:=G 0x110204379889a7db31e420361 j1
lemma Oy:E ln 4031 7:=b6 gi [(nd,7)]  (T Dv) (B Ni N)
lemma q1N:E 36507361314 4095 3:=G 0x18ce7d0454356160062 v7
lemma q1O:E 200753 4095 3:=G 0x130e010454156020122 v7
lemma q1P:E nn 4095 5:=G 0x110140d593 C5
lemma G7:E p9 4095 6:=G 0x118c1ce28f25065a71b49e4e05a1562 n6
lemma M2:E ry 4095 6:=G 0x13123533d5416 G7
lemma Oz:E 52626395185 4095 6:=G 0x178630700948a88c40d10f5908d845915b5dc M2
lemma S5:E 688036416 4095 3:=b6 rq []  (by decide +kernel) N
lemma Pa:E 52626395136 4095 3:=G 0x130640944b78c88f8d149859b5dd S5
lemma q1Q:E 54774411264 4095 4:=b6 gi [(52626395136,4)]  (by decide +kernel) (B Pa N)
lemma mG:J gz (H 3071) 8 []:=V fh [(nd,6),(jz,6),(nn,7)] [] (T Q4) (B (O 3071 Hj rfl) (B (O 3071 G5 rfl) (B Bd N)))
lemma mH:J gz (H 4031) 8 [ey]:=V fh [(ke,7),(ln,8)] [ey] (T Q4) (B Ox (B Oy N))
lemma mI:J gz (H 3967) 8 [fk,ey]:=V fh [(mf,7),(kb,7)] [fk,ey] (T Q4) (B N3 (B Fj N))
lemma mJ:J gz (H 4095) 8 [ew,fk,ey]:=V fh [(mf,6),(kb,6),(36507361314,4),(143395,4),(200753,4),(nn,6),(nd,6),(jz,6),(52626395185,7),(ss,7),(54774411264,5)] [ew,fk,ey] (T Q4) (B C5 (B Fl (B q1N (B Uq (B q1O (B q1P (B Hj (B G5 (B Oz (B Ff (B q1Q N)))))))))))
lemma mK:J gz (H 4095) 8 [fk,ey]:=Z ew gz 8 4095 3967 [fk,ey] mI mJ
lemma mL:J gz (H 4095) 8 [ey]:=Z fk gz 8 4095 4031 [ey] mH mK
lemma mM:J gz (H 4095) 8 []:=Z ey gz 8 4095 3071 [] mG mL
lemma Be:E gz 4095 8:=d0 mM
lemma S6:E sk 4095 8:=G 0x18008818c484550c58d5d05516927137566d739e6df5623e3 Be
lemma Bf:E km 4095 8:=G 0x12ce8cf5d02948951da7db4dc35d260 S6
lemma Pb:E lw 3071 4:=G 0x12612a2 b8
lemma Bg:E 469878556 3071 6:=b6 oq [(lw,5)]  (by decide +kernel) (B Pb N)
lemma Pc:E 12779568 3071 4:=G 0x144f5db59c161122 b8
lemma q1R:E 20724843712 3071 6:=G 0x11821c32847887c988a60e64f71049a4db59c Bg
lemma q1S:E 460062747 3071 7:=G 0x148c4cd54f590 y0
lemma Pd:E 233016 2045 7:=G 0x14004423c428c2ce2503de1600e2 R9
lemma q1T:E 104025 4029 7:=G 0x100518b311 Pd
lemma q1U:E ju 4030 7:=G 0x118a08e0cf0107a2 T8
lemma q1V:E tk 3999 7:=G 0x11020c478c88e8508603e2 G1
lemma q1W:E 86037 4031 4:=G 0x110231e4203a2 i6
lemma z9:E tp 4031 6:=b6 0x7ffffff [(mz,5),(86037,5)]  (by decide +kernel) (B i6 (B q1W N))
lemma Hk:E 845 4031 4:=G 0x10c20c419e260222 i6
lemma Pe:E 1625 4031 4:=G 0x10c219e2602a2 i6
lemma Pf:E ju 4031 6:=G 0x119821a25b j1
lemma mN:J ik (H 4029) 9 []:=V lg [(104025,8)] [] (T P9) (B q1T N)
lemma mO:J ik (H 4030) 9 [4032]:=V lg [(ju,8)] [4032] (T P9) (B q1U N)
lemma mP:J ik (H 4027) 9 [63,4032]:=V lg ed [63,4032] (T P9) (B G1 N)
lemma mQ:J ik (H 3999) 9 [fa,63,4032]:=V lg [(tk,8)] [fa,63,4032] (T P9) (B q1V N)
lemma mR:J ik (H 4031) 9 [ev,fa,63,4032]:=V lg [(tp,7),(mz,5),(oe,5),(pv,5),(uc,5),(845,5),(1625,5),(ju,7)] [ev,fa,63,4032] (T P9) (B z9 (B i6 (B Ja (B H1 (B Of (B Hk (B Pe (B Pf N))))))))
lemma mS:J ik (H 4031) 9 [fa,63,4032]:=Z ev ik 9 4031 3999 [fa,63,4032] mQ mR
lemma mT:J ik (H 4031) 9 [63,4032]:=Z fa ik 9 4031 4027 [63,4032] mP mS
lemma mU:J ik (H 4031) 9 [4032]:=Z 63 ik 9 4031 4030 [4032] mO mT
lemma mV:J ik (H 4031) 9 []:=Z 4032 ik 9 4031 4029 [] mN mU
lemma Bh:E ik 4031 9:=d0 mV
lemma Hl:E ik 3071 9:=G 0x14003823c330428689e Bh
lemma q1X:E 31146116957 3071 9:=G 0x148c50e54f590 Hl
lemma q1Y:E 425984025 4031 6:=G 0x10c210349855a59b49e5a0721 j1
lemma q1Z:E 971477049 4031 8:=b6 fh [(jk,7),(425984025,7)]  (T Li) (B No (B q1Y N))
lemma Pg:E iu 4093 8:=G rl q1Z
lemma q20:E 971477049 3071 8:=b6 fh [(nn,7),(kh,7)]  (T Li) (B Bd (B Al N))
lemma q21:E iu 4087 8:=G rl q20
lemma q22:E ni 3055 6:=G 0x128758d54f4d071f6e1662 Ad
lemma q23:E 14683704 4095 5:=G 0x12822c32451085a05e1563 v6
lemma S7:E rz 4095 4:=G 0x104210365a71b4e05a1562 C8
lemma q24:E 408946176 3071 4:=G 0x154f5902612a2 b8
lemma q25:E ut 3071 6:=b6 ga [(ni,6),(rz,5)]  (by decide +kernel) (B (O 3071 Aw rfl) (B (O 3071 S7 rfl) N))
lemma mW:J iu (H 3069) 8 []:=V fh [(iu,9)] [] (T X7) (B (O 3069 Pg rfl) N)
lemma mX:J iu (H 3063) 8 [4032]:=V fh [(iu,9)] [4032] (T X7) (B (O 3063 q21 rfl) N)
lemma mY:J iu (H 3055) 8 [ez,4032]:=V fh [(ni,7)] [ez,4032] (T X7) (B q22 N)
lemma mZ:J iu (H 3071) 8 [et,ez,4032]:=V fh [(14683704,6),(rz,5),(408946176,5),(ut,7)] [et,ez,4032] (T X7) (B (O 3071 q23 rfl) (B (O 3071 S7 rfl) (B q24 (B q25 N))))
lemma nA:J iu (H 3071) 8 [ez,4032]:=Z et iu 8 3071 3055 [ez,4032] mY mZ
lemma nB:J iu (H 3071) 8 [4032]:=Z ez iu 8 3071 3063 [4032] mX nA
lemma nC:J iu (H 3071) 8 []:=Z 4032 iu 8 3071 3069 [] mW nB
lemma q26:E iu 3071 8:=d0 nC
lemma Ph:E kk 4091 4:=G 0x1400705452716757 A4
lemma Pi:E 51539804208 4091 4:=G 0x188c10e8de160462 m4
lemma G8:E 10383399 4095 6:=G 0x138c44f35051849a5db4dc09e020161062 n6
lemma q27:E 44711448617 4095 6:=G 0x18400c13c26c578c84d78e6118d26d3614757 G8
lemma q28:E kh 4094 6:=G 0x130e60f01045a75b15c020161122 i5
lemma q29:E tc 4063 4:=G 0x14483ca8da85c1600e2 D6
lemma q2a:E it 4063 4:=G 0x13c340571d8a3 N1
lemma q2b:E og 4063 4:=G 0x10cc3ce85011e860 m4
lemma q2c:E 9663713289 4063 4:=G 0x18400c23c4860322 i6
lemma q2d:E oy 4095 6:=G 0x178c78e60f0108d845a75b15c89e020161122 n6
lemma Pj:E mr 4095 5:=G 0x17868498cb Av
lemma Pk:E kh 4095 5:=G ui n5
lemma nD:J fy (H 4091) 8 []:=V fc [(it,5),(og,5),(pp,5),(jk,6),(kk,5),(51539804208,5),(44711448617,7)] [] (T w5) (B Oq (B He (B Os (B (O 4091 t4 rfl) (B Ph (B Pi (B (O 4091 q27 rfl) N)))))))
lemma nE:J fy (H 4094) 8 [fa]:=V fc [(jk,7),(kh,7)] [fa] (T w5) (B Ou (B q28 N))
lemma nF:J fy (H 4063) 8 [63,fa]:=V fc [(jb,6),(tc,5),(it,5),(og,5),(9663713289,5),(ku,5),(oy,7)] [63,fa] (T w5) (B (O 4063 R7 rfl) (B q29 (B q2a (B q2b (B q2c (B N1 (B (O 4063 q2d rfl) N)))))))
lemma nG:J fy (H 4079) 8 [ev,63,fa]:=V fc [(mr,6),(kh,6),(pj,8)] [ev,63,fa] (T w5) (B (O 4079 Pj rfl) (B (O 4079 Pk rfl) (B Ot N)))
lemma nH:J fy (H 4095) 8 [et,ev,63,fa]:=V fc [(jk,6),(jb,6),(pk,5),(mr,6),(kh,6)] [et,ev,63,fa] (T w5) (B t4 (B R7 (B Ba (B Pj (B Pk N)))))
lemma nI:J fy (H 4095) 8 [ev,63,fa]:=Z et fy 8 4095 4079 [ev,63,fa] nG nH
lemma nJ:J fy (H 4095) 8 [63,fa]:=Z ev fy 8 4095 4063 [63,fa] nF nI
lemma nK:J fy (H 4095) 8 [fa]:=Z 63 fy 8 4095 4094 [fa] nE nJ
lemma nL:J fy (H 4095) 8 []:=Z fa fy 8 4095 4091 [] nD nK
lemma Bi:E fy 4095 8:=d0 nL
lemma Bj:E rt 4095 8:=G tx Bi
lemma Hm:E 973319866 4095 8:=G 0x13403c34444051c62ca04c65875c Bj
lemma Bk:E 41449687424 4095 6:=G 0x120c68e50f8101d865a4db7dc2de7605e18e2 n6
lemma Pl:E 54526160000 4095 6:=G 0x12872c828b4134543578998da7dd71f7208a3 Bk
lemma Hn:E 460064475 4095 8:=G 0x104210318c1ce28f25065a71b49e4e05a1562 M0
lemma Pm:E 698781696 4095 3:=G 0x14865c954b44f75b S5
lemma q2e:E 44722028544 4095 4:=G 0x148c5cd54f7988d985b75f Hc
lemma q2f:E 53435633664 4095 3:=G 0x178c8ce88f79845a41b760721 Hd
lemma q2g:E kn 4095 5:=G 0x14484093ca8d48958565e0 D5
lemma S8:E 62174760960 4095 7:=b6 fc [(61083975680,7),(pk,5),(698781696,4),(44722028544,5),(53435633664,4),(kn,6)]  (by decide +kernel) (B Ow (B Ba (B Pm (B q2e (B q2f (B q2g N))))))
lemma Ho:E ul 4095 7:=G tx S8
lemma q2h:E sy 3551 10:=G 0x10471490cb44f7d38d585775b Nc
lemma q2i:E sy 3567 10:=G 0x10c13c734944b6d365575785f Fy
lemma Pn:E 45801974442 3579 10:=G 0x13406416421c47c53d26d30d425685745e75f7602e2 Ge
lemma q2j:E 45801974442 3582 10:=G 0x11c12c324544f7d38d585775b Gf
lemma Po:E pg 3583 8:=G rr R4
lemma q2k:E 61218226233 3583 8:=G 0x10c2554860 L5
lemma q2l:E ub 3583 8:=G 0x10c255419e2602a22e3 L5
lemma Pp:E 11274987 3583 8:=G 0x10c20445544d619e2601e22e3 L5
lemma Pq:E ks 3583 8:=G 0x12ca4cd54f5d075c8e2 R4
lemma Pr:E gv 3583 9:=G 0x14484093ca38b8d4895856817 C7
lemma S9:E ju 4095 5:=G 0x119821a25b q7
lemma Ps:E ll 3807 10:=G 0x168780950a08b70d88f5901117538d55d61576df8e20e3 Iz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:E 59992965175 3831 11:=b6 fb eg  (by decide +kernel) (B Ai N)
lemma Pu:E 66537652285 3823 11:=G 0x10c16126d369471675755985f Pt
lemma T0:E my 4095 5:=G 0x168e64f71035b7e1 n5
lemma q2m:E 21474918420 4091 4:=G 0x140088239e i6
lemma q2n:E 55834787892 3835 7:=G 0x114044c8de R9
lemma q2o:E 906190902 4091 7:=G 0x168338404e64f35005a71b35c160761462 z8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:E gh 3835 10:=b6 fc [(my,6),(iq,9),(21474918420,5),(ms,6),(kv,6),(55834787892,8),(906190902,8)]  (T J1) (B (O 3835 T0 rfl) (B U3 (B (O 3835 q2m rfl) (B (O 3835 G4 rfl) (B (O 3835 L9 rfl) (B q2n (B (O 3835 q2o rfl) N)))))))
lemma M3:E ir 4095 5:=G 0x13943d5416 D5
lemma q2p:E tn 4095 6:=G 0x170088128240568c80d20e2116527d31d4817 G8
lemma Hp:E lz 3839 4:=G 0x189a85b81c y2
lemma Pw:E kd 3839 4:=G 0x13533944178a3 D3
lemma T1:E iy 3839 7:=b6 ga [(my,6),(ja,6),(lz,5),(kd,5)]  (T Dw) (B (O 3839 T0 rfl) (B (O 3839 n5 rfl) (B Hp (B Pw N))))
lemma Px:E 503441280 4095 6:=G 0x13403c13824051cc24d20e2916526d3694717 G8
lemma Bl:E ix 3839 8:=b6 fh [(ir,6),(tn,7),(iy,8),(503441280,7)]  (T Dy) (B (O 3839 M3 rfl) (B (O 3839 q2p rfl) (B T1 (B (O 3839 Px rfl) N))))
lemma Hq:E lx 4093 8:=G rk Bl
lemma Bm:E uo 3967 8:=G rd t1
lemma Py:E ox 3839 8:=G 0x138144340508740910b80d8cf89169975b71d Bm
lemma q2q:E kk 4094 4:=G 0x144340575b71d421123 N1
lemma q2r:E p7 4094 4:=G 0x12c324575b T9
lemma q2s:E 249660 4094 6:=G 0x11404422c444638838a0cc3ce2502de2603e2 z9
lemma Pz:E lj 4094 8:=b6 fu [(kk,5),(p7,5),(249660,7)]  (T Lj) (B q2q (B q2r (B q2s N)))
lemma Hr:E lj 4093 8:=G 0x12022c328424544f75b Pz
lemma Qa:E ra 4095 5:=G 0x110318c28f25071b t4
lemma q2t:E 486541149 3071 6:=b6 oq [(ra,6)]  (by decide +kernel) (B (O 3071 Qa rfl) N)
lemma Hs:E 64424513340 3839 6:=G 0x11401022c62888d889a85b81c q2t
lemma Bn:E ko 3839 6:=G 0x18008828c389811a15b11e720761 j1
lemma q2u:E th 4095 6:=b6 gi [(ir,6),(ja,6)]  (T Lk) (B M3 (B n5 N))
lemma Qb:E 47982840620 4095 6:=G 0x12ca08e0cf15075c8e2 q2u
lemma Ht:E 65431146300 3839 8:=b6 fc [(64424513340,7),(ko,7),(47982840620,7)]  (by decide +kernel) (B Hs (B Bn (B (O 3839 Qb rfl) N)))
lemma Qc:E nm 4031 6:=G 0x104331839a35b7e1 j1
lemma nM:J oa (H 4031) 8 []:=V fc [(il,8),(nm,7)] [] (T Ll) (B (O 4031 C6 rfl) (B Qc N))
lemma nN:J oa (H 4095) 8 [fk]:=V fc [(il,8),(mf,6),(nm,6),(kv,6),(10383399,7)] [fk] (T Ll) (B C6 (B C5 (B R1 (B L9 (B G8 N)))))
lemma nO:J oa (H 4095) 8 []:=Z fk oa 8 4095 4031 [] nM nN
lemma Hu:E oa 4095 8:=d0 nO
lemma Bo:E 49073359725 4095 8:=G 0x10c118c24d20e2d16126d369475785f Hu
lemma q2v:E ti 4095 6:=G 0x108c68f8100d885c11e n6
lemma Hv:E 30534649628 4095 7:=b6 0x3fffffffffffff [(ir,6),(ti,7)]  (by decide +kernel) (B M3 (B q2v N))
lemma q2w:E 1023414141 4095 7:=G 0x120268320428870918e60f0102da75b15c1607612e2 Hv
lemma Qd:E oj 3839 6:=G 0x180078288420668c60e710 z9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:E 66521665405 3839 10:=b6 fm [(nu,9),(49073359725,9),(64424513340,7),(ju,6),(1023414141,8),(65431146300,9),(oj,7)]  (by decide +kernel) (B Ay (B (O 3839 Bo rfl) (B Hs (B (O 3839 S9 rfl) (B (O 3839 q2w rfl) (B Ht (B Qd N)))))))
lemma q2x:E 10750569 4093 6:=G 0x15c02c219455e2600e3 q6
lemma Qe:E 47256177408 4095 5:=G 0x15025435c5 v6
lemma Qf:E lq 3837 9:=b6 fu [(sw,6),(ju,6),(mv,7),(10750569,7),(47256177408,6)]  (by decide +kernel) (B (O 3837 v6 rfl) (B (O 3837 S9 rfl) (B (O 3837 q6 rfl) (B (O 3837 q2x rfl) (B (O 3837 Qe rfl) N)))))
lemma Qg:E gv 3837 9:=G 0x15c05025435852c628b4523943d54178de8a3 Qf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2y:E sj 3837 10:=b6 fb dx  (T Dz) (B Qg N)
lemma Qh:E gr 3837 10:=G iz q2y
lemma Qi:E ix 4093 8:=G uz Bl
lemma q2z:E 63250345600 4093 8:=G 0x18c72c874944a7cd8ce64f7d089945a71b7dc85f760 Bl
lemma nP:J lk (H 4093) 9 []:=V fb [(ix,9),(63250345600,9)] [] (T Ea) (B Qi (B q2z N))
lemma nQ:J lk (H 4095) 9 [4032]:=V fb [(oz,6),(lf,6),(iq,8),(ir,6),(ja,6)] [4032] (T Ea) (B Bc (B G6 (B G3 (B M3 (B n5 N)))))
lemma nR:J lk (H 4095) 9 []:=Z 4032 lk 9 4095 4093 [] nP nQ
lemma q2A:E lk 4095 9:=d0 nR
lemma Hx:E su 4095 9:=G me q2A
lemma Qj:E 62415 4093 6:=G 0x12400c23c42060c838a1cc04e3500de2601e2 z9
lemma Hy:E ul 4093 8:=b6 fc [(ld,7)]  (by decide +kernel) (B Ag N)
lemma Qk:E ud 4093 8:=G 0x120638c512698 Hy
lemma Ql:E 1022365500 4093 8:=G 0x12062ca08c0cf1501115125d669875c Hy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2B:E 1022611260 4093 10:=b6 fm [(14913080,9),(ud,9),(lj,9),(1022365500,9)]  (by decide +kernel) (B L6 (B Qk (B Hr (B Ql N))))
lemma Hz:E oj 4031 6:=G 0x160c68e710 z9
lemma q2C:E nj 4031 6:=G 0x104210365a71b31e360421 j1
lemma Qm:E lc 4031 8:=G sg t1
lemma Qn:E 20719862995 4031 6:=G 0x10421c860c64e7107e0 z9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:E oh 4031 10:=b6 oo [(tm,9),(tp,7),(oj,7),(nm,7),(nj,7),(ke,7),(lc,9),(20719862995,7)]  (by decide +kernel) (B Oo (B z9 (B Hz (B Qc (B q2C (B Ox (B Qm (B Qn N))))))))
lemma q2D:E 56922430837 3839 10:=G 0x18008c17828842062c750c5cd48e59049845951a59c15f Qo
lemma T2:E lu 4095 7:=G 0x12405410c28451d25547d72de860 C6
lemma M4:E un 4095 7:=G 0x14413c33452c75d375f6e1663 T2
lemma q2E:E ru 4079 7:=G 0x13024836043ce54f6d045a5db75c3604e1662 z8
lemma Ia:E tq 3967 4:=G 0x159771d8a3 X
lemma Qp:E lp 3967 7:=b6 oq [(nh,5),(oc,5),(tq,5),(jp,7)]  (by decide +kernel) (B U1 (B X (B Ia (B Au N))))
lemma q2F:E rs 4079 7:=G 0x174d5d07136df5623e3 Qp
lemma q2G:E ry 4091 7:=G 0x11826033041ce64f35029a71b35c260361662 z8
lemma Qq:E ru 4095 6:=G 0x13ce44f35049855a5db4dc49e5e0761662 n6
lemma q2H:E 13048896 4095 3:=G 0x130640944b28f49859b5dd S5
lemma q2I:E 822287424 4095 3:=G 0x130640944b28f71b S5
lemma q2J:E 596379840 4095 3:=G 0x118c1ce2cf65a75b49e4e05e1 Hd
lemma Qr:E 596520960 4095 4:=G 0x144f75b49e4df5e1 Hc
lemma Ib:E ld 4095 5:=G 0x13c14444055595dc59d25f2e22a3 t0
lemma nS:J iv (H 4093) 9 []:=V fb [(un,8),(ul,9)] [] (T Q0) (B (O 4093 M4 rfl) (B Hy N))
lemma nT:J iv (H 4079) 9 [4032]:=V fb [(ru,8),(rs,8)] [4032] (T Q0) (B q2E (B q2F N))
lemma nU:J iv (H 4087) 9 [et,4032]:=V fb [(p1,9),(p9,8)] [et,4032] (T Q0) (B (O 4087 Gu rfl) (B Od N))
lemma nV:J iv (H 4091) 9 [ez,et,4032]:=V fb [(un,8),(ry,8)] [ez,et,4032] (T Q0) (B (O 4091 M4 rfl) (B q2G N))
lemma nW:J iv (H 4095) 9 [fa,ez,et,4032]:=V fb [(p1,9),(ru,7),(13048896,4),(822287424,4),(596379840,4),(698781696,4),(596520960,5),(ld,6),(p9,7),(ry,7),(ul,8)] [fa,ez,et,4032] (T Q0) (B Gu (B Qq (B q2H (B q2I (B q2J (B Pm (B Qr (B Ib (B G7 (B M2 (B Ho N)))))))))))
lemma nX:J iv (H 4095) 9 [ez,et,4032]:=Z fa iv 9 4095 4091 [ez,et,4032] nV nW
lemma nY:J iv (H 4095) 9 [et,4032]:=Z ez iv 9 4095 4087 [et,4032] nU nX
lemma nZ:J iv (H 4095) 9 [4032]:=Z et iv 9 4095 4079 [4032] nT nY
lemma oA:J iv (H 4095) 9 []:=Z 4032 iv 9 4095 4093 [] nS nZ
lemma Qs:E iv 4095 9:=d0 oA
lemma Bp:E 1056698240 4095 9:=G 0x120638c512698 Qs
lemma Ic:E 869219571 4095 9:=G 0x130718800948a60b30e04f4d065149411571761a15b Bp
lemma Id:E 822287473 4095 6:=G 0x118c18e60f0102d845a75b15c29e020161122 n6
lemma q2K:E 57797729653 4031 9:=b6 oo [(sp,9),(oj,7),(tp,7),(822287473,7)]  (by decide +kernel) (B (O 4031 Hg rfl) (B Hz (B z9 (B (O 4031 Id rfl) N))))
lemma q2L:E oh 3839 9:=G 0x18007828847c52061cb68c60e71065135d063 q2K
lemma Qt:E 520222687 4093 9:=G 0x160118230468738a70d0de6df2603e2 q2L
lemma q2M:E 528222175 4093 9:=G rg Qt
lemma Qu:E 255590415 4079 6:=G 0x16c00c25446860c850a64c04e4d061e6e04a2 z9
lemma q2N:E 249660 4093 6:=G 0x14004413823c31121533943d52982d921a25b Qu
lemma q2O:E 25087968727 3839 9:=G 0x160118278348468780950a48c70d50e88f5907db4dc Qt
lemma q2P:E 6555225 4029 7:=G 0x1580543484286 N4
lemma q2Q:E se 4031 6:=G 0x104210365a71b49e4e05a1 j1
lemma q2R:E 715 4031 4:=G 0x104b24d0d119901d Cf
lemma Qv:E ra 4031 6:=G 0x128818a10e0cf0107206e1622 A6
lemma q2S:E 2884299 4029 7:=G 0x14c05434841c61ca0524d6 N4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2T:E 460064475 4029 10:=b6 fu [(6555225,8),(p9,7),(se,7),(715,5),(ra,7),(2884299,8)]  (by decide +kernel) (B q2P (B (O 4029 G7 rfl) (B (O 4029 q2Q rfl) (B (O 4029 q2R rfl) (B (O 4029 Qv rfl) (B q2S N))))))
lemma T3:E gc 4027 10:=G 0x10811033063874093ca79281389585669971b q2T
lemma Qw:E tg 3838 10:=G 0x148260378448c50e68f81055a85c5a0 T3
lemma q2U:E 511180830 4087 6:=G 0x16835046886c954a04e64f4d051a71b59c Bg
lemma M5:E jr 3839 7:=G 0x14cd50e54f5d075c8e2 T1
lemma Bq:E kx 3839 7:=G tw T1
lemma Br:E nv 3839 6:=G 0x15805025c511289e q6
lemma Ie:E 55848206336 3839 4:=G 0x180d88f8d151959b5dd H0
lemma Qx:E fp 2047 9:=b6 fc [(lr,9)]  (T l7) (B Gg N)
lemma q2V:E ow 3575 8:=G ue R3
lemma q2W:E kc 3959 7:=G 0x17cd88f85071b4df5a1562 G0
lemma Bs:E mo 4095 5:=G 0x15540590da15d860 x9
lemma q2X:E 25776095256 4087 4:=G 0x10c810a55a59c860 D6
lemma q2Y:E pl 4087 4:=G 0x16d355485771f5a08a3 D3
lemma oB:J fp (H 2039) 9 []:=V fc ds [] (T l7) (B (O 2039 Qx rfl) N)
lemma oC:J fp (H 3575) 9 [eu]:=V fc [(ow,9)] [eu] (T l7) (B q2V N)
lemma oE:J fp (H 3959) 9 [ex,eu]:=V fc [(kc,8)] [ex,eu] (T l7) (B q2W N)
lemma oF:J fp (H 3063) 9 [ew,ex,eu]:=V fc [(kc,8)] [ew,ex,eu] (T l7) (B Oe N)
lemma oG:J fp (H 4087) 9 [ey,ew,ex,eu]:=V fc [(jx,5),(mo,6),(sc,5),(pi,5),(25776095256,5),(pl,5)] [ey,ew,ex,eu] (T l7) (B Mq (B (O 4087 Bs rfl) (B Oc (B Ua (B q2X (B q2Y N))))))
lemma oH:J fp (H 4087) 9 [ew,ex,eu]:=Z ey fp 9 4087 3063 [ew,ex,eu] oF oG
lemma oI:J fp (H 4087) 9 [ex,eu]:=Z ew fp 9 4087 3959 [ex,eu] oE oH
lemma oJ:J fp (H 4087) 9 [eu]:=Z ex fp 9 4087 3575 [eu] oC oI
lemma oK:J fp (H 4087) 9 []:=Z eu fp 9 4087 2039 [] oB oJ
lemma Bt:E fp 4087 9:=d0 oK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oL:J fo (H 3831) 10 []:=V fe [(lv,6),(511180830,7),(jr,8),(kx,8),(nv,7),(55848206336,5)] [] (T m9) (B (O 3831 x9 rfl) (B (O 3831 q2U rfl) (B (O 3831 M5 rfl) (B (O 3831 Bq rfl) (B (O 3831 Br rfl) (B (O 3831 Ie rfl) N))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM:J fo (H 4087) 10 [fg]:=V fe ds [fg] (T m9) (B Bt N)
lemma oN:J fo (H 4087) 10 []:=Z fg fo 10 4087 3831 [] oL oM
lemma Qy:E fo 4087 10:=d0 oN
lemma Qz:E fo 4079 10:=G 0x10c16d369465571675785f Qy
lemma T4:E jr 4063 8:=G 0x15d675c8e2 G2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:E fo 2047 10:=b6 fe [(lr,9)]  (T m9) (B Gg N)
lemma Rb:E mn 3567 7:=G 0x184d8cf7d05595db4dc5df761562 G0
lemma Rc:E mn 3551 7:=G 0x16cd64f7505594db5dc85f8e2 G0
lemma Rd:E ow 3583 7:=G ue Oy
lemma q2Z:E 29451091968 4015 7:=b6 gi []  (by decide +kernel) N
lemma q30:E mw 3582 7:=G 0x10526557d60d885c11e q2Z
lemma If:E lr 4094 7:=G 0x10546557d70da85d160 M5
lemma q31:E 60129542200 3583 4:=G 0x188384988a8d5156 t5
lemma q32:E pi 3583 4:=G 0x18408847c55524d7 A4
lemma q33:E 45108166656 3583 4:=G 0x18408c47c55525d64d7 A4
lemma Re:E 27917393946 4095 4:=G 0x10c20433da35b41c8607e1 C8
lemma Ig:E 28353495066 4095 4:=G uy C8
lemma M6:E ma 4095 6:=b6 gi [(jt,6),(sd,5),(27917393946,5),(28353495066,5)]  (by decide +kernel) (B S4 (B An (B Re (B Ig N))))
lemma Bu:E mw 4095 6:=G rr M6
lemma oO:J fp (H 3567) 9 []:=V fc ea [] (T l7) (B Rb N)
lemma oP:J fp (H 3575) 9 [et]:=V fc ds [et] (T l7) (B (O 3575 Bt rfl) N)
lemma oR:J fp (H 3551) 9 [ez,et]:=V fc ea [ez,et] (T l7) (B Rc N)
lemma oS:J fp (H 3582) 9 [ev,ez,et]:=V fc [(ow,8),(61083746360,8),(mw,8),(lr,8),(60129542200,5)] [ev,ez,et] (T l7) (B (O 3582 Rd rfl) (B (O 3582 Fr rfl) (B q30 (B (O 3582 If rfl) (B (O 3582 q31 rfl) N)))))
lemma oT:J fp (H 3583) 9 [63,ev,ez,et]:=V fc [(61083746360,8),(ow,8),(jx,5),(ku,5),(pl,5),(pi,5),(45108166656,5),(mw,7),(mo,6)] [63,ev,ez,et] (T l7) (B Fr (B Rd (B Fp (B Aa (B Mo (B q32 (B q33 (B (O 3583 Bu rfl) (B (O 3583 Bs rfl) N)))))))))
lemma oU:J fp (H 3583) 9 [ev,ez,et]:=Z 63 fp 9 3583 3582 [ev,ez,et] oS oT
lemma oV:J fp (H 3583) 9 [ez,et]:=Z ev fp 9 3583 3551 [ez,et] oR oU
lemma oW:J fp (H 3583) 9 [et]:=Z ez fp 9 3583 3575 [et] oP oV
lemma oX:J fp (H 3583) 9 []:=Z et fp 9 3583 3567 [] oO oW
lemma Rf:E fp 3583 9:=d0 oX
lemma Rg:E fp 3967 9:=G 0x10c16d365571675785f Rf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q34:E fo 3967 10:=b6 fe ds  (T m9) (B Rg N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:E fo 3583 10:=b6 fe ds  (T m9) (B Rf N)
lemma q35:E 23991509014 3071 7:=G 0x104368e64f71035b7e1 z8
lemma q36:E 32715694110 3071 9:=b6 fc [(iy,9),(ma,7),(ti,8),(23991509014,8)]  (by decide +kernel) (B L8 (B (O 3071 M6 rfl) (B z8 (B q35 N))))
lemma Ri:E tf 3071 9:=G tw q36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q37:E fo 3071 10:=b6 fe [(tf,10)]  (T m9) (B Ri N)
lemma Rj:E 47994552320 4095 6:=G 0x138c50e68f81069855a85c45e5e07618e2 n6
lemma Rk:E kp 3839 6:=G 0x15c05025854523944178de8a3 q6
lemma Rl:E ml 3839 6:=G 0x17406827054523944178de8a3 q6
lemma q38:E 749912064 4095 3:=G 0x15065c954b38c44f69875b S5
lemma q39:E sk 3835 9:=b6 fh [(21480161280,4),(47994552320,7),(kp,7),(ml,7),(749912064,4),(ja,6)]  (by decide +kernel) (B (O 3835 v7 rfl) (B (O 3835 Rj rfl) (B (O 3835 Rk rfl) (B (O 3835 Rl rfl) (B (O 3835 q38 rfl) (B (O 3835 n5 rfl) N))))))
lemma Rm:E ll 3838 9:=G uj q39
lemma Ih:E ll 4095 8:=G uj S6
lemma Bv:E 58902183990 4095 8:=G 0x10436946557167574db7e1 Ih
lemma q3a:E nv 4095 5:=G 0x108151959c5dd81f t0
lemma Bw:E pa 4095 5:=G uk n5
lemma q3b:E 988282938 4095 5:=b6 ga [(rz,5)]  (by decide +kernel) (B S7 N)
lemma q3c:E 30541873152 4095 5:=G uv n5
lemma Ii:E mi 4095 5:=G 0x11081490ca8948d58568605e18e2 D5
lemma Rn:E 47994372096 4095 5:=G 0x16d369475755985f x9
lemma q3d:E 27924103194 4095 4:=G 0x10c204355a4db59c8607e1 C8
lemma Ro:E 30541873180 4095 6:=G 0x108c50e68f8100d855a85c11e5a0 n6
lemma q3e:E od 4079 4:=G 0x17d389585671b U0
lemma q3f:E mi 4063 6:=G 0x18400c254389811a59b8de1605e1 j1
lemma oY:J fp (H 4079) 8 []:=V fc [(pa,6),(jq,6),(jx,5),(od,5),(sc,5)] [] (T l7) (B (O 4079 Bw rfl) (B (O 4079 t0 rfl) (B Mp (B q3e (B U0 N)))))
lemma oZ:J fp (H 4094) 8 [et]:=V fc [(mw,7),(lr,8),(mi,6),(jq,6)] [et] (T l7) (B (O 4094 Bu rfl) (B If (B (O 4094 Ii rfl) (B (O 4094 t0 rfl) N))))
lemma pA:J fp (H 4063) 8 [63,et]:=V fc [(mo,7),(mi,7)] [63,et] (T l7) (B Mv (B q3f N))
lemma pB:J fp (H 2047) 8 [ev,63,et]:=V fc ds [ev,63,et] (T l7) (B Qx N)
lemma pC:J fp (H 4087) 8 [eu,ev,63,et]:=V fc ds [eu,ev,63,et] (T l7) (B Bt N)
lemma pD:J fp (H 4095) 8 [ez,eu,ev,63,et]:=V fc [(jq,6),(mi,6),(mw,7),(mn,6)] [ez,eu,ev,63,et] (T l7) (B t0 (B Ii (B Bu (B Hh N))))
lemma pE:J fp (H 4095) 8 [eu,ev,63,et]:=Z ez fp 8 4095 4087 [eu,ev,63,et] pC pD
lemma pF:J fp (H 4095) 8 [ev,63,et]:=Z eu fp 8 4095 2047 [ev,63,et] pB pE
lemma pG:J fp (H 4095) 8 [63,et]:=Z ev fp 8 4095 4063 [63,et] pA pF
lemma pH:J fp (H 4095) 8 [et]:=Z 63 fp 8 4095 4094 [et] oZ pG
lemma bX:J fp (H 4095) 8 []:=Z et fp 8 4095 4079 [] oY pH
lemma q3g:E fp 4095 8:=d0 bX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pI:J fo (H 4079) 10 []:=V fe dt [] (T m9) (B Qz N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pJ:J fo (H 4087) 10 [et]:=V fe dt [et] (T m9) (B Qy N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pK:J fo (H 4063) 10 [ez,et]:=V fe [(jr,9),(kx,9)] [ez,et] (T m9) (B T4 (B G2 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:J fo (H 2047) 10 [ev,ez,et]:=V fe dt [ev,ez,et] (T m9) (B Ra N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pM:J fo (H 3967) 10 [eu,ev,ez,et]:=V fe dt [eu,ev,ez,et] (T m9) (B q34 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pN:J fo (H 3583) 10 [ew,eu,ev,ez,et]:=V fe dt [ew,eu,ev,ez,et] (T m9) (B Rh N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pO:J fo (H 3071) 10 [ex,ew,eu,ev,ez,et]:=V fe dt [ex,ew,eu,ev,ez,et] (T m9) (B q37 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pP:J fo (H 3838) 10 [ey,ex,ew,eu,ev,ez,et]:=V fe [(ll,10)] [ey,ex,ew,eu,ev,ez,et] (T m9) (B Rm N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pQ:J fo (H 3839) 10 [63,ey,ex,ew,eu,ev,ez,et]:=V fe [(lv,6),(lz,5),(jr,8),(kx,8),(ko,7),(nv,7)] [63,ey,ex,ew,eu,ev,ez,et] (T m9) (B (O 3839 x9 rfl) (B Hp (B M5 (B Bq (B Bn (B Br N))))))
lemma pR:J fo (H 3839) 10 [ey,ex,ew,eu,ev,ez,et]:=Z 63 fo 10 3839 3838 [ey,ex,ew,eu,ev,ez,et] pP pQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:J fo (H 4094) 10 [fg,ey,ex,ew,eu,ev,ez,et]:=V fe [(ll,9),(lr,8),(58902183990,9),(ko,6),(nv,6),(pa,6),(mo,6),(rz,5),(mw,7),(988282938,6)] [fg,ey,ex,ew,eu,ev,ez,et] (T m9) (B (O 4094 Ih rfl) (B If (B (O 4094 Bv rfl) (B (O 4094 Op rfl) (B (O 4094 q3a rfl) (B (O 4094 Bw rfl) (B (O 4094 Bs rfl) (B (O 4094 S7 rfl) (B (O 4094 Bu rfl) (B (O 4094 q3b rfl) N))))))))))
abbrev W4 (d:ℕ) (s:e7):=!c6 fo pu 51643416606 fe gp d s.ls s.pz s.ws
abbrev Zl:List F:=g0 fo pu dq (H 4095)
abbrev W5:List e7:=((u6 fo [63,fg,ey,ex,ew,eu,ev,ez,et] Zl).filter (fun l=>l5 fo [63,fg,ey,ex,ew,eu,ev,ez,et] l&&j4 fe gp tu 10 l)).map (fun l=>⟨0,AI tu (f3 l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:W5.all (fun s=>!g8 pu s.ws)=true:=by decide +kernel
abbrev Dj:List e7:=W5.flatMap (m2 fo fe gp 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:(Dj.take 39).all (W4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:(Dj.drop 39).all (W4 9)=true:=by decide +kernel
lemma Xf:W5.all (W4 10)=true:=Da fo pu 51643416606 fe gp 7 W5 Yj (I9 Dj (W4 9) 39 Xo Xp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:J fo (H 4095) 10 [63,fg,ey,ex,ew,eu,ev,ez,et]:=V fe dq [63,fg,ey,ex,ew,eu,ev,ez,et] (by decide +kernel) (B S7 (B t0 (B x9 (B Hh (B Ih (B Bv (B M1 (B q3c (B Ap (B Ig (B Bw (B Ii (B Bs (B Rn (B q3d (B Ro (B q3g N))))))))))))))))) Xf
lemma cA:J fo (H 4095) 10 [fg,ey,ex,ew,eu,ev,ez,et]:=Z 63 fo 10 4095 4094 [fg,ey,ex,ew,eu,ev,ez,et] bY bZ
lemma cB:J fo (H 4095) 10 [ey,ex,ew,eu,ev,ez,et]:=Z fg fo 10 4095 3839 [ey,ex,ew,eu,ev,ez,et] pR cA
lemma cC:J fo (H 4095) 10 [ex,ew,eu,ev,ez,et]:=Z ey fo 10 4095 3071 [ex,ew,eu,ev,ez,et] pO cB
lemma cD:J fo (H 4095) 10 [ew,eu,ev,ez,et]:=Z ex fo 10 4095 3583 [ew,eu,ev,ez,et] pN cC
lemma cE:J fo (H 4095) 10 [eu,ev,ez,et]:=Z ew fo 10 4095 3967 [eu,ev,ez,et] pM cD
lemma cG:J fo (H 4095) 10 [ev,ez,et]:=Z eu fo 10 4095 2047 [ev,ez,et] pL cE
lemma cH:J fo (H 4095) 10 [ez,et]:=Z ev fo 10 4095 4063 [ez,et] pK cG
lemma cI:J fo (H 4095) 10 [et]:=Z ez fo 10 4095 4087 [et] pJ cH
lemma cJ:J fo (H 4095) 10 []:=Z et fo 10 4095 4079 [] pI cI
lemma Ij:E fo 4095 10:=d0 cJ
lemma q3h:E 55834574900 3839 4:=G 0x111209415789e H2
lemma q3i:E 22554083328 3839 4:=G 0x15978a3 H2
lemma Rp:E sv 3839 4:=G 0x16d369475785f D3
lemma q3j:E 56706990080 3839 4:=G 0x188e8cf8107207616a2 A5
lemma Rq:E 40349204480 3839 4:=G 0x1612694757 H2
lemma q3k:E iy 4063 8:=G 0x13533943d5416 G2
lemma q3l:E 22900899861 3823 7:=G uw Gb
lemma q3m:E mz 3839 4:=G 0x1800782884 i6
lemma q3n:E 22548664320 3839 4:=G 0x178c88e810 m4
lemma q3o:E 22900899840 3839 4:=G 0x160878a81c D6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pS:J im (H 3838) 10 []:=V fm ec [] (T J2) (B Nd N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pT:J im (H 3807) 10 [63]:=V fm [(iy,9)] [63] (T J2) (B (O 3807 q3k rfl) N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pU:J im (H 3835) 10 [ev,63]:=V fm ed [ev,63] (T J2) (B R9 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pV:J im (H 3823) 10 [fa,ev,63]:=V fm ec [fa,ev,63] (T J2) (B q3l N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pW:J im (H 3839) 10 [et,fa,ev,63]:=V fm [(oi,9),(gc,9),(kd,5),(lz,5),(iy,8),(nm,6),(ip,6),(mz,5),(22548664320,5),(22900899840,5)] [et,fa,ev,63] (T J2) (B (O 3839 S3 rfl) (B (O 3839 M0 rfl) (B Pw (B Hp (B T1 (B (O 3839 R1 rfl) (B (O 3839 q7 rfl) (B q3m (B q3n (B q3o N))))))))))
lemma pX:J im (H 3839) 10 [fa,ev,63]:=Z et im 10 3839 3823 [fa,ev,63] pV pW
lemma pY:J im (H 3839) 10 [ev,63]:=Z fa im 10 3839 3835 [ev,63] pU pX
lemma pZ:J im (H 3839) 10 [63]:=Z ev im 10 3839 3807 [63] pT pY
lemma qA:J im (H 3839) 10 []:=Z 63 im 10 3839 3838 [] pS pZ
lemma Rr:E im 3839 10:=d0 qA
lemma q3p:E 33814216735 3839 10:=G rg Rr
lemma Ik:E mu 3839 6:=G 0x1612694757 q6
lemma q3q:E 39258685476 4095 3:=G 0x108e1506947568e2 v7
lemma q3r:E nz 3823 8:=b6 gi [(ip,6),(mu,7),(sv,5),(40349204480,5),(39258685476,4)]  (T Lw) (B (O 3823 q7 rfl) (B (O 3823 Ik rfl) (B (O 3823 Rp rfl) (B (O 3823 Rq rfl) (B (O 3823 q3q rfl) N)))))
lemma q3s:E mr 3582 7:=G 0x16cd7506110d915c01d85f8e27a3 D4
lemma q3t:E 187432971 3575 7:=G 0x16c060264454c48e4d00de6e0062 G1
lemma q3u:E 10907811840 3583 4:=G 0x164f6d07db85c4e1562 b8
lemma q3v:E 44034162688 3583 4:=G 0x178c8ce85049e5e0562 m4
lemma Rs:E rx 3583 4:=G 0x16c06047450d26d6757 A4
lemma q3w:E 44034162729 3583 6:=G 0x18407828c355849a5db8de860161 j1
lemma q3x:E 11814043659 4095 5:=G 0x10c20430055484c948b8607e17a3 v6
lemma qB:J gw (H 3582) 9 []:=V fh [(mr,8)] [] (T J0) (B q3s N)
lemma qC:J gw (H 3575) 9 [63]:=V fh [(187432971,8)] [63] (T J0) (B q3t N)
lemma qD:J gw (H 3551) 9 [ez,63]:=V fh ea [ez,63] (T J0) (B Rc N)
lemma qE:J gw (H 3567) 9 [ev,ez,63]:=V fh ea [ev,ez,63] (T J0) (B Rb N)
lemma qF:J gw (H 3583) 9 [et,ev,ez,63]:=V fh [(sx,8),(10907811840,5),(44034162688,5),(rx,5),(ku,5),(44034162729,7),(11814043659,6)] [et,ev,ez,63] (T J0) (B (O 3583 Fm rfl) (B q3u (B q3v (B Rs (B Aa (B q3w (B (O 3583 q3x rfl) N)))))))
lemma qG:J gw (H 3583) 9 [ev,ez,63]:=Z et gw 9 3583 3567 [ev,ez,63] qE qF
lemma qH:J gw (H 3583) 9 [ez,63]:=Z ev gw 9 3583 3551 [ez,63] qD qG
lemma qI:J gw (H 3583) 9 [63]:=Z ez gw 9 3583 3575 [63] qC qH
lemma qJ:J gw (H 3583) 9 []:=Z 63 gw 9 3583 3582 [] qB qI
lemma q3y:E gw 3583 9:=d0 qJ
lemma M7:E fl 4063 9:=G 0x11404418c37451124138957178d83d985b85d45e35f3613e3 q3y
lemma M8:E fl 4091 9:=G 0x11037cd88f8508d171b M7
lemma Il:E fl 4079 9:=b6 fh el  (T j8) (B L7 N)
lemma T5:E mh 4094 8:=G rn t1
lemma q3z:E ns 3583 4:=G 0x18408828c43de420462 i6
lemma Rt:E 45801971754 4095 7:=G 0x11408c14427450d28533d46d78de360663 C6
lemma q3A:E 45097328682 4095 5:=G 0x14473493cb14d04f0d18d97db85d Ab
lemma q3B:E ku 2047 4:=G 0x10cf15075c8e2 b8
lemma q3C:E kk 2047 4:=G 0x110f15071b75c161462 b8
lemma q3D:E p4 2047 6:=G 0x104e10f15065a71b75c360161462 i5
lemma q3E:E pa 2047 6:=G uk i5
lemma q3F:E kl 2047 7:=G uh T1
lemma Ru:E mh 2047 8:=G rn o4
lemma Rv:E fl 2047 9:=b6 fh [(ku,5),(kk,5),(p4,7),(pa,7),(kl,8),(mh,9)]  (T j8) (B q3B (B q3C (B q3D (B q3E (B q3F (B Ru N))))))
lemma Im:E kl 3967 8:=G uh L8
lemma q3G:E 704815146 4095 5:=G 0x10471490cb44f75b Ab
lemma qK:J fl (H 3579) 9 []:=V fh dr [] (T j8) (B (O 3579 M8 rfl) N)
lemma qL:J fl (H 3567) 9 [fa]:=V fh dr [fa] (T j8) (B (O 3567 Il rfl) N)
lemma qM:J fl (H 3551) 9 [et,fa]:=V fh dr [et,fa] (T j8) (B (O 3551 M7 rfl) N)
lemma qN:J fl (H 3582) 9 [ev,et,fa]:=V fh dz [ev,et,fa] (T j8) (B (O 3582 T5 rfl) N)
lemma qO:J fl (H 3583) 9 [63,ev,et,fa]:=V fh [(ma,7),(ku,5),(nf,5),(it,5),(mx,5),(ns,5),(45801971754,8),(45097328682,6)] [63,ev,et,fa] (T j8) (B (O 3583 M6 rfl) (B Aa (B Nn (B Nm (B Nl (B q3z (B (O 3583 Rt rfl) (B (O 3583 q3A rfl) N))))))))
lemma qP:J fl (H 3583) 9 [ev,et,fa]:=Z 63 fl 9 3583 3582 [ev,et,fa] qN qO
lemma qQ:J fl (H 3583) 9 [et,fa]:=Z ev fl 9 3583 3551 [et,fa] qM qP
lemma qR:J fl (H 3583) 9 [fa]:=Z et fl 9 3583 3567 [fa] qL qQ
lemma qS:J fl (H 3583) 9 []:=Z fa fl 9 3583 3579 [] qK qR
lemma qT:J fl (H 2047) 9 [ex]:=V fh dr [ex] (T j8) (B Rv N)
lemma cK:J fl (H 3067) 9 [eu,ex]:=V fh dr [eu,ex] (T j8) (B (O 3067 M8 rfl) N)
lemma cL:J fl (H 3055) 9 [fa,eu,ex]:=V fh dr [fa,eu,ex] (T j8) (B (O 3055 Il rfl) N)
lemma cM:J fl (H 3039) 9 [et,fa,eu,ex]:=V fh dr [et,fa,eu,ex] (T j8) (B (O 3039 M7 rfl) N)
lemma cN:J fl (H 3070) 9 [ev,et,fa,eu,ex]:=V fh dz [ev,et,fa,eu,ex] (T j8) (B (O 3070 T5 rfl) N)
lemma cO:J fl (H 3071) 9 [63,ev,et,fa,eu,ex]:=V fh [(ma,7),(jz,6),(kr,8),(kk,5),(it,5),(mc,5),(mx,5),(ns,5)] [63,ev,et,fa,eu,ex] (T j8) (B (O 3071 M6 rfl) (B (O 3071 G5 rfl) (B (O 3071 L3 rfl) (B R6 (B b8 (B Aq (B Fu (B Gj N))))))))
lemma cP:J fl (H 3071) 9 [ev,et,fa,eu,ex]:=Z 63 fl 9 3071 3070 [ev,et,fa,eu,ex] cN cO
lemma cQ:J fl (H 3071) 9 [et,fa,eu,ex]:=Z ev fl 9 3071 3039 [et,fa,eu,ex] cM cP
lemma cR:J fl (H 3071) 9 [fa,eu,ex]:=Z et fl 9 3071 3055 [fa,eu,ex] cL cQ
lemma cS:J fl (H 3071) 9 [eu,ex]:=Z fa fl 9 3071 3067 [eu,ex] cK cR
lemma cT:J fl (H 4091) 9 [ey,eu,ex]:=V fh dr [ey,eu,ex] (T j8) (B M8 N)
lemma cU:J fl (H 4079) 9 [fa,ey,eu,ex]:=V fh dr [fa,ey,eu,ex] (T j8) (B Il N)
lemma cV:J fl (H 4094) 9 [et,fa,ey,eu,ex]:=V fh dz [et,fa,ey,eu,ex] (T j8) (B T5 N)
lemma cW:J fl (H 4063) 9 [63,et,fa,ey,eu,ex]:=V fh dr [63,et,fa,ey,eu,ex] (T j8) (B M7 N)
lemma cX:J fl (H 3967) 9 [ev,63,et,fa,ey,eu,ex]:=V fh el [ev,63,et,fa,ey,eu,ex] (T j8) (B Im N)
lemma cY:J fl (H 4095) 9 [ew,ev,63,et,fa,ey,eu,ex]:=V fh [(kr,8),(sd,5),(jt,6),(jz,6),(jp,6),(45801971754,8),(oz,6),(28353495066,5),(27917393946,5),(704815146,6),(jq,6),(ma,7)] [ew,ev,63,et,fa,ey,eu,ex] (T j8) (B L3 (B An (B S4 (B G5 (B Az (B Rt (B Bc (B Ig (B Re (B q3G (B t0 (B M6 N))))))))))))
lemma cZ:J fl (H 4095) 9 [ev,63,et,fa,ey,eu,ex]:=Z ew fl 9 4095 3967 [ev,63,et,fa,ey,eu,ex] cX cY
lemma dB:J fl (H 4095) 9 [63,et,fa,ey,eu,ex]:=Z ev fl 9 4095 4063 [63,et,fa,ey,eu,ex] cW cZ
lemma dC:J fl (H 4095) 9 [et,fa,ey,eu,ex]:=Z 63 fl 9 4095 4094 [et,fa,ey,eu,ex] cV dB
lemma dD:J fl (H 4095) 9 [fa,ey,eu,ex]:=Z et fl 9 4095 4079 [fa,ey,eu,ex] cU dC
lemma dE:J fl (H 4095) 9 [ey,eu,ex]:=Z fa fl 9 4095 4091 [ey,eu,ex] cT dD
lemma dF:J fl (H 4095) 9 [eu,ex]:=Z ey fl 9 4095 3071 [eu,ex] cS dE
lemma dG:J fl (H 4095) 9 [ex]:=Z eu fl 9 4095 2047 [ex] qT dF
lemma dH:J fl (H 4095) 9 []:=Z ex fl 9 4095 3583 [] qS dG
lemma G9:E fl 4095 9:=d0 dH
lemma T6:E gw 4095 9:=G 0x178148360400584d54f6d04918d95db75c01d4e18e27a3 G9
lemma q3H:E 38664142884 4095 3:=G 0x108e1505d68e2 v7
lemma q3I:E il 3831 8:=b6 gi [(mt,5),(39738146816,5),(mv,7),(7518027783,6),(38664142884,4)]  (T Y5) (B (O 3831 D3 rfl) (B (O 3831 H2 rfl) (B (O 3831 q6 rfl) (B (O 3831 Mj rfl) (B (O 3831 q3H rfl) N)))))
lemma q3J:E 31625054045 4031 9:=b6 fu [(gm,9),(845,5),(1625,5),(ju,7),(ra,7),(oj,7)]  (by decide +kernel) (B o4 (B Hk (B Pe (B Pf (B Qv (B Hz N))))))
lemma q3K:E 16361717775 4094 9:=G 0x148278360448650880968a79855a85b85c05e4e07e1662 q3J
lemma Rw:E 47982837804 4095 5:=G uw Bw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qU:J gj (H 3823) 10 []:=V fb [(nz,9)] [] (T B9) (B q3r N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV:J gj (H 4079) 10 [fg]:=V fb ei [fg] (T B9) (B (O 4079 T6 rfl) N)
lemma qW:J gj (H 4079) 10 []:=Z fg gj 10 4079 3823 [] qU qV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qX:J gj (H 3831) 10 [et]:=V fb [(il,9)] [et] (T B9) (B q3I N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qY:J gj (H 4087) 10 [fg,et]:=V fb ei [fg,et] (T B9) (B (O 4087 T6 rfl) N)
lemma qZ:J gj (H 4087) 10 [et]:=Z fg gj 10 4087 3831 [et] qX qY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rA:J gj (H 4094) 10 [ez,et]:=V fb [(gw,10),(16361717775,10)] [ez,et] (T B9) (B (O 4094 T6 rfl) (B q3K N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rB:J gj (H 4063) 10 [63,ez,et]:=V fb [(jr,9),(gw,10)] [63,ez,et] (T B9) (B T4 (B (O 4063 T6 rfl) N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rC:J gj (H 3839) 10 [ev,63,ez,et]:=V fb [(ip,6),(47982837804,6),(lv,6),(47994372096,6),(ob,6),(mu,7),(mv,7),(jr,8)] [ev,63,ez,et] (T B9) (B (O 3839 q7 rfl) (B (O 3839 Rw rfl) (B (O 3839 x9 rfl) (B (O 3839 Rn rfl) (B (O 3839 Fk rfl) (B Ik (B q6 (B M5 N))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rD:J gj (H 4095) 10 [fg,ev,63,ez,et]:=V fb ei [fg,ev,63,ez,et] (T B9) (B T6 N)
lemma dI:J gj (H 4095) 10 [ev,63,ez,et]:=Z fg gj 10 4095 3839 [ev,63,ez,et] rC rD
lemma dJ:J gj (H 4095) 10 [63,ez,et]:=Z ev gj 10 4095 4063 [63,ez,et] rB dI
lemma dK:J gj (H 4095) 10 [ez,et]:=Z 63 gj 10 4095 4094 [ez,et] rA dJ
lemma dL:J gj (H 4095) 10 [et]:=Z ez gj 10 4095 4087 [et] qZ dK
lemma dM:J gj (H 4095) 10 []:=Z et gj 10 4095 4079 [] qW dL
lemma Rx:E gj 4095 10:=d0 dM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rE:J gl (H 3823) 12 []:=V fv [(66537652285,12)] [] (T X8) (B Pu N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rF:J gl (H 3831) 12 [et]:=V fv [(59992965175,12)] [et] (T X8) (B Pt N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rG:J gl (H 3838) 12 [ez,et]:=V fv [(tg,11)] [ez,et] (T X8) (B Qw N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rH:J gl (H 3807) 12 [63,ez,et]:=V fv [(ll,11)] [63,ez,et] (T X8) (B Ps N)
abbrev W8 (d:ℕ) (s:e7):=!c6 gl pt 52734197790 fv gp d s.ls s.pz s.ws
abbrev aB:List F:=g0 gl pt dp (H 3839)
abbrev W9:List e7:=((u6 gl [ev,63,ez,et] aB).filter (fun l=>l5 gl [ev,63,ez,et] l&&j4 fv gp tv 12 l)).map (fun l=>⟨0,AI tv (f3 l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zm:W9.all (fun s=>!g8 pt s.ws)=true:=by decide +kernel
abbrev Dp:List e7:=W9.flatMap (m2 gl fv gp 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:(Dp.take 13).all (W8 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:(Dp.drop 13).all (W8 11)=true:=by decide +kernel
lemma Xq:W9.all (W8 12)=true:=Da gl pt 52734197790 fv gp 9 W9 Zm (I9 Dp (W8 11) 13 Yk Yl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rI:J gl (H 3839) 12 [ev,63,ez,et]:=V fv dp [ev,63,ez,et] (by decide +kernel) (B D3 (B Ay (B (O 3839 Ij rfl) (B M5 (B Bq (B Br (B Bn (B L5 (B q3h (B Ie (B q3i (B Rp (B H2 (B q3j (B Rq (B q3p (B (O 3839 Rx rfl) N))))))))))))))))) Xq
lemma rJ:J gl (H 3839) 12 [63,ez,et]:=Z ev gl 12 3839 3807 [63,ez,et] rH rI
lemma rK:J gl (H 3839) 12 [ez,et]:=Z 63 gl 12 3839 3838 [ez,et] rG rJ
lemma rL:J gl (H 3839) 12 [et]:=Z ez gl 12 3839 3831 [et] rF rK
lemma rM:J gl (H 3839) 12 []:=Z et gl 12 3839 3823 [] rE rL
lemma q3L:E gl 3839 12:=d0 rM
lemma q3M:E 64340623419 3951 10:=G 0x10c10c26126d365471675785f860 Ai
lemma q3N:E ta 3965 10:=G ty Gf
lemma q3O:E mh 3967 7:=G 0x114010144c40d8d889985b7dc y0
lemma q3P:E 20719940819 4094 9:=b6 0x3ffffffffffff ee  (by decide +kernel) (B L4 N)
lemma q3Q:E 788721711 3967 9:=G 0x134064438608768a44c14d7503d80d96dc45e15f3e2 q3P
lemma q3R:E tf 4063 9:=b6 fc [(kx,9)]  (by decide +kernel) (B G2 N)
lemma q3S:E 46903767040 3967 9:=G 0x17813024836048533d46d68d945a5db75c3608e2 q3R
lemma Ry:E mm 3967 9:=G 0x10c10c478c84d7d08d14985594dc5dd19e25f1e22e3 S2
lemma Rz:E 29444124672 3067 8:=b6 gi eb  (by decide +kernel) (B Af N)
lemma q3T:E ma 3055 8:=G 0x110c40d88f7100d889985b85c05e85f Rz
lemma q3U:E tk 3070 7:=G 0x14003c23040ce89e860 G1
lemma q3V:E 20719861760 3071 4:=G 0x160c64e7107e0 m4
lemma rN:J ij (H 3055) 9 []:=V fc [(ma,9)] [] (T Q1) (B q3T N)
lemma rO:J ij (H 3039) 9 [et]:=V fc ee [et] (T Q1) (B Ok N)
lemma rP:J ij (H 3067) 9 [ev,et]:=V fc [(29444124672,9)] [ev,et] (T Q1) (B Rz N)
lemma rR:J ij (H 3070) 9 [fa,ev,et]:=V fc [(tk,8)] [fa,ev,et] (T Q1) (B q3U N)
lemma rS:J ij (H 3071) 9 [63,fa,ev,et]:=V fc [(mc,5),(ur,8),(it,5),(ke,6),(26843648000,5),(20719861760,5),(jb,6),(ma,7)] [63,fa,ev,et] (T Q1) (B Aq (B y0 (B b8 (B (O 3071 Ar rfl) (B Nw (B q3V (B (O 3071 R7 rfl) (B (O 3071 M6 rfl) N))))))))
lemma rT:J ij (H 3071) 9 [fa,ev,et]:=Z 63 ij 9 3071 3070 [fa,ev,et] rR rS
lemma rU:J ij (H 3071) 9 [ev,et]:=Z fa ij 9 3071 3067 [ev,et] rP rT
lemma rV:J ij (H 3071) 9 [et]:=Z ev ij 9 3071 3039 [et] rO rU
lemma rW:J ij (H 3071) 9 []:=Z et ij 9 3071 3055 [] rN rV
lemma q3W:E ij 3071 9:=d0 rW
lemma Sa:E ij 3967 9:=G 0x110140d79889985b7dc q3W
lemma Sb:E lv 3959 6:=G 0x164774968a7cd8cf8104df5e1522 Ad
lemma q3X:E la 3959 6:=G 0x159771d8a3 Sb
lemma q3Y:E mt 4087 4:=G 0x17d751981d X
lemma q3Z:E nt 3959 7:=b6 ga [(mt,5)]  (T Lx) (B (O 3959 q3Y rfl) N)
lemma q40:E 54525952000 3967 4:=G 0x17cd88f8d171b H0
lemma rX:J gg (H 3951) 9 []:=V fc em [] (T F0) (B D4 N)
lemma rY:J gg (H 3959) 9 [et]:=V fc [(nh,5),(lv,7),(la,7),(lp,8),(nt,8)] [et] (T F0) (B (O 3959 U1 rfl) (B Sb (B q3X (B (O 3959 Qp rfl) (B q3Z N)))))
lemma rZ:J gg (H 3963) 9 [ez,et]:=V fc [(iq,9)] [ez,et] (T F0) (B Mx N)
lemma sA:J gg (H 3935) 9 [fa,ez,et]:=V fc [(54525952000,5),(oc,5),(tq,5),(jp,7),(kd,5),(mt,5)] [fa,ez,et] (T F0) (B (O 3935 q40 rfl) (B (O 3935 X rfl) (B (O 3935 Ia rfl) (B (O 3935 Au rfl) (B (O 3935 Nb rfl) (B (O 3935 Tu rfl) N))))))
lemma sB:J gg (H 3967) 9 [ev,fa,ez,et]:=V fc [(my,6),(ms,6),(nh,5),(oc,5),(tq,5),(jp,7)] [ev,fa,ez,et] (T F0) (B (O 3967 T0 rfl) (B (O 3967 G4 rfl) (B U1 (B X (B Ia (B Au N))))))
lemma sC:J gg (H 3967) 9 [fa,ez,et]:=Z ev gg 9 3967 3935 [fa,ez,et] sA sB
lemma sD:J gg (H 3967) 9 [ez,et]:=Z fa gg 9 3967 3963 [ez,et] rZ sC
lemma sE:J gg (H 3967) 9 [et]:=Z ez gg 9 3967 3959 [et] rY sD
lemma sF:J gg (H 3967) 9 []:=Z et gg 9 3967 3951 [] rX sE
lemma Sc:E gg 3967 9:=d0 sF
lemma q41:E 11012778 4095 5:=G 0x11c22c32450484e05e1563 v6
lemma Sd:E py 4095 5:=G 0x12c21c32454483493cb5e04e1563 v6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42:E 16244605 3069 11:=b6 oo [(rp,11)]  (by decide +kernel) (B Gc N)
lemma Se:E oh 3999 11:=G 0x170028210388440560660870978a30b68c60e78f8106116521d40557d6357 q42
lemma Sf:E oi 4015 10:=G 0x104360c68e64f71035b7e1 T3
lemma Sg:E pf 4029 10:=G 0x110204304418c28e1cf25079889a7db85c19e2603611e2 T3
lemma Bx:E lm 4094 9:=G 0x11402c28c34442c680938a44c88f8de Bh
lemma q43:E 53687094450 2046 5:=G 0x17c08c18841c62c78de15f Gq
lemma q44:E kv 2046 7:=G 0x18008c17c539845935d09e Cb
lemma q45:E mq 2046 7:=G 0x11c82ca0540d51567e08e2 Aj
lemma q46:E 2990 2047 5:=G 0x11400430442cc20e1cf250 Ao
lemma q47:E 188462 2047 5:=G 0x114004444c350 Ao
lemma q48:E 229432 2047 4:=G 0x11401020c445e4203e2 i6
lemma q49:E 55834574900 2047 4:=G 0x11408de i6
lemma q4a:E tc 4094 4:=G 0x11408c24440de8603e2 i6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4b:E 66572251070 2046 11:=b6 ic [(lm,10),(mh,9),(53687094450,6),(kv,8),(mq,8),(2990,6),(188462,6),(229432,5),(55834574900,5),(tc,5)]  (by decide +kernel) (B (O 2046 Bx rfl) (B (O 2046 T5 rfl) (B q43 (B q44 (B q45 (B (O 2046 q46 rfl) (B (O 2046 q47 rfl) (B (O 2046 q48 rfl) (B (O 2046 q49 rfl) (B (O 2046 q4a rfl) N))))))))))
lemma q4c:E pe 4030 11:=G 0x100518b3117a3 q4b
lemma Sh:E 419534425 4031 8:=G 0x13013c340518728b00d11161971d Bm
lemma q4d:E 45067 4031 4:=G 0x10420c431e3603e2 i6
lemma q4e:E 11995754507 4031 8:=G 0x160278330405865a7db35c7e03e2 t1
lemma q4f:E 29444014107 4031 8:=G uy o4
lemma Si:E 28991139867 4031 8:=G 0x10c20433183da35b41c8607e1 o4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sG:J ia (H 4029) 12 []:=V ff [(pf,11)] [] (T J3) (B Sg N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sH:J ia (H 4015) 12 [4032]:=V ff [(oi,11)] [4032] (T J3) (B Sf N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sI:J ia (H 4027) 12 [et,4032]:=V ff [(gc,11)] [et,4032] (T J3) (B T3 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sJ:J ia (H 4030) 12 [fa,et,4032]:=V ff [(pe,12)] [fa,et,4032] (T J3) (B q4c N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sK:J ia (H 3999) 12 [63,fa,et,4032]:=V ff [(oh,12)] [63,fa,et,4032] (T J3) (B Se N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sL:J ia (H 4031) 12 [ev,63,fa,et,4032]:=V ff [(ik,10),(oh,11),(nl,5),(845,5),(419534425,9),(ky,7),(gm,9),(20719862995,7),(ry,7),(45067,5),(11995754507,9),(29444014107,9),(28991139867,9)] [ev,63,fa,et,4032] (T J3) (B Bh (B Qo (B U2 (B Hk (B Sh (B (O 4031 n6 rfl) (B o4 (B Qn (B (O 4031 M2 rfl) (B q4d (B q4e (B q4f (B Si N)))))))))))))
lemma sM:J ia (H 4031) 12 [63,fa,et,4032]:=Z ev ia 12 4031 3999 [63,fa,et,4032] sK sL
lemma sN:J ia (H 4031) 12 [fa,et,4032]:=Z 63 ia 12 4031 4030 [fa,et,4032] sJ sM
lemma sO:J ia (H 4031) 12 [et,4032]:=Z fa ia 12 4031 4027 [et,4032] sI sN
lemma sP:J ia (H 4031) 12 [4032]:=Z et ia 12 4031 4015 [4032] sH sO
lemma dN:J ia (H 4031) 12 []:=Z 4032 ia 12 4031 4029 [] sG sP
lemma q4g:E ia 4031 12:=d0 dN
lemma q4h:E 60144451640 4063 8:=G 0x184988a8cb L6
lemma Sj:E 55848419380 4063 8:=G 0x108380988a8cb38f515 L6
lemma Sk:E lq 4063 9:=G 0x148800978a18b50e08f8104915540d58560170201618e21a3 C7
lemma q4i:E sv 4079 4:=G 0x16d385769981d81f X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sQ:J ig (H 4079) 10 []:=V fb [(kl,9),(gh,10)] [] (T J4) (B L7 (B Gz N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sR:J ig (H 4091) 10 [et]:=V fb [(gh,10),(fl,10)] [et] (T J4) (B At (B M8 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sS:J ig (H 4094) 10 [fa,et]:=V fb [(mj,9),(fl,10)] [fa,et] (T J4) (B Gw (B (O 4094 G9 rfl) N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sT:J ig (H 4063) 10 [63,fa,et]:=V fb [(fl,10),(ox,9)] [63,fa,et] (T J4) (B M7 (B Ax N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sU:J ig (H 3839) 10 [ev,63,fa,et]:=V fb [(ox,9)] [ev,63,fa,et] (T J4) (B Py N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sV:J ig (H 4095) 10 [fg,ev,63,fa,et]:=V fb dr [fg,ev,63,fa,et] (T J4) (B G9 N)
lemma sW:J ig (H 4095) 10 [ev,63,fa,et]:=Z fg ig 10 4095 3839 [ev,63,fa,et] sU sV
lemma sX:J ig (H 4095) 10 [63,fa,et]:=Z ev ig 10 4095 4063 [63,fa,et] sT sW
lemma sY:J ig (H 4095) 10 [fa,et]:=Z 63 ig 10 4095 4094 [fa,et] sS sX
lemma sZ:J ig (H 4095) 10 [et]:=Z fa ig 10 4095 4091 [et] sR sY
lemma dP:J ig (H 4095) 10 []:=Z et ig 10 4095 4079 [] sQ sZ
lemma Sl:E ig 4095 10:=d0 dP
lemma Sm:E 46903593707 4095 10:=G 0x17811826034840057cd1ce64f4d07918d92da75b5dc01d85f260021562623 Sl
lemma Sn:E fy 4079 9:=G 0x140010188370540d78f6116127138d575779889985b85d Gp
lemma q4j:E 57797726208 4079 6:=G 0x180038168478630760a88c40d7108d845975c Gl
lemma So:E p5 4079 9:=G 0x13401c11c36444c53cc24d1cf6d05515582d94db75c5dd R8
lemma Sp:E 25082032128 4095 6:=G 0x160c68e64f71035b7e1 n6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4k:E im 3967 10:=b6 fm [(ij,10)]  (T J2) (B Sa N)
lemma q4l:E 29444126427 4079 10:=G 0x160118278330470d28e88f1da7db260 q4k
lemma Sq:E 889409589 4095 6:=G 0x138630740944a09201311515669869971b75c G7
lemma M9:E 11451115 4095 8:=G 0x12402c11821c454c5cd48e4d03d845955a5dc0de15f2602e2 S3
lemma In:E rp 4095 8:=G 0x110128740d593 M9
lemma Sr:E mm 4087 9:=G 0x12400c15448452cc84d5d08d11d80d94dc7dd19e25f4a21a3 S2
lemma Io:E 64440241980 4087 9:=G 0x180950a08b50e88f5901110948d55d61578e20e3 C7
lemma q4m:E tn 3071 7:=G 0x12021c328468e64f71035b7e1 z8
lemma Ip:E lw 4093 4:=G 0x13c340571d2612a3 N1
lemma Ss:E ib 4093 7:=b6 ga [(p0,5),(lf,6),(lw,5)]  (T P4) (B Nj (B (O 4093 G6 rfl) (B Ip N)))
lemma tA:J ix (H 3069) 9 []:=V fh [(116480,5),(ir,7),(tn,8),(ib,8)] [] (T Dy) (B (O 3069 Gh rfl) (B (O 3069 A6 rfl) (B (O 3069 q4m rfl) (B (O 3069 Ss rfl) N))))
lemma tB:J ix (H 3071) 9 [4032]:=V fh [(iy,9)] [4032] (T Dy) (B L8 N)
lemma tC:J ix (H 3071) 9 []:=Z 4032 ix 9 3071 3069 [] tA tB
lemma T7:E ix 3071 9:=d0 tC
lemma Su:E lx 4087 9:=G rk T7
lemma Sv:E ks 4087 8:=G 0x174d2ce8cf5d01da7db4dc260562 L8
lemma q4n:E p5 4087 9:=G 0x10c13c734944b6d3655757 So
lemma By:E lm 4091 9:=G 0x13823c34444052ca8e2 Bx
lemma q4o:E 31146116957 4087 9:=G 0x100518b50e54f5904917a3 By
lemma q4p:E ie 2047 9:=G rc Sc
lemma q4q:E gk 2047 9:=G rh Gy
lemma q4r:E ny 3967 8:=G rj o4
lemma q4s:E mb 4031 8:=G sf t1
lemma Sw:E mb 4087 7:=G 0x160178348448c70d88f5907db4dc y0
lemma Iq:E pw 4087 4:=G 0x110f59015b5dc0214a2 b8
lemma q4t:E 57996435510 3967 8:=b6 fh [(p2,5),(nt,7),(ob,6),(mj,8)]  (by decide +kernel) (B Ns (B (O 3967 N6 rfl) (B (O 3967 Fk rfl) (B Om N))))
lemma q4u:E 55629840435 4087 8:=G 0x148178260400558d88e7106115d38d475601701f0206624a3 q4t
lemma q4v:E po 4095 4:=G 0x178248360489a59b7e04e1662 C8
lemma q4w:E 55616679936 4095 6:=G 0x17868c77c988a60c74d64f71045975b M2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tD:J ft (H 2047) 10 []:=V fe [(ie,10),(gk,10)] [] (T n1) (B q4p (B q4q N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tE:J ft (H 3967) 10 [eu]:=V fe [(ie,10),(ny,9)] [eu] (T n1) (B Ak (B q4r N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tF:J ft (H 4031) 10 [ew,eu]:=V fe [(lc,9),(mb,9)] [ew,eu] (T n1) (B Qm (B q4s N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tG:J ft (H 4079) 10 [fk,ew,eu]:=V fe dy [fk,ew,eu] (T n1) (B As N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tH:J ft (H 3063) 10 [et,fk,ew,eu]:=V fe [(nn,7),(12779568,5),(po,6),(tr,5),(mb,8),(sr,9),(pw,5)] [et,fk,ew,eu] (T n1) (B (O 3063 Bd rfl) (B (O 3063 Pc rfl) (B (O 3063 Og rfl) (B (O 3063 Gd rfl) (B (O 3063 Sw rfl) (B (O 3063 Fo rfl) (B (O 3063 Iq rfl) N)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tI:J ft (H 4087) 10 [ey,et,fk,ew,eu]:=V fe [(ss,7),(sr,9),(gz,9),(852172850,7),(nd,6),(kb,6),(lp,7),(mb,8),(54539059250,7),(ie,9),(pw,5),(55629840435,9)] [ey,et,fk,ew,eu] (T n1) (B (O 4087 Ff rfl) (B (O 4087 Fo rfl) (B (O 4087 Be rfl) (B (O 4087 Fi rfl) (B (O 4087 Hj rfl) (B (O 4087 Fl rfl) (B (O 4087 L0 rfl) (B Sw (B (O 4087 Fn rfl) (B (O 4087 Gt rfl) (B Iq (B q4u N))))))))))))
lemma tJ:J ft (H 4087) 10 [et,fk,ew,eu]:=Z ey ft 10 4087 3063 [et,fk,ew,eu] tH tI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tK:J ft (H 3071) 10 [ez,et,fk,ew,eu]:=V fe dy [ez,et,fk,ew,eu] (T n1) (B S2 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tL:J ft (H 4091) 10 [ey,ez,et,fk,ew,eu]:=V fe dy [ey,ez,et,fk,ew,eu] (T n1) (B On N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tM:J ft (H 4063) 10 [fa,ey,ez,et,fk,ew,eu]:=V fe [(ny,9)] [fa,ey,ez,et,fk,ew,eu] (T n1) (B Ha N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:J ft (H 4094) 10 [ev,fa,ey,ez,et,fk,ew,eu]:=V fe ee [ev,fa,ey,ez,et,fk,ew,eu] (T n1) (B L4 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:J ft (H 4095) 10 [63,ev,fa,ey,ez,et,fk,ew,eu]:=V fe [(pb,6),(se,6),(596520960,5),(kr,8),(p3,8),(gz,9),(52626395136,4),(mf,6),(jz,6),(p4,6),(jq,6),(po,5),(55616679936,7),(52626395185,7)] [63,ev,fa,ey,ez,et,fk,ew,eu] (T n1) (B Ft (B Gm (B Qr (B L3 (B Z9 (B Be (B Pa (B C5 (B G5 (B Gx (B t0 (B q4v (B q4w (B Oz N))))))))))))))
lemma dS:J ft (H 4095) 10 [ev,fa,ey,ez,et,fk,ew,eu]:=Z 63 ft 10 4095 4094 [ev,fa,ey,ez,et,fk,ew,eu] dQ dR
lemma dT:J ft (H 4095) 10 [fa,ey,ez,et,fk,ew,eu]:=Z ev ft 10 4095 4063 [fa,ey,ez,et,fk,ew,eu] tM dS
lemma dU:J ft (H 4095) 10 [ey,ez,et,fk,ew,eu]:=Z fa ft 10 4095 4091 [ey,ez,et,fk,ew,eu] tL dT
lemma dV:J ft (H 4095) 10 [ez,et,fk,ew,eu]:=Z ey ft 10 4095 3071 [ez,et,fk,ew,eu] tK dU
lemma dW:J ft (H 4095) 10 [et,fk,ew,eu]:=Z ez ft 10 4095 4087 [et,fk,ew,eu] tJ dV
lemma dX:J ft (H 4095) 10 [fk,ew,eu]:=Z et ft 10 4095 4079 [fk,ew,eu] tG dW
lemma dY:J ft (H 4095) 10 [ew,eu]:=Z fk ft 10 4095 4031 [ew,eu] tF dX
lemma dZ:J ft (H 4095) 10 [eu]:=Z ew ft 10 4095 3967 [eu] tE dY
lemma eA:J ft (H 4095) 10 []:=Z eu ft 10 4095 2047 [] tD dZ
lemma Sx:E ft 4095 10:=d0 eA
lemma Sy:E 58902405174 4095 10:=G ot Sx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tN:J 59993190455 (H 4095) 11 []:=V fx [(ft,11),(58902405174,11)] [] (by decide +kernel) (B Sx (B Sy N))
lemma q4x:E 59993190455 4095 11:=d0 tN
lemma q4y:E 42540466176 4095 6:=G ri G8
lemma q4z:E 25087967232 4095 6:=G 0x18008817827c568c70d60e651512593597 G8
lemma q4A:E 869007411 4095 6:=G 0x16444c575601f6224a3 Fn
lemma q4B:E 954207800 4095 6:=G 0x12400c15446c52d26d35d675729855975c q4A
lemma q4C:E 7604061 4087 6:=G 0x10c110319225321429519829921a59b Qu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4D:E 58888252854 3835 11:=b6 ic [(gh,11)]  (by decide +kernel) (B Pv N)
lemma q4E:E nf 4091 4:=G 0x18533d46d7360663 D3
lemma q4F:E 99864 4091 4:=G 0x11034093ca3d5416 t5
lemma q4G:E 41610 4091 4:=G 0x10c704b24d0d13d925d Cf
lemma q4H:E kz 4091 6:=G 0x128e88f1da7db35c260 i5
lemma q4I:E lf 4091 6:=G 0x11ce64f35029a71b35c260361662 i5
lemma q4J:E 503439390 4091 6:=G 0x16833846886c93ca04e64f35005a71b35c Bg
lemma q4K:E ib 4091 8:=G 0x170d28e88f1da7db260 L8
lemma q4L:E uo 4091 8:=G rd o4
lemma q4M:E lj 4091 8:=G 0x13823c34444052ca75c Pz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:J gy (H 2043) 12 []:=V gf [(nr,11)] [] (T J5) (B Nh N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tP:J gy (H 3963) 12 [eu]:=V gf dv [eu] (T J5) (B Fx N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tQ:J gy (H 3579) 12 [ew,eu]:=V gf ej [ew,eu] (T J5) (B Pn N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tR:J gy (H 3067) 12 [ex,ew,eu]:=V gf dv [ex,ew,eu] (T J5) (B Fw N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tS:J gy (H 3835) 12 [ey,ex,ew,eu]:=V gf [(58888252854,12)] [ey,ex,ew,eu] (T J5) (B q4D N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tT:J gy (H 4091) 12 [fg,ey,ex,ew,eu]:=V gf [(54526160000,7),(lm,10),(fl,10),(gh,10),(51539804208,5),(kk,5),(og,5),(ml,6),(jz,6),(kv,6),(my,6),(iq,8),(ja,6),(ms,6),(nf,5),(99864,5),(41610,5),(kz,7),(lf,7),(503439390,7),(ib,9),(uo,9),(lj,9)] [fg,ey,ex,ew,eu] (T J5) (B (O 4091 Pl rfl) (B By (B M8 (B At (B Pi (B Ph (B He (B (O 4091 Hb rfl) (B (O 4091 G5 rfl) (B (O 4091 L9 rfl) (B (O 4091 T0 rfl) (B (O 4091 G3 rfl) (B (O 4091 n5 rfl) (B (O 4091 G4 rfl) (B q4E (B q4F (B q4G (B q4H (B q4I (B q4J (B q4K (B q4L (B q4M N)))))))))))))))))))))))
lemma tU:J gy (H 4091) 12 [ey,ex,ew,eu]:=Z fg gy 12 4091 3835 [ey,ex,ew,eu] tS tT
lemma tV:J gy (H 4091) 12 [ex,ew,eu]:=Z ey gy 12 4091 3067 [ex,ew,eu] tR tU
lemma tW:J gy (H 4091) 12 [ew,eu]:=Z ex gy 12 4091 3579 [ew,eu] tQ tV
lemma tX:J gy (H 4091) 12 [eu]:=Z ew gy 12 4091 3963 [eu] tP tW
lemma eB:J gy (H 4091) 12 []:=Z eu gy 12 4091 2043 [] tO tX
lemma q4N:E gy 4091 12:=d0 eB
lemma Sz:E 63250108090 3967 8:=G 0x10421c865a7e0 Ht
lemma q4O:E 49404373888 4093 8:=G 0x12c18c34445c520780938a50b2197db35c4dd81f3e2563 Sz
lemma q4P:E td 3839 8:=b6 fu [(ms,6),(kv,6),(nm,6),(mu,7)]  (by decide +kernel) (B (O 3839 G4 rfl) (B (O 3839 L9 rfl) (B (O 3839 R1 rfl) (B Ik N))))
lemma Ta:E gv 4093 8:=G 0x140088128258538c80d20e5115188d92da5dd3de85f260563 q4P
lemma q4Q:E 11274987 4093 8:=G 0x12401822c31c455849a5db4dc2de260161062 t1
lemma q4R:E sn 3823 8:=G 0x18008818c48456927137566d739e41f4623e3 R3
lemma q4S:E 1005563904 4095 7:=b6 jc [(rs,7),(ru,7)]  (by decide +kernel) (B Fh (B Qq N))
lemma q4T:E 1056694272 4095 7:=G 0x138c512698 q4S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tY:J iw (H 3823) 10 []:=V fb [(sn,9)] [] (T X9) (B q4R N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tZ:J iw (H 3807) 10 [et]:=V fb [(jr,9)] [et] (T X9) (B (O 3807 T4 rfl) N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uA:J iw (H 3835) 10 [ev,et]:=V fb [(iq,9)] [ev,et] (T X9) (B U3 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uB:J iw (H 3839) 10 [fa,ev,et]:=V fb [(ml,7),(la,6),(kp,7),(kx,8),(jr,8),(1056694272,8)] [fa,ev,et] (T X9) (B Rl (B (O 3839 Ap rfl) (B Rk (B Bq (B M5 (B (O 3839 q4T rfl) N))))))
lemma uC:J iw (H 3839) 10 [ev,et]:=Z fa iw 10 3839 3835 [ev,et] uA uB
lemma uD:J iw (H 3839) 10 [et]:=Z ev iw 10 3839 3807 [et] tZ uC
lemma uE:J iw (H 3839) 10 []:=Z et iw 10 3839 3823 [] tY uD
lemma Tb:E iw 3839 10:=d0 uE
lemma Tc:E 63265549952 4093 10:=G 0x174d2ce8cf5d07132948951da7db260 Tb
lemma q4U:E 29451093723 4093 10:=G 0x160118278348448c70d28e88f5901da7db4dc260562 Rr
lemma q4V:E tb 2047 8:=G re t1
lemma Ir:E 99864 4093 4:=G 0x13d5416 t5
lemma q4W:E 233016 3069 7:=b6 rq [(232960,5),(99864,5)]  (by decide +kernel) (B (O 3069 Fz rfl) (B (O 3069 Ir rfl) N))
lemma Td:E 839068850 4095 6:=G 0x11c604734964a2cc14d44f75065811975b M2
lemma Is:E nr 4095 8:=G 0x14003c14433451064473493cb28c8928538d57d7 M9
lemma Te:E mq 4095 5:=G 0x10421c87e0 v6
lemma Tf:E 166440 4093 4:=G 0x13c34442ca3d5156 t5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:J gu (H 2047) 10 []:=V fb [(fl,10),(tb,9)] [] (T F1) (B Rv (B q4V N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uG:J gu (H 3967) 10 [eu]:=V fb [(kl,9),(uo,9)] [eu] (T F1) (B Im (B Bm N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uH:J gu (H 3583) 10 [ew,eu]:=V fb [(ib,9),(fl,10)] [ew,eu] (T F1) (B R4 (B (O 3583 G9 rfl) N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uI:J gu (H 3069) 10 [ex,ew,eu]:=V fb [(233016,8)] [ex,ew,eu] (T F1) (B q4W N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:J gu (H 3071) 10 [4032,ex,ew,eu]:=V fb dr [4032,ex,ew,eu] (T F1) (B (O 3071 G9 rfl) N)
lemma uK:J gu (H 3071) 10 [ex,ew,eu]:=Z 4032 gu 10 3071 3069 [ex,ew,eu] uI uJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uL:J gu (H 4093) 10 [ey,ex,ew,eu]:=V fb [(839068850,7),(lf,6),(973319866,9),(nr,9),(mq,6),(704817792,6),(166440,5),(lw,5),(99864,5),(ib,8)] [ey,ex,ew,eu] (T F1) (B (O 4093 Td rfl) (B (O 4093 G6 rfl) (B (O 4093 Hm rfl) (B (O 4093 Is rfl) (B (O 4093 Te rfl) (B (O 4093 Ab rfl) (B Tf (B Ip (B Ir (B Ss N))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uM:J gu (H 4095) 10 [4032,ey,ex,ew,eu]:=V fb dr [4032,ey,ex,ew,eu] (T F1) (B G9 N)
lemma uN:J gu (H 4095) 10 [ey,ex,ew,eu]:=Z 4032 gu 10 4095 4093 [ey,ex,ew,eu] uL uM
lemma uO:J gu (H 4095) 10 [ex,ew,eu]:=Z ey gu 10 4095 3071 [ex,ew,eu] uK uN
lemma eC:J gu (H 4095) 10 [ew,eu]:=Z ex gu 10 4095 3583 [ew,eu] uH uO
lemma eD:J gu (H 4095) 10 [eu]:=Z ew gu 10 4095 3967 [eu] uG eC
lemma eE:J gu (H 4095) 10 []:=Z eu gu 10 4095 2047 [] uF eD
lemma q4X:E gu 4095 10:=d0 eE
lemma q4Y:E 50175937408 2047 9:=G 0x12ca4cd50e54f5d075c8e2 T7
lemma Tg:E p6 4095 5:=G 0x14c05435c51c6658 Av
lemma Th:E kt 4095 5:=G 0x17d38d48571d92da25d860563 x9
lemma Ti:E ks 4093 7:=b6 ga [(p6,6),(kt,6)]  (by decide +kernel) (B (O 4093 Tg rfl) (B (O 4093 Th rfl) N))
lemma q4Z:E pg 3965 7:=b6 ga [(10740040320,5),(ni,6)]  (by decide +kernel) (B (O 3965 Mw rfl) (B (O 3965 Aw rfl) N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uQ:J mg (H 3965) 10 []:=V fe [(jq,7),(lu,8),(63250108090,9),(iu,9),(ks,8),(pg,8)] [] (T Lm) (B (O 3965 Ol rfl) (B (O 3965 T2 rfl) (B (O 3965 Sz rfl) (B (O 3965 Pg rfl) (B (O 3965 Ti rfl) (B q4Z N))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uR:J mg (H 3967) 10 [4032]:=V fe ds [4032] (T Lm) (B Rg N)
lemma uS:J mg (H 3967) 10 []:=Z 4032 mg 10 3967 3965 [] uQ uR
lemma q50:E mg 3967 10:=d0 uS
lemma q51:E lx 3071 9:=G tw T7
lemma q52:E 45108341376 3965 8:=G 0x12405413c48451d23567d72de462 R3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q53:E sj 3965 10:=b6 fb [(45108341376,9)]  (T Dz) (B q52 N)
lemma q54:E gr 3823 10:=G iz q53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q55:E sj 3071 10:=b6 fb dx  (T Dz) (B C7 N)
lemma q56:E gr 4087 10:=G iz q55
lemma q57:E ko 3807 7:=G 0x110814908a8948d58167207616a2 Aj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uT:J gr (H 3837) 10 []:=V fb dw [] (T J6) (B Qh N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uU:J gr (H 3823) 10 [4032]:=V fb dw [4032] (T J6) (B q54 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uV:J gr (H 3831) 10 [et,4032]:=V fb dw [et,4032] (T J6) (B (O 3831 q56 rfl) N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uW:J gr (H 3838) 10 [ez,et,4032]:=V fb [(ll,10)] [ez,et,4032] (T J6) (B Rm N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uX:J gr (H 3807) 10 [63,ez,et,4032]:=V fb [(ko,8)] [63,ez,et,4032] (T J6) (B q57 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uY:J gr (H 3839) 10 [ev,63,ez,et,4032]:=V fb [(30541873180,7),(ko,7),(js,6),(47982837804,6),(nv,7),(55848206336,5),(47256177408,6)] [ev,63,ez,et,4032] (T J6) (B (O 3839 Ro rfl) (B Bn (B (O 3839 D5 rfl) (B (O 3839 Rw rfl) (B Br (B Ie (B (O 3839 Qe rfl) N)))))))
lemma uZ:J gr (H 3839) 10 [63,ez,et,4032]:=Z ev gr 10 3839 3807 [63,ez,et,4032] uX uY
lemma vA:J gr (H 3839) 10 [ez,et,4032]:=Z 63 gr 10 3839 3838 [ez,et,4032] uW uZ
lemma vB:J gr (H 3839) 10 [et,4032]:=Z ez gr 10 3839 3831 [et,4032] uV vA
lemma vC:J gr (H 3839) 10 [4032]:=Z et gr 10 3839 3823 [4032] uU vB
lemma eF:J gr (H 3839) 10 []:=Z 4032 gr 10 3839 3837 [] uT vC
lemma q58:E gr 3839 10:=d0 eF
lemma q59:E 40812153254 4095 6:=G ux Bk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vD:J gq (H 2047) 11 []:=V fx [(fo,11),(50175937408,10)] [] (T F2) (B Ra (B q4Y N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vE:J gq (H 3967) 11 [eu]:=V fx [(mg,11)] [eu] (T F2) (B q50 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vF:J gq (H 3583) 11 [ew,eu]:=V fx [(pg,9),(fo,11)] [ew,eu] (T F2) (B Po (B Rh N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vG:J gq (H 3071) 11 [ex,ew,eu]:=V fx [(tf,10),(lx,10)] [ex,ew,eu] (T F2) (B Ri (B q51 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vH:J gq (H 3839) 11 [ey,ex,ew,eu]:=V fx dw [ey,ex,ew,eu] (T F2) (B q58 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vI:J gq (H 4093) 11 [fg,ey,ex,ew,eu]:=V fx [(sw,6),(mq,6),(lu,8),(js,6),(p6,6),(40812153254,7),(6293016,5),(lx,9),(1022365500,9),(ks,8)] [fg,ey,ex,ew,eu] (T F2) (B (O 4093 v6 rfl) (B (O 4093 Te rfl) (B (O 4093 T2 rfl) (B (O 4093 D5 rfl) (B (O 4093 Tg rfl) (B (O 4093 q59 rfl) (B t5 (B Hq (B Ql (B Ti N))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vJ:J gq (H 4095) 11 [4032,fg,ey,ex,ew,eu]:=V fx dt [4032,fg,ey,ex,ew,eu] (T F2) (B Ij N)
lemma vK:J gq (H 4095) 11 [fg,ey,ex,ew,eu]:=Z 4032 gq 11 4095 4093 [fg,ey,ex,ew,eu] vI vJ
lemma vL:J gq (H 4095) 11 [ey,ex,ew,eu]:=Z fg gq 11 4095 3839 [ey,ex,ew,eu] vH vK
lemma vM:J gq (H 4095) 11 [ex,ew,eu]:=Z ey gq 11 4095 3071 [ex,ew,eu] vG vL
lemma eG:J gq (H 4095) 11 [ew,eu]:=Z ex gq 11 4095 3583 [ew,eu] vF vM
lemma eH:J gq (H 4095) 11 [eu]:=Z ew gq 11 4095 3967 [eu] vE eG
lemma eI:J gq (H 4095) 11 []:=Z eu gq 11 4095 2047 [] vD eH
lemma q5a:E gq 4095 11:=d0 eI
lemma Tj:E 56922427445 4095 8:=G 0x11010837868878098cb40d38f593515 M9
lemma Tk:E 511182720 4095 6:=G 0x120c1ce28f25069865a71b51e4e05a1562 n6
lemma Bz:E 57996438912 4095 7:=G 0x12cc8cf5d02928951d87db4dc35d21e8215223a3 S8
lemma q5b:E pj 4094 8:=G 0x178288484530e3d161a6dd0200e3 Ax
lemma q5c:E tb 4094 8:=G re o4
lemma Tl:E 11814044363 4094 8:=G 0x11827834840581da7db4dc260562 o4
lemma q5d:E io 4094 9:=G np Am
lemma q5e:E lq 4094 9:=G 0x15025434845c518a0167a2 Io
lemma q5f:E 49404185518 4095 8:=G 0x11402c28c35c52c680950b0581da7db4dd8de563 Bo
lemma Tm:E 61218459705 4095 8:=G 0x11017868878498cb40d593 M9
lemma q5g:E 453097179 4095 8:=G 0x104210318c1ce28f25065a71b19e3602612a2 M0
lemma Tn:E 28998108891 4095 8:=G 0x11020c478c7cd88e8501981d929a25c49e4df5a0562 S3
lemma To:E pf 4095 8:=G 0x11020c478c7cd88e8501981d929a25c8603e2 S3
lemma q5h:E io 4095 8:=G np Bi
lemma q5i:E um 4091 8:=G 0x13c16c530700960b651 Bm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vN:J ii (H 4079) 10 []:=V fb [(kl,9),(46892494891,10)] [] (T J7) (B L7 (B Gv N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vO:J ii (H 4091) 10 [et]:=V fb [(um,9),(fl,10)] [et] (T J7) (B q5i (B M8 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vQ:J ii (H 4063) 10 [fa,et]:=V fb [(ny,9),(fl,10)] [fa,et] (T J7) (B Ha (B M7 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vR:J ii (H 4094) 10 [ev,fa,et]:=V fb [(lc,9),(mh,9)] [ev,fa,et] (T J7) (B L4 (B T5 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vS:J ii (H 4031) 10 [63,ev,fa,et]:=V fb [(28991139867,9)] [63,ev,fa,et] (T J7) (B Si N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vT:J ii (H 4095) 10 [fk,63,ev,fa,et]:=V fb dr [fk,63,ev,fa,et] (T J7) (B G9 N)
lemma vU:J ii (H 4095) 10 [63,ev,fa,et]:=Z fk ii 10 4095 4031 [63,ev,fa,et] vS vT
lemma vV:J ii (H 4095) 10 [ev,fa,et]:=Z 63 ii 10 4095 4094 [ev,fa,et] vR vU
lemma vW:J ii (H 4095) 10 [fa,et]:=Z ev ii 10 4095 4063 [fa,et] vQ vV
lemma vX:J ii (H 4095) 10 [et]:=Z fa ii 10 4095 4091 [et] vO vW
lemma eJ:J ii (H 4095) 10 []:=Z et ii 10 4095 4079 [] vN vX
lemma q5j:E ii 4095 10:=d0 eJ
lemma Tp:E 58902408576 4095 9:=G 0x168780950a38b74d8cf5d07138957db Bp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:E lk 3071 10:=b6 fb [(ix,10)]  (T Ea) (B T7 N)
lemma q5k:E su 4079 10:=G me Tq
lemma q5l:E p1 4091 9:=G rm Ak
lemma q5m:E ix 4091 9:=G uz T7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vY:J fz (H 4093) 11 []:=V fq [(su,10),(ix,9),(lx,9),(gv,9),(ud,9),(63265549952,11),(58902408576,10)] [] (T u8) (B (O 4093 Hx rfl) (B Qi (B Hq (B Ta (B Qk (B Tc (B (O 4093 Tp rfl) N)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vZ:J fz (H 4079) 11 [4032]:=V fq [(kl,9),(su,11)] [4032] (T u8) (B L7 (B q5k N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wA:J fz (H 4087) 11 [et,4032]:=V fq [(ks,9),(lx,10)] [et,4032] (T u8) (B Sv (B Su N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wB:J fz (H 4091) 11 [ez,et,4032]:=V fq [(p1,10),(ix,10)] [ez,et,4032] (T u8) (B q5l (B q5m N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wC:J fz (H 4063) 11 [fa,ez,et,4032]:=V fq [(kx,9),(jr,9)] [fa,ez,et,4032] (T u8) (B G2 (B T4 N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wD:J fz (H 3967) 11 [ev,fa,ez,et,4032]:=V fq el [ev,fa,ez,et,4032] (T u8) (B Im N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wE:J fz (H 3583) 11 [ew,ev,fa,ez,et,4032]:=V fq [(ks,9)] [ew,ev,fa,ez,et,4032] (T u8) (B Pq N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wF:J fz (H 3839) 11 [ex,ew,ev,fa,ez,et,4032]:=V fq [(iw,11)] [ex,ew,ev,fa,ez,et,4032] (T u8) (B Tb N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wG:J fz (H 3071) 11 [fg,ex,ew,ev,fa,ez,et,4032]:=V fq [(lk,11)] [fg,ex,ew,ev,fa,ez,et,4032] (T u8) (B Tq N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wH:J fz (H 2047) 11 [ey,fg,ex,ew,ev,fa,ez,et,4032]:=V fq [(gg,10)] [ey,fg,ex,ew,ev,fa,ez,et,4032] (T u8) (B Nt N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:J fz (H 4095) 11 [eu,ey,fg,ex,ew,ev,fa,ez,et,4032]:=V fq [(gg,9),(kp,6),(lf,6),(kc,6),(la,6),(iq,8),(lv,6),(un,8),(ld,6),(sk,9),(jy,9),(js,6),(ni,6),(km,9),(1056698240,10)] [eu,ey,fg,ex,ew,ev,fa,ez,et,4032] (T u8) (B Gs (B N5 (B G6 (B M1 (B Ap (B G3 (B x9 (B M4 (B Ib (B S6 (B Hi (B D5 (B Aw (B Bf (B Bp N)))))))))))))))
lemma eL:J fz (H 4095) 11 [ey,fg,ex,ew,ev,fa,ez,et,4032]:=Z eu fz 11 4095 2047 [ey,fg,ex,ew,ev,fa,ez,et,4032] wH eK
lemma eM:J fz (H 4095) 11 [fg,ex,ew,ev,fa,ez,et,4032]:=Z ey fz 11 4095 3071 [fg,ex,ew,ev,fa,ez,et,4032] wG eL
lemma eN:J fz (H 4095) 11 [ex,ew,ev,fa,ez,et,4032]:=Z fg fz 11 4095 3839 [ex,ew,ev,fa,ez,et,4032] wF eM
lemma eO:J fz (H 4095) 11 [ew,ev,fa,ez,et,4032]:=Z ex fz 11 4095 3583 [ew,ev,fa,ez,et,4032] wE eN
lemma eP:J fz (H 4095) 11 [ev,fa,ez,et,4032]:=Z ew fz 11 4095 3967 [ev,fa,ez,et,4032] wD eO
lemma eQ:J fz (H 4095) 11 [fa,ez,et,4032]:=Z ev fz 11 4095 4063 [fa,ez,et,4032] wC eP
lemma eR:J fz (H 4095) 11 [ez,et,4032]:=Z fa fz 11 4095 4091 [ez,et,4032] wB eQ
lemma eS:J fz (H 4095) 11 [et,4032]:=Z ez fz 11 4095 4087 [et,4032] wA eR
lemma eT:J fz (H 4095) 11 [4032]:=Z et fz 11 4095 4079 [4032] vZ eS
lemma eU:J fz (H 4095) 11 []:=Z 4032 fz 11 4095 4093 [] vY eT
lemma q5n:E fz 4095 11:=d0 eU
lemma q5o:E 49404373934 4093 10:=G 0x11402c28c34445c52c680938a50b0581da7db35c4dd8de3e2563 Hw
lemma q5p:E th 3055 8:=b6 gi [(it,5),(lz,5),(21810382080,5),(pn,4),(ja,7),(lw,5)]  (T Lk) (B (O 3055 b8 rfl) (B (O 3055 y2 rfl) (B (O 3055 D6 rfl) (B (O 3055 Cd rfl) (B (O 3055 i5 rfl) (B (O 3055 Pb rfl) N))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wI:J ly (H 3055) 10 []:=V ic [(th,9)] [] (T Ln) (B q5p N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wJ:J ly (H 3071) 10 [et]:=V ic ek [et] (T Ln) (B Hl N)
lemma wK:J ly (H 3071) 10 []:=Z et ly 10 3071 3055 [] wI wJ
lemma q5q:E ly 3071 10:=d0 wK
lemma q5r:E pe 4091 10:=G 0x118278330480938a88f0581da7db35c q5q
lemma q5s:E ta 4063 9:=G 0x11402c14438c45c544c24d8505512d81d925b7dc4dd R8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:J fw (H 4093) 12 []:=V fj [(ub,9),(49404373934,11)] [] (T r9) (B Nf (B q5o N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:J fw (H 4087) 12 [4032]:=V fj [(mm,10),(64440241980,10)] [4032] (T r9) (B Sr (B Io N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:J fw (H 4091) 12 [ez,4032]:=V fj [(lm,10),(pe,11)] [ez,4032] (T r9) (B By (B q5r N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:J fw (H 4063) 12 [fa,ez,4032]:=V fj [(55848419380,9),(lq,10),(ta,10)] [fa,ez,4032] (T r9) (B Sj (B Sk (B q5s N)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wP:J fw (H 4094) 12 [ev,fa,ez,4032]:=V fj [(lm,10),(11814044363,9)] [ev,fa,ez,4032] (T r9) (B Bx (B Tl N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wQ:J fw (H 2047) 12 [63,ev,fa,ez,4032]:=V fj dz [63,ev,fa,ez,4032] (T r9) (B Ru N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wR:J fw (H 3967) 12 [eu,63,ev,fa,ez,4032]:=V fj [(mm,10)] [eu,63,ev,fa,ez,4032] (T r9) (B Ry N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wS:J fw (H 3839) 12 [ew,eu,63,ev,fa,ez,4032]:=V fj [(56922210357,9)] [ew,eu,63,ev,fa,ez,4032] (T r9) (B L5 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wT:J fw (H 3071) 12 [fg,ew,eu,63,ev,fa,ez,4032]:=V fj dx [fg,ew,eu,63,ev,fa,ez,4032] (T r9) (B C7 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wU:J fw (H 4031) 12 [ey,fg,ew,eu,63,ev,fa,ez,4032]:=V fj ek [ey,fg,ew,eu,63,ev,fa,ez,4032] (T r9) (B Bh N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:J fw (H 3583) 12 [fk,ey,fg,ew,eu,63,ev,fa,ez,4032]:=V fj dx [fk,ey,fg,ew,eu,63,ev,fa,ez,4032] (T r9) (B Pr N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:J fw (H 4095) 12 [ex,fk,ey,fg,ew,eu,63,ev,fa,ez,4032]:=V fj [(ld,6),(il,8),(lu,8),(kp,6),(km,9),(nr,9),(61218459705,9),(28998108891,9),(pf,9),(ke,6),(rp,9),(11451115,9),(kt,6),(57996438912,8)] [ex,fk,ey,fg,ew,eu,63,ev,fa,ez,4032] (T r9) (B Ib (B C6 (B T2 (B N5 (B Bf (B Is (B Tm (B Tn (B To (B Ar (B In (B M9 (B Th (B Bz N))))))))))))))
lemma eX:J fw (H 4095) 12 [fk,ey,fg,ew,eu,63,ev,fa,ez,4032]:=Z ex fw 12 4095 3583 [fk,ey,fg,ew,eu,63,ev,fa,ez,4032] eV eW
lemma eY:J fw (H 4095) 12 [ey,fg,ew,eu,63,ev,fa,ez,4032]:=Z fk fw 12 4095 4031 [ey,fg,ew,eu,63,ev,fa,ez,4032] wU eX
lemma eZ:J fw (H 4095) 12 [fg,ew,eu,63,ev,fa,ez,4032]:=Z ey fw 12 4095 3071 [fg,ew,eu,63,ev,fa,ez,4032] wT eY
lemma fB:J fw (H 4095) 12 [ew,eu,63,ev,fa,ez,4032]:=Z fg fw 12 4095 3839 [ew,eu,63,ev,fa,ez,4032] wS eZ
lemma fC:J fw (H 4095) 12 [eu,63,ev,fa,ez,4032]:=Z ew fw 12 4095 3967 [eu,63,ev,fa,ez,4032] wR fB
lemma fD:J fw (H 4095) 12 [63,ev,fa,ez,4032]:=Z eu fw 12 4095 2047 [63,ev,fa,ez,4032] wQ fC
lemma fE:J fw (H 4095) 12 [ev,fa,ez,4032]:=Z 63 fw 12 4095 4094 [ev,fa,ez,4032] wP fD
lemma fF:J fw (H 4095) 12 [fa,ez,4032]:=Z ev fw 12 4095 4063 [fa,ez,4032] wO fE
lemma fG:J fw (H 4095) 12 [ez,4032]:=Z fa fw 12 4095 4091 [ez,4032] wN fF
lemma fH:J fw (H 4095) 12 [4032]:=Z ez fw 12 4095 4087 [4032] wM fG
lemma fI:J fw (H 4095) 12 []:=Z 4032 fw 12 4095 4093 [] wL fH
lemma q5t:E fw 4095 12:=d0 fI
lemma q5u:E 783998976 4095 6:=G 0x16c06416827453cc552 G8
lemma q5v:E 956305017 3581 8:=G 0x10c16126d371675719e25f2a22e3 Na
lemma q5w:E 37449 4093 4:=G 0x13c330418a3d5016 t5
lemma q5x:E nq 4079 9:=G 0x140088110370538c80d08f6910928531156d76988d971b Gp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5y:E pe 3071 10:=b6 ic ek  (by decide +kernel) (B Hl N)
lemma q5z:E ly 4091 10:=G 0x160118278330468780938a70d88f6df q5y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5A:E ov 4091 10:=b6 fm [(lm,10)]  (T Lo) (B By N)
lemma q5B:E nu 4063 8:=G 0x18007828c388469875b161 t1
lemma q5C:E 184549387 3583 4:=G 0x164c60e6d005e0200e2 m4
lemma q5D:E 187432960 3583 4:=G 0x160c64e6d049e4e0562 m4
lemma q5E:E p7 3583 4:=G 0x12cf25075b75c1610e2 b8
lemma q5F:E 681576960 3583 4:=G 0x12cf25075b75c5e1562 b8
lemma q5G:E uq 3583 6:=G 0x118e2cf25061a75b75c0201610e2 i5
lemma q5H:E 732695275 3583 9:=b6 fc [(11274987,9),(rx,5),(184549387,5),(187432960,5),(p7,5),(681576960,5),(jx,5),(p6,7),(uq,7)]  (by decide +kernel) (B Pp (B Rs (B q5C (B q5D (B q5E (B q5F (B Fp (B Mn (B q5G N)))))))))
lemma q5I:E nq 4063 9:=G 0x11404418c374508638780968b1124138957178d83d985b85d q5H
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5J:E ov 4063 10:=b6 fm [(nq,10)]  (T Lo) (B q5I N)
lemma q5K:E ou 3583 9:=G 0x108110378c80d88f8508d169971b R8
lemma Ca:E 419534400 4095 4:=G 0x119e2612a2 Ba
lemma Tr:E 469878528 4095 4:=G 0x120638c698 Ca
lemma q5L:E 688036457 4095 6:=G 0x130630700960a3d20130d56d64582d915b75c G7
lemma q5M:E 47983020800 4095 5:=G 0x13823c34442ca75c8e2 Go
lemma q5N:E nq 4095 8:=G 0x18008c388484538c44f69875b09e Bi
lemma q5O:E 738200364 4095 4:=G 0x12062ca08c0cf15069875c Ca
lemma q5P:E 872628276 4095 4:=G 0x108614910a38c44f69875b Ca
lemma q5Q:E lj 4095 7:=b6 fu [(469878528,5),(738200364,5),(872628276,5)]  (T Lj) (B Tr (B q5O (B q5P N)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wV:J fs (H 2045) 11 []:=V ff [(233016,8)] [] (T n0) (B Pd N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:J fs (H 3581) 11 [eu]:=V ff [(956305017,9)] [eu] (T n0) (B q5v N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wX:J fs (H 3069) 11 [ex,eu]:=V ff [(104025,8)] [ex,eu] (T n0) (B Ng N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wY:J fs (H 3837) 11 [ey,ex,eu]:=V ff [(66521665405,11)] [ey,ex,eu] (T n0) (B (O 3837 Hw rfl) N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wZ:J fs (H 4029) 11 [fg,ey,ex,eu]:=V ff [(419534425,9)] [fg,ey,ex,eu] (T n0) (B (O 4029 Sh rfl) N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xA:J fs (H 4093) 11 [fk,fg,ey,ex,eu]:=V ff [(ir,6),(ju,6),(ra,6),(49073359725,9),(p7,5),(166440,5),(lw,5),(99864,5),(37449,5),(lj,9),(rt,9),(47982840620,7),(822287473,7)] [fk,fg,ey,ex,eu] (T n0) (B (O 4093 M3 rfl) (B (O 4093 S9 rfl) (B (O 4093 Qa rfl) (B (O 4093 Bo rfl) (B T9 (B Tf (B Ip (B Ir (B q5w (B Hr (B (O 4093 Bj rfl) (B (O 4093 Qb rfl) (B (O 4093 Id rfl) N)))))))))))))
lemma xB:J fs (H 4093) 11 [fg,ey,ex,eu]:=Z fk fs 11 4093 4029 [fg,ey,ex,eu] wZ xA
lemma xC:J fs (H 4093) 11 [ey,ex,eu]:=Z fg fs 11 4093 3837 [ey,ex,eu] wY xB
lemma xD:J fs (H 4093) 11 [ex,eu]:=Z ey fs 11 4093 3069 [ex,eu] wX xC
lemma xE:J fs (H 4093) 11 [eu]:=Z ex fs 11 4093 3581 [eu] wW xD
lemma fJ:J fs (H 4093) 11 []:=Z eu fs 11 4093 2045 [] wV xE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:J fs (H 4079) 11 [4032]:=V ff [(fy,10),(nq,10)] [4032] (T n0) (B Sn (B q5x N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:J fs (H 4091) 11 [et,4032]:=V ff [(ly,11),(ov,11)] [et,4032] (T n0) (B q5z (B q5A N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:J fs (H 4094) 11 [fa,et,4032]:=V ff [(gm,9),(lm,10)] [fa,et,4032] (T n0) (B t1 (B Bx N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:J fs (H 4063) 11 [63,fa,et,4032]:=V ff [(nu,9),(ov,11)] [63,fa,et,4032] (T n0) (B q5B (B q5J N))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:J fs (H 2047) 11 [ev,63,fa,et,4032]:=V ff [(ou,10)] [ev,63,fa,et,4032] (T n0) (B Ob N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:J fs (H 3071) 11 [eu,ev,63,fa,et,4032]:=V ff [(fy,10)] [eu,ev,63,fa,et,4032] (T n0) (B Am N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:J fs (H 3583) 11 [ey,eu,ev,63,fa,et,4032]:=V ff [(ou,10)] [ey,eu,ev,63,fa,et,4032] (T n0) (B q5K N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:J fs (H 3839) 11 [ex,ey,eu,ev,63,fa,et,4032]:=V ff [(nu,9)] [ex,ey,eu,ev,63,fa,et,4032] (T n0) (B Ay N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:J fs (H 4031) 11 [fg,ex,ey,eu,ev,63,fa,et,4032]:=V ff [(gm,9)] [fg,ex,ey,eu,ev,63,fa,et,4032] (T n0) (B o4 N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:J fs (H 4095) 11 [fk,fg,ex,ey,eu,ev,63,fa,et,4032]:=V ff [(mu,6),(ju,6),(jk,6),(fy,9),(gc,9),(sp,9),(ir,6),(ml,6),(sw,6),(uq,6),(rt,9),(419534400,5),(469878528,5),(nz,8),(30534534940,6),(688036457,7),(ky,7),(47983020800,6),(nq,9),(lj,8)] [fk,fg,ex,ey,eu,ev,63,fa,et,4032] (T n0) (B Uj (B S9 (B t4 (B Bi (B M0 (B Hg (B M3 (B Hb (B v6 (B Av (B Bj (B Ca (B Tr (B Mk (B Go (B q5L (B n6 (B q5M (B q5N (B q5Q N))))))))))))))))))))
lemma fV:J fs (H 4095) 11 [fg,ex,ey,eu,ev,63,fa,et,4032]:=Z fk fs 11 4095 4031 [fg,ex,ey,eu,ev,63,fa,et,4032] fT fU
lemma fW:J fs (H 4095) 11 [ex,ey,eu,ev,63,fa,et,4032]:=Z fg fs 11 4095 3839 [ex,ey,eu,ev,63,fa,et,4032] fS fV
lemma fX:J fs (H 4095) 11 [ey,eu,ev,63,fa,et,4032]:=Z ex fs 11 4095 3583 [ey,eu,ev,63,fa,et,4032] fR fW
lemma fY:J fs (H 4095) 11 [eu,ev,63,fa,et,4032]:=Z ey fs 11 4095 3071 [eu,ev,63,fa,et,4032] fQ fX
lemma fZ:J fs (H 4095) 11 [ev,63,fa,et,4032]:=Z eu fs 11 4095 2047 [ev,63,fa,et,4032] fP fY
lemma gB:J fs (H 4095) 11 [63,fa,et,4032]:=Z ev fs 11 4095 4063 [63,fa,et,4032] fN fZ
lemma gC:J fs (H 4095) 11 [fa,et,4032]:=Z 63 fs 11 4095 4094 [fa,et,4032] fM gB
lemma gD:J fs (H 4095) 11 [et,4032]:=Z fa fs 11 4095 4091 [et,4032] fL gC
lemma gE:J fs (H 4095) 11 [4032]:=Z et fs 11 4095 4079 [4032] fK gD
lemma gF:J fs (H 4095) 11 []:=Z 4032 fs 11 4095 4093 [] fJ gE
lemma q5R:E fs 4095 11:=d0 gF
lemma q5S:E 721599211 4095 8:=G 0x13403024433c41d21942d525665865a75b75c05e360161462 Bb
lemma q5T:E ud 4095 7:=G 0x168750a38b74d5d07136df2605623e3 Bz
lemma q5U:E 42540466215 4095 8:=G ri Hu
lemma q5V:E 49085153325 4095 8:=G 0x10c16126d369475755985f q5U
lemma q5W:E 31632654336 4095 6:=G 0x148650758954a78c80d88f85069971b M2
lemma xF:J fd (H 2015) 14 (H 2015):=f0 es eh  (T d7) (B (O 2015 Fs rfl) N)
lemma xG:J fd (H 2031) 14 (H 2031):=f0 es [(gw,11)]  (T d7) (B My N)
lemma xH:J fd (H 2039) 14 (H 2039):=f0 es [(45812984448,11)]  (T d7) (B Nc N)
lemma xI:J fd (H 2043) 14 (H 2043):=f0 es [(nr,11)]  (T d7) (B Nh N)
lemma xJ:J fd (H 2045) 14 (H 2045):=f0 es [(p5,11)]  (T d7) (B Gf N)
lemma xK:J fd (H 2046) 14 (H 2046):=f0 es du  (T d7) (B Tz N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xL:J fd (H 2047) 14 (H 2047):=E9 es [(lr,9),(td,10),(gg,10),(lq,10),(1040445374,11),(ou,10),(so,10),(801042479,11)]  (T d7) (B Gg (B Nr (B Nt (B q1c (B q1h (B Ob (B q1j (B q1q N))))))))
lemma xM:J fd (H 3039) 14 (H 3039):=f0 es [(58902408630,13)]  (T d7) (B (O 3039 q1r rfl) N)
lemma xN:J fd (H 3055) 14 (H 3055):=f0 es [(fl,11)]  (T d7) (B q1s N)
lemma xO:J fd (H 3063) 14 (H 3063):=f0 es [(33814218719,13)]  (T d7) (B q1B N)
lemma xP:J fd (H 3067) 14 (H 3067):=f0 es dv  (T d7) (B Fw N)
lemma xQ:J fd (H 3069) 14 (H 3069):=f0 es [(rp,11)]  (T d7) (B Gc N)
lemma xR:J fd (H 3070) 14 (H 3070):=f0 es [(gk,11)]  (T d7) (B Uk N)
abbrev Dq (d:ℕ) (s:e7):=!c6 fd gx ka es kf d s.ls s.pz s.ws
abbrev X0:List F:=g0 fd gx dl (H 3071)
abbrev Dr:List e7:=m2 fd es kf 13 ⟨0,AI os (f3 X0),X0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zn:(!g8 gx X0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:(Dr.take 3).all (Dq 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:(Dr.drop 3).all (Dq 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xS:J fd (H 3071) 14 (H 3071):=U7 (M:=fd) (target:=gx) (ngoal:=ka) (m60:=es) (guard:=kf) (binit:=os) (lanes:=dl) (A:=H 3071) (k:=11) (inpw:=X0) rfl (by decide +kernel) (B (O 3071 Gu rfl) (B Am (B C7 (B L8 (B (O 3071 Ov rfl) (B Oj (B (O 3071 Hi rfl) (B R6 (B (O 3071 Bf rfl) (B Gk (B Bg (B Gr (B Nx (B Pc (B Bd (B q1R (B q1S (B q1X (B q26 (B (O 3071 Hm rfl) (B (O 3071 Pl rfl) (B (O 3071 Hn rfl) (B Nq (B (O 3071 S8 rfl) (B (O 3071 Ho rfl) (B (O 3071 G7 rfl) N)))))))))))))))))))))))))) Zn (I9 Dr (Dq 13) 3 Ym Yn)
lemma xT:J fd (H 3551) 14 (H 3551):=f0 es [(sy,11)]  (T d7) (B q2h N)
lemma xU:J fd (H 3567) 14 (H 3567):=f0 es [(sy,11)]  (T d7) (B q2i N)
lemma xV:J fd (H 3575) 14 (H 3575):=f0 es [(km,11)]  (T d7) (B Ud N)
lemma xW:J fd (H 3579) 14 (H 3579):=f0 es ej  (T d7) (B Pn N)
lemma xX:J fd (H 3581) 14 (H 3581):=f0 es [(km,11)]  (T d7) (B Iz N)
lemma xY:J fd (H 3582) 14 (H 3582):=f0 es ej  (T d7) (B q2j N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ:J fd (H 3583) 14 (H 3583):=E9 es [(kz,7),(ib,9),(pg,9),(61218226233,9),(ub,9),(11274987,9),(ks,9),(gv,10),(ju,6)]  (T d7) (B U4 (B R4 (B Po (B q2k (B q2l (B Pp (B Pq (B Pr (B (O 3583 S9 rfl) N)))))))))
lemma yA:J fd (H 3807) 14 (H 3807):=f0 es [(ll,11)]  (T d7) (B Ps N)
lemma yB:J fd (H 3823) 14 (H 3823):=f0 es [(66537652285,12)]  (T d7) (B Pu N)
lemma yC:J fd (H 3831) 14 (H 3831):=f0 es eg  (T d7) (B Ai N)
lemma yD:J fd (H 3835) 14 (H 3835):=f0 es [(gh,11)]  (T d7) (B Pv N)
abbrev y8 (d:ℕ) (s:e7):=!c6 fd gx ka es li d s.ls s.pz s.ws
abbrev X1:List F:=g0 fd gx dn (H 3837)
abbrev y9:List e7:=m2 fd es li 13 ⟨0,AI rf (f3 X1),X1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zo:(!g8 gx X1)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:(y9.take 1).all (y8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:((y9.drop 1).take 1).all (y8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:((y9.drop 2).take 3).all (y8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:((y9.drop 5).take 3).all (y8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:(y9.drop 8).all (y8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yE:J fd (H 3837) 14 (H 3837):=U7 (M:=fd) (target:=gx) (ngoal:=ka) (m60:=es) (guard:=li) (binit:=rf) (lanes:=dn) (A:=H 3837) (k:=11) (inpw:=X1) rfl (by decide +kernel) (B (O 3837 Hq rfl) (B (O 3837 Py rfl) (B (O 3837 Hr rfl) (B (O 3837 Ht rfl) (B (O 3837 Bl rfl) (B (O 3837 Hw rfl) (B Qg (B Qf (B Qh (B (O 3837 Hx rfl) (B (O 3837 Qj rfl) (B (O 3837 q2B rfl) (B (O 3837 q2D rfl) (B (O 3837 Ic rfl) (B (O 3837 Qd rfl) (B (O 3837 q2M rfl) (B (O 3837 q2N rfl) (B (O 3837 M4 rfl) (B (O 3837 q2O rfl) (B (O 3837 Hv rfl) (B (O 3837 Hs rfl) (B (O 3837 Bk rfl) N)))))))))))))))))))))) Zo (I9 y9 (y8 13) 1 Yo (j9 y9 (y8 13) 1 1 Yp (j9 y9 (y8 13) 2 3 Yq (j9 y9 (y8 13) 5 3 Yr Ys))))
lemma yF:J fd (H 3838) 14 (H 3838):=f0 es [(tg,11)]  (T d7) (B Qw N)
lemma yG:J fd (H 3839) 14 (H 3839):=f0 es [(gl,13)]  (T d7) (B q3L N)
lemma yH:J fd (H 3935) 14 (H 3935):=f0 es eh  (T d7) (B (O 3935 Fs rfl) N)
lemma yI:J fd (H 3951) 14 (H 3951):=f0 es [(64340623419,11)]  (T d7) (B q3M N)
lemma yJ:J fd (H 3959) 14 (H 3959):=f0 es [(45812812458,11)]  (T d7) (B Fy N)
lemma yK:J fd (H 3963) 14 (H 3963):=f0 es dv  (T d7) (B Fx N)
lemma yL:J fd (H 3965) 14 (H 3965):=f0 es [(ta,11)]  (T d7) (B q3N N)
lemma yM:J fd (H 3966) 14 (H 3966):=f0 es du  (T d7) (B Ue N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yN:J fd (H 3967) 14 (H 3967):=E9 es [(mh,8),(788721711,10),(lu,8),(46903767040,10),(mm,10),(ij,10),(gg,10),(ie,10),(11012778,6),(py,6)]  (T d7) (B q3O (B q3Q (B (O 3967 T2 rfl) (B q3S (B Ry (B Sa (B Sc (B Ak (B (O 3967 q41 rfl) (B (O 3967 Sd rfl) N))))))))))
lemma yO:J fd (H 3999) 14 (H 3999):=f0 es [(oh,12)]  (T d7) (B Se N)
lemma yP:J fd (H 4015) 14 (H 4015):=f0 es [(oi,11)]  (T d7) (B Sf N)
lemma yQ:J fd (H 4023) 14 (H 4023):=f0 es eg  (T d7) (B Ge N)
lemma yR:J fd (H 4027) 14 (H 4027):=f0 es [(gc,11)]  (T d7) (B T3 N)
lemma yS:J fd (H 4029) 14 (H 4029):=f0 es [(pf,11)]  (T d7) (B Sg N)
lemma yT:J fd (H 4030) 14 (H 4030):=f0 es du  (T d7) (B Un N)
lemma yU:J fd (H 4031) 14 (H 4031):=f0 es [(ia,13)]  (T d7) (B q4g N)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yV:J fd (H 4063) 14 (H 4063):=E9 es [(ox,9),(60144451640,9),(55848419380,9),(kx,9),(jr,9),(lq,10)]  (T d7) (B Ax (B q4h (B Sj (B G2 (B T4 (B Sk N))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yW:J fd (H 4079) 14 (H 4079):=E9 es [(fo,11),(p3,8),(sk,9),(sv,5),(46903593707,11),(fy,10),(gk,10),(46892494891,10),(kl,9),(57797726208,7),(p5,10),(25082032128,7),(29444126427,11),(889409589,7),(503441280,7),(62174760960,8)]  (T d7) (B Qz (B (O 4079 Z9 rfl) (B (O 4079 S6 rfl) (B q4i (B (O 4079 Sm rfl) (B Sn (B As (B Gv (B L7 (B q4j (B So (B (O 4079 Sp rfl) (B q4l (B (O 4079 Sq rfl) (B (O 4079 Px rfl) (B (O 4079 S8 rfl) N))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yX:J fd (H 4087) 14 (H 4087):=E9 es [(20724843731,9),(rp,9),(58902183990,9),(gg,9),(fp,10),(mm,10),(64440241980,10),(lx,10),(ks,9),(p5,10),(31146116957,10),(59993190455,12),(pw,5),(42540466176,7),(kp,6),(25087967232,7),(954207800,7),(7604061,7),(lp,7)]  (T d7) (B Oi (B (O 4087 In rfl) (B (O 4087 Bv rfl) (B (O 4087 Gs rfl) (B Bt (B Sr (B Io (B Su (B Sv (B q4n (B q4o (B (O 4087 q4x rfl) (B Iq (B (O 4087 q4y rfl) (B (O 4087 N5 rfl) (B (O 4087 q4z rfl) (B (O 4087 q4B rfl) (B q4C (B (O 4087 L0 rfl) N)))))))))))))))))))
lemma yY:J fd (H 4091) 14 (H 4091):=f0 es [(gy,13)]  (T d7) (B q4N N)
abbrev E6 (d:ℕ) (s:e7):=!c6 fd gx ka es lh d s.ls s.pz s.ws
abbrev X2:List F:=g0 fd gx dm (H 4093)
abbrev E7:List e7:=m2 fd es lh 13 ⟨0,AI rb (f3 X2),X2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:(!g8 gx X2)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:(E7.take 3).all (E6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yu:((E7.drop 3).take 3).all (E6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:((E7.drop 6).take 6).all (E6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:(E7.drop 12).all (E6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yZ:J fd (H 4093) 14 (H 4093):=U7 (M:=fd) (target:=gx) (ngoal:=ka) (m60:=es) (guard:=lh) (binit:=rb) (lanes:=dm) (A:=H 4093) (k:=11) (inpw:=X2) rfl (by decide +kernel) (B (O 4093 Hn rfl) (B q4O (B Ta (B q4Q (B (O 4093 M4 rfl) (B Ag (B L6 (B (O 4093 Ic rfl) (B Tc (B q4U (B (O 4093 q4X rfl) (B (O 4093 q5a rfl) (B (O 4093 Sy rfl) (B (O 4093 Tj rfl) (B Qj (B (O 4093 Tk rfl) (B (O 4093 Be rfl) (B (O 4093 Td rfl) (B (O 4093 Hf rfl) (B (O 4093 Bk rfl) (B (O 4093 Id rfl) (B (O 4093 Hu rfl) (B (O 4093 Bz rfl) N))))))))))))))))))))))) Zp (I9 E7 (E6 13) 3 Yt (j9 E7 (E6 13) 3 3 Yu (j9 E7 (E6 13) 6 6 Yv Yw)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zA:J fd (H 4094) 14 (H 4094):=E9 es [(lc,9),(pj,9),(tb,9),(11814044363,9),(mb,9),(io,10),(lq,10)]  (T d7) (B L4 (B q5b (B q5c (B Tl (B Up (B q5d (B q5e N)))))))
abbrev f8 (d:ℕ) (s:e7):=!c6 fd gx ka es gn d s.ls s.pz s.ws
abbrev O9:List F:=[⟨63,0x3ffffffc0000000000000000000ffff,0x7001c001c003c001c001c003c001c001c0038007001c000000010104004100104081011e0f,0x3ffffffc0000000000000000000e1f0,0x7001c001c003c001c001c003c001c001c0038007001fffffffc1010400410010408101e1f0,0x7001c001c003c001c001c003c001c001c0038007001c000000010104004100104081010000,jh,0,jh,0x1001000001000001000001040040040040040000041040041001041041041041041041041040000041040001001⟩,⟨4032,0xfffc000000000000000000000000ff0000,0xf801e001e003c001e003e003c001e001e003c00780000007803c002081080042081023e2010,0xfffc000000000000000000000000c10000,0xf801e001e003c001e003e003c001e001e003c0078fffc007803c00208108004208102c12010,0xf801e001e003c001e003e003c001e001e003c00780000007803c00208108004208102002010,jl,0,jl,0x40000001001041000001040041040041001041040040000040041000001001041000041001001000041000040040⟩,⟨0x3f000,0x3fffffff0000000000000000000000003fff000000,0x7000e001e001c001e001c001c001e001e00000000000e003801c020400200208001e3c404020,0x3fffffff00000000000000000000000021c3000000,0x7000e001e001c001e001c001c001e001e03fffffff00e003801c0204002002080021c3404020,0x7000e001e001c001e001c001c001e001e00000000000e003801c020400200208000000404020,jo,0,jo,0x40040040041041000041040040041041041040041041001040040041040001001041041041001041000041040040⟩,⟨0xfc0000,0x3fffffffffffc000000000000000000000000000ffffc000000000,0x18003000e000e000e00060000000000000001c0038003001c0060040800000471c70000800040,0x3fffffffffffc0000000000000000000000000008e38c000000000,0x18003000e000e000e0006003fffffffffffc1c0038003001c006004080000048e38c000800040,0x18003000e000e000e00060000000000000001c0038003001c0060040800000400000000800040,jv,0,jv,0x41001041040041041041041001040001001001041000041041041000041040040041001001041041001040040001⟩,⟨0x3f000000,0x3fffffffffffc00000000000000000000000000000000003ffff00000000000000,0xe000c0030000000000000000e000e0006000e000c001c00e00180001011c73800080040000080,0x3fffffffffffc0000000000000000000000000000000000238c700000000000000,0xe000c0030003fffffffffffce000e0006000e000c001c00e0018000101238c700080040000080,0xe000c0030000000000000000e000e0006000e000c001c00e00180001010000000080040000080,ji,0,ji,0x1040000041001041040041041041041041041041041041001041041041040001000000040041041040041041040⟩,⟨0xfc0000000,0xfffffffffffc000000000000000000000000000000000000000003ffffc000000000000000000,0x30003000380030003000380030007000e00300060038e0e2080082002000008100,0xfffffffffffc00000000000000000000000000000000000000000071f1c000000000000000000,0xffffffffffff0003000380030003000380030007000e003000600071f1e080082002000008100,0x30003000380030003000380030007000e003000600000002080082002000008100,jf,0,jf,0x41041041041041041001000001000000000001041040041041041000041040041040040041041041001001001⟩,⟨0x41041041,0x7ffc000000000000000000001ff,0x29085221222124412220a42124412220a221244148825212488000820204108104102040201f0,0x7ffc0000000000000000000000f,0x29085221222124412220a42124412220a22124414882521248fffc8202041081041020402000f,0x29085221222124412220a42124412220a22124414882521248800082020410810410204020000,jg,0,jg,0x1001000000000040040041001041040040040040040040040001041041041041041001041040000040040001001⟩,⟨0x82082082,0x3fffc00000000000000000003fffc0007fff00000000000000fc0000000fc07f000000,0x4011804400000084004400444084404400004088000080440108040001c82100008c043040201,0x3fffc00000000000000000003fffc0007fff00000000000000e000000007003c000000,0x40118047fffc00840044004440844047fffc408ffff08044010804000e082100007003c040201,0x40118044000000840044004440844044000040880000804401080400000821000000000040201,jw,0,jw,0x41040000000041001001040041041000001041001001041041041041041041041000041000001001001041041041⟩,⟨0x104104104,0xfffc00000000000000000000000000000000000000000000000ff00000000000000000000,0x92220002444449084488488889088488444489109111248892124801f01042020820408080402,0xfffc00000000000000000000000000000000000000000000000e000000000000000000000,0x9222fffe44444908448848888908848844448910911124889212480e001042020820408080402,0x92220002444449084488488889088488444489109111248892124800001042020820408080402,je,0,je,0x41041041001041001001000001001041001000041041041040040000040000040000040041040041001000001⟩,⟨0x208208208,0xffff0000000000000003fffc0000000000000000000fffc0000003f0000003f00000000ff0000,0x2408880890108810000010100810080810202020000120048070000000741040810c10804,0xffff0000000000000003fffc0000000000000000000fffc0000003800000038000000003e0000,0xffff2408880890108813fffc1010081008081020202fffc1200483800000038410408103e0804,0x2408880890108810000010100810080810202020000120048000000000041040810000804,jm,0,jm,0x40000001041040040040041041000041001041040041041041041001041001041001041041041041041000041040⟩,⟨0x410410410,0x3fffc00000003fffc0003fff800000000000000000000fc003f03f80000000,0x44009000920220000101120220000100900002024401200420110404008c002302180101008,0x3fffc00000003fffc0003fff80000000000000000000070001c01e00000000,0x44009000920223fffd01120223fffd0093fffa0244012004201104040070001c01e00101008,0x440090009202200001011202200001009000020244012004201104040000000000000101008,jj,0,jj,0x1040041001041041041040041041041041001041041000041040041001041041041040041040041000041000040⟩,⟨0x820820820,0x3fffc00000003fffc0000000000000000003fff800000003f000fc00000000fe00,0x480090011000002110212000002110211020204040808000041220808230008c00102020e000,0x3fffc00000003fffc0000000000000000003fff800000001c00070000000001e00,0x48009001103fffe11021203fffe1102110202040408083fffc12208081c00070001020201e00,0x4800900110000021102120000021102110202040408080000412208080000000001020200000,jn,0,jn,0x40001040040041001041041040040041041040041041041041041041040000000041041001001041041041041001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:O9=g0 fd gx dk (H 4095):=by decide +kernel
abbrev f9:List e7:=m2 fd es gn 13 ⟨0,AI jd (f3 O9),O9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:(!g8 gx O9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:(f9.take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:((f9.drop 1).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:((f9.drop 2).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:((f9.drop 3).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:((f9.drop 4).take 5).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zc:((f9.drop 9).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zd:((f9.drop 10).take 2).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:((f9.drop 12).take 5).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:((f9.drop 17).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:((f9.drop 18).take 2).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:((f9.drop 20).take 6).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:((f9.drop 26).take 3).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:((f9.drop 29).take 5).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:((f9.drop 34).take 1).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:((f9.drop 35).take 24).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:(f9.drop 59).all (f8 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zB:J fd (H 4095) 14 (H 4095):=U7 (M:=fd) (target:=gx) (ngoal:=ka) (m60:=es) (guard:=gn) (binit:=jd) (lanes:=dk) (A:=H 4095) (k:=11) (inpw:=O9) Zq (by decide +kernel) (B C6 (B G6 (B Fm (B M4 (B G3 (B Gt (B q5f (B Bo (B Hi (B S6 (B Hx (B Bb (B In (B M0 (B M9 (B Is (B Tm (B Tj (B q5g (B Tn (B To (B Hf (B Hn (B q5h (B q5j (B Ov (B Sm (B q5n (B Ij (B q5t (B q5u (B Rx (B Sl (B q5R (B L0 (B Ho (B Tk (B q5S (B Bp (B Sq (B q5T (B Bj (B Sp (B Ic (B G7 (B Hm (B q5V (B Qs (B Bz (B S8 (B Bv (B q5W (B Tp (B Bf (B Hv (B Rj (B D5 (B N5 (B Mi (B T0 (B Gm (B Sd N)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) Zr (I9 f9 (f8 13) 1 Yx (j9 f9 (f8 13) 1 1 Yy (j9 f9 (f8 13) 2 1 Yz (j9 f9 (f8 13) 3 1 Za (j9 f9 (f8 13) 4 5 Zb (j9 f9 (f8 13) 9 1 Zc (j9 f9 (f8 13) 10 2 Zd (j9 f9 (f8 13) 12 5 Ze (j9 f9 (f8 13) 17 1 Zf (j9 f9 (f8 13) 18 2 Zg (j9 f9 (f8 13) 20 6 Xr (j9 f9 (f8 13) 26 3 Xs (j9 f9 (f8 13) 29 5 Xt (j9 f9 (f8 13) 34 1 Xu (j9 f9 (f8 13) 35 24 Xv Xw)))))))))))))))
abbrev Lt:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev aP:List F:=g0 fd gx [] C1
abbrev aG:List (List F):=aP.sublists.filter (fun l=>l5 fd [] l&&j4 es 0 0 14 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:aG.all (fun l=>Lt.any (fun m=>l.map F.tt==b7 m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:C1.all (fun x=>(AE x fd==x)&&(x != 0)&&(x != fd))=true:=by decide +kernel
theorem Vi {m:ℕ} (h:J fd (b7 m) 14 (b7 m)) (zs:List ℕ)
  (hk:zs.length ≤ 14) :
  ¬q1 (c9 fd) (e6 fd) gx 0 zs (b7 m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ b7 m):x&&&fd=x/\x≠0/\x≠fd:=by
  have hp:=List.all_eq_true.mp Wt x (Zh C1 m x hx)
  simpa [Bool.and_eq_true,f6,and_assoc] using hp
 apply h zs (b7 m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Zz
  (every:∀ m ∈ Lt,J fd (b7 m) 14 (b7 m)):Ds fd 14:=by
 apply Wp
 apply d0
 have chk:m8 fd gx ka es 0 0 14 []=true:=by decide +kernel
 apply Yf (V3 (A:=C1) chk) N
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Zi l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Vi (every m hm) zs hz hp
lemma Zt:Ds fd 14:=Zz (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xF (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xG (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xH (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xI (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xJ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xK (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xL (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xM (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xN (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xO (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xP (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xQ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xR (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xS (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xT (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xU (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xV (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xW (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xX (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xY (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) xZ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yA (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yB (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yC (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yD (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yE (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yF (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yG (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yH (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yI (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yJ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yK (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yL (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yM (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yN (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yO (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yP (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yQ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yR (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yS (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yT (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yU (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yV (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yW (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yX (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yY (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) yZ (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) zA (B (P:=fun m:ℕ=>J fd (b7 m) 14 (b7 m)) zB N)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ep g) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15985091105:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g7 e5 (Iu e5) (d6 z4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aU i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d6 z4 i=0
      . exact Or.inl hx0
      . by_cases hx1:d6 z4 i=e5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zx Mc (Nat.le_of_not_lt h))
 have hfin:d6 (Q9 C.gates z4) C.output=g1:=by
  rw [← aT,d6,aD,List.map_map]
  congr 1;unfold z4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=La (aO C.gates hF Cv.1 Cv.2.1 12 z4 (Iu e5) Mc gI hinv C.output hfin) hs
 rw [← Cv.2.2] at hb
 exact Zt hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem zD (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15985091105:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125450__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def Er:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,7]⟩,⟨.or,[5,11]⟩,⟨.or,[10,12]⟩,⟨.or,[8,12]⟩,⟨.or,[6,11]⟩,⟨.or,[3,9]⟩,⟨.or,[10,13]⟩,⟨.or,[15,17]⟩,⟨.or,[1,14]⟩,⟨.or,[2,17]⟩,⟨.and,[0,16]⟩,⟨.and,[20,21]⟩,⟨.or,[22,23]⟩,⟨.and,[18,19]⟩,⟨.or,[24,25]⟩],26⟩
theorem zC:PEqualNP.MetaComplexity.FanInTwo Er:=by
 intro g hg
 simp only [Er,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125450__k15_aux
open PEqualNP.Outside.V_meta_125450__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125450__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Er, zC, ?_, ?_, ?_⟩, fun C hb hrb hr => zD C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
