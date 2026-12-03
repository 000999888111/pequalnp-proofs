import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
namespace PEqualNP.Outside.V_meta_124749__k15_aux
open Bool renaming rec → qaa, false_eq_true → qab, or_eq_true → qac, and_eq_true → qai, and_left_comm → qbd, and_self → qbg, toNat_true → qbi, and_assoc → qbj, or_true → qbn
open Or renaming inr → qad, inl → qae
open List renaming any_append → qaf, getElem_mem → qaj, length_map → qal, length_cons → qam, map_cons → qaq, mem_cons_of_mem → qay, rec → qaz, any_nil → qaD, all_eq_true → qaE, mem_filter → qaF, toFinset_cons → qaG, eq_nil_of_length_eq_zero → qaI, range → qaK, sum_cons → qaN, mem_append → qaO, any_map → qaT, mem_cons → qaU, cons_append → qaY, getD_cons_zero → qaZ, getD_cons_succ → qba, mem_map → qbc, any_eq_false → qbe, mem_flatMap → qbf, nil_append → qbh
open Finset renaming insert_subset_insert → qag, card_singleton → qak, mem_insert_of_mem → qan, mem_insert_self → qao, card_union_le → qap, card_insert_le → qas, subset_union_right → qaB, mem_singleton_self → qaC, insert_eq_of_mem → qaJ, disjoint_empty_right → qaL, mem_image_of_mem → qaR, filter_insert → qaV, mem_union → qaW, empty_subset → qbb
open Nat renaming shiftRight → qah, div_lt_of_lt_mul → qar, and_self → qat, rec → qau, pow_succ → qav, mul_comm → qaw, le_of_not_lt → qax, lt_of_succ_lt_succ → qaA, zero_lt_succ → qaH, zero_testBit → qaM, testBit_mod_two_pow → qaP, testBit_div_two_pow → qaQ, or_zero → qaS, succ_lt_succ → qaX, pow_mul → qbk, xor_assoc → qbl, sub → qbm, mul → qbo
noncomputable section
open Nat (beq_eq ble_eq)
lemma ac:(!true)=false:=rfl
lemma ad:(!false)=true:=rfl
lemma ae(b:Bool):(true&&b)=b:=Bool.true_and b
lemma af(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ag(b:Bool):(true||b)=true:=Bool.true_or b
lemma ah(b:Bool):(false||b)=b:=Bool.false_or b
lemma ai(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aj(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma ak(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma al(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma an(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma ao(b:Bool):(b&&false)=false:=Bool.and_false b
lemma ap{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma aq{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ar(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma au(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma aw{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma aF{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma aN{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bc{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bd{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(t:Finset α)(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma be{α:Type*}[DecidableEq α]{a:α}(s:Finset α){t:Finset α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bf{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bg(a b c:ℕ):(a|||b)|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bh(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bi(b:Bool):(b||false)=b:=Bool.or_false b
lemma bj{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃a∈l,p a=true:=List.any_eq_true
lemma bk{α β γ:Type*}{f:β->γ}{g:α->β}:f∘g=fun x=>f (g x):=rfl
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j8:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j8 k (nu - 1) (insert z av))
def l8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l8 u (un - 1) (insert z av0) av)
def Fb (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p8 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A e:Finset α,Fb bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i5:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p8 bop uop false s z s'/\i5 nu zs s') \/
   (0 < nu/\p8 bop uop true s z s'/\i5 (nu - 1) zs s')
variable {bop uop goal}
lemma D5 {k nu1 nu2:ℕ} {av:Finset α} (h:j8 bop uop goal k nu1 av) (e:nu1<=nu2) : j8 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact qae (ih skip e)
  . exact qad (qae ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact qad (qad ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma Q5 {k n nu1 nu2:ℕ} {av:Finset α} (h:j8 bop uop goal k nu1 av) (f:k<=n) (e:nu1<=nu2):j8 bop uop goal n nu2 av:=by
 have h1:j8 bop uop goal k nu2 av:=D5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact qae ih
lemma F8 {k nu:ℕ} {av1 av2:Finset α} (h:j8 bop uop goal k nu av1) (e:av1 ⊆ av2) : j8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact qae (ih skip e)
  . exact qad (qae ⟨a,e ha,b,e hb,i,z,hz,ih tail (qag z e)⟩)
  . exact qad (qad ⟨f,a,e ha,z,hz,ih tail (qag z e)⟩)
lemma W5 {u un:ℕ} {av0 av1 av2:Finset α} (h:l8 bop uop u un av0 av1) (e:av2 ⊆ av1):l8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact qae (ih skip)
  . exact qad (qae ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact qad (qad ⟨f,a,ha,z,hz,ih tail⟩)
lemma Ea {u un m mn:ℕ} {av0 av:Finset α} (hr:l8 bop uop u un av0 av) (hb:j8 bop uop goal m mn av) : j8 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using D5 (F8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact qae (ih skip)
  . exact qad (qae ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact qad (qad ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
lemma Dk {u un:ℕ} {av0 av:Finset α} (h:l8 bop uop u un av0 av) : l8 bop uop (u+1) un av0 av:=qae h
lemma Dm {u un:ℕ} {av0 av:Finset α} (h:l8 bop uop u un av0 av) {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) : l8 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact qad (qae ⟨a,h ha,b,h hb,i,z,hz,qag z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact qae (ih skip)
  . exact qad (qae ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact qad (qad ⟨e,x,hx,w,hw,ih tail⟩)
lemma Dn {u un:ℕ} {av0 av:Finset α} (h:l8 bop uop u un av0 av) {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) : l8 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact qad (qad ⟨qaH un,a,h ha,z,hz,qag z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact qae (ih skip)
  . exact qad (qae ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact qad (qad ⟨qaH un,x,hx,w,hw,by simpa [f] using ih tail⟩)
lemma Di {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool} (hr:l8 bop uop u un av0 s) (hs:p8 bop uop isU s z s') : l8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ qaB
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ bd _ (by simp);have hb:b ∈ s:=e ▸ bd _ (by simp);simpa using W5 (Dm hr ha hb j hz) (qag z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ bd _ (by simp);simpa using W5 (Dn hr ha hz) (qag z f)
lemma Dj {nu1 nu2:ℕ} {zs:List α} {s:Finset α} (h:i5 bop uop goal nu1 zs s) (i:nu1<=nu2) : i5 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',qae ⟨f,ih e i⟩⟩
  . exact ⟨s',qad ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dy {k nu:ℕ} {av:Finset α} (h:j8 bop uop goal k nu av) : ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i5 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,Nat.le_succ_of_le f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((qaJ hh) ▸ ht)
      let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       qae ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,Dj l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((qaJ hh) ▸ ht)
      let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       qad ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
lemma De {nu:ℕ} {zs:List α} {s:Finset α} (h:i5 bop uop goal nu zs s) : j8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact qaC goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=qag z (e ▸ qaB);rcases k with ⟨a,b,m,rfl,hz⟩
    exact qad (qae ⟨a,e ▸ bd _ (by simp),
     b,e ▸ bd _ (by simp),m,z,hz,F8 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=qag z (e ▸ qaB);rcases k with ⟨a,rfl,hz⟩;exact qad (qad ⟨l,a,e ▸ bd _ (by simp),z,hz,F8 hb i⟩)
lemma n3 {nu:ℕ} {zs:List α} {s:Finset α} (h:i5 bop uop goal nu zs s) : s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=ih j;rw [bc i] at ht;have hu:=qap ({a,b}:Finset α) e;have h1:=qas a {b};simp only [qak] at h1;simp only [qam];omega
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=ih j;rw [bc i] at ht;have hu:=qap ({a}:Finset α) e;simp only [qak,qam] at hu ⊢;omega
lemma Vb (D:α->Prop) (hd:D goal) (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (i:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {zs:List α} {s:Finset α} (h:i5 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,bd _ (by simp),i a w hz hD⟩
    . exact ⟨w,be _ hw,hD⟩
lemma Vc (D:α->Prop) (hd:D goal) (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {zs:List α} {s:Finset α} (h:i5 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
lemma X1 (D:α->Prop) (hd:D goal) (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {zs:List α} {s:Finset α} (h:i5 bop uop goal nu zs s) (hc:s.card=zs.length+1) : ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=n3 j;rw [bc i] at ht;have hu:=qap ({a,b}:Finset α) e;have h1:=qas a {b};simp only [qak] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [bc i];simp only [qam] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=n3 j;rw [bc i] at ht;have hu:=qap ({a}:Finset α) e;simp only [qak,qam] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def J0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A e:Finset ℕ,Fb bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ e/\s'=insert z e
def m1:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J0 bop uop false ls s z s'/\m1 nu z zs s') \/
   (0 < nu/\J0 bop uop true ls s z s'/\m1 (nu - 1) z zs s')
variable {bop uop goal}
lemma m8 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m1 bop uop goal nu ls zs s) : i5 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',qae ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',qad ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
lemma Vh {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m1 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) : m1 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ be _ hm);have ht:=n3 (m8 j);rw [bc i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=qap ({a,b}:Finset ℕ) e;have h1:=qas a {b};simp only [qak] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [bc i];rw [hs] at hc;simp only [qam] at hc;omega
    exact ⟨insert z e,qae ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ be _ hm);have ht:=n3 (m8 j);rw [bc i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=qap ({a}:Finset ℕ) e;rw [hs] at hc;simp only [qak,qam] at hu hc;omega
lemma Wj {isU1 isU2:Bool} {s0 s1 g8:Finset ℕ} {z1 z2:ℕ} (h1:p8 bop uop isU1 s0 z1 s1) (h2:p8 bop uop isU2 s1 z2 g8) (v:¬ J0 bop uop isU2 z1 s1 z2 g8) : (∃ s' ⊆ s0,p8 bop uop isU1 s' z1 g8) \/ (z2 < z1/\∃ sm,p8 bop uop isU2 s0 z2 sm/\p8 bop uop isU1 sm z1 g8):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ qao _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (qad (qae hm))
 have z0:z2 < z1:=by
  have hle:z2<=z1:=qax (fun h=>o (qad (qad h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ qao _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ be _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [az,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ qan hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right qaB
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ qaB)) hm)
   . ext x;simp only [qaW,az];constructor
     . rintro (h | h)
       . exact qae h
       . exact qad (qad h)
     . rintro (h | rfl | h)
       . exact qae h
       . exact qae p
       . exact qad h
   . rw [u,f,Finset.insert_comm]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [qaW];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ qaB)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,Finset.insert_comm]
def G4:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G4 xs ys)
 | _,_=>False
lemma Vg (pfx:List ℕ) {xs ys:List ℕ} (h:G4 xs ys) : G4 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact qad ⟨rfl,ih⟩
lemma Wv:∀ (t:ℕ) (P:List ℕ->Prop), (∃ xs,xs.length=t/\P xs) -> ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G4 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=qaI f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [qaI j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,succ.inj j,m⟩
   . exact h yt (succ.inj j) m hlex'
def q6 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p8 bop uop false s0 z sm/\q6 bop uop un zs sm s) \/
   (0 < un/\p8 bop uop true s0 z sm/\q6 bop uop (un - 1) zs sm s)
lemma Vu {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g8:Finset ℕ} (h1:q6 bop uop u1 p s0 s1) (h2:q6 bop uop u2 q s1 g8) : q6 bop uop (u1+u2) (p++q) s0 g8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,qae ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,qad ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Wk {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g8:Finset ℕ} {z:ℕ} (h1:q6 bop uop un p s0 s1) (h2:p8 bop uop isU s1 z g8) : q6 bop uop (un+isU.toNat) (p++[z]) s0 g8:=by
 apply Vu h1
 cases isU with
 | false=>exact ⟨g8,qae ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g8,qad ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Uu {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ} (h1:q6 bop uop u1 p s0 s1) (h2:i5 bop uop goal u2 q s1) : i5 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,qae ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,qad ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Vd {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ} (j:s0 ⊆ av0) (h:q6 bop uop un p s0 s) : l8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g8:Finset ℕ),
   l8 bop uop u un0 av0 s1->q6 bop uop un1 p s1 g8 ->
   l8 bop uop (u+p.length) (un0+un1) av0 g8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Di hr i;have res:=ih (u+1) un0 un1 sm g8 (by simpa using hr') f;simpa [qam,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Di hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g8 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [qam,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Uw:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ), q6 bop uop un (L++[z1]) s_cur s -> ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ), u_prev+isU1.toNat=un/\q6 bop uop u_prev L s_cur s_prev/\p8 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [qbh] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [qbi];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,qae ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,qad ⟨qaH _,j,by simpa using f⟩⟩,i⟩
lemma Vs {i t:ℕ} {av0 s0:Finset ℕ} {f:List ℕ} (hs0:s0 ⊆ av0) (u:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i5 bop uop goal i zs s) (r:∀ ys,ys.length=t->(∃ s' ⊆ av0,i5 bop uop goal i ys s')->¬ G4 ys f) : ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ), un_pfx+nu_sfx<=i -> pfx++sfx=f -> f.length=t -> q6 bop uop un_pfx pfx s0 s -> i5 bop uop goal nu_sfx sfx s -> m1 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zd;exact zd
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum h n p zd
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl<=nu_sfx ->
    p8 bop uop isU2 s z2 s_next ->
    i5 bop uop goal nu_tl sfx s_next ->
    J0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    m1 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 k e
   have zf:J0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases zb:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp zb;subst hp;rcases k with ⟨A,zk,zq,hz,hs,hs'⟩;exact ⟨A,zk,zq,qae rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zb;simpa using this
     have zi:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zi]
     by_contra zo
     obtain ⟨isU1,u_prev,s_prev,hu_eq,m,zl⟩ :=
      Uw prev_rev.reverse un_pfx z1 s0 s (hp ▸ p)
     rcases Wj zl k zo with ⟨s',hs'sub,j⟩ | ⟨zr,sm,y,x⟩
     . have ze:l8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        W5 (Vd hs0 m) hs'sub
       have o:i5 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,qae ⟨j,by simpa using e⟩⟩
        | true=>exact ⟨s_next,qad ⟨by simp only [qbi];omega,j,by simpa using e⟩⟩
       have zj:j8 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using De o
       have za:j8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) i av0 :=
        D5 (Ea ze zj) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zm,zc⟩:=Dy za
       have zh:zs'.length < t:=by
        rw [<- h,hp] at n;simp only [length_append,qam,length_nil] at n;omega
       exact u zs' zh s_w zm zc
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have q:i5 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i5 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,qae ⟨x,by simpa using e⟩⟩
         | true=>exact ⟨s_next,qad ⟨by simp only [qbi];omega,x,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,qae ⟨y,by simpa using h1⟩⟩
        | true=>exact ⟨sm,qad ⟨by simp only [qbi];omega,y,by simpa using h1⟩⟩
       have z0:i5 bop uop goal i ys s0 :=
        Dj (Uu m q) (by omega)
       have z:ys.length=t:=by
        rw [<- h,hp] at n;simp only [ys,length_append,qam,length_nil] at n ⊢;omega
       have zp:G4 ys f:=by
        have zt:f=prev_rev.reverse++(z1::z2::sfx):=by rw [<- h,hp];simp
        rw [zt];exact Vg prev_rev.reverse (qae zr)
       exact r ys z ⟨s0,hs0,z0⟩ zp
   have hreach':q6 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Wk p k;have heq':(pfx++[z2])++sfx=f:=by simpa [ax] using h
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have l:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' n hreach' e;rw [hlast'] at l;exact ⟨zf,l⟩
  rcases zd with ⟨s_next,⟨k,e⟩ | ⟨zn,k,e⟩⟩
  . obtain ⟨zg,v⟩:=mk_step false nu_sfx s_next (by simp) k e;exact ⟨s_next,qae ⟨zg,v⟩⟩
  . obtain ⟨zg,v⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) k e;exact ⟨s_next,qad ⟨zn,zg,v⟩⟩
lemma Wn {k nu:ℕ} {av0:Finset ℕ} (h:j8 bop uop goal k nu av0) : ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,m1 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨n,r,s0,hs0,m⟩:=Dy h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i5 bop uop goal nu zs s :=
  ⟨n.length,n,rfl,s0,hs0,m⟩
 let t:=Nat.find l
 have p:t<=k:=le_trans (Nat.find_min' l ⟨n,rfl,s0,hs0,m⟩) r;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i5 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i5 bop uop goal nu zs s:=by
  intro zs u s hs o;exact Nat.find_min l u ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,i⟩ :=
  Wv t (fun xs=>∃ s ⊆ av0,i5 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ p,s,hs,?_⟩;have q:=Vs hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o;simpa using q
end Por
section Lists
lemma Ye {β:Type} (L:List β) (f:β->Bool) (c:ℕ) (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Yo {β:Type} (L:List β) (f:β->Bool) (s c:ℕ) (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Cy {β:Type} {L:List β} {f:β->Bool} {c:ℕ} (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ye L f c h1 h2
lemma F5 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ} (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true :=
 Yo L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
lemma Yg {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma P6 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α} (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) : ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bf hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ev {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) : ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [qaU] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,e,qae rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,e,qad rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,qae (by simp [h])⟩
      . exact ⟨x::l0,l1,e,qad (by simp [h])⟩
end Lists
section BitPacked
lemma i1 (a b:ℕ):land a b=a&&&b:=rfl
lemma i2 (a b:ℕ):lor a b=a|||b:=rfl
lemma q7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma e2 {α:Type} (f t:α) (c:Bool) :
  (qaa (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Q9 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- qbk]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n7 (x:ℕ):c5 x 0=x % 64:=by rw [Q9];simp
lemma n6 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by
 rw [Q9,Q9,Nat.div_div_eq_div_mul,qav,qaw]
lemma u0 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by
 unfold c5;apply aq;intro r;simp only [aj,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n8 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by
 unfold c5;apply aq;intro r;simp only [aj,ak,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma W6:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,c5 x l+c5 y l < 64) -> x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=qar (by simpa [qav,qaw] using hx);have hy':y/64 < 64^L:=qar (by simpa [qav,qaw] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n7] using e 0 (qaH L)
  have f:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l hl=>by
   simpa [n6] using e (l+1) (qaX hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [qav,qaw]
    omega
  . cases l with
    | zero=>rw [n7,n7,n7,i]
    | succ l=>rw [n6,n6,n6,j];exact h l (qaA hl)
lemma k8:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,c5 y l<=c5 x l) -> x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=qar (by simpa [qav,qaw] using hx);have hy':y/64 < 64^L:=qar (by simpa [qav,qaw] using hy);have h0:y % 64<=x % 64:=by simpa [n7] using j 0 (qaH L)
  have e:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l hl=>by
   simpa [n6] using j (l+1) (qaX hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64<=x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=qar (by simpa [qav,qaw] using ha);have hb':b/64 < 64^k:=qar (by simpa [qav,qaw] using hb);have hhd:b % 64<=a % 64:=by simpa [n7] using h 0 (qaH k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n6] using h (l+1) (qaX hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n7,n7,n7,i]
  | succ l=>rw [n6,n6,n6,m];exact f l (qaA hl)
def f3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f3 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma t7:∀ (L x:ℕ),x < 64^L -> (x&&&f3 L=f3 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f3]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=qar (by simpa [qav,qaw] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aq;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [aj,e,qaP,qaP]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ae];rw [<- aj,h]
       . simp [hr]
     . apply aq;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [aj,e,qaQ,qaQ,<- aj,h]
   . rintro ⟨hlo,hhi⟩
     apply aq;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [aj,e,qaP,qaP] at h1;simp only [hr,decide_true,ae] at h1;rw [aj];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [aj,e,qaQ,qaQ] at h1;rw [hr',aj];exact h1
  rw [f];unfold f3;have hm:(32+64*f3 L) % 64=32:=by omega
  have hd:(32+64*f3 L)/64=f3 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n7];exact h0
    | succ l=>rw [n6];exact k l (qaA hl)
  . intro h;exact ⟨by simpa [n7] using h 0 (qaH L),
     fun l hl=>by simpa [n6] using h (l+1) (qaX hl)⟩
lemma P9 (K:ℕ) (lanes:List (ℕ×ℕ)) (hK:K<=30) (i:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) : k0 K lanes < 64^lanes.length /\ ∀ l < lanes.length,c5 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k0],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (qay _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k0;refine ⟨?_,fun l hl=>?_⟩
  . simp only [qam,qav,qaw];omega
  . cases l with
    | zero=>rw [n7];simp only [qaZ];omega
    | succ l =>
     rw [n6];have h:((32+K - p.2)+64*k0 K e)/64=k0 K e:=by omega
     rw [h];simpa [qba] using f l (qaA hl)
lemma t6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Z8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma R2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Wz {x y:ℕ} (hx:x<=1) (hy:y<=1) : (x=0/\y=0->(x&&&y)=0/\x+y=0) /\ (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Wc {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Wm {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Xa {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Xh {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- qbk]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m4 n
lemma X7 (L:ℕ):m4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m4;rw [qav,qaw];omega
lemma I4 (L l:ℕ) (hl:l < L):c5 (m4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m4
  cases l with
  | zero=>rw [n7];omega
  | succ l =>
   rw [n6];have e:(1+64*m4 L)/64=m4 L:=by omega
   rw [e];exact ih l (qaA hl)
lemma Uv (L:ℕ):f3 L=32*m4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f3 m4;rw [ih];omega
lemma We (L:ℕ):qah (f3 L) 5=m4 L:=by
 change (f3 L)>>>5=m4 L;rw [Nat.shiftRight_eq_div_pow,Uv];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma J4 (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by
 unfold c5;apply aq;intro r;simp only [aj,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Ef {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- qbk]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dr:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=qar (by simpa [qav,qaw] using hx);have hy':y/64 < 64^L:=qar (by simpa [qav,qaw] using hy);have h0:x % 64=y % 64:=by simpa [n7] using e 0 (qaH L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n6] using e (l+1) (qaX hl))
  omega
lemma Xi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Xp {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Y0 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=qar (by simpa [qav,qaw] using hx);have hy':y/2 < 2^k:=qar (by simpa [qav,qaw] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aq;intro r;simp only [Nat.testBit_div_two,ak]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aq;intro r;simp only [Nat.testBit_div_two,aj,au,ak]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,ak,aj,au,ak]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma X6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aq;intro r;simp only [ak,aj]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Y0 (a&&&b) a
lemma Ds (a b:ℕ):a&&&b<=b:=by
 rw [an];exact X6 b a
end BitPacked
section MaskOps
def e6 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f6 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j3 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Er (M a b:ℕ):e6 M a b=e6 M b a:=by
 simp [e6,an,bh,Finset.pair_comm]
lemma q5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aq;intro r;simp only [aj]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aq;intro r;simp only [aj,ak]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma J1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [aj,au] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma B1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [aj,ak] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Do {M M':ℕ} (av:Finset ℕ) {a b z:ℕ} (ha:j3 M' av (a&&&M')) (hb:j3 M' av (b&&&M')) (hz:z ∈ e6 M a b) : j3 M' av (z&&&M') \/ (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e6 M' a' b'):=by
 simp only [e6,aF,az,aN] at hz
 by_cases h0:z&&&M'=0
 . exact qae (qae h0)
 . by_cases h1:z&&&M'=M'
   . exact qae (qad (qae h1))
   . rcases hz.1 with rfl | rfl
     . rw [q5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,an,q5];simpa [qat] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,al,qat];exact qad (qad f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,qat];exact qad (qad e)
           . exact qad ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,bh,B1 (by rw [al,qat])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,qaS];exact qad (qad f)
         . rw [hb1,B1 (by rw [al,qat])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact qad (qad e)
           . exact qad ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Dp {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ} (ha:j3 M' av (a&&&M')) (hz:z ∈ f6 M a) : j3 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f6 M' a'):=by
 simp only [f6,aF,aN] at hz;rcases hz with ⟨rfl,_⟩;rw [J1 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact qae (qae h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact qae (qad (qae h1))
     . exact qad ⟨a&&&M',f,Finset.mem_filter.mpr ⟨qaC _,h0,h1⟩⟩
def f4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma t9 (M' w:ℕ):f4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f4;simp
lemma Dd {M M' target:ℕ} (za:M'&&&M=M') (ze:target&&&M'≠0) (zd:target&&&M'≠M') : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ), i5 (e6 M) (f6 M) target nu zs s -> (∀ w ∈ s,j3 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f4 M' w=true)).card<=zs.length /\
    j8 (e6 M') (f6 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:f4 M' target=false:=by
   cases h:f4 M' target
   . rfl
   . rcases (t9 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>f4 M' w=true)=∅:=by
   ext x;simp only [aF,aN,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (qaC _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ be _ hm)
    have f:∀ w ∈ e,j3 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ be _ hw)
    have r:a ∈ s:=hs ▸ bd _ (by simp);have z2:b ∈ s:=hs ▸ bd _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>f4 M' w=true)).card <=
      (e.filter (fun w=>f4 M' w=true)).card +
      (if f4 M' a=true then 1 else 0)+(if f4 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=qap (({a,b}:Finset ℕ).filter (fun w=>f4 M' w=true))
      (e.filter (fun w=>f4 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f4 M' w=true)).card <=
       (if f4 M' a=true then 1 else 0)+(if f4 M' b=true then 1 else 0):=by
      rw [qaV,Finset.filter_singleton]
      split_ifs
      . exact le_trans (qas _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>f4 M' w=true)).card =
      (e.filter (fun w=>f4 M' w=true)).card+(if f4 M' z=true then 1 else 0):=by
     rw [qaV]
     split_ifs with hf
     . rw [bc (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:f4 M' a=true->f4 M' b=true->f4 M' z=true:=by
     intro k n;rw [t9] at k n ⊢;simp only [e6,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
     . rw [q5];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r5];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:f4 M' a=true\/f4 M' b=true\/f4 M' z=true
    . have j:j3 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (t9 M' a).mp k with h0 | h1
         . simp only [e6,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h0];left;simp
           . rw [r5,h0,Nat.zero_or];exact q
         . simp only [e6,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h1,an,al,qat];exact q
           . rw [r5,h1,bh,B1 (by rw [al,qat])];right;left;rfl
       . rcases (t9 M' b).mp n with h0 | h1
         . simp only [e6,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h0];left;simp
           . rw [r5,h0,qaS];exact l
         . simp only [e6,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h1,al,qat];exact l
           . rw [r5,h1,B1 (by rw [al,qat])];right;left;rfl
       . rcases (t9 M' z).mp z0 with h0 | h1
         . exact qae h0
         . exact qad (qae h1)
      have hinv':∀ w ∈ insert z e,j3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [qam]
      cases k:f4 M' a <;> cases n:f4 M' b
      . simp only [k,n,qab,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,qab,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,qab,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':f4 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f4 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f4 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',qab,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Do av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [qam];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact qad (qad (qao _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact qae h0
           . exact qad (qae h1)
           . exact qad (qad (qan hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [qam];omega,
         qad (qae ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ be _ hm)
    have f:∀ w ∈ e,j3 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ be _ hw)
    have r:a ∈ s:=hs ▸ bd _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:f4 M' z=f4 M' a:=by
     rw [zc,Bool.eq_iff_iff,t9,t9,J1 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- qbl] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- qbl] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>f4 M' w=true)).card <=
      (e.filter (fun w=>f4 M' w=true)).card+(if f4 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=qap (if f4 M' a=true then {a} else ∅)
      (e.filter (fun w=>f4 M' w=true))
     split_ifs at hu ⊢ <;> simp only [qak,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>f4 M' w=true)).card =
      (e.filter (fun w=>f4 M' w=true)).card+(if f4 M' a=true then 1 else 0):=by
     rw [qaV,p]
     split_ifs with hf
     . rw [bc (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f4 M' a=true
    . have j:j3 M' av (z&&&M'):=by
       rcases (t9 M' z).mp (p ▸ k) with h0 | h1
       . exact qae h0
       . exact qad (qae h1)
      have hinv':∀ w ∈ insert z e,j3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [qam];omega,D5 hb' (by omega)⟩
    . rcases Dp za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [qam];omega,D5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact qad (qad (qao _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact qae h0
           . exact qad (qae h1)
           . exact qad (qad (qan hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [qam];omega,
         qad (qad ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def x5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*x5 l
lemma Z4 (l:List Bool) (i:ℕ):(x5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [x5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [x5,Nat.testBit_zero,qaZ];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,qba,<- ih i];congr 1;simp only [x5];cases b
   . simp
   . simp;omega
lemma R9 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ad,beq_iff_eq];apply aq;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ac,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun pq _ ih=>qaa (motive:=fun _=>ℕ) (add 1 (qbo 2 ih)) (qbo 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun pq _ ih=>qaa (motive:=fun _=>ℕ) (add 1 (qbo 2 ih)) (qbo 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma jJ (pairs:List (ℕ×ℕ)) (w:ℕ):q3 pairs w=x5 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change qaa (motive:=fun _=>ℕ) (add 1 (qbo 2 (q3 tl w))) (qbo 2 (q3 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [R9,ih,qaq,x5];cases w.testBit pq.1 <;> simp
lemma jI (pairs:List (ℕ×ℕ)) (w:ℕ):q2 pairs w=x5 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change qaa (motive:=fun _=>ℕ) (add 1 (qbo 2 (q2 tl w))) (qbo 2 (q2 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [R9,ih,qaq,x5];cases w.testBit pq.2 <;> simp
lemma Ed {α:Type} (l:List α) (f:α->Bool) (r:ℕ) : (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma r4 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (q3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [jJ,Z4,Ed]
lemma r3 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (q2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [jI,Z4,Ed]
lemma Yw (pairs:List (ℕ×ℕ)) (a b:ℕ):q3 pairs (a&&&b)=q3 pairs a&&&q3 pairs b:=by
 apply aq;intro r;rw [aj,r4,r4,r4]
 split_ifs <;> simp
lemma Zo (pairs:List (ℕ×ℕ)) (a b:ℕ):q3 pairs (a|||b)=q3 pairs a|||q3 pairs b:=by
 apply aq;intro r;rw [ak,r4,r4,r4]
 split_ifs <;> simp
lemma Yu (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a&&&b)=q2 pairs a&&&q2 pairs b:=by
 apply aq;intro r;rw [aj,r3,r3,r3]
 split_ifs <;> simp
lemma Zc (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a|||b)=q2 pairs a|||q2 pairs b:=by
 apply aq;intro r;rw [ak,r3,r3,r3]
 split_ifs <;> simp
lemma Yx {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) : q3 pairs (M^^^a)=(2^pairs.length - 1)^^^q3 pairs a:=by
 apply aq;intro r;rw [au,ar,r4,r4]
 by_cases hr:r < pairs.length
 . simp [hr,hM _ (qaj hr)]
 . simp [hr]
lemma Yv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) : q2 pairs (M^^^a)=(2^pairs.length - 1)^^^q2 pairs a:=by
 apply aq;intro r;rw [au,ar,r3,r3]
 by_cases hr:r < pairs.length
 . simp [hr,hM _ (qaj hr)]
 . simp [hr]
def J6 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Z5 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Z5 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Z5 (p,q)).map fun q=>(p,q))
lemma X5 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) : pq ∈ r9 M target cells<->pq ∈ J6 M target cells:=by
 simp only [r9,J6,qaO,qbf,qbc,qaF];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Z5 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Y6 (M target:ℕ) (cells:List ℕ) : ∀ pq ∈ r9 M target cells, M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [X5] at e;simp only [J6,qbf,qbc,qaF,qai,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure J where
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
structure g2 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m6 where
 | nil:m6
 | cons:J->ℕ->m6->m6
inductive e3 where
 | nil:e3
 | cons:J->ℕ->ℕ->e3->e3
inductive d9 where
 | nil:d9
 | cons:J->Bool->ℕ->d9->d9
section FastEval
def f2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def O9 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma c9 (n:ℕ) (f:ℕ->Bool):f2 n f=f n:=rfl
lemma C1 {α:Type} (n:ℕ) (f:ℕ->α):O9 n f=f n:=rfl
lemma e0 (x y:Bool):qaa y true x=(x||y):=by cases x <;> rfl
lemma o2 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f9 {c t:Bool} (h:qaa false t c=true) : c=true/\t=true:=by cases c <;> simp_all
lemma g3 {c t:Bool} (hc:c=true) (ht:t=true) : qaa false t c=true:=by rw [hc];exact ht
def h8 (ls a b s:ℕ):Bool:=qaa (qaa (qaa (qaa true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def C0 (ls a s:ℕ):Bool:=qaa (qaa (qaa true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Yy (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h8 ls a b s=true:=by
 unfold h8;simp only [e2];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma Yj (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):C0 ls a s=true:=by
 unfold C0;simp only [e2];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma n4 (ls a b s:ℕ):h8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h8;simp only [e2]
 by_cases h0:beq ls 0=true
 . simp [beq_eq.mp h0]
 . simp only [h0,qab,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [beq_eq.mp ha]
   . simp only [ha,qab,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [beq_eq.mp hb]
     . simp only [hb,qab,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=ble_eq.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s<=ls:=ble_eq.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e4 (d:Bool) (w:J):ℕ:=qaa (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:Bool) (ws:List J):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e4 d w) ih) ws
lemma B6 (d:Bool):d4 d []=0:=rfl
lemma m9 (d:Bool) (w:J) (ws:List J):d4 d (w::ws)=(e4 d w)|||d4 d ws:=rfl
lemma B2 (d:Bool) (l1 l2:List J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp [B6]
 | cons x xs ih=>simp [m9,ih,bg]
lemma Y2 (d:Bool) (l:List J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [ay,B2,ih,m9,m9,B6,qaS,bh]
lemma l3 (d:Bool) (ws:List J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e4 d w).testBit r):=by
 induction ws with
 | nil=>simp [B6]
 | cons w ws ih=>simp [m9,ih]
def b5 (ws:List J):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b8 (ws:List J):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G7 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=G7 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e4 d w2) g8::e
  | _,[]=>[0]
lemma Xt (d:Bool):∀ ws:List J,
  G7 d ws=match ws with | []=>[] | _::tl=>d4 d tl::G7 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G7
   simp only [ih];rfl
lemma l7 (ws:List J):b5 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (d4 false ws);rw [ih]
lemma k7 (ws:List J):b8 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b8 ws)=lor w.s1 (d4 true ws);rw [ih]
def q1:List J->m6
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (q1 tl)
def e5:List J->e3
 | []=>.nil
 | w::tl=>.cons w (b8 tl) (b5 tl) (e5 tl)
def G3 (l:m6):List J:=m6.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
def j0 (l:e3):List J:=e3.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
lemma X4 (ws:List J):G3 (q1 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::G3 (q1 tl)=w::tl;rw [ih]
lemma k4 (ws:List J):j0 (e5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::j0 (e5 tl)=w::tl;rw [ih]
def Af (ws:List J) (k:ℕ->e3->Bool):Bool:=qaz (motive:=fun _=>(ℕ->ℕ->e3->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e f tl=>let i:=lor w.s0 e;let h:=lor w.s1 f;k i h (.cons w f e tl)) ws (fun e _ l2=>k e l2)
lemma Eu (ws:List J) (k:ℕ->e3->Bool) : Af ws k=k (b5 ws) (e5 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->e3->Bool),
   qaz (motive:=fun _=>(ℕ->ℕ->e3->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun e f tl =>
      let i:=lor w.s0 e;
      let h:=lor w.s1 f;
       k i h (.cons w f e tl))
    l k2=k2 (b5 l) (b8 l) (e5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw [ih];simp only [];rfl
 exact go ws (fun e _ l2=>k e l2)
def f5 (pz e:ℕ):List J->d9
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (b8 tl) (f5 pz e tl)
def n0 (l:d9):List J:=d9.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
lemma n5 (pz e:ℕ) (ws:List J):n0 (f5 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::n0 (f5 pz e tl)=w::tl;rw [ih]
def Fa (pz j:ℕ) (ws:List J) (k:ℕ->d9->Bool):Bool:=qaz (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun f e tl=>let i:=lor w.s0 f;let h:=lor w.s1 e;qaa (k i h (.cons w false e tl)) (k i h (.cons w true e tl)) (beq (land (sub pz w.c) j) j)) ws (fun f _ l1k=>k f l1k)
lemma Eq (pz e:ℕ) (ws:List J) (k:ℕ->d9->Bool) : Fa pz e ws k=k (b5 ws) (f5 pz e ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d9->Bool),
   qaz (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun i f tl =>
      let m:=lor w.s0 i;
      let j:=lor w.s1 f;
      qaa
       (k m j (.cons w false f tl))
       (k m j (.cons w true f tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (b5 l) (b8 l) (f5 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f5,b5,b8,h]
 exact go ws (fun i _ l1k=>k i l1k)
def R6 (ws:List J) (k:ℕ->m6->Bool):Bool :=
 qaz (motive:=fun _=>(ℕ->m6->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun e tl=>let ns:=lor w.s0 e;k ns (.cons w e tl))
  ws k
lemma R3 (ws:List J):∀ k,R6 ws k=k (b5 ws) (q1 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change R6 tl _=_;rw [ih];simp only [];rfl
def f8:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f8 tl
def g4:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f8 tl)|||g4 tl
lemma Q6 (l1 l2:List J):f8 (l1++l2)=f8 l1|||f8 l2:=by
 induction l1 with
 | nil=>simp [f8]
 | cons w tl ih=>simp [f8,ih,bg]
lemma Z2 (l1 l2:List J):g4 (l1++l2)=(f8 l1&&&f8 l2)|||g4 l1|||g4 l2:=by
 induction l1 with
 | nil=>simp [f8,g4]
 | cons w tl ih =>
  simp only [qaY,g4,f8,Q6,ih];apply aq;intro r;simp only [ak,aj]
  cases w.s1.testBit r <;> cases (f8 tl).testBit r <;> cases (f8 l2).testBit r <;> cases (g4 tl).testBit r <;> cases (g4 l2).testBit r <;> rfl
lemma Y8 (l:List J):f8 l.reverse=f8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,Q6,ih];simp [f8,bh]
lemma Ej (l:List J):g4 l.reverse=g4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [ay,Z2,Y8,ih];simp only [f8,g4,qaS,Nat.and_zero];rw [an,bh]
lemma Ek (ws:List J) (r:ℕ) :
  (f8 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f8]
 | cons w tl ih=>simp [f8,ih]
lemma P7 (ws:List J) (r:ℕ) : (g4 ws).testBit r=false -> ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g4,ak,aj,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f8 tl).testBit r=true:=by
     rw [Ek,bj];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f8 tl).testBit r=true:=by
     rw [Ek,bj];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def x7 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=qaz (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma D6 (ws:List J):∀ s d k, x7 ws s d k=k (s|||f8 ws) (d|||(s&&&f8 ws)|||g4 ws):=by
 induction ws with
 | nil=>intro s d k;simp [x7,f8,g4]
 | cons w tl ih =>
  intro s d k;change x7 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f8,i2,bg]
  . simp only [f8,g4,i2,i1];apply aq;intro r;simp only [ak,aj]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f8 tl).testBit r <;> cases (g4 tl).testBit r <;> rfl
def Es (ws:e3) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=e3.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Xk (ws:e3):∀ s d k,Es ws s d k=x7 (j0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def G6 (e:ℕ) (w:J):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def z5 (e:ℕ) (w:J):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def n1 (e:ℕ):List J->ℕ
 | []=>0
 | w::tl=>z5 e w|||n1 e tl
lemma X8 (e:ℕ) (l1 l2:List J) : n1 e (l1++l2)=n1 e l1|||n1 e l2:=by
 induction l1 with
 | nil=>simp [n1]
 | cons w tl ih=>simp [n1,ih,bg]
lemma Dx (e:ℕ) (l:List J):n1 e l.reverse=n1 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,X8,ih];simp [n1,bh]
lemma Wq (e:ℕ) (ws:List J) (r:ℕ) :
  (n1 e ws).testBit r=ws.any (fun w=>(z5 e w).testBit r):=by
 induction ws with
 | nil=>simp [n1]
 | cons w tl ih=>simp [n1,ih]
def n9 (e:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool:=qaz (motive:=fun _=>ℕ->Bool) k (fun w _ ih cov=>qaa (qaa false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (qaa (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Z0 (e:ℕ) (ws:List J):∀ cov k, n9 e ws cov k=(ws.all (G6 e)&&k (cov|||n1 e ws)):=by
 induction ws with
 | nil=>intro cov k;simp [n9,n1]
 | cons w tl ih =>
  intro cov k
  change qaa (motive:=fun _=>Bool)
   (qaa false (n9 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (qaa (n9 e tl (lor cov w.a0) k) (n9 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [e2,ih,all_cons,G6,z5,n1,i2,bg]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
def K0 (e:ℕ) (ws:e3) (cov:ℕ) (k:ℕ->Bool):Bool:=e3.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>qaa (qaa false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (qaa (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Xj (e:ℕ) (ws:e3):∀ cov k,K0 e ws cov k=n9 e (j0 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change qaa (motive:=fun _=>Bool)
   (qaa false (K0 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (qaa (K0 e tl (lor cov w.a0) k) (K0 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def q0 (m60:ℕ) (ws:List J):Bool:=x7 ws 0 0 fun _ d=>let e:=xor m60 d;n9 e ws 0 fun cov=>beq cov m60
lemma Z1 (m60:ℕ) (ws:List J) : q0 m60 ws=(ws.all (G6 (m60^^^g4 ws))&&beq (n1 (m60^^^g4 ws) ws) m60):=by
 unfold q0;rw [D6,Z0];simp []
def Q2 (m60 j i h:ℕ) (k l:List J) (f:e3):Bool :=
 x7 k i 0 fun s1 d1 =>
 x7 l s1 d1 fun g8 d2 =>
 Es f g8 d2 fun _ d3 =>
  let e:=xor m60 d3;
   let go (m:ℕ):Bool :=
    n9 e k m fun c1 =>
    n9 e l c1 fun c2 =>
    K0 e f c2 fun c3=>beq c3 m60
   qaa
    (qaa false (go j) (beq (land e h) 0))
    (qaa (go h) (go i) (beq (land e h) 0))
    (beq (land e j) 0)
def C2 (m60 e f h ks0 ka0:ℕ):Bool:=let o0:=lor e f;qaa (qaa (let o1:=lor e h;qaa (beq (lor o1 ka0) m60) true (beq (lor o1 ks0) m60)) true (beq (lor o0 ka0) m60)) true (beq (lor o0 ks0) m60)
def g7 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma P8 (m60:ℕ) (nw:J) (f h:List J) (e:e3) : Q2 m60 nw.s0 nw.s1 nw.a0 f h e = q0 m60 (nw::g7 f h (j0 e)):=by
 unfold Q2;rw [D6,D6,Xk,D6,Z1]
 have j :
   ((((0|||(nw.s1&&&f8 f)|||g4 f) |||
    ((nw.s1|||f8 f)&&&f8 h)|||g4 h) |||
    (((nw.s1|||f8 f)|||f8 h)&&&f8 (j0 e))|||g4 (j0 e))) =
   g4 (nw::g7 f h (j0 e)):=by
  simp only [g7,g4,Z2,Q6,Ej,Y8];apply aq;intro r;simp only [ak,aj,qaM]
  cases nw.s1.testBit r <;> cases (f8 f).testBit r <;> cases (g4 f).testBit r <;>
  cases (f8 h).testBit r <;> cases (g4 h).testBit r <;>
  cases (f8 (j0 e)).testBit r <;> cases (g4 (j0 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g4 (nw::g7 f h (j0 e)) from congrArg (m60^^^·) j]
 set i:=m60^^^g4 (nw::g7 f h (j0 e))
 simp only [e2,Xj,Z0,g7,all_cons,all_append,all_reverse,
  G6,z5,n1,X8,Dx,bg,qbj]
 cases beq (land i nw.s0) 0 <;> cases beq (land i nw.a0) 0 <;>
 simp []
def En (ws:d9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Xc (ws:d9):∀ s d k,En ws s d k=x7 (n0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D8 (e:ℕ) (ws:d9) (cov:ℕ) (k:ℕ->Bool):Bool:=d9.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>qaa (qaa false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (qaa (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Xb (e:ℕ) (ws:d9):∀ cov k,D8 e ws cov k=n9 e (n0 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change qaa (motive:=fun _=>Bool)
   (qaa false (D8 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (qaa (D8 e tl (lor cov w.a0) k) (D8 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def P4 (m60 n l m:ℕ) (f:J) (j k:List J) (h:d9):Bool :=
 x7 j (lor l f.s1) (land l f.s1) fun s1 d1 =>
 x7 k s1 d1 fun g8 d2 =>
 En h g8 d2 fun _ d3 =>
 let e:=xor m60 d3;
  let go (i:ℕ):Bool :=
   qaa
    (qaa false
     (n9 e j (lor i f.s0) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (qaa
     (n9 e j (lor i f.a0) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (n9 e j (lor i f.s1) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (beq (land e f.s0) 0)
  qaa
   (qaa false (go n) (beq (land e m) 0))
   (qaa (go m) (go l) (beq (land e m) 0))
   (beq (land e n) 0)
lemma A9 (m60:ℕ) (nw e:J) (h i:List J) (f:d9) : P4 m60 nw.s0 nw.s1 nw.a0 e h i f = q0 m60 (nw::e::g7 h i (n0 f)):=by
 unfold P4;rw [D6,D6,Xc,D6,Z1]
 have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f8 h)|||g4 h) |||
    ((lor nw.s1 e.s1|||f8 h)&&&f8 i)|||g4 i) |||
    (((lor nw.s1 e.s1|||f8 h)|||f8 i)&&&f8 (n0 f))|||g4 (n0 f))) =
   g4 (nw::e::g7 h i (n0 f)):=by
  simp only [g7,g4,f8,Z2,Q6,Ej,Y8,i1,i2];apply aq;intro r;simp only [ak,aj]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f8 h).testBit r <;>
  cases (g4 h).testBit r <;> cases (f8 i).testBit r <;> cases (g4 i).testBit r <;>
  cases (f8 (n0 f)).testBit r <;> cases (g4 (n0 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g4 (nw::e::g7 h i (n0 f)) from congrArg (m60^^^·) k]
 set j:=m60^^^g4 (nw::e::g7 h i (n0 f))
 simp only [e2,Xb,Z0,g7,all_cons,all_append,all_reverse,
  G6,z5,n1,X8,Dx,i2,bg,qbj]
 cases beq (land j nw.s0) 0 <;> cases beq (land j nw.a0) 0 <;>
 cases beq (land j e.s0) 0 <;> cases beq (land j e.a0) 0 <;>
 simp []
def E2 (z:ℕ) (ws:List J):Bool:=qaz (motive:=fun _=>Bool) false (fun x _ ih=>qaa ih true (beq z x.tt)) ws
lemma Zp (z:ℕ) (ws:List J):E2 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change qaa (motive:=fun _=>Bool) (E2 z xs) true (beq z x.tt)=_;rw [e2,ih,qaq,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r7 (e z:ℕ) (ws:List J):Bool:=qaa (qaa (qaa true false (E2 z ws)) false (beq z e)) false (beq z 0)
def l4 (z:ℕ) (ws:List J):Bool:=qaa (qaa true false (E2 z ws)) false (beq z 0)
def l5 (e z:ℕ) (ws:List J):Bool:=qaa (qaa true false (E2 z ws)) false (beq z e)
lemma Ee {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) : r7 e z ws=true:=by
 unfold r7;simp only [e2,Zp]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,qab,↓reduceIte]
lemma Ve {e z:ℕ} {ws:List J} (h:r7 e z ws=true) : l4 z ws=true:=by
 unfold r7 at h;unfold l4;simp only [e2] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:E2 z ws <;> simp_all
lemma Vo {e z:ℕ} {ws:List J} (h:r7 e z ws=true) : l5 e z ws=true:=by
 unfold r7 at h;unfold l5;simp only [e2] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:E2 z ws <;> simp_all
def f1 (xs acc:List J) (k:List J->Bool):Bool:=qaz (motive:=fun _=>List J->Bool) (fun acc=>k acc) (fun x _ ih acc=>ih (x::acc)) xs acc
lemma j9 (xs:List J):∀ acc k,f1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change f1 xs (x::acc) k=_;rw [ih];simp
def u4 (target:ℕ) (ws:List J):Bool:=qaz (motive:=fun _=>Bool) false (fun a t _=>qaz (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
lemma Eo (target:ℕ) (ws:List J):u4 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [u4];rfl
  | cons _ _=>simp [u4]
def u5 (nb:Bool) (target e:ℕ) (ws:List J):Bool:=qaz (motive:=fun _=>Bool) false (fun a t _=>qaz (motive:=fun _=>Bool) (qaa (qaa false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>qaz (motive:=fun _=>Bool) (qaa (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def z6 (nb:Bool) (f target e:ℕ) (ws:List J):Bool:=qaz (motive:=fun _=>Bool) false (fun a t _=>qaz (motive:=fun _=>Bool) (qaa (qaa false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>qaz (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;qaa (qaa (qaa (qaa (qaa false (qaa (qaa (let na:=xor f a.tt;let nbw:=xor f b.tt;qaa (qaa (qaa (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>qaz (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g5 (ws:List J):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w7 (ws:List J):g5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g5 _+1=_+1;rw [ih]
def i6 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=qau (motive:=fun _=>Bool) false (fun tt _=>qau (motive:=fun _=>Bool) false (fun i _=>qau (motive:=fun _=>Bool) false (fun j _=>qau (motive:=fun _=>Bool) false (fun h _=>qau (motive:=fun _=>Bool) false (fun f _=>qau (motive:=fun _=>Bool) false (fun l _=>qau (motive:=fun _=>Bool) false (fun x _=>qau (motive:=fun _=>Bool) false (fun y _=>qau (motive:=fun _=>Bool) false (fun zc _=>qau (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i7 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=qau (motive:=fun _=>Bool) false (fun tt _=>qau (motive:=fun _=>Bool) false (fun i _=>qau (motive:=fun _=>Bool) false (fun j _=>qau (motive:=fun _=>Bool) false (fun h _=>qau (motive:=fun _=>Bool) false (fun f _=>qau (motive:=fun _=>Bool) false (fun l _=>qau (motive:=fun _=>Bool) false (fun x _=>qau (motive:=fun _=>Bool) false (fun y _=>qau (motive:=fun _=>Bool) false (fun zc _=>qau (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def Z9 (m m60 e ls pz:ℕ) (f:Bool) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (n l:List J):Bool :=
 let tt:=xor m a.tt;
 qaa false
  (let i:=sub pz a.c;
   qaa false
    (qaa false
     (let h:=lor (lor (b5 n) (b5 l)) a.a0;
      qau (motive:=fun _=>Bool) false (fun tt _ =>
      qau (motive:=fun _=>Bool) false (fun o _ =>
      qau (motive:=fun _=>Bool) false (fun p _ =>
       f1 n l fun r =>
        let nw:J:=⟨tt,o,p,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        qaa (qaa false
          (let k:=sub i a.c;
           qaa false
            (qaa false
             (qau (motive:=fun _=>Bool) false (fun k _=>j tt k (nw::a::r)) (add k 1))
             (beq (lor h a.s0) m60))
            (beq (land k e) e))
          f) true
         (qaa false
          (qau (motive:=fun _=>Bool) false (fun i _=>j tt i (nw::r)) (add i 1))
          (beq h m60)))
       (add (xor m60 a.hi) 1)) (add (xor m60 a.lo) 1)) (add tt 1))
     (r7 m tt ws))
    (beq (land i e) e))
  (C0 ls a.tt tt)
def E0 (l m60 j f ls pz:ℕ) (e:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J):List J->List J->Bool:=fun m h=>qaz (motive:=fun _=>List J->Bool) (fun _=>false) (fun a k ih h=>qaa (ih (a::h)) true (qaa false (Z9 l m60 j ls pz e i ws a h k) (beq (lor f a.s1) m60))) m h
def I9 (m60 f e pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (t n:ℕ) (s u:List J) (o:m6) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let k:=land a.lo b.lo;let l:=land a.hi b.hi;let i:=xor k l;let j:=land k i;qaa false (qaa false (let q:=xor i j;i6 e tt k l j i q a b fun nw=>f1 u (G3 o) fun m=>f1 s m fun r=>qau (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (l4 tt ws)) (beq (lor (lor t n) j) m60)) (beq (land h f) f)
def J2 (q m60 f e pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (u n:ℕ) (t v:List J) (o:m6) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;let i:=xor k l;let j:=land k i;qaa false (qaa false (let s:=xor i j;i7 e tt k l j i s a b fun nw=>f1 v (G3 o) fun m=>f1 t m fun r=>qau (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (l5 q tt ws)) (beq (lor (lor u n) j) m60)) (beq (land h f) f)
def J3 (p m60 i e ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (q:m6) (h:List J) (f:ℕ):Bool :=
 m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ o ih h f =>
   qaa (ih (a::h) (lor f a.s0)) true (m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b j k ih2 n m =>
      qaa (qaa (ih2 (b::n) (lor m b.s0)) true (let tt:=lor a.tt b.tt;qaa false (J2 p m60 i e pz l ws a b m j h n k tt) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;qaa false (I9 m60 i e pz l ws a b m j h n k tt) (h8 ls a.tt b.tt tt)))
     o [] f))
  q h f
def G1 (z2 m60 e f n sz _pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (v:Bool) (a b:J) (za z:ℕ) (z0 z1:List J) (u:m6) (tt l q x:ℕ):Bool :=
 let o:=xor q x;
 let p:=land q o;
 let h:=lor (lor za z) p;
  let mkC (k:J->List J->Bool):Bool :=
   qaa false
    (let y:=xor o p;
     qaa
      (i6 f tt q x p o y a b fun nw =>
       f1 z1 (G3 u) fun m=>f1 z0 m fun r=>k nw r)
      (i7 f tt q x p o y a b fun nw =>
       f1 z1 (G3 u) fun m=>f1 z0 m fun r=>k nw r)
      v)
    (qaa (l4 tt ws) (l5 z2 tt ws) v)
  qaa (qaa (qaa (qaa false
    (let i:=sub (sub l a.c) b.c;
     qaa false (mkC fun nw r=>qau (motive:=fun _=>Bool) false (fun i _=>j nw.tt i (nw::a::b::r)) (add i 1)) (beq (land i e) e))
    (ble (succ sz) n)) true (qaa false
    (let s:=sub l b.c;
     qaa false (mkC fun nw r=>qau (motive:=fun _=>Bool) false (fun s _=>j nw.tt s (nw::b::r)) (add s 1)) (beq (land s e) e))
    (beq (lor h b.s0) m60))) true (qaa false
    (let t:=sub l a.c;
     qaa false (mkC fun nw r=>qau (motive:=fun _=>Bool) false (fun t _=>j nw.tt t (nw::a::r)) (add t 1)) (beq (land t e) e))
    (beq (lor h a.s0) m60))) true (qaa false (mkC fun nw r=>qau (motive:=fun _=>Bool) false (fun l _=>j nw.tt l (nw::r)) (add l 1)) (beq h m60))
def Q7 (o m60 e f h sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (u:m6) (k:List J) (i:ℕ):Bool:=m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a _ t ih k i=>qaa (ih (a::k) (lor i a.s0)) true (m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun b l m ih2 s r=>qaa (qaa (ih2 (b::s) (lor r b.s0)) true (let tt:=lor a.tt b.tt;qaa false (let j:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;G1 o m60 e f h sz pz n ws true a b r l k s m tt j p q) (beq (land j e) e)) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;qaa false (let j:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let p:=land a.lo b.lo;let q:=land a.hi b.hi;G1 o m60 e f h sz pz n ws false a b r l k s m tt j p q) (beq (land j e) e)) (h8 ls a.tt b.tt tt))) t [] i)) u k i
def B7 (ls:ℕ)
  (p q:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool)
  (l2:e3):Bool :=
 let s (a:J) (h:List J) (r:e3) (e f:ℕ):Bool :=
  e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    qaa (qaa (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (p a b l i m j h n k (land a.tt b.tt)))
   r [] e f
 let x (a:J) (h:List J) (r:e3) (e f:ℕ):Bool :=
  e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    qaa (ih (b::n) (lor l b.s1) (lor m b.s0)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (q a b l i m j h n k tt) false (ble tt ls))
      (qaa (q a b l i m j h n k (lor a.tt b.tt)) true (p a b l i m j h n k (land a.tt b.tt)))
      (beq b.tt ls)))
   r [] e f
 let y (a:J) (h:List J) (r:e3) (e f:ℕ):Bool :=
  e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    qaa (qaa (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (p a b l i m j h n k tt) false (ble tt ls))
       false (ble b.tt ls))
      (p a b l i m j h n k (land a.tt b.tt))
      (beq b.tt ls)))
   r [] e f
 let u (a:J) (h:List J) (r:e3) (e f:ℕ):Bool :=
  e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    qaa (ih (b::n) (lor l b.s1) (lor m b.s0)) true (let tt:=lor a.tt b.tt;
      qaa (q a b l i m j h n k tt) false (ble tt ls)))
   r [] e f
 let v (a:J) (h:List J) (r:e3) (e f:ℕ):Bool :=
  e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    qaa (qaa (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (p a b l i m j h n k tt) false (ble tt ls))
      false (ble b.tt ls)))
   r [] e f
 qaa
  (e3.rec (motive:=fun _=>Bool) false
   (fun a _ _ o _ =>
    qaa
     (e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ o ih h e f =>
       qaa (ih (a::h) (lor e a.s1) (lor f a.s0)) true (qaa
         (qaa
          (y a h o e f) (x a h o e f) (ble a.tt ls))
         (s a h o e f)
         (beq a.tt ls)))
      l2 [] 0 0)
     (qaa (e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ t ih h e f =>
        qaa (ih (a2::h) (lor e a2.s1) (lor f a2.s0)) true (qaa
          (v a2 h t e f) (u a2 h t e f) (ble a2.tt ls)))
       o [a] a.s1 a.s0) true (s a [] o 0 0))
     (beq a.tt ls))
   l2)
  (e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ o ih h e f =>
    qaa (ih (a::h) (lor e a.s1) (lor f a.s0)) true (s a h o e f))
   l2 [] 0 0)
  (beq ls 0)
def J7 (ls:ℕ)
  (m n:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (l1:d9):Bool :=
 let p (a:J) (ka:Bool) (f:List J) (o:d9) (e:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    qaa (qaa (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (m a ka b kb j h f k i (land a.tt b.tt)))
   o [] e
 let t (a:J) (ka:Bool) (f:List J) (o:d9) (e:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    qaa (ih (b::k) (lor j b.s1)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (n a ka b kb j h f k i tt) false (ble tt ls))
      (qaa (n a ka b kb j h f k i (lor a.tt b.tt)) true (m a ka b kb j h f k i (land a.tt b.tt)))
      (beq b.tt ls)))
   o [] e
 let u (a:J) (ka:Bool) (f:List J) (o:d9) (e:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    qaa (qaa (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (m a ka b kb j h f k i tt) false (ble tt ls))
       false (ble b.tt ls))
      (m a ka b kb j h f k i (land a.tt b.tt))
      (beq b.tt ls)))
   o [] e
 let r (a:J) (ka:Bool) (f:List J) (o:d9) (e:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    qaa (ih (b::k) (lor j b.s1)) true (let tt:=lor a.tt b.tt;
      qaa (n a ka b kb j h f k i tt) false (ble tt ls)))
   o [] e
 let s (a:J) (ka:Bool) (f:List J) (o:d9) (e:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    qaa (qaa (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (m a ka b kb j h f k i tt) false (ble tt ls))
      false (ble b.tt ls)))
   o [] e
 qaa
  (d9.rec (motive:=fun _=>Bool) false
   (fun a ka _ l _ =>
    qaa
     (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ l ih f e =>
       qaa (ih (a::f) (lor e a.s1)) true (qaa
         (qaa
          (u a ka f l e) (t a ka f l e) (ble a.tt ls))
         (p a ka f l e)
         (beq a.tt ls)))
      l1 [] 0)
     (qaa (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ q ih f e =>
        qaa (ih (a2::f) (lor e a2.s1)) true (qaa
          (s a2 ka2 f q e) (r a2 ka2 f q e) (ble a2.tt ls)))
       l [a] a.s1) true (p a ka [] l 0))
     (beq a.tt ls))
   l1)
  (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ l ih f e =>
    qaa (ih (a::f) (lor e a.s1)) true (p a ka f l e))
   l1 [] 0)
  (beq ls 0)
def J5 (e:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (p q:List J) (l:d9) (tt i:ℕ):Bool:=qaa false (let h:=land a.lo b.lo;let k:=land a.hi b.hi;let f:=xor h k;let j:=land h f;let o:=xor f j;i6 e tt h k j f o a b fun nw=>f1 q (n0 l) fun m=>f1 p m fun r=>qau (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (l4 tt ws)
def J9 (o e:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (q s:List J) (l:d9) (tt i:ℕ):Bool:=qaa false (let h:=lor a.lo b.lo;let k:=lor a.hi b.hi;let f:=xor h k;let j:=land h f;let p:=xor f j;i7 e tt h k j f p a b fun nw=>f1 s (n0 l) fun m=>f1 q m fun r=>qau (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (l5 o tt ws)
def D7 (m60 h f:ℕ) (q:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (k:ℕ) (p s:List J) (l:d9) (tt u o t i:ℕ):Bool:=let pzk:=sub u e.c;qaa false (let j:=land o i;let n:=xor i j;qaa false (qaa false (qaa false (i6 f tt o t j i n a b fun nw=>f1 s (n0 l) fun m=>f1 p m fun r=>qau (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (l4 tt ws)) (P4 m60 j i n e p s l)) (C2 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def D9 (t m60 h f:ℕ) (q:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (k:ℕ) (p s:List J) (l:d9) (tt v o u i:ℕ):Bool:=let pzk:=sub v e.c;qaa false (let j:=land o i;let n:=xor i j;qaa false (qaa false (qaa false (i7 f tt o u j i n a b fun nw=>f1 s (n0 l) fun m=>f1 p m fun r=>qau (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (l5 t tt ws)) (P4 m60 j i n e p s l)) (C2 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def Y7 (m60 h f:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (s t:List J) (l:d9) (tt q k o i:ℕ):Bool:=let e:=sub (sub q a.c) b.c;qaa false (let j:=land k i;qaa false (qaa false (let p:=xor i j;i6 f tt k o j i p a b fun nw=>f1 t (n0 l) fun m=>f1 s m fun r=>qau (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (l4 tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def Y9 (o m60 h f:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (t u:List J) (l:d9) (tt s k p i:ℕ):Bool:=let e:=sub (sub s a.c) b.c;qaa false (let j:=land k i;qaa false (qaa false (let q:=xor i j;i7 f tt k p j i q a b fun nw=>f1 u (n0 l) fun m=>f1 t m fun r=>qau (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (l5 o tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def I6 (m60 f e pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (m h:ℕ) (l n:List J) (j:d9) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (qaa false (J5 e k ws a b l n j tt i) (beq (lor (lor m h) (xor (land a.lo b.lo) (land a.hi b.hi))) m60)) (beq (land i f) f)
def I8 (l m60 f e pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n h:ℕ) (m o:List J) (j:d9) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (qaa false (J9 l e k ws a b m o j tt i) (beq (lor (lor n h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m60)) (beq (land i f) f)
def y6 (m60 f e pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b i:J) (t q:ℕ) (r s:List J) (k:d9) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let o:=land a.lo b.lo;let p:=land a.hi b.hi;let n:=xor o p;let h:=lor t q;let j:=lor h n;qaa (qaa false (D7 m60 f e l ws a b i h r s k tt m o p n) (beq (lor j i.s1) m60)) true (qaa false (J5 e l ws a b r s k tt m) (beq j m60))) (beq (land m f) f)
def y7 (m m60 f e pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b i:J) (u r:ℕ) (s t:List J) (k:d9) (tt:ℕ):Bool:=let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;let o:=xor p q;let h:=lor u r;let j:=lor h o;qaa (qaa false (D9 m m60 f e l ws a b i h s t k tt n p q o) (beq (lor j i.s1) m60)) true (qaa false (J9 m e l ws a b s t k tt n) (beq j m60))) (beq (land n f) f)
def p6 (m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (s r:ℕ) (p q:List J) (j:d9) (tt:ℕ):Bool:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let h:=lor s r;let i:=lor h m;qaa (qaa (qaa (qaa false (Y7 m60 f e k ws a b p q j tt l n o m) ws0Full) true (qaa false (qaa false (D7 m60 f e k ws a b b h p q j tt l n o m) (beq (lor i b.s1) m60)) kb)) true (qaa false (qaa false (D7 m60 f e k ws a b a h p q j tt l n o m) (beq (lor i a.s1) m60)) ka)) true (qaa false (J5 e k ws a b p q j tt l) (beq i m60))) (beq (land l f) f)
def p7 (l m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (t s:ℕ) (q r:List J) (j:d9) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let h:=lor t s;let i:=lor h n;qaa (qaa (qaa (qaa false (Y9 l m60 f e k ws a b q r j tt m o p n) ws0Full) true (qaa false (qaa false (D9 l m60 f e k ws a b b h q r j tt m o p n) (beq (lor i b.s1) m60)) kb)) true (qaa false (qaa false (D9 l m60 f e k ws a b a h q r j tt m o p n) (beq (lor i a.s1) m60)) ka)) true (qaa false (J9 l e k ws a b q r j tt m) (beq i m60))) (beq (land m f) f)
def Z3 (r m60 m j ls pz:ℕ) (o:ℕ->ℕ->List J->Bool) (ws:List J) (l1:d9):Bool :=
 let doA (a:J) (ka:Bool) (b:J) (kb:Bool) (k e:ℕ) (h l:List J) (f:d9) (tt:ℕ):Bool :=
  qaa
   (qaa
    (I6 m60 m j pz o ws a b k e h l f tt)
    (y6 m60 m j pz o ws a b b k e h l f tt)
    kb)
   (qaa
    (y6 m60 m j pz o ws a b a k e h l f tt)
    (p6 m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let doO (a:J) (ka:Bool) (b:J) (kb:Bool) (k e:ℕ) (h l:List J) (f:d9) (tt:ℕ):Bool :=
  qaa
   (qaa
    (I8 r m60 m j pz o ws a b k e h l f tt)
    (y7 r m60 m j pz o ws a b b k e h l f tt)
    kb)
   (qaa
    (y7 r m60 m j pz o ws a b a k e h l f tt)
    (p7 r m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let q (a:J) (ka:Bool) (h:List J) (p:d9) (i:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    qaa
     (qaa (ih (b::l) (lor k b.s1)) true
      (doO a ka b kb k e h l f (lor a.tt b.tt)))
     true
     (doA a ka b kb k e h l f (land a.tt b.tt)))
   p [] i
 let v (a:J) (ka:Bool) (h:List J) (p:d9) (i:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    qaa (ih (b::l) (lor k b.s1)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (doO a ka b kb k e h l f tt) false (ble tt ls))
      (qaa (doO a ka b kb k e h l f (lor a.tt b.tt)) true (doA a ka b kb k e h l f (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] i
 let x (a:J) (ka:Bool) (h:List J) (p:d9) (i:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    qaa (qaa (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (doA a ka b kb k e h l f tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb k e h l f (land a.tt b.tt))
      (beq b.tt ls)))
   p [] i
 let t (a:J) (ka:Bool) (h:List J) (p:d9) (i:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    qaa (ih (b::l) (lor k b.s1)) true (let tt:=lor a.tt b.tt;
      qaa (doO a ka b kb k e h l f tt) false (ble tt ls)))
   p [] i
 let u (a:J) (ka:Bool) (h:List J) (p:d9) (i:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    qaa (qaa (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (doA a ka b kb k e h l f tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] i
 qaa
  (d9.rec (motive:=fun _=>Bool) false
   (fun a ka _ n _ =>
    qaa
     (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ n ih h i =>
       qaa (ih (a::h) (lor i a.s1)) true (qaa
         (qaa
          (x a ka h n i) (v a ka h n i) (ble a.tt ls))
         (q a ka h n i)
         (beq a.tt ls)))
      l1 [] 0)
     (qaa (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ s ih h i =>
        qaa (ih (a2::h) (lor i a2.s1)) true (qaa
          (u a2 ka2 h s i) (t a2 ka2 h s i) (ble a2.tt ls)))
       n [a] a.s1) true (q a ka [] n 0))
     (beq a.tt ls))
   l1)
  (d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ n ih h i =>
    qaa (ih (a::h) (lor i a.s1)) true (q a ka h n i))
   l1 [] 0)
  (beq ls 0)
def G8 (j m60 f e i ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l1k:d9):Bool:=qaa (Z3 j m60 f e ls pz h ws l1k) (J7 ls (p6 m60 f e pz true h ws) (p7 j m60 f e pz true h ws) l1k) (beq i m60)
def K4 (z0 m60 h e ls pz:ℕ) (s:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e3):Bool :=
 let bOneG (t:Bool) (a b:J) (y v z x:ℕ) (n o:List J) (f:e3) (tt q k l:ℕ):Bool :=
  let i:=xor k l;
  let j:=land k i;
  let z1:=lor (lor z x) j;
   qaa (qaa (qaa false
     (let z2:=sub q b.c;
      qaa false
       (qaa false
        (let p:=xor i j;
         qaa
          (i6 e tt k l j i p a b fun nw =>
           f1 o (j0 f) fun m=>f1 n m fun r=>s tt z2 (nw::b::r))
          (i7 e tt k l j i p a b fun nw =>
           f1 o (j0 f) fun m=>f1 n m fun r=>s tt z2 (nw::b::r))
          t)
        (qaa (l4 tt ws) (l5 z0 tt ws) t))
       (beq (land z2 h) h))
     (beq (lor z1 b.s0) m60)) true (qaa false
     (let za:=sub q a.c;
      qaa false
       (qaa false
        (let p:=xor i j;
         qaa
          (i6 e tt k l j i p a b fun nw =>
           f1 o (j0 f) fun m=>f1 n m fun r=>s tt za (nw::a::r))
          (i7 e tt k l j i p a b fun nw =>
           f1 o (j0 f) fun m=>f1 n m fun r=>s tt za (nw::a::r))
          t)
        (qaa (l4 tt ws) (l5 z0 tt ws) t))
       (beq (land za h) h))
     (beq (lor z1 a.s0) m60))) true (let u:=lor y v;
     qaa false
      (let p:=xor i j;
       qaa false
        (qaa false
         (qaa false
          (qaa
           (i6 e tt k l j i p a b fun nw =>
            f1 o (j0 f) fun m=>f1 n m fun r=>s tt q (nw::r))
           (i7 e tt k l j i p a b fun nw =>
            f1 o (j0 f) fun m=>f1 n m fun r=>s tt q (nw::r))
           t)
          (qaa (l4 tt ws) (l5 z0 tt ws) t))
         (Q2 m60 j i p n o f))
        (qaa (beq (lor u p) m60) true (beq (lor u j) m60)))
      (beq (lor u i) m60))
 let zb (a b:J) (y v z x:ℕ) (n o:List J) (f:e3) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   qaa false
    (let k:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b y v z x n o f tt q k l)
    (beq (land q h) h)
 let zc (a b:J) (y v z x:ℕ) (n o:List J) (f:e3) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   qaa false
    (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b y v z x n o f tt q k l)
    (beq (land q h) h)
 B7 ls zb zc l2
def K5 (zc m60 e i ls pz:ℕ) (z0:Bool) (n:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e3):Bool :=
 let bOneG (x:Bool) (a b:J) (v l:ℕ) (q s:List J) (h:e3) (tt f j o:ℕ):Bool :=
  let t:=xor j o;
  let p:=lor (lor v l) t;
   let mkC (k:J->List J->Bool):Bool :=
    qaa false
     (let y:=land j t;
      let z1:=xor t y;
       qaa
        (i6 i tt j o y t z1 a b fun nw =>
         f1 s (j0 h) fun m=>f1 q m fun r=>k nw r)
        (i7 i tt j o y t z1 a b fun nw =>
         f1 s (j0 h) fun m=>f1 q m fun r=>k nw r)
        x)
     (qaa (l4 tt ws) (l5 zc tt ws) x)
   qaa (qaa (qaa (let u:=sub (sub f a.c) b.c;
     qaa false
      (mkC fun nw r =>
       qaa
        (n tt u (nw::a::b::r))
        (qaa false (n tt u (nw::a::b::r)) (q0 m60 (nw::a::b::r)))
        z0)
      (beq (land u e) e)) true (qaa false
     (let z2:=sub f b.c;
      qaa false (mkC fun nw r=>n tt z2 (nw::b::r)) (beq (land z2 e) e))
     (beq (lor p b.s1) m60))) true (qaa false
     (let za:=sub f a.c;
      qaa false (mkC fun nw r=>n tt za (nw::a::r)) (beq (land za e) e))
     (beq (lor p a.s1) m60))) true (qaa false (mkC fun nw r=>n tt f (nw::r)) (beq p m60))
 let z (a b:J) (v l _ _:ℕ) (q s:List J) (h:e3) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   qaa false
    (let j:=land a.lo b.lo;let o:=land a.hi b.hi;
     bOneG false a b v l q s h tt f j o)
    (beq (land f e) e)
 let zb (a b:J) (v l _ _:ℕ) (q s:List J) (h:e3) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   qaa false
    (let j:=lor a.lo b.lo;let o:=lor a.hi b.hi;
     bOneG true a b v l q s h tt f j o)
    (beq (land f e) e)
 B7 ls z zb l2
def R0 (k target m60 i f nk:ℕ) (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g5 ws;let e:=succ nk;qaa (qaa false (R6 ws fun j l0=>qaa false (qaa (Q7 k m60 i f e sz ls pz h ws l0 [] 0) (J3 k m60 i f ls pz h ws l0 [] 0) (beq sz (succ e))) (beq j m60)) (ble sz (succ e))) true (u4 target ws)
def R4 (j target m60 h i nk:ℕ) (k l:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g5 ws;let f:=succ nk;qaa (qaa false (qaa (qaa (qaa (Af ws fun e l2=>qaa (E0 j m60 h e ls pz true k ws ws []) true (K5 j m60 h i ls pz (beq (succ (succ sz)) f) l ws l2)) (Fa pz h ws fun e l1k=>qaa (E0 j m60 h e ls pz true k ws ws []) true (G8 j m60 h i e ls pz l ws l1k)) (beq (succ sz) f)) (Af ws fun e l2=>qaa (E0 j m60 h e ls pz false k ws ws []) true (K4 j m60 h i ls pz l ws l2)) (beq sz f)) (R6 ws fun e l0=>qaa false (J3 j m60 h i ls pz k ws l0 [] 0) (beq e m60)) (beq sz (succ f))) (ble sz (succ f))) true (u4 target ws)
def w5 (i target f m60 h:ℕ):ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool):=let e:=qah h 5;qau (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>u4 target ws,fun _ _ ws=>u4 target ws) (fun k ih=>qau (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>u5 false target f ws,fun _ _ ws=>u5 true target f ws) (fun k1 _=>qau (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>z6 false i target f ws,fun _ _ ws=>z6 true i target f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun ih0 ih1=>(R0 i target m60 h e (succ (succ k2)) ih0,R4 i target m60 h e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j6 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool:=if nb then (w5 h target e m60 f k).2 ls pz ws else (w5 h target e m60 f k).1 ls pz ws
lemma Q0 (f target h m60 e k:ℕ) : w5 f target h m60 e (k+3) = (R0 f target m60 e (qah e 5) (k+2) (w5 f target h m60 e (k+2)).1, R4 f target m60 e (qah e 5) (k+2) (w5 f target h m60 e (k+2)).1 (w5 f target h m60 e (k+2)).2):=by
 rfl
def B9 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List g2:=if chkT then (if beq (d4 false c) m60 then [⟨ls,pz,c⟩] else []) else if chkS then (if q0 m60 c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j4 (v m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r u:List J) (h:Bool):List g2 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h8 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then l5 v tt ws else l4 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=qah f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other j) m60||beq (lor other n) m60))
  then B9 m60 false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (succ sz) e)||C2 m60 other j n a.s0 a.a0)
  then B9 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (succ sz) e)||C2 m60 other j n b.s0 b.a0)
  then B9 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B9 m60 (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j7 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List g2
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e4 d b
  let r:=g7 j k h
  j4 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j4 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j7 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i4 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g2
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e4 d a
  j7 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i4 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def G0 (j m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (i:ℕ) (r m:List J):List g2 :=
 let tt:=xor j a.tt
 if !C0 ls a.tt tt then [] else
 let k:=sub pz a.c
 if !beq (land k e) e then [] else
 if !r7 j tt ws then [] else
 let n:=xor m60 a.lo
 let o:=xor m60 a.hi
 let nw:J:=⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let h:=lor (lor i (d4 false m)) a.a0
 (if ble sz f&&beq h m60 then [⟨tt,k,nw::r⟩] else []) ++
 (let l:=sub k a.c
  if ble (succ sz) f&&beq (land l e) e&&beq (lor h a.s0) m60
  then [⟨tt,l,nw::a::r⟩] else [])
def u6 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g2
 | [],_,_=>[]
 | a::post,j,e =>
  G0 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  u6 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def r8 (h m60 f nk:ℕ) (p:Bool×g2):List (Bool×g2) :=
 let sz:=g5 p.2.ws
 let e:=succ nk
 if !p.1||beq sz (succ e) then
  if beq (d4 false p.2.ws) m60 then
   (i4 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u6 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) : (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:g2->Bool) : (B9 m60 chkT chkS ls pz c).any f = if chkT then (beq (d4 false c) m60&&f ⟨ls,pz,c⟩) else if chkS then (q0 m60 c&&f ⟨ls,pz,c⟩) else f ⟨ls,pz,c⟩:=by
 unfold B9;cases chkT <;> cases chkS <;> cases beq (d4 false c) m60 <;> cases q0 m60 c <;> simp
lemma P5 (nw a b:J) (f h e:List J) : d4 false (nw::a::b::g7 f h e) = lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g7,l7,m9,B2,Y2,e4,i2];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (d4 false f).testBit r <;> cases (d4 false h).testBit r <;> cases (d4 false e).testBit r <;> rfl
lemma B0 (nw a:J) (f h e:List J) : d4 false (nw::a::g7 f h e) = lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g7,l7,m9,B2,Y2,e4,i2];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (d4 false f).testBit r <;> cases (d4 false h).testBit r <;> cases (d4 false e).testBit r <;> rfl
lemma Wl (q m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n:ℕ) (o p i:List J) : (qaa false (I9 m60 f (qah f 5) pz m ws a b n (b5 i) o p (q1 i) (land a.tt b.tt)) (h8 ls a.tt b.tt (land a.tt b.tt))) = (j4 q m60 f false e (succ e) ls pz ws a b a.s0 b.s0 n (g7 o p i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold I9 i6 j4 g7;simp only [e2,j9,X4,l7,af,qab,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,qab]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,qab]
     cases l4 (land a.tt b.tt) ws
     . simp []
     . simp only [↓reduceIte,ac,qab,l,k,j,
        ae,af,ad,ag,ah,ai,
        qaf,qaD,bi,k5,k6]
       cases beq (lor (lor n (d4 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
lemma Ws (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (o:ℕ) (p q i:List J) : (qaa false (J2 m m60 f (qah f 5) pz n ws a b o (b5 i) p q (q1 i) (lor a.tt b.tt)) (h8 ls a.tt b.tt (lor a.tt b.tt))) = (j4 m m60 f false e (succ e) ls pz ws a b a.s0 b.s0 o (g7 p q i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold J2 i7 j4 g7;simp only [e2,j9,X4,l7,af,qab,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,qab]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,qab]
     cases l5 m (lor a.tt b.tt) ws
     . simp []
     . simp only [↓reduceIte,ac,qab,l,k,j,
        ae,af,ad,ag,ah,ai,
        qaf,qaD,bi,k5,k6]
       cases beq (lor (lor o (d4 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
lemma Q1 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) : ∀ n i o, J3 k m60 e (qah e 5) ls pz h ws (q1 n) i o =
    (i4 k m60 e false f (succ f) ls pz ws n i o).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a i n m l,
   m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b q j ih2 m l =>
     qaa (qaa (ih2 (b::m) (lor l b.s0)) true (f2 (lor a.tt b.tt) fun tt=>qaa false (J2 k m60 e (qah e 5) pz h ws a b l q i m j tt) (h8 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt=>qaa false (I9 m60 e (qah e 5) pz h ws a b l q i m j tt) (h8 ls a.tt b.tt tt)))
    (q1 n) m l =
   (j7 k m60 e false f (succ f) ls pz ws a a.s0 i n m l).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i n;induction n with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro m l;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>qaa false (J2 k m60 e (qah e 5) pz h ws a b l (b5 j) i m (q1 j) tt) (h8 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt=>qaa false (I9 m60 e (qah e 5) pz h ws a b l (b5 j) i m (q1 j) tt) (h8 ls a.tt b.tt tt))=_;rw [e0,e0,ih];simp only [j7,e4,qaf];rw [Bool.or_assoc];congr 1
   . rw [c9];simpa only [g7,ax] using Wl k m60 e f ls pz h ws a b l i m j
   . congr 1;rw [c9];simpa only [g7,ax] using Ws k m60 e f ls pz h ws a b l i m j
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a r ih =>
  intro i o
  conv_lhs=>unfold J3
  change qaa (motive:=fun _=>Bool) (J3 k m60 e (qah e 5) ls pz h ws (q1 r) (a::i) (lor o a.s0)) true _=_;rw [e0,ih];simp only [i4,e4,qaf];congr 1;exact p a i r [] o
lemma Ec (j m60 e f sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (z0:sz<=f) : ∀ t k p, Q7 j m60 e (qah e 5) f sz ls pz n ws (q1 t) k p =
    (i4 j m60 e false f sz ls pz ws t k p).any (fun s=>n s.ls s.pz s.ws):=by
 have z:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have y:ble sz f=true:=ble_eq.mpr z0
 have x:∀ (i:Bool) (a b:J) (l:ℕ) (k m h:List J),
   (qaa false
    (f2 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun o =>
     qaa false
      (f2 (if i then lor a.lo b.lo else land a.lo b.lo) fun q =>
       f2 (if i then lor a.hi b.hi else land a.hi b.hi) fun r =>
        G1 j m60 e (qah e 5) f sz pz n ws i a b l (b5 h) k m (q1 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) o q r)
      (beq (land o e) e))
    (h8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j4 j m60 e false f sz ls pz ws a b a.s0 b.s0 l (g7 k m h) h i).any (fun s=>n s.ls s.pz s.ws):=by
  intro i a b l k m h;unfold G1 i6 i7 j4 g7
  simp only [c9,e2,o2,j9,X4,l7,z,y,
   af,ae,ad,ag,ah,ai]
  cases i <;> simp only [↓reduceIte,qab]
  . cases h8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,qab]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,qab]
        cases l4 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,qab,qaf,k5,k6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,qbj];congr 1;congr 1
          . rw [qbd]
          . congr 1
            . rw [qbd]
  . cases h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,qab]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,qab]
        cases l5 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,qab,qaf,k5,k6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,qbj];congr 1;congr 1
          . rw [qbd]
          . congr 1
            . rw [qbd]
 intro t;induction t with
 | nil=>intro _ _;rfl
 | cons a v ih =>
  intro k p
  conv_lhs=>unfold Q7
  change qaa (motive:=fun _=>Bool) (Q7 j m60 e (qah e 5) f sz ls pz n ws (q1 v) (a::k) (lor p a.s0)) true _=_;rw [e0,ih];simp only [i4,e4,qaf];congr 1;clear ih
  have z1:∀ rem2 m l,
    m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b u h ih2 m l =>
      qaa (qaa (ih2 (b::m) (lor l b.s0)) true (f2 (lor a.tt b.tt) fun tt =>
        qaa false
         (f2 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun o =>
          qaa false
           (f2 (lor a.lo b.lo) fun q=>f2 (lor a.hi b.hi) fun r =>
            G1 j m60 e (qah e 5) f sz pz n ws true a b l u k m h tt o q r)
           (beq (land o e) e))
         (h8 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt =>
        qaa false
         (f2 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun o =>
          qaa false
           (f2 (land a.lo b.lo) fun q=>f2 (land a.hi b.hi) fun r =>
            G1 j m60 e (qah e 5) f sz pz n ws false a b l u k m h tt o q r)
           (beq (land o e) e))
         (h8 ls a.tt b.tt tt)))
     (q1 rem2) m l =
    (j7 j m60 e false f sz ls pz ws a a.s0 k rem2 m l).any (fun s=>n s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro m l;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) _)) true (f2 (land a.tt b.tt) _)=_;rw [e0,e0,ih2];simp only [j7,e4,qaf,ax];congr 1
    . rw [c9];have hF:=x false a b l k m h;simp only [qab,↓reduceIte,g7] at hF;exact hF
    . congr 1;rw [c9];have hT:=x true a b l k m h;simp only [↓reduceIte,g7] at hT;exact hT
  exact z1 v [] p
lemma Y5 (k m60 f l i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J) (u:sz<=i) (v:e=ble (succ sz) i) : ∀ p j, E0 k m60 f l ls pz e m ws p j=true ->
    (u6 k m60 f i sz ls pz ws p j (b5 j)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have q:ble sz i=true:=ble_eq.mpr u;intro p;induction p with
 | nil=>intro _ h;cases h
 | cons a n ih =>
  intro j h;change qaa (motive:=fun _=>Bool) (E0 k m60 f l ls pz e m ws n (a::j)) true _=true at h;rw [e0,qac] at h;simp only [u6,qaf,qac];rcases h with h1 | h2
  . left;unfold G0;simp only [Z9,e2,j9,l7] at h1
    by_cases hw:beq (lor l a.s1) m60=true
    . simp only [hw,↓reduceIte] at h1
      by_cases hp:C0 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) f) f=true
        . simp only [hg,↓reduceIte] at h1
          by_cases hf:r7 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,o2,qac] at h1
            simp only [hp,hg,hf,ac,qab,↓reduceIte,qaf,
             k5,List.any_cons,qaD,bi,q,ae,
             <- v,l7,qac]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d4 false j) (d4 false n)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte] at hk
                by_cases o:beq (land (sub (sub pz a.c) a.c) f) f=true
                . simp only [o,↓reduceIte] at hk
                  by_cases r:beq (lor (lor (lor (d4 false j) (d4 false n)) a.a0) a.s0) m60=true
                  . simp only [r,↓reduceIte] at hk;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ha,o⟩,r⟩,hk⟩
                  . simp only [r] at hk;cases hk
                . simp only [o] at hk;cases hk
              . simp only [ha] at hk;cases hk
          . simp only [hf] at h1;cases h1
        . simp only [hg] at h1;cases h1
      . simp only [hp] at h1;cases h1
    . simp only [hw] at h1;cases h1
  . right
    have t:b5 (a::j)=lor (b5 j) a.s0:=by
     change a.s0|||b5 j=b5 j|||a.s0;exact bh _ _
    rw [<- t];exact ih (a::j) h2
abbrev H9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (a:J) (pre:List J) (l:e3) (mid:List J) (pm1 pm0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (a:J) (pre:List J) (l:e3) (mid:List J) (pm1 pm0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (qaa (f2 (lor a.tt b.tt) fun tt=>qaa (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) (qaa (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) (beq b.tt ls))) l mid pm1 pm0
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (a:J) (pre:List J) (l:e3) (mid:List J) (pm1 pm0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (qaa (qaa (f2 (land a.tt b.tt) fun tt=>qaa (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls)) (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev L1 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (a:J) (pre:List J) (l:e3) (mid:List J) (pm1 pm0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>qaa (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev K9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (a:J) (pre:List J) (l:e3) (mid:List J) (pm1 pm0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (qaa (f2 (land a.tt b.tt) fun tt=>qaa (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev S0 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (l:e3) (pre:List J) (pre1 pre0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0=>qaa (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (H9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev S1 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (l:e3) (pre:List J) (pre1 pre0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0 => qaa (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (qaa (qaa (O2 ls doAnd doOr a pre rest [] pre1 pre0) (O3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls)) (H9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev S2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (l:e3) (pre:List J) (pre1 pre0:ℕ):Bool := e3.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a2 _ _ rest2 ih pre pre1 pre0 => qaa (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (qaa (K9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (L1 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma Y4 (z0 m60 q m sz ls pz:ℕ) (u:ℕ->ℕ->List J->Bool) (ws:List J) (r z:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (za:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) -> h8 ls a.tt b.tt (land a.tt b.tt)=true -> r a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true ->
   (j4 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b8 e) (b8 f)) (g7 e f i) i false).any (fun s=>u s.ls s.pz s.ws)=true)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   z a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true ->
   (j4 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b8 e) (b8 f)) (g7 e f i) i true).any (fun s=>u s.ls s.pz s.ws)=true) :
  B7 ls r z (e5 ws)=true ->
   (i4 z0 m60 q true m sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (b8 xs) x.s1=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s1=x.s1|||b8 xs;exact bh _ _
 have v:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact bh _ _
 have l:∀ (e f:List J) (b:J),lor (lor (b8 e) (b8 f)) b.s1=lor (b8 e) (b8 (b::f)):=fun e f b=>by
  change (b8 e|||b8 f)|||b.s1=b8 e|||(b.s1|||b8 f);rw [bg,bh (b8 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [bg,bh (b5 f) b.s0]
 have k:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zt;have:=ble_eq.mpr (qax zt);rw [this] at h;cases h
 unfold B7;dsimp only
 have zf:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (ls=0\/a.tt=ls) ->
   H9 r z a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true ->
   (j7 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zn h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>z a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)) true (f2 (land a.tt b.tt) fun tt=>r a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)=true at h;rw [e0,e0,c9,c9,qac,qac] at h;simp only [j7,e4,qaf,qac];rcases h with h1 | h2 | h3
   . left;left;exact za a b e f i n (n4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zn h3
 have zu:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   O3 ls r z a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true ->
   (j7 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change qaa (motive:=fun _=>Bool) _ true _=true at h;rw [e0,qac] at h;simp only [j7,e4,qaf,qac];rcases h with h1 | h2
   . simp only [c9,e2,o2] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,qac] at h1;have zr:b.tt=ls:=beq_eq.mp zc;rcases h1 with ha1 | ho1
       . left;left;exact za a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qae zr)))) ha1
       . left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qae zr)))) ho1
     . simp only [zc,qab,↓reduceIte] at h1
       cases p:ble (lor a.tt b.tt) ls
       . simp only [p,qab,↓reduceIte] at h1;left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad (k _ _ p))))) h1
       . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zv:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   O2 ls r z a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true ->
   (j7 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true _) true _=true at h;rw [e0,e0,qac,qac] at h;simp only [j7,e4,qaf,qac];rcases h with h1 | h2 | h3
   . left;left;simp only [c9,e2] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qae (beq_eq.mp zc))))) h1
     . simp only [zc,qab,↓reduceIte] at h1
       cases zk:ble b.tt ls
       . simp only [zk,qab,↓reduceIte] at h1
         cases zd:ble (land a.tt b.tt) ls
         . simp only [zd,qab,↓reduceIte] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad (k _ _ zd))))) h1
         . simp only [zd,↓reduceIte] at h1;cases h1
       . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [c9] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (Y0 a.tt b.tt);exact zh a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zp:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   L1 ls z a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true ->
   (j7 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change qaa (motive:=fun _=>Bool) _ true _=true at h;rw [e0,qac] at h;simp only [j7,e4,qaf,qac];rcases h with h1 | h2
   . simp only [c9,e2] at h1
     cases p:ble (lor a.tt b.tt) ls
     . simp only [p,qab,↓reduceIte] at h1;left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad (k _ _ p))))) h1
     . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zq:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   K9 ls r z a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true ->
   (j7 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true _) true _=true at h;rw [e0,e0,qac,qac] at h;simp only [j7,e4,qaf,qac];rcases h with h1 | h2 | h3
   . left;left;simp only [c9,e2] at h1
     cases zk:ble b.tt ls
     . simp only [zk,qab,↓reduceIte] at h1
       cases zd:ble (land a.tt b.tt) ls
       . simp only [zd,qab,↓reduceIte] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad (k _ _ zd))))) h1
       . simp only [zd,↓reduceIte] at h1;cases h1
     . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [c9] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (Y0 a.tt b.tt);exact zh a b e f i n (n4 _ _ _ _ |>.mpr (qad (qad (qad z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zg:∀ j e,
   ws=e.reverse++j ->
   ls=0 ->
   S0 r z (e5 j) e (b8 e) (b5 e)=true ->
   (i4 z0 m60 q true m sz ls pz ws j e (b8 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a z1 ih =>
   intro e n zn h;change qaa (motive:=fun _=>Bool) _ true _=true at h;rw [e0,qac] at h;simp only [i4,e4,qaf,qac];rcases h with h1 | h2
   . left;have zb:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zm:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zb,zm] at h1;rw [zb];exact zf a e z1 [] (by simpa using n) (qae zn) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) zn h2
 have zl:∀ j e,
   ws=e.reverse++j ->
   S1 ls r z (e5 j) e (b8 e) (b5 e)=true ->
   (i4 z0 m60 q true m sz ls pz ws j e (b8 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a z1 ih =>
   intro e n h;change qaa (motive:=fun _=>Bool) _ true _=true at h;rw [e0,qac] at h;simp only [i4,e4,qaf,qac];rcases h with h1 | h2
   . left;have zb:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zm:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [e2] at h1
     by_cases ze:beq a.tt ls=true
     . simp only [ze,↓reduceIte] at h1;exact zf a e z1 [] (by simpa using n) (qad (beq_eq.mp ze)) h1
     . simp only [ze,qab,↓reduceIte] at h1;rw [e2] at h1
       cases p:ble a.tt ls
       . simp only [p,qab,↓reduceIte] at h1;exact zv a e z1 [] (by simpa using n) (k _ _ p) h1
       . simp only [p,↓reduceIte] at h1;exact zu a e z1 [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) h2
 have zo:∀ j e,
   ws=e.reverse++j ->
   S2 ls r z (e5 j) e (b8 e) (b5 e)=true ->
   (i4 z0 m60 q true m sz ls pz ws j e (b8 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a2 zi ih =>
   intro e n h;change qaa (motive:=fun _=>Bool) _ true _=true at h;rw [e0,qac] at h;simp only [i4,e4,qaf,qac];rcases h with h1 | h2
   . left;have zb:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zm:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [e2] at h1
     cases p:ble a2.tt ls
     . simp only [p,qab,↓reduceIte] at h1;exact zq a2 e zi [] (by simpa using n) (k _ _ p) h1
     . simp only [p,↓reduceIte] at h1;exact zp a2 e zi [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a2::e) (by simpa [ay,ax] using n) h2
 intro h;rw [e2] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zg ws [] rfl (beq_eq.mp h0) h
 . simp only [h0,qab,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z1 =>
    change qaa (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [e2] at h
    by_cases ze:beq a.tt ls=true
    . simp only [ze,↓reduceIte] at h;rw [e0,qac] at h;simp only [i4,e4,qaf,qac];rcases h with h1 | h2
      . left;exact zf a [] z1 [] rfl (qad (beq_eq.mp ze)) h1
      . right;have zw:b8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zx:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zs:lor 0 a.s1=b8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zw,<- zx] at h2;rw [zs];exact zo z1 [a] rfl h2
    . simp only [ze,qab,↓reduceIte] at h;exact zl (a::z1) [] rfl h
lemma W9 (z2 m60 r n sz ls pz:ℕ) (z:ℕ->ℕ->List J->Bool) (ws:List J) (x1:(ws.map J.tt).Nodup) (t z1:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (zi:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) ->
   (j4 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (b8 e) (b8 f)) (g7 e f i) i false).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true)
  (zt:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j4 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (b8 e) (b8 f)) (g7 e f i) i true).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z1 a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true) :
  (i4 z2 m60 r true n sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   B7 ls t z1 (e5 ws)=true:=by
 have p:∀ (x:J) (xs:List J),lor (b8 xs) x.s1=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s1=x.s1|||b8 xs;exact bh _ _
 have z0:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact bh _ _
 have l:∀ (e f:List J) (b:J),lor (lor (b8 e) (b8 f)) b.s1=lor (b8 e) (b8 (b::f)):=fun e f b=>by
  change (b8 e|||b8 f)|||b.s1=b8 e|||(b.s1|||b8 f);rw [bg,bh (b8 f) b.s1]
 have u:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [bg,bh (b5 f) b.s0]
 have k:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold B7;dsimp only
 have zn:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (j7 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   H9 t z1 a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f o h;simp only [j7,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>z1 a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)) true (f2 (land a.tt b.tt) fun tt=>t a b (lor (b8 e) (b8 f)) (b8 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)=true;rw [e0,e0,c9,c9,qac,qac];rcases h with (h1 | h2) | h3
   . left;exact (zi a b e f i o h1).2
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) h3
 have xa:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j7 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   O3 ls t z1 a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh h;simp only [j7,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) _ true _=true;rw [e0,qac];rcases h with (h1 | h2) | h3
   . left;simp only [c9,e2,o2];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(n4 _ _ _ _).mp za;have zp:land a.tt b.tt<=ls:=le_trans (X6 a.tt b.tt) zh;have x2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact h | omega
     simp only [beq_eq.mpr x2,↓reduceIte,qac,zc,true_or]
   . left;simp only [c9,e2,o2];have ⟨za,zc⟩:=zt a b e f i o h2
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,qac,zc,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(n4 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       simp only [zl,k _ _ ze,↓reduceIte,qab,zc]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh h3
 have xb:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls ->
   (j7 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   O2 ls t z1 a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q h;simp only [j7,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true _) true _=true;rw [e0,e0,qac,qac];rcases h with (h1 | h2) | h3
   . left;simp only [c9,e2];have ⟨za,zc⟩:=zi a b e f i o h1
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,zc]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(n4 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       have zq:ls < b.tt:=lt_of_lt_of_le ze (Ds a.tt b.tt);simp only [zl,k _ _ zq,k _ _ ze,↓reduceIte,qab,zc]
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q h3
 have zx:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ j,b.tt≠ls) ->
   (j7 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   L1 ls z1 a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [j7,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) _ true _=true;rw [e0,qac];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(n4 _ _ _ _).mp (zi a b e f i o h1).1;have zp:land a.tt b.tt<=ls:=le_trans (X6 a.tt b.tt) zh;rcases hpor' with h | h | h | h <;> first | exact m h | exact q h | exact zb h | omega
   . left;simp only [c9,e2];have ⟨za,zc⟩:=zt a b e f i o h2;have hpor':=(n4 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     simp only [k _ _ ze,↓reduceIte,qab,zc]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh (fun x hx=>zg x (by simp [hx])) h3
 have zy:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->(∀ b ∈ j,b.tt≠ls) ->
   (j7 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (b8 e) (b8 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K9 ls t z1 a e (e5 j) f (lor (b8 e) (b8 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [j7,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) (qaa (motive:=fun _=>Bool) _ true _) true _=true;rw [e0,e0,qac,qac];rcases h with (h1 | h2) | h3
   . left;simp only [c9,e2];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(n4 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     have zq:ls < b.tt:=lt_of_lt_of_le ze (Ds a.tt b.tt);simp only [k _ _ zq,k _ _ ze,↓reduceIte,qab,zc]
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q (fun x hx=>zg x (by simp [hx])) h3
 have zo:∀ j e,
   ws=e.reverse++j ->
   (i4 z2 m60 r true n sz ls pz ws j e (b8 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   S0 t z1 (e5 j) e (b8 e) (b5 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a v ih =>
   intro e o h;simp only [i4,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) _ true _=true;rw [e0,qac];rcases h with h1 | h2
   . left;have zj:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zu:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zj] at h1;rw [zj,zu];exact zn a e v [] (by simpa using o) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) h2
 have zs:∀ j e,
   ws=e.reverse++j ->
   ls≠0 ->
   (i4 z2 m60 r true n sz ls pz ws j e (b8 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   S1 ls t z1 (e5 j) e (b8 e) (b5 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a v ih =>
   intro e o m h;simp only [i4,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) _ true _=true;rw [e0,qac];rcases h with h1 | h2
   . left;have zj:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zu:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zj] at h1;rw [zj,zu];rw [e2]
     by_cases zm:beq a.tt ls=true
     . simp only [zm,↓reduceIte];exact zn a e v [] (by simpa using o) h1
     . simp only [zm,qab,↓reduceIte];have q:a.tt≠ls:=fun he=>zm (beq_eq.mpr he)
       cases zd:ble a.tt ls
       . simp only [];exact xb a e v [] (by simpa using o) m q h1
       . simp only [];exact xa a e v [] (by simpa using o) m q (ble_eq.mp zd) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) m h2
 have zv:∀ j e,
   ws=e.reverse++j ->
   ls≠0->(∀ x ∈ j,x.tt≠ls) ->
   (i4 z2 m60 r true n sz ls pz ws j e (b8 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   S2 ls t z1 (e5 j) e (b8 e) (b5 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zk ih =>
   intro e o m zg h;have zr:a2.tt≠ls:=zg a2 (by simp);have zf:∀ x ∈ zk,x.tt≠ls:=fun x hx=>zg x (by simp [hx]);simp only [i4,e4,qaf,qac] at h;change qaa (motive:=fun _=>Bool) _ true _=true;rw [e0,qac];rcases h with h1 | h2
   . left;have zj:b8 e=lor (b8 e) (b8 []):=by change b8 e=b8 e|||0;simp
     have zu:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zj] at h1;rw [zj,zu]
     cases zd:ble a2.tt ls
     . simp only [];exact zy a2 e zk [] (by simpa using o) m zr zf h1
     . simp only [];exact zx a2 e zk [] (by simpa using o) m zr (ble_eq.mp zd) zf h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a2::e) (by simpa [ay,ax] using o) m zf h2
 intro h;rw [e2]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zo ws [] rfl h
 . simp only [h0,qab,↓reduceIte];have m:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a v =>
    change qaa (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [e2]
    by_cases zm:beq a.tt ls=true
    . simp only [zm,↓reduceIte];rw [e0,qac];simp only [i4,e4,qaf,qac] at h;rcases h with h1 | h2
      . left;exact zn a [] v [] rfl h1
      . right;have xc:b8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xd:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zz:lor 0 a.s1=b8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zw:a.tt ∉ v.map J.tt:=(List.nodup_cons.mp x1).1
        have zf:∀ x ∈ v,x.tt≠ls:=fun x hx he =>
         zw (mem_map.mpr ⟨x,hx,he.trans (beq_eq.mp zm).symm⟩)
        rw [zz] at h2;rw [<- xc,<- xd];exact zv v [a] rfl m zf h2
    . simp only [zm,qab,↓reduceIte];exact zs (a::v) [] rfl m h
lemma Dt (pz k ls:ℕ) (q r:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e3->ℕ->Bool) (hA:∀ a b h e f j tt, q a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (b8 j) e f (f5 pz k j) tt = fAnd a b h (b8 j) (lor (b5 e) (b5 f)) (b5 j) e f (e5 j) tt) (hO:∀ a b h e f j tt, r a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (b8 j) e f (f5 pz k j) tt = fOr a b h (b8 j) (lor (b5 e) (b5 f)) (b5 j) e f (e5 j) tt) (ws:List J) : J7 ls q r (f5 pz k ws)=B7 ls fAnd fOr (e5 ws):=by
 have p:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact bh _ _
 have n:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [bg,bh (b5 f) b.s0]
 have z1:∀ e:List J,b5 e=lor (b5 e) (b5 []):=fun e=>by change b5 e=b5 e|||0;simp
 have zb:∀ a:J,a.s0=b5 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:J):=beq (land (sub pz w.c) k) k
 let iF (a:J) (ka:Bool) (e:List J) (i:d9):=d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>qaa (qaa (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (q a ka b kb h m e f j (land a.tt b.tt))) i
 let iL (a:J) (ka:Bool) (e:List J) (i:d9):=d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>qaa (ih (b::f) (lor h b.s1)) true (qaa (let tt:=lor a.tt b.tt;qaa (r a ka b kb h m e f j tt) false (ble tt ls)) (qaa (r a ka b kb h m e f j (lor a.tt b.tt)) true (q a ka b kb h m e f j (land a.tt b.tt))) (beq b.tt ls))) i
 let iG (a:J) (ka:Bool) (e:List J) (i:d9):=d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>qaa (qaa (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (qaa (qaa (let tt:=land a.tt b.tt;qaa (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls)) (q a ka b kb h m e f j (land a.tt b.tt)) (beq b.tt ls))) i
 let iLN (a:J) (ka:Bool) (e:List J) (i:d9):=d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>qaa (ih (b::f) (lor h b.s1)) true (let tt:=lor a.tt b.tt;qaa (r a ka b kb h m e f j tt) false (ble tt ls))) i
 let iGN (a:J) (ka:Bool) (e:List J) (i:d9):=d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>qaa (qaa (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (qaa (let tt:=land a.tt b.tt;qaa (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls))) i
 have t:∀ a e i f h,iF a (ck a) e (f5 pz k i) f h=H9 fAnd fOr a e (e5 i) f h (lor (b5 e) (b5 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iF,ck,f5,e5,H9] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z2:∀ a e i f h,iL a (ck a) e (f5 pz k i) f h=O3 ls fAnd fOr a e (e5 i) f h (lor (b5 e) (b5 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iL,ck,f5,e5,O3] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have za:∀ a e i f h,iG a (ck a) e (f5 pz k i) f h=O2 ls fAnd fOr a e (e5 i) f h (lor (b5 e) (b5 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iG,ck,f5,e5,O2] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z:∀ a e i f h,iLN a (ck a) e (f5 pz k i) f h=L1 ls fOr a e (e5 i) f h (lor (b5 e) (b5 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iLN,ck,f5,e5,L1] at ih ⊢;rw [hO,n,ih (b::f) (lor h b.s1)];rfl
 have z0:∀ a e i f h,iGN a (ck a) e (f5 pz k i) f h=K9 ls fAnd fOr a e (e5 i) f h (lor (b5 e) (b5 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iGN,ck,f5,e5,K9] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have y:∀ i e l,d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>qaa (ih (a::e) (lor l a.s1)) true (iF a ka e o [] l)) (f5 pz k i) e l=S0 fAnd fOr (e5 i) e l (b5 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f5,e5,S0];rw [t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have v:∀ i e l,d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>qaa (ih (a::e) (lor l a.s1)) true (qaa (qaa (iG a ka e o [] l) (iL a ka e o [] l) (ble a.tt ls)) (iF a ka e o [] l) (beq a.tt ls))) (f5 pz k i) e l=S1 ls fAnd fOr (e5 i) e l (b5 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f5,e5,S1];rw [za,z2,t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have u:∀ i e l,d9.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ s ih e l=>qaa (ih (a2::e) (lor l a2.s1)) true (qaa (iGN a2 ka2 e s [] l) (iLN a2 ka2 e s [] l) (ble a2.tt ls))) (f5 pz k i) e l=S2 ls fAnd fOr (e5 i) e l (b5 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a2 s ih=>intro e l;dsimp only [f5,e5,S2];rw [z0,z,p,<- z1 e,ih (a2::e) (lor l a2.s1)]
 unfold J7 B7;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a o=>change qaa (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=t a [] o [] 0;dsimp only [iF,ck] at hF;rw [v (a::o) [] 0,u o [a] a.s1,hF,<- zb a];rfl
 . exact y ws [] 0
lemma Vl (m60 f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (l h:ℕ) (k m:List J) (i:d9) (tt:ℕ) : qaa (qaa (I6 m60 f e pz j ws a b l h k m i tt) (y6 m60 f e pz j ws a b b l h k m i tt) kb) (qaa (y6 m60 f e pz j ws a b a l h k m i tt) (p6 m60 f e pz false j ws a true b true l h k m i tt) kb) ka = p6 m60 f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [I6,y6,p6,e2]
lemma Vv (k m60 f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (m h:ℕ) (l n:List J) (i:d9) (tt:ℕ) : qaa (qaa (I8 k m60 f e pz j ws a b m h l n i tt) (y7 k m60 f e pz j ws a b b m h l n i tt) kb) (qaa (y7 k m60 f e pz j ws a b a m h l n i tt) (p7 k m60 f e pz false j ws a true b true m h l n i tt) kb) ka = p7 k m60 f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [I8,y7,p7,e2]
lemma Dv (o m60 f e p ls pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) : G8 o m60 f e p ls pz i ws (f5 pz f ws) = J7 ls (p6 m60 f e pz (beq p m60) i ws) (p7 o m60 f e pz (beq p m60) i ws) (f5 pz f ws):=by
 unfold G8
 cases h:beq p m60
 . change Z3 o m60 f e ls pz i ws (f5 pz f ws)=_
   have h1:Z3 o m60 f e ls pz i ws (f5 pz f ws) =
    J7 ls
     (fun a ka b kb m j l n k tt =>
      qaa
       (qaa
        (I6 m60 f e pz i ws a b m j l n k tt)
        (y6 m60 f e pz i ws a b b m j l n k tt) kb)
       (qaa
        (y6 m60 f e pz i ws a b a m j l n k tt)
        (p6 m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (fun a ka b kb m j l n k tt =>
      qaa
       (qaa
        (I8 o m60 f e pz i ws a b m j l n k tt)
        (y7 o m60 f e pz i ws a b b m j l n k tt) kb)
       (qaa
        (y7 o m60 f e pz i ws a b a m j l n k tt)
        (p7 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (f5 pz f ws):=rfl
   rw [h1]
   have hA:(fun a ka b kb m j l n k tt =>
     qaa
      (qaa
       (I6 m60 f e pz i ws a b m j l n k tt)
       (y6 m60 f e pz i ws a b b m j l n k tt) kb)
      (qaa
       (y6 m60 f e pz i ws a b a m j l n k tt)
       (p6 m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     p6 m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact Vl ..
   have hO:(fun a ka b kb m j l n k tt =>
     qaa
      (qaa
       (I8 o m60 f e pz i ws a b m j l n k tt)
       (y7 o m60 f e pz i ws a b b m j l n k tt) kb)
      (qaa
       (y7 o m60 f e pz i ws a b a m j l n k tt)
       (p7 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     p7 o m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact Vv ..
   rw [hA,hO]
 . rfl
abbrev f7 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (qah guard 5) zc⟩
abbrev B4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 f2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  qaa false
   (f2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    f2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    f2 (xor zlo zhi) fun zs1 =>
    f2 (land zlo zs1) fun zs0 =>
    f2 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     qaa (qaa (qaa false (f2 (sub pz0 b.c) fun pzb=>qaa false (qaa false (f2 (xor zs1 zs0) fun za0=>qaa (i6 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pzb (nw::b::r)) (i7 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pzb (nw::b::r)) isOr) (qaa (l4 tt ws) (l5 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (qaa false (f2 (sub pz0 a.c) fun pza=>qaa false (qaa false (f2 (xor zs1 zs0) fun za0=>qaa (i6 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pza (nw::a::r)) (i7 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pza (nw::a::r)) isOr) (qaa (l4 tt ws) (l5 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (f2 (lor (lor (b8 pre) (b8 mid)) (b8 post)) fun other1=>qaa false (f2 (xor zs1 zs0) fun za0=>qaa false (qaa false (qaa false (qaa (i6 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pz0 (nw::r)) (i7 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>next tt pz0 (nw::r)) isOr) (qaa (l4 tt ws) (l5 cell tt ws) isOr)) (Q2 m60 zs0 zs1 za0 pre mid (e5 post))) (qaa (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
abbrev B5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 f2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  qaa false
   (f2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    f2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    f2 (xor zlo zhi) fun zs1 =>
    f2 (lor (lor (lor (b8 pre) (b8 mid)) (b8 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      qaa false (f2 (land zlo zs1) fun zs0=>f2 (xor zs1 zs0) fun za0=>qaa (i6 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>k nw r) (i7 (qah guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f1 mid (j0 (e5 post)) fun m=>f1 pre m fun r=>k nw r) isOr) (qaa (l4 tt ws) (l5 cell tt ws) isOr)
     qaa (qaa (qaa (f2 (sub (sub pz0 a.c) b.c) fun pzab=>qaa false (mkC fun nw r=>qaa (next tt pzab (nw::a::b::r)) (qaa false (next tt pzab (nw::a::b::r)) (q0 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (qaa false (f2 (sub pz0 b.c) fun pzb=>qaa false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (qaa false (f2 (sub pz0 a.c) fun pza=>qaa false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (qaa false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Yl (n m60 e f sz ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (zg:succ sz=f) : G8 n m60 e (qah e 5) (b5 ws) ls pz l ws (f5 pz e ws)=true ->
   (i4 n m60 e true f sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have z2:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have z1:ble sz f=true:=ble_eq.mpr (by omega);have z0:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zc:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zb:beq (succ sz) f=true:=beq_eq.mpr zg;have za:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (o:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if o then p7 n m60 e (qah e 5) pz (beq (b5 ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b8 j) (b8 k)) (b8 i) j k (f5 pz e i) (lor a.tt b.tt)
    else p6 m60 e (qah e 5) pz (beq (b5 ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b8 j) (b8 k)) (b8 i) j k (f5 pz e i) (land a.tt b.tt))=true ->
   (j4 n m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (b8 j) (b8 k)) (g7 j k i) i o).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro o a b j k i q m h
  cases o <;> (
   simp only [p6,p7,qab,↓reduceIte] at m h;obtain ⟨zh,h⟩:=f9 h;rw [e0,e0,e0,qac,qac,qac] at h;unfold j4
   simp only [qab,↓reduceIte,m,zh,ac,z2,z1,z0,zc,zb,za,
    ad,ae,ag,ah,ai,
    k7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold J5 at h1 | unfold J9 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only [k7] at hb
     (first | unfold i6 at h1 | unfold i7 at h1)
     simp only [j9,n5] at h1;simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only [k7] at hb
     first | unfold D7 at h2 | unfold D9 at h2
     obtain ⟨zf,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only [k7] at u;obtain ⟨p,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold i6 at h2 | unfold i7 at h2);simp only [j9,n5] at h2
     simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac]
     first
     | (have hd:=A9 m60 (f7 e false a b) a j k (f5 pz e i);simp only [f7,qab,↓reduceIte,n5] at hd;rw [hd] at p)
     | (have hd:=A9 m60 (f7 e true a b) a j k (f5 pz e i);simp only [f7,↓reduceIte,n5] at hd;rw [hd] at p)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨zf,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only [k7] at hb
     first | unfold D7 at h3 | unfold D9 at h3
     obtain ⟨ze,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only [k7] at u;obtain ⟨p,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold i6 at h3 | unfold i7 at h3);simp only [j9,n5] at h3
     simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac]
     first
     | (have hd:=A9 m60 (f7 e false a b) b j k (f5 pz e i);simp only [f7,qab,↓reduceIte,n5] at hd;rw [hd] at p)
     | (have hd:=A9 m60 (f7 e true a b) b j k (f5 pz e i);simp only [f7,↓reduceIte,n5] at hd;rw [hd] at p)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ze,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h3⟩⟩
   . obtain ⟨zd,h4⟩:=f9 h4;have z:b5 ws=m60:=beq_eq.mp zd
     first | unfold Y7 at h4 | unfold Y9 at h4
     obtain ⟨y,h4⟩:=f9 h4;obtain ⟨x,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at x=>arg 1;arg 1;rw [<- z]
     (first | unfold i6 at h4 | unfold i7 at h4);simp only [j9,n5] at h4
     simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac]
     first
     | (have hc:=(P5 (f7 e false a b) a b j k i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     | (have hc:=(P5 (f7 e true a b) a b j k i).symm;simp only [f7,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     right;exact and_eq_true_iff.mpr ⟨y,and_eq_true_iff.mpr ⟨x,h4⟩⟩)
 rw [Dv]
 rw [Dt pz e ls _ _
  (fun a b t r _ _ j k i tt=>p6 m60 e (qah e 5) pz (beq (b5 ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f5 pz e (j0 i)) tt)
  (fun a b t r _ _ j k i tt=>p7 n m60 e (qah e 5) pz (beq (b5 ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f5 pz e (j0 i)) tt)
  (fun a b t j k i tt=>by simp only [k4])
  (fun a b t j k i tt=>by simp only [k4])
  ws]
 exact Y4 n m60 e f sz ls pz l ws _ _
  (fun a b j k i q m h=>v false a b j k i q m (by simpa only [k4,qab,↓reduceIte] using h))
  (fun a b j k i q m h=>v true a b j k i q m (by simpa only [k4,↓reduceIte] using h))
lemma Yk (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) : K4 o m60 f (qah f 5) ls pz m ws (e5 ws)=true ->
   (i4 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have x:ble e e=true:=ble_eq.mpr (le_refl _);have v:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq e e=true:=beq_eq.mpr rfl;have z:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   B4 o m60 f pz m ws n a b j k i=true ->
   (j4 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (b8 j) (b8 k)) (g7 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [B4,qab,↓reduceIte] at l h;rw [c9] at h;obtain ⟨za,h⟩:=f9 h;rw [c9,c9,c9,c9,c9,e0,e0,qac,qac] at h;unfold j4
   simp only [qab,↓reduceIte,l,za,ac,y,x,v,z0,z,
    ad,ae,af,ag,ah,ai,
    k7]
   rcases h with h1 | h2 | h3
   . rw [c9] at h1;obtain ⟨hb,h1⟩:=f9 h1;simp only [k7] at hb;rw [c9] at h1;obtain ⟨t,h1⟩:=f9 h1;simp only [k7] at t;obtain ⟨u,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
     (first | unfold i6 at h1 | unfold i7 at h1);simp only [j9,k4] at h1
     simp only [hf,ac,qab,↓reduceIte,qaf,qaD,k5,k6,qac,bi]
     first
     | (have hd:=P8 m60 (f7 f false a b) j k (e5 i);simp only [f7,qab,↓reduceIte,k4] at hd;rw [hd] at u)
     | (have hd:=P8 m60 (f7 f true a b) j k (e5 i);simp only [f7,↓reduceIte,k4] at hd;rw [hd] at u)
     rw [e0] at t;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,t⟩,and_eq_true_iff.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f9 h2;rw [c9] at h2;obtain ⟨z2,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [c9] at h2;(first | unfold i6 at h2 | unfold i7 at h2);simp only [j9,k4] at h2;simp only [hf,ac,qab,↓reduceIte,qaf,qaD,k5,k6,qac,bi]
     first
     | (have hc:=(B0 (f7 f false a b) a j k i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(B0 (f7 f true a b) a j k i).symm;simp only [f7,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact and_eq_true_iff.mpr ⟨z2,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f9 h3;rw [c9] at h3;obtain ⟨z1,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [c9] at h3;(first | unfold i6 at h3 | unfold i7 at h3);simp only [j9,k4] at h3;simp only [hf,ac,qab,↓reduceIte,qaf,qaD,k5,k6,qac,bi]
     first
     | (have hc:=(B0 (f7 f false a b) b j k i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(B0 (f7 f true a b) b j k i).symm;simp only [f7,↓reduceIte] at hc;rw [hc] at p)
     right;exact and_eq_true_iff.mpr ⟨z1,and_eq_true_iff.mpr ⟨p,h3⟩⟩)
 unfold K4
 exact Y4 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [B4,c9,qab,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [B4,c9,↓reduceIte] using h))
lemma Ym (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) (hsz:succ sz < e) : K5 o m60 i (qah i 5) ls pz (beq (succ (succ sz)) e) m ws (e5 ws)=true ->
   (i4 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have u:ble sz e=true:=ble_eq.mpr (by omega);have t:ble (succ sz) e=true:=ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   B5 o m60 i e sz pz m ws n a b k l f=true ->
   (j4 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (b8 k) (b8 l)) (g7 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [B5,qab,↓reduceIte] at j h;rw [c9] at h;obtain ⟨z1,h⟩:=f9 h;rw [c9,c9,c9,c9,e0,e0,e0,qac,qac,qac] at h;unfold j4
   simp only [qab,↓reduceIte,j,z1,ac,v,u,t,y,x,
    ad,ae,ag,ah,ai,
    k7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only [k7] at hb;rw [c9,c9] at h1;(first | unfold i6 at h1 | unfold i7 at h1);simp only [j9,k4] at h1;simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only [k7] at hb;rw [c9] at h2;obtain ⟨z0,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [c9,c9] at h2;(first | unfold i6 at h2 | unfold i7 at h2);simp only [j9,k4] at h2;simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only [k7] at hb;rw [c9] at h3;obtain ⟨z,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [c9,c9] at h3;(first | unfold i6 at h3 | unfold i7 at h3);simp only [j9,k4] at h3;simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c9] at h4;obtain ⟨r,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw [c9,c9] at h4;(first | unfold i6 at h4 | unfold i7 at h4);simp only [j9,k4] at h4;simp only [hf,ac,qab,↓reduceIte,qaf,k5,k6,qac];right;rw [qai];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,qab,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f9 h4;exact and_eq_true_iff.mpr ⟨z2,h4⟩)
 unfold K5
 exact Y4 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [B5,c9,qab,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [B5,c9,↓reduceIte] using h))
lemma Ya (i target m m60 f k2:ℕ) (p:Bool×g2) : j6 i target m m60 f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true -> (u4 target p.2.ws||(r8 i m60 f (succ (succ k2)) p).any
    (fun q=>j6 i target m m60 f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j6 r8;simp only [s,qab,↓reduceIte,ad,ag,Q0];unfold R0;simp only [e0,R3,l7,qac];intro h;rcases h with hg | e
   . exact qae hg
   . right;obtain ⟨r,e⟩:=f9 e;obtain ⟨o,e⟩:=f9 e;simp only [o,↓reduceIte,qaT,bk]
     cases n:beq (g5 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [n] at e
       have x:g5 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g5 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [beq_eq.mpr he] at n;cases n
        omega
       rw [Ec i m60 f (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [beq_eq.mp n];rw [Q1 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j6 r8;simp only [s,↓reduceIte,ac,ah,Q0];unfold R4;simp only [e0,R3,Eu,Eq,l7,qac];intro h;rcases h with hg | e
   . exact qae hg
   . right;obtain ⟨r,e⟩:=f9 e;have hle_all:g5 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g5 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [j] at e;simp only [↓reduceIte,qab,qaf,qaT,bk,qac]
       have hneT:g5 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [beq_eq.mpr he] at j;cases j
       cases l:beq (g5 p.2.ws) (succ (succ (succ k2)))
       . rw [l] at e
         have hne0:g5 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g5 p.2.ws)) (succ (succ (succ k2)))
         . rw [k] at e;rw [qac] at e
           have hne1:succ (g5 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [beq_eq.mpr he] at k;cases k
           have v:succ (g5 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Ym i m60 f (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Y5 i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [qac] at e;have t:succ (g5 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases e with hb | hu
           . left;exact Yl i m60 f (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact Y5 i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [qac] at e;have u:g5 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Yk i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (succ (g5 p.2.ws)) (succ (succ (succ k2))):=by
            cases y:ble (succ (g5 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp y;omega
           exact Y5 i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f9 e;simp only [o,↓reduceIte,qaT,bk];rw [beq_eq.mp j];rw [Q1 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
lemma Vi (f target i m60 e k2:ℕ) (ps:List (Bool×g2))
  (k:ps.all (fun p=>!u4 target p.2.ws)=true)
  (j:(ps.flatMap (r8 f m60 e (succ (succ k2)))).all
   (fun q=>!j6 f target i m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j6 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [qaE] at k j ⊢;intro p hp;have hg:u4 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j6 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Ya f target i m60 e k2 p h;rw [hg,ah,bj] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (r8 f m60 e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
lemma W7 (h target f m60 e k2:ℕ) (rs:List g2)
  (j:rs.all (fun s=>!u4 target s.ws)=true)
  (i:(rs.flatMap (fun s=>r8 h m60 e (succ (succ k2)) (true,s))).all
   (fun q=>!j6 h target f m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j6 h target f m60 e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Vi h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f0 (ws:List J):ℕ:=qaz (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x9 (m60 e f k:ℕ) (l:List J):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f0 l)) e) e&&beq (d4 (!beq l.length (k+1)) l) m60&&(if beq l.length k then q0 m60 l else true)
end FastEval
section Soundness
def K1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure e1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q3 pairs w.tt
 hhi:w.hi=q2 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:K1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:K1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m4 lanes.length^^^w.c
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) :
  K1 w.c lanes.length (fun l=>f4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Z8 i f;refine ⟨h1,fun he=>(t9 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact qae (h ha)
 . exact qad (e hb)
lemma m3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) (r:ℕ) : w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,aj,au,r4,r3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) (r:ℕ) : w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,r4,r3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) (r:ℕ) : w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,au,aj,au,r4,r3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Xg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply aq;intro r;simp only [ak,au,aj]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Za {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e1 M pairs lanes a) (hb:e1 M pairs lanes b) : let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e1 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m4 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Yw]
 . rw [ha.hhi,hb.hhi,Yu]
 . refine ⟨r0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [n8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨t6 ha.hb.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=R2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5,uP (h2 he).1,vP (h2 he).2,qat]
lemma Zq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e1 M pairs lanes a) (hb:e1 M pairs lanes b) : let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e1 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m4 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Zo]
 . rw [ha.hhi,hb.hhi,Zc]
 . refine ⟨t6 ha.ha.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=R2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [n8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r5];rcases h2 he with h | h
   . rw [uP h,bh,B1 (by rw [al,qat])]
   . rw [vP h,B1 (by rw [al,qat])]
lemma Zb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J} (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true) (e:∀ p ∈ lanes,p.1&&&M=p.1) (ha:e1 M pairs lanes a) : let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  e1 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aq;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [aj,au] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Yx (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Yv (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply aq;intro r;simp only [au]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aq;intro r;simp only [aj,au,ar,r4,r3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply aq;intro r;simp only [au]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact qaj hl
   dsimp only;rw [J1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact qaj hl
   dsimp only;rw [J1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,bh]
 . exact ha.hnc
lemma Xr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ} (z:∀ p ∈ lanes,p.1≠0) (ha:e1 M pairs lanes a) (hb:e1 M pairs lanes b) (m:pz < 64^lanes.length) (f:∀ l < lanes.length,32<=c5 pz l) (u:∀ l < lanes.length,c5 pz l<=62) (q:Bool) : (if q then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) = (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),e1 M pairs lanes w->∀ l < lanes.length,¬(c5 w.a l=1/\c5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact qaj hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Ef (X7 _) (m0 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Ef (X7 _) (m0 hb).1;have v:a.c < 64^lanes.length:=(m0 ha).1;have hbc_lt:b.c < 64^lanes.length:=(m0 hb).1
 have j:=W6 lanes.length pz (a.c&&&b.c) m (t6 v) (fun l hl=>by
  rw [u0];have:=u l hl;have:=((m0 ha).2 l hl).1;have:=((m0 hb).2 l hl).1;have:=(R2 (by omega:c5 a.c l<=1) (by omega:c5 b.c l<=1)).1;omega)
 cases q <;> simp only [↓reduceIte,qab,i1,i2]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r0 (t6 ha.ha.1) (t6 hb.ha.1);have k:zc < 64^lanes.length:=r0 (r0 ha.ha.1 hb.ha.1) (t6 ha.hb.1)
   have e:∀ l < lanes.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Xi h1 h2 h3 h4 h5 h6
    have s:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw [ha.hnc,ha.hc,J4,I4 _ _ hl,n8]
    have r:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw [hb.hnc,hb.hc,J4,I4 _ _ hl,n8]
    have y:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw [ha.hc,n8]
    have x:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw [hb.hc,n8]
    simpa [d,zc,n8,u0,s,r,y,x] using t
   have i:=k8 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k8 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Dr lanes.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r0 (t6 ha.hb.1) (t6 hb.hb.1);have k:zc < 64^lanes.length:=r0 (t6 ha.ha.1) (r0 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Xp h1 h2 h3 h4 h5 h6
    have s:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw [ha.hnc,ha.hc,J4,I4 _ _ hl,n8]
    have r:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw [hb.hnc,hb.hc,J4,I4 _ _ hl,n8]
    have y:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw [ha.hc,n8]
    have x:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw [hb.hc,n8]
    simpa [d,zc,n8,u0,s,r,y,x] using t
   have i:=k8 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k8 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Dr lanes.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Vm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e1 M pairs lanes a) (hb:e1 M pairs lanes b) (e:Bool) : ∀ l < lanes.length, let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c5 (a.c&&&b.c) l<=c5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,qab,u0,n8]
 . exact Wc h1 h2 h3 h4
 . exact Wm h1 h2 h3 h4
lemma Yq (M p q a b z:ℕ) (hz:z ∈ e6 M a b) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e6,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Yz (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true) (a z:ℕ) (hz:z ∈ f6 M a) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q:=by
 simp only [f6,aF,aN] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [au,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma G2 (M p q a b z:ℕ) (hz:z ∈ e6 M a b) (hd:z.testBit p=true/\z.testBit q=false) : (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e6,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Yh (M p q a b z:ℕ) (hz:z ∈ e6 M a b) (hd:z.testBit p=false/\z.testBit q=true) : (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e6,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma F6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target nu zs (ws.map J.tt).toFinset) : d4 true ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [l3,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have e:=hp _ (qaj hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Vb (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Yq M pairs[r].1 pairs[r].2) (Yz M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l9 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l9 (i w hw)] at f;simp [hr] at f
lemma X2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target 0 zs (ws.map J.tt).toFinset) : d4 false ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [l3,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have i:=hp _ (qaj hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Vc (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (G2 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m3 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [m3 (f w hw)] at e;simp [hr] at e
lemma D4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup) (j:∀ w ∈ ws,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k+1) : d4 false ws=2^pairs.length - 1:=by
 have e:=n3 h;rw [bf m,qal,hc] at e;have i:zs.length=k:=by omega
 apply aq;intro r;rw [l3,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have l:=hp _ (qaj hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=X1 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (G2 M pairs[r].1 pairs[r].2) h (by rw [bf m,qal,hc,i])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m3 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [m3 (j w hw)] at f;simp [hr] at f
lemma W3 {M target:ℕ} {pairs:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i5 (e6 M) (f6 M) target nu zs s->s.card=zs.length -> ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\ ∀ r (hr:r < pairs.length), (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/ (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ be _ hm);have l:=n3 t;rw [bc q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [qam] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,qaJ ha'] at hc;have:=qas b e;omega
       . rw [qaJ hb'] at hc;have:=qas a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [bc q];omega
      refine ⟨s,∅,Finset.Subset.refl _,qbb _,qaL _,fun r hr=>?_⟩;have o:=hp _ (qaj hr)
      obtain ⟨w,hw,hd⟩:=X1 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (G2 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases G2 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact qae ⟨a,hs' ▸ by simp,h1⟩
        . exact qae ⟨b,hs' ▸ by simp,h2⟩
      . exact qae ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',bc (by simp [zl,j]),bc p]
      have k:(insert z e).card=zs.length:=by
       rw [bc q];simp only [qam] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=Finset.disjoint_left.mp n zb;have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ qag a (qag b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu zc;rcases Finset.mem_insert.mp hu with rfl | zf
          . exact j (f zc)
          . rcases Finset.mem_insert.mp zf with rfl | ze
            . exact p (f zc)
            . exact Finset.disjoint_left.mp n (Finset.mem_erase.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases G2 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact qae ⟨a,by simp,h1⟩
              . exact qae ⟨b,by simp,h2⟩
            . exact qae ⟨w,by simp [v,hw],z2⟩
          . exact qad ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ qag a (qag b zg),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu zd;rcases Finset.mem_insert.mp hu with rfl | zf
            . exact j (i zd)
            . rcases Finset.mem_insert.mp zf with rfl | ze
              . exact p (i zd)
              . exact Finset.disjoint_right.mp n (Finset.mem_erase.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact qae ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Yh M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact qad ⟨a,by simp,h1⟩
                . exact qad ⟨b,by simp,h2⟩
              . exact qad ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ be _ hm);have l:=n3 t;rw [bc q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',qaJ hm] at hc;simp only [qam] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',bc j]
    have k:(insert z e).card=zs.length+1:=by
     rw [bc q];simp only [qam] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (qaj hr)
    obtain ⟨w,hw,hd⟩:=X1 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (G2 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,qaC _,?_⟩;rw [zi,au,au,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact qae ⟨w,hw',hd⟩
lemma Dl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (ws:List J) (i:∀ w ∈ ws,e1 M pairs lanes w) (R S:Finset ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (s:Disjoint R S) (z0:∀ r (hr:r < pairs.length), (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/ (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) : q0 (2^pairs.length - 1) ws=true:=by
 rw [Z1,qai]
 set m60:=2^pairs.length - 1
 set e:=m60^^^g4 ws
 have z:∀ w ∈ ws,land e w.s0≠0->w.tt ∈ R:=by
  intro w hw p
  have z1:∃ r,(e&&&w.s0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.s0).testBit r=false:=by cases hb:(e&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [i1,qaM,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,qai] at f;have m:=f.2;rw [m3 (i w hw)] at m
  split_ifs at m with hr
  rw [qai,Bool.not_eq_true'] at m;have k:w.s1.testBit r=true:=by rw [l9 (i w hw)];simp [hr,m.1,m.2]
  have l:(g4 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(g4 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l9 (i w' hw')];simp [hr,h,j]
    have q:=P7 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l9 (i w' hw')];simp [hr,h,j]
    have q:=P7 ws r l w hw w' hw' k hw'_s1;rw [<- q,m.1] at h;cases h
 have y:∀ w ∈ ws,land e w.a0≠0->w.tt ∈ S:=by
  intro w hw p
  have z1:∃ r,(e&&&w.a0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.a0).testBit r=false:=by cases hb:(e&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [i1,qaM,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,qai] at f;have n:=f.2;rw [w3 (i w hw)] at n
  split_ifs at n with hr
  rw [qai,Bool.not_eq_true'] at n;have k:w.s1.testBit r=true:=by rw [l9 (i w hw)];simp [hr,n.1,n.2]
  have l:(g4 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(g4 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l9 (i w' hw')];simp [hr,h,j]
    have q:=P7 ws r l w hw w' hw' k hw'_s1;rw [<- q,n.1] at h;cases h
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l9 (i w' hw')];simp [hr,h,j]
    have q:=P7 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
 constructor
 . rw [qaE];intro w hw;unfold G6;rw [qac]
   by_cases h1:land e w.s0=0
   . exact qae (beq_eq.mpr h1)
   . right;apply beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp s (z w hw h1) (y w hw h2)
 . rw [beq_eq];apply aq;intro r;rw [Wq,ar]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,bj];rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have t:beq (land e w.a0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_left.mp s hu (y w hw p))
       unfold z5;simp only [t,↓reduceIte]
       by_cases v:beq (land e w.s0) 0=true
       . simp only [v,↓reduceIte];rw [l9 (i w hw)];simp [hr,h,j]
       . simp only [v,qab,↓reduceIte];rw [m3 (i w hw)];simp [hr,h,j]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have v:beq (land e w.s0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_right.mp s hu (z w hw p))
       unfold z5;simp only [v,↓reduceIte]
       by_cases t:beq (land e w.a0) 0=true
       . simp only [t,↓reduceIte];rw [l9 (i w hw)];simp [hr,h,j]
       . simp only [t,qab,↓reduceIte];rw [w3 (i w hw)];simp [hr,h,j]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(z5 e w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha;unfold z5 at o
       split_ifs at o
       . rw [l9 (i w hw)] at o;simp [hr] at o
       . rw [w3 (i w hw)] at o;simp [hr] at o
       . rw [m3 (i w hw)] at o;simp [hr] at o
lemma W8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup) (j:∀ w ∈ ws,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k) : q0 (2^pairs.length - 1) ws=true:=by
 have f:=n3 h;rw [bf l,qal,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=D4 hp l j h (Nat.le_refl _) (by omega);refine Dl ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (qbb _) (qaL _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [l3,ar] at i;simp only [hr,decide_true,bj] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [m3 (j w hw)] at e;simp only [hr,↓reduceDIte,qai,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    W3 hp zs nu (ws.map J.tt).toFinset h (by rw [bf l,qal,hc,o])
   exact Dl ws j R S hR hS m p
lemma Wr {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup) (q:∀ w ∈ nw::r,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target nu zs ((nw::r).map J.tt).toFinset) (hle:zs.length<=k) (hc:(nw::r).length=k) : (beq (lor (d4 true r) nw.s0) (2^pairs.length - 1) || beq (lor (d4 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=n3 h;rw [bf z,qal,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=D4 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,qbb _,qaL _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [l3,ar] at p;simp only [hi,decide_true,bj] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [m3 (q w hw)] at n;simp only [hi,↓reduceDIte,qai,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact W3 hp zs nu _ h (by rw [bf z,qal,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,e1 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [qbe];intro w hw;change ¬ w.s1.testBit i=true;rw [l9 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [qac,beq_eq,beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply aq;intro i;rw [i2,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,qac];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [m3 e];simp [hi,m,l]
       . left;rw [l3,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l9 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [l3,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l9 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (qax hi),ah];rw [m3 e];simp [hi]
 . right;apply aq;intro i;rw [i2,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,qac];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [l3,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l9 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [w3 e];simp [hi,m,l]
       . left;rw [l3,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l9 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (qax hi),ah];rw [w3 e];simp [hi]
lemma Eb {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup) (t:∀ w ∈ nw::kw::r,e1 M pairs lanes w) (h:i5 (e6 M) (f6 M) target nu zs ((nw::kw::r).map J.tt).toFinset) (hle:zs.length<=k) (hc:(nw::kw::r).length=k) : C2 (2^pairs.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=n3 h;rw [bf z1,qal,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=D4 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,qbb _,qaL _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [l3,ar] at v;simp only [hi,decide_true,bj] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [m3 (t w hw)] at m;simp only [hi,↓reduceDIte,qai,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact W3 hp zs nu _ h (by rw [bf z1,qal,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,e1 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [qbe];intro w hw;change ¬ w.s1.testBit i=true;rw [l9 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply aq;intro i;rw [i2,i2,ak,ak,ar]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,qac];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte];rw [m3 e];simp [hi,p,o]
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte];rw [m3 f];simp [hi,p,o]
        . left;left;rw [l3,bj];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l9 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,qab];rw [w3 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,qab];rw [w3 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [l3,bj];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l9 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (qax hi),ah]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,qab]
    . rw [w3 e,w3 f];simp [hi]
    . rw [w3 e,m3 f];simp [hi]
    . rw [m3 e,w3 f];simp [hi]
    . rw [m3 e,m3 f];simp [hi]
 unfold C2;simp only [e0,qac,beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma X3 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (k:(ws.map J.tt).Nodup) (h:i5 (e6 M) (f6 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length<=1) : u5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=P6 k h;simp [u5,ha]
 | cons z zs =>
  have q:zs=[]:=qaI (by simp only [qam] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ be _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [bc l,qak] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- qal J.tt,<- bf k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [az,aN] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact qae ⟨h1,h2⟩ | exact qad ⟨h1,h2⟩
     simp only [e6,aF,az,aN] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [u5,e0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [u5,e0,qac,beq_eq,i1];left;rw [h1,h2,an,<- he]
       . simp only [u5,e0,qac,beq_eq,i2];right;rw [h1,h2,bh,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ be _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [bc l,qak] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=P6 k hs';simp only [f6,aF,aN] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- qbl] using this.symm
     simp [u5,e0,hx,u]
lemma Du {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (xb:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (x2:target≠0) (x1:target≠M) (h:i5 (e6 M) (f6 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) : z6 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,au,qaM] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,ak,au] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have zu:=X3 xb h h1
   cases ws with
   | nil=>simp [u5] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [z6,u5] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [u5,e0,qac,beq_eq] at zu;simp only [z6,e0,qac,beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [u5] at zu
 . have zw:zs.length=2:=by omega
   have zc:=n3 h;rw [bf xb,qal,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xt:∃ isU1 isU2 s1 g8,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      p8 (e6 M) (f6 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p8 (e6 M) (f6 M) isU2 s1 z2 g8/\g8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g8,⟨zh,zb⟩ | ⟨xs,zh,zb⟩⟩⟩ | ⟨xu,hs1,⟨g8,⟨zh,zb⟩ | ⟨xs,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g8,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g8,by cases nb <;> simp at xu xs,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g8,zf,⟨A1,rest1,s,xi,hs0,rfl⟩,⟨A2,zp,o,xh,hs1,rfl⟩,zb⟩:=xt;have xp:z2 ∉ zp:=fun hm=>xh (hs1 ▸ be _ hm)
    have xr:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [bc xp,qak] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xr;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xi (hs0 ▸ be _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bd _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bd _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ bd _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ bd _ (by simp);simp only [aN] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xq:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ bd _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ be _ hu;simpa [xq] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ qag z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact qae ⟨rfl,rfl⟩ | exact qad ⟨rfl,rfl⟩
       have z0:=j a (xq ▸ zr x (by simp));simp only [e6,aF,az,aN] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact x2 (h.trans (e ▸ z0.1))
         . exact x1 (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact x2 (h.trans (an _ _ ▸ e ▸ z0.1))
         . exact x1 (h.trans (bh _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xb).1
     have xf:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xf] at hu;simpa only [az,aN] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xd:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bd _ (by simp));have hb:=i b (bd _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact qae ⟨rfl,rfl⟩ | exact qad ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e6,aF,az,aN] at za;rcases xd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,an]
         . right;rw [h,bh]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ qao _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (be _ hv),qae ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (be _ hu),qad ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e6,aF,az,aN] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,bh]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply aq;intro r;simp only [aj,ak];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [z6,e0,qac,beq_eq,i1,i2];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).1,an]
       . right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,bh x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,bh x.tt y.tt,(f y.tt x.tt).2.2.2,bh]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have xg:z1=u:=Finset.mem_singleton.mp (hs1' ▸ qao z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- xg] at h1;have:=congrArg (M^^^·) h1;simpa [<- qbl] using this.symm
        simp only [z6,e0,qac,beq_eq,i1,i2,q7];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xn:a=x.tt\/a=y.tt:=i a (bd _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ qao _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (be _ hv),qae ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (be _ hu),qad ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e6,aF,az,aN] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,an]
           . right;rw [h,bh]
        simp only [z6,e0,qac,beq_eq,i1,i2,q7];rcases xn with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact x2 (h.trans (e ▸ z0.1))
          . exact x1 (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [an];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [bh];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact x2 (h.trans (e ▸ z0.1))
          . exact x1 (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xb;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xe:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xe,bc (by simp [zv.1,zv.2.1]),
        bc (by simp [zv.2.2]),qak]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card<=1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [bc zj] at xk;omega
       . rcases o with ⟨u,rfl,_⟩;have xl:(insert z1 rest1).card=1:=by rw [hs1',qak]
         rw [bc zj] at xl;omega
      have hu:=qap ({a}:Finset ℕ) rest1;rw [qak] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xl:(insert z1 rest1).card=1:=by rw [hs1',qak]
       rw [bc zj] at xl;have hr0:rest1.card=0:=by omega
       have hu:=qap ({a,b}:Finset ℕ) rest1;have h2:=qas a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [bc zj] at xk;omega
       obtain ⟨c,xj⟩:=Finset.card_eq_one.mp zn;subst xj
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [az,aN] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact qae ⟨rfl,rfl⟩ | exact qad ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xe];ext q;simp only [qaW,az,aN];tauto
       have xo:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=qas a {b};simp at this;omega
       have xm:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=qas a {b};simp at this;omega
       have xa:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [az,aN] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xo
         | exact absurd rfl xm
         | exact qae ⟨rfl,qae ⟨rfl,rfl⟩⟩
         | exact qae ⟨rfl,qad ⟨rfl,rfl⟩⟩
         | exact qad (qae ⟨rfl,qae ⟨rfl,rfl⟩⟩)
         | exact qad (qae ⟨rfl,qad ⟨rfl,rfl⟩⟩)
         | exact qad (qad ⟨rfl,qae ⟨rfl,rfl⟩⟩)
         | exact qad (qad ⟨rfl,qad ⟨rfl,rfl⟩⟩)
       simp only [e6,aF,az,aN] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,bh]
       simp only [z6,e0,qac,beq_eq,i1,i2]
       have xc:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aq;intro k;simp only [aj,ak];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xa with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [an y.tt x.tt] at h)
        try (rw [bh y.tt x.tt] at h)
        try (rw [an w.tt x.tt] at h)
        try (rw [bh w.tt x.tt] at h)
        try (rw [an w.tt y.tt] at h)
        try (rw [bh w.tt y.tt] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [qam] at hc;omega
def g6 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma Vt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,e1 M pairs lanes w) {l:ℕ} (hl:l < lanes.length) :
  g6 ws l<=((ws.map J.tt).toFinset.filter (fun t=>f4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g6]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,e1 M pairs lanes x:=fun x hx=>i x (qay _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m0 f).2 l hl;simp only [g6,qaq,qaN,qaG,qaV]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>f4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,bc j];unfold g6 at iht;omega
  . have n:c5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l8 (e6 M_l) (f6 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j3 M_l av (w.tt&&&M_l)) /\
   c5 pz l+lb_l+g6 ws l=32+u+k
lemma Wd {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J} (h:p9 avM_fn lanes k nu2 pz ws) (hle:nu1<=nu2) : p9 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma F7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:List ℕ} {ws:List J} (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,e1 M pairs lanes w) (j:p9 avM_fn lanes k nu pz ws) (z:i5 (e6 M) (f6 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) : pz&&&f3 lanes.length=f3 lanes.length:=by
 rw [t7 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact qaj hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j3 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Dd e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Ea q v
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z0 (Q5 f (by omega) y)
 have hfc:=Vt z1 x hl;omega
lemma Vp {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} : ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:g2), (c ∈ j4 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b) (lor accCut (d4 d l1)) (g7 k (l1.reverse++acc) e) e false \/ c ∈ j4 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b) (lor accCut (d4 d l1)) (g7 k (l1.reverse++acc) e) e true) -> c ∈ j7 j m60 i d f sz ls pz ws a (e4 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [qbh,j7,qaO,List.reverse_nil,B6,i2,qaS] at hc ⊢;rcases hc with h | h
  . exact qae (qae h)
  . exact qae (qad h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [qaY,j7,qaO];right;apply ih (y::acc) (lor accCut (e4 d y)) e c;simpa [ay,ax,m9,i2,bg] using hc
lemma Vq {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} : ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:g2), (c ∈ j4 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b) (lor (lor accCut (d4 d l0)) (d4 d l1)) (g7 (l0.reverse++acc) l1.reverse e) e false \/ c ∈ j4 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b) (lor (lor accCut (d4 d l0)) (d4 d l1)) (g7 (l0.reverse++acc) l1.reverse e) e true) -> c ∈ i4 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [qbh,i4,qaO,List.reverse_nil,B6,i2,qaS] at hc ⊢;left;exact Vp l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [qaY,i4,qaO];right;apply ih (y::acc) (lor accCut (e4 d y)) l1 e c;simpa [ay,ax,m9,i2,bg] using hc
lemma Ww {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} : ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:g2), c ∈ G0 i m60 h f sz ls pz ws a (lor accCut (d4 false l0)) ((l0.reverse++acc).reverse++e) e -> c ∈ u6 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [qbh,u6,qaO,List.reverse_nil,B6,i2,qaS] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [qaY,u6,qaO];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [ay,ax,m9,e4,i2,bg] using hc
lemma Eg {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g6 l1 l=g6 l2 l :=
 (hp.map _).sum_eq
lemma Va {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool) (m:e1 M pairs lanes a) (o:e1 M pairs lanes b) (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt) (zd:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b)) (zo:nw.tt ∈ e6 M a.tt b.tt) (y:ws.Perm (a::b::r)) (ze:p9 avM_fn lanes (k+1) nu pz ws) (zk:∀ l < lanes.length,32<=c5 pz l) (z2 z1:Bool) : let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let cws:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  p9 avM_fn lanes k nu pz' cws /\
  (z0 < 64^lanes.length/\∀ l < lanes.length,c5 z0 l<=62 /\
   c5 z0 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by
 have h:=m0 m;have i:=m0 o;have zm:a.c&&&b.c < 64^lanes.length:=t6 h.1
 have zn:nw.c < 64^lanes.length:=by
  rw [zd];cases n <;> simp only [↓reduceIte,qab]
  . exact r0 (r0 m.ha.1 o.ha.1) (t6 m.hb.1)
  . exact r0 (t6 m.ha.1) (r0 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,c5 nw.c l<=1:=by
  intro l hl;rw [zd];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,qab,u0,n8]
  . exact Xa h1 h2 h3 h4
  . exact Xh h1 h2 h3 h4
 have zg:∀ l < lanes.length,c5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [u0];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (R2 h1 h2).1
 have zl:=W6 lanes.length pz (a.c&&&b.c) ze.1 zm (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have p:=k8 lanes.length (pz+(a.c&&&b.c)) nw.c zl.1 zn (fun l hl=>by
  rw [zl.2 l hl];have:=zk l hl;have:=z l hl;omega)
 have x1:=Vm m o n
 have e:∀ l < lanes.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zl.2 l hl];have zu:=(ze.2 l hl).1;have h32:=zk l hl;have hcz:=z l hl;have hle_cz:c5 (a.c&&&b.c) l<=c5 nw.c l:=by rw [zd];exact x1 l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l8 (e6 M_l) (f6 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j3 M_l av' (w.tt&&&M_l)) /\
    c5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g6 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zr,zc,f,heq⟩:=ze.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g6 ws l=c5 a.c l+c5 b.c l+g6 r l:=by
   rw [Eg y l];simp only [g6,qaq,qaN];omega
  have hsum_nwr:g6 (nw::r) l=c5 nw.c l+g6 r l:=by
   simp only [g6,qaq,qaN]
  have ⟨_,_,zj⟩:=e l hl;have zx:=(h.2 l hl).1;have zw:=(i.2 l hl).1
  by_cases v:c5 a.c l=0/\c5 b.c l=0
  . rcases Do av (f a s) (f b q) zo with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zr,Dk zc,?_,?_⟩
      . intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | hwb | zi
        . exact za
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (zb w zi)
      . have zy:c5 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zr,Dm zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | hwb | zi
        . exact qad (qad (qao _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact qae h0
          . exact qad (qae h1)
          . exact qad (qad (qan hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact qae h0
          . exact qad (qae h1)
          . exact qad (qad (qan hm))
        . rcases f w (zb w zi) with h0 | h1 | hm
          . exact qae h0
          . exact qad (qae h1)
          . exact qad (qad (qan hm))
      . have zy:c5 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
  . have zq:c5 a.c l=1\/c5 b.c l=1:=by omega
    have za:j3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zq with zt | zs
     . rcases (t9 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,qab]
         . rw [q5,h0];left;simp
         . rw [r5,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,qab]
         . rw [q5,h1,an,al,qat];exact f b q
         . rw [r5,h1,bh,B1 (by rw [al,qat])];right;left;rfl
     . rcases (t9 _ _).mp ((i.2 l hl).2 zs) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,qab]
         . rw [q5,h0];left;simp
         . rw [r5,h0,qaS];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,qab]
         . rw [q5,h1,al,qat];exact f a s
         . rw [r5,h1,B1 (by rw [al,qat])];right;left;rfl
    refine ⟨u,un,av,zr,zc,?_,?_⟩
    . intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | hwb | zi
      . exact za
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (zb w zi)
    . have hrel:=(Wz zx zw).2 zq;rw [u0] at zj;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z2 <;> cases z1
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [qaU] at hw ⊢;tauto),heq'⟩
 . have zv:=k8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zv.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zs:=(i.2 l hl).1;rw [zv.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [qaU] at hw ⊢;tauto),?_⟩
   have zh:g6 (nw::b::r) l=c5 b.c l+g6 (nw::r) l:=by
    simp only [g6,qaq,qaN];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=k8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;rw [zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [qaU] at hw ⊢;tauto),?_⟩
   have zh:g6 (nw::a::r) l=c5 a.c l+g6 (nw::r) l:=by
    simp only [g6,qaq,qaN];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=k8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zp:=k8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 i.1
    (fun l hl=>by rw [zf.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zp.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;have zs:=(i.2 l hl).1;rw [zp.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zh:g6 (nw::a::b::r) l=c5 a.c l+c5 b.c l+g6 (nw::r) l:=by
    simp only [g6,qaq,qaN];omega
   dsimp only at heq' ⊢;rw [zh];omega
lemma Vf {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (y:∀ p ∈ lanes,p.1&&&M=p.1) {k pz:ℕ} {ws r:List J} {a nw:J} (zb:e1 M pairs lanes a) (z2:nw.tt=M^^^a.tt) (zc:nw.c=a.c) (z1:nw.tt ∈ f6 M a.tt) (v:ws.Perm (a::r)) (n:p9 avM_fn lanes (k+1) 1 pz ws) (j:∀ l < lanes.length,32<=c5 pz l) (o:Bool) : let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let cws:=if o then nw::a::r else nw::r
  p9 avM_fn lanes k 0 pz' cws /\
  (z < 64^lanes.length/\∀ l < lanes.length,c5 z l<=62/\c5 z l=c5 pz l - c5 a.c l):=by
 have h:=m0 zb
 have e:=k8 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l8 (e6 M_l) (f6 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j3 M_l av' (w.tt&&&M_l)) /\
    c5 (pz - a.c) l+lb_l+g6 (nw::r) l=32+u'+k:=by
  intro l hl
  have za:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact qaj hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp [hx])
  have hsum_ws:g6 ws l=c5 a.c l+g6 r l:=by
   rw [Eg v l];simp only [g6,qaq,qaN]
  have hsum_nwr:g6 (nw::r) l=c5 a.c l+g6 r l:=by
   simp only [g6,qaq,qaN,zc]
  have hca1:=(h.2 l hl).1;have ze:=j l hl;rw [e.2 l hl]
  by_cases hca0:c5 a.c l=0
  . rcases Dp (y _ za) av (f a m) z1 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dk t,?_,by omega⟩;intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw [hwa];exact f a m
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Dn t ha' hz',?_,by omega⟩;intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | z0
      . exact qad (qad (qao _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact qae h0
        . exact qad (qae h1)
        . exact qad (qad (qan hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact qae h0
        . exact qad (qae h1)
        . exact qad (qad (qan hm))
  . have hca1':c5 a.c l=1:=by omega
    have q:j3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z2,J1 (y _ za)];rcases (t9 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only [qaU] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw [hwa];exact f a m
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o <;> simp only [↓reduceIte,qab]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [qaU] at hw ⊢;tauto),heq'⟩
 . have zd:=k8 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zd.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have ze:=j l hl;have hca:=(h.2 l hl).1;rw [zd.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g6 (nw::a::r) l=c5 a.c l+g6 (nw::r) l:=by
    simp only [g6,qaq,qaN];omega
   rw [e.2 l hl] at heq';omega
lemma X0 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (k i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J) (z1:∀ w ∈ ws,e1 M pairs lanes w) (zb:sz<=i) (ze:e=ble (succ sz) i) : ∀ o f, ws=f.reverse++o ->
   (u6 M (2^pairs.length - 1) k i sz ls pz ws o f (b5 f)).any (fun s=>m s.ls s.pz s.ws)=true ->
    E0 M (2^pairs.length - 1) k (b5 ws) ls pz e m ws o f=true:=by
 have z:ble sz i=true:=ble_eq.mpr zb;intro o;induction o with
 | nil=>intro _ _ h;cases h
 | cons a n ih =>
  intro f y h;simp only [u6,qaf,qac] at h;change qaa (motive:=fun _=>Bool) (E0 M (2^pairs.length - 1) k (b5 ws) ls pz e m ws n (a::f)) true _=true;rw [e0,qac];rcases h with h1 | h2
  . left;unfold G0 at h1
    cases hp':C0 ls a.tt (xor M a.tt)
    . simp only [hp',ad,↓reduceIte,qaD,qab] at h1
    cases hg':beq (land (sub pz a.c) k) k
    . simp only [hp',hg',ac,ad,qab,↓reduceIte,qaD] at h1
    cases hf':r7 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ac,ad,qab,↓reduceIte,qaD] at h1
    simp only [hp',hg',hf',ac,qab,↓reduceIte,qaf,k5,List.any_cons,qaD,bi,z,ae,<- ze,l7,qac] at h1;simp only [Z9,e2,o2,j9,l7]
    have q:beq (lor (d4 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have p:=z1 a z0
     have zc:∀ r,pairs.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [ak,l3,l9 p]
      have h1:ws.any (fun w=>(e4 false w).testBit r)=false:=by
       simp only [qbe];intro w hw;change ¬ w.s0.testBit r=true;rw [m3 (z1 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have l:∀ (x:ℕ),lor (lor (d4 false f) (d4 false n)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (d4 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply aq;intro r;rw [i2,ar]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have u:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [ak,ar];simp [hr]
         . rw [<- i2,v,ar];simp [hr]
        rw [<- hx] at u
        have t:d4 false ws|||a.s1=((d4 false f|||d4 false n)|||a.a0)|||a.s0:=by
         rw [y,B2,Y2,m9,<- Xg p];apply aq;intro j;simp only [ak,e4]
         cases (d4 false f).testBit j <;> cases (d4 false n).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [t];exact u
      . simp only [hr,decide_false];exact zc r (qax hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(and_eq_true_iff.mp hd).1;exact l _ rfl (qae (beq_eq.mp hb))
     . have hb:=(and_eq_true_iff.mp (and_eq_true_iff.mp hk).1).2;exact l _ rfl (qad (beq_eq.mp hb))
    simp only [q,hp',hg',hf',↓reduceIte];rw [qac];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp hk;obtain ⟨h2',zd⟩:=and_eq_true_iff.mp h1';obtain ⟨ha,z2⟩:=and_eq_true_iff.mp h2';simp only [ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b5 (a::f)=lor (b5 f) a.s0:=by
     change a.s0|||b5 f=b5 f|||a.s0;exact bh _ _
    rw [<- za] at h2;exact ih (a::f) (by simpa [ay,ax] using y) h2
lemma P3 {L pz δ c:ℕ} (p:pz < 64^L) (m:∀ l < L,32<=c5 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c5 δ l<=1) (n:c < 64^L) (o:∀ l < L,c5 c l<=1) (h1:beq (land (sub pz δ) (f3 L)) (f3 L)=true) (h2:beq (land (sub (sub pz δ) c) (f3 L)) (f3 L)=true) : beq (land (sub pz c) (f3 L)) (f3 L)=true:=by
 have e:=k8 L pz δ p hδ_lt (fun l hl=>by have:=m l hl;have:=hδ_le l hl;omega)
 have k:∀ l < L,32<=c5 (pz - δ) l :=
  (t7 L (pz - δ) e.1).mp (by simpa [i1,beq_eq] using h1)
 have i:=k8 L (pz - δ) c e.1 n (fun l hl=>by have:=k l hl;have:=o l hl;omega)
 have j:∀ l < L,32<=c5 (pz - δ - c) l :=
  (t7 L (pz - δ - c) i.1).mp (by simpa [i1,beq_eq] using h2)
 have f:=k8 L pz c p n (fun l hl=>by have:=m l hl;have:=o l hl;omega)
 exact beq_eq.mpr ((t7 L (pz - c) f.1).mpr fun l hl=>by
  have hA:=e.2 l hl;have hB:=i.2 l hl;have hC:=f.2 l hl;have hG:=j l hl;omega)
lemma Dq {L x1 y1 x2 y2:ℕ} (j:x1 < 64^L/\∀ l < L,c5 x1 l<=1) (h:y1 < 64^L/\∀ l < L,c5 y1 l<=1) (i:x2 < 64^L/\∀ l < L,c5 x2 l<=1) (f:y2 < 64^L/\∀ l < L,c5 y2 l<=1) : lor (land x1 y1) (land x2 y2) < 64^L /\ ∀ l < L,c5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [qbk]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [i2,i1,n8,u0];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma R1 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) : w.nc < 64^lanes.length/\∀ l < lanes.length,c5 w.nc l<=1:=by
 have hc:=m0 hw;have h1:m4 lanes.length < 64^lanes.length:=X7 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [qbk]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩;rw [J4,I4 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c5 w.c l <;> decide
lemma Dh {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {a b:J} (f:Bool) (k:∀ w ∈ ws,e1 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws) (h:lor (b5 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo) (xor (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) : b5 ws=2^pairs.length - 1:=by
 apply aq;intro r;have ha':=k a ha;have hb':=k b hb;have i:=congrArg (fun x=>x.testBit r) h;rw [i2,i1,q7,ak,aj,au] at i;rw [<- i]
 cases e:(b5 ws).testBit r
 . simp only [ah]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have j:(b5 ws).testBit r=true:=by
     rw [l7,l3,bj];exact ⟨a,ha,ht⟩
    rw [j] at e;cases e
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have j:(b5 ws).testBit r=true:=by
     rw [l7,l3,bj];exact ⟨b,hb,ht⟩
    rw [j] at e;cases e
   rw [ha'.hs0,ha'.hs1,aj,au] at m;rw [hb'.hs0,hb'.hs1,aj,au] at l
   cases f <;> simp only [qab,↓reduceIte,i1,i2,aj,ak] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
lemma Xe {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f sz ls pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (zr:(ws.map J.tt).Nodup) (zj:∀ w ∈ ws,e1 M pairs lanes w) (t:pz < 64^lanes.length) (x:∀ l < lanes.length,32<=c5 pz l) (zq:succ sz=f) :
  (i4 M (2^pairs.length - 1) (f3 lanes.length) true f sz ls pz ws ws [] 0).any (fun s=>p s.ls s.pz s.ws)=true ->
   G8 M (2^pairs.length - 1) (f3 lanes.length) (qah (f3 lanes.length) 5) (b5 ws) ls pz p ws (f5 pz (f3 lanes.length) ws)=true:=by
 let e:=f3 lanes.length
 let m60:=2^pairs.length - 1
 have zm:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have zl:ble sz f=true:=ble_eq.mpr (by omega);have zk:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zp:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zo:beq (succ sz) f=true:=beq_eq.mpr zq;have zn:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zf:∀ (y:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   (j4 M m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (b8 j) (b8 k)) (g7 j k i) i y).any (fun s=>p s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if y then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if y then p7 M m60 e (qah e 5) pz (beq (b5 ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b8 j) (b8 k)) (b8 i) j k (f5 pz e i) (lor a.tt b.tt)
    else p6 m60 e (qah e 5) pz (beq (b5 ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b8 j) (b8 k)) (b8 i) j k (f5 pz e i) (land a.tt b.tt))=true:=by
  intro y a b j k i z h;have za:a ∈ ws:=z ▸ by simp
  have z2:b ∈ ws:=z ▸ by simp
  have n:=zj a za;have m:=zj b z2
  have v:a.c < 64^lanes.length/\∀ l < lanes.length,c5 a.c l<=1 :=
   ⟨(m0 n).1,fun l hl=>((m0 n).2 l hl).1⟩
  have u:b.c < 64^lanes.length/\∀ l < lanes.length,c5 b.c l<=1 :=
   ⟨(m0 m).1,fun l hl=>((m0 m).2 l hl).1⟩
  have hδ_and:=Dq
   ⟨n.ha.1,fun l hl=>(n.ha.2 l hl).1⟩ (R1 m)
   ⟨m.ha.1,fun l hl=>(m.ha.2 l hl).1⟩ (R1 n)
  have hδ_or:=Dq
   ⟨n.hb.1,fun l hl=>(n.hb.2 l hl).1⟩ (R1 m)
   ⟨m.hb.1,fun l hl=>(m.hb.2 l hl).1⟩ (R1 n)
  cases y <;> (
   unfold j4 at h
   simp only [qab,↓reduceIte,zm,zl,zk,zp,zo,zn,
    ad,ae,ag,ah,ai,k7] at h
   first
   | (
    cases o:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [o,ad,↓reduceIte,qaD,qab] at h
    cases r:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [o,r,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l4 (land a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [o,r,hf,ac,qab,↓reduceIte,qaf,k5,k6,qac] at h)
   | (
    cases o:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [o,ad,↓reduceIte,qaD,qab] at h
    cases r:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [o,r,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l5 M (lor a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [o,r,hf,ac,qab,↓reduceIte,qaf,k5,k6,qac] at h)
   refine ⟨o,?_⟩;simp only [p6,p7,qab,↓reduceIte];apply g3 r;rw [e0,e0,e0,qac,qac,qac];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k7] at hb;apply g3 hb
     first | unfold J5 | unfold J9
     apply g3 hf
     (first | unfold i6 | unfold i7);simp only [j9,n5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zi,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zt:beq (land (sub pz a.c) e) e=true:=by
      first
      | exact P3 t x hδ_and.1 hδ_and.2 v.1 v.2 r zi
      | exact P3 t x hδ_or.1 hδ_or.2 v.1 v.2 r zi
     apply g3 zt;simp only [<- k7] at hb;apply g3 hb
     first | unfold D7 | unfold D9
     apply g3 zi;simp only [<- k7] at ze;apply g3 ze
     first
     | (have hd:=A9 m60 (f7 e false a b) a j k (f5 pz e i);simp only [f7,qab,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     | (have hd:=A9 m60 (f7 e true a b) a j k (f5 pz e i);simp only [f7,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     apply g3 z1;apply g3 hf;(first | unfold i6 | unfold i7);simp only [j9,n5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zg,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zs:beq (land (sub pz b.c) e) e=true:=by
      first
      | exact P3 t x hδ_and.1 hδ_and.2 u.1 u.2 r zg
      | exact P3 t x hδ_or.1 hδ_or.2 u.1 u.2 r zg
     apply g3 zs;simp only [<- k7] at hb;apply g3 hb
     first | unfold D7 | unfold D9
     apply g3 zg;simp only [<- k7] at ze;apply g3 ze
     first
     | (have hd:=A9 m60 (f7 e false a b) b j k (f5 pz e i);simp only [f7,qab,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     | (have hd:=A9 m60 (f7 e true a b) b j k (f5 pz e i);simp only [f7,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     apply g3 z1;apply g3 hf;(first | unfold i6 | unfold i7);simp only [j9,n5];exact hn
   . right;right;right;obtain ⟨zh,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨z0,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(P5 (f7 e false a b) a b j k i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=Dh false zj za z2 (beq_eq.mp z0);have zd:beq (b5 ws) m60=true:=beq_eq.mpr q;apply g3 zd;unfold Y7;apply g3 zh;rw [q] at z0;apply g3 z0)
     | (have hc:=(P5 (f7 e true a b) a b j k i).symm;simp only [f7,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=Dh true zj za z2 (beq_eq.mp z0);have zd:beq (b5 ws) m60=true:=beq_eq.mpr q;apply g3 zd;unfold Y9;apply g3 zh;rw [q] at z0;apply g3 z0)
     apply g3 hf;(first | unfold i6 | unfold i7);simp only [j9,n5];exact hn)
 change _->G8 M m60 e (qah e 5) (b5 ws) ls pz p ws (f5 pz e ws)=true;rw [Dv]
 rw [Dt pz e ls _ _
  (fun a b zc zb _ _ j k i tt=>p6 m60 e (qah e 5) pz (beq (b5 ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f5 pz e (j0 i)) tt)
  (fun a b zc zb _ _ j k i tt=>p7 M m60 e (qah e 5) pz (beq (b5 ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f5 pz e (j0 i)) tt)
  (fun a b zc j k i tt=>by simp only [k4])
  (fun a b zc j k i tt=>by simp only [k4])
  ws]
 exact W9 M m60 e f sz ls pz p ws zr _ _
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf false a b j k i z h;exact ⟨hp,by simpa only [k4,qab,↓reduceIte] using hd⟩)
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf true a b j k i z h;exact ⟨hp,by simpa only [k4,↓reduceIte] using hd⟩)
lemma Xd (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (zb:(ws.map J.tt).Nodup) :
  (i4 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   K4 m m60 f (qah f 5) ls pz n ws (e5 ws)=true:=by
 have z:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have y:ble e e=true:=ble_eq.mpr (le_refl _);have x:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z1:beq e e=true:=beq_eq.mpr rfl;have z0:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j4 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (b8 k) (b8 l)) (g7 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   B4 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j4 at h
   simp only [qab,↓reduceIte,z,y,x,z1,z0,
    ad,ae,af,ag,ai,k7] at h
   first
   | (
    cases j:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ad,↓reduceIte,qaD,qab] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l4 (land a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [j,p,hf,ac,qab,↓reduceIte,qaf,qaD,k5,k6,qac,bi] at h)
   | (
    cases j:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ad,↓reduceIte,qaD,qab] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l5 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [j,p,hf,ac,qab,↓reduceIte,qaf,qaD,k5,k6,qac,bi] at h)
   refine ⟨j,?_⟩;simp only [B4,qab,↓reduceIte];rw [c9];apply g3 p;rw [c9,c9,c9,c9,c9,e0,e0,qac,qac];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,u⟩:=and_eq_true_iff.mp h1';obtain ⟨v,hn⟩:=and_eq_true_iff.mp h2';rw [c9];simp only [<- k7] at hb;apply g3 hb;rw [c9];simp only [<- k7] at u;rw [<- e0] at u;apply g3 u
     first
     | (have hd:=P8 m60 (f7 f false a b) k l (e5 i);simp only [f7,qab,↓reduceIte,k4] at hd;rw [<- hd] at v)
     | (have hd:=P8 m60 (f7 f true a b) k l (e5 i);simp only [f7,↓reduceIte,k4] at hd;rw [<- hd] at v)
     apply g3 v;apply g3 hf;(first | unfold i6 | unfold i7);simp only [j9,k4];exact hn
   . right;left;obtain ⟨za,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(B0 (f7 f false a b) a k l i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(B0 (f7 f true a b) a k l i).symm;simp only [f7,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [c9];apply g3 za;apply g3 hf;rw [c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(B0 (f7 f false a b) b k l i).symm;simp only [f7,qab,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(B0 (f7 f true a b) b k l i).symm;simp only [f7,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [c9];apply g3 z2;apply g3 hf;rw [c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4];exact hn)
 unfold K4
 exact W9 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [B4,c9,qab,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [B4,c9,↓reduceIte] using hd⟩)
lemma Xf (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (z2:(ws.map J.tt).Nodup) (hsz:succ sz < e) :
  (i4 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   K5 k m60 f (qah f 5) ls pz (beq (succ (succ sz)) e) n ws (e5 ws)=true:=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have v:ble sz e=true:=ble_eq.mpr (by omega);have u:ble (succ sz) e=true:=ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have y:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j4 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (b8 l) (b8 m)) (g7 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   B5 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j4 at h
   simp only [qab,↓reduceIte,x,v,u,z,y,
    ad,ae,ag,ah,ai,k7] at h
   first
   | (
    cases i:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ad,↓reduceIte,qaD,qab] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l4 (land a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [i,p,hf,ac,qab,↓reduceIte,qaf,k5,k6,qac] at h)
   | (
    cases i:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ad,↓reduceIte,qaD,qab] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ac,ad,qab,↓reduceIte,qaD] at h
    cases hf:l5 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,qab,↓reduceIte,qaD] at h
    simp only [i,p,hf,ac,qab,↓reduceIte,qaf,k5,k6,qac] at h)
   refine ⟨i,?_⟩;simp only [B5,qab,↓reduceIte];rw [c9];apply g3 p;rw [c9,c9,c9,c9,e0,e0,e0,qac,qac,qac];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k7] at hb;apply g3 hb;apply g3 hf;rw [c9,c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨z1,hb⟩:=and_eq_true_iff.mp h1';simp only [<- k7] at hb;apply g3 hb;rw [c9];apply g3 z1;apply g3 hf;rw [c9,c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z0,hb⟩:=and_eq_true_iff.mp h1';simp only [<- k7] at hb;apply g3 hb;rw [c9];apply g3 z0;apply g3 hf;rw [c9,c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=and_eq_true_iff.mp h4;rw [c9];apply g3 t;apply g3 hf;rw [c9,c9]
     (first | unfold i6 | unfold i7);simp only [j9,k4]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,qab,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=and_eq_true_iff.mp h2';exact g3 za hn)
 unfold K5
 exact W9 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [B5,c9,qab,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [B5,c9,↓reduceIte] using hd⟩)
lemma Wy {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (n k:ℕ) (nb:Bool) (st0:g2) (s:(st0.ws.map J.tt).Nodup) (o:∀ w ∈ st0.ws,e1 M pairs lanes w) (p:st0.pz < 64^lanes.length) (t:∀ l < lanes.length,32<=c5 st0.pz l) (v:st0.ws.length<=k+4) : (u4 target st0.ws||(r8 M (2^pairs.length - 1) (f3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j6 M target n (2^pairs.length - 1) (f3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j6 M target n (2^pairs.length - 1) (f3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have r:ble (g5 st0.ws) (succ (succ (k+2)))=true:=by
  rw [w7];exact ble_eq.mpr v
 cases nb
 . unfold j6 r8;simp only [qab,↓reduceIte,ad,ag,Q0];unfold R0;simp only [e2,o2,R3,l7,r,qac];intro h;rcases h with hg | e
   . exact qae hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,qaT,bk,qab] at e ⊢
       cases m:beq (g5 st0.ws) (succ (succ (k+2)))
       . simp only [↓reduceIte,qab]
         have z0:g5 st0.ws<=succ (k+2):=by
          rw [w7] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [beq_eq.mpr he] at m;cases m
          omega
         rw [Ec M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws z0];exact e
       . simp only [↓reduceIte];rw [beq_eq.mp m] at e;rw [Q1 M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold j6 r8;simp only [↓reduceIte,ac,ah,Q0];unfold R4;simp only [e2,o2,R3,Eu,Eq,l7,r,qac];intro h;rcases h with hg | e
   . exact qae hg
   . right
     cases f:beq (g5 st0.ws) (succ (succ (k+2)))
     . simp only [f,↓reduceIte,qab,qaf,qaT,bk,qac] at e ⊢;have u:g5 st0.ws≠k+4:=fun he=>by rw [beq_eq.mpr he] at f;cases f
       rw [w7] at u
       cases j:beq (g5 st0.ws) (succ (k+2))
       . simp only [↓reduceIte,qab];have hne0:st0.ws.length≠k+3:=fun he=>by rw [w7,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g5 st0.ws)) (succ (k+2))
         . simp only [↓reduceIte,qab,qac];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw [w7,beq_eq.mpr he] at i;cases i
           have z:succ (g5 st0.ws) < succ (k+2):=by rw [w7];omega
           rcases e with hb | hu
           . left;exact Xf M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws s z hb
           . right;rw [<- l7];exact X0 (f3 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [w7];omega) (ble_eq.mpr (by rw [w7];omega)).symm st0.ws [] rfl hu
         . simp only [↓reduceIte,qac];have x:succ (g5 st0.ws)=succ (k+2):=beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Xe (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws s o p t x hb
           . right;rw [<- l7];exact X0 (f3 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [w7];omega) (ble_eq.mpr (by rw [w7];omega)).symm st0.ws [] rfl hu
       . simp only [↓reduceIte,qac];have y:g5 st0.ws=succ (k+2):=beq_eq.mp j;rcases e with hb | hu
         . left;rw [y] at hb;exact Xd M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws s hb
         . right
           have z2:false=ble (succ (g5 st0.ws)) (succ (k+2)):=by
            cases z1:ble (succ (g5 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z1;omega
           rw [<- l7];exact X0 (f3 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz false _ st0.ws o (by omega) z2 st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,qaT,bk,qab] at e ⊢;rw [beq_eq.mp f] at e;rw [Q1 M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Xu {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (xh:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (y2:(ws.map J.tt).Nodup) (xx:∀ w ∈ ws,e1 M pairs lanes w) (xr:p9 avM_fn lanes (k+3) nb.toNat pz ws) (u2:m1 (e6 M) (f6 M) target nb.toNat ls zs (ws.map J.tt).toFinset) (ux:zs.length<=k+3) (vh:ws.map J.tt≠[target]) : ∃ (c:g2) (nb':Bool), (if !nb||beq ws.length (k+4) then d4 false ws=2^pairs.length - 1/\nb'=false /\ c ∈ i4 M (2^pairs.length - 1) (f3 lanes.length) false (k+3) ws.length ls pz ws ws [] 0 else (nb'=true/\c ∈ i4 M (2^pairs.length - 1) (f3 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/ (nb'=false/\c ∈ u6 M (2^pairs.length - 1) (f3 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\ ∃ zs',zs'.length<=k+2 /\ (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e1 M pairs lanes w) /\ p9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\ m1 (e6 M) (f6 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uu:=m8 u2
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=P6 y2 u2;exact absurd (by simp [hx]) vh
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f3 lanes.length
  have xp:∀ l < lanes.length,32<=c5 pz l :=
   (t7 lanes.length pz xr.1).mp (F7 xh y2 xx xr uu ux)
  have hle':zs'.length<=k+2:=by simp only [qam] at ux;omega
  have zw:∀ (nu_c:ℕ) (f:Finset ℕ) (zr:i5 (e6 M) (f6 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,e1 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ B9 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zr chkT chkS cls cpz cws hnc s zd hT hS;unfold B9;cases chkT
   . simp only [qab,↓reduceIte]
     cases chkS
     . simp
     . have hd:=W8 hp hnc s (zd ▸ zr) hle' (hS rfl);simp [hd,m60]
   . have h0:=D4 hp hnc s (zd ▸ zr) hle' (hT rfl);simp [h0,m60]
  rcases u2 with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,uo,rfl,hz⟩,xu,xi,hs,rfl⟩,zg⟩ |
            ⟨ve,⟨A,f,⟨a_tt,rfl,hz⟩,xu,xi,hs,rfl⟩,zg⟩⟩
  . have zr:=m8 zg;have xl:z ∉ f:=fun hm=>xi (hs ▸ be _ hm);have xd:=n3 zr;rw [bc xl] at xd;have xw:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));have un:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));obtain ⟨wa,yi,rfl⟩:=mem_map.mp xw;obtain ⟨wb,yh,rfl⟩:=mem_map.mp un;have uq:wa≠wb:=fun he=>uo (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 q:List J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::q))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      m1 (e6 M) (f6 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,e1 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->d4 d cws=m60) ->
      ∃ c ∈ i4 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e1 M pairs lanes w) /\
        p9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        m1 (e6 M) (f6 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 q uj xc yx hz' u1 xa um;have n:=m8 xa
     let r:=l0++l1++q
     have z0:ws.Perm (a::b::r):=by
      rw [xc];have p1:(l0++(a::(l1++(b::q)))).Perm (a::(l0++(l1++(b::q)))):=List.perm_middle
      have p2:(l0++(l1++(b::q))).Perm (b::(l0++l1++q)):=by
       simpa [ax] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=q))
      exact p1.trans (p2.cons a)
     have xb:((a::b::r).map J.tt).Nodup:=(z0.map J.tt).nodup_iff.mp y2;have xg:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xb).1 (qay _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xb).2).1;have x1:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xb).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xb).1 (by simp [he]);have ug:ws.length=r.length+2:=by simpa using z0.length_eq
     have z2:e1 M pairs lanes a:=xx a (z0.mem_iff.mpr (by simp));have zz:e1 M pairs lanes b:=xx b (z0.mem_iff.mpr (by simp));have zy:∀ w ∈ r,e1 M pairs lanes w:=fun w hw=>xx w (z0.mem_iff.mpr (by simp [hw]));have u:=Finset.mem_filter.mp hz'
     have ul:r7 M z ws=true :=
      Ee u.2.1 u.2.2 (fun hm=>xi (List.mem_toFinset.mpr hm))
     have ui:h8 ls a.tt b.tt z=true:=Yy ls a.tt b.tt z u1
     have us:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [az,aN] at u;rcases u.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zq⟩:=us
     let ym:=if e then a.lo|||b.lo else a.lo&&&b.lo
     let yr:=if e then a.hi|||b.hi else a.hi&&&b.hi
     let y1:=ym^^^yr
     let yl:=ym&&&y1
     let za:=if e then a.a&&&b.a else a.a|||b.a
     let zb:=if e then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let v1:=y1^^^yl
     let znc:=m4 lanes.length^^^zc
     let nw:J:=⟨z,ym,yr,yl,y1,v1,za,zb,zc,znc⟩
     have zm:e1 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,qab] at zq ym yr y1 yl za zb zc nw ⊢
      . subst zq;exact Za z2 zz
      . subst zq;exact Zq z2 zz
     have zt:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(z0.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yx]
      simp only [az,qaW,aN,aw] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xg (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (qad (qad hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (qad hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let m:Bool:=decide (a.tt ∈ f)
     let zo:Bool:=decide (b.tt ∈ f)
     let y:=(pz+(a.c&&&b.c)) - nw.c
     have ya:=Va (nw:=nw) e z2 zz zq rfl hz' z0 (Wd xr uj) xp m zo;have zh:=ya.1;have zi:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match m,zo with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match m,zo with | false,false=>y | true,false=>y - a.c | false,true=>y - b.c | true,true=>(y - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,e1 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length<=k+3:=by
      have zx:z ∉ r.map J.tt:=fun hm=>xl (zt z |>.mp hm).1;have xs:z≠a.tt:=fun he=>xi (yx ▸ by simp [he])
      have yu:z≠b.tt:=fun he=>xi (yx ▸ by simp [he])
      cases zv:m <;> cases yo:zo
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using yo
        have t:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zx,x1⟩
        have zk:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact qae rfl;exact qad hv
         . rintro (rfl | hv);exact qae rfl
           exact qad ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have o:(nw::r).length<=k+3:=by
         rw [<- qal J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::r,y,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw,zk,o⟩
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using yo
        have t:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yu,zx],List.nodup_cons.mpr ⟨yf,x1⟩⟩
        have zk:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact qae rfl;exact qad hb';exact qad hv
         . rintro (rfl | hv);exact qae rfl
           by_cases h2:v=b.tt
           . exact qad (qae h2)
           . exact qad (qad ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have o:(nw::b::r).length<=k+3:=by
         rw [<- qal J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::b::r,y - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using yo
        have t:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xs,zx],List.nodup_cons.mpr ⟨xg,x1⟩⟩
        have zk:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact qae rfl;exact qad ha';exact qad hv
         . rintro (rfl | hv);exact qae rfl
           by_cases h1:v=a.tt
           . exact qad (qae h1)
           . exact qad (qad ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have o:(nw::a::r).length<=k+3:=by
         rw [<- qal J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::a::r,y - a.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using yo
        have t:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xs,yu,zx],List.nodup_cons.mpr ⟨by simp [hab',xg],List.nodup_cons.mpr ⟨yf,x1⟩⟩⟩
        have zk:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact qae rfl;exact qad ha';exact qad hb';exact qad hv
         . rintro (rfl | hv);exact qae rfl
           by_cases h1:v=a.tt
           . exact qad (qae h1)
           . by_cases h2:v=b.tt
             . exact qad (qad (qae h2))
             . exact qad (qad (qad ⟨hv,h1,h2⟩))
        have o:(nw::a::b::r).length<=k+3:=by
         rw [<- qal J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::a::b::r,(y - a.c) - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
     obtain ⟨cws,cpz,zp,zl,hnc,s,zd,o⟩:=yg;have hstep_inv':p9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zp,zl];exact zh
     have z1:cpz&&&gd=gd:=F7 xh hnc s hstep_inv' (zd ▸ n) hle'
     have xn:y&&&gd=gd:=by
      rw [t7 lanes.length y zi];intro l hl;have yk:=(t7 lanes.length cpz hstep_inv'.1).mp z1 l hl
      have hsub_le:c5 cpz l<=c5 y l:=by
       rw [zl];have zn:=m0 z2;have xk:=m0 zz
       have up:∀ j < lanes.length,31<=c5 y j:=by
        intro j hj;have hq:c5 y j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xp j hj;have:=(m0 zm).2 j hj |>.1;omega
       cases m <;> cases zo
       . exact le_refl _
       . rw [(k8 lanes.length y b.c zi xk.1 (fun j hj=>by
          have:=up j hj;have:=(xk.2 j hj).1;omega)).2 l hl];omega
       . rw [(k8 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=up j hj;have:=(zn.2 j hj).1;omega)).2 l hl];omega
       . have yy:=k8 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=up j hj;have:=(zn.2 j hj).1;omega)
         have vc:=k8 lanes.length (y - a.c) b.c yy.1 xk.1 (fun j hj=>by
          rw [yy.2 j hj];have:=up j hj;have:=(zn.2 j hj).1;have:=(xk.2 j hj).1;omega)
         rw [vc.2 l hl,yy.2 l hl];omega
      omega
     have uc:d4 d cws=m60:=um cws hnc s zd
     have zu:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q)=d4 d r:=by
      simp [r,B2,bg]
     have ur:⟨z,cpz,cws⟩ ∈ j4 M m60 gd d (k+3) ws.length ls pz ws a b (e4 d a) (e4 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r q e:=by
      unfold j4
      have hpor':h8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,qab] at zq ⊢ <;> simpa [i1,i2,<- zq] using ui
      have hfr':(if e then l5 M z ws else l4 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,qab]
       . exact Ve ul
       . exact Vo ul
      have uz:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xh p hp).2.1 (by rw [h0,Nat.and_zero])
      have yz:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=y:=by
       have h1:=Xr uz z2 zz xr.1 xp (fun l hl=>(xr.2 l hl).1) e;simpa [y,nw,zc,za,zb] using h1
      have yd:beq (land y gd) gd=true:=beq_eq.mpr xn;simp only [hpor',yz,yd,ac,qab,↓reduceIte]
      have xf:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q)) (if d then y1 else yl) =
        e4 d nw|||d4 d r:=by
       rw [zu,i2,bh];cases d <;> rfl
      have xv:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (qah gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vb:gd>>>5=m4 lanes.length:=We lanes.length
       cases e <;> simp only [↓reduceIte,qab] at zq ⊢ <;> simp [nw,zq,ym,yr,y1,yl,v1,za,zb,zc,znc,vb]
      have ut:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zq]
      have ys:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yt:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yq:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e4 d nw|||d4 d r:=by
       cases e <;> simpa [ym,yr,y1,yl,i1,i2,q7] using xf
      rw [xv,ut,yq,zu,yt,ys];simp only [hfr',ac,qab,↓reduceIte,qaO]
      cases zv:m <;> cases yo:zo <;> simp only [zv,yo] at zp zl
      . subst zp;subst zl;left;left;left;have zj:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at o;omega);have ze:beq (e4 d nw|||d4 d r) m60=true:=by simpa [beq_eq,m9] using uc
        have va:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) m60||beq (lor (d4 d r) nw.a0) m60))=true:=by
         cases ud:d&&beq ws.length (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,uw⟩:=and_eq_true_iff.mp ud;have hlen0':=beq_eq.mp uw;exact Wr hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,ze,va,qbg,↓reduceIte]
        exact zw nu_out f n false (d&&beq ws.length (k+3)) z y (nw::r) hnc s zd (by simp)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub y b.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e4 d nw|||d4 d r) (e4 d b)) m60=true:=by
         rw [beq_eq,i2,<- uc,m9,m9];apply aq;intro i;simp only [ak]
         cases (e4 d nw).testBit i <;> cases (d4 d r).testBit i <;> cases (e4 d b).testBit i <;> rfl
        have yv:(!(d&&beq (succ ws.length) (k+3))||C2 m60 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ud:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,yb⟩:=and_eq_true_iff.mp ud;have hlen1':=beq_eq.mp yb;exact Eb hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,x2,ze,yv,qbn,qbg,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - b.c) (nw::b::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub y a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e4 d nw|||d4 d r) (e4 d a)) m60=true:=by
         rw [beq_eq,i2,<- uc,m9,m9];apply aq;intro i;simp only [ak]
         cases (e4 d nw).testBit i <;> cases (d4 d r).testBit i <;> cases (e4 d a).testBit i <;> rfl
        have yv:(!(d&&beq (succ ws.length) (k+3))||C2 m60 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ud:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,yb⟩:=and_eq_true_iff.mp ud;have hlen1':=beq_eq.mp yb;exact Eb hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,x2,ze,yv,qbn,qbg,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - a.c) (nw::a::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub (sub y a.c) b.c) gd) gd=true:=beq_eq.mpr z1;simp only [zj,x2,qbg,↓reduceIte]
        exact zw nu_out f n (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((y - a.c) - b.c) (nw::a::b::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have yn:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yw:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::q)))) [] 0:=by
       apply Vq l0 [] 0 l1 q ⟨z,cpz,cws⟩;have vd:g7 (l0.reverse++[]) l1.reverse q=r:=by simp [g7,r]
       rw [vd]
       cases e
       . exact qae ur
       . exact qad ur
      rwa [<- xc] at yw
     exact ⟨⟨z,cpz,cws⟩,yn,zs',hle',hnc,s,hstep_inv',zd ▸ xa⟩
    have xo:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xu with h0 | hm | uv
     . exact qae h0
     . simp only [az,aN] at hm;rcases hm with h | h
       . exact qad (qae h)
       . exact qad (qad (qae h))
     . exact qad (qad (qad uv))
    by_cases xe:(!nb||beq ws.length (k+4))=true
    . have xz:d4 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xe with hnb0 | xt
       . cases nb with
         | false=>exact X2 hp xx uu
         | true=>simp at hnb0
       . exact D4 hp y2 xx uu ux (beq_eq.mp xt)
      have zf:m1 (e6 M) (f6 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xe with hnb0 | xt
       . cases nb with
         | false=>simpa using zg
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xt
         have hwr:ws.length<=f.card+2:=by
          rw [<- qal J.tt,<- bf y2,hs];have h1:=qap ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=qas wa.tt {wb.tt};simp at h2;omega
         have uy:(insert z f).card=zs'.length+1:=by
          rw [bc xl];omega
         exact Vh zg uy
      have xj:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,e1 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->d4 false cws=m60:=fun cws _ s zd =>
       X2 hp s (zd ▸ m8 zf)
      obtain ⟨l0,l1,q,xc | xc⟩:=Ev yi yh uq
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xc hs hz xo zf xj;exact ⟨c,false,by simp [xe,xz,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xc (by rw [hs,Finset.pair_comm]) (Er M wa.tt wb.tt ▸ hz) (by tauto) zf xj;exact ⟨c,false,by simp [xe,xz,hc,m60,gd],rest_ex⟩
    . have vf:nb=true:=by
       cases nb with
       | false=>simp at xe
       | true=>rfl
      subst vf
      have xy:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xe (by simp [hb])
      obtain ⟨l0,l1,q,xc | xc⟩:=Ev yi yh uq
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xc hs hz xo zg (fun _ _ s zd=>F6 hp s (zd ▸ zr));exact ⟨c,true,by simp [xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xc (by rw [hs,Finset.pair_comm]) (Er M wa.tt wb.tt ▸ hz) (by tauto) zg (fun _ _ s zd=>F6 hp s (zd ▸ zr));exact ⟨c,true,by simp [xy,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ve
    | true =>
     have zf:m1 (e6 M) (f6 M) target 0 z zs' (insert z f):=by simpa using zg
     have xm:=m8 zf;have xl:z ∉ f:=fun hm=>xi (hs ▸ be _ hm);have xd:=n3 xm;rw [bc xl] at xd;have xw:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));obtain ⟨a,ue,rfl⟩:=mem_map.mp xw;have u:=Finset.mem_filter.mp hz;have xq:z=M^^^a.tt:=Finset.mem_singleton.mp u.1
     have uf:ws.length<=k+3:=by
      rw [<- qal J.tt,<- bf y2,hs];have:=qap ({a.tt}:Finset ℕ) f;rw [qak] at this;omega
     have ul:r7 M z ws=true :=
      Ee u.2.1 u.2.2 (fun hm=>xi (List.mem_toFinset.mpr hm))
     have uh:C0 ls a.tt z=true:=Yj ls a.tt z (by
      rcases xu with h0 | hm | uv
      . exact qae h0
      . exact qad (qae (Finset.mem_singleton.mp hm))
      . exact qad (qad uv))
     obtain ⟨l0,q,xc⟩:=List.append_of_mem ue
     let r:=l0++q
     have z0:ws.Perm (a::r):=by rw [xc];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(z0.map J.tt).nodup_iff.mp y2;have xg:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have x1:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ug:ws.length=r.length+1:=by simpa using z0.length_eq
     have z2:e1 M pairs lanes a:=xx a ue;have zy:∀ w ∈ r,e1 M pairs lanes w:=fun w hw=>xx w (z0.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zm:e1 M pairs lanes nw:=by
      subst xq;exact Zb (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xh p h).1) z2
     have zt:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(z0.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [az,qaW,aN,aw] at he;constructor
      . intro hv;have uk:v≠a.tt:=fun h=>xg (h ▸ hv);rcases he.mp (qad hv) with h1 | hr
        . exact absurd h1 uk
        . exact ⟨hr,uk⟩
      . rintro ⟨hv,uk⟩
        rcases he.mpr (qad hv) with h1 | hr
        . exact absurd h1 uk
        . exact hr
     let m:Bool:=decide (a.tt ∈ f)
     have ya:=Vf (nw:=nw) (fun p h=>(xh p h).1) z2 xq rfl hz z0 xr xp m;have zh:=ya.1;have zi:=ya.2.1;have zx:z ∉ r.map J.tt:=fun hm=>xl (zt z |>.mp hm).1;have xs:z≠a.tt:=fun he=>xi (hs ▸ by simp [he])
     let cws:=if m then nw::a::r else nw::r
     let cpz:=if m then (pz - a.c) - a.c else pz - a.c
     have t:(cws.map J.tt).Nodup:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,qab]
      . exact List.nodup_cons.mpr ⟨zx,x1⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,xs,zx],List.nodup_cons.mpr ⟨xg,x1⟩⟩
     have s:∀ w ∈ cws,e1 M pairs lanes w:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,qab]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw
     have zd:(cws.map J.tt).toFinset=insert z f:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,qab]
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact qae rfl;exact qad hv
        . rintro (rfl | hv);exact qae rfl;exact qad ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        ext v;simp only [qaq,qaG,az,aw,zt,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact qae rfl;exact qad ha';exact qad hv
        . rintro (rfl | hv);exact qae rfl
          by_cases h1:v=a.tt
          . exact qad (qae h1)
          . exact qad (qad ⟨hv,h1⟩)
     have o:cws.length<=k+3:=by
      rw [<- qal J.tt,<- bf t,zd,bc xl];omega
     have z1:cpz&&&gd=gd:=F7 xh t s zh (zd ▸ xm) hle'
     have xn:(pz - a.c)&&&gd=gd:=by
      rw [t7 lanes.length (pz - a.c) zi];intro l hl;have yk:=(t7 lanes.length cpz zh.1).mp z1 l hl
      cases zv:m <;> simp only [cpz,zv,↓reduceIte,qab] at yk
      . exact yk
      . have zn:=m0 z2
        have yy:=k8 lanes.length (pz - a.c) a.c zi zn.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xp j hj;have:=(zn.2 j hj).1;omega)
        rw [yy.2 l hl] at yk;omega
     have yc:d4 false cws=m60:=X2 hp s (zd ▸ xm)
     have zu:lor (lor 0 (d4 false l0)) (d4 false q)=d4 false r:=by
      simp [r,B2]
     have vg:⟨z,cpz,cws⟩ ∈ G0 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r q:=by
      unfold G0;have hpor':C0 ls a.tt (xor M a.tt)=true:=by simpa [q7,<- xq] using uh
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xn;have hfr':r7 M (xor M a.tt) ws=true:=by simpa [q7,<- xq] using ul
      simp only [hpor',ac,qab,↓reduceIte,hpz0',hfr',qaO]
      have xv:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xq]
      have xf:lor (lor (lor 0 (d4 false l0)) (d4 false q)) a.a0 =
        e4 false nw|||d4 false r:=by
       rw [zu,i2,bh];rfl
      rw [xv,xf,show xor M a.tt=z from xq.symm]
      cases zv:m <;> simp only [cws,cpz,zv,↓reduceIte,qab] at t s zd o z1 yc ⊢
      . left;have zj:ble ws.length (k+3)=true:=ble_eq.mpr uf;have ze:beq (e4 false nw|||d4 false r) m60=true:=by simpa [beq_eq,m9] using yc
        simp [zj,ze]
      . right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e4 false nw|||d4 false r) a.s0) m60=true:=by
         rw [beq_eq,i2,<- yc,m9,m9];apply aq;intro i;simp only [ak]
         change ((e4 false nw).testBit i||(d4 false r).testBit i||(e4 false a).testBit i) =
             ((e4 false nw).testBit i||((e4 false a).testBit i||(d4 false r).testBit i))
         cases (e4 false nw).testBit i <;> cases (d4 false r).testBit i <;> cases (e4 false a).testBit i <;> rfl
        simp only [zj,x2,ze,qbg,↓reduceIte,List.mem_singleton];rfl
     have ub:⟨z,cpz,cws⟩ ∈ u6 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yw:⟨z,cpz,cws⟩ ∈ u6 M m60 gd (k+3) ws.length ls pz ws (l0++(a::q)) [] 0:=by
       apply Ww l0 [] 0 q ⟨z,cpz,cws⟩;simpa [r] using vg
      rwa [<- xc] at yw
     have ua:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [ua,ub,m60,gd],zs',hle',t,s,zh,zd ▸ zf⟩
lemma Dz {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (z1:target≠0) (z0:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (v:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) : ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J), (ws.map J.tt).Nodup->(∀ w ∈ ws,e1 M pairs lanes w) -> p9 avM_fn lanes k nb.toNat pz ws -> m1 (e6 M) (f6 M) target nb.toNat ls zs (ws.map J.tt).toFinset -> zs.length<=k -> j6 M target (M^^^target) (2^pairs.length - 1) (f3 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z2:zs=[]:=qaI (by omega);subst z2;obtain ⟨x,rfl,hx⟩:=P6 f e
  cases nb <;> simp [j6,w5,Eo,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold j6 w5;simp only [qab,↓reduceIte];exact X3 f (m8 e) h
   . unfold j6 w5;simp only [↓reduceIte];exact X3 f (m8 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold j6 w5;simp only [qab,↓reduceIte];exact Du f (fun w hw=>(o w hw).sub) z1 z0 (m8 e) h
    . unfold j6 w5;simp only [↓reduceIte];exact Du f (fun w hw=>(o w hw).sub) z1 z0 (m8 e) h
   | succ k =>
    intro nb ls pz zs ws f o n e h
    have r:ws.length<=k+4:=by
     have hc:=n3 (m8 e);rw [bf f,qal] at hc;omega
    have q:∀ l < lanes.length,32<=c5 pz l :=
     (t7 lanes.length pz n.1).mp (F7 v f o n (m8 e) h)
    apply Wy (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o n.1 q r
    rw [qac]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Eo,hg]
    . right;obtain ⟨c,nb',m,zs',hle',hnc,s,j,i⟩:=Xu hp v f o n e h hg;unfold r8;simp only [w7]
      by_cases t:(!nb||beq ws.length (k+4))=true
      . simp only [t,↓reduceIte] at m ⊢;obtain ⟨u,rfl,z⟩:=m;have y:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr u;simp only [y,↓reduceIte,qaT,bk,bj];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
      . simp only [t,qab,↓reduceIte,qaf,qaT,bk,qac,bj] at m ⊢;rcases m with ⟨rfl,z⟩ | ⟨rfl,za⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc s j i hle'⟩
        . right;exact ⟨c,za,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
def y9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y9 tt rest
def z3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*z3 tt rest
lemma Vx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  K1 (y9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [y9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y9;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [qam,qav,qaw];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [qaZ]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*y9 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i1] using he
    | succ l =>
     rw [n6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*y9 tt e)/64 =
       y9 tt e:=by omega
     rw [hd];simpa [qba] using ih.2 l (qaA hl)
lemma Vy (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  K1 (z3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [z3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold z3;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [qam,qav,qaw];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [qaZ]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*z3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i1] using he
    | succ l =>
     rw [n6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*z3 tt e)/64 =
       z3 tt e:=by omega
     rw [hd];simpa [qba] using ih.2 l (qaA hl)
lemma J8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (o:∀ w ∈ ws,e1 M pairs lanes w) (i:ws.length<=63) : f0 ws < 64^lanes.length /\ ∀ l < lanes.length,c5 (f0 ws) l=g6 ws l/\g6 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f0,g6,Q9],by simp [g6]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e1 M pairs lanes x:=fun x hx=>o x (qay _ hx);have ⟨n,h⟩:=ih m (by simp only [qam] at i;omega);have f:=m0 k
  have j:=W6 lanes.length w.c (f0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [qam] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c5 (w.c+f0 e) l=c5 w.c l+g6 e l /\
   c5 w.c l+g6 e l<=e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def c4:ℕ:=68719476735
def g0:ℕ:=4434302556
lemma Yi:c4=2^i3 - 1:=by decide +kernel
lemma B3 (r:ℕ):c4.testBit r=decide (r < i3):=by
 rw [Yi,ar]
def Ew:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Zy (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def z7:List (List Bool):=Ew.map Zy
def a4:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Cq (M:ℕ):Finset ℕ:=(a4.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ j8 (e6 M) (f6 M) (g0&&&M) k 1 (Cq M)
def G5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q3 pairs w.tt)&&beq w.hi (q2 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y9 w.tt lanes)&&beq w.b (z3 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m4 lanes.length) w.c)
def H8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q3 pairs w
 let hi:=q2 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y9 w lanes
 let b:=z3 w lanes
 let c:=lor a b
 let nc:=xor (m4 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u3:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then u3 xs acc else u3 xs (x::acc)
lemma Q8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (h:G5 M pairs lanes w=true):e1 M pairs lanes w:=by
 unfold G5 at h;simp only [qai,Bool.not_eq_true',beq_eq,i1,i2,q7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Vx w.tt lanes
 . rw [hb];exact Vy w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g1 (J:List (List Bool)) (i:ℕ):ℕ:=x5 (J.map fun w=>w.getD i false)
lemma Xl (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
lemma w4 (J:List (List Bool)) (i r:ℕ) : (g1 J i).testBit r=(J.getD r []).getD i false:=by
 rw [g1,Z4,Xl]
lemma Z7 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact qaj h
lemma Z6 {J:List (List Bool)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma Xn {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) : (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Xm {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
lemma El (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
lemma Aa {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g1 (J.map (fun w=>step w g)) i=g1 J i:=by
 apply aq;intro r;rw [w4,w4,El]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Xn (by rw [hl _ (Z7 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Z6 (qax h)]
lemma Xw {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ} (hi:L<=i):g1 J i=0:=by
 apply aq;intro r;rw [w4,qaM]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Z7 h)];exact hi)
 . rw [Z6 (qax h)];rfl
lemma Yp {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3<=r) : (g1 J i).testBit r=false:=by
 rw [w4,Z6 (by omega)];rfl
lemma Et {x:ℕ} (hx:∀ r,i3<=r->x.testBit r=false):x&&&c4=x:=by
 apply aq;intro r;rw [aj,B3]
 by_cases h:r < i3 <;> simp [h];exact hx r (qax h)
lemma Ex {x:ℕ} (hx:∀ r,i3<=r->x.testBit r=false):x|||c4=c4:=by
 apply aq;intro r;rw [ak,B3]
 by_cases h:r < i3 <;> simp [h];exact hx r (qax h)
def Ac (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma z4 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (hN:J.length=i3) (g:Gate) (z:ℕ) (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3<=r->z.testBit r=false)) :
  g1 (J.map (fun w=>step w g)) L=z:=by
 apply aq;intro r;rw [w4,El]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Xm (w:=J.getD r []) (g:=g);rw [hl _ (Z7 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ez:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def w6 (gs:List Gate):ℕ:=(gs.filter fun g=>Ez g.op).length
lemma Ux (C:Circuit):w6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
lemma Xy {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,j3 c4 av (g1 J i)) (g:Gate) (hg:Ac g) : ∃ z,(j3 c4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e6 c4 a b) \/ (g.op=GateOp.not/\∃ a ∈ av,z ∈ f6 c4 a)) /\
   g1 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Yp hN;have n:∀ r,i3<=r->c4.testBit r=false:=fun r hr=>by rw [B3];simp;omega
 have hmk':∀ r,r < i3->c4.testBit r=true:=fun r hr=>by rw [B3];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨c4,qae (qad (qae rfl)),z4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,qae (qae rfl),z4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨c4,qae (qad (qae rfl)),z4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g1 J i,qae (e i),z4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],hi i r⟩
  . refine ⟨g1 J i,qae (e i),z4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],hi i r⟩
  . refine ⟨c4^^^g1 J i,?_,z4 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c4^^^g1 J i=0
        . exact qae (qae k)
        . by_cases f:c4^^^g1 J i=c4
          . exact qae (qad (qae f))
          . exact qad (qad ⟨rfl,g1 J i,l,Finset.mem_filter.mpr ⟨qaC _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp [n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g1 J i&&&g1 J j,?_,z4 hl hN _ _ ?_⟩
    . by_cases k:g1 J i&&&g1 J j=0
      . exact qae (qae k)
      . by_cases f:g1 J i&&&g1 J j=c4
        . exact qae (qad (qae f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,an,Et (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Et (hi i)];exact e i
            . by_cases he:g1 J i=g1 J j
              . left;rw [he,qat];exact e j
              . exact qad (qae ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨g1 J i|||g1 J j,?_,z4 hl hN _ _ ?_⟩
    . by_cases k:g1 J i|||g1 J j=0
      . exact qae (qae k)
      . by_cases f:g1 J i|||g1 J j=c4
        . exact qae (qad (qae f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,bh,Ex (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,qaS];exact e i
            . rw [hj1,Ex (hi i)] at f;exact absurd rfl f
            . by_cases he:g1 J i=g1 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact qad (qae ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨c4^^^g1 J i,?_,z4 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c4^^^g1 J i=0
        . exact qae (qae k)
        . by_cases f:c4^^^g1 J i=c4
          . exact qae (qad (qae f))
          . exact qad (qad ⟨rfl,g1 J i,l,Finset.mem_filter.mpr ⟨qaC _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp [n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K2 (gs:List Gate) (J:List (List Bool)):List (List Bool):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma Yb (gs:List Gate) :
  ∀ J,K2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [K2]
 | cons g gs ih=>intro J;show K2 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
lemma Yc (gs:List Gate) (hg:∀ g ∈ gs,Ac g) (n:g0≠0) (m:g0≠c4) : ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 -> (∀ i,j3 c4 av (g1 J i))->∀ o,g1 (K2 gs J) o=g0 -> j8 (e6 c4) (f6 c4) g0 gs.length (w6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Xy hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:w6 gs<=w6 (g::gs):=by
   unfold w6;rw [List.filter_cons];split_ifs <;> simp
  rw [qam];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j3 c4 av (g1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [Aa hl g hi];exact e i
    exact qae (D5 (ih (fun g hg'=>hg g (qay _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j3 c4 (insert z av) (g1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact qad (qad (qao _ _))
     . rw [Aa hl g hi];rcases e i with h0 | h1 | hm
       . exact qae h0
       . exact qad (qae h1)
       . exact qad (qad (qan hm))
    exact qad (qae ⟨a,ha,b,hb,p,z,hz,
     D5 (ih (fun g hg'=>hg g (qay _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j3 c4 (insert z av) (g1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact qad (qad (qao _ _))
     . rw [Aa hl g hi];rcases e i with h0 | h1 | hm
       . exact qae h0
       . exact qad (qae h1)
       . exact qad (qad (qan hm))
    have hnc_succ:w6 (g::gs)=w6 gs+1:=by
     unfold w6;rw [List.filter_cons,ite_eq_left (by simp [Ez,k])];simp
    have j:w6 (g::gs) - 1=w6 gs:=by omega
    exact qad (qad ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (qay _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Zs:z7.length=i3:=by decide +kernel
lemma Ey:∀ w ∈ z7,w.length=12:=by decide +kernel
lemma I7:g0≠0/\g0≠c4/\g0&&&c4=g0:=by decide +kernel
lemma Yt:(qaK 12).all (fun i => let x:=g1 z7 i
 beq x 0||beq x c4||(a4.map (fun u=>land u c4)).contains x)=true:=by decide +kernel
lemma Ys:x5 (Ew.map (fun p=>(4434302556:ℕ).testBit (6*p.1.val+p.2.val)))=g0:=by decide +kernel
def Q4 (i j w:Nat):Nat:=O9 (Nat.pow 2 i) fun pi=>O9 (Nat.pow 2 j) fun pj=>qaa (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma qo (i j w:Nat):Q4 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold Q4;rw [C1,C1,R9,R9];cases w.testBit i <;> cases w.testBit j <;> rfl
lemma Wi (i j w k:Nat) : (Q4 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [qo]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [ite_eq_left h] using h
   . simp only [ite_eq_right h,au,ak,Nat.testBit_two_pow_self,ag]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [ite_eq_left h] using h.symm
   . simp only [ite_eq_right h,au,ak,
      Nat.testBit_two_pow_self,qbn]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def l6:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Q4 i j (l6 xs w)
def Y3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Y3 xs)
lemma I5 (xs:List (Nat×Nat)) (w k:Nat) : (l6 xs w).testBit k=w.testBit (Y3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Wi i j _ k).trans (ih _)
lemma Wg (xs:List (Nat×Nat)):Function.Injective (l6 xs):=by
 intro x y eq;apply aq;intro k;obtain ⟨j,rfl⟩:=(Y3 xs).surjective k;simpa only [I5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Wf (xs:List (Nat×Nat)) (a b:Nat) : l6 xs (a&&&b)=l6 xs a&&&l6 xs b:=by
 apply aq;intro j;simp only [I5,aj]
lemma Wo (xs:List (Nat×Nat)) (a b:Nat) : l6 xs (a|||b)=l6 xs a|||l6 xs b:=by
 apply aq;intro j;simp only [I5,ak]
lemma Wh (xs:List (Nat×Nat)) (a b:Nat) : l6 xs (a^^^b)=l6 xs a^^^l6 xs b:=by
 apply aq;intro j;simp only [I5,au]
lemma Vz (xs:List (Nat×Nat)):l6 xs 0=0:=by
 apply aq;intro j;simp [I5]
lemma Vj (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) : j8 (e6 m) (f6 m) g k nu s -> j8 (e6 (l6 xs m)) (f6 (l6 xs m)) (l6 xs g) k nu (s.image (l6 xs)):=by
 let f:=l6 xs
 have fi:Function.Injective f:=Wg xs;have z0:f 0=0:=Vz xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact qaR f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact qae (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine qad (qae ⟨f a,qaR f ha,f b,qaR f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (qae (Wf xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (qad (Finset.mem_singleton.mpr (Wo xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine qad (qad ⟨j,f a,qaR f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Wh xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def k3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j8 (e6 M) (f6 M) (g0&&&M) k 1 (k3 M A)
def B8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::B8 xs (am/2) else B8 xs (am/2)
def B (am:ℕ):List ℕ:=B8 a4 am
lemma Wb {M k:ℕ} (h:d5 M k):U M a4 k:=h
lemma Dw {M k:ℕ} (h:U M a4 k):d5 M k:=h
lemma Yf {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):k3 M A ⊆ k3 M A':=by
 intro x hx;simp only [k3,aF,aw,qbc] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Dg {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A') (h':U M A' k):U M A k :=
 fun hb=>h' (F8 hb (Yf h))
lemma Vr {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k :=
 Dg (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
lemma Q3 (L:List ℕ):∀ (am a:ℕ),a ∈ B8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [B8] at ha
 | cons x xs ih =>
  intro am a ha;simp only [B8] at ha
  split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (qae rfl)
    . exact mem_cons.mpr (qad (ih _ _ h'))
  . exact mem_cons.mpr (qad (ih _ _ ha))
lemma Uz (am:ℕ) {M k:ℕ} (h:d5 M k):U M (B am) k :=
 Dg (fun a ha=>Q3 a4 am a ha) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ k3 M A->(∀ r ∈ req,r&&&M ∈ S)->¬ m1 (e6 M) (f6 M) (g0&&&M) 1 0 zs S
lemma W2 {M K:ℕ} {A:List ℕ} (h:X M A K []) : U M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Wn hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
lemma Wx (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [k3,aF,aw,qbc] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [qac,beq_iff_eq,ap] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K3 (M:ℕ) (req:List ℕ) (l:List J):Bool:=req.all (fun r=>(l.map J.tt).contains (land r M))
def j5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r9 M target (qaK i3)
 let e:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u3 e []).map (H8 pairs lanes)
def y8 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r9 M target (qaK i3)
 beq (land M c4) M &&
 beq target (land g0 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f3 lanes.length) &&
 beq i (k0 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g0 p.1) 0&&!beq (land g0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (G5 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d8 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r9 M target (qaK i3)
 beq (land M c4) M &&
 beq target (land g0 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f3 lanes.length) &&
 beq h (k0 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g0 p.1) 0&&!beq (land g0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i8 (M target e m60:ℕ):Bool :=
 let pairs:=r9 M target (qaK i3)
 beq (land M c4) M &&
 beq target (land g0 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1)
def a9 (M e f K:ℕ) (lanes:List (ℕ×ℕ)):Bool := beq e (f3 lanes.length) && beq f (k0 K lanes) && ble K 15 && lanes.all (fun p=>beq (land p.1 M) p.1 && !beq (land g0 p.1) 0&&!beq (land g0 p.1) p.1 && ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} (hb:i8 M target e m60=true) (hl:a9 M f h K lanes=true) : d8 M target e m60 f h K lanes=true:=by
 unfold d8;unfold i8 at hb;unfold a9 at hl;simp only [qai] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Wt (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J) (A:List ℕ) : y8 M target f m60 h i K lanes e A = (d8 M target f m60 h i K lanes && decide (e.map J.tt).Nodup && e.all (G5 M (r9 M target (qaK i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ei:∀ (xs acc:List ℕ) (y:ℕ),y ∈ u3 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [u3]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [u3,ite_eq_left hc,ih,qaU];constructor
    . rintro (h | h)
      . exact qae (qad h)
      . exact qad h
    . rintro ((rfl | h) | h)
      . exact qad hx
      . exact qae h
      . exact qad h
  . rw [u3,ite_eq_right hc,ih,qaU,qaU]
    tauto
lemma Wu:∀ (xs acc:List ℕ),acc.Nodup->(u3 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [u3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [u3,ite_eq_left hc];exact ih acc h
  . rw [u3,ite_eq_right hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
lemma Zv (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(H8 pairs lanes w).tt=w:=rfl
lemma Xz (pairs lanes:List (ℕ×ℕ)) : ∀ L:List ℕ,(L.map (H8 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [qaq,ih,Zv]
lemma Ep (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) : (j5 M target lanes A).map J.tt =
   u3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xz _ _ _
lemma Xx {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y) (h0:beq y 0=false) (h1:beq y M=false) : G5 M pairs lanes (H8 pairs lanes y)=true:=by
 unfold G5 H8;simp only [hy,h0,h1,ad,Nat.beq_refl,ai]
lemma Em {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J} (hw:w ∈ j5 M target lanes A) : ∃ x ∈ A,w=H8 (r9 M target (qaK i3)) lanes (land x M) /\ beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [j5,qbc] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ei _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,qaF,qbc,qai,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Y1 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (h:d8 M target e m60 f i K lanes=true) : y8 M target e m60 f i K lanes (j5 M target lanes A) A=true:=by
 rw [Wt,h,ae];simp only [qai,decide_eq_true_eq,qaE];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ep];exact Wu _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Em hw;exact Xx (by rw [i1,i1,al,qat]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j5 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ep]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [ah];apply List.contains_iff_mem.mpr;apply (Ei _ _ _).mpr;left;simp only [qaF,qbc,qai,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Em hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) : ∀ x ∈ a::l,P x:=Yg ha hl
lemma Wa {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
lemma Ut {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K) : X M A K req:=by
 intro zs S f hS _ e;exact h (F8 (Q5 (De (m8 e)) f (le_refl 1)) hS)
lemma Eh {M target xa m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J} {A req:List ℕ} (zp:y8 M target xa m60 j k K lanes v A=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>K3 M req l&&x9 m60 j k K l),
   ∀ zs:List ℕ,zs.length<=K->¬ m1 (e6 M) (f6 M) target 1 0 zs (l.map J.tt).toFinset) :
  X M A K req:=by
 unfold y8 at zp
 simp only [qai,Bool.not_eq_true',beq_eq,ble_eq,i1,q7,
  decide_eq_true_eq,qaE,qac,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xe⟩,xd⟩,hngoal⟩,x2⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xy:target≠0:=fun he=>by simp [he] at xe
 have xx:target≠M:=fun he=>by simp [he] at xd
 let pairs:=r9 M target (qaK i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Y6 M target (qaK i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xm⟩,xl⟩,xg⟩,_⟩:=zg p hp
  have z0:target&&&p.1=g0&&&p.1:=by
   rw [i,al,an M p.1,ze]
  refine ⟨ze,?_,?_,xg,?_⟩
  . rw [z0];intro he;simp [he] at xm
  . rw [z0];intro he;simp [he] at xl
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xn x1;rw [<- i] at x1
 let l:=v.filter (fun w=>decide (w.tt ∈ S))
 have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xf:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xf
 have f:∀ w ∈ l,e1 M pairs lanes w:=fun w hw =>
  Q8 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,aw,qbc,qaF,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xk;have zj:=zy xk;simp only [k3,aF,aw,qbc] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xt,xs⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,xb,zk⟩:=mem_map.mp m;exact ⟨w,⟨xb,zk.symm ▸ xk⟩,zk⟩
 have hpor':m1 (e6 M) (f6 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ x1;have htr':=m8 hpor'
 have zq:l.length<=K+1:=by
  have:=n3 htr';rw [bf z1,qal] at this;omega
 have xj:=P9 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=J8 f (by omega)
 have z2:=k8 lanes.length (k0 K lanes) (f0 l) xj.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have:=t _ m;rw [xj.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p9 (fun M'=>k3 M' A) lanes K 1 (k - f0 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have ye:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xj.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xc⟩:=mem_map.mp (zc w zl)
  have xu:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xc,al,an M _,ye.1]
  rw [xu]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact qae h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact qad (qae h1)
    . exact qad (qad (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xi:(k - f0 l)&&&j=j:=by
  rw [zw];exact F7 (avM_fn:=fun M'=>k3 M' A) z z1 f zv htr' o
 have yd:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=F6 s f htr';rw [hl,B6] at h1
    have zt:0 < pairs.length:=by
     have xp:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xy;apply aq;intro b;rw [qaM]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xh:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,xh,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,B3] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     have xq:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xx;apply aq;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xw:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xw,y]
        . have xh:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,xh,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,B3] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     obtain ⟨p,xg,yb,ya⟩:=xp;obtain ⟨q,y2,y1,xz⟩:=xq
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,X5,J6,qbf,qbc,qaF,List.mem_range,
       qai,Bool.not_eq_true']
      exact ⟨p,⟨xg,yb,ya⟩,q,⟨y2,y1,xz⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yc:x9 m60 j k K l=true:=by
  unfold x9;simp only [yd,ad,ae,qai,ble_eq,beq_eq,i1];refine ⟨⟨⟨zq,xi⟩,?_⟩,?_⟩
  . rw [x2]
    cases xr:beq l.length (K+1)
    . simp only [ad];exact F6 s f htr'
    . simp only [ac];exact D4 s z1 f htr' o (beq_eq.mp xr)
  . split_ifs with h
    . rw [x2];exact W8 s z1 f htr' o h
    . rfl
 have zr:K3 M req l=true:=by
  simp only [K3,qaE,i1,ap];intro r hr;have xo:=xn r hr;rw [<- zo] at xo;exact List.mem_toFinset.mp xo
 have zn:l ∈ v.sublists.filter (fun l=>K3 M req l&&x9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yc]⟩
 exact zz l zn zs o hpor'
lemma Vk {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J} {A:List ℕ} (zp:y8 M target zc m60 m j K lanes e A=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (zr:x9 m60 m j K e=true -> !j6 M target zc m60 m K true 0 (sub j (f0 e)) e=true) : X M A K A:=by
 unfold y8 at zp
 simp only [qai,Bool.not_eq_true',beq_eq,ble_eq,i1,q7,
  decide_eq_true_eq,qaE,qac,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,x1⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have xj:target≠0:=fun he=>by simp [he] at x1
 have xi:target≠M:=fun he=>by simp [he] at zz
 let pairs:=r9 M target (qaK i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Y6 M target (qaK i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,xh⟩,xg⟩,x2⟩,_⟩:=zj p hp
  have z2:target&&&p.1=g0&&&p.1:=by
   rw [r,al,an M p.1,zf]
  refine ⟨zf,?_,?_,x2,?_⟩
  . rw [z2];intro he;simp [he] at xh
  . rw [z2];intro he;simp [he] at xg
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw xl zx;rw [<- r] at zx
 let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have xc:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw);have xk:=xl u z;rw [zd] at xk;exact decide_eq_true xk
 have k:∀ w ∈ e,e1 M pairs lanes w:=fun w hw=>Q8 (zk w hw)
 have xb:(e.map J.tt).toFinset=S:=by
  rw [<- xc];ext x;simp only [l,aw,qbc,qaF,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xs⟩,rfl⟩;exact xs
  . intro xf;have zl:=zw xf;simp only [k3,aF,aw,qbc] at zl;rcases zl with ⟨⟨u,z,rfl⟩,xq,xp⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 xq
    . exact absurd h1 xp
    . obtain ⟨w,zy,zm⟩:=mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ xf⟩,zm⟩
 have hpor':m1 (e6 M) (f6 M) target 1 0 zs (e.map J.tt).toFinset:=xb ▸ zx;have htr':=m8 hpor'
 have zq:e.length<=K+1:=by
  have:=n3 htr';rw [bf f,qal] at this;omega
 have xe:=P9 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=J8 k (by omega)
 have za:=k8 lanes.length (k0 K lanes) (f0 e) xe.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact qaj i
  have:=y _ t;rw [xe.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p9 (fun M'=>k3 M' A) lanes K 1 (j - f0 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact qaj i
  have y2:=s _ t;have hlb:=y _ t;rw [za.2 idx i,xe.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw)
  have xr:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,al,an M _,y2.1]
  rw [xr]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact qae h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact qad (qae h1)
    . exact qad (qad (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have xd:(j - f0 e)&&&m=m:=by
  rw [zh];exact F7 (avM_fn:=fun M'=>k3 M' A) s f k zg htr' v
 have y1:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=F6 o k htr';rw [hl,B6] at h1
    have zt:0 < pairs.length:=by
     have xm:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xj;apply aq;intro b;rw [qaM]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have xa:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,xa,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,B3] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     have xn:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply xi;apply aq;intro b
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . have xt:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [xt,z1]
        . have xa:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,xa,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,B3] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     obtain ⟨p,x2,xy,xx⟩:=xm;obtain ⟨q,xw,xv,xu⟩:=xn
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,X5,J6,qbf,qbc,qaF,List.mem_range,
       qai,Bool.not_eq_true']
      exact ⟨p,⟨x2,xy,xx⟩,q,⟨xw,xv,xu⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xz:x9 m60 m j K e=true:=by
  unfold x9;simp only [y1,ad,ae,qai,ble_eq,beq_eq,i1];refine ⟨⟨⟨zq,xd⟩,?_⟩,?_⟩
  . rw [zo]
    cases xo:beq e.length (K+1)
    . simp only [ad];exact F6 o k htr'
    . simp only [ac];exact D4 o f k htr' v (beq_eq.mp xo)
  . split_ifs with h
    . rw [zo];exact W8 o f k htr' v h
    . rfl
 have h1:=Dz (avM_fn:=fun M'=>k3 M' A) xj xi o s K true 0
  (j - f0 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xz;change !j6 M target zc m60 m K true 0 (j - f0 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma x6 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (j:d8 M target e m60 f h K lanes=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (i:([⟨0,sub h (f0 (j5 M target lanes A)),j5 M target lanes A⟩]:List g2).all
   (fun s=>!j6 M target e m60 f K true s.ls s.pz s.ws)=true) :
  X M A K A :=
 Vk (Y1 j) hL (fun _=>by simpa using i)
lemma Vn {K m:ℕ}
  (e:a4.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (h:X c4 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ m1 (e6 c4) (f6 c4) g0 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=List.all_eq_true.mp e x (Q3 a4 m x hx);simpa [qai,i1,and_assoc] using hp
 have ht:g0&&&c4=g0:=I7.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
lemma b3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Vr h h'
lemma V (am:ℕ) {M k:ℕ} (h:d5 M k):U M (B am) k:=Uz am h
lemma b7 {M k:ℕ} (h:d5 M k):U M a4 k:=h
lemma d6 {M k:ℕ} (h:U M a4 k):d5 M k:=h
lemma c7 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=Wx w hA h1 h2
lemma c6 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req:=Wa e h
lemma n2 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K):X M A K req:=Ut req h
lemma i9 {M K:ℕ} {A:List ℕ} (h:X M A K []):U M A K:=W2 h
lemma N {a b:Bool} (h:(a&&b)=true):a=true:=(qai a b ▸ h).1
lemma O {a b:Bool} (h:(a&&b)=true):b=true:=(qai a b ▸ h).2
lemma I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
lemma H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
lemma G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
lemma F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def R5 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dc {M:ℕ} {A:List ℕ} {x:ℕ} : x ∈ R5 M A<->x ∈ k3 M A:=by
 simp only [R5,k3,qaF,qbc,aF,aw,
  qai,Bool.not_eq_true',i1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Z (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def Y (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (l6 xs M) M'&&beq (l6 xs (land g0 M)) (land g0 M')&&(R5 M A).all (fun x=>(R5 M' A').contains (l6 xs x))
lemma a3 {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ} (e:Y xs M M' A A'=true) (h:U M' A' k):U M A k:=by
 unfold Y at e;simp only [qai,beq_eq,i1,qaE,ap] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Vj xs M (g0&&&M) k 1 (k3 M A) hb;rw [hM,hT] at hb';apply h;apply F8 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Dc.mp (f x (Dc.mpr hx))
lemma X9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(B8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold B8
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (Q3 xs (m/2) x f),X9 xs (m/2) e.2⟩
  . exact X9 xs (m/2) e.2
def g9 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub c4) M_sub&&!beq (land g0 M_sub) 0&&!beq (land g0 M_sub) M_sub&&ble K ((A.filter (fun u=>f4 M_sub u)).length+K_sub)
lemma h9 {M_sub K_sub K m:ℕ}
  (r:a4.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (za:a4.Nodup)
  (e:g9 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  X c4 (B m) K (B m):=by
 unfold g9 at e;simp only [qai,Bool.not_eq_true',beq_eq,ble_eq,i1] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:g0&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:g0&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:g0&&&c4=g0:=I7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=List.all_eq_true.mp r x (Q3 a4 m x hx);simpa [qai,i1,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [k3,aF,aw,qbc] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m8 n
 have j:∀ t ∈ (B m).toFinset,j3 M_sub (k3 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact qae h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact qad (qae h1)
    . exact qad (qad (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Dd l z2 z1 zs 1 (B m).toFinset (k3 M_sub (B m)) z0 j;have s:(B m).Nodup:=X9 a4 m za
 have i:((B m).toFinset.filter (fun w=>f4 M_sub w=true)) =
   ((B m).filter (fun w=>f4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f4 M_sub w=true)).card =
   ((B m).filter (fun w=>f4 M_sub w)).length:=by
  rw [i,bf (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (Q5 zb f (le_refl 1))
def F9 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List g2
 | [],_,len,pz,cut1,acc =>
   qaa (motive:=fun _=>List g2) []
    (let l:=acc.reverse
     qaa (motive:=fun _=>List g2) [] [⟨0,pz,l⟩]
      (qaa
       (qaa true (q0 m60 l) (beq len K))
       (beq (d4 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   qaz (motive:=fun _=>List g2) []
    (fun suf sufsTl _ =>
     let om :=
      qaa (motive:=fun _=>List g2)
       (qaa (motive:=fun _=>List g2) []
        (F9 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      qaa (motive:=fun _=>List g2) []
       (O9 (sub pz w.c) fun pz' =>
        qaa (motive:=fun _=>List g2) []
         (O9 (lor cut1 w.s1) fun cut1' =>
          qaa (motive:=fun _=>List g2) []
           (F9 m60 e K req M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r6 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List g2:=F9 m60 f K req M e (G7 true e) 0 h 0 []
lemma Xv (l1 l2:List J):f0 (l1++l2)=f0 l1+f0 l2:=by
 induction l1 with
 | nil=>simp [f0]
 | cons w ws ih=>change w.c+f0 (ws++l2)=(w.c+f0 ws)+f0 l2;omega
lemma Yd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e1 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,r4,r3];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma W4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool} {ws:List J} (e:∀ w ∈ ws,e1 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) : (d4 d ws).testBit r=false:=by
 rw [l3];simp only [qbe];intro w hw;have h1:=Yd (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,aj,h1,ao];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Df {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (f:∀ w ∈ ws,e1 M pairs lanes w) (h:d4 false ws=2^pairs.length - 1) : d4 true ws=2^pairs.length - 1:=by
 apply aq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l3,bj] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l3,bj];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,aj,qai] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [W4 f r i,ar];simp [hr]
lemma Da {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {l1 l2 ws:List J} (i:l2.Sublist ws) (h:∀ w ∈ l1,e1 M pairs lanes w) (f:∀ w ∈ ws,e1 M pairs lanes w) (e:d4 true (l1++l2)=2^pairs.length - 1) : lor (d4 true l1) (d4 true ws)=2^pairs.length - 1:=by
 apply aq;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw [ak]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,B2,ak,qac] at hf;rcases hf with h1 | h2
   . rw [h1,ag]
   . rw [l3,bj] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw [l3,bj];exact ⟨w,i.subset hw,l⟩
     rw [k,qbn]
 . have j:pairs.length<=r:=by omega
   rw [W4 h r j,W4 f r j,ar];simp [hr]
lemma Vw {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hK15:K<=15) (h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) {p q:List J} (l:∀ w ∈ p,e1 M pairs lanes w) (n:∀ w ∈ q,e1 M pairs lanes w) (s:(p++q).length<=K+1) (hg:(k0 K lanes - f0 (p++q))&&&f3 lanes.length=f3 lanes.length) : (k0 K lanes - f0 p)&&&f3 lanes.length=f3 lanes.length:=by
 have t:=P9 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,e1 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=J8 m (by omega);have j:=J8 l (by simp at s;omega)
 have i:=k8 lanes.length (k0 K lanes) (f0 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k8 lanes.length (k0 K lanes) (f0 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [t7 lanes.length _ i.1] at hg;rw [t7 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g6 p idx<=g6 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g6]
  | cons w ws ih=>simp only [qaY,g6];exact Nat.add_le_add_left ih _
 omega
lemma Db {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ} (zt:K<=15) (zi:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) : ∀ (ws acc l2:List J), l2.Sublist ws -> ((acc.reverse++ws).map J.tt).Nodup -> (∀ w ∈ acc.reverse++ws,e1 M pairs lanes w) -> K3 M req (acc.reverse++l2)=true -> x9 (2^pairs.length - 1) (f3 lanes.length) (k0 K lanes) K (acc.reverse++l2)=true -> (⟨0,k0 K lanes - f0 (acc.reverse++l2),acc.reverse++l2⟩:g2) ∈ F9 (2^pairs.length - 1) (f3 lanes.length) K req M ws (G7 true ws) acc.length (k0 K lanes - f0 acc.reverse) (d4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold x9 at q;simp only [qai,Bool.not_eq_true',ble_eq,beq_eq,i1] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:d4 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Df o hnc
  unfold F9
  have zh:(!acc.isEmpty&&beq (d4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:qaa
    (qaa true (q0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (d4 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e2]
     cases h2:acc.length.beq K
     . rfl
     . simp only [↓reduceIte];have zs:acc.length=K:=beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [];simp [h1] at hnc;exact beq_eq.mpr hnc
  rw [zh]
  change (⟨0,k0 K lanes - f0 acc.reverse,acc.reverse⟩:g2) ∈
   qaa (motive:=fun _=>List g2) [] [⟨0,k0 K lanes - f0 acc.reverse,acc.reverse⟩]
    (qaa
     (qaa true (q0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (d4 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,e1 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:e1 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,e1 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (qay _ hx))
  have zl:∀ x ∈ acc.reverse++l2,e1 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x9 at i;simp only [qai,Bool.not_eq_true',ble_eq,beq_eq,i1] at i
  have l:d4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Df zl hnc
  rw [Xt true (w::ws)];unfold F9;simp only [qaO]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [ap] at f;have zb:land r M=w.tt:=beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [qaq,List.nodup_cons] at zj;rw [List.map_append,qaO] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true acc.reverse) (d4 true ws)=2^pairs.length - 1 :=
    Da hsub' h j l
   simp only [v,k,Nat.beq_refl]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,e1 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ acc.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only [length_append,List.length_reverse,qam] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:f0 (w::acc).reverse=f0 acc.reverse+w.c:=by
    rw [ay,Xv];change f0 acc.reverse+(w.c+0)=_;omega
   have ze:sub (k0 K lanes - f0 acc.reverse) w.c =
     k0 K lanes - f0 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,e1 M pairs lanes x:=fun x hx=>by
    rw [ay,qaO,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',e1 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k0 K lanes - f0 (w::acc).reverse)&&&f3 lanes.length =
     f3 lanes.length:=by
    apply Vw zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (d4 true acc.reverse) w.s1=d4 true (w::acc).reverse:=by
    rw [ay,B2];change (d4 true acc.reverse)|||w.s1=(d4 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::acc).reverse) (d4 true ws)=2^pairs.length - 1:=by
    apply Da hsub' m j;rw [n];exact l
   simp only [s,e2,↓reduceIte,C1,ze,i1,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [ay,ax] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,e1 M pairs lanes x:=by
    simpa [ay,ax] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
lemma Wp {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J} {A req:List ℕ} (za:y8 M target z m60 j f K lanes k A=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (zn:(r6 m60 j f K req M k).all
   (fun s=>!j6 M target z m60 j K true s.ls s.pz s.ws)=true) :
  X M A K req:=by
 have zv:=za;unfold y8 at za
 simp only [qai,Bool.not_eq_true',beq_eq,ble_eq,i1,q7,
  decide_eq_true_eq,qaE,qac,ap] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xa:target≠0:=fun he=>by simp [he] at zt
 have x2:target≠M:=fun he=>by simp [he] at zr
 let pairs:=r9 M target (qaK i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Y6 M target (qaK i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j8 (e6 p.1) (f6 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xb⟩,_⟩:=t p hp
  have o:target&&&p.1=g0&&&p.1:=by
   rw [zq,al,an M p.1,z1]
  refine ⟨z1,?_,?_,xb,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,e1 M pairs lanes w:=fun w hw=>Q8 (zb w hw);apply Eh zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=qai _ _ ▸ zh
 have zc:(⟨0,f - f0 l,l⟩:g2) ∈ r6 m60 j f K req M k:=by
  unfold r6;rw [zf,q,r]
  have h1:=Db zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [f0,d4] using h1
 have zd:∀ w ∈ l,e1 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n3 htr';rw [bf zg,qal] at this;omega
 have zw:=P9 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=J8 zd (by omega)
 have x:=k8 lanes.length (k0 K lanes) (f0 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p9 (fun M'=>k3 M' A) lanes K 1 (f - f0 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact qaj e
  have xc:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=mem_map.mp (z0 w (i.subset hw))
  have x1:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,al,an M _,xc.1]
  rw [x1]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact qae h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact qad (qae h1)
    . exact qad (qad (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Dz (avM_fn:=fun M'=>k3 M' A) xa x2 zk n K true 0
  (f - f0 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - f0 l,l⟩ zc;change !j6 M target z m60 j K true 0 (f - f0 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma c0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} (j:d8 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (i:(r6 m60 e h K req M (j5 M target lanes A)).all
   (fun s=>!j6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  X M A K req :=
 Wp (Y1 j) hL i
lemma d7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (j:d8 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (i:(r6 m60 e h K [] M (j5 M target lanes A)).all
   (fun s=>!j6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  U M A K :=
 W2 (c0 j hL i)
lemma t8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (j:d8 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,d5 p.1 (p.2 - 1)) (i:(r6 m60 e h K [] M (j5 M target lanes a4)).all
   (fun s=>!j6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  d5 M K :=
 Dw (d7 j (fun p hp=>Wb (hL p hp)) i)
lemma Uy {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J} (hI:f=j5 M target lanes A) (k:d8 M target e m60 h i K lanes=true) (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) (j:([⟨0,sub i (f0 f),f⟩]:List g2).all
   (fun s=>!j6 M target e m60 h K true s.ls s.pz s.ws)=true) :
  X M A K A:=by
 subst hI;exact x6 k hL j
abbrev t0 (cell target ngoal m60 guard k:ℕ) (s:g2):Bool := !j6 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Ab (cell target ngoal m60 guard k:ℕ) (q:Bool×g2):Bool := !j6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool := (r6 M60 GD BI K req M (j5 M T L A)).all (t0 M T NG M60 GD K)
lemma Xq {K m60 v:ℕ} {o:List ℕ} (za:d8 c4 g0 v m60 0 0 K []=true)
  (y:a4.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (z2:(r6 m60 0 0 K [] c4 (j5 c4 g0 [] a4)).all
   (fun s=>o.any (fun m=>s.ws.map J.tt==B m))=true)
  (z1:∀ m ∈ o,X c4 (B m) K (B m)) :
  d5 c4 K:=by
 have f:=Y1 (A:=a4) za;have z0:=f;unfold y8 at f
 simp only [qai,Bool.not_eq_true',beq_eq,ble_eq,i1,q7,
  decide_eq_true_eq,qaE,qac,ap] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,u⟩,hguard⟩,hbinit⟩,zb⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=r9 c4 g0 (qaK i3)
 have p:∀ w ∈ j5 c4 g0 [] a4,e1 c4 pairs [] w :=
  fun w hw=>Q8 (j w hw)
 apply Dw;apply W2;apply Eh z0 a5;intro l hl zs hz hp;obtain ⟨i,q⟩:=List.mem_filter.mp hl;have t:l.Sublist (j5 c4 g0 [] a4):=List.mem_sublists.mp i;obtain ⟨r,z⟩:=qai _ _ ▸ q
 have n:(⟨0,0 - f0 l,l⟩:g2) ∈
   r6 m60 0 0 K [] c4 (j5 c4 g0 [] a4):=by
  unfold r6
  have h1:=Db (lanes:=[]) zb (fun _ h=>by cases h)
   (j5 c4 g0 [] a4) [] l t
   (by simpa using k) (by simpa using p)
   (by simpa using r) (by simpa [u,f3,k0] using z)
  rw [u];simpa [f0,d4,f3,k0] using h1
 have h:=List.all_eq_true.mp z2 ⟨0,0 - f0 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Vn y (z1 m hm) zs hz hp
abbrev bl (x:ℕ):=Y (Z x)
abbrev bn:=17452565520
abbrev bo:=8726282760
abbrev bp:=34905131040
abbrev bq:=16515072
abbrev br:=1090785345
abbrev bs:=4363141380
abbrev bt:=2181570690
abbrev bu:=67645734912
abbrev bv:=0xfffffffffffffffffffffffff
abbrev bw:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bx:=0x60130248318478570740858988b68d50f8116d38577dd
abbrev bz:=0x7fffffffffffffff
abbrev bL:=1056964608
abbrev bR:=258048
abbrev ca:=0xffffffffffffffffffffffffffffffffff
abbrev cb:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cc:=528349151
abbrev cd:=0x20820820
abbrev ce:=67628687422
abbrev cf:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cg:=16244605
abbrev ch:=0xffffffffffffffffffffffff
abbrev ci:=0x5403c16c224484558640770888b4cc64e7d161479781d
abbrev cj:=59070447095
abbrev cl:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cm:=0xffffffffffffffff
abbrev cn:=971480697
abbrev co:=0x5405014c24835845c52462076cc68d64e60f71075185e81f
abbrev cp:=0x7ffffffff
abbrev cq:=15179385
abbrev cr:=0xfffffffffffffff
abbrev cs:=0x7ffffffffffffffffffffff
abbrev ct:=11451115
abbrev cu:=0x820820820
abbrev cv:=0x7ffffffffffffffffffffffff
abbrev cw:=50478382016
abbrev cx:=16110060495
abbrev cy:=0x20820820820
abbrev cz:=971477049
abbrev da:=49404373888
abbrev db:=31632654365
abbrev dc:=1073741823
abbrev dd:=31632774976
abbrev de:=0x820820820820820820820820820
abbrev df:=511182750
abbrev dg:=0x20820820820820820820820820
abbrev dh:=0x820820820820820820820820820820820
abbrev di:=0x820820820820820820820820820820820820820820820820820820820
abbrev dj:=988520506
abbrev dk:=0x820820
abbrev dl:=511305630
abbrev dm:=32723437470
abbrev dn:=31625172829
abbrev dp:=14176801613
abbrev dq:=0x30160248318478540770858988b60c38d68e50f7108115136d48576997dd81f
abbrev dr:=460175067
abbrev ds:=4434302556
abbrev dt:=494262109
abbrev du:=13312050
abbrev dv:=0xfffffffff
abbrev dw:=954433592
abbrev dx:=0x820820820820820820820820
abbrev dy:=32723435550
abbrev dz:=15175737
abbrev ea:=1835463
abbrev eb:=0x20820
abbrev ec:=255651855
abbrev ed:=0x20820820820820
abbrev ee:=7722845
abbrev ef:=13045809
abbrev eg:=12250030
abbrev eh:=419532825
abbrev ei:=494143325
abbrev ej:=3933135
abbrev ek:=63194652706
abbrev el:=956538489
abbrev em:=238551054
abbrev en:=14110773
abbrev eo:=3994575
abbrev ep:=4434034716
abbrev er:=939753528
abbrev es:=54093
abbrev et:=460175040
abbrev eu:=0x60130248318478570740858988b60c64d64e4cf7107d16d36d485769981d81f
abbrev ev:=3670926
abbrev ew:=2928651
abbrev ex:=0x3c03414423033844052462c82ca40e4505525d45d66d875a75c85e8e08e2
abbrev ey:=528222175
abbrev ez:=477103900
abbrev fa:=443025024
abbrev fb:=64285174179
abbrev fc:=153957
abbrev fd:=0x20820820820820820820820
abbrev fe:=11651361
abbrev ff:=460064475
abbrev fg:=426086425
abbrev fh:=425984025
abbrev fj:=389144963
abbrev fk:=139204188
abbrev fl:=3408717
abbrev fm:=57996435510
abbrev fo:=55848419380
abbrev fp:=10117158
abbrev fq:=0x48c4cd50e54f5905d1
abbrev fr:=1863687
abbrev fs:=7518028224
abbrev ft:=1022607420
abbrev fu:=14377014
abbrev fv:=2884299
abbrev fw:=54770362787
abbrev fx:=39728601408
abbrev fy:=30541873152
abbrev fz:=221511693
abbrev ga:=203889
abbrev gb:=170601
abbrev gc:=4593244
abbrev gf:=732871360
abbrev gg:=486541149
abbrev gh:=31632773120
abbrev gi:=13962052429
abbrev gj:=0x5405864cc5185de3c140739945f6c27087601091612e2
abbrev gk:=0x10328940f59571b8a1
abbrev gl:=4300084308
abbrev gm:=0xc22483ce5547987d985a81b89c8dd
abbrev gn:=0x1c06416424c37c43452867077c858988a40b88c60d70e48f7908915926d36d48568577d869981c81d81f8e2
abbrev gp:=0xfffff
abbrev gq:=0x20820820820820820
abbrev gr:=832669729
abbrev gu:=187245
abbrev gv:=14909496
abbrev gw:=138810968
abbrev gx:=0x820820820820
abbrev gy:=0x7fffffffffffff
abbrev gz:=33294125023
abbrev ia:=23628087318
abbrev ib:=0x8a69249659659659659628a38e3
abbrev ic:=971480640
abbrev ie:=520222687
abbrev ig:=443023386
abbrev ii:=218157069
abbrev ij:=220533
abbrev ik:=9318435
abbrev il:=6030807
abbrev im:=0x820820820820820
abbrev io:=87381
abbrev ip:=56922427445
abbrev iq:=55834787892
abbrev ir:=46182492544
abbrev it:=30541873180
abbrev iu:=30072112924
abbrev iv:=22554083349
abbrev iw:=15036056448
abbrev ix:=11274987
abbrev iy:=0x4c05415824835c45053463c740830944a38b7cc84d88e78f8d08116526d3714615756697
abbrev iz:=0x3c03413023834444056c664760868974a70b38c3ce6926536d461571675775c85e8608e2
abbrev ja:=0x29629c1921982d72dd1d31d921421a25525b
abbrev jb:=511182720
abbrev jc:=477102108
abbrev jd:=62415
abbrev je:=16510910
abbrev jf:=11184768
abbrev jg:=10586145
abbrev jh:=8255455
abbrev ji:=6817408
abbrev jj:=6125015
abbrev jk:=4295889472
abbrev jl:=738377772
abbrev jm:=46182349547
abbrev jn:=426088000
abbrev jo:=255591375
abbrev jp:=187433664
abbrev jq:=14176800768
abbrev jr:=139335260
abbrev js:=138937884
abbrev jt:=0xfffffffffffffffffffff
abbrev ju:=0x10604c0d209815e08170764d6d369975f40868e3d44605896cf5e17102e2751
abbrev jv:=37449
abbrev jw:=14646775
abbrev jx:=14380470
abbrev jy:=10652160
abbrev jz:=10383399
abbrev kc:=0xffffffffffff
abbrev kd:=0x8c57847c18428808038cb88a7c78087868494965547a286061c6da3103ce
abbrev ke:=0x3c03014423434043852462472c834c3cd5525535d46d86d975a85e85f8e0
abbrev kf:=0xc11031442472892ca48c54d50e58f5d04d15935d56d971b75c85f8a18e2
abbrev kg:=0x9e59a6a26968a27a279628a28a28e38e59659659a69a69a8a28a28a28
abbrev kh:=939757056
abbrev kk:=934406563
abbrev kl:=0x41001001001040040040040000040040000040041041041001041000
abbrev km:=0x40040040040000000040000040000000000000040040000001000040
abbrev kn:=0x40001000001001001000000000040001000040000000040001040041
abbrev ko:=0x40000000040041041040000040000001040000000000000041000001
abbrev kp:=0x40000000001040000040040000000000000040001041001001001000
abbrev kq:=8128479
abbrev kr:=6656025
abbrev ks:=4593240
abbrev kt:=0x1041041041041041001000000001000040001041000000040041041
abbrev ku:=0x1040041000040040000001000001040001001041041041040001040
abbrev kv:=0x1040040040001040000000000001000040001040000000040040041
abbrev kx:=65447116860
abbrev ky:=65447116800
abbrev kz:=57996214326
abbrev la:=51266911168
abbrev lc:=31625054045
abbrev ld:=24702092759
abbrev lf:=22554169365
abbrev lg:=22548665685
abbrev lh:=16361718720
abbrev li:=16110121920
abbrev lj:=15267266574
abbrev lk:=14180156237
abbrev ll:=10528931
abbrev lm:=0x820820820820820820
abbrev ln:=0x44b40a3473883063c946342235f3a031e3e145d41c35939a3183db
abbrev lp:=0x41040001000001001000000040041000040000041040001041041
abbrev lq:=922184
abbrev lr:=149796
abbrev lu:=0x1001001000000000000001000000001000000000041000040000
abbrev lv:=9320675
abbrev lw:=2884288
abbrev lx:=0x41000040000000001000000000001001001001001040001000
abbrev ly:=971476992
abbrev lz:=528349120
abbrev ma:=443129882
abbrev mb:=426086400
abbrev md:=216372
abbrev me:=15978300
abbrev mf:=14913024
abbrev mg:=13581504
abbrev mh:=11451072
abbrev mi:=10918505
abbrev mj:=1005567680
abbrev ml:=0x5c55845014c254048320724681f85e45d41c39935a3d831b
abbrev mm:=0x1411442c72ca48c5cd50e54f4d05915935d675975c8df8e2
abbrev mo:=0xc21034864c754858950a5cb3ce40f5945956da71b8608a1
abbrev mq:=9054336
abbrev mr:=6657625
abbrev ms:=64440487740
abbrev mt:=56908537205
abbrev mu:=55834791220
abbrev mv:=47244820524
abbrev mw:=46182349504
abbrev mx:=45108750720
abbrev my:=41886316992
abbrev mz:=41886314496
abbrev nd:=33814345695
abbrev nf:=32723437440
abbrev ng:=31146235741
abbrev nh:=30541874944
abbrev ni:=30534534912
abbrev nj:=30072111132
abbrev nl:=28360310810
abbrev nm:=27199127808
abbrev nn:=27199012865
abbrev np:=2359881
abbrev nq:=1573254
abbrev nr:=14180155392
abbrev nt:=13962052416
abbrev nv:=11814306179
abbrev nx:=0x84d6d10cc24e5508937171122947816051828d92da1e0
abbrev ny:=0x7008815822834056c68475483cb74c8cd5ce692813799
abbrev nz:=0x68d81108c21050f6d38570d22566017851847dd1dc2e2
abbrev oa:=0x10608c0d205815e70768d6d375f4083d44605895e12e2
abbrev ob:=178923
abbrev oc:=0x1041000000001000001041000000000001040000001
abbrev od:=954437120
abbrev oe:=801045440
abbrev og:=494262080
abbrev oh:=453097152
abbrev oi:=419534425
abbrev oj:=187478016
abbrev ol:=15179328
abbrev oo:=14643255
abbrev oq:=13315200
abbrev os:=0xffffffffffffff
abbrev ot:=0x5c55845014c254048320724681f85e6996d838d3cc
abbrev ou:=0x3fffffffffffff
abbrev ov:=0x1801c12c224328420578c7cd8ce84f8908115d475a
abbrev ow:=0x4d09110c14e0100cf51759269d71882389e20b286
abbrev ox:=7866270
abbrev oy:=4433647168
abbrev oz:=4433641500
abbrev pa:=4295754316
abbrev pb:=4295623168
abbrev pc:=2929355
abbrev pd:=212211
abbrev pe:=183084
abbrev pf:=0xffffffff
abbrev pg:=66521915261
abbrev ph:=65446871100
abbrev pk:=32715573150
abbrev pl:=30534533148
abbrev pm:=28289532290
abbrev pn:=20805
abbrev po:=16361779200
abbrev pp:=16110060480
abbrev pt:=14176800781
abbrev pu:=13086228492
abbrev pv:=11983725
abbrev pw:=10915881
abbrev px:=10649640
abbrev py:=0xffffffffffffffffffffffffffffffffffff
abbrev ra:=0x7fffffffffffffffffffffffffffffffffff
abbrev rb:=0x6006416826c3704745
abbrev rc:=0x3ce5540c26da860248
abbrev rd:=0x1801c12022432842c5
abbrev re:=9052194
abbrev rf:=849453090
abbrev rg:=832667681
abbrev rh:=822287473
abbrev ri:=7604061
abbrev rj:=732868608
abbrev rk:=5858710
abbrev rl:=5591061
abbrev rm:=5505045
abbrev rn:=372244866
abbrev ro:=3670912
abbrev rp:=1597446
abbrev rq:=139204184
abbrev rr:=139204160
abbrev rt:=139067416
abbrev ru:=138809368
abbrev rv:=119275975
abbrev rx:=0xfffffffffffffffffffffffffffffffffff
abbrev ry:=0x9679a79a79e8a239249249668628a28e3
abbrev rz:=0x8a28a28e58e49659659659659659628a3
abbrev sc:=9814708224
abbrev sd:=4433905180
abbrev se:=7456512
abbrev sf:=7190235
abbrev sg:=3993615
abbrev sh:=15441978
abbrev si:=13844532
abbrev sj:=13581555
abbrev sk:=10385895
abbrev sl:=0x1412c748c5cd50e54f5904d17598df
abbrev sn:=0x1034864c750858954a5cb40f71b8a1
abbrev so:=0xc24864c754850958a5cb3ce6da860
abbrev sp:=988524160
abbrev sq:=822183969
abbrev sr:=698781696
abbrev ss:=503441310
abbrev su:=494260253
abbrev sv:=469878528
abbrev sw:=453097179
abbrev sx:=355467521
abbrev sy:=138675804
abbrev s2:=135008268
abbrev s3:=134354520
abbrev s4:=120643587
abbrev s5:=119275968
abbrev s6:=66588503936
abbrev s7:=64440483900
abbrev s8:=64440241980
abbrev s9:=51266718656
abbrev ta:=50478382063
abbrev tb:=46181427363
abbrev tc:=33806092255
abbrev td:=32220120960
abbrev te:=31625172800
abbrev tf:=31146235712
abbrev tg:=30534534940
abbrev th:=30072227584
abbrev ti:=29451204315
abbrev tj:=27195982081
abbrev tk:=22900987200
abbrev tm:=21815623680
abbrev tn:=21480080640
abbrev tp:=15270936590
abbrev tq:=15036055552
abbrev tr:=14176748352
abbrev ts:=0x8659249659659659659659628a3
abbrev tu:=0x864924922
abbrev tv:=0x8269249659659659659628a38e3
abbrev tw:=0x8259249659659659659659628a3
abbrev tx:=0x28a28a298e49649248e39a58a2
abbrev ty:=0x269249659659659659628a38e3
abbrev tz:=0x259249659659659659659628a3
abbrev ua:=0x228628a29249a5965965965965
abbrev ub:=0x218628a29249a5965965965965
abbrev uc:=6815770
abbrev ud:=3146115
abbrev ue:=0x3ffff
abbrev uf:=0x228a0
abbrev ug:=9747611905
abbrev uh:=4433379356
abbrev ui:=4429972032
abbrev uj:=4429190748
abbrev uk:=4429189708
abbrev ul:=4429186652
abbrev um:=11594146
abbrev uo:=11182080
abbrev uq:=10750569
abbrev ur:=0x8628a29249a5965965965965
abbrev ut:=0x8628629249a5965965965965
abbrev uu:=0x248608e3
abbrev uv:=0x28a298e59249249a38e28a5
abbrev uw:=0x28a28a259a49259e49278a3
abbrev ux:=0x288a49e79e48618e58e79a5
abbrev uy:=884064288
abbrev uz:=832669696
abbrev va:=815890464
abbrev vb:=805503024
abbrev vc:=783999022
abbrev vd:=715653120
abbrev ve:=688036416
abbrev vf:=58254
abbrev vg:=511180830
abbrev vh:=426088025
abbrev vi:=392000983
abbrev vj:=389022083
abbrev vk:=385999235
abbrev vl:=372367746
abbrev vm:=355582209
abbrev vn:=338690304
abbrev vo:=320970883
abbrev vp:=320970880
abbrev vq:=139200092
abbrev vr:=138810944
abbrev vs:=138679900
abbrev vt:=138543132
abbrev vu:=138543128
abbrev vv:=138413596
abbrev vw:=135139904
abbrev vx:=134223452
abbrev vy:=0xa279649249669e69278a3
abbrev vz:=0x820820820820820820820
abbrev wc:=9527330
abbrev wd:=5767190
abbrev we:=5059795
abbrev wf:=4849684
abbrev wg:=3203459
abbrev wh:=216320
abbrev wi:=[(pe,7),(jy,5),(px,5),(mq,5),(re,5),(fp,8)]
abbrev wj:=[(fl,6),(fs,6),(ej,9),(gi,8),(lw,5)]
abbrev wk:=B 4094
abbrev wl:=B 4091
abbrev wm:=B 4093
abbrev wn:=B 4079
abbrev wo:=B 4031
abbrev wp:=B 3967
abbrev wq:=B 4087
abbrev wr:=B 3071
abbrev wt:=B 3583
abbrev wu:=B 3839
abbrev wv:=B 4063
abbrev ww:=B 4030
abbrev wx:=B 3959
abbrev wy:=B 4023
abbrev wz:=B 2047
abbrev xd:=B 3965
abbrev xe:=B 3581
abbrev xf:=B 3575
abbrev xg:=B 3069
abbrev xh:=B 3963
abbrev xi:=B 4029
abbrev xj:=B 4015
abbrev xk:=B 3951
abbrev xl:=B 3966
abbrev xm:=B 3582
abbrev xn:=B 3070
abbrev xo:=B 3063
abbrev xp:=B 3055
abbrev xq:=B 3807
abbrev xr:=B 3835
abbrev xt:=B 3831
abbrev xu:=B 3823
abbrev xv:=B 3567
abbrev xw:=B 3838
abbrev xx:=B 3551
abbrev xy:=B 3837
abbrev xz:=B 2045
abbrev ya:=B 2039
abbrev yc:=B 3935
abbrev yd:=B 3579
abbrev ye:=B 3067
abbrev yf:=B 3039
abbrev yg:=B 3999
abbrev yh:=B 2031
abbrev yi:=B 4027
abbrev yj:=[63,4032,bR,bq]
abbrev yk:=[bo,bn]
abbrev yl:=[bR,bq,bL,bu,bt,bo,bn,bp]
abbrev ym:=[bs,bo,bn]
abbrev yn:=[4032,bR,bq,bL,br,bt,bs,bo,bn]
abbrev yo:=[4032,bR,bq]
abbrev yp:=[63,bR,bq,bu,br,bt,bs,bn,bp]
abbrev yq:=[63,bR,bq,bL,bu,bt,bo,bn,bp]
abbrev yr:=[bR,bq,bL,bu,bt,bo]
abbrev yu:=[63,4032,bq,bL,br,bo,bn,bp]
abbrev yv:=[4032,bR,bq,br,bt,bs,bo,bn]
abbrev yw:=[bt,bs,bo,bn]
abbrev yx:=[br,bt,bs,bo,bn]
abbrev yy:=[bR,bq,bu,br,bt,bs,bn,bp]
abbrev yz:=[63,4032,bR,bq,br,bo,bp]
abbrev zd:=[4032,bq,bL,br,bo,bn,bp]
abbrev ze:=[bt,bo,bn]
abbrev zf:=[br,bo,bp]
abbrev zg:=[bq,bu,br,bt,bs,bn,bp]
abbrev zh:=[bR,bq,br,bt,bs,bo,bn]
abbrev zi:=[bR,bq,bL,bu,bt,bo,bn]
abbrev zj:=[63,4032,bR,bq,bo,bp]
abbrev zk:=[4032,bL,br,bo,bn,bp]
abbrev zl:=[br,bo]
abbrev zm:=[bu,br,bt,bs,bn,bp]
abbrev zn:=[bq,br,bt,bs,bo,bn]
abbrev zo:=[bR,bq,bu,bs,bo,bp]
abbrev zp:=[br,bs,bo,bn]
abbrev zq:=[bR,bq,bu]
abbrev zr:=[63,4032,bR,bq,bo]
abbrev zt:=[4032,br,bo,bn,bp]
abbrev zu:=[bn,bp]
abbrev zv:=[bR,bq]
abbrev zw:=[bu,br,bs,bn,bp]
abbrev zx:=[bt,bs,bn]
abbrev zy:=[br,bt,bo]
abbrev zz:=[bq,bs,bo,bn,bp]
abbrev L0:=[bR,bq,bu,bo,bp]
abbrev L3:=[bR,bq,bL,bu,bt]
abbrev L6:=[4032,br,bo,bp]
abbrev L9:=[4032,bR,bq,bL]
abbrev St:=[bR,bL,bu]
abbrev aa0:=[bs,bo,bn,bp]
abbrev aa1:=[br,bt,bs,bn]
abbrev aa2:=[br,bs,bn,bp]
abbrev aa3:=[bq,bo,bn,bp]
abbrev aa4:=[bR,bq,bu,bp]
abbrev aa5:=[bR,bq,bL,bu]
abbrev aa6:=[bq,bu]
abbrev aa7:=[bt,bn,bp]
abbrev aa8:=[bs,bn,bp]
abbrev aa9:=[bq,bn,bp]
abbrev ab0:=[bo,bn,bp]
abbrev ab1:=[bR,bq,bL]
abbrev ab2:=[63,bq,bu]
abbrev ab3:=[63,bR,bq]
abbrev ab4:=[4032,bq]
abbrev an5:=(1365,5)
abbrev an6:=(fv,6)
abbrev an7:=(eh,6)
abbrev an8:=(ea,6)
abbrev an9:=(845,5)
abbrev ao0:=(du,6)
abbrev ao1:=(io,6)
abbrev ao2:=(ik,5)
abbrev ao3:=(fh,6)
abbrev ao4:=(ew,6)
abbrev ao5:=(er,6)
abbrev ao6:=(md,6)
abbrev ao7:=(gb,6)
abbrev ao8:=(fm,9)
abbrev ao9:=(ej,8)
abbrev ap0:=(cz,10)
abbrev ap1:=(ji,5)
abbrev ap2:=(fs,6)
abbrev ap3:=(es,6)
abbrev ap4:=(em,6)
abbrev ap5:=(jb,7)
abbrev ap6:=(ga,6)
abbrev ap7:=(fz,6)
abbrev ap8:=(fr,7)
abbrev ap9:=(jv,5)
abbrev aq0:=(jp,6)
abbrev aq1:=(ix,7)
abbrev aq2:=(gv,6)
abbrev aq3:=(gg,6)
abbrev aq4:=(gb,7)
abbrev aq5:=(ga,7)
abbrev aq6:=(fl,6)
abbrev aq7:=(fg,8)
abbrev aq8:=(fa,6)
abbrev aq9:=(ev,6)
abbrev ar0:=(dj,9)
abbrev ar1:=(cq,10)
abbrev ar2:=(ob,7)
abbrev ar3:=(lw,5)
abbrev ar4:=(kh,6)
abbrev ar5:=(iq,6)
abbrev ar6:=(ij,8)
abbrev ar7:=(fx,6)
abbrev ar8:=(dz,8)
abbrev ar9:=(rp,5)
abbrev as0:=(ro,5)
abbrev as1:=(rm,5)
abbrev as2:=(oq,6)
abbrev as3:=(np,5)
abbrev as4:=(mr,7)
abbrev as5:=(kx,10)
abbrev as6:=(jf,8)
abbrev as7:=(jc,6)
abbrev as8:=(io,7)
abbrev as9:=(ig,6)
abbrev at0:=(ee,10)
abbrev at1:=(dz,9)
abbrev at2:=(cn,11)
lemma h7:a4.all (fun x=>(Nat.land x c4==x)&&(x != 0)&&(x != c4))=true:=by decide +kernel
lemma i0:a4.Nodup:=by decide +kernel
abbrev Uo:List (ℕ×ℕ):=[]
abbrev Up:=[ar9]
abbrev Uq:=[(sc,5)]
abbrev Ur:List (ℕ×ℕ):=[]
abbrev Tj:=[as6,(11182122,8),(fp,8),(ev,7),(pe,7)]
abbrev Tk:List (ℕ×ℕ):=[]
abbrev Tl:List (ℕ×ℕ):=[]
abbrev Tm:List (ℕ×ℕ):=[]
abbrev Tn:=[ao2]
abbrev To:=[(715825152,8),(oj,7),aq0,(596523200,7),(vd,5)]
abbrev Tp:=[(er,7),(gv,7),(vb,5),(px,5)]
abbrev Tq:=[(jy,5)]
abbrev Tr:=[(dw,9),(jl,7),(si,7)]
abbrev Ts:List (ℕ×ℕ):=[]
abbrev Jr:List (ℕ×ℕ):=[]
abbrev Tt:=[(mf,7),(gv,7),(si,7),(pe,7),ao6]
abbrev Tu:=[(ea,7)]
abbrev Tv:=[(fy,8),(te,10),(tf,10),(th,8),(tk,8),(tn,5)]
abbrev Tw:=[(gh,11)]
abbrev Tx:=[as0]
abbrev Ty:=[(30072112896,8),(22554169344,8),(22548665664,8),(nt,8)]
abbrev Tz:=[(nr,8),(jq,8),(oj,7),(9817030656,5),(sc,5),(221511680,5)]
abbrev Ua:=[(gh,11)]
abbrev Gh:=wi
abbrev Ha:=wi
abbrev Hb:=[(pe,7),(jy,5),(px,5),(mq,5),(re,5)]
abbrev Je:=[(nh,9),(14180156224,9),(gh,10),(te,10),(tf,10),(nt,7),(th,8),(tk,8),(tn,5)]
abbrev Jf:=[(gf,11)]
abbrev Jg:=[(oe,12)]
abbrev Jh:List (ℕ×ℕ):=[]
abbrev Ji:List (ℕ×ℕ):=[]
abbrev Jj:List (ℕ×ℕ):=[]
abbrev Jk:=[(em,8)]
abbrev Jl:List (ℕ×ℕ):=[]
abbrev Jm:=[(uc,5),ap1,(ig,7),(fa,7),(vg,9),(ev,8)]
abbrev Jn:=[(df,11)]
abbrev Jo:=[(dl,12)]
abbrev Jp:=[(eg,11)]
abbrev Jq:List (ℕ×ℕ):=[]
abbrev Js:=[(ev,7),ar3,an8,as0]
abbrev Jt:=[(145635,4),ao2]
abbrev Ju:List (ℕ×ℕ):=[]
abbrev Jv:=[(oh,8),ap1,ar3]
abbrev Jw:=[(et,10)]
abbrev Jx:=[(22900901205,8),(352408917,8),an7,(31625170944,7),(ni,6)]
abbrev Jy:List (ℕ×ℕ):=[]
abbrev Jz:=[as7]
abbrev Ka:=[(rk,8),(we,8),(fr,6),an8,(wd,5)]
abbrev Kb:=[(lc,10)]
abbrev Kc:=[(du,7),(si,7)]
abbrev Kd:=[(fp,8)]
abbrev Ke:=[(fp,8)]
abbrev Kf:=[(du,7),(re,5),(si,7)]
abbrev Kg:=[(ea,7),an5]
abbrev Kh:=[ao6,ao0,ar9]
abbrev Ki:=[(jz,9),as8,(il,8),(jx,9),as1]
abbrev Kj:=[as2]
abbrev Ob:List (ℕ×ℕ):=[]
abbrev Kk:=[(sc,5),an7,aq3,(ii,6),(tr,6)]
abbrev Me:=[(kr,6)]
abbrev Mf:List (ℕ×ℕ):=[]
abbrev Gt:=[an9,as4,an5,as8]
abbrev Gu:=[an9,as4,an5]
abbrev Kz:=[ap3,(vf,4)]
abbrev Kl:=[as6,(ej,9),(lz,11),(jw,11),(ff,9),aq1,(ob,8)]
abbrev Km:=[(ct,11)]
abbrev Kn:=[(fy,8)]
abbrev Ko:=[(2663040,5),an6]
abbrev Kp:=[(187478720,9)]
abbrev Kq:=[(df,10)]
abbrev Kr:=[(ly,9),(rj,9)]
abbrev Ks:=[(nh,9)]
abbrev Kt:=[(973316154,8),ao0]
abbrev Ku:List (ℕ×ℕ):=[]
abbrev Kv:=[ao5,(sh,8)]
abbrev Kw:=[(uo,5),(vd,5),(uc,5),ao0,(ma,7)]
abbrev Kx:=[(es,7)]
abbrev Ky:=[(ma,8)]
abbrev La:=[ao5,ao0,as9,aq2,(ma,7)]
abbrev Gk:=[ao4,an6,aq4,aq1,ar2,ao2,(mq,5)]
abbrev Hi:=[ao4,ao7,aq1,ar2,ao2,(mq,5),an6]
abbrev Hx:=[ao4,an6,ao7,aq1,ar2,ao2,(jy,5),ar3]
abbrev Ic:=[ao4,an6,ao7,aq1,ar2,ao2,(pw,7)]
abbrev Id:=[ao4,an6,ao7,aq1,ar2,ao2]
abbrev Lb:=[(pd,7),ao2,(lv,7),(ef,6),ao0]
abbrev Lc:=[(nf,9),(dy,9),(df,9),(ni,6),as9,ap4]
abbrev Ld:=[(fg,9)]
abbrev Le:=[(fl,7),as1,an5]
abbrev Ns:=[ap9,(pn,5),an9]
abbrev Gj:=[(ez,8),ap7,ao3,as7,as1,(fl,8),(ri,8),an9,an5,aq3,as3]
abbrev Hc:=[(ez,8),ap7,ao3,as7,as1,(fl,7),(ri,8),an9,an5,(gg,8),as3]
abbrev Hd:=[(ez,8),ap7,ao3,as7,as1,(fl,7),(ri,8),an9,an5,aq3]
abbrev Lf:=[(pe,6),ao7,(fc,6),ap3]
abbrev Gr:=[(ei,10),(il,8),ao9,(nq,5),an6,(ev,7),(em,7),(uc,5)]
abbrev Gs:=[(ei,10),(il,8),ao9,(nq,5),an6]
abbrev Lg:=[(eh,7)]
abbrev Lh:=[ao4,(fr,6),(3670030,4),(3407885,4),(53261,4)]
abbrev Gv:=[ao9,(jd,7),ap3,ao4,ap8]
abbrev Gw:=[ao9,(jd,7),ap3,ao4,(fr,6)]
abbrev Li:=[(og,9),(su,9),(486659933,9),ap7]
abbrev Lj:=[(kr,7),as8,(es,7),(ri,8)]
abbrev Lk:=[(fl,7),(ew,7),ap8,ao9,(jd,8),(nq,5)]
abbrev Ll:=[at0,(eo,10)]
abbrev Lm:=[aq7,(og,9),ao3,an7,aq3]
abbrev Ln:=[(fg,9)]
abbrev Lo:=[(oj,7),aq8,aq0,(oh,7)]
abbrev Lp:=[(et,10)]
abbrev Lq:=[(mb,7),(oj,7),ao3,aq0]
abbrev Lr:=[(dr,11)]
abbrev Lx:=[(nj,6)]
abbrev Nj:=[(tg,8),(lj,5)]
abbrev Oa:=[(tg,8),an5,an9]
abbrev Od:=[(pk,9),(lc,9)]
abbrev Oe:=[as8,(jd,8)]
abbrev Oh:=[(91542,4),(vf,4),(sv,4)]
abbrev Of:=[(rk,7),(sv,4),(se,4),(ss,7)]
abbrev Og:=[(sw,9),(ii,6)]
abbrev Oi:=[(443131520,7),(ma,7),(rk,7),aq9,(ss,7),(91542,4),(vf,4),(sv,4),(se,4)]
abbrev Ls:=[(vc,10),(eg,10),(mj,11),(jw,11),(jh,11),(1073483775,12),(em,7),ao9,(sp,9),ar0,(et,9),(ct,9),(ie,10),(uc,5),as0,an6,an8,ar2,aq8,(oh,7),aq0,ar8]
abbrev Lt:=[aq4,(jy,5),as3]
abbrev Lu:=[ap1,(wd,5)]
abbrev Lv:=[(ox,9)]
abbrev Lw:=[(494141469,9)]
abbrev Ly:=[(6123543,9),(kq,10),at0,(sf,10),as8,(ox,8),(ri,8),as1,an5,(77843,5)]
abbrev Lz:=[(gv,7),(ef,7),aq5,aq4,(ol,8),ap9]
abbrev Ma:=[(er,7),(ve,7),(eh,7),aq5,aq4,ar4]
abbrev Mb:=[(sr,6),(mb,6),(ve,7),(od,9),(ol,8)]
abbrev Mc:=[(sr,6),(mb,6),(eh,7),(dw,9),aq7,ar8,(ef,7)]
abbrev Md:=[(px,5),(vb,5),ap9,(dw,9),aq4,ar1,aq5,(eh,7),(el,10),(er,7),(ic,10),ap0]
abbrev Mg:=[aq5,as8,(wh,5),(203840,5)]
abbrev Mh:=[ar8,(mf,6),ap6,ao7,as4]
abbrev Mi:=[at1]
abbrev Mj:=[ar1]
abbrev Mk:=[at1]
abbrev Ml:=[at1]
abbrev Mm:=[(en,9)]
abbrev Mn:=[(en,9)]
abbrev Mo:=[(en,8),ar8,aq2,(pv,9)]
abbrev Mp:=[(ij,9)]
abbrev Mq:=[(ij,9)]
abbrev Mr:=[(gu,9)]
abbrev Ms:=[(gu,9)]
abbrev Mt:=[(gu,9)]
abbrev Mu:=[ar6,(gu,8),(cq,9),(ee,9),an9]
abbrev Mv:=[ar1,(me,10)]
abbrev Mw:=[at0,(pv,10)]
abbrev Mx:=[at1]
abbrev My:=[(ew,8)]
abbrev Mz:=[(mi,9)]
abbrev Na:=[(mi,9)]
abbrev Nb:=[as3,(pw,7),aq4,aq2]
abbrev Nc:=[ar1]
abbrev Nd:=[(me,10)]
abbrev Nf:=[at0]
abbrev Ng:=[(ef,7),aq5,(13045760,5),(wh,5),(ee,9),ao6]
abbrev Nh:=[ar8,(gu,8),ao1,(mf,6),ar6,(en,8),ap6,aq6,ao6,(se,4),(11799405,7),(uq,5)]
abbrev Ni:=[(dw,8),(jl,6),as7]
abbrev Nk:=[(nj,6),(fo,8),ao6,aq2,(iu,8),(pe,6),(s7,9),(47244823340,8),(mu,8),(s8,9)]
abbrev Nl:=[aq5]
abbrev Gl:=[an9,(pn,5),ap9,(es,8),(pt,8)]
abbrev Hg:=[an9,(pn,5),ap9,(es,7),(pt,8),(pu,5)]
abbrev Hh:=[an9,(pn,5),ap9,(es,7),(pt,8)]
abbrev Nm:=[(ox,8),(il,8),ap1,an5]
abbrev Nn:=[(mg,7),ao6,an5,(ij,9),as4,(cq,9),(cg,11),(je,11),(pd,8),(wh,5),(208000,5),ap1,(15445632,8),(kq,10),(91542,4)]
abbrev No:=[(fo,9),(mu,9)]
abbrev Go:=wj
abbrev Hj:=[aq6,ap2,ao9,(gi,9),ar3]
abbrev Hy:=wj
abbrev Ie:=[aq6,ap2,ao9,(gi,8),ar3,(pp,9)]
abbrev If:=[aq6,ap2,ao9,(gi,8),ar3]
abbrev Np:=[(ip,10),(mt,10)]
abbrev Nq:=[(mz,9),(sk,10)]
abbrev Nr:=[(fg,9)]
abbrev Nt:=[(rl,8)]
abbrev Nu:=[at1]
abbrev Nv:=[(ef,6),ao5,(dw,8),(kr,7),(pw,7),an7]
abbrev Nw:=[(ip,10),(mt,10)]
abbrev Nx:=[(mz,9)]
abbrev Ny:=[(jw,11)]
abbrev Nz:=[(ip,10)]
abbrev Gp:=[ao7,ao5,an7,ap6,ar4,(oi,8)]
abbrev Hk:=[ao7,ao5,an7,aq5,ar4]
abbrev Hl:=[ao7,ao5,an7,ap6,ar4]
abbrev Gf:=[(lf,8),(lg,8),ar6,ao8,(ld,9),ar7,ap2,as2,ao0,an8,ao6,ap6,(fc,6),ao1,(pd,7),(mg,7),ao2,(fo,9)]
abbrev Gz:=[(lf,8),(lg,8),ar6,ao8,(ld,9),ar7,ap2,as2,ao0,an8,ao6,ap6,(fc,6),ao1,(pd,7),(mg,7),ao2,(jw,11)]
abbrev Gq:=[ap1,(ez,6),(ox,8),ap5,aq9]
abbrev Hm:=[ap1,(ez,6),ap5,aq9,(fa,7)]
abbrev Hz:=[ap1,(ez,6),ap5,(ev,7),as0]
abbrev Ia:=[ap1,(ez,6),ap5,aq9]
abbrev Hs:=[(lf,8),(lg,8),ar6,ao8,(ld,9),ar7,ap2,as2,ao0,an8,ao6,ap6,(fc,6),ao1,(pd,7),(mg,7),ao2,(jj,9)]
abbrev Ht:=[(lf,8),(lg,8),ar6,ao8,(ld,9),ar7,ap2,as2,ao0,an8,ao6,ap6,(fc,6),ao1,(pd,7),(mg,7),ao2]
abbrev Gg:=[(vh,10)]
abbrev Hf:=[(jh,11)]
abbrev Hw:=[(ey,11)]
abbrev Ib:=[(sf,10)]
abbrev Ih:=[(ff,10)]
abbrev Ii:=[(oi,8),ao9,(ff,9),(og,9),(ee,9),(jj,9),(df,9)]
abbrev Oc:=[(ff,10),(jo,10)]
abbrev Gm:=[(ey,11),ap8,(su,9),(lz,10),ao1,ap3,(se,4),(dl,10),(ie,10)]
abbrev Gn:=[(ey,11),ap8,(su,9),(lz,10),ao1,ap3,(se,4)]
abbrev Oj:=[(dt,11),(oj,7),(df,9),(jo,9),(vi,10),aq8,(dr,11)]
abbrev Ok:=[(dt,11)]
abbrev Ol:=[(dr,11)]
abbrev Ge:=[aq7,(jo,9),(eo,9),aq8,ao3,an7,aq0,aq9,aq6,ao4,an6,an8,ao1,ap3,ap5,(jn,8),aq3,(oi,8),(ee,9),(ff,9),(df,9),(jj,9)]
abbrev Gy:=[aq7,(jo,9),(eo,9),aq8,ao3,an7,aq0,aq9,aq6,ao4,an6,an8,ao1,ap3,ap5,(jn,7),aq3,(dr,11)]
abbrev Gi:=[(ew,8),ap8,ar9,ap4,ap7,(ii,6),(sg,7)]
abbrev He:=[(ew,7),ap8,ar9,(em,7),ap7,(ii,6),(sg,7)]
abbrev Hu:=[(ew,7),ap8,ar9,ap4,ap7,(ii,7),(sg,7)]
abbrev Hv:=[(ew,7),ap8,ar9,ap4,ap7,(ii,6),(sg,7)]
abbrev Hq:=[aq7,(jo,9),(eo,9),aq8,ao3,an7,aq0,aq9,aq6,ao4,an6,an8,ao1,ap3,ap5,(jn,7),aq3,(ec,10)]
abbrev Hr:=[aq7,(jo,9),(eo,9),aq8,ao3,an7,aq0,aq9,aq6,ao4,an6,an8,ao1,ap3,ap5,(jn,7),aq3]
abbrev Om:=[ar1,(ly,9)]
abbrev On:=[at1]
abbrev Oo:List (ℕ×ℕ):=[]
abbrev Op:=[as3,aq5,(ol,8),as4,ao7]
abbrev Oq:=[(kr,8)]
abbrev Os:=[(ol,8),ap9,as3,(kr,6)]
abbrev Ot:=[ap0,ar1]
abbrev Ou:=[(ly,9)]
abbrev Ov:=[(ly,9)]
abbrev Ow:=[(ic,10),ap0]
abbrev Ox:=[(vh,10)]
abbrev Oy:=[(425985625,7),as4,(jn,8),ar4,(cq,9),(oi,8),(od,8)]
abbrev Oz:=[ap0]
abbrev Pa:=[(ic,10)]
abbrev Pb:=[ap0]
abbrev Pc:=[ap0]
abbrev Pd:=[(od,9)]
abbrev Pe:=[ar8,(kr,6),(sr,6),(el,9),ap6,ao7,(mf,6),aq7,ao3,an7,(mb,6)]
abbrev Pf:=[(tm,5),(ig,7),(ia,7),(wd,5),(tp,9)]
abbrev Pg:List (ℕ×ℕ):=[]
abbrev Ph:=[(mh,9)]
abbrev Pi:=[as6]
abbrev Pj:=[as6]
abbrev Pk:=[(jy,5),ar3,aq1,ar2]
abbrev Pl:=[(iw,8)]
abbrev Pm:=[(11012736,5),(2663040,5),as0,(mq,5),(uo,5),(10117120,5),(tq,5),(6444024192,5)]
abbrev Pn:=[as6]
abbrev Po:=[as6]
abbrev Pp:=[(uo,5),as0,(tq,5),(11012736,5),(10117120,5)]
abbrev Pq:=[(pg,12),(cc,12),(sp,9),(il,8),(ng,11),at2,(db,10),(oo,10),(15708219,10),(ff,9),(ky,10),(je,11),(wh,5),ao3,(ni,6),ar4,ar5]
abbrev Pr:=[(es,8)]
abbrev Ps:=[(fl,8),(jd,9),(ew,7),ap8,ap9,(pn,5)]
abbrev Pt:=[(ct,10)]
abbrev Pu:=[aq4,(jm,11),(da,10),(cx,10),(ej,9),(gu,9),(gi,9),aq1]
abbrev Pv:=[(rl,7),an8,(fr,6),(we,8)]
abbrev Pw:=[(pv,10),(lk,10),(dp,10),(ew,8),(df,10)]
abbrev Px:=[(31146115101,9)]
abbrev Py:=[(it,9)]
abbrev Pz:=[(iv,8)]
abbrev Qa:=[(iw,8)]
abbrev Qb:=[(14180155405,9)]
abbrev Qc:=[(iv,7),(pu,5),ap7]
abbrev Qd:=[at2,(pg,12),aq4,(cx,10),(db,10),(fa,7),(rj,9),(ff,10),(dy,10),(gg,8),(ft,9),ap4,an7,(ni,6),ao5]
abbrev Qe:=[(nr,8),(iw,8),(tr,6)]
abbrev Qf:=[(lh,11)]
abbrev Fi:=[(ct,10)]
abbrev Fj:=[(31146116957,10),(jm,11),(fz,8),(en,9),(et,10)]
abbrev Fk:=[(mh,9),(cj,12),(ej,9),(ng,11),(dd,11),at2,(dp,10)]
abbrev Fl:=[(oo,10),(48318569325,10),(cx,10),ap0,(ec,10),(sf,10),(65514495808,11),(7190208,8),(jn,7)]
abbrev Fm:=[(gz,11),(cj,12),(iv,7),(ct,10),(en,8),(fa,7),(we,8),(tp,9),(gf,10),ap0,(ff,10),(li,9),(il,7),an8]
abbrev Fn:=[(nf,9),(cc,12),(cj,12),(ng,11),at2,(oi,8),(dp,10),(lk,10),(ct,10),(da,10),(ff,9),(dd,11),ap1,as2,ap2]
abbrev Fo:=[(jz,9),(dp,10),ap0,(ei,10),(ec,10),at0,(ms,11),(ez,8),(jx,9)]
abbrev Fp:=[(pl,6),(nj,6),as7]
abbrev Fq:=[(da,10)]
abbrev Fr:=[(50176122926,11),(ky,10)]
abbrev Fs:=[(da,10),(50176122880,10)]
abbrev Ft:=[(fo,9),(sh,9)]
abbrev Fu:=[(13958697792,7),ap2,ar7]
abbrev Fv:=[(li,9),(my,9)]
abbrev Fw:=[(48330365760,9),(my,9)]
abbrev Fx:=[(tm,5)]
abbrev Fy:=[(mw,9)]
abbrev Fz:=[(mw,9)]
abbrev Ga:=[(fx,7)]
abbrev Gb:=[(li,9)]
abbrev Gc:=[ar7,(37590282240,5),ap2]
abbrev Hn:=[(fo,9)]
abbrev Ho:=[(dy,10)]
abbrev Gx:=[(mv,6),aq2,(ia,6),as9,ap4,ar5,ao5,(jl,6),ao0,(lj,5),(nl,7),(kz,7),ar0,(dy,9),ao8,as5,(vc,10)]
abbrev Hp:=[(mv,6),aq2,(ia,6),as9,ap4,ar5,ao5,(jl,6),ao0,(lj,5),(nl,7),(kz,7),ar0,(dy,10),ao8,as5]
abbrev Ij:=[ar5,ao5,ar0,ao8,(nj,6),(ft,9),(s7,9),(pl,6),(it,8)]
abbrev Ik:=[(ky,10)]
abbrev Ig:=[(mv,6),aq2,(ia,6),as9,ap4,ar5,ao5,(jl,6),ao0,(lj,5),(nl,7),(kz,7),ar0,(dy,9),ao8,as5,(fo,9)]
abbrev In:=[(it,9)]
abbrev Io:=[ar0,(fo,8),(ft,9),(pl,6),(it,8)]
abbrev Il:=[ap4,ar5,(dy,9),ao8,as5,(pu,5)]
abbrev Im:=[(mv,6),aq2,(ia,6),as9,ap4,ar5,ao5,(jl,6),ao0,(lj,5),(nl,7),(kz,7),ar0,(dy,9),ao8,as5]
abbrev Gd:=[aq8,ao3,ao1,an6,(ia,6),ar4,ar7,(gi,8),(lg,8),(lf,8),ar6,ar8,(el,9),(ld,9),(49073544000,9),(sp,9),(nf,9),(ng,11),at2,(gz,11),(la,12),(ce,12),(pg,12),(cj,12),(cc,12),ao8,ap5,(mf,6),(988286592,7),ao6,an8,ar0,(gu,8),an7,ao9,aq7,(cq,9),(kz,7)]
lemma a8:(((((((((((bl kf nq lr wk wk)&&(bl ln rp nq wk wk))&&((xl.all (fun a=>wk.contains a))&&(bl 0x3003063413474421482ce5d475a8e02c344914f5d575b8e140440a jf fp xh xl)))&&((bl 0x7457046016c26406838cb88a7878487c68094574163133d435239576372265f6a061e6e1 sc nq wn wk)&&(xj.all (fun a=>wn.contains a))))&&((bl 0x1c01812422c32042856466076c874968a70b4cc48d54e5cf5105917d27938548d58168977d879989a81b8dc85d8e08a1 11182122 jq xh xj)&&(bl 0x1c01812022c32442856466076887496ca70b4cc48d50e5cf5505917d27938148d58568977d879981a85b89c8dd fp jq xh xj)))&&(((((bl kf ea fc wk wk)&&(bl 0x3853043414424003c344b40a3473883063c95174963a332235f46041e3e145d41c35939a3183db391310 du ea wl wk))&&((bl 0x60d31148c78e01018f6d31975528540d625568178584080280420361d6d87da7dc1db1df26319e2601a22e120624a ii du wo wl)&&(bl 0x403464cc6521d87de4c764d38850e6943c954f6d540a59071644b5d1757 ev ii wp wo)))&&((bl ke pe fc wl wk)&&(xh.all (fun a=>wp.contains a))))&&((xh.all (fun a=>wl.contains a))&&(bl 0x4805c14c25835445052c72c828978c8cd7ce88f8508117928138d48558967d77988d97da85b89c81d81f8e08a1 57996438912 eg (B 2015) xh))))&&(((((g9 57996438912 10 14 (B 2015))&&(bl 0x6006066416476c20c83ce55425a8602436c970470a74574b 715825152 fp xk xl))&&((bl 0x6006816c27037446453063873c840944a34b48c50d54e58f5d04d16126d371475565669781f8608a18e2 oj fc wn wk)&&(bl 0x4d0910cc14e01010f1d32172522d41962951000c41d92dd29821a25c19b1df22319e2e02a226124624a es ef a4 a4)))&&((bl 0x5405014c24835845c524620748c4cd50e54f5905d15525136d869985e81f fv es a4 a4)&&(bl 0x7457046416826006c376372265f6a061e6e1 jp fv a4 a4)))&&((bl 0x2c48c17425c04435cb18a7876084863098d77967d36547d23557e272042161c61939b31030d ik uq a4 a4)&&(bl 0x5402466cc0d23d885e50120768d09339981f5847105c5751 vf s5 a4 a4))))&&(((((bl 0x4c05c14825835045455c65474c850948a58b64c74d60e70f6906d15525935d47586d96da75c7de8df8e08a18e2 834928689 vf a4 a4)&&(bl 0x49618401c60a7a23104d21c00586467de34c2c52dd20221a24325b 9177315 834928689 a4 a4))&&((bl 0x451cb3574164533943123d546342235f3a031e3e135d41c45939a3183db 145635 9177315 a4 a4)&&(bl rb 596523200 lv wn wk)))&&((bl 0x401c14c23437c46456462c75c84498ca74b34c44d54e8506d17526537546d579661765875a81c7de8df8e0 vd lr wp wk)&&(xk.all (fun a=>wn.contains a))))&&((xk.all (fun a=>wp.contains a))&&(bl sl gf gf yh xk))))&&((((((((g9 gf 10 14 yh)&&(bl 0xc00c11032462472896cc60d68e70f6507517126d369465561675765871971b85e85f8a1 fy jq xf xj))&&((bl 0x81608451c20a6a23907927988d78dd7d37d98540c255a2486e03ce fy fy yf xf)&&(bl 0x3c03014423433844056c660774864968a70b34c3cd40e4506526d371461575669785e85f8e08e2 er fc wl wk)))&&((bl 0x3cd3cc3ce0d31570520141160950810c06d96d86da85f85e860247246248 gv du wl wl)&&(bl 0x3003814423c34043453064473483c940a38b48c50d5ce54f5904d15135d469975a81f8e0 re lr wl wk)))&&((bl 0x40d40c40e1131570520140960d57017456406026846c361969871a89f89e8a0287286288 vb re wl wl)&&(bl 0x3003414423834043c54864c75c850958a54b3ce44f5545d575a75b8e08e1 px lr wl wk)))&&(((((bl 0x38d38c3d00931570520140d61156817456406026c47036dc81f81e86220720624a jl du wl wl)&&(bl 0x38d38c0931570520141160d500108069969881f81e207206 si du wl wl))&&((bl 0x1801c12422032842c54864c754850958a5cb3ce5546da860 jy lr wm wk)&&(bl 0x7cd8118cc88e79084f7d38978127948d68551c12052c028218424369d69871a7a389e8a028b206 te ft wv wl)))&&((bl 0x3cd3cc3ce2532d71d21942962152012c52401c22841831992dd21825a29c1db1df2e319e2202a2261247246248 mf du wl wl)&&(bl 0x4003014423833c43453c640734844938a30b58c48d5ce50f5504d15d25135945d571871975a75b75c89e89f8e08e18e2 du fc a4 a4)))&&((bl 0x11628429c0121801981572c52dd09320151968781f38d2146820d524325b md du a4 a4)&&(bl 0x1c02c12422831842054c65c754858948a50b7cc8cd84e88f7908118d28138947957d68578987998da81b85c7dd tf me wv wl))))&&(((((bl 0x8808418027837c48c55865475084894ca5cb7cc78d80e88f8508d14d259585889981a7db79c8dd th rv wv wk)&&(bl 0x8c57c488180278084344b34a4073883063c94574163533943123d565c350 tk rv wv wk))&&((bl fq 1311045 pn wk wk)&&(bl 0x8c57c47818028808431ca1874d64937a279f65c61935030d tn 1311045 wv wk)))&&((yf.all (fun a=>wv.contains a))&&(bl iy gh eg xx xh)))&&((bl 0x2805811027038844051c64c75886497ca34b4cc48d7ce60f7904d15925138946958167d765869971a85c85d81e8e2 77843 lr wr wk)&&(bl 0x49618461c78a32201051220069880639e08c51738569d08b2238111c17c735f2438493e1 455 77843 wo wr))))&&(((((bl 0x1c04c604c3526587de20150708d39369981f2425480ce3d46da86028458a5902c55cb5d1 ro 455 wp wo)&&(wx.all (fun a=>wp.contains a)))&&((bl 0x1802012422831c42c54865075485894ca5cb48c58d4ce50f5505d17928138548957d68d779881985a89b7dc8dd85f8a0 30072112896 ev xq wx)&&(bl 0x4c05015824835445c53463874083093ca44b50c58d54e4cf4905d17d28138947958568d77987d981a85b89c8dd7de81f8a08a1 22554169344 ev xq wx)))&&((bl 0x1c02012821832442c53463874083093ca44b40c3cd40e40f7d28138947958568d781889985a7db79c8dd89e85f8a08a1 22548665664 ev xq wx)&&(bl 0x1c02012421832842c54c650754848958a5cb54c48d4ce50f5905d17d28138547958968d77d881985a79b89c8dd81e85f nt ev xq wx)))&&((bl fq nr jq xj xj)&&(bl 0x7457046016c26406838cb88a7878487c680949355476372265f6a061e6e130d3ce 9817030656 nq wn wk)))))&&((((((((bl 0x60048660c68150708d21339981f6c25480ce2543da86054970458a7107455cb751 221511680 455 wo wo)&&(xj.all (fun a=>wo.contains a)))&&((bl 0x1010c228724840d3ce59355479889985a81b7dc8dd gh po yg xj)&&(bl ov nh dw wv wl)))&&((bl 0x7cd8118cc88e79084f5175125941c12052c028218424369d69871a8a381e28b206 14180156224 dw wv wl)&&(bl 0x3003414423834043c54864c75c850958a54b48c4cd54e5cf5905115d45d575a75b8e08e1 jy lr wl wk)))&&((bl 0x3003814423c34043452072c848c50d5ce54f5904d169975a81f8e0 mq lr wl wk)&&(bl 0x38d0931570120541160d569981f207 fp fp xr xh)))&&(((((xr.all (fun a=>wl.contains a))&&(wl.all (fun a=>a==bt||xh.contains a)))&&(([bt,bs].all (bt::[bs]).contains)&&(wl.all (fun a=>a==bs||xr.contains a))))&&(([bs].all (bs::[]).contains)&&(bl iy gh eg wv wl)))&&((bl 0x8c58848418027807c35cb58a5475084864c96d93cd nt ea wv wk)&&(wv.all (fun a=>a==br||yg.contains a)))))&&(((((zp.all (br::ym).contains)&&(wv.all (fun a=>a==bs||xq.contains a)))&&((ym.all (bs::yk).contains)&&(wv.all (fun a=>a==bo||xx.contains a))))&&((yk.all (bo::[bn]).contains)&&(wv.all (fun a=>a==bn||yf.contains a))))&&(([bn].all (bn::[]).contains)&&(bl bx je dd wz wv))))&&(((((g9 je 11 14 ya)&&(ya.all (fun a=>wz.contains a)))&&((g9 je 11 14 (B 2043))&&((B 2043).all (fun a=>wz.contains a))))&&((g9 je 11 14 xz)&&(xz.all (fun a=>wz.contains a))))&&((g9 je 11 14 (B 2046))&&((B 2046).all (fun a=>wz.contains a))))))&&((((((((g9 je 11 14 wz)&&(g9 dd 11 14 yf))&&((bl sl oe oe xk yh)&&(bl 0x40010128258370488530640730848960a78b44c88d78e5cf7508d18927137547156567d77987998da75b8dc81d7de8a08e1 13045760 jv wr wk)))&&((bl 0x19648461c78a3220102525406d88463de0cc21750569d80b3a30913d38416d90c755f24d8142023883a00d53c33c93e1 845 13045760 wo wr)&&(bl 0x404c61cc3526587de3474cd0c254824e3d46da86010358928f41571b8a15cb5d1 uc 845 wp wo)))&&((bl gk 1365 845 wk wk)&&(bl ot ji 1365 wq wk)))&&(((((bl 0x19630449c60a7a20102523c05586c685e0cc21738551d68b8230915533c16d924785f0cd69421a25525b es ef wo wr)&&(bl 0xc608c05211815e54750d5995df3c841a46029b2e1762 es es wk wo))&&((bl 0x4003414423033843c55864c75c848950a54b38c3ce40f4505125545955d671875a71b75c89e8e08a18e2 ef es wl wk)&&(bl 0x5cd4d158c48e55050f1530571120140d60957416457006026c46838df89e8a08622c728628824a ig ef wq wl)))&&((bl 0x4c449c5ca5225505d21c01982c621e24c6452dd6a36d11d909f0cd21a84e25b fa ef wq wr)&&(bl 0x6066476886c970a74b60c64d68e6cf710751 em ev wx wx)))&&((wx.all (fun a=>wq.contains a))&&(bl 0x1801c12420c83ce5546da8602842c5 jf fp xd xl))))&&(((((bl 0x3403814423033c44054c65075c848954a58b38c44d40e44f5125d35945d565869975a75b75c7de81f8e08e18e2 9318400 845 wl wk)&&(bl 0xd31118c48e61078f0d37972525546d68550051c00c26447c31d919d2d879a19c8db26321e860222286248 jv 9318400 wo wl))&&((bl 0x1c024c2122982de0cd09311915f0c22483ce3d441a46054f59b5e15907625d1 lw jv wm wo)&&(bl 0x15644475c2ca8e25d04525c07582c68de14c05734565d1cb7e34d10533410943820d53c3 13312000 200753 a4 a4)))&&((bl 0x38d09150c68e21080f5130176141967956816856006421c47c369d2dc8db21f1e319e2e02a22a12c720b24a pn 13312000 a4 a4)&&(bl 0x49630461c18a7a201051738569d20b8230913413c3 fr du a4 a4)))&&((bl 0x1cd2d118c20e29024f1d92dd19821a29c25b1df2e319e2202a2261 ea fr a4 a4)&&(xd.all (fun a=>wp.contains a)))))&&(((((xd.all (fun a=>wm.contains a))&&(bl gn oh lv xd ww))&&((bl 0x2c05c17428c344448760878930a78c54d6ce84f8508d16125136948156d67576997db81c8a1 ob rh xd xj)&&(bl ke pe fc a4 a4)))&&((bl 0x2c52842012421c01835cb58a5075484c648949349455281f86085e6996da6d838d3ce3cc ji 1365 wm wk)&&(bl 0x8807c18428c38047858067c78c878984a88b84c7cd78e88f8d08118d27d38948157968577186da75b75c 22900901205 rh xp xj)))&&((bl 0x4003413c24433043852862482c944e44f5925545d57186da75b89e8608e1 352408917 rh xp xj)&&(bl iz eh fc a4 a4)))))=true:=by decide +kernel
lemma a7:(((((((((((bl 0x401021446466077086c974a68b7cc78d88e84f8d08117927d38d485581689775a75c7de 31625170944 12249984 wn wm)&&(bl 0x8c57c488180284078374b64a7076886c66097577166536946126d565c6d83503cc ni ea a4 a4))&&((xp.all (fun a=>wn.contains a))&&(bl ml we ez wq wk)))&&((bl 0x5c55844814c25005435cb58a5074884c654979f7a061961a30d30e wd 1365 wq wk)&&(bl 0x20068180238380450528670788840980a58b80c60d78e80f8904918926d38548157968177187da71b7dc7dd8e08a1 lc jj xv wx)))&&((ye.all (fun a=>wl.contains a))&&(zx.all (bt::[bs,bn]).contains)))&&((((([bs,bn].all (bs::[bn]).contains)&&(wl.all (fun a=>a==bn||ye.contains a)))&&((bl ow jz fu wk wl)&&(bl gk io es wk wk)))&&((bl 0x5cb58a4c7508486549 rm 1365 wk wk)&&(bl 0x20068180250380438528670788858980a40b80c60d78e48f8908115926d38548568577187da7dc7dd89e8e0 dn jw wu wk)))&&((xu.all (fun a=>wu.contains a))&&(bl bx dn jw wo wk))))&&(((((bl 0x28429c1801982c52dd1c11d920221a24325b oq du a4 a4)&&(bl ow il mg a4 a4))&&((bl 0x3063470c23c824e5546da86040a44b ew ea a4 a4)&&(bl 0x5450c48416c23c024358b24a8877084065176d68136943927156a372269f76045e6e139d3dc45961a31841b39130d gg ez a4 a4)))&&((bl 0x3c03413024034443856c664760870974a68b40c3ce44f4507126536d475569661775871a71b75c85e8608a18e2 ii fc a4 a4)&&(bl 0x8406c60cc2523d855e5413c784d6d30d925f80268880e69481a24354f85b88470a89071689c8c574b8d17578dd tr ea a4 a4)))&&((wn.all (fun a=>a==br||xj.contains a))&&(wn.all (fun a=>a==bs||xu.contains a)))))&&(((((wn.all (fun a=>a==bo||xv.contains a))&&(wn.all (fun a=>a==bn||xp.contains a)))&&((bl bx jw dn wp wn)&&(bl 0x2001c11822432842c538c51269881e 845 845 wm wk)))&&((bl mo kr es a4 a4)&&(bl 0x2c52841c11822002434947a061a30e 1365 1365 wm wk)))&&((xg.all (fun a=>wm.contains a))&&(wm.all (fun a=>a==bn||xg.contains a)))))&&((((((((bl bx ee ee wr wm)&&(bl gj ff ee wm wr))&&((bl 0x5405c14c24835045852462c72c82ca48c58d5ce54f4d05115525135945d66d875975a75c85e8df8e08e2 ix jd a4 a4)&&(bl rb ct gf xl xk)))&&((bl 0x2403c16c28445452063876886c980a50b38c64e7d04d15127548d669879c81e vc eg wp wl)&&(bl 0x6c03c124284454568638780a50b64c7d04d17528d679c eg eg wp wl)))&&((bl 0x6d60c455c24a8623d0612757653694 fy fy xp xf)&&(bl 0x4805014c25835c454530638734840944a3cb44f4505d55d669971b75c81f8a18e2 2663040 lr wq wk)))&&(((((bl fq fl es wk wk)&&(bl rb 187478720 pc wx wx))&&((bl bx df et xv wx)&&(bl 0x6007016c26436847456066876487096ca74b40d3ce40f5935545956d971a71b89f8608a1 ly jz wn wk)))&&((bl 0x6006416c26837047456066476886c970a74b3ce5546da860 rj jz wn wk)&&(bl bx dm mj wp wn)))&&((bl 0x68508450180220038374b68a5c78c874644971781681389469241566381f71e36161d65c69931b31139038d nh jz wu wk)&&(bl 0x1407414422c35c48c55c670740828958a88b8cc60d8ce5cf4907918926d35d459585775875a71b7dd8e08a1 973316154 rv wz wk))))&&(((((bl 0xd66c455c24a8623d00126001577456d35410d924785f3cd5540c26da2488603ce0d56c3 er du a4 a4)&&(bl 0x28070188210358440560778828948a30b74d8ce40f5d06126537d47156567576d985a85f8a1 sh dw wr wk))&&((bl 0x3404c604c1d26587de3c15470cd2536d985f4425c814e2d475a8e03c35491442ca4505d675c8e24455cb uo 455 wp wo)&&(bl ci ma jd a4 a4)))&&((bl ci ma jd wt wk)&&(bl 0x7456846416027006c374b60a6477086866c951649476372265f6a061e6e169c61a39030e ig fv a4 a4)))&&((bl 0x1160121570d35416d924785f3cd5540c26da2488603ce0d5 gv du a4 a4)&&(a4.all (fun a=>a==bo||wt.contains a)))))&&((((([bt,bo,bn,bp].all (bo::aa7).contains)&&(a4.all (fun a=>a==bt||wp.contains a)))&&((aa7.all (bt::zu).contains)&&(a4.all (fun a=>a==bn||wr.contains a))))&&((zu.all (bn::[bp]).contains)&&(a4.all (fun a=>a==bp||wz.contains a))))&&(([bp].all (bp::[]).contains)&&(bl ov nf dj a4 a4)))))&&((((((((bl ex gb es a4 a4)&&(bl ex ob jd a4 a4))&&((bl ex gb es wl wk)&&(bl 0x5c04c648c51255859e2c14cd21325929f44250e3da4201432c95cf45515b1217442ca4505d615c1628c55d1 mq 455 wq wo)))&&((bl so pw fc wk wk)&&(a4.all (fun a=>a==63||wk.contains a))))&&((yj.all (63::yo).contains)&&(a4.all (fun a=>a==4032||wm.contains a))))&&(((((yo.all (4032::zv).contains)&&(a4.all (fun a=>a==bq||wq.contains a)))&&((zv.all (bq::[bR]).contains)&&(a4.all (fun a=>a==bR||wl.contains a))))&&(([bR].all (bR::[]).contains)&&(bl 0x406411c24c33447c534670728858940a88b70c68d40e50f8114d26d359485765879d7de8a0 dy ct a4 a4)))&&((bl 0x450840c21cb20a2483573964533d43124154633e235f42031e3a135d41c45939a3183db3903ce pd ix a4 a4)&&(bl 0x7006816027436c46452862072882c92ca58c50d48e5cf5504d16d26137146557566976586d975a75c89e81f8a08e18e2 df sj wn wk))))&&(((((bl 0x5406c624c0d23d885e50168720d09339981f38868e3c96cf58470a7105c574b751 em ea a4 a4)&&(yw.all (bs::ze).contains))&&((wn.all (fun a=>a==bt||xk.contains a))&&(ze.all (bt::yk).contains)))&&((bl bx mj dm wp wn)&&(bl eu fg ej xp xd)))&&((bl 0x5406c624c0d23d885e50168720d09339981f0c23c86ce55425a8606c96cf58470a7105c574b751 fz ea a4 a4)&&(bl 0x7456446016827006c374b60a7076886466c94d649376372265f6a061e6e165c61935030d fh fv a4 a4))))&&(((((ww.all (fun a=>wk.contains a))&&(bl fq fl es ww ww))&&((bl fq np jv wo wo)&&(ww.all (fun a=>wo.contains a))))&&((bl 0x3c05416c224484540658770888b34c4cd64e54f5907d14d261479765881d7de gg ez wt wk)&&(bl 0x5402460cc3d26d885e4c14cd50250e3c354f5845905c55d1 np jv wt wo)))&&((xm.all (fun a=>wk.contains a))&&(xm.all (fun a=>wt.contains a))))))&&((((((((wk.all (fun a=>a==bo||xm.contains a))&&(zl.all (bo::[br]).contains))&&((wk.all (fun a=>a==br||ww.contains a))&&([br].all (br::[]).contains)))&&((bl 0x1011442872ca48c58d50e54f5d04d15d35d671975c89f8e2 ej gu a4 a4)&&(bl 0x5402463cc0d26d885e50120738d09369981f5845c5 ev ea a4 a4)))&&((bl 0x401c14c23437c46454c620750838980a68b34c38d54e8506d15127966177d881979a85b89c89d81e81f8e2 em fc wp wk)&&(xl.all (fun a=>wp.contains a))))&&(((((wk.all (fun a=>a==bt||xl.contains a))&&([bt].all (bt::[]).contains))&&((bl ci dt ey wt wk)&&(xv.all (fun a=>wt.contains a))))&&((bl iz eh fc wl wk)&&(bl co og sw wn wl)))&&((bl 0x401c14c23436447c54c620750838968a80b34c38d54e6d085151261679765869989d7de81f 3670030 pn a4 a4)&&(bl 0x18148230360478548620750838968a80b38d54e6d08515136567d769989d81f 3407885 pn a4 a4))))&&(((((bl 0x38d31138c3d00930170521540d611514108069961d6986dc81f7a381e86220718b20624a 53261 13312000 a4 a4)&&(bl 0x5002016838043854c66497ca34b48c4cd50e60f7904915526536946d58566178587d981a71b89c79d85e8e2 fr fc wu wk))&&((a4.all (fun a=>a==bs||wu.contains a))&&(bl bx su eo a4 a4)))&&((bl 0x20068150280350438528670758888950a40b50c60d48e78f5905118926d35548558167977186da7db7dc7dd81e8e1 486659933 sj wu wk)&&(xu.all (fun a=>wn.contains a))))&&((bl mo kr es wk wk)&&(bl 0x810c21031443063873c840944a34b48c50d54e58f5d04d15935d45955d66996da71b75c81f8608a18e2 ew fc wk wk))))&&(((((bl ln fr ea wk wk)&&(bl bx dt jh wo wk))&&((bl ju fg ej a4 a4)&&(bl bx jh dt wp wn)))&&((bl ci dr jh wt wk)&&(bl 0x7456846416027006c320a18851649476362265f72069e6e139030e fa fv a4 a4)))&&((bl gn oh lv wp wk)&&(bl bx dr ey wo wk)))))=true:=by decide +kernel
lemma b9:(((((((((((bl 0x6006416c26837447053063473c838944a40b48c4cd54e50f5d05916126536946d57167576da75c8608e2 mb fc wn wk)&&([br,bt,bo,bn].all (br::ze).contains))&&((bl bx 1073483775 ti wp wn)&&(bl rd sp dj a4 a4)))&&((bl 0x1c03413427c34c46452864074c888958a70b88c3cd7ce84f5506d15928935547956178987d985a81b79c85d81f8e1 et sj wp wk)&&(bl gm nj jc wk wk)))&&((bl 0x10328940f6126536947156d67578a1 tg iu wk wk)&&(bl 0x68d81108c51020f6d38570d22145562556417c56406826c41c37598dd7d881a85c2db7a31e21a118718b24a lj ik a4 a4)))&&(((((bl 0x7004015821032848856c63c754828984b60c60d48e70f6d07917527935d48958568d76987598da85b89c81d81e8df dl tc wr wk)&&(ye.all (fun a=>wr.contains a)))&&((bl ci dl ie wt wk)&&(yd.all (fun a=>wt.contains a))))&&((bl 0x4003413023c34443852862882ca44c40e5925945d671871a75c89e8a08e2 rk lv wl wk)&&(bl 0x1802012822431c42c56066877086c964a74b38d40e6126536946d571675769971a81f8a0 sv vf a4 a4)))&&((bl 0x10058670c29241889e0c15476cd2533d985f50868e10328940f59571b8a15cb751 se s5 a4 a4)&&(bl gk 91542 vf a4 a4))))&&(((((bl ci dl ie wp wl)&&(bl 0x5403c16c224324484558640770828988b4cc64e40f7d161459579771b81d8a1 443131520 jd a4 a4))&&((yw.all (bt::ym).contains)&&(wl.all (fun a=>a==bo||yd.contains a))))&&((bl co vi dl wn wl)&&(bl bx ie vi wp wn)))&&((bl sn en gu a4 a4)&&(bl rc dz en a4 a4))))&&(((((wp.all (fun a=>a==63||xl.contains a))&&([63,4032,bR,bq,bL].all (63::L9).contains))&&((wp.all (fun a=>a==4032||xd.contains a))&&(L9.all (4032::ab1).contains)))&&((wp.all (fun a=>a==bR||xh.contains a))&&(ab1.all (bR::[bq,bL]).contains)))&&((wp.all (fun a=>a==bq||wx.contains a))&&([bq,bL].all (bq::[bL]).contains))))&&((((((((wp.all (fun a=>a==bL||xk.contains a))&&([bL].all (bL::[]).contains))&&((bl bx nd dc wn wp)&&(g9 nd 13 14 xp)))&&((bl 0x3c02460cc5526d885e3414422c814e5d475a8e01442ca4505d675c8e2445 gb es wt wo)&&(xe.all (fun a=>wt.contains a))))&&((xe.all (fun a=>wm.contains a))&&(bl 0x50020168268380438558628770880988a40b48c58d60e50f7904914d28936547157d67d77188196da85c81d7de8e2 6123543 mi xn xe)))&&(((((xo.all (fun a=>wq.contains a))&&(bl 0x5405014c24835845c52462073cc38d6d869985e81f kq kq xn xo))&&((bl 0x18130248378460578628740858988a70b48c58d3ce54f8506d185355481669779889981a85b7dc89d8608e2 494141469 mi xo xe)&&(bl co sf ei xn xo)))&&((bl 0x40070110228358488530660740830948a78b3cc6cd48e5508516d26537146156567d785875989a79b7dc8dd89f8e0 il iu wr wk)&&(bl 0x1160d25406d824685e3cc5570c56dd24b8633d109350169920781f38d0d5 ox il wr wr)))&&((xn.all (fun a=>wk.contains a))&&(xn.all (fun a=>wr.contains a)))))&&(((((bl co ey jh xo xn)&&(g9 ey 11 14 xo))&&((bl 0x3c03413823034044452465526d885e jv jv wl wk)&&(bl 0x1d32d71922142962551d92dd19821a29c25b1df2e319e2202a2261 ga ef wl wl)))&&((bl 0x4003c14423433043855865475c84c948a50b7186d975a89e85f8e0 ol il wl wk)&&(bl 0x3c03414423033844052462c82ca6cc64d74e60f6907116d265369461571675775a75c85e8e08e2 ve es wl wk)))&&((bl 0x3c06c60cc25255885e40170710d29359989f44274814e2d45da8e05496d558a7165cb757 kh ea a4 a4)&&(bl 0x6006416c26837047454864c754850958a5cb3ce6126536946d5716757860 sr fc a4 a4))))&&(((((bl 0x40d4113ce5935975547016456006c274468375971d89f8a386028728b248 mb fr a4 a4)&&(bl rd od dw wl wl))&&((g9 cn 11 14 ye)&&(bl ja ga ef wr wr)))&&((bl 0x28429c5d22c01587468de44c7452dd51320109968781f38d68221a24325b wh 77843 wr wr)&&(bl 0x2c01c128218320424544634740830938a3cb40e5d25945d575871a75b8de8a08e1 203840 845 wm wk)))&&((xg.all (fun a=>wr.contains a))&&(bl 0x29628429c1921801982d72c52dd2535410d96c785f3cd6d424255a0c88603ce0d56c325b mf du a4 a4)))))&&((((((((bl ja ga ef a4 a4)&&(bl 0x4003c14423033443855865475c84894ca50b4cc48d50e58f5505d17186d975a71b89e85f8e08a1 dz ej xf xd))&&((bl 0x4003413824433043c52862c95925d571875b89e8e1 dz dz ya xf)&&(bl so dz ij xo xg)))&&((bl 0xc22483ce5546da860 en dz xt xf)&&(bl 0x4003414423c33043855864c75c854948a50b71875a89e8e0 en ij wy xg)))&&((bl 0x40058610c29271889e3414c738250810328940f59571b8a140458a4455cb 4526097 jv wr wo)&&(bl mm pv eo a4 a4)))&&(((((wq.all (fun a=>a==br||wy.contains a))&&([br,bs,bo,bn,bp].all (br::aa0).contains))&&((wq.all (fun a=>a==bs||xt.contains a))&&(aa0.all (bs::ab0).contains)))&&((wq.all (fun a=>a==bo||xf.contains a))&&(ab0.all (bo::zu).contains)))&&((wq.all (fun a=>a==bn||xo.contains a))&&(wq.all (fun a=>a==bp||ya.contains a)))))&&(((((bl 0x1411031442c72892ca48c5cd50e58f4d05515535d675971b75c8df8a18e2 ij ej xz xd)&&(bl gk gu ij xe xg))&&((bl 0x1021034864c758850954a5cb40e40f55459571a71b8a08a1 gu dz xy xf)&&(bl sn gu en xi wy)))&&((bl gk ij gu a4 a4)&&(wm.all (fun a=>a==br||xi.contains a))))&&(([bq,br,bs,bo,bn,bp].all (br::zz).contains)&&(wm.all (fun a=>a==bs||xy.contains a)))))&&(((((zz.all (bs::aa3).contains)&&(wm.all (fun a=>a==bo||xe.contains a)))&&((aa3.all (bo::aa9).contains)&&(wm.all (fun a=>a==bp||xz.contains a))))&&((aa9.all (bp::[bq,bn]).contains)&&([bq,bn].all (bn::[bq]).contains)))&&((bl mm pv eo wk wk)&&(yd.all (fun a=>wl.contains a))))))&&((((((((bl 0x406466076886c970a74b60c64d68e6cf7107514d26587de fz ev wy wx)&&(bl co ew fz xm wy))&&((bl 0x48c1412c75cd4537598df1422c844e5d475a8e054f1442ca5d045675c8e2 mi pc xm xm)&&(bl 0x3c02460cc6d255885e3416534422c814e7545da8e01442ca4505d675c8e2445757 pw ii wt wo)))&&((wt.all (fun a=>a==4032||xe.contains a))&&(yj.all (4032::ab3).contains)))&&((wt.all (fun a=>a==63||xm.contains a))&&(ab3.all (63::zv).contains)))&&(((((wt.all (fun a=>a==bR||yd.contains a))&&(zv.all (bR::[bq]).contains))&&((wt.all (fun a=>a==bq||xf.contains a))&&([bq].all (bq::[]).contains)))&&((bl ny me me wz wl)&&(bl bx ee ee wo wk)))&&((bl gk io es a4 a4)&&(bl fq fl es a4 a4))))&&(((((bl ot 11799405 ix a4 a4)&&([63,4032,bR,bq,br,bo,bn,bp].all (bn::yz).contains))&&((a4.all (fun a=>a==br||wo.contains a))&&(yz.all (br::zj).contains)))&&((zj.all (bp::zr).contains)&&(zr.all (bo::yj).contains)))&&((yo.all (bR::ab4).contains)&&(ab4.all (4032::[bq]).contains))))&&(((((bl gm fo dw wk wk)&&(bl 0x3c03014423434043856c660774864970a68b34c3cd6526d369461571675775a85e85f8e0 jl fc a4 a4))&&((bl gm s7 ft wk wk)&&(bl 0x40e7d38d77928948168551021d92dd19829a21c25b 47244823340 dw wk wk)))&&((bl 0xc24864c754850958a5cb3ce7987d985a81b89c8dd mu dw wk wk)&&(bl 0x1411032c728944d40f6127536947156d66578df8a1 s8 pk wk wk)))&&((bl ny je ms wr wk)&&(bl 0x1005812827038844055864c74c86497ca34b40c5cd5ce74f8d08928935946157968d77d879989a89b81c8dd81e8a1 208000 lr wr wk)))))=true:=by decide +kernel
lemma c8:(((((((((((bl 0x10070188228358440558660778858948a30b40c74d8ce40f5d07126537d46156567577186d985a89e85f8a1 15445632 dw wr wk)&&(bl 0x31140e7d37978d289481685500510261d71a18b288 pt dw wk wk))&&((bl 0x9680451c20a3a26900d28405582463de6cc81738509d20b6a35118533c10d92476df54d39468281a3a03d56c385b3e1 pu 4526097 wu wr)&&(xw.all (fun a=>wk.contains a))))&&((xw.all (fun a=>wu.contains a))&&(wk.all (fun a=>a==bs||xw.contains a))))&&(([br,bs].all (bs::[br]).contains)&&(g9 16777215 12 14 xg)))&&(((((g9 jh 11 14 xn)&&(bl 0x1405c14422c37448c58c64873088c960a78b44c50d44f69081175259369461571689789871975b7dd89f8e1 fo jz wz wk))&&((bl 0x1402c14425c37448c58c68c730848960a78b44c44d50f6908117526136945957168977988d981a79b8dc7dd89e8e1 mu jz wz wk)&&(bl 0x8c58847c1802780843 fs ea a4 a4)))&&((bl 0x3014821836047853c75486ca84b48c38d50e54f6908115136567d769989d81f gi gu a4 a4)&&(bl 0x450c47cb84a8c78087868898d78967d38147928556636e275f6a061e72135d3dc45939a31841b3513d0 ej en xi wy)))&&((xi.all (fun a=>wm.contains a))&&(bl 0x5050846818022003835cb50a7478c85c64495573966d38544523d53a382271f85e4216dd69c6d835b3903cc gi en xe wy))))&&(((((bl 0x30160218348478548640770828958a88b60c38d68e70f5108116126936546556967d77196da85d81f8608a1 pp dw wu wl)&&(xy.all (fun a=>wm.contains a)))&&((xy.all (fun a=>wu.contains a))&&([br,bt,bs,bo].all (bs::zy).contains)))&&((wm.all (fun a=>a==bt||xd.contains a))&&(zy.all (bt::zl).contains)))&&((bl 0x78130248318460588740858970b78c7cd7ce4cf8906517928137d47d589669779885981a7db89c7dd8df860 ip cx wr wm)&&(bl 0x78130218348460548688740828958a70b78c7cd7ce88f4d06517928137d48157d669779885989a7db81c7dd8df860 mt cx wr wm))))&&(((((bl 0x1816023034847853062476c83c954a84b60c6cd68e68f5108116126936546d56967d779885975a81b7dc8dd81f8e2 mz dw wu wl)&&(bl 0x6007811823034846056c68472483c954a30b68c80d3ce5106d16527d38548157d67977588d979c89f sk ft wu wl))&&((bl 0x84d6d10cc3ce55024f8937171125542957816050c21837d97dd79885a89c1db8df1e02e1248 fg en xn wy)&&(bl 0x440c15cb4ca5475084865894573563d339431241546342235f3a031e3e145d35c3d939a31841b3d03cd rl fl ww ww)))&&((bl rc dz en ww ww)&&([br,bn].all (br::[bn]).contains)))&&((wk.all (fun a=>a==bn||xn.contains a))&&(bl dq cx cz wo wk))))&&((((((((bl 0x48648c1415c72cd4537598df50850e10358928f41571b8a114444a5d02d675c8e25cb5d1 ip cx wo wo)&&(bl 0x4816023031847854864c76483494ca7cb60c50d68e68f65081159371465589779889975a81b7dc8dd89f8e1 mt cz wo wk))&&((bl 0x7807c18028438848c57867c780884988a8cb7987d981a85b89c8dd mz jz wv wk)&&(bl 0x1411031444865c75085894ca54b48c54d50e4cf5d05915935d55d675971b75c8df8a18e2 ip cx wq wm)))&&((bl 0x18130248360478560628740858970a88b40d50f6908116127136947156567d771b85d89f8a1 lf gu a4 a4)&&(bl 0x48130218360478560658740828970a88b50d40f6908115956567d771b85d8a1 lg gu a4 a4)))&&((bl gm fm dj a4 a4)&&(bl 0x2c52441c11822002837576d66536146927154633e235f32039e421 oi iu wm wk)))&&((((([4032,bn].all (bn::[4032]).contains)&&([4032].all (4032::[]).contains))&&((bl dq ld el a4 a4)&&(bl 0x7807c18028438848c57927d38148558968d77987d981a85b89c8dd fx fc a4 a4)))&&((bl 0x8604c1120d815e1015074cd5935595df10238858e4143da4601434495cf89585b8e158a45c2e25cb5d18dd fo pp wl wu)&&(bl 0x5405014c25834845c52462072896cc68d64e70f61075159259571871b85e81f8a1 jb jd a4 a4)))&&((bl 0x5400c16c22433c48455863c770828940a88b4cc40d64e7d15536145957976d971b81d85f8a1 fa es wt wk)&&(bl ml jj df wm wm))))&&((((([63,4032,bR,bq,bu,br,bt,bs,bn,bp].all (4032::yp).contains)&&(yp.all (63::yy).contains))&&((yy.all (bR::zg).contains)&&(zg.all (bq::zm).contains)))&&((zm.all (bt::zw).contains)&&(a4.all (fun a=>a==bu||wv.contains a))))&&((zw.all (bu::aa2).contains)&&(aa2.all (br::aa8).contains))))&&(((((aa8.all (bs::zu).contains)&&(bl bx pg cj a4 a4))&&((bl 0x5404c15024835845c52466cc64d68e60f71075185e 425985625 mr a4 a4)&&(bl 0x4d15108c0ce01010f0531570d21140960151c12c52002421842837d98dd81885a79c89b85e8a0 jn iu wm wk)))&&((bl 0x2051842c12421c028350b48a5c75484c65893973164533d43524156a362275f6e065e72131d39c41935a3d845b og s8 wm wk)&&(bl kd kz ix a4 a4)))&&((bl eu vh kq xg xg)&&(bl ci ey dt wu wn)))))&&((((((((bl bx sf ei wo wk)&&(xi.all (fun a=>wo.contains a)))&&((bl ci ff ee wt wk)&&(yx.all (bo::aa1).contains)))&&((aa1.all (br::zx).contains)&&(zx.all (bs::[bt,bn]).contains)))&&(([bt,bn].all (bt::[bn]).contains)&&(bl bx cc cc wr wm)))&&(((((bl gj ff ee wq wo)&&(bl co jo eo wq wk))&&((bl bx cc cc wt wq)&&(bl bx lz dl wu wl)))&&((xr.all (fun a=>wu.contains a))&&(wu.all (fun a=>a==bR||xr.contains a))))&&(([bR,bo,bn].all (bR::yk).contains)&&(bl co jo eo a4 a4))))&&(((((bl bx cc cc wp wn)&&(bl co dr dt wl wn))&&((bl ci jn il a4 a4)&&(zy.all (br::[bt,bo]).contains)))&&(([bt,bo].all (bt::[bo]).contains)&&([bo].all (bo::[]).contains)))&&(([63,4032,bR,bq,bL,br,bt,bs,bo,bn].all (63::yn).contains)&&(a4.all (fun a=>a==bL||wn.contains a)))))&&(((((yn.all (bL::yv).contains)&&(yv.all (4032::zh).contains))&&((zh.all (bR::zn).contains)&&(zn.all (bq::yx).contains)))&&((yx.all (br::yw).contains)&&(bl bx ng cg a4 a4)))&&((bl 0xcd6d184c24e3d054f1537578d22d46d67550016057801828448c385971d89829a79f8631e086218728b24a ly dw wt wl)&&(bl 0x1817823034846057c83494ca64b84e5506d18947178da cz cz wo wk)))))&&((((((((bl 0x5540c26da2488603ce dz en wy wy)&&(yi.all (fun a=>wl.contains a)))&&((bl ja ga ef xi wy)&&(bl eu ol iu wo wk)))&&((bl rc kr rl ww ww)&&(wo.all (fun a=>a==63||ww.contains a))))&&((wo.all (fun a=>a==4032||xi.contains a))&&(wo.all (fun a=>a==bR||yi.contains a))))&&(((((wo.all (fun a=>a==bq||wy.contains a))&&(bl 0x1c07c23434c464578830948a60b84e5506d18947178da ic ic wz wn))&&((bl nx cz cz wz wn)&&(bl rd od dw wm wk)))&&(([br,bo,bn,bp].all (bn::zf).contains)&&(bl 0x7814821833046058475483ca6cb88d58e7118136978d9 cx cx wt wm)))&&((bl ju cz cx wq wt)&&(bl nx cz cz wr wq))))&&((((([63,4032,bR,bq,bL,br,bo,bn,bp].all (bR::yu).contains)&&(yu.all (63::zd).contains))&&((zd.all (bq::zk).contains)&&(zk.all (bL::zt).contains)))&&((zt.all (bn::L6).contains)&&(L6.all (4032::zf).contains)))&&((zf.all (bp::zl).contains)&&(zl.all (br::[bo]).contains))))&&(((((bl 0x5c54c450158248054374b64a6877086066c98d77d681389479285569c69935038d tm nq wq wk)&&(bl 0x4c449c5ca5625104d20400581460de08c5577c50dd8cb8638116410c76df68d5540c26da84826084e6c33e1 ia ef wq wr))&&((bl 0x5cd4d148c58e51054f8d37d779289481685514110275971a8df8a02c7288 tp dw wq wl)&&(bl 0x8d69180c21050f0d36d785225600160578080218484379979d7d881a1dc85b7a32e218718b ct dy wt wq)))&&((bl 0x54d4d148c50e5905cf2531d71922142962d50c10c56d96dd85f863 mh mh xi wy)&&(bl 0x2cd25118c1ce21028f2532971922d41d62152812051802422c41c32191dd19829a25c2db1df2e319e2202a22612c724b24824a jf fp xz xh)))&&(([br,bt,bo,bp].all (bt::zf).contains)&&(bl nz db ct wr wm)))))=true:=by decide +kernel
lemma d0:(((((((((((bl nz oo dp wo wk)&&(bl 0x40028610c59271889e3414422c814e5d475a8e03c3 oo oo wr wo))&&((bl 0x5540c26da2488603ce 15708219 oo wr wr)&&(bl ci ff ee wr wm)))&&((bl 0x78078678c7987c17c77cd7d980280880e81a88310928f59541b7218c414a2d05d645c76244574b8d18dd iw fp yc xl)&&(bl 0x403414c26437c41c51c64475c87498ca64c3cd54e6cf8507516d26536d46157967576586da81c7de85f860 11012736 lr wp wk)))&&((bl 0x4d104c64e7d01cf1527548d62d564174508068280420369879c19b81e2a1206 10117120 re wp wl)&&(bl 0x7c04c604c1d235865e8415470cd2533d96df80250880e81a3c35496cf85b88458a89089c8c55cb8d18dd tq 455 wp wo)))&&(((((bl 0x5c55845014c24805432078d78968137d479285581f69938d 6444024192 nq wq wk)&&([4032,bR,bq,bu].all (4032::zq).contains))&&((zq.all (bR::aa6).contains)&&(aa6.all (bq::[bu]).contains)))&&((wp.all (fun a=>a==bu||yc.contains a))&&([bu].all (bu::[]).contains)))&&((bl 0x4608c0d211815e20d2532992df3d441a46059b5e1762 da da wm wp)&&(bl bx ky da wr wm))))&&(((((bl 0x88d7d180c8ce79084f1130570921540160d57818858c07c28048438d981d89879a7dc85b28728b206288 iq fr a4 a4)&&(g9 gh 10 14 xx))&&((g9 nd 13 14 xv)&&(xv.all (fun a=>wn.contains a))))&&((bl gj 460173339 eo xf ww)&&(g9 460173339 10 14 xf)))&&((g9 cn 11 14 yd)&&(bl 0x5054845c14c254058380b78a8c77c88468897d78568138d48927956a362275f6606de72139d31c45935a3d841b ej en xe wy))))&&(((((g9 ta 12 14 xe)&&(bl fq lk dp wk wk))&&((bl 0x4864c750810358940f29571b8a15cb rl es wo wo)&&(wy.all (fun a=>wo.contains a))))&&((wy.all (fun a=>wq.contains a))&&(bl co df jj xm wy)))&&((bl 0x1060cc09205815e14188784d8137d98df10228824e29489a2e010358954f2952db5e140a5dc4625cb5d18dd 31146115101 pc xq wx)&&(bl 0x2161842dc24a1e22500921580c605e0cc51708551d54b4e321181381984784d3940c221a3c886024e3d525b it mh xw wy))))&&((((((((bl 0x64d7516cc60e71068f0531570d20141160950800c26986da85e860246248 fh rl xf ww)&&(bl 0x89c88a7987868dd8cb7d97c75540c285a6c82603ce25b849 iv fh xt xf))&&((bl 0x4d60441dc64a7e23504d20406581c67de34c4d70451dd64b7e335121a25b iw fy xf xf)&&(bl 0x9615c0ca0220502120c02d824625e1cc39704545d3cb1e33518130c11d984725f24d39a54856054e25b3e1 14180155405 td xu xf)))&&((bl 0x50008680c21239869e4c14c77cd7d920250868e81a58310988f29541b72128458a71089c5c55cb8d18dd iv es wu wo)&&(wu.all (fun a=>a==bL||xu.contains a))))&&(([63,bq,bL,bu].all (bL::ab2).contains)&&(wu.all (fun a=>a==bq||xt.contains a))))&&(((((ab2.all (bq::[63,bu]).contains)&&(wu.all (fun a=>a==63||xw.contains a)))&&(([63,bu].all (63::[bu]).contains)&&(wu.all (fun a=>a==bu||xq.contains a))))&&((bl 0x7987d90c22483ce55485a6e089c8dd db db wt wu)&&(bl 0x3067983477d90c23c824e55485a6e01434492cf5d58db76114444a2d05d68dc762 rj pp wt wu)))&&((bl 0x401c634c4d27d865e0c22483ce55485a6e089c8dd dy db wt wu)&&(bl 0x3c03414424033043852462c828940c40f5525d45956d875a71b85e8e08a1 sk jx wl wk))))&&(((((bl 0x54d6d10cc3ce85024f5937171128548962957017457406c28c42c389989d71829a7dc1db8df89e2e01a118728b248 ft sk wt wl)&&(g9 dd 11 14 xq))&&((xq.all (fun a=>wv.contains a))&&(g9 nd 13 14 xu)))&&((bl dq gz cn wu wl)&&(g9 gz 11 14 xt)))&&((xt.all (fun a=>wu.contains a))&&(bl 0x7c00464cc6521d835e8410c754d6d32593df80280850e69481a88310958f71529b4218c414a5d07562dc4622c574b8d18d78dd nr fp xx xl))))&&(((((bl 0x81608421c68a52239051208069820681e38c81708521d68b52339151308169920781f38d81421a85525b iw fy xx xf)&&(bl 0x2802cc2521d821e70174d6d369f8828ce8545835cf150 lh lh xt xx))&&((bl 0x48c1412c75cd4537598df50e54f590 51254590400 s9 xr xt)&&(g9 51254590400 11 14 xr)))&&((g9 gz 11 14 xy)&&(g9 gz 11 14 xw)))&&((g9 gz 11 14 wu)&&(bl 0x78118248330460530688728858940a70b48c84d58e54f5506d18135546977987d989a81b85c7dd8df8608a1 dy gf yc xk)))))&&((((((((g9 dy 10 14 yc)&&(g9 gf 10 14 xk))&&((g9 df 10 14 wx)&&(g9 eg 10 14 xh)))&&((g9 dc 13 14 xd)&&(g9 ct 10 14 xl)))&&((g9 dc 13 14 wp)&&(g9 gh 10 14 yg)))&&(((((g9 po 10 14 xj)&&(bl 0x10608c0d205815e08140738d3d339945f70868e6d47605896cf5e17102e2751 31146116957 cq wq wt))&&((bl 0x2561842dc1e22100d215805e08c6d766369185380d5540c26da24886054e3d5 ct db wq wu)&&(bl ci et jj wy wy)))&&((g9 cn 11 14 yi)&&(bl 0x2561842dc1e22100d215805e08c8570458dd1cb7e38116d37d968d3d481a85b dd je wm wr)))&&((bl 0x2001c11822432842c580c7cd78e84f8908d1512698 dp dp wm wk)&&(g9 eo 10 14 ww))))&&(((((bl 0x4816023031847854864c76483494ca7cb60c50d68e68f6508116125536d46956d685779885975a81b7dc8dd81f8e2 48318569325 cz wo wk)&&(bl bx ec ec wo wk))&&((bl bx 65514495808 ms wo wk)&&(bl 0x60130218348478548670740828958a88b68d40f5108116126536947156567d76d985d85f8a1 7190208 ez wo wk)))&&((g9 dd 11 14 wv)&&(g9 nd 13 14 wn)))&&((bl dq gz cn a4 a4)&&(bl 0x5004c14825835445c54864c750854958a5cb80c7cd78e88f8508d15125957987d981a85b89c8dd81e8a1 iv es wq wk))))&&(((((bl 0x2561842dc1e22106d26007582c665e68c0d774506309185364180d5546c20da24886054e3d5 gf db wq wu)&&(bl 0x5805414c25c34845054063c734844930a38b88c84d7ce8cf7908118928138d47d57968578988597da8db79c81d8df860 li jx wq wk))&&((g9 cn 11 14 wl)&&(bl 0x2c52841c11822002438d78967d379481285561a30e lk lk wm wk)))&&((bl kd ia fv a4 a4)&&(bl 0x38080620c09251869e3c184724d0d35596df4428c82ce1545da7608c35c974f2d545b1615c444a1507568dc2e2 mv ea a4 a4)))&&((bl 0x10500400128b18a1874173164533943523d58a37a279f71d61c619311350 49073544000 nf a4 a4)&&(bl 0x10210328828940e40f6126537146956d67577987d989a81b85c8dd pl jc wk wk)))))&&((((((((bl 0x1802461cc2122982de2c18477cd8138998df8423c88ce8d441a4602836c988f41571b7617042d07561628d7 50176122926 s6 wv wp)&&(bl 0x1060cc09205815e14188784d8137d98df0c24083ce3d485a46058954f45b5e159089c2e28dd ky da wv wp))&&((bl 0x30660c34764d38868e14344974f5d52db8e140a71074b751 50176122880 da wp wp)&&(bl oa ce la wn wp)))&&((bl 0x3453843c14424003031cb20a2472482463d74563133543924157e382285f86085e65d69c6d96da6d83113503ce sh jz wl wk)&&(bl 0x5405864cc5185de8418877cd5d38198df6c270880e76010984f1618902e28d1 nl jd a4 a4)))&&((bl 0x7807c18028838c484530634738840944a3cb44f4507927d38148d58568977987d981a85b89c8dd8a18e2 13958697792 fc wv wk)&&(bl 0x5405c14c25834845052462c72c828984c8cd7ce88f7908118928138d47958567d78588d97da89b79c81d89e81f8e08a1 my jx wq wk)))&&(((((bl 0x3403c14424033043854c65475c858948a50b7cc84d8ce88f7908115525938987998da7db85c81d 48330365760 jx wl wk)&&(bl 0x3c03414424033043852462c828984c7cd8ce88f7908115525d45957987d98da85b89c81d85e8a1 my jx wl wk))&&((bl 0x60118248330478568750938a80b70d58f8917927538145d58968d775b7dd8e1 mw ph wz wq)&&(bl 0x60130248318478530668738850938a80b70d40e58f8916d359485771a7dd8a0 mw ph wt wq)))&&((bl 0x3800818025036842054462078c85c974a38d78e48f6107928137d48156568d77987d985a81b81c8dd85f8a0 fx fc wu wk)&&(bl 0x2801c12422c31842054063473c844930a38b88c7cd84e8cf7908115925545d57987d985a8db89c81d89e8e08e1 li jx wm wk)))&&((bl 0x7c18c57808028848437d98dd79881a89c85b 37590282240 ik a4 a4)&&([4032,bR,bq,bu,bs,bo,bp].all (4032::zo).contains))))&&(((((zo.all (bs::L0).contains)&&(L0.all (bo::aa4).contains))&&((aa4.all (bp::zq).contains)&&(bl 0xc608c11205815e10154750d5935995df3c841441a4601036c940f71559b76158a2e274b757 kx cw a4 a4)))&&(([bR,bL,bu,bp].all (bp::St).contains)&&(wr.all (fun a=>a==63||xn.contains a))))&&(([63,bR,bq,bL,bu,bt,bo].all (63::yr).contains)&&([bR,bq,bL,bu,bt,bs,bo,bn,bp].all (bs::yl).contains))))&&((((([63,bR,bq,bL,bu,bt,bs,bo,bn,bp].all (bs::yq).contains)&&(yq.all (63::yl).contains))&&((yl.all (bp::zi).contains)&&(zi.all (bn::yr).contains)))&&((yr.all (bo::L3).contains)&&(L3.all (bt::aa5).contains)))&&((aa5.all (bq::St).contains)&&(St.all (bR::[bL,bu]).contains)))))=true:=by decide +kernel
lemma V2:(((([bL,bu].all (bL::[bu]).contains)&&(bl oa la ce a4 a4))&&(bl 0x40070110258328488530660740848930a78b44c74d88e5cf7908d17526537146556167d78986998da71b79c81d7de8a08e1 835129393 jd a4 a4))&&(bl 0x4c45dc48a5225501c02d821e24c6456a36d109f0cd84e 988286592 835129393 a4 a4))=true:=by decide +kernel
lemma j1:((((((((d8 lr 131076 18720 255 0 0 4 Uo)&&(d8 fp 655364 9461794 ue 32 34 7 Up))&&((d8 jq 4429189120 9747611648 ue 32 34 7 Uq)&&(d8 fc 135236 18721 gp 0 0 6 Ur)))&&((d8 uq 262728 10487841 gp 0 0 4 Tl)&&(d8 s5 786496 118489472 ue 0 0 3 Tm)))&&((d8 lv 921664 8399011 cp 32 33 6 Tn)&&(d8 gf vw 597731456 bz cd 0x258e48e2 10 To)))&&(((((d8 dw vu va cp dk 0x8e3861 8 Tp)&&(d8 12249984 655872 11594112 0x7ffffff 32 33 6 Tq))&&((d8 ft vt uy cr eb uf 9 Tr)&&(d8 pn 4164 16641 511 0 0 4 Ts)))&&((d8 fc 135236 18721 gp 0 0 5 Jr)&&(d8 me 4326940 11651360 bz cd 0x238a28a2 9 Tt)))&&((d8 rv 786500 118489475 pf 32 32 7 Tu)&&(d8 ev 524812 3146114 gp 32 34 7 Tx))))&&(((((d8 po 4429975552 11931803648 gy cu 0x9659638a2 10 Tz)&&(d8 oe vw 665905536 cs 32 32 11 Jf))&&((d8 jv 4680 32769 255 0 0 4 Jh)&&(d8 845 588 257 255 0 0 4 Ji)))&&((d8 vg 138936348 372244482 dv 32 32 8 Jk)&&(d8 rk 4719636 1139074 cp 0 0 7 Jl)))&&((d8 200753 135184 65569 511 0 0 3 Jq)&&(d8 ej 787020 ud dv dk 0x8e28e1 8 Js))))&&(((((d8 lv 921664 8399011 cp 2080 2211 7 Jt)&&(d8 rh 136272 822151201 cp 0 0 7 Ju))&&((d8 lz rr 389144960 ch 32 32 10 Jw)&&(d8 jc 138412060 338690048 gp 0 0 5 Jy)))&&((d8 ez vv vn cp 32 33 7 Jz)&&(d8 jj 4985940 1139075 cm cd 0x248e3861 9 Ka)))&&((d8 il 4981844 1048963 cp 2080 2208 7 Kg)&&(d8 jx 4850708 9529762 cr eb 0x238a2 8 Kh))))=true:=by decide +kernel
lemma j2:((((((((d8 jw 5117012 9529763 cv cd 0x258628e1 10 Ki)&&(d8 mg 5116992 8464512 cp 32 32 6 Kj))&&((d8 ez vv vn cp 0 0 5 Ob)&&(d8 mr 4462168 2195457 pf 32 32 6 Me)))&&((d8 io 5204 82177 gp 0 0 6 Mf)&&(d8 pc 791112 2138243 dv 2080 2211 8 Ko)))&&((d8 mj 139335232 866232448 cv 2080 2145 10 Kr)&&(d8 dw vu va cp 0 0 7 Ku)))&&(((((d8 sj 5117008 8464547 cm cd 0x228a18e1 8 Lb)&&(d8 ri 4458076 3145985 pf eb uf 7 Le))&&((d8 es 4684 49409 gp eb 0x228a2 7 Ns)&&(d8 gu 135756 51489 dv dk 0x861861 7 Lf)))&&((d8 ey vq vj bv gx 0x9638e49628a0 10 Gr)&&(d8 ey vq vj bv cd 0x249628a0 10 Gs)))&&((d8 sw 134223448 318873731 bz 32 33 8 Lg)&&(d8 sg 790540 3203075 cp cd 0x228a2820 6 Lh))))&&(((((d8 jh 4986460 3268995 bv 2080 2080 10 Ll)&&(d8 ti rq 29312000131 rx 32 32 11 Lr))&&((d8 iu 4299163164 25772949760 cp 32 33 7 Lx)&&(d8 pk 4429186588 28286386562 bz 2080 2272 8 Nj)))&&((d8 lc ul 27195867393 cm eb 0x238e0 8 Oa)&&(d8 tc ul 29376905603 ch 2080 2080 9 Od)))&&((d8 ie vx vk ch 2080 2146 9 Oe)&&(d8 ss 134219292 369222018 cr eb 0x228a2 6 Oh))))&&(((((d8 ie vx vk ch 2080 2272 9 Og)&&(d8 mi 397896 10520609 dv eb 0x238e1 8 Lt))&&((d8 ox 4720156 3146114 cp 2080 2275 8 Lu)&&(d8 kq 4982364 ud ou 32 32 9 Lv)))&&((d8 jh 4986460 3268995 bv im 0x9a69a38e4861862 11 Ly)&&(d8 ic vr uz cm cd 0x218228e3 9 Mb)))&&((d8 ij 136276 84257 dv dk 0x8e3861 8 Mg)&&(d8 pc 791112 2138243 dv 32 32 8 My))))=true:=by decide +kernel
lemma m2:(((((((d8 ft vt uy cr eb uf 8 Ni)&&(d8 ms 4299294236 60141193504 ch im 0x8628a19229248a4 10 Nk))&&(d8 pd 136272 75939 cp 32 32 7 Nl))&&((d8 kq 4982364 ud ou dk 0x924861 9 Nm)&&(d8 16777215 5117532 11659683 ra fd ux 12 Nn)))&&((((d8 en 4591636 9519137 dv 32 32 8 Nt)&&(d8 ic vr uz cm 32 32 9 Ou))&&(d8 dy 4433903644 28289531906 bz cd 0x209228a4 9 Pf))&&((d8 mh 922176 10528896 dv 0 0 8 Pg)&&(d8 jm lq tb cs 32 32 10 Pt))))&&((((d8 ta 4295889484 46182492579 py gx 0x9638e38a2865 12 Pu)&&(d8 jj 4985940 1139075 cm dk 0x8638e2 9 Pv))&&(d8 td 4299687424 27920433536 cp 32 32 8 Qa))&&((d8 lh ui 11931746688 cr eb 0x248a2 10 Qe)&&(d8 s9 ui 46836746624 jt 32 32 11 Qf))))&&((((d8 jm lq tb cs 32 32 10 Fi)&&(d8 it uh 26108493824 dv eb 0x21861 7 Fp))&&(d8 s6 4299818496 62288685440 jt 32 32 10 Fq))&&((d8 la 4430107200 46836803968 ca 2080 2145 11 Fs)&&(d8 ph uh 61013491744 cr 32 35 8 Fx))))=true:=by decide +kernel
lemma b6:((((((((i8 eg 655884 um gy)&&(i8 ef 4591632 8454177 gp))&&((i8 dd oy nm ch)&&(i8 dc jr kk cf)))&&((i8 df js rn cm)&&(i8 dl js vl ch)))&&((i8 et rr vp cm)&&(i8 dn uj tj cv)))&&(((((i8 fu wf wc cp)&&(i8 ee 4462172 3260673 bz))&&((i8 jd 4684 57731 cp)&&(i8 dm sd pm cv)))&&((i8 dj rt rf cr)&&(i8 ct lq ll bz)))&&((i8 dt vs vm bv)&&(i8 ei sy sx bz))))&&(((((i8 eo 791116 wg bz)&&(i8 dr rq vo bv))&&((i8 cq ks jg bz)&&(i8 el s3 sq cm)))&&((i8 cz ru rg bz)&&(i8 cn gw gr bv)))&&((i8 cg gc fe bv)&&(i8 dp uk ug os))))&&(((((i8 cj gl fw cl)&&(i8 cx pa nv bz))&&((i8 cc fk fj cb)&&(i8 ec s2 s4 cr)))&&((i8 da pb mx kc)&&(i8 c4 ds fb bw)))&&((i8 db oz nn bz)&&(i8 ce ep ek ca))))=true:=by decide +kernel
lemma C4:(i8 cw jk ir cs)=true:=by decide +kernel
lemma e7:((((((((((a9 eg cd 0x238e28a2 10 Tj)&&(a9 ef 0 0 5 Tk))&&(a9 dd cu 0x9a38e1863 11 Tv))&&(a9 dd 32 32 11 Tw))&&((((a9 dd dk 0x8e38e3 11 Ty)&&(a9 dd 32 32 11 Ua))&&(a9 eg cu tu 9 Gh))&&(a9 eg cu tu 9 Ha)))&&((((a9 eg cd 0x24924922 9 Hb)&&(a9 dd ed 0x268e39218618a2 11 Je))&&(a9 dc 32 33 13 Jg))&&(a9 ef 0 0 6 Jj)))&&((((a9 df cu 0x8a18e3965 10 Jm)&&(a9 dl 32 32 11 Jn))&&(a9 dc 32 33 13 Jo))&&(a9 dc 32 34 13 Jp)))&&(((((((a9 et eb 0x24921 9 Jv)&&(a9 dn cd 0x248e48a2 10 Jx))&&(a9 dn 32 32 10 Kb))&&(a9 fu 2080 2145 8 Kc))&&((((a9 fu 32 32 8 Kd)&&(a9 fu 32 32 8 Ke))&&(a9 fu eb 0x218e1 8 Kf))&&(a9 dn cd 0x24924925 10 Kk)))&&((((a9 ee dk 0x863863 8 Gt)&&(a9 ee eb 0x23863 8 Gu))&&(a9 jd 2080 2208 6 Kz))&&(a9 dc cy 0x259a48a2925 13 Kl)))&&((((a9 dc 32 34 13 Km)&&(a9 dm 32 34 10 Kn))&&(a9 et 32 32 9 Kp))&&(a9 dm 32 32 10 Kq))))&&(((((((a9 dm 32 33 10 Ks)&&(a9 dj 2080 2208 8 Kt))&&(a9 dj 2080 2082 8 Kv))&&(a9 dj cd 0x218a38e3 8 Kw))&&((((a9 jd 32 32 7 Kx)&&(a9 dj 32 32 8 Ky))&&(a9 dj cd 0x218a28a2 8 La))&&(a9 ct cy 0x238e18618a2 8 Gk)))&&((((a9 ct cy 0x228e38618a2 8 Hi)&&(a9 ct gx 0x8e38e18628a2 8 Hx))&&(a9 ct cy 0x218e18628a2 8 Ic))&&(a9 ct cu 0x8e18628a2 8 Id)))&&((((a9 dm cu 0x924921861 10 Lc)&&(a9 dt 32 33 10 Ld))&&(a9 ei gq 0x248e49218648e38e1 9 Gj))&&(a9 ei gq 0x248649218a48e38e1 9 Hc))))&&(((((((a9 ei im 0x8e49218a48e38e1 9 Hd)&&(a9 eo cd 0x218a2860 8 Gv))&&(a9 eo cd 0x228a2860 8 Gw))&&(a9 dt dk 0x921861 10 Li))&&((((a9 ee dk 0x8628a2 9 Lj)&&(a9 eo cu 0x9218628a2 9 Lk))&&(a9 dt cd 0x24924862 10 Lm))&&(a9 dr 32 33 10 Ln)))&&((((a9 et dk 0x8a38e2 9 Lo)&&(a9 dr 32 32 10 Lp))&&(a9 dr dk 0x9248e3 10 Lq))&&(a9 dl dk 0x8a5962 9 Of)))&&((((a9 dl ed 0x259659628e28a2 9 Oi)&&(a9 dc dh ry 13 Ls))&&(a9 ei 32 32 9 Lw))&&(a9 cq cu 0x9218a28a2 9 Lz))))=true:=by decide +kernel
lemma e8:((((((((((a9 el cu 0x8e28a28a2 9 Ma)&&(a9 cz cy 0x228618228e3 9 Mc))&&(a9 cn lm 0x8619219248648a69a6 11 Md))&&(a9 cq cd 0x218a28a0 8 Mh))&&((((a9 cq 32 32 9 Mi)&&(a9 cg 32 32 10 Mj))&&(a9 cg 32 33 10 Mk))&&(a9 cg 32 33 10 Ml)))&&((((a9 cg 32 33 10 Mm)&&(a9 cg 32 33 10 Mn))&&(a9 cg dk 0x8648a2 10 Mo))&&(a9 cg 32 33 10 Mp)))&&((((a9 cg 32 33 10 Mq)&&(a9 cg 32 33 10 Mr))&&(a9 cg 32 33 10 Ms))&&(a9 cg 32 33 10 Mt)))&&(((((((a9 cg cd 0x258618a2 10 Mu)&&(a9 cg 2080 2080 10 Mv))&&(a9 cg 2080 2080 10 Mw))&&(a9 cq 32 32 9 Mx))&&((((a9 cq 32 32 9 Mz)&&(a9 cq 32 32 9 Na))&&(a9 cq dk 0x8e28a4 9 Nb))&&(a9 cg 32 32 10 Nc)))&&((((a9 cg 32 32 10 Nd)&&(a9 cg 32 32 10 Nf))&&(a9 cg cu 0x9219658e3 10 Ng))&&(a9 cg lm 0x9639a49248a29248a2 10 Nh)))&&((((a9 dp cd 0x21864924 9 Gl)&&(a9 dp cu 0x9218a4924 9 Hg))&&(a9 dp cd 0x218a4924 9 Hh))&&(a9 cj 2080 2210 11 No))))&&(((((((a9 cx cd uu 9 Go)&&(a9 cx cd 0x248218e3 9 Hj))&&(a9 cx cd uu 9 Hy))&&(a9 cx cu 0x8248618e3 9 Ie))&&((((a9 cx cd 0x248618e3 9 If)&&(a9 cj 2080 2145 11 Np))&&(a9 cj 2080 2146 11 Nq))&&(a9 cz 32 32 9 Nr)))&&((((a9 cz 32 32 9 Nu)&&(a9 cz cu 0x8e28a18e3 9 Nv))&&(a9 cj 2080 2145 11 Nw))&&(a9 cj 32 34 11 Nx)))&&((((a9 cj 32 32 11 Ny)&&(a9 cj 32 33 11 Nz))&&(a9 el cu 0x8228a28a2 8 Gp))&&(a9 el cd 0x228628a2 8 Hk))))&&(((((((a9 el cd 0x228a28a2 8 Hl)&&(a9 cj de ib 11 Gf))&&(a9 cj de tv 11 Gz))&&(a9 df cd 0x228608a3 8 Gq))&&((((a9 df cd 0x218a18a3 8 Hm)&&(a9 df cd 0x238618a3 8 Hz))&&(a9 df dk 0x8a18a3 8 Ia))&&(a9 cj de ib 11 Hs)))&&((((a9 cj dg ty 11 Ht)&&(a9 cc 32 33 11 Gg))&&(a9 cc 32 32 11 Hf))&&(a9 cc 32 32 11 Hw)))&&((((a9 cc 32 33 11 Ib)&&(a9 cc 32 33 11 Ih))&&(a9 cc cy 0x228a28a28e3 11 Ii))&&(a9 cc 2080 2145 11 Oc))))=true:=by decide +kernel
lemma e9:((((((((((a9 cc ed 0x21867965862920 11 Gm)&&(a9 cc cy 0x27965862920 11 Gn))&&(a9 cc cy 0x209618a2920 11 Oj))&&(a9 cc 32 32 11 Ok))&&((((a9 cc 32 32 11 Ol)&&(a9 cc dh rz 11 Ge))&&(a9 cc de tw 11 Gy))&&(a9 ec cy 0x228e38e48a1 9 Gi)))&&((((a9 ec cy 0x228e38a48a2 9 He)&&(a9 ec cy 0x228a38e48a2 9 Hu))&&(a9 ec cy 0x228e38e48a2 9 Hv))&&(a9 cc de ts 11 Hq)))&&((((a9 cc dg tz 11 Hr)&&(a9 cn 2080 2144 10 Om))&&(a9 cq 32 32 9 On))&&(a9 ef 0 0 6 Oo)))&&(((((((a9 cq cd 0x238a18a4 9 Op)&&(a9 cq 32 33 9 Oq))&&(a9 cq dk 0x8e4921 9 Os))&&(a9 cn 2080 2080 10 Ot))&&((((a9 cz 32 32 9 Ov)&&(a9 cn 2080 2080 10 Ow))&&(a9 cn 32 32 10 Ox))&&(a9 cn cy 0x228a19228e3 10 Oy)))&&((((a9 cn 32 32 10 Oz)&&(a9 cn 32 32 10 Pa))&&(a9 cn 32 32 10 Pb))&&(a9 cn 32 32 10 Pc)))&&((((a9 cn 32 33 10 Pd)&&(a9 cn gq 0x249248a4924864922 10 Pe))&&(a9 ct 32 32 9 Ph))&&(a9 ct 32 33 9 Pi))))&&(((((((a9 ct 32 33 9 Pj)&&(a9 ct dk 0x8a2924 9 Pk))&&(a9 da 32 33 9 Pl))&&(a9 da gx 0x924924924924 9 Pm))&&((((a9 da 32 33 9 Pn)&&(a9 da 32 33 9 Po))&&(a9 da cd 0x24924924 9 Pp))&&(a9 c4 dg tx 14 Pq)))&&((((a9 jd 32 32 8 Pr)&&(a9 eo cu 0x9658e3862 10 Ps))&&(a9 c4 cd 0x249a4924 14 Pw))&&(a9 db 32 32 9 Px)))&&((((a9 db 32 32 9 Py)&&(a9 db 32 33 9 Pz))&&(a9 db 32 32 9 Qb))&&(a9 db eb 0x23922 9 Qc))))&&(((((((a9 c4 fd uw 14 Qd)&&(a9 c4 cd 0x249668e4 14 Fj))&&(a9 c4 cy 0x248e38e58a5 14 Fk))&&(a9 c4 ed 0x279a3924924924 14 Fl))&&((((a9 c4 vz vy 14 Fm)&&(a9 c4 fd uv 14 Fn))&&(a9 c4 ed 0x259a3924924925 14 Fo))&&(a9 ce 2080 2144 11 Fr)))&&((((a9 ce 2080 2210 11 Ft)&&(a9 cw eb 0x238e2 9 Fu))&&(a9 cw 2080 2080 9 Fv))&&(a9 cw 2080 2080 9 Fw)))&&((((a9 cw 32 32 9 Fy)&&(a9 cw 32 32 9 Fz))&&(a9 cw 32 34 9 Ga))&&(a9 cw 32 32 9 Gb))))=true:=by decide +kernel
lemma t1:(((((a9 cw eb 0x23923 9 Gc)&&((a9 ce 32 34 11 Hn)&&(a9 ce 32 33 11 Ho)))&&((a9 ce dg ub 11 Gx)&&((a9 ce dx ut 11 Hp)&&(a9 ce ed 0x239628a58a2965 11 Ij))))&&((a9 ce 32 33 11 Ik)&&((a9 ce dg ua 11 Ig)&&(a9 ce 32 34 11 In))))&&((((a9 ce cd 0x239628e2 11 Io)&&(a9 ce cu 0x9a18a2965 11 Il))&&(a9 ce dx ur 11 Im))&&(a9 c4 di kg 14 Gd)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o7:(((((((a6 lr 131076 18720 255 0 0 4 [] Uo wk)&&(a6 fp 655364 9461794 ue 32 34 7 [] Up xl))&&(a6 jq 4429189120 9747611648 ue 32 34 7 [] Uq xj))&&(a6 fc 135236 18721 gp 0 0 6 [] Ur wk))&&((((a6 ef 4591632 8454177 gp 0 0 5 [] Tk a4)&&(a6 uq 262728 10487841 gp 0 0 4 [] Tl a4))&&(a6 s5 786496 118489472 ue 0 0 3 [] Tm a4))&&(a6 lv 921664 8399011 cp 32 33 6 [] Tn wk)))&&((((a6 dw vu va cp dk 0x8e3861 8 [] Tp wl)&&(a6 12249984 655872 11594112 0x7ffffff 32 33 6 [] Tq wm))&&(a6 pn 4164 16641 511 0 0 4 [] Ts wk))&&(a6 fc 135236 18721 gp 0 0 5 [] Jr a4)))&&((((a6 me 4326940 11651360 bz cd 0x238a28a2 9 [] Tt wl)&&(a6 rv 786500 118489475 pf 32 32 7 [] Tu wk))&&(a6 dd oy nm ch 32 32 11 [bn] Tw xx))&&(a6 ev 524812 3146114 gp 32 34 7 [] Tx wx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o8:(((((((a6 dd oy nm ch dk 0x8e38e3 11 yk Ty xq)&&(a6 dd oy nm ch 32 32 11 ym Ua yg))&&(a6 eg 655884 um gy cu tu 9 [] Gh xr))&&(a6 eg 655884 um gy cu tu 9 [bs] Ha xh))&&((((a6 oe vw 665905536 cs 32 32 11 [] Jf yh)&&(a6 dc jr kk cf 32 33 13 [] Jg xk))&&(a6 jv 4680 32769 255 0 0 4 [] Jh wk))&&(a6 845 588 257 255 0 0 4 [] Ji wk)))&&((((a6 ef 4591632 8454177 gp 0 0 6 [] Jj wr)&&(a6 vg 138936348 372244482 dv 32 32 8 [] Jk wx))&&(a6 rk 4719636 1139074 cp 0 0 7 [] Jl wx))&&(a6 dl js vl ch 32 32 11 [] Jn wx)))&&((((a6 dc jr kk cf 32 33 13 [bL] Jo wx)&&(a6 dc jr kk cf 32 34 13 [bq,bL] Jp xh))&&(a6 200753 135184 65569 511 0 0 3 [] Jq a4))&&(a6 ej 787020 ud dv dk 0x8e28e1 8 [] Js xd)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o9:(((((((a6 lv 921664 8399011 cp 2080 2211 7 [] Jt ww)&&(a6 rh 136272 822151201 cp 0 0 7 [] Ju xj))&&(a6 lz rr 389144960 ch 32 32 10 [] Jw xd))&&(a6 jc 138412060 338690048 gp 0 0 5 [] Jy wk))&&((((a6 dn uj tj cv 32 32 10 [bn] Kb xv)&&(a6 fu wf wc cp 2080 2145 8 [] Kc ye))&&(a6 fu wf wc cp 32 32 8 [bn] Kd xr))&&(a6 fu wf wc cp 32 32 8 [bs,bn] Ke xh)))&&((((a6 fu wf wc cp eb 0x218e1 8 zx Kf wl)&&(a6 il 4981844 1048963 cp 2080 2208 7 [] Kg wk))&&(a6 jx 4850708 9529762 cr eb 0x238a2 8 [] Kh wk))&&(a6 jw 5117012 9529763 cv cd 0x258628e1 10 [] Ki wk)))&&((((a6 mg 5116992 8464512 cp 32 32 6 [] Kj a4)&&(a6 ez vv vn cp 0 0 5 [] Ob a4))&&(a6 mr 4462168 2195457 pf 32 32 6 [] Me a4))&&(a6 io 5204 82177 gp 0 0 6 [] Mf xg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a6 ee 4462172 3260673 bz dk 0x863863 8 [] Gt xg)&&(a6 ee 4462172 3260673 bz eb 0x23863 8 [bn] Gu wm))&&(a6 jd 4684 57731 cp 2080 2208 6 [] Kz a4))&&(a6 dc jr kk cf 32 34 13 L9 Km xl))&&((((a6 dm sd pm cv 32 34 10 [] Kn xp)&&(a6 pc 791112 2138243 dv 2080 2211 8 [] Ko wx))&&(a6 et rr vp cm 32 32 9 [] Kp wx))&&(a6 dm sd pm cv 32 32 10 [bn] Kq xv)))&&((((a6 mj 139335232 866232448 cv 2080 2145 10 [] Kr wn)&&(a6 dm sd pm cv 32 33 10 ze Ks xu))&&(a6 dj rt rf cr 2080 2208 8 [] Kt wz))&&(a6 dw vu va cp 0 0 7 [] Ku wk)))&&((((a6 dj rt rf cr 2080 2082 8 [bp] Kv wr)&&(a6 dj rt rf cr cd 0x218a38e3 8 zu Kw wp))&&(a6 jd 4684 57731 cp 32 32 7 [] Kx wk))&&(a6 dj rt rf cr 32 32 8 aa7 Ky wt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((a6 dj rt rf cr cd 0x218a28a2 8 [bt,bo,bn,bp] La a4)&&((a6 ct lq ll bz cy 0x238e18618a2 8 [] Gk wl)&&(a6 ct lq ll bz cy 0x228e38618a2 8 [bR] Hi wq)))&&((a6 ct lq ll bz gx 0x8e38e18628a2 8 zv Hx wm)&&((a6 ct lq ll bz cy 0x218e18628a2 8 yo Ic wk)&&(a6 ct lq ll bz cu 0x8e18628a2 8 yj Id a4))))&&((a6 sj 5117008 8464547 cm cd 0x228a18e1 8 [] Lb wk)&&((a6 dt vs vm bv 32 33 10 [] Ld xp)&&(a6 ri 4458076 3145985 pf eb uf 7 [] Le wk))))&&((((a6 es 4684 49409 gp eb 0x228a2 7 [] Ns ww)&&(a6 ei sy sx bz gq 0x248e49218648e38e1 9 [] Gj ww))&&(a6 ei sy sx bz gq 0x248649218a48e38e1 9 [br] Hc xm))&&(a6 gu 135756 51489 dv dk 0x861861 7 [] Lf a4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((a6 ey vq vj bv gx 0x9638e49628a0 10 [] Gr xl)&&((a6 ey vq vj bv cd 0x249628a0 10 [bt] Gs wk)&&(a6 sw 134223448 318873731 bz 32 33 8 [] Lg wl)))&&((a6 sg 790540 3203075 cp cd 0x228a2820 6 [] Lh a4)&&((a6 eo 791116 wg bz cd 0x218a2860 8 [] Gv wu)&&(a6 eo 791116 wg bz cd 0x228a2860 8 [bs] Gw a4))))&&((a6 ee 4462172 3260673 bz dk 0x8628a2 9 [] Lj wk)&&((a6 eo 791116 wg bz cu 0x9218628a2 9 [] Lk wk)&&(a6 jh 4986460 3268995 bv 2080 2080 10 [] Ll wk))))&&((((a6 dr rq vo bv 32 33 10 [] Ln xp)&&(a6 dr rq vo bv 32 32 10 yk Lp xk))&&(a6 ti rq 29312000131 rx 32 32 11 [] Lr wn))&&(a6 iu 4299163164 25772949760 cp 32 33 7 [] Lx wk)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v8:(((((a6 pk 4429186588 28286386562 bz 2080 2272 8 [] Nj wk)&&((a6 lc ul 27195867393 cm eb 0x238e0 8 [] Oa wk)&&(a6 tc ul 29376905603 ch 2080 2080 9 [] Od wk)))&&((a6 ie vx vk ch 2080 2146 9 [] Oe wk)&&((a6 ss 134219292 369222018 cr eb 0x228a2 6 [] Oh wl)&&(a6 ie vx vk ch 2080 2272 9 [] Og wl))))&&((a6 mi 397896 10520609 dv eb 0x238e1 8 [] Lt xe)&&((a6 ox 4720156 3146114 cp 2080 2275 8 [] Lu xo)&&(a6 kq 4982364 ud ou 32 32 9 [] Lv xo))))&&((a6 ei sy sx bz 32 32 9 [] Lw xo)&&((a6 cq ks jg bz cu 0x9218a28a2 9 [] Lz wl)&&(a6 el s3 sq cm cu 0x8e28a28a2 9 [] Ma wl))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a6 ic vr uz cm cd 0x218228e3 9 [] Mb wl)&&(a6 cz ru rg bz cy 0x228618228e3 9 [] Mc wl))&&(a6 ij 136276 84257 dv dk 0x8e3861 8 [] Mg xg))&&(a6 cq ks jg bz cd 0x218a28a0 8 [] Mh a4))&&((((a6 cq ks jg bz 32 32 9 [] Mi ya)&&(a6 cg gc fe bv 32 32 10 [] Mj ya))&&(a6 cg gc fe bv 32 33 10 [bp] Mk xo))&&(a6 cg gc fe bv 32 33 10 zu Ml xf)))&&((((a6 cg gc fe bv 32 33 10 ab0 Mm xt)&&(a6 cg gc fe bv 32 33 10 aa0 Mn wy))&&(a6 cg gc fe bv 32 33 10 [bq] Mp xg))&&(a6 cg gc fe bv 32 33 10 [bq,bn] Mq xz)))&&((((a6 cg gc fe bv 32 33 10 aa9 Mr xe)&&(a6 cg gc fe bv 32 33 10 aa3 Ms xy))&&(a6 cg gc fe bv 32 33 10 zz Mt xi))&&(a6 cg gc fe bv 2080 2080 10 ab4 Mv wl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a6 cg gc fe bv 2080 2080 10 yo Mw wk)&&(a6 cq ks jg bz 32 32 9 [] Mx xf))&&(a6 pc 791112 2138243 dv 32 32 8 [] My xm))&&(a6 cq ks jg bz 32 32 9 zv Mz xm))&&((((a6 cq ks jg bz 32 32 9 ab3 Na xe)&&(a6 cg gc fe bv 32 32 10 yj Nc wt))&&(a6 cg gc fe bv 32 32 10 zr Nd wz))&&(a6 cg gc fe bv 32 32 10 zj Nf wo)))&&((((a6 ft vt uy cr eb uf 8 [] Ni wk)&&(a6 pd 136272 75939 cp 32 32 7 [] Nl wr))&&(a6 dp uk ug os cd 0x21864924 9 [] Gl ww))&&(a6 dp uk ug os cu 0x9218a4924 9 [br] Hg xw)))&&((((a6 cj gl fw cl 2080 2210 11 [] No wz)&&(a6 cx pa nv bz cd uu 9 [] Go xi))&&(a6 cx pa nv bz cd 0x248218e3 9 [br] Hj xe))&&(a6 cx pa nv bz cd uu 9 zl Hy xd)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a6 cx pa nv bz cu 0x8248618e3 9 zy Ie xy)&&(a6 cj gl fw cl 2080 2145 11 [bp] Np wr))&&(a6 cj gl fw cl 2080 2146 11 zu Nq wu))&&(a6 cz ru rg bz 32 32 9 [] Nr xn))&&((((a6 en 4591636 9519137 dv 32 32 8 [] Nt ww)&&(a6 cz ru rg bz 32 32 9 [bn] Nu ww))&&(a6 cj gl fw cl 2080 2145 11 aa8 Nw wo))&&(a6 cj gl fw cl 32 34 11 aa2 Nx wv)))&&((((a6 cj gl fw cl 32 32 11 zw Ny wp)&&(a6 cj gl fw cl 32 33 11 zm Nz wq))&&(a6 el s3 sq cm cu 0x8228a28a2 8 [] Gp wm))&&(a6 el s3 sq cm cd 0x228628a2 8 [4032] Hk wr)))&&((((a6 cj gl fw cl de ib 11 zg Gf wl)&&(a6 cj gl fw cl de tv 11 yy Gz wk))&&(a6 df js rn cm cd 0x228608a3 8 [] Gq xg))&&(a6 df js rn cm cd 0x218a18a3 8 [bn] Hm xe)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o3:(((((((a6 df js rn cm cd 0x238618a3 8 yk Hz xd)&&(a6 df js rn cm dk 0x8a18a3 8 ze Ia wm))&&(a6 cc fk fj cb 32 33 11 [] Gg xg))&&(a6 cc fk fj cb 32 32 11 [bn] Hf xd))&&((((a6 cc fk fj cb 32 32 11 [bt,bn] Hw xy)&&(a6 cc fk fj cb 32 33 11 zx Ib xi))&&(a6 cc fk fj cb 32 33 11 aa1 Ih xe))&&(a6 cc fk fj cb 2080 2145 11 [] Oc wq)))&&((((a6 cc fk fj cb ed 0x21867965862920 11 yk Gm xr)&&(a6 cc fk fj cb cy 0x27965862920 11 [bR,bo,bn] Gn wu))&&(a6 cc fk fj cb cy 0x209618a2920 11 [] Oj wn))&&(a6 cc fk fj cb 32 32 11 yw Ok wo)))&&((((a6 cc fk fj cb 32 32 11 zn Ol wl)&&(a6 cc fk fj cb de tw 11 yv Gy wn))&&(a6 ec s2 s4 cr cy 0x228e38e48a1 9 [] Gi xm))&&(a6 ec s2 s4 cr cy 0x228e38a48a2 9 [bo] He xl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o4:(((((((a6 ec s2 s4 cr cy 0x228a38e48a2 9 [bt,bo] Hu ww)&&(a6 cc fk fj cb de ts 11 yn Hq wk))&&(a6 cn gw gr bv 2080 2144 10 [] Om wt))&&(a6 cq ks jg bz 32 32 9 [] On wy))&&((((a6 ef 4591632 8454177 gp 0 0 6 [] Oo wy)&&(a6 cq ks jg bz cd 0x238a18a4 9 zv Op xi))&&(a6 cq ks jg bz 32 33 9 yo Oq ww))&&(a6 cn gw gr bv 2080 2080 10 [bo] Ot wo)))&&((((a6 ic vr uz cm 32 32 9 [] Ou wn)&&(a6 cz ru rg bz 32 32 9 [] Ov wn))&&(a6 cn gw gr bv 2080 2080 10 zl Ow wz))&&(a6 cn gw gr bv 32 32 10 zf Ox xg)))&&((((a6 cn gw gr bv 32 32 10 L6 Oz wr)&&(a6 cn gw gr bv 32 32 10 zt Pa wn))&&(a6 cn gw gr bv 32 32 10 zk Pb wq))&&(a6 cn gw gr bv 32 32 10 zd Pc wk)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o5:(((((((a6 cn gw gr bv 32 33 10 yu Pd wl)&&(a6 dy 4433903644 28289531906 bz cd 0x209228a4 9 [] Pf wq))&&(a6 ct lq ll bz 32 32 9 [bo] Ph xi))&&(a6 ct lq ll bz 32 33 9 zl Pi xz))&&((((a6 ct lq ll bz 32 33 9 zf Pj xd)&&(a6 da pb mx kc 32 33 9 [] Pl yc))&&(a6 da pb mx kc 32 33 9 aa6 Pn xh))&&(a6 da pb mx kc 32 33 9 zq Po xd)))&&((((a6 jd 4684 57731 cp 32 32 8 [] Pr ww)&&(a6 eo 791116 wg bz cu 0x9658e3862 10 [] Ps ww))&&(a6 jm lq tb cs 32 32 10 [] Pt wm))&&(a6 ta 4295889484 46182492579 py gx 0x9638e38a2865 12 [] Pu xe)))&&((((a6 jj 4985940 1139075 cm dk 0x8638e2 9 [] Pv wy)&&(a6 db oz nn bz 32 32 9 [] Px xq))&&(a6 db oz nn bz 32 32 9 [bu] Py xw))&&(a6 db oz nn bz 32 33 9 [63,bu] Pz xt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o6:(((((((a6 td 4299687424 27920433536 cp 32 32 8 [] Qa xf)&&(a6 db oz nn bz 32 32 9 ab2 Qb xu))&&(a6 lh ui 11931746688 cr eb 0x248a2 10 [] Qe xx))&&(a6 s9 ui 46836746624 jt 32 32 11 [] Qf xt))&&((((a6 jm lq tb cs 32 32 10 [] Fi wq)&&(a6 it uh 26108493824 dv eb 0x21861 7 [] Fp wk))&&(a6 s6 4299818496 62288685440 jt 32 32 10 [] Fq wp))&&(a6 ce ep ek ca 2080 2144 11 [] Fr wv)))&&((((a6 la 4430107200 46836803968 ca 2080 2145 11 [] Fs wp)&&(a6 ce ep ek ca 2080 2210 11 [bL,bu] Ft wl))&&(a6 cw jk ir cs eb 0x238e2 9 [] Fu wv))&&(a6 cw jk ir cs 2080 2080 9 [bu] Fv wq)))&&((((a6 cw jk ir cs 2080 2080 9 aa6 Fw wl)&&(a6 cw jk ir cs 32 32 9 zq Fy wz))&&(a6 cw jk ir cs 32 32 9 aa4 Fz wt))&&(a6 cw jk ir cs 32 34 9 L0 Ga wu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z8:(((((a6 cw jk ir cs 32 32 9 zo Gb wm)&&(a6 ce ep ek ca 32 34 11 St Hn ya))&&((a6 ce ep ek ca 32 33 11 [bR,bL,bu,bp] Ho wq)&&(a6 ce ep ek ca dg ub 11 aa5 Gx wp)))&&((a6 ce ep ek ca dx ut 11 L3 Hp wt)&&(a6 ce ep ek ca ed 0x239628a58a2965 11 yr Ij xn)))&&((a6 ce ep ek ca 32 33 11 [63,bR,bq,bL,bu,bt,bo] Ik wr)&&((a6 ce ep ek ca dg ua 11 zi Ig wz)&&(a6 ce ep ek ca 32 34 11 yl In xw))))=true:=by decide +kernel
lemma s0:U lr wk 4:=d7 (N (I (I j1))) a5 (I (I o7))
abbrev ad1:=I (I a8)
lemma s1:U nq wk 4:=a3 (N (I ad1)) s0
lemma g8:U rp wk 4:=a3 (O (I ad1)) s1
abbrev al2:=N (H ad1)
lemma P0:U fp xl 7:=d7 (O (I (I j1))) (E (b3 al2 g8) a5) (H (I o7))
lemma Us:U jf xh 7:=a3 (O (H ad1)) P0
lemma Cz:U sc wn 4:=a3 (N (G ad1)) s1
lemma P1:U jq xj 7:=d7 (N (H (I j1))) (E (b3 (O (G ad1)) Cz) a5) (G (I o7))
lemma q1k:U 11182122 xh 7:=a3 (N (F ad1)) P1
lemma P2:U fp xh 7:=a3 (O (F ad1)) P1
lemma v9:U fc wk 6:=d7 (O (H (I j1))) a5 (F (I o7))
abbrev ad6:=H (I a8)
lemma O4:U ea wk 6:=a3 (N (I ad6)) v9
lemma F3:U du wl 6:=a3 (O (I ad6)) O4
lemma Cr:U ii wo 6:=a3 (N (H ad6)) F3
lemma V3:U ev wp 6:=a3 (O (H ad6)) Cr
lemma O5:U pe wl 6:=a3 (N (G ad6)) v9
lemma qp:a6 eg 655884 um gy cd 0x238e28a2 10 [] Tj xh=true:=by decide +kernel
abbrev al9:=I (I b6)
abbrev am8:=N (F ad6)
lemma V4:U eg xh 10:=d7 (b4 (N al9) (I (I (I e7)))) (E Us (E q1k (E P2 (E (b3 (O (G ad6)) V3) (E (b3 am8 O5) a5))))) qp
lemma qu:U 57996438912 (B 2015) 10:=a3 (O (F ad6)) V4
abbrev ah7:=G (I a8)
lemma qv:X c4 (B 2015) 14 (B 2015):=h9 h7 i0 (N (I ah7)) qu
lemma qw:U 715825152 xk 7:=a3 (O (I ah7)) P0
lemma O6:U oj wn 6:=a3 (N (H ah7)) v9
lemma V5:d5 ef 5:=t8 (b4 (O al9) (H (I (I e7)))) a5 (I (H o7))
lemma q4:d5 es 5:=d6 (a3 (O (H ah7)) (b7 V5))
lemma m7:d5 fv 5:=d6 (a3 (N (G ah7)) (b7 q4))
lemma D3:d5 jp 5:=d6 (a3 (O (G ah7)) (b7 m7))
lemma Ub:d5 uq 4:=t8 (N (G (I j1))) a5 (H (H o7))
lemma q9:d5 ik 4:=d6 (a3 (N (F ah7)) (b7 Ub))
lemma Uc:d5 s5 3:=t8 (O (G (I j1))) a5 (G (H o7))
lemma I0:d5 vf 3:=d6 (a3 (O (F ah7)) (b7 Uc))
abbrev af1:=F (I a8)
lemma qx:d5 834928689 3:=d6 (a3 (N (I af1)) (b7 I0))
lemma qy:d5 9177315 3:=d6 (a3 (O (I af1)) (b7 qx))
lemma qz:d5 145635 3:=d6 (a3 (N (H af1)) (b7 qy))
lemma V6:U lv wk 6:=d7 (N (F (I j1))) (E (V 4094 q9) a5) (F (H o7))
lemma q10:U 596523200 wn 6:=a3 (O (H af1)) V6
lemma Qu:U vd wp 4:=a3 (N (G af1)) s0
set_option maxHeartbeats 0 in
lemma qq:a6 gf vw 597731456 bz cd 0x258e48e2 10 [] To xk=true:=by decide +kernel
lemma V7:U gf xk 10:=d7 (O (F (I j1))) (E qw (E (b3 (O (G af1)) O6) (E (V 3951 D3) (E (b3 (O (G af1)) q10) (E (b3 (N (F af1)) Qu) a5))))) qq
lemma Ud:U gf yh 10:=a3 (O (F af1)) V7
abbrev ah8:=I (H a8)
lemma q11:X c4 yh 14 yh:=h9 h7 i0 (N (I ah8)) Ud
lemma V8:U fy xf 7:=a3 (O (I ah8)) P1
lemma q12:U fy yf 7:=a3 (N (H ah8)) V8
lemma Cs:U er wl 6:=a3 (O (H ah8)) v9
lemma Ct:U gv wl 6:=a3 (N (G ah8)) F3
lemma I1:U re wl 4:=a3 (O (G ah8)) s0
lemma Ue:U vb wl 4:=a3 (N (F ah8)) I1
lemma O7:U px wl 4:=a3 (O (F ah8)) s0
lemma y5:U dw wl 8:=d7 (N (I (H j1))) (E Cs (E Ct (E Ue (E O7 a5)))) (I (G o7))
abbrev ah9:=H (H a8)
lemma q13:U jl wl 6:=a3 (N (I ah9)) F3
lemma V9:U si wl 6:=a3 (O (I ah9)) F3
lemma W0:U jy wm 4:=a3 (N (H ah9)) s0
lemma q14:U 12249984 wm 6:=d7 (O (I (H j1))) (E W0 a5) (H (G o7))
lemma qr:a6 ft vt uy cr eb uf 9 [] Tr wl=true:=by decide +kernel
lemma Uf:U ft wl 9:=d7 (N (H (H j1))) (E y5 (E q13 (E V9 a5))) qr
lemma Ug:U te wv 9:=a3 (O (H ah9)) Uf
lemma q15:U mf wl 6:=a3 (N (G ah9)) F3
lemma I2:U pn wk 4:=d7 (O (H (H j1))) a5 (G (G o7))
lemma v0:d5 fc 5:=t8 (N (G (H j1))) a5 (F (G o7))
lemma m5:d5 du 5:=d6 (a3 (O (G ah9)) (b7 v0))
lemma w8:d5 md 5:=d6 (a3 (N (F ah9)) (b7 m5))
lemma Cu:U me wl 9:=d7 (O (G (H j1))) (E q15 (E Ct (E V9 (E O5 (E (V 4091 w8) a5))))) (I (F o7))
lemma Uh:U tf wv 9:=a3 (O (F ah9)) Cu
lemma Cv:U rv wk 7:=d7 (N (F (H j1))) (E O4 a5) (H (F o7))
abbrev ae4:=G (H a8)
lemma Ui:U th wv 7:=a3 (N (I ae4)) Cv
lemma Uj:U tk wv 7:=a3 (O (I ae4)) Cv
lemma q16:U 1311045 wk 4:=a3 (N (H ae4)) I2
lemma Uk:U tn wv 4:=a3 (O (H ae4)) q16
set_option maxHeartbeats 0 in
lemma qs:a6 dd oy nm ch cu 0x9a38e1863 11 [] Tv yf=true:=by decide +kernel
abbrev af5:=H (I b6)
abbrev am9:=N (G ae4)
lemma q17:X dd yf 11 []:=c0 (b4 (N af5) (G (I (I e7)))) (E q12 (E (b3 am9 Ug) (E (b3 am9 Uh) (E (b3 am9 Ui) (E (b3 am9 Uj) (E (b3 am9 Uk) a5)))))) qs
lemma Ul:U gh xx 10:=a3 (O (G ae4)) V4
lemma q18:X dd xx 11 [bn]:=c0 (b4 (N af5) (F (I (I e7)))) (E Ul a5) (G (F o7))
lemma Cw:U 77843 wr 4:=a3 (N (F ae4)) s0
lemma O8:U 455 wo 4:=a3 (O (F ae4)) Cw
abbrev ad7:=F (H a8)
lemma I3:U ro wp 4:=a3 (N (I ad7)) O8
abbrev al3:=O (I ad7)
lemma F4:U ev wx 7:=d7 (O (F (H j1))) (E (b3 al3 I3) a5) (F (F o7))
lemma q19:U 30072112896 xq 7:=a3 (N (H ad7)) F4
lemma q1a:U 22554169344 xq 7:=a3 (O (H ad7)) F4
lemma q1b:U 22548665664 xq 7:=a3 (N (G ad7)) F4
lemma q1c:U nt xq 7:=a3 (O (G ad7)) F4
lemma q1d:X dd xq 11 yk:=c0 (b4 (N af5) (I (H (I e7)))) (E q19 (E q1a (E q1b (E q1c a5)))) (I (I o8))
lemma q1e:U nr xj 7:=a3 (N (F ad7)) P1
lemma q1f:U 9817030656 wn 4:=a3 (O (F ad7)) s1
abbrev af6:=I (G a8)
lemma q1g:U 221511680 wo 4:=a3 (N (I af6)) O8
set_option maxHeartbeats 0 in
lemma qt:a6 po 4429975552 11931803648 gy cu 0x9659638a2 10 [] Tz xj=true:=by decide +kernel
lemma Um:U po xj 10:=d7 (N (I (G j1))) (E q1e (E P1 (E (b3 (O (G ad1)) O6) (E (b3 (O (G ad1)) q1f) (E (b3 (O (G ad1)) Cz) (E (b3 (O (I af6)) q1g) a5)))))) qt
lemma Un:U gh yg 10:=a3 (N (H af6)) Um
lemma q1h:X dd yg 11 ym:=c0 (b4 (N af5) (H (H (I e7)))) (E Un a5) (H (I o8))
lemma q1i:U nh wv 8:=a3 (O (H af6)) y5
lemma q1j:U 14180156224 wv 8:=a3 (N (G af6)) y5
lemma Cx:U jy wl 4:=a3 (O (G af6)) s0
lemma W1:U mq wl 4:=a3 (N (F af6)) s0
lemma Qo:U fp xr 7:=a3 (O (F af6)) P2
abbrev ac2:=H (G a8)
abbrev ag3:=N (I ac2)
lemma eR:X eg xr 9 []:=c0 (b4 (N al9) (G (H (I e7)))) (E (b3 ag3 O5) (E (b3 ag3 Cx) (E (b3 ag3 O7) (E (b3 ag3 W1) (E (b3 ag3 I1) (E Qo a5)))))) (G (I o8))
lemma gG:X eg xh 9 [bs]:=c0 (b4 (N al9) (F (H (I e7)))) (E (b3 am8 O5) (E (b3 am8 Cx) (E (b3 am8 O7) (E (b3 am8 W1) (E (b3 am8 I1) (E P2 a5)))))) (F (I o8))
set_option maxHeartbeats 0 in
lemma aW:a6 eg 655884 um gy cd 0x24924922 9 [bt,bs] Hb wl=true:=by decide +kernel
lemma gH:X eg wl 9 [bt,bs]:=c0 (b4 (N al9) (I (G (I e7)))) (E O5 (E Cx (E O7 (E W1 (E I1 a5))))) aW
lemma eS:X eg wl 9 [bs]:=c7 bt (O (I ac2)) gG (c6 (N (H ac2)) gH)
lemma eT:X eg wl 9 []:=c7 bs (O (H ac2)) eR (c6 (N (G ac2)) eS)
lemma Ap:U eg wl 9:=i9 eT
lemma kZ:U gh wv 9:=a3 (O (G ac2)) Ap
lemma lA:U nt wv 6:=a3 (N (F ac2)) O4
set_option maxHeartbeats 0 in
lemma jK:a6 dd oy nm ch ed 0x268e39218618a2 11 zp Je wv=true:=by decide +kernel
lemma lB:X dd wv 11 zp:=c0 (b4 (N af5) (H (G (I e7)))) (E q1i (E q1j (E kZ (E Ug (E Uh (E lA (E Ui (E Uj (E Uk a5))))))))) jK
abbrev ab6:=G (G a8)
lemma lC:X dd wv 11 ym:=c7 br (O (F ac2)) q1h (c6 (N (I ab6)) lB)
lemma lD:X dd wv 11 yk:=c7 bs (O (I ab6)) q1d (c6 (N (H ab6)) lC)
abbrev ah5:=N (G ab6)
lemma lE:X dd wv 11 [bn]:=c7 bo (O (H ab6)) q18 (c6 ah5 lD)
abbrev ae2:=N (F ab6)
lemma lF:X dd wv 11 []:=c7 bn (O (G ab6)) q17 (c6 ae2 lE)
lemma S3:U dd wv 11:=i9 lF
lemma L2:U je wz 11:=a3 (O (F ab6)) S3
abbrev ah1:=F (G a8)
lemma lG:X c4 ya 14 ya:=h9 h7 i0 (N (I ah1)) (b3 (O (I ah1)) L2)
lemma lH:X c4 (B 2043) 14 (B 2043):=h9 h7 i0 (N (H ah1)) (b3 (O (H ah1)) L2)
lemma lI:X c4 xz 14 xz:=h9 h7 i0 (N (G ah1)) (b3 (O (G ah1)) L2)
lemma lJ:X c4 (B 2046) 14 (B 2046):=h9 h7 i0 (N (F ah1)) (b3 (O (F ah1)) L2)
abbrev ai0:=I (F a8)
lemma lK:X c4 wz 14 wz:=h9 h7 i0 (N (I ai0)) L2
lemma lL:X c4 yf 14 yf:=h9 h7 i0 (O (I ai0)) (b3 am9 S3)
lemma lM:U oe yh 11:=d7 (O (I (G j1))) (E Ud a5) (I (H o8))
lemma lN:U oe xk 11:=a3 (N (H ai0)) lM
lemma lO:X dc xk 13 []:=c0 (b4 (O af5) (G (G (I e7)))) (E lN a5) (H (H o8))
lemma E3:U jv wk 4:=d7 (N (H (G j1))) a5 (G (H o8))
lemma Qg:U 13045760 wr 4:=a3 (O (H ai0)) E3
lemma lP:U 845 wo 4:=a3 (N (G ai0)) Qg
lemma S4:U uc wp 4:=a3 (O (G ai0)) lP
lemma u7:U 845 wk 4:=d7 (O (H (G j1))) a5 (F (H o8))
lemma u8:U 1365 wk 4:=a3 (N (F ai0)) u7
lemma Qh:U ji wq 4:=a3 (O (F ai0)) u8
lemma L4:U ef wr 6:=d7 (b4 (O al9) (F (G (I e7)))) a5 (I (G o8))
abbrev am0:=H (F a8)
lemma S5:U es wo 6:=a3 (N (I am0)) L4
lemma u9:U es wk 6:=a3 (O (I am0)) S5
lemma S6:U ef wl 6:=a3 (N (H am0)) u9
lemma Qi:U ig wq 6:=a3 (O (H am0)) S6
lemma Qj:U fa wq 6:=a3 (N (G am0)) L4
lemma lQ:U em wx 7:=a3 (O (G am0)) F4
lemma lR:U vg wx 8:=d7 (N (G (G j1))) (E lQ a5) (H (G o8))
lemma lS:U rk wx 7:=d7 (O (G (G j1))) a5 (G (G o8))
set_option maxHeartbeats 0 in
lemma jL:a6 df js rn cm cu 0x8a18e3965 10 [] Jm wx=true:=by decide +kernel
abbrev ad2:=N (F (H (F a8)))
abbrev ai1:=G (I b6)
lemma Qk:U df wx 10:=d7 (b4 (N ai1) (I (F (I e7)))) (E (b3 al3 S4) (E (b3 ad2 Qh) (E (b3 ad2 Qi) (E (b3 ad2 Qj) (E lR (E F4 a5)))))) jL
lemma lT:U dl wx 11:=d7 (b4 (O ai1) (H (F (I e7)))) (E Qk a5) (F (G o8))
lemma lU:X dc wx 13 [bL]:=c0 (b4 (O af5) (G (F (I e7)))) (E lT a5) (I (F o8))
lemma lV:X dc xh 13 [bq,bL]:=c0 (b4 (O af5) (F (F (I e7)))) (E V4 a5) (H (F o8))
lemma Aq:U jf xd 7:=a3 (O (F am0)) P0
abbrev ad8:=G (F a8)
lemma lW:U 9318400 wl 4:=a3 (N (I ad8)) u7
lemma L5:U jv wo 4:=a3 (O (I ad8)) lW
lemma z9:U lw wm 4:=a3 (N (H ad8)) L5
lemma lX:d5 200753 3:=t8 (N (F (G j1))) a5 (G (F o8))
lemma Ql:d5 13312000 3:=d6 (a3 (O (H ad8)) (b7 lX))
lemma Qm:d5 pn 3:=d6 (a3 (N (G ad8)) (b7 Ql))
lemma E4:d5 fr 5:=d6 (a3 (O (G ad8)) (b7 m5))
lemma k9:d5 ea 5:=d6 (a3 (N (F ad8)) (b7 E4))
abbrev ae5:=F (F a8)
abbrev al4:=O (F ad8)
abbrev an0:=N (I ae5)
lemma L7:U ej xd 8:=d7 (O (F (G j1))) (E (b3 al4 V3) (E (b3 an0 z9) (E (V 3965 k9) (E (b3 al4 I3) a5)))) (F (F o8))
lemma lY:U lv ww 7:=d7 (N (I (F j1))) (E (V 4030 qz) (E (V 4030 q9) a5)) (I (I o9))
lemma lZ:U oh xd 7:=a3 (O (I ae5)) lY
lemma Ar:U rh xj 7:=d7 (O (I (F j1))) a5 (H (I o9))
lemma mA:U ob xd 7:=a3 (N (H ae5)) Ar
lemma Qn:d5 pe 5:=d6 (a3 (O (H ae5)) (b7 v0))
lemma C5:U ji wm 4:=a3 (N (G ae5)) u8
set_option maxHeartbeats 0 in
lemma jM:a6 et rr vp cm eb 0x24921 9 [] Jv xd=true:=by decide +kernel
lemma mB:U et xd 9:=d7 (b4 (N (F (I b6))) (I (I (H e7)))) (E lZ (E (b3 an0 C5) (E (b3 an0 z9) a5))) jM
lemma mC:U lz xd 10:=d7 (N (H (F j1))) (E mB a5) (G (I o9))
lemma mD:U 22900901205 xp 7:=a3 (O (G ae5)) Ar
lemma mE:U 352408917 xp 7:=a3 (N (F ae5)) Ar
lemma q8:d5 eh 5:=d6 (a3 (O (F ae5)) (b7 v0))
abbrev af7:=I (I a7)
lemma mF:U 31625170944 wn 6:=a3 (N (I af7)) q14
lemma T1:d5 ni 5:=d6 (a3 (O (I af7)) (b7 k9))
set_option maxHeartbeats 0 in
lemma jN:a6 dn uj tj cv cd 0x248e48a2 10 [] Jx xp=true:=by decide +kernel
lemma mG:X dn xp 10 []:=c0 (b4 (O (F (I b6))) (H (I (H e7)))) (E mD (E mE (E (V 3055 q8) (E (b3 (N (H af7)) mF) (E (V 3055 T1) a5))))) jN
lemma C6:U jc wk 5:=d7 (O (H (F j1))) a5 (F (I o9))
set_option maxHeartbeats 0 in
lemma jO:a6 ez vv vn cp 32 33 7 [] Jz wk=true:=by decide +kernel
lemma E5:U ez wk 7:=d7 (N (G (F j1))) (E C6 a5) jO
lemma As:U we wq 7:=a3 (O (H af7)) E5
lemma Bi:U wd wq 4:=a3 (N (G af7)) u8
set_option maxHeartbeats 0 in
lemma jP:a6 jj 4985940 1139075 cm cd 0x248e3861 9 [] Ka wx=true:=by decide +kernel
lemma mH:U jj wx 9:=d7 (O (G (F j1))) (E lS (E (b3 ad2 As) (E (V 3959 E4) (E (V 3959 k9) (E (b3 ad2 Bi) a5))))) jP
lemma mI:U lc xv 9:=a3 (O (G af7)) mH
lemma mJ:X dn xv 10 [bn]:=c0 (b4 (O (F (I b6))) (G (I (H e7)))) (E mI a5) (I (H o9))
abbrev am1:=I (H b6)
lemma mK:X fu ye 8 []:=c0 (b4 (N am1) (F (I (H e7)))) (E (b3 (N (F af7)) F3) (E (b3 (N (F af7)) V9) a5)) (H (H o9))
lemma mL:X fu xr 8 [bn]:=c0 (b4 (N am1) (I (H (H e7)))) (E Qo a5) (G (H o9))
lemma mM:X fu xh 8 [bs,bn]:=c0 (b4 (N am1) (H (H (H e7)))) (E P2 a5) (F (H o9))
lemma mN:X fu wl 8 zx:=c0 (b4 (N am1) (G (H (H e7)))) (E F3 (E I1 (E V9 a5))) (I (G o9))
lemma mO:X fu wl 8 [bs,bn]:=c7 bt (O (I ac2)) mM (c6 (O (F af7)) mN)
abbrev af8:=H (I a7)
lemma mP:X fu wl 8 [bn]:=c7 bs (O (H ac2)) mL (c6 (N (I af8)) mO)
lemma mQ:X fu wl 8 []:=c7 bn (O (I af8)) mK (c6 ae2 mP)
lemma mR:U fu wl 8:=i9 mQ
lemma A0:U jz wk 8:=a3 (N (H af8)) mR
lemma S7:U io wk 6:=a3 (O (H af8)) u9
lemma S8:U il wk 7:=d7 (N (F (F j1))) (E O4 (E u8 a5)) (H (G o9))
lemma C7:U jx wk 8:=d7 (O (F (F j1))) (E (V 4094 w8) (E (V 4094 m5) (E g8 a5))) (G (G o9))
lemma G9:U rm wk 4:=a3 (N (G af8)) u8
lemma At:U jw wk 10:=d7 (N (I (I j2))) (E A0 (E S7 (E S8 (E C7 (E G9 a5))))) (F (G o9))
lemma mS:U dn wu 10:=a3 (O (G af8)) At
lemma mT:X dn xu 10 yk:=n2 yk (b3 (N (F af8)) mS)
lemma mU:U dn wo 10:=a3 (O (F af8)) At
lemma mV:X dn xj 10 ym:=n2 ym (b3 (O (I af6)) mU)
abbrev af2:=G (I a7)
lemma H0:d5 oq 5:=d6 (a3 (N (I af2)) (b7 m5))
lemma H1:d5 mg 6:=t8 (O (I (I j2))) (E H0 a5) (I (F o9))
lemma Qp:d5 il 6:=d6 (a3 (O (I af2)) (b7 H1))
lemma v2:d5 ew 5:=d6 (a3 (N (H af2)) (b7 k9))
lemma N9:d5 ez 5:=t8 (N (H (I j2))) a5 (H (F o9))
lemma C3:d5 gg 5:=d6 (a3 (O (H af2)) (b7 N9))
lemma K6:d5 ii 5:=d6 (a3 (N (G af2)) (b7 v0))
lemma Ja:d5 tr 5:=d6 (a3 (O (G af2)) (b7 k9))
set_option maxHeartbeats 0 in
lemma jQ:a6 dn uj tj cv cd 0x24924925 10 zp Kk wn=true:=by decide +kernel
lemma mW:X dn wn 10 zp:=c0 (b4 (O (F (I b6))) (F (H (H e7)))) (E Cz (E (V 4079 q8) (E (V 4079 C3) (E (V 4079 K6) (E (V 4079 Ja) a5))))) jQ
lemma mX:X dn wn 10 ym:=c7 br (N (F af2)) mV (c6 (N (I ab6)) mW)
lemma mY:X dn wn 10 yk:=c7 bs (O (F af2)) mT (c6 (N (H ab6)) mX)
abbrev ab9:=F (I a7)
lemma mZ:X dn wn 10 [bn]:=c7 bo (N (I ab9)) mJ (c6 ah5 mY)
lemma nA:X dn wn 10 []:=c7 bn (O (I ab9)) mG (c6 ae2 mZ)
lemma nB:U dn wn 10:=i9 nA
lemma Au:U jw wp 10:=a3 (N (H ab9)) nB
lemma Bp:U 845 wm 4:=a3 (O (H ab9)) u7
lemma Bo:d5 kr 5:=d6 (a3 (N (G ab9)) (b7 q4))
lemma E9:d5 mr 6:=t8 (O (H (I j2))) (E Bo a5) (G (F o9))
lemma U2:U 1365 wm 4:=a3 (O (G ab9)) u8
lemma Rl:U io xg 6:=d7 (N (G (I j2))) a5 (F (F o9))
abbrev ah6:=N (F ab9)
lemma fU:X ee xg 8 []:=c0 (b4 (O am1) (I (G (H e7)))) (E (b3 ah6 Bp) (E (V 3069 E9) (E (b3 ah6 U2) (E Rl a5)))) (I (I p0))
lemma fV:X ee wm 8 [bn]:=c0 (b4 (O am1) (H (G (H e7)))) (E Bp (E (V 4093 E9) (E U2 a5))) (H (I p0))
lemma fW:X ee wm 8 []:=c7 bn (O (F ab9)) fU (c6 ae2 fV)
lemma M6:U ee wm 8:=i9 fW
abbrev ai2:=I (H a7)
lemma Rq:U ee wr 8:=a3 (N (I ai2)) M6
lemma U7:U ff wm 8:=a3 (O (I ai2)) Rq
abbrev am2:=H (H b6)
lemma A4:d5 jd 6:=t8 (b4 (N am2) (G (G (H e7)))) (E q4 (E I0 a5)) (G (I p0))
lemma x3:d5 ix 6:=d6 (a3 (N (H ai2)) (b7 A4))
set_option maxHeartbeats 0 in
lemma jR:a6 dc jr kk cf cy 0x259a48a2925 13 ab1 Kl xd=true:=by decide +kernel
lemma nC:X dc xd 13 ab1:=c0 (b4 (O af5) (F (G (H e7)))) (E Aq (E L7 (E mC (E (b3 al4 Au) (E (b3 an0 U7) (E (V 3965 x3) (E mA a5))))))) jR
lemma Qq:U ct xl 10:=a3 (O (H ai2)) V7
lemma nD:X dc xl 13 L9:=c0 (b4 (O af5) (I (F (H e7)))) (E Qq a5) (F (I p0))
lemma Qr:U vc wp 9:=a3 (N (G ai2)) Ap
lemma nE:U eg wp 9:=a3 (O (G ai2)) Ap
lemma nF:U fy xp 7:=a3 (N (F ai2)) V8
lemma nG:X dm xp 10 []:=c0 (b4 (O am2) (H (F (H e7)))) (E nF a5) (I (H p0))
lemma Qs:U 2663040 wq 4:=a3 (O (F ai2)) s0
abbrev ai3:=H (H a7)
lemma S9:U fl wk 6:=a3 (N (I ai3)) u9
lemma Qt:U pc wx 8:=d7 (O (G (I j2))) (E (b3 ad2 Qs) (E (V 3959 m7) a5)) (H (H p0))
lemma nH:U 187478720 wx 8:=a3 (O (I ai3)) Qt
lemma nI:U et wx 9:=d7 (b4 (N (F (I b6))) (G (F (H e7)))) (E nH a5) (G (H p0))
lemma nJ:U df xv 9:=a3 (N (H ai3)) nI
lemma nK:X dm xv 10 [bn]:=c0 (b4 (O am2) (F (F (H e7)))) (E nJ a5) (F (H p0))
lemma Av:U ly wn 8:=a3 (O (H ai3)) A0
lemma nL:U rj wn 8:=a3 (N (G ai3)) A0
lemma nM:U mj wn 10:=d7 (N (F (I j2))) (E Av (E nL a5)) (I (G p0))
lemma nN:U dm wp 10:=a3 (O (G ai3)) nM
lemma nO:X dm xk 10 yk:=n2 yk (b3 (N (F af1)) nN)
lemma nP:U nh wu 8:=a3 (N (F ai3)) A0
lemma nQ:X dm xu 10 ze:=c0 (b4 (O am2) (I (I (G e7)))) (E (b3 (N (F af8)) nP) a5) (H (G p0))
lemma nR:U 973316154 wz 7:=a3 (O (F ai3)) Cv
abbrev ad9:=G (H b6)
lemma nS:X dj wz 8 []:=c0 (b4 (N ad9) (H (I (G e7)))) (E nR (E (V 2047 m5) a5)) (G (G p0))
abbrev ae6:=G (H a7)
lemma v3:d5 er 5:=d6 (a3 (N (I ae6)) (b7 m5))
lemma A3:U dw wk 7:=d7 (O (F (I j2))) a5 (F (G p0))
lemma nT:U sh wr 7:=a3 (O (I ae6)) A3
lemma nU:X dj wr 8 [bp]:=c0 (b4 (N ad9) (G (I (G e7)))) (E (V 3071 v3) (E nT a5)) (I (F p0))
lemma Aw:U uo wp 4:=a3 (N (H ae6)) O8
lemma Ay:d5 ma 6:=d6 (a3 (O (H ae6)) (b7 A4))
lemma nV:X dj wp 8 zu:=c0 (b4 (N ad9) (F (I (G e7)))) (E Aw (E Qu (E S4 (E (V 3967 m5) (E (V 3967 Ay) a5))))) (H (F p0))
lemma Ax:U jd wk 7:=d7 (b4 (N am2) (I (H (G e7)))) (E u9 a5) (G (F p0))
lemma nW:U ma wt 7:=a3 (N (G ae6)) Ax
lemma nX:X dj wt 8 aa7:=c0 (b4 (N ad9) (H (H (G e7)))) (E nW a5) (F (F p0))
lemma H2:d5 ig 5:=d6 (a3 (O (G ae6)) (b7 m7))
lemma C8:d5 gv 5:=d6 (a3 (N (F ae6)) (b7 m5))
lemma nY:X dj a4 8 [bt,bo,bn,bp]:=c0 (b4 (N ad9) (G (H (G e7)))) (E (b7 v3) (E (b7 m5) (E (b7 H2) (E (b7 C8) (E (b7 Ay) a5))))) (N (I t4))
abbrev ab8:=F (H a7)
abbrev an1:=O (F ae6)
lemma nZ:X dj a4 8 aa7:=c7 bo an1 nX (c6 (N (I ab8)) nY)
lemma oA:X dj a4 8 zu:=c7 bt (O (I ab8)) nV (c6 (N (H ab8)) nZ)
abbrev al5:=O (H ab8)
lemma oB:X dj a4 8 [bp]:=c7 bn al5 nU (c6 (N (G ab8)) oA)
abbrev an2:=O (G ab8)
lemma oC:X dj a4 8 []:=c7 bp an2 nS (c6 (N (F ab8)) oB)
lemma w9:d5 dj 8:=d6 (i9 oC)
lemma T0:d5 nf 8:=d6 (a3 (O (F ab8)) (b7 w9))
abbrev ac3:=I (G a7)
lemma x0:d5 gb 5:=d6 (a3 (N (I ac3)) (b7 q4))
lemma E6:d5 ob 6:=d6 (a3 (O (I ac3)) (b7 A4))
lemma T9:U gb wl 6:=a3 (N (H ac3)) u9
lemma fA:X ct wl 8 []:=c0 (b4 (O ad9) (F (H (G e7)))) (E (V 4091 v2) (E (V 4091 m7) (E T9 (E (V 4091 x3) (E (V 4091 E6) (E (V 4091 q9) (E W1 a5))))))) (N (O (I t4)))
lemma Sw:U mq wq 4:=a3 (O (H ac3)) O8
lemma gQ:X ct wq 8 [bR]:=c0 (b4 (O ad9) (I (G (G e7)))) (E (V 4087 v2) (E (V 4087 x0) (E (V 4087 x3) (E (V 4087 E6) (E (V 4087 q9) (E Sw (E (V 4087 m7) a5))))))) (O (O (I t4)))
lemma iA:X ct wm 8 zv:=c0 (b4 (O ad9) (H (G (G e7)))) (E (V 4093 v2) (E (V 4093 m7) (E (V 4093 x0) (E (V 4093 x3) (E (V 4093 E6) (E (V 4093 q9) (E W0 (E z9 a5)))))))) (N (H t4))
lemma Ry:U pw wk 6:=a3 (N (G ac3)) v9
lemma iN:X ct wk 8 yo:=c0 (b4 (O ad9) (G (G (G e7)))) (E (V 4094 v2) (E (V 4094 m7) (E (V 4094 x0) (E (V 4094 x3) (E (V 4094 E6) (E (V 4094 q9) (E Ry a5))))))) (N (O (H t4)))
lemma iO:X ct a4 8 yj:=c0 (b4 (O ad9) (F (G (G e7)))) (E (b7 v2) (E (b7 m7) (E (b7 x0) (E (b7 x3) (E (b7 E6) (E (b7 q9) a5)))))) (O (O (H t4)))
abbrev an3:=O (G ac3)
lemma iB:X ct a4 8 yo:=c7 63 an3 iN (c6 (N (F ac3)) iO)
abbrev ac4:=H (G a7)
abbrev al6:=O (F ac3)
lemma gR:X ct a4 8 zv:=c7 4032 al6 iA (c6 (N (I ac4)) iB)
abbrev al7:=O (I ac4)
lemma fB:X ct a4 8 [bR]:=c7 bq al7 gQ (c6 (N (H ac4)) gR)
abbrev al8:=O (H ac4)
lemma fC:X ct a4 8 []:=c7 bR al8 fA (c6 (N (G ac4)) fB)
lemma Qv:d5 ct 8:=d6 (i9 fC)
lemma L8:d5 dy 8:=d6 (a3 (O (G ac4)) (b7 Qv))
lemma M0:d5 pd 6:=d6 (a3 (N (F ac4)) (b7 x3))
lemma Az:U sj wk 8:=d7 (N (I (H j2))) (E (V 4094 M0) (E (V 4094 q9) (E V6 (E (V 4094 V5) (E (V 4094 m5) a5))))) (N (G t4))
lemma Qw:U df wn 8:=a3 (O (F ac4)) Az
abbrev af9:=G (G a7)
lemma y3:d5 em 5:=d6 (a3 (N (I af9)) (b7 k9))
set_option maxHeartbeats 0 in
lemma jS:a6 dm sd pm cv cu 0x924921861 10 yw Lc wn=true:=by decide +kernel
lemma oD:X dm wn 10 yw:=c0 (b4 (O am2) (I (F (G e7)))) (E (V 4079 T0) (E (V 4079 L8) (E Qw (E (V 4079 T1) (E (V 4079 H2) (E (V 4079 y3) a5)))))) jS
lemma oE:X dm wn 10 ze:=c7 bs (O (F af2)) nQ (c6 (O (I af9)) oD)
lemma oF:X dm wn 10 yk:=c7 bt (N (H af9)) nO (c6 (O (H af9)) oE)
lemma oG:X dm wn 10 [bn]:=c7 bo (N (I ab9)) nK (c6 ah5 oF)
lemma oH:X dm wn 10 []:=c7 bn (O (I ab9)) nG (c6 ae2 oG)
lemma oI:U dm wn 10:=i9 oH
lemma oJ:U mj wp 10:=a3 (N (G af9)) oI
lemma Qx:U fg xp 8:=a3 (O (G af9)) L7
abbrev am3:=F (H b6)
lemma oK:X dt xp 10 []:=c0 (b4 (N am3) (H (F (G e7)))) (E Qx a5) (N (O (G t4)))
lemma A5:d5 fz 5:=d6 (a3 (N (F af9)) (b7 k9))
lemma v4:d5 fh 5:=d6 (a3 (O (F af9)) (b7 m7))
lemma M1:U ri wk 7:=d7 (O (I (H j2))) (E S9 (E G9 (E u8 a5))) (O (O (G t4)))
abbrev ab5:=F (G a7)
abbrev ac1:=N (I ab5)
lemma Bx:U es ww 7:=d7 (N (H (H j2))) (E (b3 ac1 E3) (E (b3 ac1 I2) (E (b3 ac1 u7) a5))) (I (F t4))
lemma By:U fl ww 7:=a3 (O (I ab5)) Bx
lemma Ck:U np wo 4:=a3 (N (H ab5)) L5
lemma eX:X ei ww 9 []:=c0 (b4 (O am3) (G (F (G e7)))) (E (b3 ac1 E5) (E (V 4030 A5) (E (V 4030 v4) (E (b3 ac1 C6) (E (b3 ac1 G9) (E By (E (b3 ac1 M1) (E (b3 ac1 u7) (E (b3 ac1 u8) (E (V 4030 C3) (E (b3 (O (H ab5)) Ck) a5))))))))))) (H (F t4))
lemma Ti:U gg wt 7:=a3 (N (G ab5)) E5
lemma Bg:U np wt 4:=a3 (O (G ab5)) L5
abbrev ae3:=N (F ab5)
lemma gI:X ei xm 9 [br]:=c0 (b4 (O am3) (F (F (G e7)))) (E (b3 ae3 E5) (E (V 3582 A5) (E (V 3582 v4) (E (b3 ae3 C6) (E (b3 ae3 G9) (E (b3 ae3 S9) (E (b3 ae3 M1) (E (b3 ae3 u7) (E (b3 ae3 u8) (E (b3 (O (F ab5)) Ti) (E (b3 (O (F ab5)) Bg) a5))))))))))) (G (F t4))
set_option maxHeartbeats 0 in
lemma aX:a6 ei sy sx bz im 0x8e49218a48e38e1 9 zl Hd wk=true:=by decide +kernel
lemma gJ:X ei wk 9 zl:=c0 (b4 (O am3) (I (I (F e7)))) (E E5 (E (V 4094 A5) (E (V 4094 v4) (E C6 (E G9 (E S9 (E M1 (E u7 (E u8 (E (V 4094 C3) a5)))))))))) aX
abbrev ac8:=I (F a7)
lemma eY:X ei wk 9 [br]:=c7 bo (N (I ac8)) gI (c6 (O (I ac8)) gJ)
lemma eZ:X ei wk 9 []:=c7 br (N (H ac8)) eX (c6 (O (H ac8)) eY)
lemma T2:U ei wk 9:=i9 eZ
lemma A6:d5 gu 7:=t8 (O (H (H j2))) (E Qn (E x0 (E v0 (E q4 a5)))) (F (F t4))
lemma v5:d5 ej 7:=d6 (a3 (N (G ac8)) (b7 A6))
lemma C9:d5 ev 5:=d6 (a3 (O (G ac8)) (b7 k9))
lemma Bd:U em wp 6:=a3 (N (F ac8)) v9
lemma fR:X ey xl 10 []:=c0 (N (G (H j2))) (E (b3 al2 T2) (E (b3 al2 S8) (E (V 3966 v5) (E (b3 al2 s1) (E (V 3966 m7) (E (b3 (O (F ac8)) V3) (E (b3 (O (F ac8)) Bd) (E (b3 (O (F ac8)) S4) a5)))))))) (N (I t5))
lemma fS:X ey wk 10 [bt]:=c0 (O (G (H j2))) (E T2 (E S8 (E (V 4094 v5) (E s1 (E (V 4094 m7) a5))))) (N (O (I t5)))
abbrev ag4:=H (F a7)
lemma fT:X ey wk 10 []:=c7 bt (N (I ag4)) fR (c6 (O (I ag4)) fS)
lemma Qy:U ey wk 10:=i9 fT
lemma oL:U dt wt 10:=a3 (N (H ag4)) Qy
lemma oM:X dt xv 10 [bn]:=n2 [bn] (b3 (O (H ag4)) oL)
lemma T3:U eh wl 6:=a3 (N (G ag4)) v9
lemma Qz:U sw wl 8:=d7 (N (F (H j2))) (E T3 a5) (O (O (I t5)))
lemma Ra:U og wn 8:=a3 (O (G ag4)) Qz
lemma oN:d5 3670030 3:=d6 (a3 (N (F ag4)) (b7 Qm))
lemma oO:d5 3407885 3:=d6 (a3 (O (F ag4)) (b7 Qm))
abbrev ae7:=G (F a7)
lemma oP:d5 53261 3:=d6 (a3 (N (I ae7)) (b7 Ql))
lemma T4:d5 sg 6:=t8 (O (F (H j2))) (E v2 (E E4 (E oN (E oO (E oP a5))))) (N (H t5))
lemma Cf:U fr wu 6:=a3 (O (I ae7)) v9
abbrev am4:=I (G b6)
lemma fX:X eo wu 8 []:=c0 (b4 (N am4) (H (I (F e7)))) (E (V 3839 v5) (E (V 3839 A4) (E (V 3839 q4) (E (V 3839 v2) (E Cf a5))))) (N (O (H t5)))
lemma fY:X eo a4 8 [bs]:=c0 (b4 (N am4) (G (I (F e7)))) (E (b7 v5) (E (b7 A4) (E (b7 q4) (E (b7 v2) (E (b7 E4) a5))))) (O (O (H t5)))
lemma fZ:X eo a4 8 []:=c7 bs (N (H ae7)) fX (c6 (N (G ac2)) fY)
lemma E7:d5 eo 8:=d6 (i9 fZ)
lemma Ba:d5 su 8:=d6 (a3 (O (H ae7)) (b7 E7))
lemma oQ:U 486659933 wu 8:=a3 (N (G ae7)) Az
set_option maxHeartbeats 0 in
lemma jT:a6 dt vs vm bv dk 0x921861 10 yk Li xu=true:=by decide +kernel
lemma oR:X dt xu 10 yk:=c0 (b4 (N am3) (F (I (F e7)))) (E (b3 (O (G ae7)) Ra) (E (V 3823 Ba) (E (b3 (N (F af8)) oQ) (E (V 3823 A5) a5)))) jT
lemma Rb:U kr wk 6:=a3 (N (F ae7)) u9
lemma H3:U ee wk 9:=d7 (b4 (O am1) (I (H (F e7)))) (E Rb (E S7 (E u9 (E M1 a5)))) (N (G t5))
lemma M2:U ew wk 6:=a3 (O (F ae7)) v9
abbrev ai4:=F (F a7)
lemma H4:U fr wk 6:=a3 (N (I ai4)) O4
lemma Bb:U eo wk 9:=d7 (b4 (N am4) (H (H (F e7)))) (E S9 (E M2 (E H4 (E (V 4094 v5) (E Ax (E s1 a5)))))) (N (O (G t5)))
lemma Rc:U jh wk 10:=d7 (N (I (G j2))) (E H3 (E Bb a5)) (O (O (G t5)))
lemma Rd:U dt wo 10:=a3 (O (I ai4)) Rc
lemma oS:X dt xj 10 ym:=n2 ym (b3 (O (I af6)) Rd)
lemma D0:d5 fg 7:=d6 (a3 (N (H ai4)) (b7 v5))
set_option maxHeartbeats 0 in
lemma jU:a6 dt vs vm bv cd 0x24924862 10 zp Lm wn=true:=by decide +kernel
lemma oT:X dt wn 10 zp:=c0 (b4 (N am3) (G (H (F e7)))) (E (V 4079 D0) (E Ra (E (V 4079 v4) (E (V 4079 q8) (E (V 4079 C3) a5))))) jU
lemma oU:X dt wn 10 ym:=c7 br (N (F af2)) oS (c6 (N (I ab6)) oT)
lemma oV:X dt wn 10 yk:=c7 bs (O (F af2)) oR (c6 (N (H ab6)) oU)
lemma oW:X dt wn 10 [bn]:=c7 bo (N (I ab9)) oM (c6 ah5 oV)
lemma oX:X dt wn 10 []:=c7 bn (O (I ab9)) oK (c6 ae2 oW)
lemma T5:U dt wn 10:=i9 oX
lemma Re:U jh wp 10:=a3 (O (H ai4)) T5
lemma oY:X dr xp 10 []:=c0 (b4 (O am4) (F (H (F e7)))) (E Qx a5) (I (F t5))
lemma oZ:U dr wt 10:=a3 (N (G ai4)) Rc
lemma pA:X dr xv 10 [bn]:=n2 [bn] (b3 (O (H ag4)) oZ)
lemma D1:d5 fa 5:=d6 (a3 (O (G ai4)) (b7 m7))
lemma Rf:U oh wp 6:=a3 (N (F ai4)) V6
set_option maxHeartbeats 0 in
lemma jV:a6 et rr vp cm dk 0x8a38e2 9 [] Lo xk=true:=by decide +kernel
lemma pB:U et xk 9:=d7 (b4 (N (F (I b6))) (I (G (F e7)))) (E (b3 (O (G af1)) O6) (E (V 3951 D1) (E (V 3951 D3) (E (b3 (N (F af1)) Rf) a5)))) jV
lemma pC:X dr xk 10 yk:=c0 (b4 (O am4) (H (G (F e7)))) (E pB a5) (H (F t5))
lemma pD:U dr wo 10:=a3 (O (F ai4)) Qy
lemma pE:X dr xj 10 ze:=n2 ze (b3 (O (I af6)) pD)
abbrev ai5:=I (I b9)
lemma pF:U mb wn 6:=a3 (N (I ai5)) v9
set_option maxHeartbeats 0 in
lemma jW:a6 dr rq vo bv dk 0x9248e3 10 [br,bt,bo,bn] Lq wn=true:=by decide +kernel
lemma pG:X dr wn 10 [br,bt,bo,bn]:=c0 (b4 (O am4) (G (G (F e7)))) (E pF (E O6 (E (V 4079 v4) (E (V 4079 D3) a5)))) jW
lemma pH:X dr wn 10 ze:=c7 br (N (F af2)) pE (c6 (O (I ai5)) pG)
lemma pI:X dr wn 10 yk:=c7 bt (N (H af9)) pC (c6 (O (H af9)) pH)
lemma pJ:X dr wn 10 [bn]:=c7 bo (N (I ab9)) pA (c6 ah5 pI)
lemma pK:X dr wn 10 []:=c7 bn (O (I ab9)) oY (c6 ae2 pJ)
lemma Bc:U dr wn 10:=i9 pK
lemma pL:U ti wn 11:=d7 (O (I (G j2))) (E Bc a5) (G (F t5))
lemma pM:U 1073483775 wp 11:=a3 (N (H ai5)) pL
lemma Be:d5 sp 8:=d6 (a3 (O (H ai5)) (b7 w9))
lemma pN:U et wp 8:=a3 (N (G ai5)) Az
lemma T8:U nj wk 5:=a3 (O (G ai5)) C6
lemma H5:U iu wk 7:=d7 (N (H (G j2))) (E T8 a5) (F (F t5))
lemma Ru:U tg wk 7:=a3 (N (F ai5)) H5
lemma M9:d5 lj 4:=d6 (a3 (O (F ai5)) (b7 q9))
lemma Rv:U pk wk 8:=d7 (O (H (G j2))) (E Ru (E (V 4094 M9) a5)) (N (I v8))
lemma uH:U lc wk 8:=d7 (N (G (G j2))) (E Ru (E u8 (E u7 a5))) (N (O (I v8)))
lemma uO:U tc wk 9:=d7 (O (G (G j2))) (E Rv (E uH a5)) (O (O (I v8)))
abbrev ai6:=H (I b9)
lemma uQ:U dl wr 9:=a3 (N (I ai6)) uO
lemma uR:X dl ye 9 []:=n2 [] (b3 (O (I ai6)) uQ)
lemma uS:U ie wk 9:=d7 (N (F (G j2))) (E S7 (E Ax a5)) (N (H v8))
lemma uT:U dl wt 9:=a3 (N (H ai6)) uS
lemma uU:X dl yd 9 [bn]:=n2 [bn] (b3 (O (H ai6)) uT)
lemma Sd:U rk wl 6:=a3 (N (G ai6)) V6
lemma Cg:d5 sv 3:=d6 (a3 (O (G ai6)) (b7 I0))
lemma M7:d5 se 3:=d6 (a3 (N (F ai6)) (b7 Uc))
lemma Ch:d5 91542 3:=d6 (a3 (O (F ai6)) (b7 I0))
lemma Sf:U ss wl 6:=d7 (O (F (G j2))) (E (V 4091 Ch) (E (V 4091 I0) (E (V 4091 Cg) a5))) (N (O (H v8)))
set_option maxHeartbeats 0 in
lemma kJ:a6 dl js vl ch dk 0x8a5962 9 yk Of xr=true:=by decide +kernel
lemma uV:X dl xr 9 yk:=c0 (b4 (O ai1) (F (G (F e7)))) (E (b3 ag3 Sd) (E (V 3835 Cg) (E (V 3835 M7) (E (b3 ag3 Sf) a5)))) kJ
lemma Se:U ie wl 9:=d7 (N (I (F j2))) (E Qz (E (V 4091 K6) a5)) (O (O (H v8)))
abbrev ah2:=G (I b9)
lemma uW:U dl wp 9:=a3 (N (I ah2)) Se
lemma uX:X dl xh 9 ym:=n2 ym (b3 (O (G ad6)) uW)
lemma uY:d5 443131520 6:=d6 (a3 (O (I ah2)) (b7 A4))
set_option maxHeartbeats 0 in
lemma kK:a6 dl js vl ch ed 0x259659628e28a2 9 yw Oi wl=true:=by decide +kernel
lemma uZ:X dl wl 9 yw:=c0 (b4 (O ai1) (I (F (F e7)))) (E (V 4091 uY) (E (V 4091 Ay) (E Sd (E (V 4091 C9) (E Sf (E (V 4091 Ch) (E (V 4091 I0) (E (V 4091 Cg) (E (V 4091 M7) a5))))))))) kK
lemma vA:X dl wl 9 ym:=c7 bt (O (I ac2)) uX (c6 (N (H ah2)) uZ)
lemma vB:X dl wl 9 yk:=c7 bs (O (H ac2)) uV (c6 (N (H ab6)) vA)
lemma vC:X dl wl 9 [bn]:=c7 bo (O (H ah2)) uU (c6 ah5 vB)
lemma vD:X dl wl 9 []:=c7 bn (O (I af8)) uR (c6 ae2 vC)
lemma Ci:U dl wl 9:=i9 vD
lemma Sh:U vi wn 9:=a3 (N (G ah2)) Ci
lemma eF:U ie wp 9:=a3 (O (G ah2)) Sh
lemma U1:d5 en 7:=d6 (a3 (N (F ah2)) (b7 A6))
lemma E8:d5 dz 7:=d6 (a3 (O (F ah2)) (b7 U1))
abbrev jD:=j5 dc jr Ls wp
abbrev jE:=t0 dc jr kk cf dh
abbrev Ao:=r6 cf dh ry 13 [63,4032,bR,bq,bL] dc jD
abbrev An:=Ao.flatMap (fun s=>r8 dc cf dh 12 (true,s))
abbrev Ah:=Ab dc jr kk cf dh 12
set_option maxHeartbeats 0 in
lemma Zt:(An.take 9).all (Ah)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zu:(An.drop 9).all (Ah)=true:=by decide +kernel
lemma bJ:An.all (Ah)=true:=Cy Zt Zu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jX:Ao.all (jE 13)=true:=W7 dc jr kk cf dh 10 Ao (by decide +kernel) bJ
lemma pO:X dc wp 13 [63,4032,bR,bq,bL]:=c0 (b4 (O af5) (H (F (F e7)))) (E Qr (E nE (E oJ (E Au (E Re (E pM (E Bd (E (V 3967 v5) (E (V 3967 Be) (E (V 3967 w9) (E pN (E (V 3967 Qv) (E eF (E S4 (E I3 (E (V 3967 m7) (E (V 3967 k9) (E (V 3967 E6) (E (V 3967 D1) (E Rf (E (V 3967 D3) (E (V 3967 E8) a5)))))))))))))))))))))) jX
abbrev ag0:=F (I b9)
lemma pP:X dc wp 13 L9:=c7 63 (N (I ag0)) nD (c6 (O (I ag0)) pO)
lemma pQ:X dc wp 13 ab1:=c7 4032 (N (H ag0)) nC (c6 (O (H ag0)) pP)
lemma pR:X dc wp 13 [bq,bL]:=c7 bR (N (G ag0)) lV (c6 (O (G ag0)) pQ)
lemma pS:X dc wp 13 [bL]:=c7 bq (N (F ag0)) lU (c6 (O (F ag0)) pR)
abbrev ac9:=I (H b9)
lemma pT:X dc wp 13 []:=c7 bL (N (I ac9)) lO (c6 (O (I ac9)) pS)
lemma Bf:U dc wp 13:=i9 pT
lemma T6:U nd wn 13:=a3 (N (H ac9)) Bf
lemma pU:X c4 xp 14 xp:=h9 h7 i0 (O (H ac9)) (b3 (N (H af7)) T6)
lemma T7:U gb wt 6:=a3 (N (G ac9)) S5
abbrev an4:=O (G ac9)
lemma Bh:U mi xe 8:=d7 (O (I (F j2))) (E (b3 an4 T7) (E (b3 (N (F ac9)) W0) (E (b3 an4 Bg) a5))) (N (G v8))
lemma pV:U 6123543 xn 8:=a3 (O (F ac9)) Bh
abbrev ac5:=H (H b9)
lemma pW:U ox xo 8:=d7 (N (H (F j2))) (E (b3 (N (I ac5)) Qh) (E (b3 (N (I ac5)) Bi) a5)) (N (O (G v8)))
lemma pX:U kq xo 9:=d7 (O (H (F j2))) (E pW a5) (O (O (G v8)))
lemma pY:U kq xn 9:=a3 (O (I ac5)) pX
lemma pZ:U 494141469 xo 8:=a3 (N (H ac5)) Bh
lemma qA:U ei xo 9:=d7 (b4 (O am3) (G (F (F e7)))) (E pZ a5) (N (F v8))
lemma qB:U sf xn 9:=a3 (O (H ac5)) qA
lemma Bj:U il wr 7:=a3 (N (G ac5)) H5
lemma Bk:U ox wr 7:=a3 (O (G ac5)) Bj
set_option maxHeartbeats 0 in
lemma jY:a6 jh 4986460 3268995 bv im 0x9a69a38e4861862 11 [] Ly xn=true:=by decide +kernel
abbrev af4:=N (F ac5)
lemma Rg:U jh xn 11:=d7 (N (G (F j2))) (E pV (E pY (E (b3 af4 H3) (E qB (E (b3 af4 S7) (E (b3 (O (F ac5)) Bk) (E (b3 af4 M1) (E (b3 af4 G9) (E (b3 af4 u8) (E (b3 (O (F ac5)) Cw) a5)))))))))) jY
abbrev ai7:=G (H b9)
lemma qC:U ey xo 11:=a3 (N (I ai7)) Rg
lemma qD:X c4 xo 14 xo:=h9 h7 i0 (O (I ai7)) qC
lemma Rh:U jv wl 4:=a3 (N (H ai7)) E3
lemma Bl:U ga wl 6:=a3 (O (H ai7)) S6
lemma Ri:U ol wl 7:=a3 (N (G ai7)) S8
abbrev ad3:=N (H (G b6))
lemma U0:U cq wl 9:=d7 (b4 ad3 (F (F (F e7)))) (E Ct (E S6 (E Bl (E T9 (E Ri (E Rh a5)))))) (N (O (F v8)))
lemma Rj:U ve wl 6:=a3 (O (G ai7)) u9
lemma F1:d5 kh 5:=d6 (a3 (N (F ai7)) (b7 k9))
lemma qE:U el wl 9:=d7 (b4 (O (H (G b6))) (I (I (I e8)))) (E Cs (E Rj (E T3 (E Bl (E T9 (E (V 4091 F1) a5)))))) (O (O (F v8)))
lemma Bm:d5 sr 5:=d6 (a3 (O (F ai7)) (b7 v0))
abbrev am5:=F (H b9)
lemma Bn:d5 mb 5:=d6 (a3 (N (I am5)) (b7 E4))
lemma Rk:U od wl 8:=a3 (O (I am5)) y5
lemma qF:U ic wl 9:=d7 (O (G (F j2))) (E (V 4091 Bm) (E (V 4091 Bn) (E Rj (E Rk (E Ri a5))))) (I (I p3))
abbrev am6:=N (G (G b6))
lemma qG:U cz wl 9:=d7 (b4 am6 (H (I (I e8)))) (E (V 4091 Bm) (E (V 4091 Bn) (E T3 (E y5 (E (V 4091 D0) (E (V 4091 E8) (E S6 a5))))))) (H (I p3))
set_option maxHeartbeats 0 in
lemma jZ:a6 cn gw gr bv lm 0x8619219248648a69a6 11 [] Md wl=true:=by decide +kernel
abbrev ad0:=O (G (G b6))
lemma M3:U cn wl 11:=d7 (b4 ad0 (G (I (I e8)))) (E O7 (E Ue (E Rh (E y5 (E T9 (E U0 (E Bl (E T3 (E qE (E Cs (E qF (E qG a5)))))))))))) jZ
lemma qH:X c4 ye 14 ye:=h9 h7 i0 (N (H am5)) (b3 (N (F af7)) M3)
lemma U3:U ga wr 6:=a3 (O (H am5)) L4
lemma U4:U wh wr 4:=a3 (N (G am5)) Cw
lemma rH:U 203840 wm 4:=a3 (O (G am5)) u7
abbrev ac6:=N (F (F (H b9)))
lemma M4:U ij xg 8:=d7 (N (F (F j2))) (E (b3 ac6 U3) (E Rl (E (b3 ac6 U4) (E (b3 ah6 rH) a5)))) (G (I p3))
lemma U5:d5 mf 5:=d6 (a3 (O (F am5)) (b7 m5))
abbrev ai8:=I (G b9)
lemma A7:d5 ga 5:=d6 (a3 (N (I ai8)) (b7 V5))
lemma U6:d5 cq 8:=t8 (b4 ad3 (F (I (I e8)))) (E E8 (E U5 (E A7 (E x0 (E E9 a5))))) (F (I p3))
lemma M5:U dz xf 8:=a3 (O (I ai8)) L7
lemma qI:U dz ya 8:=a3 (N (H ai8)) M5
lemma qJ:U cq ya 9:=d7 (b4 ad3 (I (H (I e8)))) (E qI a5) (I (H p3))
abbrev ab7:=N (F (G b6))
lemma qK:X cg ya 10 []:=c0 (b4 ab7 (H (H (I e8)))) (E qJ a5) (H (H p3))
lemma qL:U dz xo 8:=a3 (O (H ai8)) M4
lemma qM:X cg xo 10 [bp]:=c0 (b4 ab7 (G (H (I e8)))) (E qL a5) (G (H p3))
lemma qN:X cg xf 10 zu:=c0 (b4 ab7 (F (H (I e8)))) (E M5 a5) (F (H p3))
lemma qO:U en xt 8:=a3 (N (G ai8)) M5
lemma qP:X cg xt 10 ab0:=c0 (b4 ab7 (I (G (I e8)))) (E qO a5) (I (G p3))
lemma D2:U en wy 8:=a3 (O (G ai8)) M4
lemma qQ:X cg wy 10 aa0:=c0 (b4 ab7 (H (G (I e8)))) (E D2 a5) (H (G p3))
lemma qR:U 4526097 wr 4:=a3 (N (F ai8)) L5
lemma qS:d5 pv 8:=d6 (a3 (O (F ai8)) (b7 E7))
set_option maxHeartbeats 0 in
lemma kA:a6 cg gc fe bv dk 0x8648a2 10 [br,bs,bo,bn,bp] Mo wq=true:=by decide +kernel
lemma qT:X cg wq 10 [br,bs,bo,bn,bp]:=c0 (b4 ab7 (G (G (I e8)))) (E (V 4087 U1) (E (V 4087 E8) (E (V 4087 C8) (E (V 4087 qS) a5)))) kA
abbrev ah3:=H (G b9)
lemma qU:X cg wq 10 aa0:=c7 br (N (I ah3)) qQ (c6 (O (I ah3)) qT)
lemma qV:X cg wq 10 ab0:=c7 bs (N (H ah3)) qP (c6 (O (H ah3)) qU)
lemma qW:X cg wq 10 zu:=c7 bo (N (G ah3)) qN (c6 (O (G ah3)) qV)
lemma qX:X cg wq 10 [bp]:=c7 bn (N (F ah3)) qM (c6 (N (G ab8)) qW)
lemma qY:X cg wq 10 []:=c7 bp (O (F ah3)) qK (c6 (N (F ab8)) qX)
lemma qZ:X cg xg 10 [bq]:=c0 (b4 ab7 (F (G (I e8)))) (E M4 a5) (G (G p3))
abbrev ae8:=G (G b9)
lemma rA:U ij xz 8:=a3 (N (I ae8)) L7
lemma rB:X cg xz 10 [bq,bn]:=c0 (b4 ab7 (I (F (I e8)))) (E rA a5) (F (G p3))
lemma Rm:U gu xe 8:=a3 (O (I ae8)) M4
lemma rC:X cg xe 10 aa9:=c0 (b4 ab7 (H (F (I e8)))) (E Rm a5) (I (F p3))
lemma rD:U gu xy 8:=a3 (N (H ae8)) M5
lemma rE:X cg xy 10 aa3:=c0 (b4 ab7 (G (F (I e8)))) (E rD a5) (H (F p3))
lemma rF:U gu xi 8:=a3 (O (H ae8)) D2
lemma rG:X cg xi 10 zz:=c0 (b4 ab7 (F (F (I e8)))) (E rF a5) (G (F p3))
lemma F0:d5 ij 7:=d6 (a3 (N (G ae8)) (b7 A6))
set_option maxHeartbeats 0 in
lemma kB:a6 cg gc fe bv cd 0x258618a2 10 [bq,br,bs,bo,bn,bp] Mu wm=true:=by decide +kernel
lemma rI:X cg wm 10 [bq,br,bs,bo,bn,bp]:=c0 (b4 ab7 (I (I (H e8)))) (E (V 4093 F0) (E (V 4093 A6) (E (V 4093 U6) (E M6 (E Bp a5))))) kB
lemma rJ:X cg wm 10 zz:=c7 br (O (G ae8)) rG (c6 (N (F ae8)) rI)
abbrev ae0:=F (G b9)
lemma rK:X cg wm 10 aa3:=c7 bs (O (F ae8)) rE (c6 (N (I ae0)) rJ)
lemma rL:X cg wm 10 aa9:=c7 bo (O (I ae0)) rC (c6 (N (H ae0)) rK)
lemma rM:X cg wm 10 [bq,bn]:=c7 bp (O (H ae0)) rB (c6 (N (G ae0)) rL)
lemma rN:X cg wm 10 [bq]:=c7 bn (O (F ab9)) qZ (c6 (O (G ae0)) rM)
lemma rO:X cg wl 10 ab4:=c0 (b4 ab7 (H (I (H e8)))) (E U0 (E Cu a5)) (F (F p3))
lemma Rn:U pv wk 9:=a3 (N (F ae0)) Bb
lemma rP:X cg wk 10 yo:=c0 (b4 ab7 (G (I (H e8)))) (E H3 (E Rn a5)) (I (I p4))
lemma rQ:X cq xf 9 []:=c0 (b4 ad3 (F (I (H e8)))) (E M5 a5) (H (I p4))
lemma rR:X cq yd 9 [bq]:=n2 [bq] (b3 (O (F ae0)) U0)
abbrev ai9:=I (F b9)
lemma Ro:U fz wy 7:=a3 (N (I ai9)) F4
lemma Bq:U ew xm 7:=a3 (O (I ai9)) Ro
lemma rS:U pc xm 8:=d7 (O (F (F j2))) (E Bq a5) (G (I p4))
lemma rT:U mi xm 8:=a3 (N (H ai9)) rS
lemma rU:X cq xm 9 zv:=c0 (b4 ad3 (I (H (H e8)))) (E rT a5) (F (I p4))
lemma rV:X cq xe 9 ab3:=c0 (b4 ad3 (H (H (H e8)))) (E Bh a5) (I (H p4))
lemma rW:U pw wt 6:=a3 (O (H ai9)) Cr
set_option maxHeartbeats 0 in
lemma kC:a6 cq ks jg bz dk 0x8e28a4 9 yj Nb wt=true:=by decide +kernel
lemma rX:X cq wt 9 yj:=c0 (b4 ad3 (G (H (H e8)))) (E Bg (E rW (E T7 (E (V 3583 C8) a5)))) kC
lemma rY:X cq wt 9 ab3:=c7 4032 (N (G ai9)) rV (c6 (O (G ai9)) rX)
lemma rZ:X cq wt 9 zv:=c7 63 (N (F ai9)) rU (c6 (O (F ai9)) rY)
abbrev ag1:=H (F b9)
lemma sA:X cq wt 9 [bq]:=c7 bR (N (I ag1)) rR (c6 (O (I ag1)) rZ)
lemma sB:X cq wt 9 []:=c7 bq (N (H ag1)) rQ (c6 (O (H ag1)) sA)
lemma Br:U cq wt 9:=i9 sB
lemma sC:X cg wt 10 yj:=c0 (b4 ab7 (F (H (H e8)))) (E Br a5) (H (H p4))
lemma sD:U me wz 9:=a3 (N (G ag1)) Cu
lemma sE:X cg wz 10 zr:=c0 (b4 ab7 (I (G (H e8)))) (E sD a5) (G (H p4))
lemma Rp:U ee wo 9:=a3 (O (G ag1)) H3
lemma sF:X cg wo 10 zj:=c0 (b4 ab7 (H (G (H e8)))) (E Rp a5) (F (H p4))
lemma kD:a6 cg gc fe bv cu 0x9219658e3 10 yz Ng wr=true:=by decide +kernel
lemma sG:X cg wr 10 yz:=c0 (b4 ab7 (G (G (H e8)))) (E L4 (E U3 (E Qg (E U4 (E Rq (E (V 3071 w8) a5)))))) kD
lemma v6:d5 io 5:=d6 (a3 (N (F ag1)) (b7 q4))
lemma y4:d5 fl 5:=d6 (a3 (O (F ag1)) (b7 q4))
abbrev ag2:=G (F b9)
lemma sH:d5 11799405 6:=d6 (a3 (N (I ag2)) (b7 x3))
set_option maxHeartbeats 0 in
lemma kE:a6 cg gc fe bv lm 0x9639a49248a29248a2 10 [63,4032,bR,bq,br,bo,bn,bp] Nh a4=true:=by decide +kernel
lemma sI:X cg a4 10 [63,4032,bR,bq,br,bo,bn,bp]:=c0 (b4 ab7 (F (G (H e8)))) (E (b7 E8) (E (b7 A6) (E (b7 v6) (E (b7 U5) (E (b7 F0) (E (b7 U1) (E (b7 A7) (E (b7 y4) (E (b7 w8) (E (b7 M7) (E (b7 sH) (E (b7 Ub) a5)))))))))))) kE
lemma sJ:X cg a4 10 yz:=c7 bn al5 sG (c6 (O (I ag2)) sI)
lemma sK:X cg a4 10 zj:=c7 br (N (H ag2)) sF (c6 (O (H ag2)) sJ)
lemma sL:X cg a4 10 zr:=c7 bp an2 sE (c6 (N (G ag2)) sK)
lemma sM:X cg a4 10 yj:=c7 bo an1 sC (c6 (O (G ag2)) sL)
lemma sN:X cg a4 10 yo:=c7 63 an3 rP (c6 (N (F ac3)) sM)
lemma sO:X cg a4 10 ab4:=c7 bR al8 rO (c6 (N (F ag2)) sN)
lemma sP:X cg a4 10 [bq]:=c7 4032 al6 rN (c6 (O (F ag2)) sO)
lemma sQ:X cg a4 10 []:=c7 bq al7 qY (c6 (O (H ag1)) sP)
lemma Rr:d5 cg 10:=d6 (i9 sQ)
abbrev aj0:=F (F b9)
lemma Rs:U fo wk 7:=a3 (N (I aj0)) A3
lemma M8:d5 jl 5:=d6 (a3 (O (I aj0)) (b7 v0))
lemma Bs:U ft wk 8:=d7 (I (I m2)) (E A3 (E (V 4094 M8) (E C6 a5))) (I (G p4))
lemma Rt:U s7 wk 8:=a3 (N (H aj0)) Bs
lemma sR:U 47244823340 wk 7:=a3 (O (H aj0)) A3
lemma sS:U mu wk 7:=a3 (N (G aj0)) A3
lemma Rw:U s8 wk 8:=a3 (O (G aj0)) Rv
set_option maxHeartbeats 0 in
lemma kF:a6 ms 4299294236 60141193504 ch im 0x8628a19229248a4 10 [] Nk wk=true:=by decide +kernel
lemma Bt:U ms wk 10:=d7 (H (I m2)) (E T8 (E Rs (E (V 4094 w8) (E (V 4094 C8) (E H5 (E (V 4094 Qn) (E Rt (E sR (E sS (E Rw a5)))))))))) kF
lemma Bu:U je wr 10:=a3 (N (F aj0)) Bt
lemma sT:U pd wr 7:=d7 (G (I m2)) (E U3 a5) (H (G p4))
lemma sU:U 208000 wr 4:=a3 (O (F aj0)) s0
abbrev ae1:=I (I c8)
lemma sV:U 15445632 wr 7:=a3 (N (I ae1)) A3
lemma Bv:U pt wk 7:=a3 (O (I ae1)) A3
lemma fD:X dp ww 9 []:=c0 (b4 (O (F (G b6))) (I (F (H e8)))) (E (b3 ac1 u7) (E (b3 ac1 I2) (E (b3 ac1 E3) (E Bx (E (b3 ac1 Bv) a5))))) (G (G p4))
lemma Co:U pu wu 4:=a3 (N (H ae1)) qR
lemma gO:X dp xw 9 [br]:=c0 (b4 (O (F (G b6))) (H (F (H e8)))) (E (b3 (O (H ae1)) u7) (E (b3 (O (H ae1)) I2) (E (b3 (O (H ae1)) E3) (E (b3 (O (H ae1)) u9) (E (b3 (O (H ae1)) Bv) (E (b3 (N (G ae1)) Co) a5)))))) (F (G p4))
set_option maxHeartbeats 0 in
lemma aY:a6 dp uk ug os cd 0x218a4924 9 [br,bs] Hh wk=true:=by decide +kernel
lemma gP:X dp wk 9 [br,bs]:=c0 (b4 (O (F (G b6))) (G (F (H e8)))) (E u7 (E I2 (E E3 (E u9 (E Bv a5))))) aY
lemma fE:X dp wk 9 [br]:=c7 bs (O (G ae1)) gO (c6 (N (F ae1)) gP)
lemma fF:X dp wk 9 []:=c7 br (N (H ac8)) fD (c6 (O (H ac8)) fE)
lemma N0:U dp wk 9:=i9 fF
set_option maxHeartbeats 0 in
lemma kG:a6 kq 4982364 ud ou dk 0x924861 9 [] Nm xg=true:=by decide +kernel
lemma Rx:U kq xg 9:=d7 (N (F (I m2))) (E (b3 ac6 Bk) (E (b3 ac6 Bj) (E (b3 ah6 C5) (E (b3 ah6 U2) a5)))) kG
set_option maxHeartbeats 0 in
lemma kH:a6 16777215 5117532 11659683 ra fd ux 12 [] Nn xg=true:=by decide +kernel
lemma sW:U 16777215 xg 12:=d7 (O (F (I m2))) (E (V 3069 H1) (E (V 3069 w8) (E (b3 ah6 U2) (E M4 (E (V 3069 E9) (E (V 3069 U6) (E (V 3069 Rr) (E (b3 ac6 Bu) (E (b3 ac6 sT) (E (b3 ac6 U4) (E (b3 ac6 sU) (E (b3 ah6 C5) (E (b3 ac6 sV) (E Rx (E (V 3069 Ch) a5))))))))))))))) kH
lemma sX:X c4 xg 14 xg:=h9 h7 i0 (O (F ae1)) sW
abbrev ag5:=H (I c8)
lemma sY:X c4 xn 14 xn:=h9 h7 i0 (N (I ag5)) Rg
lemma Bw:U fo wz 8:=a3 (O (I ag5)) A0
lemma sZ:U mu wz 8:=a3 (N (H ag5)) A0
abbrev ad4:=I (F b6)
lemma tA:X cj wz 11 []:=c0 (b4 (N ad4) (F (F (H e8)))) (E Bw (E sZ a5)) (I (F p4))
lemma v7:d5 fs 5:=d6 (a3 (O (H ag5)) (b7 k9))
lemma N1:d5 gi 7:=d6 (a3 (N (G ag5)) (b7 A6))
lemma Iq:U ej xi 8:=a3 (O (G ag5)) D2
lemma fI:X cx xi 9 []:=c0 (b4 (O ad4) (I (I (G e8)))) (E (V 4029 y4) (E (V 4029 v7) (E Iq (E (V 4029 N1) (E (b3 (N (F ag5)) z9) a5))))) (H (F p4))
lemma Tb:U gi xe 8:=a3 (O (F ag5)) D2
lemma gS:X cx xe 9 [br]:=c0 (b4 (O ad4) (H (I (G e8)))) (E (V 3581 y4) (E (V 3581 v7) (E (V 3581 v5) (E Tb (E (b3 (N (F ac9)) z9) a5))))) (G (F p4))
lemma iC:X cx xd 9 zl:=c0 (b4 (O ad4) (G (I (G e8)))) (E (V 3965 y4) (E (V 3965 v7) (E L7 (E (V 3965 N1) (E (b3 an0 z9) a5))))) (F (F p4))
abbrev ae9:=G (I c8)
lemma Cp:U pp wu 8:=a3 (N (I ae9)) y5
lemma iP:X cx xy 9 zy:=c0 (b4 (O ad4) (F (I (G e8)))) (E (V 3837 y4) (E (V 3837 v7) (E (V 3837 v5) (E (V 3837 N1) (E (b3 (O (I ae9)) z9) (E (b3 (N (H ae9)) Cp) a5)))))) (I (I p5))
lemma bE:a6 cx pa nv bz cd 0x248618e3 9 [br,bt,bs,bo] If wm=true:=by decide +kernel
lemma iQ:X cx wm 9 [br,bt,bs,bo]:=c0 (b4 (O ad4) (I (H (G e8)))) (E (V 4093 y4) (E (V 4093 v7) (E (V 4093 v5) (E (V 4093 N1) (E z9 a5))))) bE
lemma iD:X cx wm 9 zy:=c7 bs (O (F ae8)) iP (c6 (O (H ae9)) iQ)
lemma gT:X cx wm 9 zl:=c7 bt (N (G ae9)) iC (c6 (O (G ae9)) iD)
lemma fJ:X cx wm 9 [br]:=c7 bo (O (I ae0)) gS (c6 (O (I ac8)) gT)
lemma fK:X cx wm 9 []:=c7 br (O (G ae8)) fI (c6 (O (H ac8)) fJ)
lemma N2:U cx wm 9:=i9 fK
lemma tB:U ip wr 9:=a3 (N (F ae9)) N2
lemma tC:U mt wr 9:=a3 (O (F ae9)) N2
lemma tD:X cj wr 11 [bp]:=c0 (b4 (N ad4) (H (H (G e8)))) (E tB (E tC a5)) (H (I p5))
abbrev aj1:=F (I c8)
lemma tE:U mz wu 8:=a3 (N (I aj1)) y5
lemma tF:U sk wu 9:=a3 (O (I aj1)) Uf
lemma tG:X cj wu 11 zu:=c0 (b4 (N ad4) (G (H (G e8)))) (E tE (E tF a5)) (G (I p5))
lemma tH:U fg xn 8:=a3 (N (H aj1)) D2
lemma tI:X cz xn 9 []:=c0 (b4 am6 (F (H (G e8)))) (E tH a5) (F (I p5))
lemma Bz:U rl ww 7:=a3 (O (H aj1)) By
lemma tJ:U en ww 8:=d7 (I (H m2)) (E Bz a5) (I (H p5))
lemma tK:U dz ww 8:=a3 (N (G aj1)) tJ
lemma tL:X cz ww 9 [bn]:=c0 (b4 am6 (I (G (G e8)))) (E tK a5) (H (H p5))
set_option maxHeartbeats 0 in
lemma kI:a6 cz ru rg bz cu 0x8e28a18e3 9 [br,bn] Nv wk=true:=by decide +kernel
lemma tM:X cz wk 9 [br,bn]:=c0 (b4 am6 (H (G (G e8)))) (E (V 4094 V5) (E (V 4094 v3) (E A3 (E Rb (E Ry (E (V 4094 q8) a5)))))) kI
lemma tN:X cz wk 9 [bn]:=c7 br (N (H ac8)) tL (c6 (O (G aj1)) tM)
lemma tO:X cz wk 9 []:=c7 bn (N (F aj1)) tI (c6 ae2 tN)
lemma H6:U cz wk 9:=i9 tO
lemma Rz:U cx wo 9:=a3 (O (F aj1)) H6
abbrev aj2:=I (H c8)
lemma tP:U ip wo 9:=a3 (N (I aj2)) Rz
lemma tQ:U mt wo 9:=a3 (O (I aj2)) H6
lemma tR:X cj wo 11 aa8:=c0 (b4 (N ad4) (G (G (G e8)))) (E tP (E tQ a5)) (G (H p5))
lemma tS:U mz wv 8:=a3 (N (H aj2)) A0
lemma tT:X cj wv 11 aa2:=c0 (b4 (N ad4) (F (G (G e8)))) (E tS a5) (F (H p5))
lemma tU:X cj wp 11 zw:=c0 (b4 (N ad4) (I (F (G e8)))) (E Au a5) (I (G p5))
lemma tV:U ip wq 9:=a3 (O (H aj2)) N2
lemma tW:X cj wq 11 zm:=c0 (b4 (N ad4) (H (F (G e8)))) (E tV a5) (H (G p5))
lemma N3:d5 lf 7:=d6 (a3 (N (G aj2)) (b7 A6))
lemma N4:d5 lg 7:=d6 (a3 (O (G aj2)) (b7 A6))
lemma x4:d5 fm 8:=d6 (a3 (N (F aj2)) (b7 w9))
lemma N7:U oi wm 7:=a3 (O (F aj2)) H5
lemma fL:X el wm 8 []:=c0 (b4 (O (H (G b6))) (G (F (G e8)))) (E (V 4093 x0) (E (V 4093 v3) (E (V 4093 q8) (E (V 4093 A7) (E (V 4093 F1) (E N7 a5)))))) (G (G p5))
lemma gU:X el wr 8 [4032]:=c0 (b4 (O (H (G b6))) (F (F (G e8)))) (E (V 3071 x0) (E (V 3071 v3) (E (V 3071 q8) (E U3 (E (V 3071 F1) a5))))) (F (G p5))
set_option maxHeartbeats 0 in
lemma aZ:a6 el s3 sq cm cd 0x228a28a2 8 [4032,bn] Hl a4=true:=by decide +kernel
lemma gV:X el a4 8 [4032,bn]:=c0 (b4 (O (H (G b6))) (I (I (F e8)))) (E (b7 x0) (E (b7 v3) (E (b7 q8) (E (b7 A7) (E (b7 F1) a5))))) aZ
abbrev aj3:=H (H c8)
lemma fM:X el a4 8 [4032]:=c7 bn al5 gU (c6 (N (I aj3)) gV)
lemma fN:X el a4 8 []:=c7 4032 al6 fL (c6 (O (I aj3)) fM)
lemma Ca:d5 el 8:=d6 (i9 fN)
lemma N5:d5 ld 8:=d6 (a3 (N (H aj3)) (b7 Ca))
lemma F2:d5 fx 5:=d6 (a3 (O (H aj3)) (b7 v0))
lemma Iw:U fo wl 8:=a3 (N (G aj3)) Cp
lemma eM:X cj wl 11 zg:=c0 (b4 (N ad4) (H (I (F e8)))) (E (V 4091 N3) (E (V 4091 N4) (E (V 4091 F0) (E (V 4091 x4) (E (V 4091 N5) (E (V 4091 F2) (E (V 4091 v7) (E (V 4091 H0) (E (V 4091 m5) (E (V 4091 k9) (E (V 4091 w8) (E (V 4091 A7) (E (V 4091 v0) (E (V 4091 v6) (E (V 4091 M0) (E (V 4091 H1) (E (V 4091 q9) (E Iw a5)))))))))))))))))) (I (F p5))
lemma gE:X cj wk 11 yy:=c0 (b4 (N ad4) (G (I (F e8)))) (E (V 4094 N3) (E (V 4094 N4) (E (V 4094 F0) (E (V 4094 x4) (E (V 4094 N5) (E (V 4094 F2) (E (V 4094 v7) (E (V 4094 H0) (E (V 4094 m5) (E (V 4094 k9) (E (V 4094 w8) (E (V 4094 A7) (E (V 4094 v0) (E (V 4094 v6) (E (V 4094 M0) (E (V 4094 H1) (E (V 4094 q9) (E At a5)))))))))))))))))) (H (F p5))
lemma A8:d5 jb 6:=d6 (a3 (O (G aj3)) (b7 A4))
lemma fO:X df xg 8 []:=c0 (b4 (N ai1) (F (I (F e8)))) (E (b3 ah6 C5) (E (V 3069 N9) (E (b3 ac6 Bk) (E (V 3069 A8) (E (V 3069 C9) a5))))) (G (F p5))
lemma Tf:U fa wt 6:=a3 (N (F aj3)) u9
lemma gW:X df xe 8 [bn]:=c0 (b4 (N ai1) (I (H (F e8)))) (E (b3 (N (F ac9)) C5) (E (V 3581 N9) (E (V 3581 A8) (E (V 3581 C9) (E (b3 an4 Tf) a5))))) (F (F p5))
lemma iE:X df xd 8 yk:=c0 (b4 (N ai1) (H (H (F e8)))) (E (b3 an0 C5) (E (V 3965 N9) (E (V 3965 A8) (E (b3 al4 V3) (E (b3 al4 I3) a5))))) (I (I o3))
lemma iH:X df wm 8 ze:=c0 (b4 (N ai1) (G (H (F e8)))) (E C5 (E (V 4093 N9) (E (V 4093 A8) (E (V 4093 C9) a5)))) (H (I o3))
lemma gX:X df wm 8 yk:=c7 bt (N (G ae9)) iE (c6 (O (H af9)) iH)
lemma fP:X df wm 8 [bn]:=c7 bo (O (I ae0)) gW (c6 ah5 gX)
lemma fQ:X df wm 8 []:=c7 bn (O (F ab9)) fO (c6 ae2 fP)
lemma Cc:U df wm 8:=i9 fQ
lemma Cd:U jj wm 8:=a3 (O (F aj3)) Cc
set_option maxHeartbeats 0 in
lemma bB:a6 cj gl fw cl de ib 11 yp Hs wm=true:=by decide +kernel
lemma hU:X cj wm 11 yp:=c0 (b4 (N ad4) (F (H (F e8)))) (E (V 4093 N3) (E (V 4093 N4) (E (V 4093 F0) (E (V 4093 x4) (E (V 4093 N5) (E (V 4093 F2) (E (V 4093 v7) (E (V 4093 H0) (E (V 4093 m5) (E (V 4093 k9) (E (V 4093 w8) (E (V 4093 A7) (E (V 4093 v0) (E (V 4093 v6) (E (V 4093 M0) (E (V 4093 H1) (E (V 4093 q9) (E Cd a5)))))))))))))))))) bB
set_option maxHeartbeats 0 in
lemma bC:a6 cj gl fw cl dg ty 11 [63,4032,bR,bq,bu,br,bt,bs,bn,bp] Ht a4=true:=by decide +kernel
lemma hV:X cj a4 11 [63,4032,bR,bq,bu,br,bt,bs,bn,bp]:=c0 (b4 (N ad4) (I (G (F e8)))) (E (b7 N3) (E (b7 N4) (E (b7 F0) (E (b7 x4) (E (b7 N5) (E (b7 F2) (E (b7 v7) (E (b7 H0) (E (b7 m5) (E (b7 k9) (E (b7 w8) (E (b7 A7) (E (b7 v0) (E (b7 v6) (E (b7 M0) (E (b7 H1) (E (b7 q9) a5))))))))))))))))) bC
abbrev ag6:=G (H c8)
lemma gF:X cj a4 11 yp:=c7 4032 al6 hU (c6 (N (I ag6)) hV)
lemma eN:X cj a4 11 yy:=c7 63 an3 gE (c6 (O (I ag6)) gF)
lemma tX:X cj a4 11 zg:=c7 bR al8 eM (c6 (N (H ag6)) eN)
lemma tY:X cj a4 11 zm:=c7 bq al7 tW (c6 (O (H ag6)) tX)
lemma tZ:X cj a4 11 zw:=c7 bt (O (I ab8)) tU (c6 (N (G ag6)) tY)
lemma uA:X cj a4 11 aa2:=c7 bu (O (G ag6)) tT (c6 (N (F ag6)) tZ)
lemma uB:X cj a4 11 aa8:=c7 br (N (H ag2)) tR (c6 (O (F ag6)) uA)
abbrev aj4:=F (H c8)
lemma uC:X cj a4 11 zu:=c7 bs (N (H ae7)) tG (c6 (N (I aj4)) uB)
lemma uD:X cj a4 11 [bp]:=c7 bn al5 tD (c6 (N (G ab8)) uC)
lemma uE:X cj a4 11 []:=c7 bp an2 tA (c6 (N (F ab8)) uD)
lemma N6:d5 cj 11:=d6 (i9 uE)
lemma Cb:d5 pg 11:=d6 (a3 (O (I aj4)) (b7 N6))
lemma uF:d5 425985625 6:=d6 (a3 (N (H aj4)) (b7 E9))
lemma Sa:U jn wm 7:=a3 (O (H aj4)) H5
lemma uG:U og wm 8:=a3 (N (G aj4)) Rw
lemma N8:d5 kz 6:=d6 (a3 (O (G aj4)) (b7 x3))
lemma Sl:U vh xg 9:=a3 (N (F aj4)) Rx
abbrev ac0:=N (H (F b6))
lemma eO:X cc xg 11 []:=c0 (b4 ac0 (H (G (F e8)))) (E Sl a5) (G (I o3))
lemma gM:X cc xd 11 [bn]:=c0 (b4 ac0 (G (G (F e8)))) (E (b3 al4 Re) a5) (F (I o3))
lemma Ce:U ey wu 10:=a3 (O (F aj4)) T5
lemma hY:X cc xy 11 [bt,bn]:=c0 (b4 ac0 (F (G (F e8)))) (E (b3 (N (H ae9)) Ce) a5) (I (H o3))
abbrev ag7:=I (G c8)
lemma It:U sf wo 9:=a3 (N (I ag7)) T2
lemma iK:X cc xi 11 zx:=c0 (b4 ac0 (I (F (F e8)))) (E (b3 (O (I ag7)) It) a5) (H (H o3))
lemma Tg:U ff wt 9:=a3 (N (H ag7)) H3
lemma iT:X cc xe 11 aa1:=c0 (b4 ac0 (H (F (F e8)))) (E (b3 an4 Tg) a5) (G (H o3))
set_option maxHeartbeats 0 in
lemma bF:a6 cc fk fj cb cy 0x228a28a28e3 11 yx Ii wm=true:=by decide +kernel
lemma iU:X cc wm 11 yx:=c0 (b4 ac0 (G (F (F e8)))) (E N7 (E (V 4093 v5) (E U7 (E uG (E M6 (E Cd (E Cc a5))))))) bF
lemma iM:X cc wm 11 aa1:=c7 bo (O (I ae0)) iT (c6 (O (H ag7)) iU)
lemma hZ:X cc wm 11 zx:=c7 br (O (G ae8)) iK (c6 (N (G ag7)) iM)
lemma gN:X cc wm 11 [bt,bn]:=c7 bs (O (F ae8)) hY (c6 (O (G ag7)) hZ)
lemma eP:X cc wm 11 [bn]:=c7 bt (N (G ae9)) gM (c6 (N (F ag7)) gN)
lemma eQ:X cc wm 11 []:=c7 bn (O (F ab9)) eO (c6 ae2 eP)
lemma uI:U cc wm 11:=i9 eQ
lemma uJ:U cc wr 11:=a3 (O (F ag7)) uI
lemma uK:X cc wr 11 []:=n2 [] uJ
abbrev ag8:=H (G c8)
lemma Sb:U ff wq 9:=a3 (N (I ag8)) Rp
lemma uL:U jo wq 9:=a3 (O (I ag8)) Bb
lemma Sc:U cc wq 11:=d7 (b4 ac0 (F (F (F e8)))) (E Sb (E uL a5)) (F (H o3))
lemma uM:U cc wt 11:=a3 (N (H ag8)) Sc
lemma uN:X cc wt 11 [bn]:=n2 [bn] uM
lemma Sg:U lz wu 9:=a3 (O (H ag8)) Ci
lemma fG:X cc xr 11 yk:=c0 (b4 ac0 (I (I (I e9)))) (E (b3 (N (G ag8)) Ce) (E (b3 (N (G ag8)) Cf) (E (V 3835 Ba) (E (b3 (N (G ag8)) Sg) (E (V 3835 v6) (E (V 3835 q4) (E (V 3835 M7) (E (b3 ag3 Ci) (E (b3 ag3 Se) a5))))))))) (I (G o3))
lemma fH:X cc wu 11 [bR,bo,bn]:=c0 (b4 ac0 (H (I (I e9)))) (E Ce (E Cf (E (V 3839 Ba) (E Sg (E (V 3839 v6) (E (V 3839 q4) (E (V 3839 M7) a5))))))) (H (G o3))
lemma vE:X cc wu 11 yk:=c7 bR (O (G ag8)) fG (c6 (N (F ag8)) fH)
lemma O0:d5 jo 8:=d6 (a3 (O (F ag8)) (b7 E7))
lemma vF:U cc wn 11:=d7 (b4 ac0 (G (I (I e9)))) (E T5 (E O6 (E Qw (E (V 4079 O0) (E Sh (E (V 4079 D1) (E Bc a5))))))) (G (G o3))
abbrev af3:=G (G c8)
lemma vG:U cc wp 11:=a3 (N (I af3)) vF
lemma vH:X cc wp 11 ym:=n2 ym vG
lemma vI:X cc wo 11 yw:=c0 (b4 ac0 (F (I (I e9)))) (E Rd a5) (F (G o3))
lemma vJ:X cc wq 11 yx:=n2 yx Sc
lemma vK:U dr wl 10:=a3 (O (I af3)) T5
lemma vL:X cc wl 11 zn:=c0 (b4 ac0 (I (H (I e9)))) (E vK a5) (I (F o3))
lemma U8:d5 jn 6:=d6 (a3 (N (H af3)) (b7 Qp))
set_option maxHeartbeats 0 in
lemma aV:a6 cc fk fj cb dh rz 11 zh Ge wm=true:=by decide +kernel
lemma eK:X cc wm 11 zh:=c0 (b4 ac0 (H (H (I e9)))) (E (V 4093 D0) (E (V 4093 O0) (E (V 4093 E7) (E (V 4093 D1) (E (V 4093 v4) (E (V 4093 q8) (E (V 4093 D3) (E (V 4093 C9) (E (V 4093 y4) (E (V 4093 v2) (E (V 4093 m7) (E (V 4093 k9) (E (V 4093 v6) (E (V 4093 q4) (E (V 4093 A8) (E Sa (E (V 4093 C3) (E N7 (E M6 (E U7 (E Cc (E Cd a5)))))))))))))))))))))) aV
lemma gC:X cc wn 11 yv:=c0 (b4 ac0 (G (H (I e9)))) (E (V 4079 D0) (E (V 4079 O0) (E (V 4079 E7) (E (V 4079 D1) (E (V 4079 v4) (E (V 4079 q8) (E (V 4079 D3) (E (V 4079 C9) (E (V 4079 y4) (E (V 4079 v2) (E (V 4079 m7) (E (V 4079 k9) (E (V 4079 v6) (E (V 4079 q4) (E (V 4079 A8) (E (V 4079 U8) (E (V 4079 C3) (E Bc a5)))))))))))))))))) (H (F o3))
lemma eU:X ec xm 9 []:=c0 (b4 (O (H (F b6))) (F (H (I e9)))) (E Bq (E (b3 ae3 H4) (E (b3 ae3 g8) (E (V 3582 y3) (E (V 3582 A5) (E (V 3582 K6) (E (V 3582 T4) a5))))))) (G (F o3))
lemma gK:X ec xl 9 [bo]:=c0 (b4 (O (H (F b6))) (I (G (I e9)))) (E (b3 al2 M2) (E (b3 al2 H4) (E (b3 al2 g8) (E (b3 (O (F ac8)) Bd) (E (V 3966 A5) (E (V 3966 K6) (E (V 3966 T4) a5))))))) (F (F o3))
lemma hW:X ec ww 9 [bt,bo]:=c0 (b4 (O (H (F b6))) (H (G (I e9)))) (E (b3 ac1 M2) (E (b3 ac1 H4) (E (b3 ac1 g8) (E (V 4030 y3) (E (V 4030 A5) (E (b3 (O (H ab5)) Cr) (E (V 4030 T4) a5))))))) (I (I o4))
set_option maxHeartbeats 0 in
lemma bD:a6 ec s2 s4 cr cy 0x228e38e48a2 9 zy Hv wk=true:=by decide +kernel
lemma hX:X ec wk 9 zy:=c0 (b4 (O (H (F b6))) (G (G (I e9)))) (E M2 (E H4 (E g8 (E (V 4094 y3) (E (V 4094 A5) (E (V 4094 K6) (E (V 4094 T4) a5))))))) bD
lemma gL:X ec wk 9 [bt,bo]:=c7 br (N (H ac8)) hW (c6 (O (H af3)) hX)
lemma eV:X ec wk 9 [bo]:=c7 bt (N (I ag4)) gK (c6 (N (G af3)) gL)
lemma eW:X ec wk 9 []:=c7 bo (N (I ac8)) eU (c6 (O (G af3)) eV)
lemma Al:U ec wk 9:=i9 eW
lemma hJ:X cc wk 11 yn:=c0 (b4 ac0 (F (G (I e9)))) (E (V 4094 D0) (E (V 4094 O0) (E (V 4094 E7) (E (V 4094 D1) (E (V 4094 v4) (E (V 4094 q8) (E (V 4094 D3) (E (V 4094 C9) (E (V 4094 y4) (E (V 4094 v2) (E (V 4094 m7) (E (V 4094 k9) (E (V 4094 v6) (E (V 4094 q4) (E (V 4094 A8) (E (V 4094 U8) (E (V 4094 C3) (E Al a5)))))))))))))))))) (H (I o4))
set_option maxHeartbeats 0 in
lemma bA:a6 cc fk fj cb dg tz 11 [63,4032,bR,bq,bL,br,bt,bs,bo,bn] Hr a4=true:=by decide +kernel
lemma hQ:X cc a4 11 [63,4032,bR,bq,bL,br,bt,bs,bo,bn]:=c0 (b4 ac0 (I (F (I e9)))) (E (b7 D0) (E (b7 O0) (E (b7 E7) (E (b7 D1) (E (b7 v4) (E (b7 q8) (E (b7 D3) (E (b7 C9) (E (b7 y4) (E (b7 v2) (E (b7 m7) (E (b7 k9) (E (b7 v6) (E (b7 q4) (E (b7 A8) (E (b7 U8) (E (b7 C3) a5))))))))))))))))) bA
lemma gD:X cc a4 11 yn:=c7 63 an3 hJ (c6 (N (F af3)) hQ)
abbrev aj5:=F (G c8)
lemma eL:X cc a4 11 yv:=c7 bL (O (F af3)) gC (c6 (N (I aj5)) gD)
lemma vM:X cc a4 11 zh:=c7 4032 al6 eK (c6 (O (I aj5)) eL)
lemma vN:X cc a4 11 zn:=c7 bR al8 vL (c6 (N (H aj5)) vM)
lemma vO:X cc a4 11 yx:=c7 bq al7 vJ (c6 (O (H aj5)) vN)
lemma vQ:X cc a4 11 yw:=c7 br (N (H ag2)) vI (c6 (N (G aj5)) vO)
lemma vR:X cc a4 11 ym:=c7 bt (O (I ab8)) vH (c6 (N (H ah2)) vQ)
lemma vS:X cc a4 11 yk:=c7 bs (N (H ae7)) vE (c6 (N (H ab6)) vR)
lemma vT:X cc a4 11 [bn]:=c7 bo an1 uN (c6 ah5 vS)
lemma vU:X cc a4 11 []:=c7 bn al5 uK (c6 ae2 vT)
lemma Cj:d5 cc 11:=d6 (i9 vU)
lemma U9:d5 ng 10:=d6 (a3 (O (G aj5)) (b7 Rr))
lemma vV:U ly wt 8:=a3 (N (F aj5)) y5
lemma vW:X cn wt 10 []:=c0 (b4 ad0 (H (F (I e9)))) (E Br (E vV a5)) (G (I o4))
lemma Si:U cz wo 9:=a3 (O (F aj5)) H6
abbrev ah4:=I (F c8)
lemma vX:U dz wy 8:=a3 (N (I ah4)) D2
lemma vY:X cq wy 9 []:=c0 (b4 ad3 (G (F (I e9)))) (E vX a5) (F (I o4))
lemma vZ:X cq yi 9 [bq]:=n2 [bq] (b3 (O (I ah4)) U0)
lemma wA:U ef wy 6:=d7 (b4 (O al9) (F (F (I e9)))) a5 (I (H o4))
lemma wB:U ga xi 6:=a3 (N (H ah4)) wA
lemma Sj:U ol wo 7:=a3 (O (H ah4)) H5
lemma wC:X cq xi 9 zv:=c0 (b4 ad3 (I (I (H e9)))) (E (b3 (O (I ag7)) Ck) (E wB (E (b3 (O (I ag7)) Sj) (E (V 4029 E9) (E (V 4029 x0) a5))))) (H (H o4))
lemma wD:U kr ww 7:=a3 (N (G ah4)) Bz
lemma wE:X cq ww 9 yo:=c0 (b4 ad3 (H (I (H e9)))) (E wD a5) (G (H o4))
set_option maxHeartbeats 0 in
lemma kL:a6 cq ks jg bz dk 0x8e4921 9 yj Os wo=true:=by decide +kernel
lemma wF:X cq wo 9 yj:=c0 (b4 ad3 (G (I (H e9)))) (E Sj (E L5 (E Ck (E (V 4031 Bo) a5)))) kL
lemma wG:X cq wo 9 yo:=c7 63 (O (G ah4)) wE (c6 (N (F ac3)) wF)
lemma wH:X cq wo 9 zv:=c7 4032 (N (F ah4)) wC (c6 (N (I ac4)) wG)
lemma wI:X cq wo 9 [bq]:=c7 bR (O (F ah4)) vZ (c6 (O (I ag1)) wH)
abbrev aj6:=H (F c8)
lemma wJ:X cq wo 9 []:=c7 bq (N (I aj6)) vY (c6 (O (H ag1)) wI)
lemma wK:U cq wo 9:=i9 wJ
lemma wL:X cn wo 10 [bo]:=c0 (b4 ad0 (F (I (H e9)))) (E Si (E wK a5)) (F (H o4))
lemma Sk:U ic wn 9:=d7 (H (H m2)) (E Av a5) (I (G o4))
lemma wM:U ic wz 9:=a3 (O (I aj6)) Sk
lemma wN:U cz wn 9:=d7 (b4 am6 (I (H (H e9)))) (E Av a5) (H (G o4))
lemma wO:U cz wz 9:=a3 (N (H aj6)) wN
lemma wP:X cn wz 10 zl:=c0 (b4 ad0 (H (H (H e9)))) (E wM (E wO a5)) (G (G o4))
lemma wQ:X cn xg 10 zf:=c0 (b4 ad0 (G (H (H e9)))) (E Sl a5) (F (G o4))
lemma wR:U od wm 7:=a3 (O (H aj6)) A3
set_option maxHeartbeats 0 in
lemma kM:a6 cn gw gr bv cy 0x228a19228e3 10 [br,bo,bn,bp] Oy wm=true:=by decide +kernel
lemma wS:X cn wm 10 [br,bo,bn,bp]:=c0 (b4 ad0 (F (H (H e9)))) (E (V 4093 uF) (E (V 4093 E9) (E Sa (E (V 4093 F1) (E (V 4093 U6) (E N7 (E wR a5))))))) kM
lemma wT:X cn wm 10 zf:=c7 bn (O (F ab9)) wQ (c6 (N (G aj6)) wS)
lemma Sm:U cx wt 9:=a3 (O (G aj6)) N2
lemma Cl:U cz wq 9:=a3 (N (F aj6)) Sm
lemma wU:U cz wr 9:=a3 (O (F aj6)) Cl
lemma wV:X cn wr 10 L6:=c0 (b4 ad0 (I (G (H e9)))) (E wU a5) (I (F o4))
lemma wW:X cn wn 10 zt:=c0 (b4 ad0 (H (G (H e9)))) (E Sk a5) (H (F o4))
lemma wX:X cn wq 10 zk:=c0 (b4 ad0 (G (G (H e9)))) (E Cl a5) (G (F o4))
lemma wY:X cn wk 10 zd:=c0 (b4 ad0 (F (G (H e9)))) (E H6 a5) (F (F o4))
lemma wZ:X cn wl 10 yu:=c0 (b4 ad0 (I (F (H e9)))) (E Rk a5) (I (I o5))
set_option maxHeartbeats 0 in
lemma kN:a6 cn gw gr bv gq 0x249248a4924864922 10 [63,4032,bR,bq,bL,br,bo,bn,bp] Pe a4=true:=by decide +kernel
lemma xA:X cn a4 10 [63,4032,bR,bq,bL,br,bo,bn,bp]:=c0 (b4 ad0 (H (F (H e9)))) (E (b7 E8) (E (b7 Bo) (E (b7 Bm) (E (b7 Ca) (E (b7 A7) (E (b7 x0) (E (b7 U5) (E (b7 D0) (E (b7 v4) (E (b7 q8) (E (b7 Bn) a5))))))))))) kN
abbrev ag9:=G (F c8)
lemma xB:X cn a4 10 yu:=c7 bR al8 wZ (c6 (N (I ag9)) xA)
lemma xC:X cn a4 10 zd:=c7 63 an3 wY (c6 (O (I ag9)) xB)
lemma xD:X cn a4 10 zk:=c7 bq al7 wX (c6 (N (H ag9)) xC)
lemma xE:X cn a4 10 zt:=c7 bL (O (F af3)) wW (c6 (O (H ag9)) xD)
lemma xF:X cn a4 10 L6:=c7 bn al5 wV (c6 (N (G ag9)) xE)
lemma xG:X cn a4 10 zf:=c7 4032 al6 wT (c6 (O (G ag9)) xF)
lemma xH:X cn a4 10 zl:=c7 bp an2 wP (c6 (N (F ag9)) xG)
lemma xI:X cn a4 10 [bo]:=c7 br (N (H ag2)) wL (c6 (O (F ag9)) xH)
lemma xJ:X cn a4 10 []:=c7 bo an1 vW (c6 (O (G af3)) xI)
lemma H7:d5 cn 10:=d6 (i9 xJ)
abbrev aj7:=F (F c8)
lemma Sn:U tm wq 4:=a3 (N (I aj7)) s1
lemma xK:U ia wq 6:=a3 (O (I aj7)) L4
lemma So:U tp wq 8:=a3 (N (H aj7)) y5
lemma Sp:U dy wq 9:=d7 (G (H m2)) (E Sn (E Qi (E xK (E Bi (E So a5))))) (H (I o5))
lemma xL:U ct wt 9:=a3 (O (H aj7)) Sp
lemma xM:X ct xe 9 []:=n2 [] (b3 an4 xL)
lemma kO:a6 mh 922176 10528896 dv 0 0 8 [] Pg wy=true:=by decide +kernel
lemma Sq:U mh wy 8:=d7 (N (F (H m2))) a5 kO
lemma Sr:U mh xi 8:=a3 (N (G aj7)) Sq
lemma xN:X ct xi 9 [bo]:=c0 (b4 (O ad9) (G (F (H e9)))) (E Sr a5) (G (I o5))
lemma xO:U jf xz 7:=a3 (O (G aj7)) P2
lemma xP:X ct xz 9 zl:=c0 (b4 (O ad9) (F (F (H e9)))) (E xO a5) (F (I o5))
lemma xQ:X ct xd 9 zf:=c0 (b4 (O ad9) (I (I (G e9)))) (E Aq a5) (I (H o5))
set_option maxHeartbeats 0 in
lemma kP:a6 ct lq ll bz dk 0x8a2924 9 [br,bt,bo,bp] Pk wm=true:=by decide +kernel
lemma xR:X ct wm 9 [br,bt,bo,bp]:=c0 (b4 (O ad9) (H (I (G e9)))) (E W0 (E z9 (E (V 4093 x3) (E (V 4093 E6) a5)))) kP
lemma xS:X ct wm 9 zf:=c7 bt (N (G ae9)) xQ (c6 (N (F aj7)) xR)
lemma xT:X ct wm 9 zl:=c7 bp (O (H ae0)) xP (c6 (N (F ag9)) xS)
lemma xU:X ct wm 9 [bo]:=c7 br (O (G ae8)) xN (c6 (O (F ag9)) xT)
lemma xV:X ct wm 9 []:=c7 bo (O (I ae0)) xM (c6 (O (G af3)) xU)
lemma Cm:U ct wm 9:=i9 xV
lemma xW:U db wr 9:=a3 (O (F aj7)) Cm
abbrev aj8:=I (I d0)
lemma Ss:U oo wo 9:=a3 (N (I aj8)) N0
lemma Su:U oo wr 9:=a3 (O (I aj8)) Ss
lemma xX:U 15708219 wr 9:=a3 (N (H aj8)) Su
lemma xY:U ff wr 8:=a3 (O (H aj8)) M6
lemma xZ:U iw yc 7:=a3 (N (G aj8)) P0
abbrev ad5:=G (F b6)
lemma yA:X da yc 9 []:=c0 (b4 (N ad5) (G (I (G e9)))) (E xZ a5) (H (H o5))
lemma Sv:U 11012736 wp 4:=a3 (O (G aj8)) s0
lemma Sx:U 10117120 wp 4:=a3 (N (F aj8)) I1
lemma Sy:U tq wp 4:=a3 (O (F aj8)) O8
abbrev af0:=H (I d0)
lemma yB:U 6444024192 wq 4:=a3 (N (I af0)) s1
set_option maxHeartbeats 0 in
lemma kQ:a6 da pb mx kc gx 0x924924924924 9 [bu] Pm wx=true:=by decide +kernel
lemma yC:X da wx 9 [bu]:=c0 (b4 (N ad5) (F (I (G e9)))) (E (b3 al3 Sv) (E (b3 ad2 Qs) (E (b3 al3 I3) (E (b3 ad2 Sw) (E (b3 al3 Aw) (E (b3 al3 Sx) (E (b3 al3 Sy) (E (b3 ad2 yB) a5)))))))) kQ
lemma yD:X da xh 9 aa6:=c0 (b4 (N ad5) (I (H (G e9)))) (E Us a5) (G (H o5))
lemma yE:X da xd 9 zq:=c0 (b4 (N ad5) (H (H (G e9)))) (E Aq a5) (F (H o5))
set_option maxHeartbeats 0 in
lemma kR:a6 da pb mx kc cd 0x24924924 9 [4032,bR,bq,bu] Pp wp=true:=by decide +kernel
lemma yF:X da wp 9 [4032,bR,bq,bu]:=c0 (b4 (N ad5) (G (H (G e9)))) (E Aw (E I3 (E Sy (E Sv (E Sx a5))))) kR
lemma yG:X da wp 9 zq:=c7 4032 (N (H ag0)) yE (c6 (O (I af0)) yF)
lemma yH:X da wp 9 aa6:=c7 bR (N (G ag0)) yD (c6 (N (H af0)) yG)
lemma yI:X da wp 9 [bu]:=c7 bq (N (F ag0)) yC (c6 (O (H af0)) yH)
lemma yJ:X da wp 9 []:=c7 bu (N (G af0)) yA (c6 (O (G af0)) yI)
lemma O1:U da wp 9:=i9 yJ
lemma Cn:U da wm 9:=a3 (N (F af0)) O1
lemma Sz:U ky wr 9:=a3 (O (F af0)) Cn
abbrev aj9:=G (I d0)
lemma E1:d5 iq 5:=d6 (a3 (N (I aj9)) (b7 E4))
abbrev Jb:=j5 c4 ds Pq wr
abbrev jF:=t0 c4 ds fb bw dg
abbrev kW:List g2:=[⟨0,qbm tx (f0 Jb),Jb⟩]
set_option maxHeartbeats 0 in
lemma kS:kW.all (jF 14)=true:=by decide +kernel
lemma yK:X c4 wr 14 wr:=x6 (b4 (O ad5) (F (H (G e9)))) (E (V 3071 Cb) (E (V 3071 Cj) (E (V 3071 Be) (E Bj (E (V 3071 U9) (E (V 3071 H7) (E xW (E Su (E xX (E xY (E Sz (E Bu (E U4 (E (V 3071 v4) (E (V 3071 T1) (E (V 3071 F1) (E (V 3071 E1) a5))))))))))))))))) kS
lemma yL:X c4 xx 14 xx:=h9 h7 i0 (O (I aj9)) Ul
lemma yM:X c4 xv 14 xv:=h9 h7 i0 (N (H aj9)) (b3 (O (H aj9)) T6)
lemma yN:U jd ww 8:=d7 (b4 (N am2) (I (G (G e9)))) (E Bx a5) (I (G o5))
lemma Ta:U eo ww 10:=d7 (b4 (N am4) (H (G (G e9)))) (E By (E yN (E (b3 ac1 M2) (E (b3 ac1 H4) (E (b3 ac1 E3) (E (b3 ac1 I2) a5)))))) (H (G o5))
lemma yO:U 460173339 xf 10:=a3 (N (G aj9)) Ta
lemma yP:X c4 xf 14 xf:=h9 h7 i0 (O (G aj9)) yO
lemma yQ:X c4 yd 14 yd:=h9 h7 i0 (N (F aj9)) (b3 (O (F ae0)) M3)
lemma yR:U ej xe 8:=a3 (O (F aj9)) D2
lemma yS:U jm wm 10:=d7 (O (F (H m2))) (E Cm a5) (G (G o5))
lemma yT:U ta xe 12:=d7 (I (G m2)) (E (b3 an4 T7) (E (b3 (N (F ac9)) yS) (E (b3 (N (F ac9)) Cn) (E (b3 (N (F ac9)) N2) (E yR (E Rm (E Tb (E (V 3581 x3) a5)))))))) (F (G o5))
abbrev ah0:=F (I d0)
lemma yU:X c4 xe 14 xe:=h9 h7 i0 (N (I ah0)) yT
lemma Tc:U lk wk 9:=a3 (O (I ah0)) N0
lemma yV:U rl wo 6:=a3 (N (H ah0)) S5
lemma Td:U jj wy 9:=d7 (H (G m2)) (E (b3 (O (H ah0)) yV) (E (V 4023 k9) (E (V 4023 E4) (E (b3 (N (G ah0)) As) a5)))) (I (F o5))
lemma yW:U df xm 9:=a3 (O (G ah0)) Td
abbrev Jc:=j5 c4 ds Pw xm
abbrev jG:=t0 c4 ds fb bw cd
abbrev kX:List g2:=[⟨0,qbm 0x249a4924 (f0 Jc),Jc⟩]
lemma kT:kX.all (jG 14)=true:=by decide +kernel
lemma yX:X c4 xm 14 xm:=x6 (b4 (O ad5) (G (G (G e9)))) (E (b3 ae3 Rn) (E (b3 ae3 Tc) (E (b3 ae3 N0) (E Bq (E yW a5))))) kT
lemma yY:U 31146115101 xq 8:=a3 (N (F ah0)) Qt
abbrev am7:=N (F (F b6))
lemma yZ:X db xq 9 []:=c0 (b4 am7 (F (G (G e9)))) (E yY a5) (H (F o5))
lemma Te:U it xw 8:=a3 (O (F ah0)) Sq
lemma zA:X db xw 9 [bu]:=c0 (b4 am7 (I (F (G e9)))) (E Te a5) (G (F o5))
abbrev ak0:=I (H d0)
lemma zB:U fh xf 7:=a3 (N (I ak0)) Bz
lemma zC:U iv xt 7:=a3 (O (I ak0)) zB
lemma zD:X db xt 9 [63,bu]:=c0 (b4 am7 (H (F (G e9)))) (E zC a5) (F (F o5))
lemma zE:U iw xf 7:=a3 (N (H ak0)) V8
lemma zF:U td xf 8:=d7 (G (G m2)) (E zE a5) (I (I o6))
lemma zG:U 14180155405 xu 8:=a3 (O (H ak0)) zF
lemma zH:X db xu 9 ab2:=c0 (b4 am7 (G (F (G e9)))) (E zG a5) (H (I o6))
lemma zI:U iv wu 6:=a3 (N (G ak0)) S5
set_option maxHeartbeats 0 in
lemma kU:a6 db oz nn bz eb 0x23922 9 [63,bq,bL,bu] Qc wu=true:=by decide +kernel
lemma zJ:X db wu 9 [63,bq,bL,bu]:=c0 (b4 am7 (F (F (G e9)))) (E zI (E Co (E (V 3839 A5) a5))) kU
lemma zK:X db wu 9 ab2:=c7 bL (O (G ak0)) zH (c6 (N (F ak0)) zJ)
abbrev ak1:=H (H d0)
lemma zL:X db wu 9 [63,bu]:=c7 bq (O (F ak0)) zD (c6 (N (I ak1)) zK)
lemma zM:X db wu 9 [bu]:=c7 63 (O (I ak1)) zA (c6 (N (H ak1)) zL)
lemma zN:X db wu 9 []:=c7 bu (O (H ak1)) yZ (c6 (O (G af0)) zM)
lemma V0:U db wu 9:=i9 zN
lemma zO:U db wt 9:=a3 (N (G ak1)) V0
lemma zP:U rj wt 8:=a3 (O (G ak1)) Cp
lemma Th:U dy wt 9:=a3 (N (F ak1)) V0
lemma cN:U sk wl 8:=a3 (O (F ak1)) C7
abbrev ak2:=G (H d0)
lemma eG:U ft wt 8:=a3 (N (I ak2)) cN
abbrev Jd:=j5 c4 ds Qd wt
abbrev jH:=t0 c4 ds fb bw fd
abbrev kY:List g2:=[⟨0,qbm uw (f0 Jd),Jd⟩]
set_option maxHeartbeats 0 in
lemma kV:kY.all (jH 14)=true:=by decide +kernel
lemma zQ:X c4 wt 14 wt:=x6 (b4 (O ad5) (I (I (F e9)))) (E (V 3583 H7) (E (V 3583 Cb) (E T7 (E Sm (E zO (E Tf (E zP (E Tg (E Th (E Ti (E eG (E (V 3583 y3) (E (V 3583 q8) (E (V 3583 T1) (E (V 3583 v3) a5))))))))))))))) kV
lemma zR:X c4 xq 14 xq:=h9 h7 i0 (O (I ak2)) (b3 (N (H ak2)) S3)
lemma zS:X c4 xu 14 xu:=h9 h7 i0 (O (H ak2)) (b3 (O (G ae7)) T6)
lemma V1:U gz wu 11:=a3 (N (G ak2)) M3
lemma zT:X c4 xt 14 xt:=h9 h7 i0 (O (G ak2)) (b3 (N (F ak2)) V1)
lemma zU:U nr xx 7:=a3 (O (F ak2)) P0
abbrev ak3:=F (H d0)
lemma zV:U iw xx 7:=a3 (N (I ak3)) V8
lemma zW:U lh xx 10:=d7 (N (F (G m2))) (E zU (E zV (E (V 3551 Ja) a5))) (G (I o6))
lemma zX:U lh xt 10:=a3 (O (I ak3)) zW
lemma zY:U s9 xt 11:=d7 (O (F (G m2))) (E zX a5) (F (I o6))
lemma zZ:U 51254590400 xr 11:=a3 (N (H ak3)) zY
lemma qa:X c4 xr 14 xr:=h9 h7 i0 (O (H ak3)) zZ
lemma qb:X c4 xy 14 xy:=h9 h7 i0 (N (G ak3)) (b3 (N (H ae9)) V1)
lemma qc:X c4 xw 14 xw:=h9 h7 i0 (O (G ak3)) (b3 (N (G ae1)) V1)
lemma qd:X c4 wu 14 wu:=h9 h7 i0 (N (F ak3)) V1
lemma qe:U dy yc 10:=a3 (O (F ak3)) V7
abbrev ak4:=I (G d0)
lemma qf:X c4 yc 14 yc:=h9 h7 i0 (N (I ak4)) qe
lemma qg:X c4 xk 14 xk:=h9 h7 i0 (O (I ak4)) V7
lemma qh:X c4 wx 14 wx:=h9 h7 i0 (N (H ak4)) Qk
lemma qi:X c4 xh 14 xh:=h9 h7 i0 (O (H ak4)) V4
lemma qj:X c4 xd 14 xd:=h9 h7 i0 (N (G ak4)) (b3 al4 Bf)
lemma qk:X c4 xl 14 xl:=h9 h7 i0 (O (G ak4)) Qq
lemma ql:X c4 wp 14 wp:=h9 h7 i0 (N (F ak4)) Bf
lemma qm:X c4 yg 14 yg:=h9 h7 i0 (O (F ak4)) Un
abbrev ak5:=H (G d0)
lemma qn:X c4 xj 14 xj:=h9 h7 i0 (N (I ak5)) Um
lemma bS:U 31146116957 wq 9:=a3 (O (I ak5)) Br
lemma Ip:U ct wq 9:=a3 (N (H ak5)) V0
lemma bT:U jm wq 10:=d7 (I (F m2)) (E Ip a5) (I (H o6))
lemma bU:U et wy 9:=a3 (O (H ak5)) Td
abbrev Fc:=j5 c4 ds Fj wy
abbrev aB:=t0 c4 ds fb bw cd
abbrev bK:List g2:=[⟨0,qbm 0x249668e4 (f0 Fc),Fc⟩]
lemma aL:bK.all (aB 14)=true:=by decide +kernel
lemma bV:X c4 wy 14 wy:=x6 (b4 (O ad5) (H (I (F e9)))) (E (b3 (N (G ah0)) bS) (E (b3 (N (G ah0)) bT) (E Ro (E D2 (E bU a5))))) aL
lemma bW:X c4 yi 14 yi:=h9 h7 i0 (N (G ak5)) (b3 (O (I ah4)) M3)
lemma Ir:U dd wm 10:=a3 (O (G ak5)) Bu
lemma Is:U dp wm 9:=a3 (N (F ak5)) N0
abbrev Fd:=j5 c4 ds Fk xi
abbrev aC:=t0 c4 ds fb bw cy
abbrev bM:List g2:=[⟨0,qbm 0x248e38e58a5 (f0 Fd),Fd⟩]
lemma aM:bM.all (aC 14)=true:=by decide +kernel
lemma bX:X c4 xi 14 xi:=x6 (b4 (O ad5) (G (I (F e9)))) (E Sr (E (V 4029 N6) (E Iq (E (V 4029 U9) (E (b3 (N (F ag5)) Ir) (E (V 4029 H7) (E (b3 (N (F ag5)) Is) a5))))))) aM
lemma bY:X c4 ww 14 ww:=h9 h7 i0 (O (F ak5)) Ta
abbrev ak6:=G (G d0)
lemma bZ:U 48318569325 wo 9:=a3 (N (I ak6)) H6
lemma cA:U ec wo 9:=a3 (O (I ak6)) Al
lemma cB:U 65514495808 wo 10:=a3 (N (H ak6)) Bt
lemma eH:U 7190208 wo 7:=a3 (O (H ak6)) E5
abbrev Fe:=j5 c4 ds Fl wo
abbrev aD:=t0 c4 ds fb bw ed
abbrev bN:List g2:=[⟨0,qbm 0x279a3924924924 (f0 Fe),Fe⟩]
lemma aO:bN.all (aD 14)=true:=by decide +kernel
lemma cC:X c4 wo 14 wo:=x6 (b4 (O ad5) (F (I (F e9)))) (E Ss (E bZ (E Rz (E Si (E cA (E It (E cB (E eH (E (V 4031 U8) a5))))))))) aO
lemma cD:X c4 wv 14 wv:=h9 h7 i0 (N (G ak6)) S3
lemma cE:X c4 wn 14 wn:=h9 h7 i0 (O (G ak6)) T6
lemma Iu:d5 gz 10:=d6 (a3 (N (F ak6)) (b7 H7))
lemma cF:U iv wq 6:=a3 (O (F ak6)) u9
abbrev ak7:=F (G d0)
lemma cG:U gf wq 9:=a3 (N (I ak7)) V0
lemma Ix:U li wq 8:=a3 (O (I ak7)) C7
abbrev Ff:=j5 c4 ds Fm wq
abbrev aE:=t0 c4 ds fb bw vz
abbrev bO:List g2:=[⟨0,qbm vy (f0 Ff),Ff⟩]
set_option maxHeartbeats 0 in
lemma aP:bO.all (aE 14)=true:=by decide +kernel
lemma cH:X c4 wq 14 wq:=x6 (b4 (O ad5) (I (H (F e9)))) (E (V 4087 Iu) (E (V 4087 N6) (E cF (E Ip (E (V 4087 U1) (E Qj (E As (E So (E cG (E Cl (E Sb (E Ix (E (V 4087 Qp) (E (V 4087 k9) a5)))))))))))))) aP
lemma cI:X c4 wl 14 wl:=h9 h7 i0 (N (H ak7)) M3
lemma cJ:U lk wm 9:=a3 (O (H ak7)) Tc
abbrev Fg:=j5 c4 ds Fn wm
abbrev aG:=t0 c4 ds fb bw fd
abbrev bP:List g2:=[⟨0,qbm uv (f0 Fg),Fg⟩]
set_option maxHeartbeats 0 in
lemma aQ:bP.all (aG 14)=true:=by decide +kernel
lemma cK:X c4 wm 14 wm:=x6 (b4 (O ad5) (H (H (F e9)))) (E (V 4093 T0) (E (V 4093 Cj) (E (V 4093 N6) (E (V 4093 U9) (E (V 4093 H7) (E N7 (E Is (E cJ (E Cm (E Cn (E U7 (E Ir (E C5 (E (V 4093 H0) (E (V 4093 v7) a5))))))))))))))) aQ
abbrev Fh:=j5 c4 ds Fo wk
abbrev aH:=t0 c4 ds fb bw ed
abbrev bQ:List g2:=[⟨0,qbm 0x259a3924924925 (f0 Fh),Fh⟩]
lemma aR:bQ.all (aH 14)=true:=by decide +kernel
lemma cL:X c4 wk 14 wk:=x6 (b4 (O ad5) (G (H (F e9)))) (E A0 (E N0 (E H6 (E T2 (E Al (E H3 (E Bt (E E5 (E C7 a5))))))))) aR
lemma K7:d5 ia 5:=d6 (a3 (N (G ak7)) (b7 m7))
lemma R7:d5 mv 5:=d6 (a3 (O (G ak7)) (b7 k9))
lemma cM:d5 49073544000 8:=d6 (a3 (N (F ak7)) (b7 T0))
lemma Am:U pl wk 5:=a3 (O (F ak7)) C6
lemma Iv:U it wk 7:=d7 (H (F m2)) (E Am (E T8 (E C6 a5))) (H (H o6))
lemma cO:U s6 wp 10:=d7 (G (F m2)) (E O1 a5) (G (H o6))
abbrev ak8:=I (F d0)
lemma cP:U 50176122926 wv 10:=a3 (N (I ak8)) cO
lemma cQ:U ky wv 9:=a3 (O (I ak8)) O1
abbrev ac7:=O (F (F b6))
lemma cR:X ce wv 11 []:=c0 (b4 ac7 (F (H (F e9)))) (E cP (E cQ a5)) (F (H o6))
lemma cS:U 50176122880 wp 9:=a3 (N (H ak8)) O1
lemma cT:U la wp 11:=d7 (N (F (F m2))) (E O1 (E cS a5)) (I (G o6))
lemma cU:U ce wn 11:=a3 (O (H ak8)) cT
lemma cV:X ce wn 11 [bu]:=n2 [bu] cU
lemma cW:U sh wl 8:=a3 (N (G ak8)) A0
lemma cX:X ce wl 11 [bL,bu]:=c0 (b4 ac7 (I (G (F e9)))) (E Iw (E cW a5)) (H (G o6))
lemma R8:d5 nl 6:=d6 (a3 (O (G ak8)) (b7 A4))
lemma cY:U 13958697792 wv 6:=a3 (N (F ak8)) v9
lemma cZ:X cw wv 9 []:=c0 (b4 C4 (H (G (F e9)))) (E cY (E (V 4063 v7) (E (V 4063 F2) a5))) (G (G o6))
lemma dA:U my wq 8:=a3 (O (F ak8)) C7
lemma dB:X cw wq 9 [bu]:=c0 (b4 C4 (G (G (F e9)))) (E Ix (E dA a5)) (F (G o6))
abbrev ak9:=H (F d0)
lemma dC:U 48330365760 wl 8:=a3 (N (I ak9)) C7
lemma dD:U my wl 8:=a3 (O (I ak9)) C7
lemma dE:X cw wl 9 aa6:=c0 (b4 C4 (F (G (F e9)))) (E dC (E dD a5)) (I (F o6))
set_option maxHeartbeats 0 in
lemma aS:a6 ph uh 61013491744 cr 32 35 8 [] Fx wq=true:=by decide +kernel
lemma Iy:U ph wq 8:=d7 (O (F (F m2))) (E Sn a5) aS
lemma dF:U mw wz 8:=a3 (N (H ak9)) Iy
lemma dG:X cw wz 9 zq:=c0 (b4 C4 (I (F (F e9)))) (E dF a5) (H (F o6))
lemma dH:U mw wt 8:=a3 (O (H ak9)) Iy
lemma dI:X cw wt 9 aa4:=c0 (b4 C4 (H (F (F e9)))) (E dH a5) (G (F o6))
lemma dJ:U fx wu 6:=a3 (N (G ak9)) v9
lemma dK:X cw wu 9 L0:=c0 (b4 C4 (G (F (F e9)))) (E dJ a5) (F (F o6))
lemma dL:U li wm 8:=a3 (O (G ak9)) C7
lemma dM:X cw wm 9 zo:=c0 (b4 C4 (F (F (F e9)))) (E dL a5) (N (I z8))
lemma dN:d5 37590282240 4:=d6 (a3 (N (F ak9)) (b7 q9))
set_option maxHeartbeats 0 in
lemma aT:a6 cw jk ir cs eb 0x23923 9 [4032,bR,bq,bu,bs,bo,bp] Gc a4=true:=by decide +kernel
lemma dO:X cw a4 9 [4032,bR,bq,bu,bs,bo,bp]:=c0 (b4 C4 (N (I t1))) (E (b7 F2) (E (b7 dN) (E (b7 v7) a5))) aT
lemma dP:X cw a4 9 zo:=c7 4032 al6 dM (c6 (O (F ak9)) dO)
abbrev al0:=G (F d0)
lemma dQ:X cw a4 9 L0:=c7 bs (N (H ae7)) dK (c6 (N (I al0)) dP)
lemma dR:X cw a4 9 aa4:=c7 bo an1 dI (c6 (O (I al0)) dQ)
lemma dS:X cw a4 9 zq:=c7 bp an2 dG (c6 (N (H al0)) dR)
lemma dT:X cw a4 9 aa6:=c7 bR al8 dE (c6 (N (H af0)) dS)
lemma dU:X cw a4 9 [bu]:=c7 bq al7 dB (c6 (O (H af0)) dT)
lemma dV:X cw a4 9 []:=c7 bu (O (G ag6)) cZ (c6 (O (G af0)) dU)
lemma dW:d5 cw 9:=d6 (i9 dV)
lemma K8:d5 kx 9:=d6 (a3 (O (H al0)) (b7 dW))
lemma gY:X ce ya 11 St:=c0 (b4 ac7 (N (O (I t1)))) (E (b3 (O (I ah1)) Bw) a5) (O (I z8))
lemma gZ:X ce wq 11 [bR,bL,bu,bp]:=c0 (b4 ac7 (O (O (I t1)))) (E Sp a5) (N (H z8))
lemma eI:X ce wq 11 St:=c7 bp (O (F ah3)) gY (c6 (N (G al0)) gZ)
lemma gA:X ce wp 11 aa5:=c0 (b4 ac7 (N (H t1))) (E (V 3967 R7) (E (V 3967 C8) (E (V 3967 K7) (E (V 3967 H2) (E (V 3967 y3) (E (V 3967 E1) (E (V 3967 v3) (E (V 3967 M8) (E (V 3967 m5) (E (V 3967 M9) (E (V 3967 R8) (E (V 3967 N8) (E (V 3967 w9) (E (V 3967 L8) (E (V 3967 x4) (E (V 3967 K8) (E Qr a5))))))))))))))))) (O (H z8))
lemma hE:X ce wt 11 L3:=c0 (b4 ac7 (N (O (H t1)))) (E (V 3583 R7) (E (V 3583 C8) (E (V 3583 K7) (E (V 3583 H2) (E (V 3583 y3) (E (V 3583 E1) (E (V 3583 v3) (E (V 3583 M8) (E (V 3583 m5) (E (V 3583 M9) (E (V 3583 R8) (E (V 3583 N8) (E (V 3583 w9) (E Th (E (V 3583 x4) (E (V 3583 K8) a5)))))))))))))))) (N (G z8))
lemma iV:X ce xn 11 yr:=c0 (b4 ac7 (O (O (H t1)))) (E (V 3070 E1) (E (V 3070 v3) (E (V 3070 w9) (E (V 3070 x4) (E (b3 af4 T8) (E (b3 af4 Bs) (E (b3 af4 Rt) (E (b3 af4 Am) (E (b3 af4 Iv) a5))))))))) (O (G z8))
lemma iW:X ce wr 11 [63,bR,bq,bL,bu,bt,bo]:=c0 (b4 ac7 (N (G t1))) (E Sz a5) (N (F z8))
lemma iI:X ce wr 11 yr:=c7 63 (O (G al0)) iV (c6 (N (F al0)) iW)
lemma iR:X ce wz 11 zi:=c0 (b4 ac7 (N (O (G t1)))) (E (V 2047 R7) (E (V 2047 C8) (E (V 2047 K7) (E (V 2047 H2) (E (V 2047 y3) (E (V 2047 E1) (E (V 2047 v3) (E (V 2047 M8) (E (V 2047 m5) (E (V 2047 M9) (E (V 2047 R8) (E (V 2047 N8) (E (V 2047 w9) (E (V 2047 L8) (E (V 2047 x4) (E (V 2047 K8) (E Bw a5))))))))))))))))) (N (O (F z8)))
lemma jB:X ce xw 11 yl:=c0 (b4 ac7 (O (O (G t1)))) (E Te a5) (O (O (F z8)))
set_option maxHeartbeats 0 in
lemma bI:a6 ce ep ek ca cd 0x239628e2 11 [bR,bq,bL,bu,bt,bs,bo,bn,bp] Io wk=true:=by decide +kernel
lemma jC:X ce wk 11 [bR,bq,bL,bu,bt,bs,bo,bn,bp]:=c0 (b4 ac7 (I (F t1))) (E (V 4094 w9) (E Rs (E Bs (E Am (E Iv a5))))) bI
lemma iX:X ce wk 11 yl:=c7 bs (O (G ae1)) jB (c6 (O (F al0)) jC)
set_option maxHeartbeats 0 in
lemma bG:a6 ce ep ek ca cu 0x9a18a2965 11 yq Il wu=true:=by decide +kernel
lemma iZ:X ce wu 11 yq:=c0 (b4 ac7 (H (F t1))) (E (V 3839 y3) (E (V 3839 E1) (E (V 3839 L8) (E (V 3839 x4) (E (V 3839 K8) (E Co a5)))))) bG
abbrev Zz:=j5 ce ep Im a4
abbrev aJ:=t0 ce ep ek ca dx
abbrev Ak:=r6 ca dx ur 11 [63,bR,bq,bL,bu,bt,bs,bo,bn,bp] ce Zz
abbrev Ai:=Ak.flatMap (fun s=>r8 ce ca dx 10 (true,s))
abbrev Ae:=Ab ce ep ek ca dx 10
set_option maxHeartbeats 0 in
lemma Zm:(Ai.take 21).all (Ae)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zn:(Ai.drop 21).all (Ae)=true:=by decide +kernel
lemma Zx:Ai.all (Ae)=true:=Cy Zm Zn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:Ak.all (aJ 11)=true:=W7 ce ep ek ca dx 8 Ak (by decide +kernel) Zx
lemma jA:X ce a4 11 [63,bR,bq,bL,bu,bt,bs,bo,bn,bp]:=c0 (b4 ac7 (G (F t1))) (E (b7 R7) (E (b7 C8) (E (b7 K7) (E (b7 H2) (E (b7 y3) (E (b7 E1) (E (b7 v3) (E (b7 M8) (E (b7 m5) (E (b7 M9) (E (b7 R8) (E (b7 N8) (E (b7 w9) (E (b7 L8) (E (b7 x4) (E (b7 K8) a5)))))))))))))))) bH
abbrev al1:=F (F d0)
lemma iY:X ce a4 11 yq:=c7 bs (N (H ae7)) iZ (c6 (N (I al1)) jA)
lemma iS:X ce a4 11 yl:=c7 63 an3 iX (c6 (O (I al1)) iY)
lemma iJ:X ce a4 11 zi:=c7 bp an2 iR (c6 (N (H al1)) iS)
lemma hH:X ce a4 11 yr:=c7 bn al5 iI (c6 (O (H al1)) iJ)
lemma gB:X ce a4 11 L3:=c7 bo an1 hE (c6 (N (G al1)) hH)
lemma eJ:X ce a4 11 aa5:=c7 bt (O (I ab8)) gA (c6 (O (G al1)) gB)
lemma dX:X ce a4 11 St:=c7 bq al7 eI (c6 (N (F al1)) eJ)
lemma dY:X ce a4 11 [bL,bu]:=c7 bR al8 cX (c6 (O (F al1)) dX)
lemma dZ:X ce a4 11 [bu]:=c7 bL (O (F af3)) cV (c6 (I V2) dY)
lemma eA:X ce a4 11 []:=c7 bu (O (G ag6)) cR (c6 (O (G af0)) dZ)
lemma Iz:d5 ce 11:=d6 (i9 eA)
lemma eB:d5 la 11:=d6 (a3 (H V2) (b7 Iz))
lemma eD:d5 835129393 6:=d6 (a3 (G V2) (b7 A4))
lemma eE:d5 988286592 6:=d6 (a3 (F V2) (b7 eD))
def Ag:List J:=[⟨63,0xffffffffffffc000000000000000007ffff,0xe001c000e000c000600180018001c000e00030000000000000000000082010200008e387,0xffffffffffffc0000000000000000071c78,0xe001c000e000c000600180018001c000e0003ffffffffffffc00000008201020000f1c78,0xe001c000e000c000600180018001c000e000300000000000000000000820102000080000,oc,0,oc,0x41041041041040000041041040041040000041041041040001041040⟩,⟨4032,0x7ffffffffffff00000000000000000000000001ffff80000,0x3000e0007000300038006000e000000000000000038001c000c020000100020038e700008,0x7ffffffffffff00000000000000000000000001c71880000,0x3000e0007000300038006000e7ffffffffffff00038001c000c0200001000201c71880008,0x3000e0007000300038006000e000000000000000038001c000c0200001000200000000008,km,0,km,0x1001001001041041001041001041041041041001001041040041001⟩,⟨0x3f000,0x1fffffff80000000000000000000000000000000001fffe000000000,0x1c00700038001c003c00000000000e00070003c001c000e000700402082003c3c410010410,0x1fffffff80000000000000000000000000000000001c3c2000000000,0x1c00700038001c003c1fffffff800e00070003c001c000e00070040208201c3c2410010410,0x1c00700038001c003c00000000000e00070003c001c000e000700402082000000410010410,kn,0,kn,0x1040041040040040041041041001040041001041041001040001000⟩,⟨0xfc0000,0x3fffffffffffe0000000000000000000000000000000000001ffffe0000000000000,0x6001800000000000000018007000700018001c000e0003000180080471c1c4000020000820,0x3fffffffffffe00000000000000000000000000000000000018e3e20000000000000,0x6001803fffffffffffe018007000700018001c000e000300018008058e3e24000020000820,0x6001800000000000000018007000700018001c000e00030001800804000004000020000820,lx,0,lx,0x41041000041001041041040041041041040040040040040001040041⟩,⟨0x3f000000,0x1fffc00000000000000000000000000000000000000000000001fe000000000000000000,0x780000003c001e003c001e00780078003e001e000f0007c001e0010f8820208040800820040,0x1fffc0000000000000000000000000000000000000000000000106000000000000000000,0x7801fffc3c001e003c001e00780078003e001e000f0007c001e001106820208040800820040,0x780000003c001e003c001e00780078003e001e000f0007c001e001000820208040800820040,kl,0,kl,0x40040040001001001001041001001041001000000000040000041⟩,⟨0xfc0000000,0x7ffe0000000000000000000000000000000000000000000000003fe00000000000000000000,0x1e003c001e003c001e00780078003c001e000f00078003e003e101040410081041041000,0x7ffe00000000000000000000000000000000000000000000000001e00000000000000000000,0x7fffe003c001e003c001e00780078003c001e000f00078003e0001f01040410081041041000,0x1e003c001e003c001e00780078003c001e000f00078003e0000101040410081041041000,kt,0,kt,0x40000000000000000040041041040041001040000041041001000000⟩,⟨0x41041041,0x3fffe0007fff800000001ffff000000000000000000007e00fe001f80000,0x802200444022204000022080000880442020000110008400220020080006200c2001882081,0x3fffe0007fff800000001ffff000000000000000000001c003c000700000,0x802200444022207fffe220ffff888044203ffff110008400220020080001c003c000702081,0x80220044402220400002208000088044202000011000840022002008000000000000002081,ko,0,ko,0x1041041001000000001041001041040001041041041041000041040⟩,⟨0x82082082,0x1fffc0000000000000000000000000000000000000000007f800000000000000,0x1054412888940000444a4430882910288414220522049082444144010063800404082104102,0x1fffc0000000000000000000000000000000000000000001c000000000000000,0x105441288895fffc444a443088291028841422052204908244414401001c000404082104102,0x1054412888940000444a4430882910288414220522049082444144010000000404082104102,ku,0,ku,0x40001000041001001041040041040001040040000000000001040001⟩,⟨0x104104104,0x7ffe000000000000000000000000000000000000000000003fffffe0000000000000000007f,0xa4011200450089008c01140214008a0044804290114800001e20104040808104200078,0x7ffe000000000000000000000000000000000000000000003ffffe000000000000000000007,0x7ffe0a4011200450089008c01140214008a0044804290114bffffe020104040808104200007,0xa4011200450089008c01140214008a0044804290114800000020104040808104200000,kv,0,kv,0x40001001001040001041041041040041001040001041041001001000⟩,⟨0x208208208,0x1fffc000000000000000000000003fffe000000007fffc000001fe00000000007e001f80,0x28000010200408081008101020202800000409040500000080a08106208081010070001c00,0x1fffc000000000000000000000003fffe000000007fffc000000f800000000000e000380,0x281fffd020040808100810102020283fffe409040507fffc80a080f820808101000e000380,0x28000010200408081008101020202800000409040500000080a08000208081010000000000,kp,0,kp,0x1041041040001041001001041041041041001040000040040040041⟩,⟨0x410410410,0x3fffe0000000000000007fffc00000000ffff8000000000001f80000001f8007e000,0x210084000000890112011002200000011040882000002208108410041880002021c00070000,0x3fffe0000000000000007fffc00000000ffff800000000000070000000038000e000,0x21008403fffe8901120110022007fffd10408820ffffa20810841004070000202038000e000,0x210084000000890112011002200000011040882000002208108410040000002020000000000,lu,0,lu,0x41040040040041041041041040041041040041041041000041001041⟩,⟨cu,0x1fff800000000000000000000000000000000000001ff00000000000,0x442910922049102a202400044494441221091102888244212110a008041011c300208408204,0x1fff8000000000000000000000000000000000000003c00000000000,0x442910922049102a2025fffc4494441221091102888244212110a0080410103c00208408204,0x442910922049102a202400044494441221091102888244212110a0080410100000208408204,lp,0,lp,0x41000001040041040040041041001000041001041000001040000000⟩]
set_option maxHeartbeats 0 in
lemma Zr:Ag=j5 c4 ds Gd (B 4095):=by decide +kernel
abbrev aI:=t0 c4 ds fb bw di
abbrev Aj:List g2:=[⟨0,qbm kg (f0 Ag),Ag⟩]
abbrev y0:=Aj.flatMap (fun s=>r8 c4 bw di 13 (true,s))
abbrev x8:=Ab c4 ds fb bw di 13
set_option maxHeartbeats 0 in
lemma Zd:(y0.take 1).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ze:((y0.drop 1).take 6).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zf:((y0.drop 7).take 4).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zg:((y0.drop 11).take 4).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zh:((y0.drop 15).take 1).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zi:((y0.drop 16).take 4).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zj:((y0.drop 20).take 2).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zk:((y0.drop 22).take 5).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zl:(y0.drop 27).all (x8)=true:=by decide +kernel
lemma Zw:y0.all (x8)=true:=Cy Zd (F5 Ze (F5 Zf (F5 Zg (F5 Zh (F5 Zi (F5 Zj (F5 Zk Zl)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aU:Aj.all (aI 14)=true:=W7 c4 ds fb bw di 11 Aj (by decide +kernel) Zw
lemma eC:X c4 (B 4095) 14 (B 4095):=Uy Zr (b4 (O ad5) (F (F t1))) (E (V 4095 D1) (E (V 4095 v4) (E (V 4095 v6) (E (V 4095 m7) (E (V 4095 K7) (E (V 4095 F1) (E (V 4095 F2) (E (V 4095 N1) (E (V 4095 N4) (E (V 4095 N3) (E (V 4095 F0) (E (V 4095 E8) (E (V 4095 Ca) (E (V 4095 N5) (E (V 4095 cM) (E (V 4095 Be) (E (V 4095 T0) (E (V 4095 U9) (E (V 4095 H7) (E (V 4095 Iu) (E (V 4095 eB) (E (V 4095 Iz) (E (V 4095 Cb) (E (V 4095 N6) (E (V 4095 Cj) (E (V 4095 x4) (E (V 4095 A8) (E (V 4095 U5) (E (V 4095 eE) (E (V 4095 w8) (E (V 4095 k9) (E (V 4095 w9) (E (V 4095 A6) (E (V 4095 q8) (E (V 4095 v5) (E (V 4095 D0) (E (V 4095 U6) (E (V 4095 N8) a5)))))))))))))))))))))))))))))))))))))) aU
abbrev Yn:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:d8 c4 g0 fb bw 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:(r6 bw 0 0 14 [] c4 (j5 c4 g0 [] a4)).all (fun s=>Yn.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:d5 c4 14:=Xq Yr h7 Xo (E qv (E q11 (E lG (E lH (E lI (E lJ (E lK (E lL (E pU (E qD (E qH (E sX (E sY (E yK (E yL (E yM (E yP (E yQ (E yU (E yX (E zQ (E zR (E zS (E zT (E qa (E qb (E qc (E qd (E qf (E qg (E qh (E qi (E qj (E qk (E ql (E qm (E qn (E bV (E bW (E bX (E bY (E cC (E cD (E cE (E cH (E cI (E cK (E cL (E eC a5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4434302556:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j3 c4 (Cq c4) (g1 z7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Yt i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact qae h0
    . exact qad (qae h1)
    . by_cases hx0:g1 z7 i=0
      . exact qae hx0
      . by_cases hx1:g1 z7 i=c4
        . exact qad (qae hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact qad (qad (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact qae (Xw Ey (qax h))
 have hfin:g1 (K2 C.gates z7) C.output=g0:=by
  rw [← Ys,g1,Yb,List.map_map]
  congr 1;unfold z7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=Q5 (nu2:=1) (Yc C.gates hF I7.1 I7.2.1 12 z7 (Cq c4) Ey Zs hinv C.output hfin) hs (by rw [Ux];exact hN)
 rw [← I7.2.2] at hb
 exact Xs hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4434302556:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124749__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ad:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[10,12]⟩,⟨.or,[1,7]⟩,⟨.or,[4,13]⟩,⟨.or,[5,13]⟩,⟨.or,[14,15]⟩,⟨.or,[1,8]⟩,⟨.or,[2,10]⟩,⟨.and,[16,18]⟩,⟨.or,[3,9]⟩,⟨.and,[17,21]⟩,⟨.or,[11,12]⟩,⟨.and,[19,23]⟩,⟨.or,[20,24]⟩,⟨.or,[22,25]⟩],26⟩
theorem aA:PEqualNP.MetaComplexity.FanInTwo Ad:=by
 intro g hg
 simp only [Ad,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124749__k15_aux
open PEqualNP.Outside.V_meta_124749__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124749__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4434302556 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4434302556 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ad, aA, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => aK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
