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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT3).
-/
namespace PEqualNP.Outside.V_meta_124827__k15_aux
open Bool renaming rec → a0a
open Nat renaming succ → a0b
open Or renaming inr → a0c
open Or renaming inl → a0d
open Nat renaming beq_eq → a0e
open Nat renaming sub → a0f
open Finset renaming mem_insert → a0g
open Nat renaming ble_eq → a0h
open List renaming mem_map → a0i
open List renaming mem_toFinset → a0j
open Finset renaming mem_filter → a0k
open List renaming mem_cons → a0l
open Finset renaming mem_singleton → a0m
open Finset renaming card_insert_of_notMem → a0n
open Nat renaming or_comm → a0o
open Nat renaming testBit_xor → a0p
open List renaming any_nil → a0q
open List renaming length_cons → a0r
open List renaming append_assoc → a0s
open List renaming reverse_cons → a0t
open List renaming nodup_cons → a0u
open Finset renaming mem_union_right → a0v
open List renaming any_eq_true → a0w
open Finset renaming mem_union_left → a0x
open Nat renaming and_comm → a0y
open List renaming rec → a0z
open List renaming toFinset_card_of_nodup → a00
open List renaming getElem_mem → a01
open List renaming length_map → a02
open Nat renaming and_assoc → a03
open List renaming map_cons → a04
open List renaming getD_eq_getElem?_getD → a05
open Bool renaming not_eq_true' → a06
open Nat renaming and_self → a07
open List renaming all_eq_true → a08
open Nat renaming pow_succ → a09
open Nat renaming mul_comm → a1a
open Nat renaming or_assoc → a1b
open List renaming contains_iff_mem → a1c
open Finset renaming card_singleton → a1d
open List renaming mem_append → a1e
open List renaming mem_filter → a1f
open List renaming getElem?_eq_getElem → a1g
open Finset renaming insert_subset_insert → a1h
open Nat renaming le_of_not_lt → a1i
open List renaming range → a1j
open Finset renaming card_union_le → a1k
open Finset renaming mem_insert_self → a1l
open Nat renaming div_lt_of_lt_mul → a1m
open Bool renaming eq_false_iff → a1n
open Finset renaming card_insert_le → a1o
open Finset renaming mem_insert_of_mem → a1p
open Finset renaming disjoint_left → a1q
open Nat renaming or_zero → a1r
open Bool renaming or_false → a1s
open List renaming sum_cons → a1t
open Bool renaming and_false → a1u
open Nat renaming zero_lt_succ → a1v
open Finset renaming mem_erase → a1w
open List renaming mem_cons_of_mem → a1x
open Nat renaming le_one_iff_eq_zero_or_eq_one → a1y
open Nat renaming mul → a1z
open List renaming any_map → a10
open Function renaming comp_def → a11
open Finset renaming mem_union → a12
open Nat renaming lt_of_succ_lt_succ → a13
open Nat renaming pow → a14
open Nat renaming zero_testBit → a15
open Finset.Subset renaming refl → a16
open List renaming toFinset_cons → a17
open Finset renaming subset_union_right → a18
open Finset renaming mem_singleton_self → a19
open Finset renaming insert_eq_of_mem → a2a
open Nat renaming succ_lt_succ → a2b
open List renaming mem_flatMap → a2c
open List renaming cons_append → a2d
open List renaming any_eq_false → a2e
open Bool renaming and_self → a2f
open Finset renaming singleton_subset_iff → a2g
open List renaming eq_nil_of_length_eq_zero → a2h
open List renaming nil_append → a2i
open Bool renaming toNat_true → a2j
open List renaming all_append → a2k
open Nat renaming testBit_mod_two_pow → a2l
open Nat renaming testBit_div_two_pow → a2m
open List renaming getD_cons_zero → a2n
open List renaming getD_cons_succ → a2o
open Finset renaming filter_insert → a2p
open Nat renaming xor_assoc → a2q
open Bool renaming and_assoc → a2r
open Bool renaming and_left_comm → a2s
open Finset renaming empty_subset → a2t
open Finset renaming disjoint_empty_right → a2u
open Bool renaming or_true → a2v
open Finset renaming mem_image_of_mem → a2w
open List renaming Sublist → a2x
open Nat renaming le_succ_of_le → a2y
open Finset renaming insert_erase → a2z
open Finset renaming union_subset_union_right → a20
open Finset renaming insert_comm → a21
open List renaming length_append → a22
open List renaming append_of_mem → a23
open Nat renaming testBit_shiftRight → a24
open Finset renaming pair_comm → a25
open Finset renaming notMem_empty → a26
open List renaming getElem?_map → a27
open Finset renaming disjoint_right → a28
open Finset renaming card_eq_zero → a29
open Finset renaming singleton_injective → a3a
open Finset renaming card_pair → a3b
open List renaming reverse_nil → a3c
open List renaming perm_middle → a3d
open List renaming getElem?_eq_none → a3e
open List renaming mem_sublists → a3f
open Bool renaming noConfusion → a3g
open List renaming mem_append_right → a3h
open Nat (land lor xor beq ble shiftRight)
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true∧b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ak(b:Bool):(true||b)=true:=Bool.true_or b
lemma al(b:Bool):(false||b)=b:=Bool.false_or b
lemma an(b:Bool):(b&&true)=b:=Bool.and_true b
lemma ao{α:Type*}{l1 l2:List α}{p:α→Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j2:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j2 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j2 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j2 k (nu - 1) (insert z av))
def k9:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k9 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k9 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k9 u (un - 1) (insert z av0) av)
def Eo (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Eo bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\o9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A8 {k nu1 nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j2 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact a0c (a0c ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem M4 {k n nu1 nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j2 bop uop goal n nu2 av:=by
 have h1:j2 bop uop goal k nu2 av:=A8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact a0d ih
theorem C9 {k nu:ℕ} {av1 av2:Finset α} (h:j2 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j2 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,e ha,b,e hb,i,z,hz,ih tail (a1h z e)⟩)
  . exact a0c (a0c ⟨f,a,e ha,z,hz,ih tail (a1h z e)⟩)
theorem T7 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k9 bop uop u un av0 av1) (e:av2 ⊆ av1):k9 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact a0c (a0c ⟨f,a,ha,z,hz,ih tail⟩)
theorem Dm {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k9 bop uop u un av0 av) (hb:j2 bop uop goal m mn av) :
  j2 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A8 (C9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Cy {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av) :
 k9 bop uop (u+1) un av0 av:=a0d h
theorem Da {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k9 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0d ⟨a,h ha,b,h hb,i,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact a0c (a0c ⟨e,x,hx,w,hw,ih tail⟩)
theorem Db {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k9 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0c ⟨a1v un,a,h ha,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact a0c (a0c ⟨a1v un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Cw {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k9 bop uop u un av0 s) (hs:o9 bop uop isU s z s') :
  k9 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ a18
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);have hb:b ∈ s:=e ▸ a0x _ (by simp);simpa using T7 (Da hr ha hb j hz) (a1h z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);simpa using T7 (Db hr ha hz) (a1h z f)
theorem Cx {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',a0d ⟨f,ih e i⟩⟩
  . exact ⟨s',a0c ⟨by omega,f,ih e (by omega)⟩⟩
theorem Dj {k nu:ℕ} {av:Finset α} (h:j2 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},a2g.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,a2y f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (a2g.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0d ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,Cx l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (a2g.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0c ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
theorem Cr {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j2 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact a19 goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,b,m,rfl,hz⟩
    exact a0c (a0d ⟨a,e ▸ a0x _ (by simp),
     b,e ▸ a0x _ (by simp),m,z,hz,C9 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,rfl,hz⟩;exact a0c (a0c ⟨l,a,e ▸ a0x _ (by simp),z,hz,C9 hb i⟩)
theorem m4 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1;simp only [a0r];omega
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu ⊢;omega
theorem Sd (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . exact ⟨a,a0x _ (by simp),i a w hz hD⟩
    . exact ⟨w,a0v _ hw,hD⟩
theorem Se (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases a0g.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem U3 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m4 j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];simp only [a0r] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases a0g.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m4 j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def G0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Eo bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l6:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G0 bop uop false ls s z s'/\l6 nu z zs s') \/
   (0 < nu/\G0 bop uop true ls s z s'/\l6 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l6 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',a0d ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',a0c ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Sk {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m4 (m3 j);rw [a0n i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=a1k ({a,b}:Finset ℕ) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];rw [hs] at hc;simp only [a0r] at hc;omega
    exact ⟨insert z e,a0d ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m4 (m3 j);rw [a0n i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=a1k ({a}:Finset ℕ) e;rw [hs] at hc;simp only [a1d,a0r] at hu hc;omega
lemma Tj {isU1 isU2:Bool} {s0 s1 g2:Finset ℕ} {z1 z2:ℕ}
  (h1:o9 bop uop isU1 s0 z1 s1) (h2:o9 bop uop isU2 s1 z2 g2)
  (v:¬ G0 bop uop isU2 z1 s1 z2 g2) :
  (∃ s' ⊆ s0,o9 bop uop isU1 s' z1 g2) \/
  (z2 < z1/\∃ sm,o9 bop uop isU2 s0 z2 sm/\o9 bop uop isU1 sm z1 g2):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ a1l _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (a0c (a0d hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=a1i (fun h=>o (a0c (a0c h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ a1l _ _;exact (a12.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(a2z q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ a0v _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [a0g,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ a1p hm);have p:z2 ∈ A1:=(a12.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact a20 a18
   . intro hm;exact k (hs0 ▸ (a20 (e ▸ a18)) hm)
   . ext x;simp only [a12,a0g];constructor
     . rintro (h | h)
       . exact a0d h
       . exact a0c (a0c h)
     . rintro (h | rfl | h)
       . exact a0d h
       . exact a0d p
       . exact a0c h
   . rw [u,f,a21]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [a12];tauto
   . intro hm;rcases a0g.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (a20 (e ▸ a18)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,a21]
def D5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D5 xs ys)
 | _,_=>False
lemma Sj (pfx:List ℕ) {xs ys:List ℕ} (h:D5 xs ys) :
  D5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact a0c ⟨rfl,ih⟩
lemma Tv:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D5 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=a2h f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [a2h j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,a0b.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,a0b.inj j,m⟩
   . exact h yt (a0b.inj j) m hlex'
def q3 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o9 bop uop false s0 z sm/\q3 bop uop un zs sm s) \/
   (0 < un/\o9 bop uop true s0 z sm/\q3 bop uop (un - 1) zs sm s)
lemma Su {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g2:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:q3 bop uop u2 q s1 g2) :
  q3 bop uop (u1+u2) (p++q) s0 g2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Tk {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g2:Finset ℕ} {z:ℕ}
  (h1:q3 bop uop un p s0 s1) (h2:o9 bop uop isU s1 z g2) :
  q3 bop uop (un+isU.toNat) (p++[z]) s0 g2:=by
 apply Su h1
 cases isU with
 | false=>exact ⟨g2,a0d ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g2,a0c ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Rw {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Sg {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q3 bop uop un p s0 s) :
  k9 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g2:Finset ℕ),
   k9 bop uop u un0 av0 s1->q3 bop uop un1 p s1 g2 ->
   k9 bop uop (u+p.length) (un0+un1) av0 g2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Cw hr i;have res:=ih (u+1) un0 un1 sm g2 (by simpa using hr') f;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Cw hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g2 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Ry:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q3 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q3 bop uop u_prev L s_cur s_prev/\o9 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [a2i] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [a2j];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,a0d ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,a0c ⟨a1v _,j,by simpa using f⟩⟩,i⟩
lemma Sr {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ D5 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q3 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   l6 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    o9 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    G0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l6 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:G0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,a0d rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Ry prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Tj zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k9 bop uop prev_rev.reverse.length u_prev av0 s' :=
        T7 (Sg hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,a0d ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,h,by simpa using e⟩⟩
       have zh:j2 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Cr m
       have z:j2 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A8 (Dm zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Dj z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [a22,a0r,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,a0d ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,a0d ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,a0c ⟨by simp only [a2j];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        Cx (Rw k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,a22,a0r,List.length_nil] at l ⊢;omega
       have zn:D5 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Sj prev_rev.reverse (a0d zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q3 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Tk n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [a0s] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,a0d ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,a0c ⟨zl,ze,r⟩⟩
theorem Tn {k nu:ℕ} {av0:Finset ℕ} (h:j2 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Dj h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Tv t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Sr hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Vp {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,a2k,h1,h2];rfl
theorem We {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),a2k,h1,h2'];rfl
theorem t5 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Vp L f c h1 h2
theorem i4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 We L f s c h1 h2
theorem a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Vr {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(a0l.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem L3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=a00 hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ej {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [a0l] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=a23 hb';exact ⟨[],l1,e,a0d rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=a23 ha';exact ⟨[],l1,e,a0c rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,a0d (by simp [h])⟩
      . exact ⟨x::l0,l1,e,a0c (by simp [h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q4 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (a0a (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma M9 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m8 (x:ℕ):b6 x 0=x % 64:=by rw [M9];simp
lemma m7 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [M9,M9,Nat.div_div_eq_div_mul,a09,a1a]
lemma t7 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma o8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma T9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m8] using e 0 (a1v L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [m7] using e (l+1) (a2b hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [a09,a1a]
    omega
  . cases l with
    | zero=>rw [m8,m8,m8,i]
    | succ l=>rw [m7,m7,m7,j];exact h l (a13 hl)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:y % 64 <= x % 64:=by simpa [m8] using j 0 (a1v L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [m7] using j (l+1) (a2b hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=a1m (by simpa [a09,a1a] using ha);have hb':b/64 < 64^k:=a1m (by simpa [a09,a1a] using hb);have hhd:b % 64 <= a % 64:=by simpa [m8] using h 0 (a1v k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m7] using h (l+1) (a2b hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m8,m8,m8,i]
  | succ l=>rw [m7,m7,m7,m];exact f l (a13 hl)
def g3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g3 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma x3:∀ (L x:ℕ),x < 64^L ->
  (x&&&g3 L=g3 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g3]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2l,a2l]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2m,a2m,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,a2l,a2l] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,a2m,a2m] at h1;rw [hr',ap];exact h1
  rw [f];unfold g3;have hm:(32+64*g3 L) % 64=32:=by omega
  have hd:(32+64*g3 L)/64=g3 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m8];exact h0
    | succ l=>rw [m7];exact k l (a13 hl)
  . intro h;exact ⟨by simpa [m8] using h 0 (a1v L),
     fun l hl=>by simpa [m7] using h (l+1) (a2b hl)⟩
lemma L6 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (a1x _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];omega
  . cases l with
    | zero=>rw [m8];simp only [a2n];omega
    | succ l =>
     rw [m7];have h:((32+K - p.2)+64*j9 K e)/64=j9 K e:=by omega
     rw [h];simpa [a2o] using f l (a13 hl)
lemma r3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W6 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma N1 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ua {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Tb {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Tm {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ub {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ug {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l9 n
lemma Dl (L:ℕ):l9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l9;rw [a09,a1a];omega
lemma K9 (L l:ℕ) (hl:l < L):b6 (l9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l9
  cases l with
  | zero=>rw [m8];omega
  | succ l =>
   rw [m7];have e:(1+64*l9 L)/64=l9 L:=by omega
   rw [e];exact ih l (a13 hl)
lemma Rx (L:ℕ):g3 L=32*l9 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g3 l9;rw [ih];omega
lemma Td (L:ℕ):shiftRight (g3 L) 5=l9 L:=by
 change (g3 L)>>>5=l9 L;rw [Nat.shiftRight_eq_div_pow,Rx];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma M6 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a0p,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Du {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma De:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64=y % 64:=by simpa [m8] using e 0 (a1v L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m7] using e (l+1) (a2b hl))
  omega
lemma Uh {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Uo {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V1 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=a1m (by simpa [a09,a1a] using hx);have hy':y/2 < 2^k:=a1m (by simpa [a09,a1a] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,a0p,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,a0p,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma U8 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact V1 (a&&&b) a
lemma Df (a b:ℕ):a&&&b <= b:=by
 rw [a0y];exact U8 b a
end BitPacked
section MaskOps
def e6 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Eg (M a b:ℕ):e6 M a b=e6 M b a:=by
 simp [e6,a0y,a0o,a25]
lemma q2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,a0p] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Dc {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i9 M' av (a&&&M')) (hb:i9 M' av (b&&&M'))
  (hz:z ∈ e6 M a b) :
  i9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e6 M' a' b'):=by
 simp only [e6,a0k,a0g,a0m] at hz
 by_cases h0:z&&&M'=0
 . exact a0d (a0d h0)
 . by_cases h1:z&&&M'=M'
   . exact a0d (a0c (a0d h1))
   . rcases hz.1 with rfl | rfl
     . rw [q2] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,a0y,q2];simpa [a07] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,a03,a07];exact a0c (a0c f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,a07];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,a0o,x6 (by rw [a03,a07])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,a1r];exact a0c (a0c f)
         . rw [hb1,x6 (by rw [a03,a07])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
lemma Dd {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i9 M' av (a&&&M')) (hz:z ∈ f1 M a) :
  i9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f1 M' a'):=by
 simp only [f1,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;rw [G1 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact a0d (a0d h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact a0d (a0c (a0d h1))
     . exact a0c ⟨a&&&M',f,a0k.mpr ⟨a19 _,h0,h1⟩⟩
def f0 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r4 (M' w:ℕ):f0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f0;simp
theorem Cq {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e6 M) (f1 M) target nu zs s ->
   (∀ w ∈ s,i9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f0 M' w=true)).card <= zs.length /\
    j2 (e6 M') (f1 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:f0 M' target=false:=by
   cases h:f0 M' target
   . rfl
   . rcases (r4 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>f0 M' w=true)=∅:=by
   ext x;simp only [a0k,a0m,a26,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (a19 _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,i9 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have z2:b ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>f0 M' w=true)).card <=
      (e.filter (fun w=>f0 M' w=true)).card +
      (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=a1k (({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true))
      (e.filter (fun w=>f0 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true)).card <=
       (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
      rw [a2p,Finset.filter_singleton]
      split_ifs
      . exact le_trans (a1o _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>f0 M' w=true)).card =
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' z=true then 1 else 0):=by
     rw [a2p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    have t:f0 M' a=true->f0 M' b=true->f0 M' z=true:=by
     intro k n;rw [r4] at k n ⊢;simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
     . rw [q2];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q8];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:f0 M' a=true\/f0 M' b=true\/f0 M' z=true
    . have j:i9 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r4 M' a).mp k with h0 | h1
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [q8,h0,Nat.zero_or];exact q
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h1,a0y,a03,a07];exact q
           . rw [q8,h1,a0o,x6 (by rw [a03,a07])];right;left;rfl
       . rcases (r4 M' b).mp n with h0 | h1
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [q8,h0,a1r];exact l
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h1,a03,a07];exact l
           . rw [q8,h1,x6 (by rw [a03,a07])];right;left;rfl
       . rcases (r4 M' z).mp z0 with h0 | h1
         . exact a0d h0
         . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [a0r]
      cases k:f0 M' a <;> cases n:f0 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':f0 M' a=false:=a1n.mpr k;have hfb':f0 M' b=false:=a1n.mpr n;have hfz':f0 M' z=false:=a1n.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Dc av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0d ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,i9 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have zc:z=M^^^a:=(a0m.mp (a0k.mp hz).1)
    have p:f0 M' z=f0 M' a:=by
     rw [zc,Bool.eq_iff_iff,r4,r4,G1 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- a2q] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- a2q] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>f0 M' w=true)).card <=
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=a1k (if f0 M' a=true then {a} else ∅)
      (e.filter (fun w=>f0 M' w=true))
     split_ifs at hu ⊢ <;> simp only [a1d,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>f0 M' w=true)).card =
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [a2p,p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    by_cases k:f0 M' a=true
    . have j:i9 M' av (z&&&M'):=by
       rcases (r4 M' z).mp (p ▸ k) with h0 | h1
       . exact a0d h0
       . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,A8 hb' (by omega)⟩
    . rcases Dd za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,A8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0c ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u4 l
theorem W1 (l:List Bool) (i:ℕ):(u4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u4,Nat.testBit_zero,a2n];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,a2o,<- ih i];congr 1;simp only [u4];cases b
   . simp
   . simp;omega
lemma O5 (w p:ℕ):beq (land w (a14 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.1)) 0)) pairs
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.2)) 0)) pairs
lemma Zu (pairs:List (ℕ×ℕ)) (w:ℕ):p7 pairs w=u4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (p7 tl w))) (a1z 2 (p7 tl w)) (beq (land w (a14 2 pq.1)) 0)=_;rw [O5,ih,a04,u4];cases w.testBit pq.1 <;> simp
lemma Zt (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=u4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (p6 tl w))) (a1z 2 (p6 tl w)) (beq (land w (a14 2 pq.2)) 0)=_;rw [O5,ih,a04,u4];cases w.testBit pq.2 <;> simp
lemma Ds {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [a05,a27];by_cases h:r < l.length <;> simp [h]
lemma o6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Zu,W1,Ds]
lemma o5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Zt,W1,Ds]
lemma Wl (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a&&&b)=p7 pairs a&&&p7 pairs b:=by
 apply ar;intro r;rw [ap,o6,o6,o6]
 split_ifs <;> simp
lemma Xh (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a|||b)=p7 pairs a|||p7 pairs b:=by
 apply ar;intro r;rw [aq,o6,o6,o6]
 split_ifs <;> simp
lemma Wj (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply ar;intro r;rw [ap,o5,o5,o5]
 split_ifs <;> simp
lemma Wr (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply ar;intro r;rw [aq,o5,o5,o5]
 split_ifs <;> simp
lemma Wm {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p7 pairs (M^^^a)=(2^pairs.length - 1)^^^p7 pairs a:=by
 apply ar;intro r;rw [a0p,au,o6,o6]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
lemma Wk {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply ar;intro r;rw [a0p,au,o5,o5]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
def G4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def W3 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>W3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!W3 (p,q)).map fun q=>(p,q))
lemma U7 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r7 M target cells<->pq ∈ G4 M target cells:=by
 simp only [r7,G4,a1e,a2c,a0i,a1f];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:W3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma V6 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ r7 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [U7] at e;simp only [G4,a2c,a0i,a1f,af,a06] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure h8 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive l8 where
 | nil:l8
 | cons:J->ℕ->l8->l8
inductive d9 where
 | nil:d9
 | cons:J->ℕ->ℕ->d9->d9
section FastEval
def e2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def K8 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a7 (n:ℕ) (f:ℕ->Bool):e2 n f=f n:=rfl
theorem y7 {α:Type} (n:ℕ) (f:ℕ->α):K8 n f=f n:=rfl
def b8 (x y:Bool):Bool:=a0a (motive:=fun _=>Bool) y true x
theorem d6 (x y:Bool):b8 x y=(x||y):=by cases x <;> rfl
lemma f9 {c t:Bool} (h:a0a (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g8 {c t:Bool} (hc:c=true) (ht:t=true) :
 a0a (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y6 (ls a s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Wn (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [a0e]
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem Vz (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y6 ls a s=true:=by
 unfold y6;simp only [d7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem m5 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d7]
 by_cases h0:beq ls 0=true
 . simp [h0,a0e.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (a0e.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,a0e.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (a0e.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,a0e.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (a0e.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=a0h.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=a0h.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e4 (d:Bool) (w:J):ℕ:=a0a (motive:=fun _=>ℕ) w.s0 w.s1 d
def b7 (d:Bool) (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e4 d w) ih) ws
theorem y3 (d:Bool):b7 d []=0:=rfl
theorem m0 (d:Bool) (w:J) (ws:List J):b7 d (w::ws)=(e4 d w)|||b7 d ws:=rfl
theorem x7 (d:Bool) (l1 l2:List J):b7 d (l1++l2)=b7 d l1|||b7 d l2:=by
 induction l1 with
 | nil=>simp [y3]
 | cons x xs ih=>simp [m0,ih,a1b]
theorem V2 (d:Bool) (l:List J):b7 d l.reverse=b7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [a0t,x7,ih,m0,m0,y3,a1r,a0o]
theorem k8 (d:Bool) (ws:List J) (r:ℕ) :
  (b7 d ws).testBit r=ws.any (fun w=>(e4 d w).testBit r):=by
 induction ws with
 | nil=>simp [y3]
 | cons w ws ih=>simp [m0,ih]
def b5 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D8 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=D8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g2::_=>lor (e4 d w2) g2::e
  | _,[]=>[0]
theorem Us (d:Bool):∀ ws:List J,
  D8 d ws=match ws with | []=>[] | _::tl=>b7 d tl::D8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D8
   simp only [ih];rfl
theorem l5 (ws:List J):b5 ws=b7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b7 false ws);rw [ih]
theorem k0 (ws:List J):a9 ws=b7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a9 ws)=lor w.s1 (b7 true ws);rw [ih]
def p5:List J->l8
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (p5 tl)
def e5:List J->d9
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (b5 tl) (e5 tl)
noncomputable def D4 (l:l8):List J :=
 l8.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e8 (l:d9):List J :=
 d9.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem U6 (ws:List J):D4 (p5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D4 (p5 tl)=w::tl;rw [ih]
theorem i5 (ws:List J):e8 (e5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e8 (e5 tl)=w::tl;rw [ih]
def N8 (ws:List J) (k:ℕ->d9->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Ei (ws:List J) (k:ℕ->d9->Bool) :
  N8 ws k=k (b5 ws) (e5 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d9->Bool),
   a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (a9 l) (e5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a7];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def N7 (ws:List J) (k:ℕ->l8->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->l8->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem N2 (ws:List J):∀ k,N7 ws k=k (b5 ws) (p5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N7 tl _=_;rw [ih];simp only [a7];rfl
def f3:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f3 tl
def g0:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f3 tl)|||g0 tl
lemma M5 (l1 l2:List J):f3 (l1++l2)=f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih,a1b]
lemma W0 (l1 l2:List J):g0 (l1++l2)=(f3 l1&&&f3 l2)|||g0 l1|||g0 l2:=by
 induction l1 with
 | nil=>simp [f3,g0]
 | cons w tl ih =>
  simp only [a2d,g0,f3,M5,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f3 tl).testBit r <;> cases (f3 l2).testBit r <;> cases (g0 tl).testBit r <;> cases (g0 l2).testBit r <;> rfl
lemma V7 (l:List J):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,M5,ih];simp [f3,a0o]
lemma Ea (l:List J):g0 l.reverse=g0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [a0t,W0,V7,ih];simp only [f3,g0,a1r,Nat.and_zero];rw [a0y,a0o]
lemma Eb (ws:List J) (r:ℕ) :
  (f3 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih]
lemma L4 (ws:List J) (r:ℕ) :
  (g0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g0,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases a0l.mp f with rfl | hw1' <;> rcases a0l.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Eb,a0w];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Eb,a0w];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v4 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A9 (ws:List J):∀ s d k,
  v4 ws s d k=k (s|||f3 ws) (d|||(s&&&f3 ws)|||g0 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v4,f3,g0]
 | cons w tl ih =>
  intro s d k;change v4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f3,g9,a1b]
  . simp only [f3,g0,g9,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f3 tl).testBit r <;> cases (g0 tl).testBit r <;> rfl
noncomputable def W2 (ws:d9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Dz (ws:d9):∀ s d k,W2 ws s d k=v4 (e8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D7 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def v6 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m1 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>v6 once w|||m1 once tl
lemma U9 (once:ℕ) (l1 l2:List J) :
  m1 once (l1++l2)=m1 once l1|||m1 once l2:=by
 induction l1 with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih,a1b]
lemma Di (once:ℕ) (l:List J):m1 once l.reverse=m1 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,U9,ih];simp [m1,a0o]
lemma Tq (once:ℕ) (ws:List J) (r:ℕ) :
  (m1 once ws).testBit r=ws.any (fun w=>(v6 once w).testBit r):=by
 induction ws with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih]
def p3 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma V8 (once:ℕ) (ws:List J):∀ cov k,
  p3 once ws cov k=(ws.all (D7 once)&&k (cov|||m1 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p3,m1]
 | cons w tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (p3 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (p3 once tl (lor cov w.a0) k) (p3 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d7,ih,List.all_cons,D7,v6,m1,g9,a1b]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y2 (once:ℕ) (ws:d9) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Dy (once:ℕ) (ws:d9):∀ cov k,y2 once ws cov k=p3 once (e8 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (y2 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (y2 once tl (lor cov w.a0) k) (y2 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def p4 (m60:ℕ) (ws:List J):Bool :=
 v4 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   p3 once ws 0 fun cov=>beq cov m60
lemma V9 (m60:ℕ) (ws:List J) :
  p4 m60 ws=(ws.all (D7 (m60^^^g0 ws))&&beq (m1 (m60^^^g0 ws) ws) m60):=by
 unfold p4;rw [A9,V8];simp [q4]
noncomputable def C8 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d9):Bool :=
 v4 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v4 i s1 d1 fun g2 d2 =>
 W2 f g2 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false
     (p3 once h (lor cov0 e.s0) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (a0a (motive:=fun _=>Bool)
     (p3 once h (lor cov0 e.a0) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (p3 once h (lor cov0 e.s1) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def M0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d9):Bool :=
 v4 f zs1 0 fun s1 d1 =>
 v4 h s1 d1 fun g2 d2 =>
 W2 e g2 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    p3 once f cov0 fun c1 =>
    p3 once h c1 fun c2 =>
    y2 once e c2 fun c3=>beq c3 m60
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def u7 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let T2:=lor e zs0;
  b8 (beq (lor T2 ks0) m60)
  (b8 (beq (lor T2 ka0) m60)
   (let o1:=lor e za0;
    b8 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g5 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x2 (m60:ℕ) (nw e:J) (h i:List J) (f:d9) :
  C8 m60 nw.s0 nw.s1 nw.a0 e h i f =
   p4 m60 (nw::e::g5 h i (e8 f)):=by
 unfold C8;rw [A9,A9,Dz,A9,V9]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f3 h)|||g0 h) |||
    ((lor nw.s1 e.s1|||f3 h)&&&f3 i)|||g0 i) |||
    (((lor nw.s1 e.s1|||f3 h)|||f3 i)&&&f3 (e8 f))|||g0 (e8 f))) =
   g0 (nw::e::g5 h i (e8 f)):=by
  simp only [g5,g0,f3,W0,M5,Ea,V7,i2,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f3 h).testBit r <;>
  cases (g0 h).testBit r <;> cases (f3 i).testBit r <;> cases (g0 i).testBit r <;>
  cases (f3 (e8 f)).testBit r <;> cases (g0 (e8 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g0 (nw::e::g5 h i (e8 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^g0 (nw::e::g5 h i (e8 f))
 simp only [d7,Dy,V8,g5,List.all_cons,a2k,List.all_reverse,
  D7,v6,m1,U9,Di,g9,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [a1b]
lemma L5 (m60:ℕ) (nw:J) (f h:List J) (e:d9) :
  M0 m60 nw.s0 nw.s1 nw.a0 f h e =
   p4 m60 (nw::g5 f h (e8 e)):=by
 unfold M0;rw [A9,A9,Dz,A9,V9]
 have i :
   ((((0|||(nw.s1&&&f3 f)|||g0 f) |||
    ((nw.s1|||f3 f)&&&f3 h)|||g0 h) |||
    (((nw.s1|||f3 f)|||f3 h)&&&f3 (e8 e))|||g0 (e8 e))) =
   g0 (nw::g5 f h (e8 e)):=by
  simp only [g5,g0,f3,W0,M5,Ea,V7,i2,g9];apply ar;intro r;simp only [aq,ap,a15]
  cases nw.s1.testBit r <;> cases (f3 f).testBit r <;> cases (g0 f).testBit r <;>
  cases (f3 h).testBit r <;> cases (g0 h).testBit r <;>
  cases (f3 (e8 e)).testBit r <;> cases (g0 (e8 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g0 (nw::g5 f h (e8 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^g0 (nw::g5 f h (e8 e))
 simp only [d7,Dy,V8,g5,List.all_cons,a2k,List.all_reverse,
  D7,v6,m1,U9,Di,g9,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [a1b]
def B3 (z:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun x _ ih=>a0a (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Xi (z:ℕ) (ws:List J):B3 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change a0a (motive:=fun _=>Bool) (B3 z xs) true (beq z x.tt)=_;rw [d7,ih,a04,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q9 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (B3 z ws))
   false (beq z e))
  false (beq z 0)
def j4 (z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B3 z ws))
  false (beq z 0)
def j5 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B3 z ws))
  false (beq z e)
theorem Dt {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  q9 e z ws=true:=by
 unfold q9;simp only [d7,Xi]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (a0e.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (a0e.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (a1c.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Sh {e z:ℕ} {ws:List J} (h:q9 e z ws=true) :
  j4 z ws=true:=by
 unfold q9 at h;unfold j4;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
theorem Sn {e z:ℕ} {ws:List J} (h:q9 e z ws=true) :
  j5 e z ws=true:=by
 unfold q9 at h;unfold j5;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
def d8 (xs acc:List J) (k:List J->Bool):Bool :=
 a0z (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j3 (xs:List J):∀ acc k,d8 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d8 xs (x::acc) k=_;rw [ih];simp
def r6 (target:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Ee (target:ℕ) (ws:List J):r6 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r6];rfl
  | cons _ _=>simp [r6]
def r8 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (b8 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v8 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      b8 (beq a.tt target)
      (b8 (beq b.tt target)
      (b8 (beq ab target)
      (b8 (beq aob target)
       (a0a (motive:=fun _=>Bool) false
        (b8 (beq ab e)
        (b8 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          b8 (beq (land na b.tt) target)
          (b8 (beq (lor na b.tt) target)
          (b8 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>a0z (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       b8 (beq a.tt target)
       (b8 (beq b.tt target)
       (b8 (beq c.tt target)
       (b8 (beq (land ab c.tt) target)
       (b8 (beq (lor aob c.tt) target)
       (b8 (beq (lor ab c.tt) target)
       (b8 (beq (land aob c.tt) target)
       (b8 (beq (lor (land a.tt c.tt) b.tt) target)
       (b8 (beq (land (lor a.tt c.tt) b.tt) target)
       (b8 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def g1 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun _ _ ih=>a0b ih) ws
theorem u3 (ws:List J):g1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g1 _+1=_+1;rw [ih]
def g6 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g7 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def B1 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  a0z (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    b8
     (a0a (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       a0a (motive:=fun _=>Bool) false
        (let pz0:=a0f pz a.c;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d8 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b8
               (a0a (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (a0a (motive:=fun _=>Bool) false
                (let pza:=a0f pz0 a.c;
                 a0a (motive:=fun _=>Bool) false
                  (a0a (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (q9 k tt ws))
          (beq (land pz0 e) e))
        (y6 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def F9 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:l8) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 k (D4 h) fun m=>d8 j m fun r=>i tt pz0 (nw::r))
       (j4 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def G2 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:l8) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 l (D4 h) fun m=>d8 k m fun r=>i tt pz0 (nw::r))
       (j5 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def G3 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l8) (f:List J) (pre0:ℕ):Bool :=
 l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b8
    (l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b8 (let tt:=land a.tt b.tt;a0a (motive:=fun _=>Bool) false (F9 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (b8 (let tt:=lor a.tt b.tt;a0a (motive:=fun _=>Bool) false (G2 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def D2 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:l8) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   a0a (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     a0a (motive:=fun _=>Bool)
      (g6 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (D4 l) fun m=>d8 o m fun r=>k nw r)
      (g7 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (D4 l) fun m=>d8 o m fun r=>k nw r)
      n)
    (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) n)
  b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pza:=a0f pz0 a.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pzb:=a0f pz0 b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (a0a (motive:=fun _=>Bool) false
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (a0b sz) j))))
noncomputable def M7 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l8) (i:List J) (pre0:ℕ):Bool :=
 l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b8
    (l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b8
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            D2 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b8
       (let tt:=lor a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            D2 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def B0 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (l2:d9):Bool :=
 let inFree (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (let tt:=lor a.tt b.tt;
      a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 a0a (motive:=fun _=>Bool)
  (d9.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    a0a (motive:=fun _=>Bool)
     (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       b8
        (a0a (motive:=fun _=>Bool)
         (a0a (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (b8 (inFree a [] i 0 0)
      (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b8
         (a0a (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b8 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def H1 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b8
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        a0a (motive:=fun _=>Bool)
         (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         l)
      (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
     (beq o m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             l)
            (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C8 m60 zs0 zs1 za0 a i j f))
          (u7 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             l)
            (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C8 m60 zs0 zs1 za0 b i j f))
          (u7 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      a0a (motive:=fun _=>Bool) false
       (let pzab:=a0f (a0f pz0 a.c) b.c;
        a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           a0a (motive:=fun _=>Bool)
            (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls s t l2
noncomputable def H0 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   b8
    (let n:=lor pm1 suf1;
     a0a (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool) false
        (a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool)
           (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           l)
          (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
         (M0 m60 zs0 zs1 za0 i j f))
        (b8 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          l)
        (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          l)
        (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls p q l2
noncomputable def H2 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool)
        (g6 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (e8 f) fun m=>d8 l m fun r=>k nw r)
        (g7 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (e8 f) fun m=>d8 l m fun r=>k nw r)
        o)
     (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 s tt ws) o)
   b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       a0a (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (a0a (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 B0 ls p q l2
noncomputable def N0 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g1 ws;
  let e:=a0b nk;
   b8 (r6 target ws)
    (a0a (motive:=fun _=>Bool) false
     (N7 ws fun j l0 =>
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool)
        (M7 k m60 i f e sz ls pz h ws l0 [] 0)
        (G3 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (a0b e)))
       (beq j m60))
     (ble sz (a0b e)))
noncomputable def N3 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g1 ws;
  let f:=a0b nk;
   b8 (r6 target ws)
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool)
        (N8 ws fun e l2 =>
         b8 (H2 j m60 i h ls pz (beq (a0b (a0b sz)) f) next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (N8 ws fun e l2 =>
         b8 (H1 j m60 i h e ls pz next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (beq (a0b sz) f))
       (N8 ws fun e l2 =>
        b8 (H0 j m60 i h ls pz next1 ws l2)
          (B1 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (N7 ws fun e l0 =>
       a0a (motive:=fun _=>Bool) false
        (G3 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (a0b f)))
     (ble sz (a0b f)))
noncomputable def t9 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>r6 target ws,fun _ _ ws=>r6 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>r8 false target f ws,fun _ _ ws=>r8 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>v8 false i target f ws,fun _ _ ws=>v8 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (N0 i target m60 h e (a0b (a0b k2)) ih0,
           N3 i target m60 h e (a0b (a0b k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i7 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (t9 h target e m60 f k).2 ls pz ws
 else (t9 h target e m60 f k).1 ls pz ws
theorem L8 (f target h m60 e k:ℕ) :
  t9 f target h m60 e (k+3) =
   (N0 f target m60 e (shiftRight e 5) (k+2)
    (t9 f target h m60 e (k+2)).1,
    N3 f target m60 e (shiftRight e 5) (k+2)
    (t9 f target h m60 e (k+2)).1
    (t9 f target h m60 e (k+2)).2):=by
 rfl
def y5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List h8 :=
 if chkT then (if beq (b7 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j0 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List h8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
       else a0f pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j5 l tt ws else j4 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let j:=shiftRight f 5
 let znc:=xor j zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b7 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (a0f sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y5 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=a0f pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (a0b sz) e)||u7 m60 other zs0 za0 a.s0 a.a0)
  then y5 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=a0f pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (a0b sz) e)||u7 m60 other zs0 za0 b.s0 b.a0)
  then y5 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=a0f (a0f pz0 a.c) b.c
  if ble (a0b sz) e&&beq (land pzab f) f
  then y5 m60 (d&&beq (a0b sz) e) (d&&beq (a0b (a0b sz)) e) tt pzab (nw::a::b::r) else [])
def j1 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h8
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e4 d b
  let r:=g5 j k h
  j0 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j0 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j1 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h8
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e4 d a
  j1 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def D1 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List h8 :=
 let tt:=xor i a.tt
 if !y6 ls a.tt tt then [] else
 let pz0:=a0f pz a.c
 if !beq (land pz0 e) e then [] else
 if !q9 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b7 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=a0f pz0 a.c
  if ble (a0b sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def r9 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h8
 | [],_,_=>[]
 | a::post,j,e =>
  D1 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  r9 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def k5 (h m60 f nk:ℕ) (p:Bool×h8):List (Bool×h8) :=
 let sz:=g1 p.2.ws
 let e:=a0b nk
 if !p.1||beq sz (a0b e) then
  if beq (b7 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r9 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:h8->Bool) :
  (y5 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b7 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (p4 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y5;cases chkT <;> cases chkS <;> cases beq (b7 false c) m60 <;> cases p4 m60 c <;> simp
lemma L1 (nw a b:J) (f h e:List J) :
  b7 false (nw::a::b::g5 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g5,l5,m0,x7,V2,e4,d7,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
lemma x4 (nw a:J) (f h e:List J) :
  b7 false (nw::a::g5 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g5,l5,m0,x7,V2,e4,d7,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
theorem Tl (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (F9 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (p5 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j0 p m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g5 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold F9 g6 j0 g5;simp only [a7,d7,j3,U6,l5,j8,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j4 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Ts (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (G2 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (p5 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j0 m m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g5 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G2 g7 j0 g5;simp only [a7,d7,j3,U6,l5,j8,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j5 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem L9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   G3 k m60 e (shiftRight e 5) ls pz h ws (p5 rem) i pre0 =
    (i0 k m60 e false f (a0b f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b8 (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (F9 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (b8 (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (G2 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (p5 rem) l pm0 =
   (j1 k m60 e false f (a0b f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b8 (e2 (land a.tt b.tt) fun tt=>a0a false (F9 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (p5 j) tt) (h7 ls a.tt b.tt tt))
    (b8 (e2 (lor a.tt b.tt) fun tt=>a0a false (G2 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (p5 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d6,d6,ih];simp only [j1,e4,ao];rw [Bool.or_assoc];congr 1
   . rw [a7];simpa only [g5,a0s] using Tl k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a7];simpa only [g5,a0s] using Ts k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold G3
  change b8 _ (G3 k m60 e (shiftRight e 5) ls pz h ws (p5 n) (a::i) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e4,ao];congr 1;exact m a i n [] pre0
theorem Dr (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   M7 j m60 e (shiftRight e 5) f sz ls pz m ws (p5 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (a0f sz 1) f=true:=a0h.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=a0h.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (a0a (motive:=fun _=>Bool) false
    (e2 (a0f pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     a0a (motive:=fun _=>Bool) false
      (e2 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e2 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        D2 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (p5 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j0 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g5 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold D2 g6 g7 j0 g5
  simp only [a7,d7,j3,d6,U6,l5,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j4 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j5 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold M7
  change b8 _ (M7 j m60 e (shiftRight e 5) f sz ls pz m ws (p5 n) (a::k) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e4,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b8
       (e2 (land a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e2 (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e2 (land a.lo b.lo) fun zlo=>e2 (land a.hi b.hi) fun zhi =>
            D2 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b8
       (e2 (lor a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e2 (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e2 (lor a.lo b.lo) fun zlo=>e2 (lor a.hi b.hi) fun zhi =>
            D2 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (p5 rem2) l pm0 =
    (j1 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b8 (e2 (land a.tt b.tt) _) (b8 (e2 (lor a.tt b.tt) _) _)=_;rw [d6,d6,ih2];simp only [j1,e4,ao,a0s];congr 1
    . rw [a7];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g5,a0s] at hF;exact hF
    . congr 1;rw [a7];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g5,a0s] at hT;exact hT
  exact t n [] pre0
theorem V5 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (a0b sz) f) :
  ∀ rem i,
   B1 j m60 e k ls pz allowKeep l ws rem i=true ->
    (r9 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=a0h.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b8 _ (B1 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d6,ad] at h;simp only [r9,ao,ad];rcases h with h1 | h2
  . left;unfold D1;simp only [a7,d7,j3,d6,l5] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a7,d7] at h1
      by_cases hp:y6 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a7,d7] at h1
        by_cases hg:beq (land (a0f pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a7,d7] at h1
          by_cases hf:q9 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a7,d7,j3,d6,l5,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j7,List.any_cons,a0q,a1s,o,ai,
             <- t,l5,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b7 false i) (b7 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a7,d7] at hk
                by_cases n:beq (land (a0f (a0f pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a7,d7] at hk
                  by_cases p:beq (lor (lor (lor (b7 false i) (b7 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b5 (a::i)=lor (b5 i) a.s0:=by
     change a.s0|||b5 i=b5 i|||a.s0;exact a0o _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev S3 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e2 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Bw (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b8 (e2 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (e2 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Bv (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (e2 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev X9 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev X8 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool) (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Lm (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (e:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b8 (S3 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Ln (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (Bv ls e i a f h [] pre1 pre0) (Bw ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (S3 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Lo (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool) (X8 ls i h a2 f e [] pre1 pre0) (X9 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem V4 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true ->
   (j0 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true ->
   (j0 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  B0 ls q v (e5 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact a0o _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [a1b,a0o (a9 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=a0h.mpr (a1i zs);rw [this] at h;cases h
 unfold B0;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   S3 q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b8 (e2 (land a.tt b.tt) fun tt=>q a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e2 (lor a.tt b.tt) fun tt=>v a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true at h
   rw [d6,d6,a7,a7,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Bw ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a7,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a7,ad] at h1;have zq:b.tt=ls:=a0e.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ha1
       . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a7,d7] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a7,d7] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Bv ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a7,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a7] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d (a0e.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a7,d7] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V1 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   X9 ls v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a7,d7] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a7,d7] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   X8 ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a7,d7] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a7,d7] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V1 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Lm q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (a0d zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Ln ls q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (a0c (a0e.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d7] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Lo ls q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [a0t,a0s] using m) h2
 intro h;rw [d7] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (a0e.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d7] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (a0c (a0e.mp zd)) h1
      . right;have zv:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem U1 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j0 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j0 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   B0 ls r z0 (e5 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact a0o _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [a1b,a0o (a9 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=a0h.mp hb;omega
 unfold B0;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   S3 r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j1,e4,d7,ao,ad] at h
   change b8 (e2 (land a.tt b.tt) fun tt=>r a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e2 (lor a.tt b.tt) fun tt=>z0 a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true
   rw [d6,d6,a7,a7,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) h3
 have qb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Bw ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j1,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (U8 a.tt b.tt) zg;have qa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [a0e.mpr qa,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg h3
 have qc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Bv ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j1,e4,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Df a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X9 ls z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j1,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m5 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (U8 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X8 ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j1,e4,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Df a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lm r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ln ls r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d7]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (a0e.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact qc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact qb a e u [] (by simpa using n) l p (a0h.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lo ls r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (a0h.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [a0t,a0s] using n) l ze h2
 intro h;rw [d7]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (a0e.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d7]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d6,ad];simp only [i0,e4,d7,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qd:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(a0u.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (a0i.mpr ⟨x,hx,he.trans (a0e.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qd,<- qe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f2 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
noncomputable abbrev y0 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (lor (lor (a9 j) (a9 k)) (a9 h)) fun l =>
    e2 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq n m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C8 m60 zs0 zs1 za0 a j k (e5 h))) (u7 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C8 m60 zs0 zs1 za0 b j k (e5 h))) (u7 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>a0a (motive:=fun _=>Bool) false (e2 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev x9 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (land zlo zs1) fun zs0 =>
    e2 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (e2 (lor (lor (a9 j) (a9 l)) (a9 h)) fun k=>a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (M0 m60 zs0 zs1 za0 j l (e5 h))) (b8 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y1 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (lor (lor (lor (a9 n) (a9 o)) (a9 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (e8 (e5 j)) fun m=>d8 n m fun r=>k nw r) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (e8 (e5 j)) fun m=>d8 n m fun r=>k nw r) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 p tt ws) f)
     b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (e2 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>a0a (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (a0a (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r))) (beq (a0b (a0b sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Wb (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:a0b sz=e) :
  H1 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=a0h.mpr (by omega);have v:ble (a0b sz) e=true:=a0h.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have z0:beq (a0b sz) e=true:=a0e.mpr zc;have z:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y0 o m60 f pz m ws n a b j k i=true ->
   (j0 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g5 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y0,ac,↓reduceIte] at l h;rw [a7] at h;obtain ⟨zd,h⟩:=f9 h;rw [a7,a7,a7,a7,a7,d6,d6,d6,ad,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7,a7] at h1
     (first | unfold g6 at h1 | unfold g7 at h1)
     simp only [a7,j3,i5] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only [k0] at hb;rw [a7] at h2;obtain ⟨zb,h2⟩:=f9 h2;rw [a7,a7] at h2;obtain ⟨r,h2⟩:=f9 h2;simp only [k0] at r;obtain ⟨p,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x2 m60 (f2 f false a b) a j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     | (have hd:=x2 m60 (f2 f true a b) a j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only [k0] at hb;rw [a7] at h3;obtain ⟨za,h3⟩:=f9 h3;rw [a7,a7] at h3;obtain ⟨r,h3⟩:=f9 h3;simp only [k0] at r;obtain ⟨p,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x2 m60 (f2 f false a b) b j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     | (have hd:=x2 m60 (f2 f true a b) b j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f9 h4;rw [a7] at h4;obtain ⟨z2,h4⟩:=f9 h4;rw [a7] at h4;obtain ⟨u,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw [a7] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a7,j3,i5] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hc:=(L1 (f2 f false a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(L1 (f2 f true a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold H1
 exact V4 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y0,a7,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y0,a7,↓reduceIte] using h))
theorem Wa (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  H0 o m60 f (shiftRight f 5) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=a0h.mpr (le_refl _);have v:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z0:beq e e=true:=a0e.mpr rfl;have z:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x9 o m60 f pz m ws n a b j k i=true ->
   (j0 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g5 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [x9,ac,↓reduceIte] at l h;rw [a7] at h;obtain ⟨za,h⟩:=f9 h;rw [a7,a7,a7,a7,a7,d6,d6,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,a0q,j7,j8,ad]
   rcases h with h1 | h2 | h3
   . rw [a7] at h1;obtain ⟨hb,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7] at h1;obtain ⟨t,h1⟩:=f9 h1;simp only [k0] at t;obtain ⟨u,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
     (first | unfold g6 at h1 | unfold g7 at h1);simp only [a7,j3,i5] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hd:=L5 m60 (f2 f false a b) j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at u)
     | (have hd:=L5 m60 (f2 f true a b) j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at u)
     rw [d6] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f9 h2;rw [a7] at h2;obtain ⟨z2,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [a7] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2;simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hc:=(x4 (f2 f false a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x4 (f2 f true a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f9 h3;rw [a7] at h3;obtain ⟨z1,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [a7] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3;simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hc:=(x4 (f2 f false a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x4 (f2 f true a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold H0
 exact V4 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [x9,a7,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [x9,a7,↓reduceIte] using h))
theorem Wc (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:a0b sz < e) :
  H2 o m60 i (shiftRight i 5) ls pz (beq (a0b (a0b sz)) e) m ws (e5 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=a0h.mpr (by omega);have t:ble (a0b sz) e=true:=a0h.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y1 o m60 i e sz pz m ws n a b k l f=true ->
   (j0 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y1,ac,↓reduceIte] at j h;rw [a7] at h;obtain ⟨z1,h⟩:=f9 h;rw [a7,a7,a7,a7,d6,d6,d6,ad,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7,a7] at h1;(first | unfold g6 at h1 | unfold g7 at h1);simp only [a7,j3,i5] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only [k0] at hb;rw [a7] at h2;obtain ⟨z0,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [a7,a7] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only [k0] at hb;rw [a7] at h3;obtain ⟨z,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [a7,a7] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a7] at h4;obtain ⟨r,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw [a7,a7] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a7,j3,i5] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f9 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold H2
 exact V4 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y1,a7,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y1,a7,↓reduceIte] using h))
theorem Vl (i target m m60 f k2:ℕ) (p:Bool×h8) :
  i7 i target m m60 f (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r6 target p.2.ws||(k5 i m60 f (a0b (a0b k2)) p).any
    (fun q=>i7 i target m m60 f (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i7 k5;simp only [s,ac,↓reduceIte,ah,ak,L8];unfold N0;simp only [a7,d6,N2,l5,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f9 e;obtain ⟨o,e⟩:=f9 e;simp only [o,↓reduceIte,a10,a11]
     cases n:beq (g1 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [n] at e
       have x:g1 p.2.ws <= a0b (a0b (a0b k2)):=by
        have h1:=a0h.mp r
        have hne:g1 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
         rw [a0e.mpr he] at n;cases n
        omega
       rw [Dr i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [a0e.mp n];rw [L9 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i7 k5;simp only [s,↓reduceIte,ag,al,L8];unfold N3;simp only [a7,d6,N2,Ei,l5,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f9 e;have hle_all:g1 p.2.ws <= a0b (a0b (a0b (a0b k2))):=a0h.mp r
     cases j:beq (g1 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,a10,a11,ad]
       have hneT:g1 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
        rw [a0e.mpr he] at j;cases j
       cases l:beq (g1 p.2.ws) (a0b (a0b (a0b k2)))
       . rw [l] at e
         have hne0:g1 p.2.ws≠a0b (a0b (a0b k2)):=fun he=>by
          rw [a0e.mpr he] at l;cases l
         cases k:beq (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:a0b (g1 p.2.ws)≠a0b (a0b (a0b k2)):=fun he=>by
            rw [a0e.mpr he] at k;cases k
           have v:a0b (g1 p.2.ws) < a0b (a0b (a0b k2)):=by omega
           rcases e with hb | hu
           . left;exact Wc i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:a0b (g1 p.2.ws)=a0b (a0b (a0b k2)):=a0e.mp k;rcases e with hb | hu
           . left;exact Wb i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l5] using hb)
           . right;exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:g1 p.2.ws=a0b (a0b (a0b k2)):=a0e.mp l;rcases e with hb | hu
         . left;rw [u];exact Wa i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2))):=by
            cases y:ble (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2))) with
            | false=>rfl
            | true=>have:=a0h.mp y;omega
           exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f9 e;simp only [j,o,↓reduceIte,a10,a11];rw [a0e.mp j];rw [L9 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem C6 (f target i m60 e k2:ℕ) (ps:List (Bool×h8))
  (k:ps.all (fun p=>!r6 target p.2.ws)=true)
  (j:(ps.flatMap (k5 f m60 e (a0b (a0b k2)))).all
   (fun q=>!i7 f target i m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i7 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [a08] at k j ⊢;intro p hp;have hg:r6 target p.2.ws=false:=by simpa using k p hp
 rw [a06]
 cases h:i7 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Vl f target i m60 e k2 p h;rw [hg,al,a0w] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (k5 f m60 e (a0b (a0b k2))):=a2c.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem A6 (h target f m60 e k2:ℕ) (rs:List h8)
  (j:rs.all (fun s=>!r6 target s.ws)=true)
  (i:(rs.flatMap (fun s=>k5 h m60 e (a0b (a0b k2)) (true,s))).all
   (fun q=>!i7 h target f m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i7 h target f m60 e (a0b (a0b (a0b k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=C6 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t0 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (a0f f (e9 l)) e) e &&
 beq (b7 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then p4 m60 l else true)
end FastEval
section Soundness
def G6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p7 pairs w.tt
 hhi:w.hi=p6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:G6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l9 lanes.length^^^w.c
lemma o4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) :
  G6 w.c lanes.length (fun l=>f0 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,o8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W6 i f;refine ⟨h1,fun he=>(r4 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact a0d (h ha)
 . exact a0c (e hb)
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,a0p,ap,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Uf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,a0p,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Wp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Wl]
 . rw [ha.hhi,hb.hhi,Wj]
 . refine ⟨q7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [o8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r3 ha.hb.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2,uP (h2 he).1,vP (h2 he).2,a07]
lemma Xj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Xh]
 . rw [ha.hhi,hb.hhi,Wr]
 . refine ⟨r3 ha.ha.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [o8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q8];rcases h2 he with h | h
   . rw [uP h,a0o,x6 (by rw [a03,a07])]
   . rw [vP h,x6 (by rw [a03,a07])]
lemma Wq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,a0p] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Wm (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Wk (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [a0p]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,a0p,au,o6,o5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [a0p]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [G1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [G1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,a0o]
 . exact ha.hnc
lemma Uq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
   else a0f pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d5 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Du (Dl _) (o4 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Du (Dl _) (o4 hb).1;have v:a.c < 64^lanes.length:=(o4 ha).1;have hbc_lt:b.c < 64^lanes.length:=(o4 hb).1
 have j:=T9 lanes.length pz (a.c&&&b.c) m (r3 v) (fun l hl=>by
  rw [t7];have:=u l hl;have:=((o4 ha).2 l hl).1;have:=((o4 hb).2 l hl).1;have:=(N1 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=q7 (r3 ha.ha.1) (r3 hb.ha.1);have k:zc < 64^lanes.length:=q7 (q7 ha.ha.1 hb.ha.1) (r3 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Uh h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,M6,K9 _ _ hl,o8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,M6,K9 _ _ hl,o8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,o8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,o8]
    simpa [d,zc,o8,t7,s,r,y,x] using t
   have i:=k7 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k7 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact De lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=q7 (r3 ha.hb.1) (r3 hb.hb.1);have k:zc < 64^lanes.length:=q7 (r3 ha.ha.1) (q7 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Uo h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,M6,K9 _ _ hl,o8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,M6,K9 _ _ hl,o8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,o8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,o8]
    simpa [d,zc,o8,t7,s,r,y,x] using t
   have i:=k7 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k7 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact De lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,t7,o8]
 . exact Tb h1 h2 h3 h4
 . exact Tm h1 h2 h3 h4
lemma Wg (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Wo (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f1,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [a0p,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D3 (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Vs (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have e:=hp _ (a01 hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Sd (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Wg M pairs[r].1 pairs[r].2) (Wo M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l4 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s1.testBit r=true at f;rw [l4 (i w hw)] at f;simp [hr] at f
lemma U4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target 0 zs (ws.map J.tt).toFinset) :
  b7 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have i:=hp _ (a01 hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Se (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (D3 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=a0w.mp h1;change w.s0.testBit r=true at e;rw [l3 (f w hw)] at e;simp [hr] at e
lemma A7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b7 false ws=2^pairs.length - 1:=by
 have e:=m4 h;rw [a00 m,a02,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have l:=hp _ (a01 hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (D3 M pairs[r].1 pairs[r].2) h (by rw [a00 m,a02,hc,i])
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s0.testBit r=true at f;rw [l3 (j w hw)] at f;simp [hr] at f
theorem T5 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e6 M) (f1 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m4 t;rw [a0n q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [a0r] at hc;rcases m with ha' | hb'
       . rw [a21,a2a ha'] at hc;have:=a1o b e;omega
       . rw [a2a hb'] at hc;have:=a1o a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [a0n q];omega
      refine ⟨s,∅,a16 _,a2t _,a2u _,fun r hr=>?_⟩;have o:=hp _ (a01 hr)
      obtain ⟨w,hw,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (D3 M pairs[r].1 pairs[r].2) t k
      rcases a0g.mp hw with rfl | hw'
      . rcases D3 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact a0d ⟨a,hs' ▸ by simp,h1⟩
        . exact a0d ⟨b,hs' ▸ by simp,h2⟩
      . exact a0d ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',a0n (by simp [zl,j]),a0n p]
      have k:(insert z e).card=zs.length:=by
       rw [a0n q];simp only [a0r] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hR' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hS' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=a1q.mp n zb;have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ a1h a (a1h b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [a1q];intro u hu zc;rcases a0g.mp hu with rfl | zf
          . exact j (f zc)
          . rcases a0g.mp zf with rfl | ze
            . exact p (f zc)
            . exact a1q.mp n (a1w.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases D3 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact a0d ⟨a,by simp,h1⟩
              . exact a0d ⟨b,by simp,h2⟩
            . exact a0d ⟨w,by simp [v,hw],z2⟩
          . exact a0c ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ a1h a (a1h b zg),?_,fun r hr=>?_⟩
          . rw [a28];intro u hu zd;rcases a0g.mp hu with rfl | zf
            . exact j (i zd)
            . rcases a0g.mp zf with rfl | ze
              . exact p (i zd)
              . exact a28.mp n (a1w.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact a0d ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Vs M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact a0c ⟨a,by simp,h1⟩
                . exact a0c ⟨b,by simp,h2⟩
              . exact a0c ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m4 t;rw [a0n q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',a2a hm] at hc;simp only [a0r] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',a0n j]
    have k:(insert z e).card=zs.length+1:=by
     rw [a0n q];simp only [a0r] at hc;omega
    have zi:z=M^^^a:=a0m.mp (a0k.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],a2g.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (a01 hr)
    obtain ⟨w,hw,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (D3 M pairs[r].1 pairs[r].2) t k
    rcases a0g.mp hw with rfl | hw'
    . right;refine ⟨a,a19 _,?_⟩;rw [zi,a0p,a0p,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact a0d ⟨w,hw',hd⟩
lemma Cz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d5 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p4 (2^pairs.length - 1) ws=true:=by
 rw [V9,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g0 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l3 (h w hw)] at l
  split_ifs at l with hr
  rw [af,a06] at l;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,l.1,l.2]
  have k:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t6 (h w hw)] at m
  split_ifs at m with hr
  rw [af,a06] at m;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,m.1,m.2]
  have k:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [a08];intro w hw;unfold D7;rw [ad]
   by_cases h1:land once w.s0=0
   . exact a0d (a0e.mpr h1)
   . right;apply a0e.mpr
     by_contra h2
     exact a1q.mp q (y w hw h1) (x w hw h2)
 . rw [a0e];apply ar;intro r;rw [Tq,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,a0w];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=a0e.mpr (by
        by_contra o;exact a1q.mp q hu (x w hw o))
       unfold v6;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l3 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=a0e.mpr (by
        by_contra o;exact a28.mp q hu (y w hw o))
       unfold v6;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t6 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v6 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=a0w.mp ha;unfold v6 at n
       split_ifs at n
       . rw [l4 (h w hw)] at n;simp [hr] at n
       . rw [t6 (h w hw)] at n;simp [hr] at n
       . rw [l3 (h w hw)] at n;simp [hr] at n
lemma U0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  p4 (2^pairs.length - 1) ws=true:=by
 have f:=m4 h;rw [a00 l,a02,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=A7 hp l j h (Nat.le_refl _) (by omega);refine Cz ws j (ws.map J.tt).toFinset ∅ (a16 _) (a2t _) (a2u _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k8,au] at i;simp only [hr,decide_true,a0w] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l3 (j w hw)] at e;simp only [hr,↓reduceDIte,af,a06] at e;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    T5 hp zs nu (ws.map J.tt).toFinset h (by rw [a00 l,a02,hc,o])
   exact Cz ws j R S hR hS m p
lemma Tr {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m4 h;rw [a00 z,a02,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=A7 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k8,au] at p;simp only [hi,decide_true,a0w] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l3 (q w hw)] at n;simp only [hi,↓reduceDIte,af,a06] at n;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact T5 hp zs nu _ h (by rw [a00 z,a02,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,a0e,a0e]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . right;rw [l3 e];simp [hi,m,l]
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu (a1q.mp z0 t)
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [l3 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . right;rw [t6 e];simp [hi,m,l]
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [t6 e];simp [hi]
lemma Dn {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  u7 (2^pairs.length - 1) (b7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m4 h;rw [a00 z1,a02,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=A7 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k8,au] at v;simp only [hi,decide_true,a0w] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l3 (t w hw)] at m;simp only [hi,↓reduceDIte,af,a06] at m;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact T5 hp zs nu _ h (by rw [a00 z1,a02,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l3 e];simp [hi,p,o]
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l3 f];simp [hi,p,o]
        . left;left;rw [k8,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t6 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t6 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k8,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (a1i hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t6 e,t6 f];simp [hi]
    . rw [t6 e,l3 f];simp [hi]
    . rw [l3 e,t6 f];simp [hi]
    . rw [l3 e,l3 f];simp [hi]
 unfold u7;simp only [a7,d6,ad,a0e]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>a1q.mp l z) (by simp) (fun _=>a1q.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>a1q.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>a1q.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma U5 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e6 M) (f1 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  r8 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L3 k h;simp [r8,d6,ha]
 | cons z zs =>
  have q:zs=[]:=a2h (by simp only [a0r] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
    subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- a02 J.tt,<- a00 k,hs',a3b v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [a0g,a0m] at hx hy;have s:x.tt≠y.tt:=by simpa using (a0u.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact a0d ⟨h1,h2⟩ | exact a0c ⟨h1,h2⟩
     simp only [e6,a0k,a0g,a0m] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r8,d6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [r8,d6,ad,a0e,i2];left;rw [h1,h2,a0y,<- he]
       . simp only [r8,d6,ad,a0e,g9];right;rw [h1,h2,a0o,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
     subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L3 k hs';simp only [f1,a0k,a0m] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- a2q] using this.symm
     simp [r8,d6,hx,u]
lemma Dg {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (qd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M)
  (h:i1 (e6 M) (f1 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  v8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,a0p,a15] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,a0p] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=U5 qd h h1
   cases ws with
   | nil=>simp [r8] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [v8,r8] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r8,d6,ad,a0e] at zu;simp only [v8,a7,d6,ad,a0e];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r8] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m4 h;rw [a00 qd,a02,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 g2,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      o9 (e6 M) (f1 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      o9 (e6 M) (f1 M) isU2 s1 z2 g2/\g2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g2,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨g2,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g2,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g2,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g2,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ a0v _ hm)
    have qt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [a0n qr,a1d] at hc;exact a29.mp (by omega)
    subst qt;have hz2g:z2=target:=a3a (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>qk (hs0 ▸ a0v _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);simp only [a0m] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have qs:x.tt=a:=(a0m.mp (zm ▸ a0x _ (by simp))).symm;have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ a0v _ hu;simpa [qs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ a1h z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have z0:=j a (qs ▸ zr x (by simp));simp only [e6,a0k,a0g,a0m] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qb (h.trans (e ▸ z0.1))
         . exact qa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact qb (h.trans (a0y _ _ ▸ e ▸ z0.1))
         . exact qa (h.trans (a0o _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (a0u.mp qd).1
     have qh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- qh] at hu;simpa only [a0g,a0m] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have qf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (a0x _ (by simp));have hb:=i b (a0x _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e6,a0k,a0g,a0m] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,a0y]
         . right;rw [h,a0o]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e6,a0k,a0g,a0m] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v8,a7,d6,ad,a0e,i2,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).1,a0y]
       . right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.2,a0o]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have qi:z1=u:=a0m.mp (hs1' ▸ a1l z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=a0m.mp (a0k.mp l).1;rw [<- qi] at h1;have:=congrArg (M^^^·) h1;simpa [<- a2q] using this.symm
        simp only [v8,a7,d6,ad,a0e,i2,g9,q4];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have qp:a=x.tt\/a=y.tt:=i a (a0x _ (by simp));have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e6,a0k,a0g,a0m] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,a0y]
           . right;rw [h,a0o]
        simp only [v8,a7,d6,ad,a0e,i2,g9,q4];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [a0y];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [a0o];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=a0u.mp qd;have h2:=a0u.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have qg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- qg,a0n (by simp [zv.1,zv.2.1]),
        a0n (by simp [zv.2.2]),a1d]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have qm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
         rw [a0n zj] at qm;omega
       . rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
         rw [a0n zj] at qn;omega
      have hu:=a1k ({a}:Finset ℕ) rest1;rw [a1d] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
       rw [a0n zj] at qn;have hr0:rest1.card=0:=by omega
       have hu:=a1k ({a,b}:Finset ℕ) rest1;have h2:=a1o a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have qm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
        rw [a0n zj] at qm;omega
       obtain ⟨c,ql⟩:=Finset.card_eq_one.mp zn;subst ql
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [a0g,a0m] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [qg];ext q;simp only [a12,a0g,a0m];tauto
       have qq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have qo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have qc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [a0g,a0m] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl qq
         | exact absurd rfl qo
         | exact a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩
         | exact a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩
         | exact a0c (a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
       simp only [e6,a0k,a0g,a0m] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       simp only [v8,a7,d6,ad,a0e,i2,g9]
       have qe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases qc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [a0y y.tt x.tt] at h)
        try (rw [a0o y.tt x.tt] at h)
        try (rw [a0y w.tt x.tt] at h)
        try (rw [a0o w.tt x.tt] at h)
        try (rw [a0y w.tt y.tt] at h)
        try (rw [a0o w.tt y.tt] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [a0r] at hc;omega
def g4 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g4 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g4]
 | cons w e ih =>
  have hnd':=a0u.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>i x (a1x _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(o4 f).2 l hl;simp only [g4,a04,a1t,a17,a2p]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (a0j.mp (a0k.mp hm).1)
  by_cases hf:f0 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,a0n j];unfold g4 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k9 (e6 M_l) (f1 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i9 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g4 ws l=32+u+k
lemma Tc {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:p0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  p0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma F8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d5 M pairs lanes w)
  (j:p0 avM_fn lanes k nu pz ws)
  (z:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g3 lanes.length=g3 lanes.length:=by
 rw [x3 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [a05,a1g hl];exact a01 hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,i9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Cq e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Dm q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (M4 f (by omega) y)
 have hfc:=Ss z1 x hl;omega
lemma So {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:h8),
   (c ∈ j0 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor accCut (b7 d l1)) (g5 k (l1.reverse++acc) e) e false \/
    c ∈ j0 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor accCut (b7 d l1)) (g5 k (l1.reverse++acc) e) e true) ->
   c ∈ j1 j m60 i d f sz ls pz ws a (e4 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,j1,a1e,a3c,y3,g9,a1r] at hc ⊢;rcases hc with h | h
  . exact a0d (a0d h)
  . exact a0d (a0c h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,j1,a1e];right;apply ih (y::acc) (lor accCut (e4 d y)) e c;simpa [a0t,a0s,m0,g9,a1b] using hc
lemma Sp {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:h8),
   (c ∈ j0 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g5 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j0 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g5 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [a2i,i0,a1e,a3c,y3,g9,a1r] at hc ⊢;left;exact So l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [a2d,i0,a1e];right;apply ih (y::acc) (lor accCut (e4 d y)) l1 e c;simpa [a0t,a0s,m0,g9,a1b] using hc
lemma Tw {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:h8),
   c ∈ D1 i m60 h f sz ls pz ws a (lor accCut (b7 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ r9 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,r9,a1e,a3c,y3,g9,a1r] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,r9,a1e];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [a0t,a0s,m0,e4,g9,a1b] using hc
lemma Dv {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g4 l1 l=g4 l2 l :=
 (hp.map _).sum_eq
lemma Sc {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d5 M pairs lanes a) (o:d5 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e6 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:p0 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b6 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  p0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=o4 m;have i:=o4 o;have zj:a.c&&&b.c < 64^lanes.length:=r3 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact q7 (q7 m.ha.1 o.ha.1) (r3 m.hb.1)
  . exact q7 (r3 m.ha.1) (q7 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,t7,o8]
  . exact Ub h1 h2 h3 h4
  . exact Ug h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t7];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (N1 h1 h2).1
 have zi:=T9 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k7 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Sl m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k9 (e6 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i9 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b6 a.c l+b6 b.c l+g4 r l:=by
   rw [Dv y l];simp only [g4,a04,a1t];omega
  have hsum_nwr:g4 (nw::r) l=b6 nw.c l+g4 r l:=by
   simp only [g4,a04,a1t]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Dc av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Cy z2,?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t7,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Da z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact a0c (a0c (a1l _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t7,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:i9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r4 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h0];left;simp
         . rw [q8,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h1,a0y,a03,a07];exact f b q
         . rw [q8,h1,a0o,x6 (by rw [a03,a07])];right;left;rfl
     . rcases (r4 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h0];left;simp
         . rw [q8,h0,a1r];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h1,a03,a07];exact f a s
         . rw [q8,h1,x6 (by rw [a03,a07])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Ua zu zt).2 zn;rw [t7] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zs:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g4 (nw::b::r) l=b6 b.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g4 (nw::a::r) l=b6 a.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g4 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Si {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d5 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f1 M a.tt)
  (t:ws.Perm (a::r))
  (n:p0 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  p0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=o4 z2
 have e:=k7 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k9 (e6 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i9 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b6 a.c l+g4 r l:=by
   rw [Dv t l];simp only [g4,a04,a1t]
  have hsum_nwr:g4 (nw::r) l=b6 a.c l+g4 r l:=by
   simp only [g4,a04,a1t,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Dd (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Cy s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Db s ha' hz',?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact a0c (a0c (a1l _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:i9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,G1 (v _ z1)];rcases (r4 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zb:=k7 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g4 (nw::a::r) l=b6 a.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   rw [e.2 l hl] at heq';omega
lemma Do {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d5 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact a0d h1
   . exact a0c h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l5,k8];simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q4,a0p,hlo r (a1i hr),hhi r (a1i hr)];rfl
   rw [h1,h2];rfl
theorem U2 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d5 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (a0b sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (r9 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B1 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=a0h.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [r9,ao,ad] at h;change b8 _ (B1 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d6,ad];rcases h with h1 | h2
  . left;unfold D1 at h1
    cases hp':y6 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,a0q,ac] at h1
    cases hg':beq (land (a0f pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,a0q] at h1
    cases hf':q9 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,a0q] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j7,List.any_cons,a0q,a1s,v,ai,<- zc,l5,ad] at h1;simp only [a7,d7,j3,d6,l5]
    have o:beq (lor (b7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k8,l4 n]
      have h1:ws.any (fun w=>(e4 false w).testBit r)=false:=by
       simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b7 false e) (b7 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b7 false ws|||a.s1=((b7 false e|||b7 false m)|||a.a0)|||a.s0:=by
         rw [u,x7,V2,m0,<- Uf n];apply ar;intro j;simp only [aq,e4,d7]
         cases (b7 false e).testBit j <;> cases (b7 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (a1i hr)
     apply a0e.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (a0d (a0e.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (a0c (a0e.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact a0o _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [a0t,a0s] using u) h2
theorem Ud {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d5 M pairs lanes w) (zh:a0b sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   H1 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e5 ws)=true:=by
 have za:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=a0h.mpr (by omega);have z1:ble (a0b sz) e=true:=a0h.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have zc:beq (a0b sz) e=true:=a0e.mpr zh;have zb:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j0 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y0 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d5 M pairs lanes a:=z a (q ▸ by simp)
  have m:d5 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨j,?_⟩;simp only [y0,ac,↓reduceIte];rw [a7];apply g8 t;rw [a7,a7,a7,a7,a7,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g8 hb;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 zg;rw [a7,a7];simp only [<- k0] at v;apply g8 v
     first
     | (have hd:=x2 (2^pairs.length - 1) (f2 f false a b) a k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     | (have hd:=x2 (2^pairs.length - 1) (f2 f true a b) a k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 zf;rw [a7,a7];simp only [<- k0] at v;apply g8 v
     first
     | (have hd:=x2 (2^pairs.length - 1) (f2 f false a b) b k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     | (have hd:=x2 (2^pairs.length - 1) (f2 f true a b) b k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(L1 (f2 f false a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Do z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,o6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,o5,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g8 ze)
     | (
      have hc:=(L1 (f2 f true a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Do z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,o6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,o5,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g8 ze)
     rw [a7];apply g8 y;rw [a7];apply g8 z0;apply g8 hf;rw [a7];(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn)
 unfold H1
 exact U1 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y0,a7,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y0,a7,↓reduceIte] using hd⟩)
theorem Uc (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   H0 m m60 f (shiftRight f 5) ls pz n ws (e5 ws)=true:=by
 have z:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=a0h.mpr (le_refl _);have x:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z1:beq e e=true:=a0e.mpr rfl;have z0:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j0 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x9 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s] at h)
   refine ⟨j,?_⟩;simp only [x9,ac,↓reduceIte];rw [a7];apply g8 p;rw [a7,a7,a7,a7,a7,d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a7];simp only [<- k0] at hb;apply g8 hb;rw [a7];simp only [<- k0] at u;rw [<- d6] at u;apply g8 u
     first
     | (have hd:=L5 m60 (f2 f false a b) k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at v)
     | (have hd:=L5 m60 (f2 f true a b) k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at v)
     apply g8 v;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x4 (f2 f false a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x4 (f2 f true a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a7];apply g8 za;apply g8 hf;rw [a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x4 (f2 f false a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x4 (f2 f true a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a7];apply g8 z2;apply g8 hf;rw [a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn)
 unfold H0
 exact U1 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [x9,a7,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [x9,a7,↓reduceIte] using hd⟩)
theorem Ue (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:a0b sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   H2 k m60 f (shiftRight f 5) ls pz (beq (a0b (a0b sz)) e) n ws (e5 ws)=true:=by
 have x:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=a0h.mpr (by omega);have u:ble (a0b sz) e=true:=a0h.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have y:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j0 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 l) (a9 m)) (g5 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y1 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨i,?_⟩;simp only [y1,ac,↓reduceIte];rw [a7];apply g8 p;rw [a7,a7,a7,a7,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g8 hb;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 z1;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 z0;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a7];apply g8 t;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5]
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g8 za hn)
 unfold H2
 exact U1 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y1,a7,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y1,a7,↓reduceIte] using hd⟩)
theorem Tz {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:h8)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d5 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (r6 target st0.ws||(k5 M (2^pairs.length - 1) (g3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i7 M target m (2^pairs.length - 1) (g3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i7 M target m (2^pairs.length - 1) (g3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g1 st0.ws) (a0b (a0b (k+2)))=true:=by
  rw [u3];exact a0h.mpr s
 cases nb
 . unfold i7 k5;simp only [ac,↓reduceIte,ah,ak,L8];unfold N0;simp only [a7,d6,d7,N2,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢
       cases l:beq (g1 st0.ws) (a0b (a0b (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:g1 st0.ws <= a0b (k+2):=by
          rw [u3] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [a0e.mpr he] at l;cases l
          omega
         rw [Dr M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [a0e.mp l] at e;rw [L9 M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i7 k5;simp only [↓reduceIte,ag,al,L8];unfold N3;simp only [a7,d6,d7,N2,Ei,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases f:beq (g1 st0.ws) (a0b (a0b (k+2)))
     . simp only [f,↓reduceIte,ac,ao,a10,a11,ad] at e ⊢;have r:g1 st0.ws≠k+4:=fun he=>by rw [a0e.mpr he] at f;cases f
       rw [u3] at r
       cases j:beq (g1 st0.ws) (a0b (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u3,a0e.mpr he] at j;cases j
         cases i:beq (a0b (g1 st0.ws)) (a0b (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:a0b st0.ws.length≠k+3:=fun he=>by rw [u3,a0e.mpr he] at i;cases i
           have v:a0b (g1 st0.ws) < a0b (k+2):=by rw [u3];omega
           rcases e with hb | hu
           . left;exact Ue M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (a0h.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:a0b (g1 st0.ws)=a0b (k+2):=a0e.mp i;rcases e with hb | hu
           . left;rw [<- l5];exact Ud (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (a0h.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:g1 st0.ws=a0b (k+2):=a0e.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Uc M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (a0b (g1 st0.ws)) (a0b (k+2)):=by
            cases y:ble (a0b (g1 st0.ws)) (a0b (k+2))
            . rfl
            . have:=a0h.mp y;omega
           rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢;rw [a0e.mp f] at e;rw [L9 M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Ut {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (qg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (qz:(ws.map J.tt).Nodup) (qw:∀ w ∈ ws,d5 M pairs lanes w)
  (qq:p0 avM_fn lanes (k+3) nb.toNat pz ws)
  (xy:l6 (e6 M) (f1 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (yw:zs.length <= k+3) (ue:ws.map J.tt≠[target]) :
  ∃ (c:h8) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g3 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g3 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r9 M (2^pairs.length - 1) (g3 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
    p0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l6 (e6 M) (f1 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have yt:=m3 xy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L3 qz xy;exact absurd (by simp [hx]) ue
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g3 lanes.length
  have qo:∀ l < lanes.length,32 <= b6 pz l :=
   (x3 lanes.length pz qq.1).mp (F8 qg qz qw qq yt yw)
  have hle':zs'.length <= k+2:=by simp only [a0r] at yw;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e6 M) (f1 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y5 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y5;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U0 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=A7 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases xy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yn,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩ |
            ⟨ub,⟨A,f,⟨a_tt,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩⟩
  . have zo:=m3 ze;have qk:z ∉ f:=fun hm=>qh (hs ▸ a0v _ hm);have qc:=m4 zo;rw [a0n qk] at qc;have qv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));have ym:b_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨wa,xi,rfl⟩:=a0i.mp qv;obtain ⟨wb,xh,rfl⟩:=a0i.mp ym;have yp:wa≠wb:=fun he=>yn (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l6 (e6 M) (f1 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b7 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
        p0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l6 (e6 M) (f1 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yi qb xu hz' xx zz yl;have m:=m3 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=a3d
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [a0s] using (a3d (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map J.tt:=fun hm=>(a0u.mp qa).1 (a1x _ hm);have xf:b.tt ∉ r.map J.tt:=(a0u.mp (a0u.mp qa).2).1;have zx:(r.map J.tt).Nodup:=(a0u.mp (a0u.mp qa).2).2;have hab':a.tt≠b.tt:=fun he=>(a0u.mp qa).1 (by simp [he]);have yf:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=qw a (u.mem_iff.mpr (by simp));have zw:d5 M pairs lanes b:=qw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));have t:=a0k.mp hz'
     have yk:q9 M z ws=true :=
      Dt t.2.1 t.2.2 (fun hm=>qh (a0j.mpr hm))
     have yh:h7 ls a.tt b.tt z=true:=Wn ls a.tt b.tt z xx
     have yr:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [a0g,a0m] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yr;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=l9 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d5 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Wp z0 zw
      . subst zn;exact Xj z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xe:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- xe,<- xu]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qf (h ▸ hv);have h2:v≠b.tt:=fun h=>xf (h ▸ hv);rcases he.mp (a0c (a0c hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (a0c hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xa:=Sc (nw:=nw) e z0 zw zn rfl hz' u (Tc qq yi) qo keepA keepB;have zf:=xa.1;have zg:=xa.2.1
     have xg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d5 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (xu ▸ by simp [he])
      have xr:z≠b.tt:=fun he=>qh (xu ▸ by simp [he])
      cases zr:keepA <;> cases xm:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::r).map J.tt).Nodup:=a0u.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           exact a0c ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,xr,zu],a0u.mpr ⟨xf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h2:v=b.tt
           . exact a0c (a0d h2)
           . exact a0c (a0c ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::a::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,qr,zu],a0u.mpr ⟨qf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . exact a0c (a0c ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::a::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,qr,xr,zu],a0u.mpr ⟨by simp [hab',qf],a0u.mpr ⟨xf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . by_cases h2:v=b.tt
             . exact a0c (a0c (a0d h2))
             . exact a0c (a0c (a0c ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xg;have hstep_inv':p0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=F8 qg hnc q hstep_inv' (z1 ▸ m) hle'
     have qm:pz0&&&gd=gd:=by
      rw [x3 lanes.length pz0 zg];intro l hl;have xk:=(x3 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=o4 z0;have qj:=o4 zw
       have yo:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(xa.2.2 j hj).2;have:=qo j hj;have:=(o4 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k7 lanes.length pz0 b.c zg qj.1 (fun j hj=>by
          have:=yo j hj;have:=(qj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k7 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have xv:=k7 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)
         have u2:=k7 lanes.length (pz0 - a.c) b.c xv.1 qj.1 (fun j hj=>by
          rw [xv.2 j hj];have:=yo j hj;have:=(zl.2 j hj).1;have:=(qj.2 j hj).1;omega)
         rw [u2.2 l hl,xv.2 l hl];omega
      omega
     have yb:b7 d cws=m60:=yl cws hnc q z1
     have zq:lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)=b7 d r:=by
      simp [r,x7,a1b]
     have yq:⟨z,cpz,cws⟩ ∈ j0 M m60 gd d (k+3) ws.length ls pz ws a b (e4 d a) (e4 d b)
       (lor (lor 0 (b7 d l0)) (b7 d l1)) r o e:=by
      unfold j0
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g9,<- zn] using yh
      have hfr':(if e then j5 M z ws else j4 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Sh yk
       . exact Sn yk
      have yy:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qg p hp).2.1 (by rw [h0,Nat.and_zero])
      have xw:(if e then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
        else a0f pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Uq yy z0 zw qq.1 qo (fun l hl=>(qq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xd:beq (land pz0 gd) gd=true:=a0e.mpr qm;simp only [hpor',xw,xd,ag,ac,↓reduceIte]
      have qe:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)) (if d then zs1 else zs0) =
        e4 d nw|||b7 d r:=by
       rw [zq,g9,a0o];cases d <;> rfl
      have qu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have u1:gd>>>5=l9 lanes.length:=Td lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,u1,i2,g9,q4]
      have ys:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xo:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e4 d nw|||b7 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g9,q4] using qe
      rw [qu,ys,xo,zq,xq,xp];simp only [hfr',ag,ac,↓reduceIte,a1e]
      cases zr:keepA <;> cases xm:keepB <;> simp only [zr,xm] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (a0f ws.length 1) (k+3)=true:=a0h.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e4 d nw|||b7 d r) m60=true:=by simpa [a0e,m0] using yb
        have yz:(!(d&&beq ws.length (k+3))||(beq (lor (b7 d r) nw.s0) m60||beq (lor (b7 d r) nw.a0) m60))=true:=by
         cases yc:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yv⟩:=ae.mp yc;have hlen0':=a0e.mp yv;exact Tr hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,yz,a2f,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 b.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 d nw|||b7 d r) (e4 d b)) m60=true:=by
         rw [a0e,g9,<- yb,m0,m0];apply ar;intro i;simp only [aq]
         cases (e4 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e4 d b).testBit i <;> rfl
        have xs:(!(d&&beq (a0b ws.length) (k+3))||u7 m60 (b7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yc:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=a0e.mp xb;exact Dn hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 d nw|||b7 d r) (e4 d a)) m60=true:=by
         rw [a0e,g9,<- yb,m0,m0];apply ar;intro i;simp only [aq]
         cases (e4 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e4 d a).testBit i <;> rfl
        have xs:(!(d&&beq (a0b ws.length) (k+3))||u7 m60 (b7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yc:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=a0e.mp xb;exact Dn hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz0 a.c) b.c) gd) gd=true:=a0e.mpr y;simp only [zh,zy,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq (a0b ws.length) (k+3)) (d&&beq (a0b (a0b ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
     have xl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Sp l0 [] 0 l1 o ⟨z,cpz,cws⟩;have ua:g5 (l0.reverse++[]) l1.reverse o=r:=by simp [g5,r]
       rw [ua]
       cases e
       . exact a0d yq
       . exact a0c yq
      rwa [<- qb] at xt
     exact ⟨⟨z,cpz,cws⟩,xl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have qn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases qt with h0 | hm | yu
     . exact a0d h0
     . simp only [a0g,a0m] at hm;rcases hm with h | h
       . exact a0c (a0d h)
       . exact a0c (a0c (a0d h))
     . exact a0c (a0c (a0c yu))
    by_cases qd:(!nb||beq ws.length (k+4))=true
    . have qy:b7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>exact U4 hp qw yt
         | true=>simp at hnb0
       . exact A7 hp qz qw yt yw (a0e.mp qs)
      have zd:l6 (e6 M) (f1 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=a0e.mp qs
         have hwr:ws.length <= f.card+2:=by
          rw [<- a02 J.tt,<- a00 qz,hs];have h1:=a1k ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=a1o wa.tt {wb.tt};simp at h2;omega
         have yx:(insert z f).card=zs'.length+1:=by
          rw [a0n qk];omega
         exact Sk ze yx
      have qi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b7 false cws=m60:=fun cws _ q z1 =>
       U4 hp q (z1 ▸ m3 zd)
      obtain ⟨l0,l1,o,qb | qb⟩:=Ej xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb hs hz qn zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb (by rw [hs,a25]) (Eg M wa.tt wb.tt ▸ hz) (by tauto) zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
    . have uc:nb=true:=by
       cases nb with
       | false=>simp at qd
       | true=>rfl
      subst uc
      have qx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qd (by simp [hb])
      obtain ⟨l0,l1,o,qb | qb⟩:=Ej xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb hs hz qn ze (fun _ _ q z1=>C7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb (by rw [hs,a25]) (Eg M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>C7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ub
    | true =>
     have zd:l6 (e6 M) (f1 M) target 0 z zs' (insert z f):=by simpa using ze
     have ql:=m3 zd;have qk:z ∉ f:=fun hm=>qh (hs ▸ a0v _ hm);have qc:=m4 ql;rw [a0n qk] at qc;have qv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨a,yd,rfl⟩:=a0i.mp qv;have t:=a0k.mp hz;have qp:z=M^^^a.tt:=a0m.mp t.1
     have ye:ws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 qz,hs];have:=a1k ({a.tt}:Finset ℕ) f;rw [a1d] at this;omega
     have yk:q9 M z ws=true :=
      Dt t.2.1 t.2.2 (fun hm=>qh (a0j.mpr hm))
     have yg:y6 ls a.tt z=true:=Vz ls a.tt z (by
      rcases qt with h0 | hm | yu
      . exact a0d h0
      . exact a0c (a0d (a0m.mp hm))
      . exact a0c (a0c yu))
     obtain ⟨l0,o,qb⟩:=a23 yd;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qb];exact a3d
     have xj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map J.tt:=(a0u.mp xj).1;have zx:(r.map J.tt).Nodup:=(a0u.mp xj).2;have yf:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=qw a yd;have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d5 M pairs lanes nw:=by
      subst qp;exact Wq (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xe:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xe,<- hs]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have yj:v≠a.tt:=fun h=>qf (h ▸ hv);rcases he.mp (a0c hv) with h1 | hr
        . exact absurd h1 yj
        . exact ⟨hr,yj⟩
      . rintro ⟨hv,yj⟩
        rcases he.mpr (a0c hv) with h1 | hr
        . exact absurd h1 yj
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have xa:=Si (nw:=nw) (fun p h=>(qg p h).1) z0 qp rfl hz u qq qo keepA;have zf:=xa.1;have zg:=xa.2.1;have zu:z ∉ r.map J.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact a0u.mpr ⟨zu,zx⟩
      . exact a0u.mpr ⟨by simp [nw,qr,zu],a0u.mpr ⟨qf,zx⟩⟩
     have q:∀ w ∈ cws,d5 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c hv
        . rintro (rfl | hv);exact a0d rfl;exact a0c ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
        . rintro (rfl | hv);exact a0d rfl
          by_cases h1:v=a.tt
          . exact a0c (a0d h1)
          . exact a0c (a0c ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 s,z1,a0n qk];omega
     have y:cpz&&&gd=gd:=F8 qg s q zf (z1 ▸ ql) hle'
     have qm:(pz - a.c)&&&gd=gd:=by
      rw [x3 lanes.length (pz - a.c) zg];intro l hl;have xk:=(x3 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xk
      . exact xk
      . have zl:=o4 z0
        have xv:=k7 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xa.2.2 j hj).2];have:=qo j hj;have:=(zl.2 j hj).1;omega)
        rw [xv.2 l hl] at xk;omega
     have xc:b7 false cws=m60:=U4 hp q (z1 ▸ ql)
     have zq:lor (lor 0 (b7 false l0)) (b7 false o)=b7 false r:=by
      simp [r,x7]
     have ud:⟨z,cpz,cws⟩ ∈ D1 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b7 false l0)) r o:=by
      unfold D1;have hpor':y6 ls a.tt (xor M a.tt)=true:=by simpa [q4,<- qp] using yg
      have hpz0':beq (land (a0f pz a.c) gd) gd=true:=a0e.mpr qm;have hfr':q9 M (xor M a.tt) ws=true:=by simpa [q4,<- qp] using yk
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',a1e]
      have qu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,qp,q4]
      have qe:lor (lor (lor 0 (b7 false l0)) (b7 false o)) a.a0 =
        e4 false nw|||b7 false r:=by
       rw [zq,g9,a0o];rfl
      rw [qu,qe,show xor M a.tt=z from qp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xc ⊢
      . left;have zh:ble ws.length (k+3)=true:=a0h.mpr ye;have z2:beq (e4 false nw|||b7 false r) m60=true:=by simpa [a0e,m0] using xc
        simp [zh,z2]
      . right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz a.c) a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 false nw|||b7 false r) a.s0) m60=true:=by
         rw [a0e,g9,<- xc,m0,m0];apply ar;intro i;simp only [aq]
         change ((e4 false nw).testBit i||(b7 false r).testBit i||(e4 false a).testBit i) =
             ((e4 false nw).testBit i||((e4 false a).testBit i||(b7 false r).testBit i))
         cases (e4 false nw).testBit i <;> cases (b7 false r).testBit i <;> cases (e4 false a).testBit i <;> rfl
        simp only [zh,zy,z2,a2f,↓reduceIte,List.mem_singleton];rfl
     have ya:⟨z,cpz,cws⟩ ∈ r9 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ r9 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Tw l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ud
      rwa [<- qb] at xt
     have xz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=a0e.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [xz,ya,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Dk {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d5 M pairs lanes w) ->
   p0 avM_fn lanes k nb.toNat pz ws ->
   l6 (e6 M) (f1 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i7 M target (M^^^target) (2^pairs.length - 1) (g3 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=a2h (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=L3 f e
  cases nb <;> simp [i7,t9,y7,Ee,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i7 t9;simp only [y7,ac,↓reduceIte];exact U5 f (m3 e) h
   . unfold i7 t9;simp only [y7,↓reduceIte];exact U5 f (m3 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i7 t9;simp only [y7,ac,↓reduceIte];exact Dg f (fun w hw=>(o w hw).sub) y v (m3 e) h
    . unfold i7 t9;simp only [y7,↓reduceIte];exact Dg f (fun w hw=>(o w hw).sub) y v (m3 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m4 (m3 e);rw [a00 f,a02] at hc;omega
    apply Tz (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Ee,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Ut hp u f o z e h hg;unfold k5;simp only [u3]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b7 false ws) (2^pairs.length - 1)=true:=a0e.mpr r;simp only [s,↓reduceIte,a10,a11,a0w];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,a10,a11,ad,a0w] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v2 tt rest
def v3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v3 tt rest
lemma Sw (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G6 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v2;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m8];simp only [a2n]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [m7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e)/64 =
       v2 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma Sx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G6 (v3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v3;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m8];simp only [a2n]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [m7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e)/64 =
       v3 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma G5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d5 M pairs lanes w) (i:ws.length <= 63) :
  e9 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e9 ws) l=g4 ws l/\g4 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e9,g4,M9],by simp [g4]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>o x (a1x _ hx);have ⟨n,h⟩:=ih m (by simp only [a0r] at i;omega);have f:=o4 k
  have j:=T9 lanes.length w.c (e9 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [a0r] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e9 e) l=b6 w.c l+g4 e l /\
   b6 w.c l+g4 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def b3:ℕ:=68719476735
def h9:ℕ:=5713958058
lemma Vt:b3=2^i3 - 1:=by decide +kernel
lemma x8 (r:ℕ):b3.testBit r=decide (r < i3):=by
 rw [Vt,au]
def Ek:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Yt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v9:List (List Bool):=Ek.map Yt
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E6 (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a8 (M k:ℕ):Prop:=¬ j2 (e6 M) (f1 M) (h9&&&M) k 1 (E6 M)
def D6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (p7 pairs w.tt)&&beq w.hi (p6 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v2 w.tt lanes)&&beq w.b (v3 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (l9 lanes.length) w.c)
def E7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=p7 pairs w
 let hi:=p6 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v2 w lanes
 let b:=v3 w lanes
 let c:=lor a b
 let nc:=xor (l9 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r5:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r5 xs acc else r5 xs (x::acc)
lemma M8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D6 M pairs lanes w=true):d5 M pairs lanes w:=by
 unfold D6 at h;simp only [af,a06,a0e,i2,g9,q4] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Sw w.tt lanes
 . rw [hb];exact Sx w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (J:List (List Bool)) (i:ℕ):ℕ:=u4 (J.map fun w=>w.getD i false)
theorem Ui (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [a05,a27];cases J[r]? <;> simp
theorem t8 (J:List (List Bool)) (i r:ℕ) :
  (f6 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f6,W1,Ui]
theorem W5 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [a05,a1g h,Option.getD_some];exact a01 h
theorem W4 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [a05,a3e h]
theorem Uk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,a05];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [a3e (by simp;omega),a3e (by omega)]
theorem Uj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,a05]
theorem Ec (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [a05,a27]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem X1 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f6 (J.map (fun w=>step w g)) i=f6 J i:=by
 apply ar;intro r;rw [t8,t8,Ec]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Uk (by rw [hl _ (W5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [W4 (a1i h)]
theorem Uv {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f6 J i=0:=by
 apply ar;intro r;rw [t8,a15]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (W5 h)];exact hi)
 . rw [W4 (a1i h)];rfl
theorem Wf {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f6 J i).testBit r=false:=by
 rw [t8,W4 (by omega)];rfl
lemma Eh {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&b3=x:=by
 apply ar;intro r;rw [ap,x8]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
lemma El {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||b3=b3:=by
 apply ar;intro r;rw [aq,x8]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
def X3 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem v5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f6 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [t8,Ec]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Uj (w:=J.getD r []) (g:=g);rw [hl _ (W5 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def En:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u0 (gs:List Gate):ℕ :=
 (gs.filter fun g=>En g.op).length
lemma Rz (C:Circuit):u0 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u0 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Ux {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,i9 b3 av (f6 J i))
  (g:Gate) (hg:X3 g) :
  ∃ z,(i9 b3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e6 b3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f1 b3 a)) /\
   f6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Wf hN;have n:∀ r,i3 <= r->b3.testBit r=false:=fun r hr=>by rw [x8];simp;omega
 have hmk':∀ r,r < i3->b3.testBit r=true:=fun r hr=>by rw [x8];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨b3,a0d (a0c (a0d rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,a0d (a0d rfl),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b3,a0d (a0c (a0d rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f6 J i,a0d (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨f6 J i,a0d (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨b3^^^f6 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f6 J i=0
        . exact a0d (a0d k)
        . by_cases f:b3^^^f6 J i=b3
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f6 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f6 J i&&&f6 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 J i&&&f6 J j=0
      . exact a0d (a0d k)
      . by_cases f:f6 J i&&&f6 J j=b3
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,a0y,Eh (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Eh (hi i)];exact e i
            . by_cases he:f6 J i=f6 J j
              . left;rw [he,a07];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f6 J i|||f6 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 J i|||f6 J j=0
      . exact a0d (a0d k)
      . by_cases f:f6 J i|||f6 J j=b3
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,a0o,El (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,a1r];exact e i
            . rw [hj1,El (hi i)] at f;exact absurd rfl f
            . by_cases he:f6 J i=f6 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b3^^^f6 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f6 J i=0
        . exact a0d (a0d k)
        . by_cases f:b3^^^f6 J i=b3
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f6 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G7 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Vm (gs:List Gate) :
  ∀ J,G7 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [G7]
 | cons g gs ih=>intro J;show G7 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Vn (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,X3 g)
  (n:tgt≠0) (m:tgt≠b3) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,i9 b3 av (f6 J i))->∀ o,f6 (G7 gs J) o=tgt ->
   j2 (e6 b3) (f1 b3) tgt gs.length (u0 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Ux hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=a0i.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u0 gs <= u0 (g::gs):=by
   unfold u0;rw [List.filter_cons];split_ifs <;> simp
  rw [a0r];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i9 b3 av (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [X1 hl g hi];exact e i
    exact a0d (A8 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i9 b3 (insert z av) (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X1 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    exact a0c (a0d ⟨a,ha,b,hb,p,z,hz,
     A8 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i9 b3 (insert z av) (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X1 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    have hnc_succ:u0 (g::gs)=u0 gs+1:=by
     unfold u0;rw [List.filter_cons,if_pos (by simp [En,k])];simp
    have j:u0 (g::gs) - 1=u0 gs:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Xk:v9.length=i3:=by decide +kernel
lemma Em:∀ w ∈ v9,w.length=12:=by decide +kernel
lemma Dp:h9≠0/\h9≠b3/\h9&&&b3=h9:=by decide +kernel
lemma Wi:(a1j 12).all (fun i =>
 let x:=f6 v9 i
 beq x 0||beq x b3||(X.map (fun u=>land u b3)).contains x)=true:=by decide +kernel
def M3 (i j w:Nat):Nat :=
 K8 (a14 2 i) fun pi=>K8 (a14 2 j) fun pj =>
  a0a (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma wW (i j w:Nat):M3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold M3;rw [y7,y7,O5,O5];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Ti (i j w k:Nat) :
  (M3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [wW]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,a0p,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,a0p,aq,
      Nat.testBit_two_pow_self,a2v]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [a0p,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>M3 i j (k4 xs w)
def V3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (V3 xs)
theorem F7 (xs:List (Nat×Nat)) (w k:Nat) :
  (k4 xs w).testBit k=w.testBit (V3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ti i j _ k).trans (ih _)
theorem Tf (xs:List (Nat×Nat)):Function.Injective (k4 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(V3 xs).surjective k;simpa only [F7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Te (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a&&&b)=k4 xs a&&&k4 xs b:=by
 apply ar;intro j;simp only [F7,ap]
theorem To (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a|||b)=k4 xs a|||k4 xs b:=by
 apply ar;intro j;simp only [F7,aq]
theorem Tg (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a^^^b)=k4 xs a^^^k4 xs b:=by
 apply ar;intro j;simp only [F7,a0p]
theorem Sy (xs:List (Nat×Nat)):k4 xs 0=0:=by
 apply ar;intro j;simp [F7]
theorem Ct (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j2 (e6 m) (f1 m) g k nu s ->
  j2 (e6 (k4 xs m)) (f1 (k4 xs m))
   (k4 xs g) k nu (s.image (k4 xs)):=by
 let f:=k4 xs;have fi:Function.Injective f:=Tf xs;have z0:f 0=0:=Sy xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact a2w f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact a0d (ih nu s skip)
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0d ⟨f a,a2w f ha,f b,a2w f hb,
     fun e=>ne (fi e),f z,a0k.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases a0g.mp member with rfl | h
      . exact a0g.mpr (a0d (Te xs a b))
      . rcases a0m.mp h with rfl;exact a0g.mpr (a0c (a0m.mpr (To xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0c ⟨j,f a,a2w f ha,f z,a0k.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases a0m.mp member with rfl;exact a0m.mpr (Tg xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j6 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j2 (e6 M) (f1 M) (h9&&&M) k 1 (j6 M A)
def y4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y4 xs (am/2) else y4 xs (am/2)
def B (am:ℕ):List ℕ:=y4 X am
theorem Ta {M k:ℕ} (h:a8 M k):V M X k:=h
theorem Dh {M k:ℕ} (h:V M X k):a8 M k:=h
theorem Vq {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j6 M A ⊆ j6 M A':=by
 intro x hx;simp only [j6,a0k,a0j,a0i] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Cv {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (C9 hb (Vq h))
theorem Sq {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Cv (fun a ha=>a1c.mp (a08.mp h a ha)) h'
theorem M2 (L:List ℕ):∀ (am a:ℕ),a ∈ y4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y4] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y4] at ha
  split_ifs at ha
  . rcases a0l.mp ha with rfl | h'
    . exact a0l.mpr (a0d rfl)
    . exact a0l.mpr (a0c (ih _ _ h'))
  . exact a0l.mpr (a0c (ih _ _ ha))
theorem Sb (am:ℕ) {M k:ℕ} (h:a8 M k):V M (B am) k :=
 Cv (fun a ha=>M2 X am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j6 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l6 (e6 M) (f1 M) (h9&&&M) 1 0 zs S
theorem T4 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Tn hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Ty (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases a0l.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j6,a0k,a0j,a0i] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=a08.mp hA a ha;simp only [ad,beq_iff_eq,a1c] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def G9 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def i8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r7 M target (a1j i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r5 raw []).map (E7 pairs lanes)
def v0 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r7 M target (a1j i3)
 beq (land M b3) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g3 lanes.length) &&
 beq i (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D6 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a4 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r7 M target (a1j i3)
 beq (land M b3) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g3 lanes.length) &&
 beq h (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Tt (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v0 M target f m60 h i K lanes e A =
   (a4 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D6 M (r7 M target (a1j i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Dx:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r5 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r5]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=a1c.mp hc;rw [r5,if_pos hc,ih,a0l];constructor
    . rintro (h | h)
      . exact a0d (a0c h)
      . exact a0c h
    . rintro ((rfl | h) | h)
      . exact a0c hx
      . exact a0d h
      . exact a0c h
  . rw [r5,if_neg hc,ih,a0l,a0l]
    tauto
theorem Tu:∀ (xs acc:List ℕ),acc.Nodup->(r5 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r5,if_pos hc];exact ih acc h
  . rw [r5,if_neg hc];exact ih _ (a0u.mpr ⟨fun hx=>hc (a1c.mpr hx),h⟩)
theorem Ys (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(E7 pairs lanes w).tt=w:=rfl
theorem Vj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (E7 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [a04,ih,Ys]
theorem Ef (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i8 M target lanes A).map J.tt =
   r5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Vj _ _ _
theorem Uw {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D6 M pairs lanes (E7 pairs lanes y)=true:=by
 unfold D6 E7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Ed {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ i8 M target lanes A) :
  ∃ x ∈ A,w=E7 (r7 M target (a1j i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i8,a0i] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Dx _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,a1f,a0i,af,
  a06] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem M1 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a4 M target e m60 f i K lanes=true) :
  v0 M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Tt,h,ai];simp only [af,decide_eq_true_eq,a08];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ef];exact Tu _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Ed hw;exact Uw (by rw [i2,i2,a03,a07]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ef]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply a1c.mpr;apply (Dx _ _ _).mpr;left;simp only [a1f,a0i,af,a06];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Ed hw;exact a1c.mpr (a0i.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Vr ha hl
theorem Sz {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (a1c.mp (a08.mp e r hr))) i
theorem Rv {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (C9 (M4 (Cr (m3 e)) f (le_refl 1)) hS)
theorem Dw {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v0 M target qc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>G9 M req l&&t0 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l6 (e6 M) (f1 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 unfold v0 at zp
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xa:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=r7 M target (a1j i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,a03,a0y M p.1,ze]
  refine ⟨ze,?_,?_,qi,?_⟩
  . rw [z0];intro he;simp [he] at qo
  . rw [z0];intro he;simp [he] at qn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qp qa;rw [<- i] at qa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=a3f.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have qh:(l.map J.tt).Sublist (v.map J.tt):=a2x.map J.tt List.filter_sublist;exact zi.sublist qh
 have f:∀ w ∈ l,d5 M pairs lanes w:=fun w hw =>
  M8 (zh w (a1f.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j6,a0k,a0j,a0i] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=a0i.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':l6 (e6 M) (f1 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ qa;have htr':=m3 hpor'
 have zq:l.length <= K+1:=by
  have:=m4 htr';rw [a00 z1,a02] at this;omega
 have ql:=L6 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=G5 f (by omega)
 have z2:=k7 lanes.length (j9 K lanes) (e9 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p0 (fun M'=>j6 M' A) lanes K 1 (k - e9 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have xi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(a1f.mp hw).1;obtain ⟨u,zb,qe⟩:=a0i.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,a03,a0y M _,xi.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - e9 l)&&&j=j:=by
  rw [zw];exact F8 (avM_fn:=fun M'=>j6 M' A) z z1 f zv htr' o
 have xh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=C7 s f htr';rw [hl,y3] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xa;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact a1n.mpr (za b hb' y)
        . have qj:M.testBit b=false:=a1n.mpr y;rw [i,ap,qj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     have qs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=a1n.mpr y;rw [i,ap,qj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     obtain ⟨p,qi,xf,xe⟩:=qr;obtain ⟨q,xd,xc,xb⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,U7,G4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨qi,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:t0 m60 j k K l=true:=by
  unfold t0;simp only [xh,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ah];exact C7 s f htr'
    . simp only [ag];exact A7 s z1 f htr' o (a0e.mp qt)
  . split_ifs with h
    . rw [qb];exact U0 s z1 f htr' o h
    . rfl
 have zr:G9 M req l=true:=by
  simp only [G9,a08,i2,a1c];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact a0j.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>G9 M req l&&t0 m60 j k K l) :=
  a1f.mpr ⟨zu,by simp [zr,xg]⟩
 exact zz l zn zs o hpor'
theorem Cu {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:v0 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zr:t0 m60 m j K e=true ->
   !i7 M target zc m60 m K true 0 (a0f j (e9 e)) e=true) :
  Z M A K A:=by
 unfold v0 at zp
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=r7 M target (a1j i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h9&&&p.1:=by
   rw [r,a03,a0y M p.1,zf]
  refine ⟨zf,?_,?_,qb,?_⟩
  . rw [z2];intro he;simp [he] at qj
  . rw [z2];intro he;simp [he] at qi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw qn zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have qe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw);have qm:=qn u z;rw [zd] at qm;exact decide_eq_true qm
 have k:∀ w ∈ e,d5 M pairs lanes w:=fun w hw=>M8 (zk w hw)
 have qd:(e.map J.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j6,a0k,a0j,a0i] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=a0i.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':l6 (e6 M) (f1 M) target 1 0 zs (e.map J.tt).toFinset:=qd ▸ zx;have htr':=m3 hpor'
 have zq:e.length <= K+1:=by
  have:=m4 htr';rw [a00 f,a02] at this;omega
 have qg:=L6 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=G5 k (by omega)
 have za:=k7 lanes.length (j9 K lanes) (e9 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p0 (fun M'=>j6 M' A) lanes K 1 (j - e9 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have xd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,a03,a0y M _,xd.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - e9 e)&&&m=m:=by
  rw [zh];exact F8 (avM_fn:=fun M'=>j6 M' A) s f k zg htr' v
 have xc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=C7 o k htr';rw [hl,y3] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact a1n.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,qc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     have qp:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply ar;intro b
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,qc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     obtain ⟨p,qb,xa,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,U7,G4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨qb,xa,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xb:t0 m60 m j K e=true:=by
  unfold t0;simp only [xc,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ah];exact C7 o k htr'
    . simp only [ag];exact A7 o f k htr' v (a0e.mp qq)
  . split_ifs with h
    . rw [zo];exact U0 o f k htr' v h
    . rfl
 have h1:=Dk (avM_fn:=fun M'=>j6 M' A) ql qk o s K true 0
  (j - e9 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xb;change !i7 M target zc m60 m K true 0 (j - e9 e) e=true at h2;rw [h1] at h2;exact a3g h2
theorem Sf {M target j m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (k:a4 M target j m60 f i K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:!t0 m60 f i K (i8 M target lanes A)=true) :
  Z M A K A :=
 Cu (M1 k) hL (fun h=>by rw [h] at e;exact a3g e)
theorem T8 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a4 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:([⟨0,a0f h (e9 (i8 M target lanes A)),i8 M target lanes A⟩]:List h8).all
   (fun s=>!i7 M target e m60 f K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Cu (M1 j) hL (fun _=>by simpa using i)
theorem Sm {K m:ℕ}
  (e:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (h:Z b3 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l6 (e6 b3) (f1 b3) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=a08.mp e x (M2 X m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&b3=h9:=Dp.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=a0j.mp hx;have hp:=valid hm;exact a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact a0j.mpr hx
theorem a3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Sq h h'
theorem Y (am:ℕ) {M k:ℕ} (h:a8 M k):V M (B am) k:=Sb am h
theorem a1 {M k:ℕ} (h:a8 M k):V M X k:=h
theorem b4 {M k:ℕ} (h:V M X k):a8 M k:=h
theorem c8 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Ty w hA h1 h2
theorem c7 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Sz e h
theorem Y7 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Z M A K req:=Rv req h
theorem k6 {M K:ℕ} {A:List ℕ} (h:Z M A K []):V M A K:=T4 h
theorem q6 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem q0 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=q6 (q6 (q6 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=q0 (q6 (q6 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=q0 (q6 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=q0 h
def N6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cp {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ N6 M A<->x ∈ j6 M A:=by
 simp only [N6,j6,a1f,a0i,a0k,a0j,
  af,a06,a0e,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,a1n.mpr (fun h=>h0 (a0e.mp h)),a1n.mpr (fun h=>h1 (a0e.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k4 xs M) M' &&
 beq (k4 xs (land h9 M)) (land h9 M') &&
 (N6 M A).all (fun x=>(N6 M' A').contains (k4 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:N xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold N at e;simp only [af,a0e,i2,a08,a1c] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Ct xs M (h9&&&M) k 1 (j6 M A) hb;rw [hM,hT] at hb';apply h;apply C9 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cp.mp (f x (Cp.mpr hx))
lemma V0:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [a0u] at e
  unfold y4
  split_ifs
  . rw [a0u]
    exact ⟨fun f=>e.1 (M2 xs (m/2) x f),V0 xs (m/2) e.2⟩
  . exact V0 xs (m/2) e.2
def f4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub b3) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>f0 M_sub u)).length+K_sub)
theorem f7 {M_sub K_sub K m:ℕ}
  (r:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (za:X.Nodup)
  (e:f4 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  Z b3 (B m) K (B m):=by
 unfold f4 at e;simp only [af,a06,a0e,a0h,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&b3=h9:=Dp.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=a08.mp r x (M2 X m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j6,a0k,a0j,a0i] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact a0j.mpr hu
  . intro hx;have hu:=a0j.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m3 n
 have j:∀ t ∈ (B m).toFinset,i9 M_sub (j6 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=a0j.mp o
  by_cases h0:t&&&M_sub=0
  . exact a0d h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Cq l z2 z1 zs 1 (B m).toFinset (j6 M_sub (B m)) z0 j;have s:(B m).Nodup:=V0 X m za
 have i:((B m).toFinset.filter (fun w=>f0 M_sub w=true)) =
   ((B m).filter (fun w=>f0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f0 M_sub w=true)).card =
   ((B m).filter (fun w=>f0 M_sub w)).length:=by
  rw [i,a00 (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (M4 zb f (le_refl 1))
def D0 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h8
 | [],_,len,pz,cut1,acc =>
   a0a (motive:=fun _=>List h8) []
    (let l:=acc.reverse
     a0a (motive:=fun _=>List h8) [] [⟨0,pz,l⟩]
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool) true (p4 m60 l) (beq len K))
       (beq (b7 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   a0z (motive:=fun _=>List h8) []
    (fun suf sufsTl _ =>
     let om :=
      a0a (motive:=fun _=>List h8)
       (a0a (motive:=fun _=>List h8) []
        (D0 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      a0a (motive:=fun _=>List h8) []
       (K8 (a0f pz w.c) fun pz' =>
        a0a (motive:=fun _=>List h8) []
         (K8 (lor cut1 w.s1) fun cut1' =>
          a0a (motive:=fun _=>List h8) []
           (D0 m60 e K req M ws sufsTl (a0b len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (a0b len) (K+1))
     om++incl)
    sufs
def l7 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List h8 :=
 D0 m60 f K req M e (D8 true e) 0 h 0 []
lemma Uu (l1 l2:List J):e9 (l1++l2)=e9 l1+e9 l2:=by
 induction l1 with
 | nil=>simp [e9]
 | cons w ws ih=>change w.c+e9 (ws++l2)=(w.c+e9 ws)+e9 l2;omega
lemma Vo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,o6,o5];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma T6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b7 d ws).testBit r=false:=by
 rw [k8];simp only [a2e];intro w hw;have h1:=Vo (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,a1u];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Cs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w) (h:b7 false ws=2^pairs.length - 1) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k8,a0w] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k8,a0w];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [T6 f r i,au];simp [hr]
lemma Cn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d5 M pairs lanes w) (f:∀ w ∈ ws,d5 M pairs lanes w)
  (e:b7 true (l1++l2)=2^pairs.length - 1) :
  lor (b7 true l1) (b7 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b7 true l1)|||(b7 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,x7,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k8,a0w] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b7 true ws).testBit r=true:=by
      rw [k8,a0w];exact ⟨w,i.subset hw,l⟩
     rw [k,a2v]
 . have j:pairs.length <= r:=by omega
   rw [T6 h r j,T6 f r j,au];simp [hr]
lemma Sv {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d5 M pairs lanes w) (n:∀ w ∈ q,d5 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j9 K lanes - e9 (p++q))&&&g3 lanes.length=g3 lanes.length) :
  (j9 K lanes - e9 p)&&&g3 lanes.length=g3 lanes.length:=by
 have t:=L6 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d5 M pairs lanes w:=fun w hw=>by
  rcases a1e.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=G5 m (by omega);have j:=G5 l (by simp at s;omega)
 have i:=k7 lanes.length (j9 K lanes) (e9 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k7 lanes.length (j9 K lanes) (e9 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x3 lanes.length _ i.1] at hg;rw [x3 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g4 p idx <= g4 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g4]
  | cons w ws ih=>simp only [a2d,g4];exact Nat.add_le_add_left ih _
 omega
lemma Co {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d5 M pairs lanes w) ->
   G9 M req (acc.reverse++l2)=true ->
   t0 (2^pairs.length - 1) (g3 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - e9 (acc.reverse++l2),acc.reverse++l2⟩:h8) ∈
    D0 (2^pairs.length - 1) (g3 lanes.length) K req M ws (D8 true ws)
     acc.length (j9 K lanes - e9 acc.reverse) (b7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold t0 at q;simp only [af,a06,a0h,a0e,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b7 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cs o hnc
  unfold D0
  have zh:(!acc.isEmpty&&beq (b7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d7,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d7,↓reduceIte];have zs:acc.length=K:=a0e.mp h2;simp [zs] at zr;exact zr
   . simp only [d7,↓reduceIte];simp [h1] at hnc;exact a0e.mpr hnc
  rw [zh]
  change (⟨0,j9 K lanes - e9 acc.reverse,acc.reverse⟩:h8) ∈
   a0a (motive:=fun _=>List h8) [] [⟨0,j9 K lanes - e9 acc.reverse,acc.reverse⟩]
    (a0a (motive:=fun _=>Bool)
     (a0a (motive:=fun _=>Bool) true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d5 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d5 M pairs lanes w:=o w (a3h _ (List.mem_cons_self));have j:∀ x ∈ ws,d5 M pairs lanes x:=fun x hx=>o x (a3h _ (a1x _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d5 M pairs lanes x:=fun x hx=>by
   rcases a1e.mp hx with ha | hl
   . exact h x ha
   . exact o x (a3h _ (t.subset hl))
  have i:=q;unfold t0 at i;simp only [af,a06,a0h,a0e,i2] at i
  have l:b7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cs zl hnc
  rw [Us true (w::ws)];unfold D0;simp only [a1e]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=a0w.mp zd;have f:=a08.mp z1 r zm;rw [a1c] at f;have zb:land r M=w.tt:=a0e.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [a04,a0u] at zj;rw [List.map_append,a1e] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((a2x.map J.tt hsub').subset za)
   have k:lor (b7 true acc.reverse) (b7 true ws)=2^pairs.length - 1 :=
    Cn hsub' h j l
   simp only [v,k,Nat.beq_refl,d7,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     a2x.append (a2x.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d5 M pairs lanes x:=fun x hx=>by
    rcases a1e.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (a0b acc.length) (K+1)=true:=by
    apply a0h.mpr;have hl:=i.1.1.1.2;simp only [a22,List.length_reverse,a0r] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e9 (w::acc).reverse=e9 acc.reverse+w.c:=by
    rw [a0t,Uu];change e9 acc.reverse+(w.c+0)=_;omega
   have ze:a0f (j9 K lanes - e9 acc.reverse) w.c =
     j9 K lanes - e9 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d5 M pairs lanes x:=fun x hx=>by
    rw [a0t,a1e,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d5 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j9 K lanes - e9 (w::acc).reverse)&&&g3 lanes.length =
     g3 lanes.length:=by
    apply Sv zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b7 true acc.reverse) w.s1=b7 true (w::acc).reverse:=by
    rw [a0t,x7];change (b7 true acc.reverse)|||w.s1=(b7 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b7 true (w::acc).reverse) (b7 true ws)=2^pairs.length - 1:=by
    apply Cn hsub' m j;rw [n];exact l
   simp only [s,d7,↓reduceIte,y7,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [a0t,a0s] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d5 M pairs lanes x:=by
    simpa [a0t,a0s] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Tp {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v0 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zn:(l7 m60 j f K req M k).all
   (fun s=>!i7 M target z m60 j K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have zv:=za;unfold v0 at za
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=r7 M target (a1j i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,a03,a0y M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d5 M pairs lanes w:=fun w hw=>M8 (zb w hw);apply Dw zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=a1f.mp hl;have i:l.Sublist k:=a3f.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e9 l,l⟩:h8) ∈ l7 m60 j f K req M k:=by
  unfold l7;rw [zf,q,r]
  have h1:=Co zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e9,b7] using h1
 have zd:∀ w ∈ l,d5 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m3 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m4 htr';rw [a00 zg,a02] at this;omega
 have zw:=L6 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=G5 zd (by omega)
 have x:=k7 lanes.length (j9 K lanes) (e9 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p0 (fun M'=>j6 M' A) lanes K 1 (f - e9 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=a0i.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,a03,a0y M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Dk (avM_fn:=fun M'=>j6 M' A) qc qb zk n K true 0
  (f - e9 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=a08.mp zn ⟨0,f - e9 l,l⟩ zc;change !i7 M target z m60 j K true 0 (f - e9 l) l=true at h2;rw [h1] at h2;exact a3g h2
theorem c0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Tp (M1 j) hL i
theorem e7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K :=
 T4 (c0 j hL i)
theorem q1 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,a8 p.1 (p.2 - 1))
  (i:(l7 m60 e h K [] M (i8 M target lanes X)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  a8 M K :=
 Dh (e7 j (fun p hp=>Ta (hL p hp)) i)
theorem Sa {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=i8 M target lanes A)
  (k:a4 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (j:([⟨0,a0f i (e9 f),f⟩]:List h8).all
   (fun s=>!i7 M target e m60 h K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact T8 k hL j
theorem F6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List J}
  (hI:j=i8 M target lanes A)
  (k:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K req M j).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 subst hI;exact c0 k hL i
theorem Th {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List J}
  (hI:j=i8 M target lanes A)
  (k:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K [] M j).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K:=by
 subst hI;exact e7 k hL i
noncomputable abbrev u6 (h target e m60 f k:ℕ) (s:h8):Bool :=
 !i7 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev v7 (h target e m60 f k:ℕ) (q:Bool×h8):Bool :=
 !i7 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (l7 M60 GD BI K req M (i8 M T L A)).all (u6 M T NG M60 GD K)
theorem Up {K m60 u:ℕ} {masks:List ℕ}
  (z1:a4 b3 h9 u m60 0 0 K []=true)
  (v:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (z0:(l7 m60 0 0 K [] b3 (i8 b3 h9 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Z b3 (B m) K (B m)) :
  a8 b3 K:=by
 have f:=M1 (A:=X) z1;have z:=f;unfold v0 at f
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=r7 b3 h9 (a1j i3)
 have o:∀ w ∈ i8 b3 h9 [] X,d5 b3 pairs [] w :=
  fun w hw=>M8 (j w hw)
 apply Dh;apply T4;apply Dw z a5;intro l hl zs hz hp;obtain ⟨i,p⟩:=a1f.mp hl;have r:l.Sublist (i8 b3 h9 [] X):=a3f.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e9 l,l⟩:h8) ∈
   l7 m60 0 0 K [] b3 (i8 b3 h9 [] X):=by
  unfold l7
  have h1:=Co (lanes:=[]) z2 (fun _ h=>by cases h)
   (i8 b3 h9 [] X) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g3,j9] using y)
  rw [t];simpa [e9,b7,g3,j9] using h1
 have h:=a08.mp z0 ⟨0,0 - e9 l,l⟩ n;obtain ⟨m,hm,he⟩:=a0w.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Sm v (every m hm) zs hz hp
abbrev aw:=[(22900899840,5),(53448278016,6),(57797726208,7),(40349356032,5),(22900985856,7)]
abbrev ax:=[(391906775,10),(392000960,10)]
abbrev ay:=B 2047
abbrev az:=B 4079
abbrev aF:=B 4087
abbrev aN:=B 3071
abbrev bc:=B 3583
abbrev bd:=B 4063
abbrev be:=B 4031
abbrev bf:=B 3839
abbrev bg:=B 4094
abbrev bh:=B 4093
abbrev bi:=B 4091
abbrev bj:=B 3967
abbrev bk:=B 2015
abbrev bl:=B 2039
abbrev bn:=B 3807
abbrev bo:=B 3999
abbrev bp:=B 3835
abbrev bq:=B 3935
abbrev br:=B 3823
abbrev bs:=B 3581
abbrev bt:=B 3055
abbrev bu:=B 3039
abbrev bv:=B 3063
abbrev bw:=B 3579
abbrev bx:=B 3070
abbrev bz:=B 3831
abbrev bL:=B 3069
abbrev bR:=B 2045
abbrev ca:=B 3837
abbrev cb:=B 4023
abbrev cc:=B 4015
abbrev cd:=B 2031
abbrev ce:=B 3959
abbrev cf:=B 3951
abbrev cg:=B 3838
abbrev ch:=B 3567
abbrev ci:=B 3551
abbrev cj:=B 2046
abbrev ck:=B 3582
abbrev cl:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cm:=0xffffffffffffffffffffffff
abbrev cn:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev co:=17452565520
abbrev cp:=34905131040
abbrev cq:=1090785345
abbrev cr:=67645734912
abbrev cs:=4363141380
abbrev ct:=1056964608
abbrev cu:=16515072
abbrev cv:=0x20820820820820820820820820820820820820820820820820820820820820820
abbrev cw:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cx:=0x7fffffffffffffff
abbrev cy:=0x7ffffffffffffffffffffffff
abbrev cz:=2181570690
abbrev da:=258048
abbrev db:=50478382063
abbrev dc:=59993193920
abbrev dd:=0xfffffffffffffff
abbrev de:=903306613
abbrev df:=0x7ffffffffffffffffffffff
abbrev dg:=0xffffffffffffffff
abbrev dh:=8726282760
abbrev di:=392000983
abbrev dj:=59993193975
abbrev dk:=31625172829
abbrev dl:=59992968640
abbrev dm:=0x820820
abbrev dn:=0x20820820820820820820820820820820
abbrev dp:=0x820820820820820
abbrev dq:=45099969349
abbrev dr:=0x20820820820820820820820820
abbrev ds:=53448278016
abbrev dt:=0x820820820
abbrev du:=0x7ffffffff
abbrev dv:=5378412714
abbrev dw:=345248800
abbrev dx:=558057813
abbrev dy:=937168375
abbrev dz:=54279235904
abbrev ea:=49085153325
abbrev eb:=0x20820820820820820820820820820820820820820
abbrev ec:=37590141155
abbrev ed:=37590141120
abbrev ee:=0x820820820820820820
abbrev ef:=392000960
abbrev eg:=5713958016
abbrev eh:=0x20820820
abbrev ei:=62174527545
abbrev ej:=55629843648
abbrev ek:=14176747533
abbrev el:=903303221
abbrev em:=59992968695
abbrev en:=57811619840
abbrev eo:=20719862976
abbrev ep:=0x20820820820820820820820
abbrev er:=40358903845
abbrev es:=0x20820820820820820
abbrev et:=511182750
abbrev eu:=0x20820820820820820820820820820
abbrev ev:=40349204517
abbrev ew:=35442130977
abbrev ex:=766955565
abbrev ey:=5713958058
abbrev ez:=0x820820820820820820820820820
abbrev fa:=520222687
abbrev fb:=336860290
abbrev fc:=903089525
abbrev fd:=835129393
abbrev fe:=63005518677
abbrev ff:=44034162729
abbrev fg:=40349356069
abbrev fh:=37590138915
abbrev fj:=0x7fffffffffffff
abbrev fk:=0x20820820820
abbrev fl:=357912576
abbrev fm:=255591375
abbrev fo:=57811619893
abbrev fp:=56908537205
abbrev fq:=54279235925
abbrev fr:=42540628416
abbrev fs:=22900901184
abbrev ft:=20719861779
abbrev fu:=11811160779
abbrev fv:=0xfffffffff
abbrev fw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fx:=83906880
abbrev fy:=55140693
abbrev fz:=886046772
abbrev ga:=834928689
abbrev gb:=620757029
abbrev gc:=5713958050
abbrev gf:=357913920
abbrev gg:=357827904
abbrev gh:=55834574900
abbrev gi:=52613349425
abbrev gj:=40812153216
abbrev gk:=886046720
abbrev gl:=851971200
abbrev gm:=486659933
abbrev gn:=391906752
abbrev gp:=374867350
abbrev gq:=374867328
abbrev gr:=54279014720
abbrev gu:=52357496832
abbrev gv:=39728447525
abbrev gw:=25920914261
abbrev gx:=22900987200
abbrev gy:=22900985856
abbrev gz:=637536678
abbrev ia:=0x20820820820820
abbrev ib:=5704258568
abbrev ic:=0x4c04815425035845c53463073c838940a44b6586da7de860
abbrev ie:=352408896
abbrev ig:=119304640
abbrev ii:=58902187392
abbrev ij:=57811406144
abbrev ik:=5592384
abbrev il:=55848209664
abbrev im:=44722028585
abbrev io:=25082032151
abbrev ip:=22900899840
abbrev iq:=0x81e51220608069838c
abbrev ir:=5713953920
abbrev it:=0xfffff
abbrev iu:=920128896
abbrev iv:=234881934
abbrev iw:=119275968
abbrev ix:=0x820820820820
abbrev iy:=60823699473
abbrev iz:=54774205683
abbrev ja:=48330362925
abbrev jb:=46182173419
abbrev jc:=43639635973
abbrev jd:=40359055360
abbrev je:=39728599077
abbrev jf:=1056444350
abbrev jg:=0x209249249249249249218628a2
abbrev jh:=886050100
abbrev ji:=872418612
abbrev jj:=620908581
abbrev jk:=613416996
abbrev jl:=318846144
abbrev jm:=0x20820
abbrev jn:=58902187446
abbrev jo:=57797512565
abbrev jp:=56706990132
abbrev jq:=5445517352
abbrev jr:=1350828072
abbrev js:=13048945
abbrev jt:=0xffffffff
abbrev ju:=0x820820820820820820820820
abbrev jv:=0x78319b02160f3154898c52dd2d12d749818c7c21da06064e3544c84d91cd88429c290296
abbrev jw:=905973174
abbrev jx:=822083633
abbrev jy:=647498112
abbrev jz:=357826560
abbrev ka:=2884299
abbrev kb:=221511693
abbrev kc:=0x61969c2551932161d22942d72611df2a219e2202e318720a0cf00d09004c10e151
abbrev kd:=0x40470a34164749430200e60819a7a05d244014c7462d88de5d544314f7492db8e1
abbrev ke:=3994575
abbrev kf:=3670926
abbrev kg:=0x29a28a28a289659659e58a58e58e8a28a28a289659659a69a69a69a28a38e38e4
abbrev kh:=7633662400
abbrev kk:=7516221888
abbrev kl:=0x1041041000000000041040000040040041001000001000000000040040000000
abbrev km:=0x1040040040000040000001041041001001040000000041041041000001001001
abbrev kn:=0x1001000041000000000000000001001000000000000040000001001000000000
abbrev ko:=0x1001000000040000000001001001040041001001000040040000000000041000
abbrev kp:=0x1000041041001040001000000001001040040041041041000000000001000000
abbrev kq:=0x1000041000040001041001000000001040001001041001001000000000000000
abbrev kr:=690143237
abbrev ks:=591923541
abbrev kt:=55616474355
abbrev ku:=52097662976
abbrev kv:=48330365805
abbrev kx:=477102108
abbrev ky:=41886316992
abbrev kz:=391999511
abbrev la:=374865942
abbrev lc:=36516137088
abbrev ld:=345244834
abbrev lf:=13958696973
abbrev lg:=0x820820820820820820820
abbrev lh:=0x41001041040001040001040041001000041040000040001041041001040041
abbrev li:=0x41001000040000000000001000040041041041000000040000000000040000
abbrev lj:=0x40000001001001001000000000040040040040040001041041040040001041
abbrev lk:=0x40000001001000040000000000040000040000000001041041000000000001
abbrev ll:=0x1041041001040040040000001040001001000001000000040040000000000
abbrev lm:=0x20820820820820820820
abbrev ln:=0x40040000041000000041000001001000000040000000000040000000040
abbrev lp:=654473703
abbrev lq:=630607909
abbrev lr:=5713956864
abbrev lu:=6125015
abbrev lv:=1864128
abbrev lw:=85217280
abbrev lx:=76812328
abbrev ly:=58888031616
abbrev lz:=57996217782
abbrev ma:=57797509173
abbrev mb:=56922427445
abbrev md:=56706993460
abbrev me:=52626197568
abbrev mf:=49404185518
abbrev mg:=47256177452
abbrev mh:=47256174636
abbrev mi:=44722028544
abbrev mj:=44034165353
abbrev ml:=41886317031
abbrev mm:=40349356032
abbrev mo:=31138633565
abbrev mq:=23622321558
abbrev mr:=13634868
abbrev ms:=0x823923924924921862
abbrev mt:=0x2dd2e308021869e80638c51210229a72088840e59425b2611d91df
abbrev mu:=5768598
abbrev mv:=971243577
abbrev mw:=903306560
abbrev mx:=869010675
abbrev my:=869007411
abbrev mz:=851968000
abbrev nd:=630607872
abbrev nf:=494262109
abbrev ng:=385971671
abbrev nh:=336594058
abbrev ni:=289738752
abbrev nj:=187171653
abbrev nl:=174588692
abbrev nm:=119304199
abbrev nn:=9320640
abbrev np:=61083746360
abbrev nq:=57811402752
abbrev nr:=55848209716
abbrev nt:=52097662997
abbrev nv:=51539822933
abbrev nx:=42530245095
abbrev ny:=41876093415
abbrev nz:=38654708004
abbrev oa:=37580966115
abbrev ob:=37095106880
abbrev oc:=36507748417
abbrev od:=3461133
abbrev oe:=25082033600
abbrev og:=16106189775
abbrev oh:=14176800781
abbrev oi:=0x3ffff
abbrev oj:=920125494
abbrev ol:=886050048
abbrev oo:=835129344
abbrev oq:=749731884
abbrev os:=68419722
abbrev ot:=647498150
abbrev ou:=511182720
abbrev ov:=503318430
abbrev ow:=477103900
abbrev ox:=369100160
abbrev oy:=14683704
abbrev oz:=12848241
abbrev o0:=0x4d66443501ca05c7e25d474244e2c815a8e06006c3
abbrev o2:=0x49c59855b51a4d95dd30a4063c938834744b0047a2
abbrev o7:=0x3fffffffffffff
abbrev pa:=0x279e79e7a28a28a28a249249249259668638e4924
abbrev pb:=9666035721
abbrev pc:=5713956896
abbrev pd:=5445521536
abbrev pe:=5368714272
abbrev pf:=2359881
abbrev pg:=1082392738
abbrev ph:=0x1041000040001040001041041040040000000000
abbrev pk:=0x1040000041041041041000000001041001041041
abbrev pl:=0x1040000041040041001000000001001000041000
abbrev pm:=0x1001041000040001040000040000000000040041
abbrev pn:=0x1001040001041040040001040001040001000000
abbrev po:=0x41041041001041040041000040001001001041
abbrev pp:=0x40041000040000040000000040000000000001
abbrev pt:=0x1000001001041000040000000000000001040
abbrev pu:=87360
abbrev pv:=57811402805
abbrev pw:=56922430837
abbrev px:=56720621568
abbrev py:=55834578228
abbrev qa:=55629843699
abbrev qb:=52626197617
abbrev qc:=51266718703
abbrev qd:=47256354860
abbrev qe:=44023414825
abbrev qf:=41886314535
abbrev qg:=40349206848
abbrev qh:=35433615393
abbrev qi:=35433482337
abbrev qj:=22900987221
abbrev qk:=20719940800
abbrev ql:=15179385
abbrev qm:=14159286
abbrev qn:=13958643725
abbrev qo:=13634816
abbrev qp:=13086228492
abbrev qq:=13048896
abbrev qr:=0x86355724b0c56dd3d1
abbrev qs:=0x8630c53d16dd24b557
abbrev qt:=0x8259a69a69e79e79e78e39249618618a28a3
abbrev qu:=0x820820820820820820820820820820820820
abbrev qv:=0x3533123d545739441635f31e3e14633a0422
abbrev qw:=0x14375b8e144f5d52c9
abbrev qx:=869219520
abbrev qy:=766955520
abbrev qz:=749912108
abbrev ra:=698781737
abbrev rb:=558055445
abbrev rc:=494260224
abbrev rd:=494143296
abbrev re:=408944664
abbrev rf:=391906775
abbrev rg:=345247776
abbrev rh:=336860288
abbrev ri:=318846163
abbrev rj:=221564928
abbrev rk:=0x41041040000000000001001001040000000
abbrev rl:=0x259a69a69e79e79e78e39249618618a28a3
abbrev rm:=0x20820820820820820820820820820820820
abbrev rn:=0x1040001001040000001000041000000000
abbrev ro:=3271557312
abbrev rp:=1022361600
abbrev rq:=0x229668e59659659659659659628a2962
abbrev rr:=0x1040041000000000000001040000040
abbrev rt:=0x1000000000001001000040040001000
abbrev ru:=8785953
abbrev rv:=55140672
abbrev rx:=15732540
abbrev ry:=10747945
abbrev rz:=10385895
abbrev sc:=10119590
abbrev sd:=0x8269a59249249249249249218618a2
abbrev se:=0x820820820820820820820820820820
abbrev sf:=0x45d3db35981e51220608039868c41c
abbrev sg:=0x3db45d08039881e68c51220635941c
abbrev sh:=0x25b1d929c21819a2dd51281e38c080
abbrev si:=0x41041000000000000001000000040
abbrev sj:=0x40001041041040040000000000000
abbrev sk:=0x40000000001040041040000000000
abbrev sl:=0x269a59249249249249249218618a2
abbrev sn:=954204216
abbrev so:=920128950
abbrev sp:=886259764
abbrev sq:=851968050
abbrev sr:=834928640
abbrev ss:=620910949
abbrev su:=528222144
abbrev sv:=469763868
abbrev sw:=385971648
abbrev sx:=340788480
abbrev sy:=335549578
abbrev s2:=323749056
abbrev s3:=289669137
abbrev s4:=221512512
abbrev s5:=218103821
abbrev s6:=200753
abbrev s7:=151589
abbrev s8:=119275527
abbrev s9:=100688256
abbrev ta:=0x1041001000001040000001000000
abbrev tb:=0x1041000040000001041000000000
abbrev tc:=0x1001041041001000040000001001
abbrev td:=0x1000041041000000000000000040
abbrev te:=0x1000041000041001000001040040
abbrev tf:=0x1000040000041001000001000040
abbrev tg:=61218229881
abbrev th:=59978550720
abbrev ti:=57797726261
abbrev tj:=57797726208
abbrev tk:=57797512512
abbrev tm:=56908537152
abbrev tn:=55834791220
abbrev tp:=55629840435
abbrev tq:=54760836339
abbrev tr:=54525955250
abbrev ts:=54279014741
abbrev tu:=53448278065
abbrev tv:=53435633713
abbrev tw:=53435433009
abbrev tx:=52613553265
abbrev ty:=52613352561
abbrev tz:=49085337600
abbrev ua:=49073356845
abbrev ub:=47244640300
abbrev uc:=42951953221
abbrev ud:=42540468711
abbrev ue:=42540468672
abbrev uf:=40812153254
abbrev ug:=40359055397
abbrev uh:=40358906176
abbrev ui:=40349206885
abbrev uj:=39738298405
abbrev uk:=39738146853
abbrev ul:=35987128353
abbrev um:=34913533957
abbrev uo:=34913386501
abbrev uq:=31625054045
abbrev ur:=26843545625
abbrev ut:=25081939392
abbrev uu:=23991420310
abbrev uv:=22900901205
abbrev uw:=20719862995
abbrev ux:=18253612113
abbrev uy:=15032386446
abbrev uz:=11814044363
abbrev va:=11811160768
abbrev vb:=0x9a69a59659659659659628e38e3
abbrev vc:=0x41040001000000040000000000
abbrev vd:=0x40040001040000040001000041
abbrev ve:=0x40001041041000000000041040
abbrev vf:=0x40001040000041041040040001
abbrev vg:=0x40000040000000000040001000
abbrev vh:=0x40000000040040001040000001
abbrev vi:=0x239a69a69a69a69a49218628a2
abbrev vj:=9850917
abbrev vk:=9177315
abbrev vl:=7340060
abbrev vm:=4981971
abbrev vn:=0x1040040001041001040000000
abbrev vo:=0x1040000000041000000000001
abbrev vp:=0x1001001000041000000040041
abbrev vq:=0x1000000001001040000000000
abbrev vr:=0x1000000000000000000000000
abbrev vs:=7516221447
abbrev vt:=5713953954
abbrev vu:=5704254464
abbrev vv:=5445521408
abbrev vw:=5445517344
abbrev vx:=5378412584
abbrev vy:=3271557123
abbrev vz:=14114165
abbrev wc:=13045809
abbrev wd:=11714604
abbrev we:=10915881
abbrev wf:=1022361660
abbrev wg:=0x9659a69a69a38e3924861862
abbrev wh:=0x8e38e38e38e3861861861861
abbrev wi:=0x218e18a3
abbrev wj:=0x41041041040001000001000
abbrev wk:=0x41041001001000040040040
abbrev wl:=0x41040000001000001000000
abbrev wm:=0x41001041000041040001040
abbrev wn:=0x40001040001040000000000
abbrev wo:=0x40000040000000000000000
abbrev wp:=0x249249249249249218628a2
abbrev wq:=0x219249249249259658618a2
abbrev wr:=0x218649249248618a28a28a2
abbrev wt:=0x208649249248618a28a28a2
abbrev wu:=0x1040001041040040000001
abbrev wv:=0x1040000040041041041000
abbrev ww:=0x1000041000041000000000
abbrev wx:=889412981
abbrev wy:=889195893
abbrev wz:=872415284
abbrev xd:=869216307
abbrev xe:=838864050
abbrev xf:=664697280
abbrev xg:=630456357
abbrev xh:=557844821
abbrev xi:=553795589
abbrev xj:=494141469
abbrev xk:=469762076
abbrev xl:=436209306
abbrev xm:=391999488
abbrev xn:=369100182
abbrev xo:=345244704
abbrev xp:=323749075
abbrev xq:=306708498
abbrev xr:=301991058
abbrev xt:=234881038
abbrev xu:=184673109
abbrev xv:=0x9249249249658618a28a2
abbrev xw:=0x8249249259659618628a2
abbrev xx:=9177280
abbrev xy:=5506368
abbrev xz:=145635
abbrev ya:=108186
abbrev yc:=0x41000041041040000041
abbrev yd:=0x40000040001040000000
abbrev ye:=0x249249249249659618a2
abbrev yf:=0x209238e4924924924862
abbrev yg:=0x1040040041040001001
abbrev yh:=(ed,6)
abbrev yi:=(ik,6)
abbrev yj:=(gn,8)
abbrev yk:=(gk,5)
abbrev yl:=(kb,6)
abbrev ym:=(jy,6)
abbrev yn:=(ie,6)
abbrev yo:=(gi,5)
abbrev yp:=(gf,8)
abbrev yq:=(mr,6)
abbrev yr:=(la,6)
abbrev yu:=(jk,5)
abbrev yv:=(iw,6)
abbrev yw:=(iu,8)
abbrev yx:=(gb,5)
abbrev yy:=(ga,6)
abbrev yz:=(ds,6)
abbrev yY:=(ef,10)
abbrev yZ:=(lv,6)
abbrev zd:=(jx,5)
abbrev ze:=(jl,6)
abbrev zf:=(jh,8)
abbrev zg:=(jd,8)
abbrev zh:=(im,7)
abbrev zi:=(fl,6)
abbrev zj:=(3185,5)
lemma f5:X.all (fun x=>(Nat.land x b3==x)&&(x != 0)&&(x != b3))=true:=by decide +kernel
lemma f8:X.Nodup:=by decide +kernel
abbrev Rr:List (ℕ×ℕ):=[]
abbrev Rs:=[(vy,5)]
abbrev Rt:List (ℕ×ℕ):=[]
abbrev Qg:List (ℕ×ℕ):=[]
abbrev Qh:=[(ev,7),(je,7),yx,(s7,5),(qh,4)]
abbrev Qi:=[(117469632,8),(117469191,8),(jj,8),(gz,7),(xz,7)]
abbrev Qj:=[(30064772892,8),(104025,8),(26843547225,8),(oh,9),(lf,7),(22548665664,7),(mo,11)]
abbrev Qk:=[(gm,11)]
abbrev Ql:=[(nz,5),(ul,5)]
abbrev Qm:=[(py,8),(tw,8),(ui,8),(nz,5),(qi,5)]
abbrev Qn:=[(uq,11)]
abbrev Qo:List (ℕ×ℕ):=[]
abbrev Qp:List (ℕ×ℕ):=[]
abbrev Qq:=[(sn,6)]
abbrev Qr:=[(py,8),(ty,8),(je,7),yo,(nz,5),(gv,5),(qi,5),(tm,7),(gh,5)]
abbrev Qs:=[(gm,11)]
abbrev Qt:=[(jp,7),(ev,7),zd,(gh,5),yo,yx]
abbrev Qu:=[(s7,5),yx]
abbrev Qv:=[(jj,6)]
abbrev Qw:=[zd,(s6,5),yo,(qh,4)]
abbrev Qx:=[(je,7),(s6,5),(3380,5),zj,(gh,5),yo,(s7,5),(gv,5),(tn,7),(tx,7),(py,8)]
abbrev Qy:=[(je,7),(s6,5),(3380,5),zj,(gh,5),yo,(s7,5),(gv,5),(tn,7),(tx,7)]
abbrev Ex:List (ℕ×ℕ):=[]
abbrev Ey:=[(vk,6),(oa,6),(fh,6),yh]
abbrev Ez:=[(sw,9),(ri,9),(112347,9),(gm,10),(251720655,10),(jl,7),(79059,7),(318844928,5),(117469184,5),(pu,5),(104000,5),(102425,5),(77843,5),(29120,5),(45760,5),(45067,5),(ov,8)]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Fb:=[(gg,6),(s4,4)]
abbrev Fc:=[(30534534940,9),(oh,9),(mo,10),(gm,10),(30534533148,7),(ek,7),(30064771100,5),(s5,5),(1625,5),(ur,5)]
abbrev Fd:List (ℕ×ℕ):=[]
abbrev Fe:List (ℕ×ℕ):=[]
abbrev Ff:List (ℕ×ℕ):=[]
abbrev Fg:=[ze,(eo,6)]
abbrev Lc:=[(ji,7),zj,yq,(834931825,7),(qo,4),(ol,6)]
abbrev Ld:=[(ji,7),(fz,7),yu,yx,yk,zj,zd,yq,(oz,6),(qo,4),(sr,4)]
abbrev Fh:=[(ds,7),(ip,5),yk]
abbrev Fi:=[(ma,9),(fz,7),(er,8),yk,(ew,5),yz,yy]
abbrev Fj:=[(fl,7)]
abbrev Fk:=[(fl,7),(xm,8),yj,(fx,5),(lw,5),(s9,5),(ox,5),(jz,5),ze,(ni,5),yn,(ig,9)]
abbrev Fl:=[(fl,7),(xm,8),yj,(fx,5),(lw,5),(s9,5),(ox,5),(jz,5),ze,(ni,5),yn,(sw,9)]
abbrev Fm:=[(fl,7),yj,(fx,5),(lw,5),(s9,5),(ox,5),(jz,5),ze,(ni,5),yn]
abbrev Fn:=[(201327372,5),(re,5)]
abbrev Fo:=[(iv,7),(ow,8),yr,(gq,7)]
abbrev Hf:List (ℕ×ℕ):=[]
abbrev Hg:=[(vk,7),(fh,7),(lc,5)]
abbrev Le:=[(iv,7),(xn,7),(ow,8),(xr,5),(xq,5),(re,5),(ox,5),yr,(sv,6),(ou,7),(xl,6),(gp,9)]
abbrev Lf:=[(iv,7),(xn,7),(ow,8),(xr,5),(xq,5),(re,5),(ox,5),yr,(sv,6),(ou,7),(xl,6)]
abbrev Fp:=ax
abbrev Fq:=[(js,9)]
abbrev Fr:=[(gq,7),(kx,6),yr,(sv,6),(sx,5),(xt,5),(iv,7),(7866270,9)]
abbrev Fs:=[(ng,10),yY]
abbrev Ft:=ax
abbrev Fu:=[(nm,9),(ig,9)]
abbrev Fv:=[(ig,9)]
abbrev Fw:=[(ri,9)]
abbrev Fx:=[(nm,9)]
abbrev Fy:=[yz,yy,(ff,7)]
abbrev Fz:=[zh,(ds,7),(re,5)]
abbrev Ga:=[(sn,6),zh,(ur,5),(ry,5)]
abbrev He:=[zd,(sr,4)]
abbrev Li:=[yz,zh,yo,(np,7),(mv,8)]
abbrev Lj:=[yz,(sn,6),yy,zh,(61218226233,7)]
abbrev Gb:=[(iv,7),(iw,7),(kf,7)]
abbrev Gc:=[(pf,5)]
abbrev Gd:=[(iv,8)]
abbrev Ge:=[(kf,8)]
abbrev Gf:=[(kf,7),yl,(s8,6),yv,(iv,7),(xt,5)]
abbrev Gg:=[(gp,8),yp,yj,(ng,9),(kz,9),(s8,6),(mu,6),yr,(vm,6),yi,yn,yZ,ze,(gg,6),yv,(gq,6),(lu,10)]
abbrev Gh:=[(gp,8),yp,yj,(ng,9),(kz,9),(s8,6),(mu,6),yr,(vm,6),yi,yn,yZ,ze,(gg,6),yv,(gq,6),yY]
abbrev Gi:=[(gp,8),yp,yj,(ng,9),(kz,9),(mu,6),yr,(vm,6),yi,yn,yZ,ze,(gg,6),yv,(gq,6)]
abbrev Gj:=[yj,(ou,7),(rd,7)]
abbrev Gk:=[(pu,5)]
abbrev Gl:=[(ik,7),(vm,6),(mu,6),(95703,7)]
abbrev Gm:=[yw,yj,(nq,8),(th,9),(ej,9),yk,(jz,5),(18543280128,5),(ip,5),ym,yv,(gl,6),(eo,6),(ej,10)]
abbrev Gn:=[yw,yj,(nq,8),(th,9),(ej,9),yk,(jz,5),(ip,5),ym,yv,(gl,6),(eo,6)]
abbrev Go:=[(gl,7),(eo,7),(me,6),yh,yz]
abbrev Gp:=[(ej,10)]
abbrev Gq:=[(il,7),(gj,7),(gq,7),(ly,8),yw,(lc,5)]
abbrev Gr:=[(ii,10)]
abbrev Gs:=[(gl,8)]
abbrev Gt:=[(ev,6)]
abbrev Gu:List (ℕ×ℕ):=[]
abbrev Gv:=[(mh,6),yl,(oq,6),(ev,6),(ek,6),(ff,6),(er,7),zh,(qp,4),(gv,4),(ub,4),(pb,4),(mi,4),(ua,7),(er,8)]
abbrev Gw:=[yl,(ek,6),(er,7),(ff,7)]
abbrev Gx:List (ℕ×ℕ):=[]
abbrev Gy:=[(gv,4)]
abbrev Gz:=[(xg,6),(uk,5)]
abbrev Ha:=[yl,(oq,6),(ff,6),(er,8)]
abbrev Lk:=[(mh,6),yl,(oq,6),(ev,6),(ek,6),(ff,6),(er,7),zh,(qp,4),(gv,4),(ub,4),(pb,4),(mi,4),(ua,7),(ek,7)]
abbrev Ll:=[(mh,6),yl,(oq,6),(ev,6),(ek,6),(ff,6),zh,(qp,4),(gv,4),(mi,4)]
abbrev Hb:=[(ec,8),(ka,6),(fu,6),(ff,6),(mj,7),(pb,4),(uz,7)]
abbrev Hc:=[(qg,4)]
abbrev Hd:=[(gl,7),(ij,9),(ii,9),yk,(ol,6),(il,6),yz,ym,(ly,7),(uh,5)]
abbrev Hh:=[(oz,8),(gp,9),(jw,9),yw]
abbrev Hi:=[(ga,8),(gp,9),(iu,9),(jw,8)]
abbrev Hj:=[(oa,7),(qi,5),(ew,5),yh]
abbrev Hk:=[(22548579648,5),(ip,5)]
abbrev Hl:=[(fs,8)]
abbrev Hm:=[(gp,9),(jw,9),(qm,9),(mx,10),(ga,7),zf,(gg,7)]
abbrev Hn:=[(gg,8),(oj,9),(mx,10),(13372659,8)]
abbrev Ho:=[(gp,8),zf,(851971250,8),yw,(qm,8),(jw,8),(oj,8),(ot,8),(mu,6),yq,(ji,6),yr,(sq,6),ym,(gl,6),(gz,6)]
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Hq:=[(my,9),(rf,10),(so,10),(fc,10),(gg,7),(ga,7),(jw,8),yw,(13372659,8),(qo,5),(mz,5),zj,(12848192,5),zd,(s2,6),(gl,6)]
abbrev Hr:=[(md,9),(fc,10),(pv,10),(lz,10),(qa,11),(ud,11),(dl,11),(jp,7),(my,8),(ot,8),(ij,9),(kt,9),(ew,5),yx,yo,(mz,5),(gh,5),yu,ym,(sq,6),(xe,6),yq,(tr,7),(jn,12)]
abbrev Hs:=[(md,9),(fc,10),(pv,10),(lz,10),(qa,11),(ud,11),(dl,11),(jp,7),(my,8),(ot,8),(ij,9),(kt,9),(ew,5),yx,yo,(mz,5),(gh,5),yu,ym,(sq,6),(xe,6),yq,(tr,7)]
abbrev Ht:=[(nd,6)]
abbrev Hu:=[(js,8),(5244180,5),yi,(vj,6)]
abbrev Hv:List (ℕ×ℕ):=[]
abbrev Hw:=[(nd,6),(rj,5)]
abbrev Hx:=[zg,(qy,7),(rj,5)]
abbrev Hy:=[(ig,8),zg,(xf,9),(42540625920,9),(1597824,5),(lc,5),(51118272,5),(gj,6),ym,yZ,yv,(nd,6),(nn,6),yh,(ig,9)]
abbrev Hz:=[(ig,8),zg,(xf,9),(1597824,5),(lc,5),(51118272,5),(gj,6),ym,yZ,yv,(nd,6),(nn,6),yh]
abbrev Ia:=[(uj,8),(14110773,7),(55848206388,5),(wc,5)]
abbrev Ib:=[(uj,8),(nr,8),(qb,8),(js,8),(mb,9),(vz,9),(5244180,5),(5326080,5),(il,6),(me,6),(vj,6),yq,(qq,6),yi]
abbrev Ic:=[(nd,6),(vj,6),(xg,6)]
abbrev Id:=[zg,yk,zi,(oo,6)]
abbrev Ie:=[(fd,8),(lq,8),zg,(tu,8),(er,8),(en,9),(mb,9),(s3,5),(gu,5),zi,(fz,6),(fd,9)]
abbrev If:=[(fz,7),(sp,8),yu,yk,(s7,5),yx,(ru,5),(s6,5),zd,(oo,6),yy,(wz,5),(fd,9)]
abbrev Ig:=[(fz,7),yu,yk,(ru,5),(fd,8),(lq,8)]
abbrev Ih:=[(fz,7),(sp,8),yu,(s7,5),yx,(ru,5),(s6,5),zd,(oo,6),yy,(wz,5)]
abbrev Ii:=[(fd,8),(lq,8),zg,(tu,8),(er,8),(en,9),(mb,9),(s3,5),(gu,5),zi,(fz,6),(el,10)]
abbrev Ij:=[(fd,8),(lq,8),zg,(er,8),(mb,9),(s3,5),zi,(fz,6)]
abbrev Ik:=[(xp,9),(fr,11),(pw,11),(fo,11)]
abbrev Il:=[(ny,10),(og,10)]
abbrev Im:=[(ed,7),(kk,7),(lv,7),(nn,7),(gj,7)]
abbrev In:=[(ky,10),(mf,9),(og,9),(ka,6),(mj,7),(mg,7),(jb,9),(ke,9)]
abbrev Io:=[(ny,10),(ke,10)]
abbrev Ip:=[(ke,10),(uf,8),(9320675,8),(ja,9),(qf,9),yh,(nn,6),(mj,7),(vj,6)]
abbrev Iq:=[(ml,11)]
abbrev Ir:=[(il,7),(me,7),(tk,7),(qg,4),(ol,6)]
abbrev Is:=[(ja,10)]
abbrev It:=[(kv,11)]
abbrev Iu:=[(lf,7),(od,7),(mj,7),(mg,7)]
abbrev Iv:=[(lf,7),(od,7),(jb,9),(mf,9),(kv,10),(ry,5),(qd,7)]
abbrev Iw:=[(ml,11)]
abbrev Ix:=[(9320675,8),(ja,9),(nn,6),(fu,7),(45067,5),(fh,7)]
abbrev Iy:=[(mf,10)]
abbrev Iz:=[(ky,10)]
abbrev Ja:=[(rz,9),(mh,6),(11451115,9),(qf,9),(ja,9),yh,(gj,6),(xz,6),(je,6),(kk,6),(we,6),(lf,6),(45771,6),yZ,(1863687,6),(od,6),(kf,6),(uf,8),(wd,5),(uy,6),(jb,9)]
abbrev Jb:=[(xp,9),yY,(ke,10),(iz,10),(1022365500,10),(fr,11),(pw,11),(fo,11),(qc,12)]
abbrev Jc:=[(ft,8),(nr,9),(tq,9),(ej,10)]
abbrev Jd:=[(9318435,7),(my,8),(mz,5),(818085888,5),(ru,5),yy]
abbrev Je:=[(fs,7)]
abbrev Jf:=[(mq,8),(40802191782,8),(gx,9),(io,10),(uv,8),(kh,8)]
abbrev Jg:=[(fg,9)]
abbrev Jh:=[(uw,9),(kh,9),(lz,10),(io,10),(nx,10),(mq,7)]
abbrev Ji:=[(em,13)]
abbrev Jj:=[(ro,5),yh]
abbrev Jk:=[(kh,8),(ue,9),(ro,5),(5452615680,5),yh,(kk,6)]
abbrev Jl:=[(fg,8)]
abbrev Jm:=[(20401095891,8),(fr,11),(fh,7),(gy,7),(ug,9),(jo,9),yo,(ew,5),(ux,5),(20401094675,5)]
abbrev Jn:=[(rx,8),(13847860,7),(14913080,7),(wd,5)]
abbrev Jo:=aw
abbrev Jp:=aw
abbrev Jq:=[(ip,5),yz,(tj,7),(mm,5)]
abbrev Jr:=[(oe,10),(eo,7),(ii,9),(ej,9),(42530404800,9),(en,9),(ij,9),yh,(il,6),(tm,7),(ly,7)]
abbrev Js:=[(ig,9),(ii,10)]
abbrev Jt:=[(ej,10),yY]
abbrev Ju:=[(212211,9),(rz,9),(lu,9),yi,yZ,(1863687,6),(sc,7)]
abbrev Jv:=[(937393600,11)]
abbrev Jw:=[(dl,11)]
abbrev Jx:=[(sw,9)]
abbrev Jy:=[yY]
abbrev Jz:=[(oe,10)]
abbrev Ka:=[(ig,9)]
abbrev Kb:=[yY]
abbrev Kc:=[(gx,8),yp,yw,yj,(ij,9),(gj,6),yh,yz,(kk,6),(7633633728,6),(nn,6),(qq,6),zi,ym,(s2,6),(mm,5),(7633661952,5),(886259712,5)]
abbrev Kd:=[(57982062006,9),(tq,9),(uw,9),(24696157655,10),(nx,10),(dc,12),(fs,7),(fg,8),(kh,8),(58902183990,9),(en,9),(qf,9),(42540466215,9),(tp,9),(io,9),(nz,5),(ux,5),(vy,5),(ul,5),(6442475904,5),(ro,5),(ip,5),(il,6),(gj,6),(fh,6),(23991418902,6),(vs,6)]
abbrev Ke:=[(mq,8)]
abbrev Kf:=[(gx,9)]
abbrev Kg:=[(uu,9),(qj,10),(io,10),(dc,12),(qc,12),(db,12),(fs,7),(kh,8),(mg,8),(dj,14)]
abbrev Kh:=[(js,9),(fd,9)]
abbrev Ki:=[(886263092,10)]
abbrev Kj:=[(gf,9)]
abbrev Kk:=[(gf,9)]
abbrev Kl:=[(jh,9)]
abbrev Km:=[(ji,7)]
abbrev Kn:=[(qz,7),(ra,7),(jj,6),yu,(ru,5)]
abbrev Ko:=[(od,6),(qz,7),(ra,7),(83906565,5)]
abbrev Kp:=[(od,6),yl,(qz,7),(ra,7),(qy,7),(lq,8)]
abbrev Lg:=[yl,(qz,7),(ra,7),(lw,5)]
abbrev Lh:=[(oq,6),(we,6),(od,6),yl,(rj,5)]
abbrev Kq:=[yk]
abbrev Kr:=[zf,(872631604,8),(357913941,9),(el,9),(613564452,6),(613419300,6),(jj,6),(220533,7),(wx,10)]
abbrev Ks:=[yp,zf,(el,9),(sx,5),(lw,5),yu,yn,(ji,6)]
abbrev Kt:=[(mw,10),(el,10)]
abbrev Ku:=[(el,10),(fc,10)]
abbrev Kv:=[(js,9)]
abbrev Kw:=[(fd,9)]
abbrev Kx:=[(ie,7),(el,9),(fx,5),(83906565,5),(oo,6),yi]
abbrev Ky:=[yp,zf,(mw,9),(fc,9),(el,9),(gg,6),yi,(qq,6),(oz,6),zi,yy,yn,(ol,6),yq,(fz,6),(ji,6),(wc,5),(5591061,4),(13844532,4),(wx,10)]
abbrev Kz:=[yp,zf,(js,8),(lq,8)]
abbrev La:=[yp,zf,(mw,9),(fc,9),(el,9),(gg,6),yi,(qq,6),(oz,6),zi,yy,yn,(ol,6),yq,(fz,6),(ji,6),(wc,5),(5591061,4),(13844532,4)]
abbrev Lb:=[(so,10),(qa,11),(528222175,11),(25082033623,11),(de,11),(qc,12),(dc,12),(ec,8),yw,(qm,8),(oj,8),(ov,8),(wf,8),yp,(ja,9),(ei,9),(31625170973,9),(jo,9),(vs,6),(ji,6),(45771,6),(ek,6),(oo,6),(uy,6),yi,(664697319,11),(453097179,9),(869219571,11),(kz,9),(db,12),(ea,9),(40812306470,7),(tp,9),(ql,9),(64440241980,9),(io,9),(il,6),(qq,6),(je,6),(we,6),(kk,6),(gz,6),(rj,5)]
lemma c5:((((((((((N (O 0x8417c07838c58028847938527d58d78148966c764660974b68870a60d6cc64f75168e710) vy pf bd bg)&&(bq.all (fun a=>bd.contains a)))&&(N (O 0x10089829e71258c40610329b42189570f5898dd2e32d72d110141959f29388d70710259a72041428e888) 30064772892 ft bs bq))&&(N (O 0x1000c10c25865474c850948a5cb70c6cd64e68f6107518928537d48157968d76996da89e) 104025 ft bs bq))&&((((N (O 0x1411435d35d58df8e12c72c944d44f75975b) tw ft bk bq)&&(N (O 0xc585d2636cb3d155710089829e70640c5920c225a6e08483ce55429c2a27d91df) 26843547225 tw bs bk))&&(N (O 0x7636e16a062200431079c18a49679f00130d61918749361e) ev jp ay ay))&&(N (O sf) je ev ay ay)))&&((((N (O qv) 37449 pf bg bg)&&(N (O 0x5402413c26c48455862874086c970a88b50c40d6908115936167977197dd89f) vl 37449 bc bg))&&(N (O 0x6d569465331061600449c18a7a2757) s5 vl bc bc))&&(N (O qw) gb s5 ay bc)))&&((((N (O 0x45d46344b08039869e80620c51221a3a041c42240a3db3e13c935935f347) s7 gb ay ay)&&(N (O 0x79784b7c581d8911951c321b28f01309910d51858c70e) pb xx X X))&&(N (O 0x31214375b8e14555cf2c9353394416) qh pb X X))&&(N (O qr) oh fg bc ay)))&&(((((((N (O qr) ek ev bc ay)&&(N (O sg) lf ek bc bc))&&(N (O 0x28521d1a32511d740039831e2463cc35288281a3e024884e7d489c4220d00563db6557d935f) 22548665664 ev bh ay))&&(N (O 0x60019831e1926c325b3e12557452dd4632d768121939f09380d50770229a42011488e58858459c422296) 117469632 ft bp bq))&&((((N (O 0x60031e3126c33e13d574546345768109939f81350d20770211a42089458e288704) 117469191 ft bp bq)&&(N (O 0x60031e3126c33e13d564505d3637d74d11cb68109939f81350d20770211a42089458e288422416) jj ft bp bq))&&(N (O jv) fu ek be bc))&&(N (O 0x64069e6d270c7461c375b22125528f2c97c569d82321789180b09f1d310d08752058e5a2296) gz fu az be)))&&((((N (O 0x81821d09939c51b1a301f3224a129110d58f1475c94c3) gz gz bf az)&&(N (O 0x41845d35939c31a3db39e46335f3224203e128620a100084592516) xz gz bi az))&&(bp.all (fun a=>bf.contains a)))&&(bp.all (fun a=>bi.contains a))))&&((((N (O 0x52369738b80509d2116a109520950381b38f49f61330778101918d59e71240688011828c0a009438868212211640a704) mo lp bs bp)&&(bs.all (fun a=>bc.contains a)))&&(bs.all (fun a=>bh.contains a)))&&(N (O 0x82351720b68509d39182151520908369b38f89f59328770111940d600682) gm lp bw bp))))&&(((((((N (O 0x19819218c25b25524f0451dd7e36574d134b3591d321a21420e29c296290) ty ft bk bq)&&(N (O iq) py ty bk bk))&&(N (O jv) va s5 be bc))&&(N (O 0x6c08580de5523cc24684385b7458dd70189911f59340d28788211a72059440e288) 1625 va bc be))&&((((N (O 0x2c98e15c315b74f4551ca7e24c405c6503561cb7e33454dd0516571c67de04065834c4d24c14d94cd50251a50e) 11012736 1625 ay bc)&&(N (O 0x6e371774b64561d6918956c97c379b80f89f59370758149950d29260670020c8a011428858271a58e41670a) gu 11012736 az ay))&&(N (O 0x69c69875a3d53533964124543172611df22229e2e01a33c934744a38630840b084080142) fx gu az az))&&(N (O 0x8d879d7d989c81a85b14c01104d11008e0cf2c65d2) nz fx bd az)))&&((((N (O 0x85b7d979c89881a8dd0d50530161120941570c904710a00608814b0cf04d01010c08e151) ul gu bd az)&&(bk.all (fun a=>bd.contains a)))&&(N (O 0x7c18c07838458028847d38528d57978148962c62c944c44f75875b) qi pf bd bg))&&(N (O 0x6dd6d986385f3d13cd24b2470c50c1557553) uq jo ci bk)))&&((((N (O 0x8dd10089871e28640c59281a85b7d9) gh gb ay ay)&&(N (O 0x7a000230e61a18849479f00130d619187493) gi gh ay ay))&&(N (O 0xdc85855a2593dd01679285579419331710a8860c900810740b09080c84f78e00d7910447c08827c57e28de) qn ni bc az))&&(N (O qw) gv qn ay bc))))&&(((((((N (O 0x2630d754b8456dd3d15610c921f09350780169938d51e81208620069838c0a02140882a211610a) kf ed X X)&&(N (O 0x30e49400261a1887a031049600461c18a7a2) ka kf X X))&&(N (O 0x1411001022d32922551d71942168df89e8a020628844d40c40e75971871a) oy ka X X))&&(N (O 0x6c96e170a72274b76360661e64765f6886a0) sn oy X X))&&((((N (O 0x30341b46139534978589d8177cb11809204610271a8a040e71464810159989f40d71370729c) tm np bd ay)&&(bk.all (fun a=>ay.contains a)))&&(N (O 0x6e30c525185d3cb5576a020e62200419079c30a49665f1cd) gm fp ch bk))&&(N (O 0x10271a8a028840e594) jx gb ay ay)))&&((((N (O 0x30561d1a300b7914973406581de0467cc4d240271a2a010888e59488440a1c365b3617c904f4d5) sw ma be ay)&&(N (O 0x30501d1a378b61149740011829e88670c59234205a1e07c864e4d42a264335b7e11c904f4d51df) ri fg be ay))&&(N (O 0x6e30c585155d3cb2575616cf25b5496a068e51a50862200479049c30a19665f64d4d94c749e60c198486) xj ma bc ay))&&(N (O 0xcf09504301b10916108e4c249a5885e010d5931c11992872df29031c46200c18075e1512c5) nm xj bg bc)))&&((((N (O 0x3014837851826043533123557d71d465645f4612e076238738968a3cd6d06d9) 112347 nm be bg)&&(N (O 0x4633e132000278e61a18849442279f00130d61918749331e) s6 gh ay ay))&&(N (O mt) 3380 gb ay ay))&&(N (O 0x2dd2e319819e10229a72088840e59489c2a225b2611d91df) 3185 gb ay ay))))=true:=by decide +kernel
lemma e1:((((((((((N (O 0x5e375744b5616d53c94df65334759e71240610089828c520694388722716) tn ss ay ay)&&(N (O 0x2dd25b21a29c1d9198) tx tv ay ay))&&(ay.all (fun a=>a==cr||bk.contains a)))&&([cr].all (fun r=>(cr::[]).contains r)))&&((((N (O qr) mo fp bc ay)&&(N (O 0x3c96e130a62200479c19049644b76334765f3886a0) gm mo bc bc))&&(N (O 0x30361b7a100f495189445382341404) gm gm be bc))&&(N (O 0x30301b7a160f49518944545d38009881e68c51220640111989f70d59328770441c) 251720655 gm be bc)))&&((((N (O 0x1a379748b30561d0114a119578900361b30f79f49318730161900d19e1922a089458840271a10e5a2296) jl ev be ay)&&(N (O 0x28541d5a310b71189720039851e08668c8122433db5611c13594df) ik ev aN ay))&&(N (O 0x19648401030a61c7a221350108d38769981f31418248e00861a7a025524324f2d72c52d1) 79059 ik be aN))&&(N (O 0x85b8dd08081869e38c51220610289a72040e59428810189971f40d593287) xk qn bc bc)))&&((((N (O 0x42328589111d70b5978a170340f29b10959532018278e01a6084947a260431019c00a49631f60178d199007493) pu gh aN ay)&&(N (O 0x49600461030a19c7a251308168d38721981f20e68818c6066cf6c975174b) 318844928 pu be aN))&&(N (O 0x79d19901c31a49b2df1624605e120d09050f04a4c9583) 117469184 fx be az))&&(N (O 0x49600419030a61c7a21cd20e24f2d1) pu pu be aN)))&&(((((((N (O 0x49600419030a61c7a21cd5540c224e3c86da8602d1) 104000 pu be aN)&&(N (O 0x48f01530361b1897a100e31448261a1887a030d49300161918779f59011648c0125d1157) 102425 vl be bc))&&(N (O 0x48f01530361b1897a14ce05434265a1c87e000d31348161918779f59011648c0125d1157) 77843 vl be bc))&&(N (O 0x49600419030a61c7a249300130d18761979f20e18c24f2d1) 29120 pu be aN))&&((((N (O 0x31e3123e13d546345735f3533a0394422416) 45760 va be be)&&(N (O 0x48f61530301b1897a160e01448231a1887a000d31360149918779f31049600461c18a7a248c6126005d1757745) 45067 xk be bc))&&(N (O 0x1811d09905c15a0db49e5a351f4e25e056148c4d15cd51058e54f00604b14708a1080c94805055815c44c25434d7516) fh gy X X))&&(N (O 0x4814c05435c550258419f1de2612e32202a230d619) vk fh X X)))&&((((N (O 0x7d37928558d7814896) fu ka X X)&&(N (O 0x14375b8e15d544f2c9) oa fu X X))&&(N (O 0x66371760b6856d17e189578980365b7cf4df59348750171988d49e29220028c52011410e416) gn ec X X))&&(N (O 0x29c25819b1da2192dd1160d201505409315711000c0cf08e04d1510c004285e7e0) ov gn X X)))&&((((N (O 0x10011815e0520cc08628309b2e11d524f20958505d5e34d71d150b70111971f11308d68740229a2a041420e88459c) dk fa bg be)&&(ck.all (fun a=>bg.contains a)))&&(N (O 0x76344b6e13c965f34771e59240610089828c6a0388) md fg ay ay))&&(N (O qs) 30534534940 md bc ay))))&&(((((((N (O qs) 30534533148 jp bc ay)&&(N (O qs) 30064771100 gh bc ay))&&(N (O 0x84978a1a200461c3104968cb7c7808) ur 1625 bc bc))&&(N (O 0x8988dd7d979c81a85b28c2d11cd19020e24f100592) fs gy X X))&&((((N (O 0x5e35d149e48c52050e5a259056154f4df4cd) gg fs X X)&&(bc.all (fun a=>a==63||ck.contains a)))&&([63,4032,da,ct,cr].all (fun r=>(63::[4032,da,ct,cr]).contains r)))&&(bc.all (fun a=>a==ct||ch.contains a))))&&(((([4032,da,ct,cr].all (fun r=>(ct::[4032,da,cr]).contains r))&&(bc.all (fun a=>a==cr||ci.contains a)))&&([4032,da,cr].all (fun r=>(cr::[4032,da]).contains r)))&&(bc.all (fun a=>a==da||bw.contains a))))&&(((([4032,da].all (fun r=>(da::[4032]).contains r))&&(bc.all (fun a=>a==4032||bs.contains a)))&&([4032].all (fun r=>(4032::[]).contains r)))&&(N (O 0x5e35614df49e5205a2) nf dk bc bc))))&&(((((((N (O 0x11841b29a59989d0523551d47d708638980b0cc851785) fa nf bi bc)&&(f4 fa 11 14 (B 3067)))&&((B 3067).all (fun a=>bi.contains a)))&&(f4 lp 10 14 bp))&&((((f4 fa 11 14 (B 4027))&&((B 4027).all (fun a=>be.contains a)))&&(f4 fa 11 14 (B 3963)))&&((B 3963).all (fun a=>bi.contains a))))&&((((f4 gm 10 14 bw)&&(N (O 0x2c98e114375b44f5d5) 57797729653 dk ay bc))&&(f4 57797729653 11 14 (B 2043)))&&((B 2043).all (fun a=>ay.contains a))))&&((((f4 fa 11 14 bi)&&(N (O 0x2e32d126124f2a010288e71a4085944222901df1cd19e18c) ji jp ay ay))&&(N (O 0xd524325b44e1542c25da7488e040d11328159970789f4502d674415c5ca8e244c5d21407582c68de1572c52dd) fz gq ay bf))&&(N (O 0x8c075815e5d244c2c68437c1802884) ew ew ay be))))=true:=by decide +kernel
lemma b9:((((((((((N (O 0x8dd08081869e20638c51289c85b7d9) jk ew ay ay)&&(N (O 0x8c976114345b5cf2d574a4621445dc2d08d67cb66304535d4d11d74c61de0407d864c3528086a039a50e) 3250 ry ay bc))&&(N (O 0x2d774b7452556c96c381f21368750109938d81e69208620051838c09408868229670a704) gk 3250 ay ay))&&(N (O 0x20982150369b38f0955845c520681e08069838c51220781f50169938d093) mr oy X X))&&((((N (O 0x1897a148361b30f0155845c54c1502) oz oy X X)&&(N (O 0x74b7456c96c389f59370728111940d6066008a059410870229a40e) ds ed X X))&&(N (O 0x85b81979c8988da7dd2552131962922d41d78df8e02c72c838d31044e081004142) eo ds X X))&&(N (O 0x31e46335f4223a03e1) jl eo X X)))&&((((N (O 0x70569d6a36cb61165758051865e54648c4d210211a7200c858e05488484a6507d684385b54f1d56417d94cd) sr qh X X)&&(N (O 0x59b51949c5585da4dd1150930160d21540570e105f12201e0a016310908700a0c614804b00f14d0d010c04e091) 2883595 sr X X))&&(N (O 0xc11438537928d57d78148968df8e12472c93cd44f6d975b) qe 2883595 X X))&&(N (O 0x41835d45931c39a3db31e46335f4223a03e128c1d12cd19020e24f5864cb5c748a5085495804c55c1484502543) 835132480 qk X X)))&&((((N (O 0x1149730561d18b7a311004d08e0cf) 834931825 835132480 X X)&&(N (O 0x5c315b2e174f8d544950509d22369181738b58011829e70c89240620281a50e88159941f10d29370728489c590) qo qe X X))&&(N (O 0x561d4a318b79131731e48c52050e5a259056154f4df4cd) ol fs X X))&&(bR.all (fun a=>ay.contains a))))&&(((((((ay.all (fun a=>a==4032||bR.contains a))&&(N (O 0x65869c35e46331f3a24203e11cc2d118d21028e24f1c620a4c05c5481504582543) ds gz az az))&&(N (O 0x7056236cb65169758069849e5464cc51210271a5a00c804e11488484a7d08435611cf7c14df) jz ew az ay))&&(N (O 0x8557d38967928148d7) ip jz az az))&&((((N (O 0x7585d28de2c644c140) gk jz az az)&&(N (O 0x15c8d82db5da45909681221539310a88610908840714b0d084c10f08e10d1510447c07e27e1) er nq ay az))&&(N (O 0x6091a148379b30f01570a72258474b7635c578661e64765f4c16886a0502) ga oy X X))&&(N (O 0xcf11504309b00916108e71464260876004d41330745f11048a5e200c2de151) fl gq az bf)))&&((((N (O 0x65b4d57e11c934f043) xm rc az az)&&(N (O 0x7636d760b68565d7116616557898037db88f65348750158d61e61220028c6a069410e722716) lw 3250 az ay))&&(N (O 0x65865d7de7e31cc1912cd29020e24f2c61cb0400454d24d7) s9 fx az az))&&(N (O 0x61969c2551932161d22942d72611df2a219e2202e318720a30d390001084) ox jz az az)))&&((((N (O 0x1982dd21929c1da25b31e46339f4223603e1081513) ie eo X X)&&(N (O 0x4e37d704b1c565d3517e14d51c904365b34f4df04749e0065200885a210a) ig fg bj ay))&&(cf.all (fun a=>az.contains a)))&&(cf.all (fun a=>bj.contains a)))))&&(((((((cc.all (fun a=>az.contains a))&&(cc.all (fun a=>be.contains a)))&&(az.all (fun a=>a==cq||cc.contains a)))&&([cq,cz].all (fun r=>(cq::[cz]).contains r)))&&((((az.all (fun a=>a==cz||cf.contains a))&&([cz].all (fun r=>(cz::[]).contains r)))&&(N (O 0x75b8d95dc2d815a45d8d57d37d61d205435746145f8e225e0e03e32c92c72ca00830b34f45010e143141144) iz ef ay az))&&(N (O iq) lz iz ay ay)))&&((((N (O 0x6567046d068a61c76264154d5074995df68224e19a2e06000cc15e6c3461745) iv ik az aN)&&(N (O kc) xn fl az az))&&(N (O 0x6d85522461100cc00f08e04d15185e) 201327372 fx az az))&&(N (O 0x61c6d869b1962522152941d32d724a2060100cc08f10e04d1510c40807a285e821) re fx az az)))&&((((N (O kc) xr lw az az)&&(N (O 0x65865d69c7de7e382204c01114d09010e0cf4c648b5c750a5885491400455d24d7) xq fx az az))&&(N (O 0x40f59528371b1098a12021c11802c5) mu kf X X))&&(N (O 0x11670a09350138d68721981f0126060d56c915774b) la mu X X))))&&(((((((N (O 0x38f09568351b20982169468240d11370159928789f716704012600157745) sv kf X X)&&(N (O 0x69c6582161d22552941932d739034c0840408227de) ou rd X X))&&(N (O 0x69c65865b2161d21952942532d72461c939034c34f0840400438227de7e1) gq gg X X))&&(N (O 0x19b2591dc21829a2dd2151932562921d42d72a121f1a21de2602e30090c704a08610814b0cf04d11000c08e151003001004080) xl gq X X))&&((((br.all (fun a=>az.contains a))&&(br.all (fun a=>bf.contains a)))&&(N (O 0x1572dd38d09381f5012196870121980d525b11629c) 13110450 fz ay ay))&&(N (O 0x59149748551d4cb56340c4125803983463de2903564c421c1ca2624cd1c10990df20e2142026e024f255243) vk 13110450 aF ay)))&&((((N (O 0x55b5995dc49851a4dd2552932d61922141d789f8e240d450101144) lc gu aF az)&&(bl.all (fun a=>aF.contains a)))&&(N (O 0x1c12001832852422c46536926157176d475665f6de6a176362072224620964d60c6cf71168e75069869b) gp ec bt bl))&&(bt.all (fun a=>az.contains a))))&&((((az.all (fun a=>a==co||bt.contains a))&&([cs,co].all (fun r=>(co::[cs]).contains r)))&&(az.all (fun a=>a==cs||br.contains a)))&&([cs].all (fun r=>(cs::[]).contains r)))))=true:=by decide +kernel
lemma c9:((((((((((N (O 0x9b21969c81851a39d0151938167927943170e125f0a20de0203e31092870ca08600840b14f40d39014c14e043004) rf et bf az)&&(N (O 0x81b39951c21809d8954132921173df25e0e330700b051) ef ef bf az))&&(N (O 0x5a389770b28511d4115616c96c34df64764149e6066008a059410870229a40e5a2) js fg aN ay))&&(N (O 0x19660401030a49c7a22536c10cd3c755985f2d474214e4485da8e03d25406cc0c625885e4555c374f1492db8e12d774575174b) ng ql be aN))&&((((N (O 0x40f11570329b5898a140e71428259a1088a040d29358111970789f0126001981577452dd) kx kf X X)&&(N (O 0x50509d22380b39169758011829e88640c71268251a70459c54355b2614c14d91df) sx ew bf ay))&&(N (O 0x38f51568309b20982140d59370111928789f600745) xt xk bf bc))&&(N (O 0x2e32d714b2612550c919f79300748161930d01e1922a089410858271a40e122296) gl ev ay ay)))&&((((N (O 0x3d10d724555d6cb8633cc2526c00d854685e39009620451c68a82238d21368109950781f3ce6d454225a0c88602556c3) kx gl bc ay)&&(N (O 0x38f21568309b50982134e1d464205a4c87e040d29370111958789f1926002d7745) iv kx bf bc))&&(N (O 0x38f09550321b68982134e0544c21da6487e030d01348119960779f11629c1572dd) 7866270 xj bf bc))&&(N (O 0x48f5034db5895e100e05a10816060d70775f1902e245e) et et bg bf)))&&((((N (O 0x48118230360478550738968a80b54d6d08516567d789d) ef et be bg)&&(N (O 0x9d12300b0d105721829e24c1d27206ce6540c46dc42224a3d03563e17d535f) 13581555 iz bg ay))&&(N (O 0x5802814028837054c63487c964b48c4cd48e78f5906115128156978187d979a85b89c85d8e1) rf 13581555 aN bg))&&(N (O 0x41b59989829a11d3557d21d40573e135f4223de2600e338938608b44f04d1100cc08e151140) ef et aN az)))&&(((((((N (O 0x4365b4e134f7d51c904565d7e33514d71cb49e5204df5a2) nm oh bj bc)&&(N (O 0x1801c12022432842c5) ig nm bh bg))&&(N (O 0x6237056d168b6577a188378f61b8097d54a05827ce65a5084d402201058a05619f48d4c731e) fd ma az ay))&&(N (O 0x31c4183db39a45935d1962922552142d31d70041417a28df) ri fd bi az))&&((((N (O 0x89b59911829a41d7d50521d43570de2603e308638b0cf04d11000c08e011140) gp gn X X)&&(N (O 0x51b39981c21809d5954138962928141178a13df25e0e328930700b40f051103) gx gn X X))&&(N (O 0x5e349e5205a25614df) gf gx X X))&&(N (O 0xc155385f2473cd6d9) ff fh X X)))&&((((N (O 0x39540345b3493215825da4c84a02812d919f15c02244c5d21407582c675e8dd) sc ou X X)&&(N (O 0x4c04815425035845c57c678784880988a8cb64c60d6ce68f7107517987d981a85b89c8dd) im sc X X))&&(N (O 0x8069881e38c512206) ub qe X X))&&(N (O 0x19818c25b24f2dd2d11d91cd21a20e29c290) mj im X X)))&&((((N (O 0x56358b4854dd5118897837db80f89f59328718129920d10611808c8a059470810229a28e40a) 61218226233 mj X X)&&(N (O 0x80309b6a138f51520978501d62331149718b7c005865e34c4d21c604265a7e034e4d41c888111971f40d593287) ff fz be ay))&&(X.all (fun a=>a==cp||ay.contains a)))&&([ct,cq,dh,cp].all (fun r=>(cp::[ct,cq,dh]).contains r)))))&&(((((((X.all (fun a=>a==dh||bc.contains a))&&([ct,cq,dh].all (fun r=>(dh::[ct,cq]).contains r)))&&(X.all (fun a=>a==ct||az.contains a)))&&([ct,cq].all (fun r=>(ct::[cq]).contains r)))&&((((X.all (fun a=>a==cq||be.contains a))&&([cq].all (fun r=>(cq::[]).contains r)))&&(N (O 0x60031e70311b42159588f28968509d3a351781120b10171989f59340d287704422) kz ei X X))&&(N (O 0x21638409050a69c82219330100d48761979f2553c32d7445) ng kz X X)))&&((((N (O 0x1660431048a19c7a209368138d50721981f6942026121800d56c36c915774574b) s8 mu X X)&&(N (O 0x49400230e18861a7a0) vm mu X X))&&(N (O 0x25b1d929c1982da21d5d43e135f42231e4603a3142) ik ds X X))&&(N (O 0x25b2991dc1982da21d5935d43e141f36231e4603a3101142) lv ds X X)))&&((((N (O 0x4d66440501ca35c7e234164d49460200e18831a7a030060c6c36cf745751) s2 mu X X)&&(N (O 0x69c65869b2161d22952541932d724a20939034c38f0840400838227de821) iw s2 X X))&&(N (O 0x8808588d280c7c670375568f64910571d8a311709104b28129320d58271a8a011410e288404) eo fu bd be))&&(N (O 0x2612a019f2221de2e354958848750a4c65cb71a6195435824815044c05c540e30d) iw eo bh bd))))&&(((((((N (O 0x38f21550309b68982134e1d44c205a6487e040d29358111970789f1921801982d72c52dd) kf kx bf bc)&&(ca.all (fun a=>bf.contains a)))&&(ca.all (fun a=>bh.contains a)))&&(N (O 0x50f4834db5895e108e49400205a10816000d49330101940745f11018419c2e260075e151745) pf vl aF bc))&&((((cb.all (fun a=>aF.contains a))&&(N (O 0x6d540e71410259a2888a065331061600449c18a7a2612757) iv ka br cb))&&(N (O 0x40e59410271a2888a031049600461c18a7a2) kf ka bz cb))&&(N (O 0x91a178331b48f61578a02218449c61031608b22380539d51169780709f20151968d393) ek oy X X)))&&((((N (O 0x56154f5e35d149e48c52050e4df4cd5a2590) kb ek X X)&&(bf.all (fun a=>a==cu||bz.contains a)))&&([4032,cu,ct].all (fun r=>(cu::[4032,ct]).contains r)))&&(bf.all (fun a=>a==ct||br.contains a))))&&(((([4032,ct].all (fun r=>(ct::[4032]).contains r))&&(bf.all (fun a=>a==4032||ca.contains a)))&&(N (O 0x40f35530341b38946110e05400231a00816058d4815994875df71060430a7621802de7512c5) ke fm bg bf))&&(N (O 0x5802814027038854c63486497cb5cc7cd44e74f8908d15d46157977987d98da8db89c81d8e1) qx ke aN bg))))=true:=by decide +kernel
lemma c6:((((((((((N (O 0x4d65444d048a51c5e23533c130739945f3946c26087603122402de4558435cf2c975b8e18c5) lu qx aF aN)&&([63,4032,da,cu,ct,cq,cz,cs,co].all (fun r=>(ct::[63,4032,da,cu,cq,cz,cs,co]).contains r)))&&(X.all (fun a=>a==cu||aF.contains a)))&&([63,4032,da,cu,cq,cz,cs,co].all (fun r=>(cu::[63,4032,da,cq,cz,cs,co]).contains r)))&&((((X.all (fun a=>a==63||bg.contains a))&&([63,4032,da,cq,cz,cs,co].all (fun r=>(63::[4032,da,cq,cz,cs,co]).contains r)))&&(X.all (fun a=>a==da||bi.contains a)))&&([4032,da,cq,cz,cs,co].all (fun r=>(da::[4032,cq,cz,cs,co]).contains r))))&&((((X.all (fun a=>a==4032||bh.contains a))&&([4032,cq,cz,cs,co].all (fun r=>(4032::[cq,cz,cs,co]).contains r)))&&(X.all (fun a=>a==cz||bj.contains a)))&&([cq,cz,cs,co].all (fun r=>(cz::[cq,cs,co]).contains r))))&&((((X.all (fun a=>a==co||aN.contains a))&&([cq,cs,co].all (fun r=>(co::[cq,cs]).contains r)))&&([cq,cs].all (fun r=>(cq::[cs]).contains r)))&&(X.all (fun a=>a==cs||bf.contains a))))&&(((((((N (O 0xdb11905c01815a09d5935d43e141f36231e4603a32872c8) qa di X X)&&(N (O 0x7585d28de2c644c140) iu gn X X))&&(N (O 0x75b8d57d38967928148572c944f143) th su az az))&&(N (O 0x8968c47d078a81c8628535c184d48751955f81474280e6086e07922c078c25e8d51435cf2c975b1618d7445) ej lu bd aN))&&((((N (O 0x6e16a075f62271e6635495085c748a5864cb14100444d310) ej ej az bd)&&(N (O 0x89078c84f80e7cd8d18847808438027c18c5) 18543280128 ni az az))&&(N (O 0x7637456e16c365f64169e51220680009838c0a0682722704) jy ed X X))&&(N (O 0x7585de4a34df5a252056148c5d14cd59050e54f2c65c04854c1584502543) gl eo X X)))&&((((N (O 0x7c08018c27838448856466877486096ca70b68c74d70e64f6106d18128d38947d57968577587196da8de89f860) nx ke bd bg)&&(N (O 0x8d82d945c5da15b19f3224a002148c5d120d39050e08f20a4c80494805c54c1504582503554) ej nx be bd))&&(N (O 0x2418406c33c55426c419379261531779485621f81e6a13a362220664934b64a64d60c70f41168e6d069875b) ml dl ay az))&&(N (O 0x7516cf7a000260e31a18849471064d) ud ml ay ay)))&&((((N (O 0x25b1d929c19821a2dd) me ds X X)&&(cd.all (fun a=>az.contains a)))&&(N (O sh) il ds bh az))&&(N (O 0x25b2991dc21819a2dd59351289f81e40d38c101080) gj ds bh az))))&&(((((((N (O 0x25b1991dc21829a2dd2552131962921d42d779f7a281e3c930734a38640844b001004080) gq fl bh az)&&(N (O 0x1dc2182db29a19925d1962922551d42132d720a1c62c91c87d080c8cf88e78d8517848808437c28018c58227de8e17e0) ly rc bh az))&&(N (O 0x25b2991dc19821a2dd59389f40d101) lc gu bh az))&&(bR.all (fun a=>bh.contains a)))&&((((N (O 0x34f4d51c305b6497e134e4d46421da0487e040d59328111970789f28429c44c5d22c01587468de7452dd) gl ka bl cb)&&(N (O iq) mh ff X X))&&(N (O 0x85b8dd08081869e38c5122067d989c) oq ff X X))&&(N (O qw) ev ek X X)))&&((((N (O 0x81784b7c579d8918215155094c349b58f09308701910d69268670c21428e296) qp xx X X)&&(N (O 0x78361b02130f49518980569d0a339151720b08069881e38c5122067c1884) gv qe X X))&&(N (O 0x1982dd2591dc29a21b85f86286048c5d154d4d058e50f00614b0c704a1080891010840c2513556) uz qk X X))&&(N (O 0x800580de15210c08668365b66175570f0495054dd4e359150b8017d988d68738289a72059440e10889c290) ua uz X X)))&&((((N (O 0x1a12832db1cf21502215c0500966236516977cc812393) xg px aF bf)&&([cu,cq,dh,cp].all (fun r=>(dh::[cu,cq,cp]).contains r)))&&([cu,cq,cp].all (fun r=>(cu::[cq,cp]).contains r)))&&([cq,cp].all (fun r=>(cq::[cp]).contains r)))))&&((((((([cp].all (fun r=>(cp::[]).contains r))&&(N (O 0x6236976cb7056511a12152831cf01f09328710171910d81288088c58258e404) ij ea X X))&&(N (O 0x2001981de29224c2c68031db7e18957cf8c96852dd6637171d15012994df59388d70721a52011410e29c416) ii jb X X))&&(N (O sh) il ds X X))&&((((N (O 0x75b7588d57d38968528147977a18de2c92c644f44c143140) ly ou X X)&&(N (O 0x2db2591dc21829a19d8d58537d68128947971a12df26229e1e022328920718a2c844f44d45038c44e143141144080142) qg mi X X))&&(ay.all (fun a=>a==cu||bl.contains a)))&&([4032,cu,ct,cr].all (fun r=>(cu::[4032,ct,cr]).contains r))))&&(((([4032,ct,cr].all (fun r=>(4032::[ct,cr]).contains r))&&(ay.all (fun a=>a==ct||cd.contains a)))&&([ct,cr].all (fun r=>(ct::[cr]).contains r)))&&(N (O 0x4365b7e11c934f4d5) my mv ay ay)))&&((((N (O 0x7636e165f69e51220608081838c722) ot ec X X)&&(N (O 0x5562448503ca0dc6e25533c16cd8472590df5d42c28ce44815a76018078c78679884384f6c985b4457518cb8dd) tg kz X X))&&(N (O 0x6631d77cb0454dd3514e17d56490431db34f1df65364771e29288610059840c6a02146885a270a) kt tg X X))&&(N (O 0x7588dd4592dc5da15b8de31f1a24a00212cc19140d29058e10f2874c80495c04855814c4502503554) mz fx ay az))))=true:=by decide +kernel
lemma c4:((((((((((N (O 0x6491e10437db34f4d570a72274b7637c665e0401d834c4d26886a0) sq oy X X)&&(N (O 0x11801d09915c05a0db29e1a321f2e21e026114c11104d01008e0cf2c628b081592597513) xe gy X X))&&(N (O 0x75b7598967928d58148537d72c92c789078c7cf80e8cd8518847808438027c18c58e18df) tk rd X X))&&(N (O 0x8dd44b10089871e40628c59281a38885b3c97d9347) tj tk X X))&&((((N (O 0x11889d41929a59b05e7e335f4221e04e114c3512ce5cf00604b14710a0084890805035124d7) tr tj X X)&&(N (O 0x41129770511d58b8a334c1d26400584c67de2146822556c3) oz gl bL bl))&&(N (O 0x1809d11915c05a0db31e3a341f4623603e148c51158d5d04ce54f20b28720a045084597513516) gx ec bn bl))&&(N (O 0xcf10e00d09004c1510d50940531160121578438827818047c08c571a6198498087c788a7868cb8a079f) gp gx bL bn)))&&((((N (O 0x4db7d905c7d81da35d8530d68522543d70e189f12205e2a04233c940714a3462c844b14d09008c44e004142) jw gx bL bn)&&(N (O 0x41171728511d58b8a334c6521c00584c67de11629c0531d969420221a6d524325b) ga gl bt bl))&&(N (O 0x50120008368580238459329239571789441641f1de8a16634203627072c668974b64844a44d74c64f61170e75071969875b) iu ec bt bl))&&(N (O 0x44f5d514375b2c98e144c5d21407582c68de) jw ov X X)))&&((((N (O 0x8988dd7d981c79a85b81e82240c39028620a100084592516) oa gz bd az)&&(N (O 0x41129770589d58b12334c1d26407d84c605e88489c38d21368181950709f2142556c385b) gp ec bx bk))&&(N (O 0x1098a128371b40f59514b006047088) 22548579648 qn aN bc))&&(N (O 0x8988dd7d979c81a85b40c286100592) ip ip bd az)))&&(((((((bu.all (fun a=>aN.contains a))&&(bu.all (fun a=>bd.contains a)))&&(N (O 0x31149778519d60b02388429c38d51380121968709f84325b) jw ut bx bu))&&(N (O 0x110570dd08b12318c1d208025820629e2103560843dc38a2221cd55950751f24e5540c26da6c83e024f85b) qm ec bx bk))&&((((N (O 0x28188070340558219379261531779489625f85e6e13e362072224664934b64864d60c68f3916ce71069875b) mx et aN bg)&&(N (O kd) ga ik aN aN))&&(N (O 0x6c368509d82339151720b60070111989f40d593287) jh ot X X))&&(N (O 0x41129770511d58b8a340c59210071828689e29670438d21368109950781f2556c3) gg 13110450 aN ay)))&&((((bx.all (fun a=>aN.contains a))&&(N (O 0x1578c50127801168840537c10948020d5843) gg fs bv bu))&&(N (O 0x49151750555d4cb5a360c6925406d864671e6d03966843dc34a6e254d0935010d950769f0ce21425a56085b) oj ec bv bk))&&(N (O 0x4d865d7d91dc05a35b5de7e32e216046148c4d15cd19000e48f5861cb108589500045503552) 13372659 gx X X)))&&((((bv.all (fun a=>aN.contains a))&&(N (O 0x59829b41a89911d1165d22d54548d31572c63c88470cb11014c0cf14e78d0118848c08437827c17c58de7e0) my fd aN az))&&(N (O 0x25504565d7e33511d74cb19210271a8a040e294588) 851971250 ot X X))&&(N (O 0x38f69550321b08982140e71458229a1088a044d7535c12d91478df4502d674415c5ca8e244c7525c02d81468de2d7745) qm ov X X))))&&(((((((N (O 0x25540e29410271a5888a044d2d31417595c78df44c5d21407582c68de2d7) wf ov X X)&&(N (O 0x7e104334f65b1c94d5) oj wf X X))&&(N (O mt) ji ev X X))&&(N (O 0x2e315774b7452610d56c96c321f09368780151938d69e81250620009838c5202140886822a211670a704) gz ed X X))&&((((N (O 0x81b21969c39851a09d8d52d30964525d41577a119f3a231e46002338928714a40608810b30f38d45000e0d1141084) fc ii aN bh)&&(N (O 0x5d214044c2c67588de5d514344f2c975b8e1) qo xy aN aN))&&(N (O 0x11640470a09338150d68721981f3943821524405cc7462d88de4555c314f2c975b8e174b) mz pu aN aN))&&(N (O 0x40434149430200e18861a7a05d244014c2c67588de5d544314f2c975b8e1) 3185 pu aN aN)))&&((((N (O 0x49400230e18861a7a05d214044c2c67588de5d514344f2c975b8e1) 12848192 xy aN aN)&&(N (O kd) jx pu aN aN))&&(aN.all (fun a=>a==cu||bv.contains a)))&&([63,4032,cu,ct].all (fun r=>(cu::[63,4032,ct]).contains r))))&&((((aN.all (fun a=>a==63||bx.contains a))&&([63,4032,ct].all (fun r=>(63::[4032,ct]).contains r)))&&(aN.all (fun a=>a==ct||bt.contains a)))&&(aN.all (fun a=>a==4032||bL.contains a)))))&&(((((((N (O 0x9601004a15c0e221318d2d925f48e5da5605520c078c2468d885e84f45b8d1) jn dy bg aN)&&(cj.all (fun a=>ay.contains a)))&&(cj.all (fun a=>bg.contains a)))&&(ay.all (fun a=>a==63||cj.contains a)))&&(((([63].all (fun r=>(63::[]).contains r))&&(N (O 0x62369764b7056d132139534940319f213281812880582) em em az ay))&&(f4 em 12 14 bt))&&(N (O 0x11670a09350138d68721981f0d25403cc6c625885e15774b) jf dy aN aN)))&&((((N (O 0x54950a82208469c3902164cb7e304565d3511d7486) jf jf bf aN)&&(f4 jf 11 14 br))&&(f4 fa 11 14 cc))&&(f4 em 12 14 cf)))&&((((f4 gm 10 14 ch)&&(f4 em 12 14 cd))&&(cd.all (fun a=>ay.contains a)))&&(f4 em 12 14 az))))=true:=by decide +kernel
lemma d4:((((((((((N (O 0x4d64c455050a49c5e26534816cd68761975f6d45423ce3c831a4606000cc54615e0d56c324f2e17577452d1) nf fa bg be)&&(f4 nf 11 14 bx))&&(bx.all (fun a=>bg.contains a)))&&(f4 jf 11 14 cg))&&((((cg.all (fun a=>bf.contains a))&&(f4 fa 11 14 (B 4030)))&&((B 4030).all (fun a=>be.contains a)))&&(N (O o0) dy dy bj aN)))&&((((f4 dy 11 14 (B 3966))&&((B 3966).all (fun a=>bj.contains a)))&&(f4 nf 11 14 ck))&&(f4 em 12 14 cj)))&&((((f4 jn 11 14 bg)&&(N (O 0x2162c41901ca1dc26209314100d1472d90df69474260e2c815a6e06d28c078c0c625885e25544384f8c945b15774b) jn dy bh aN))&&(f4 jn 11 14 bL))&&(bL.all (fun a=>bh.contains a))))&&(((((((f4 jf 11 14 ca)&&(f4 fa 11 14 (B 4029)))&&((B 4029).all (fun a=>be.contains a)))&&(f4 dy 11 14 (B 3965)))&&(((((B 3965).all (fun a=>bj.contains a))&&(f4 dk 11 14 bs))&&(f4 jn 11 14 bR))&&(f4 jn 11 14 bh)))&&((((f4 dy 11 14 bv)&&(f4 jf 11 14 bz))&&(bz.all (fun a=>bf.contains a)))&&(N (O 0x49c59855b51a5d94dd1962922552142d31d730a4063c938844734b0041417a28df) xp fd aF az)))&&((((N (O 0x4db55949c59851a5dd7e17a23493c730a40638844b04f0cd01010c08e151043004) ig ow aF az)&&(N (O 0x1b16104f09510900561d62365169770b7987cc81288681a4ce58810189971f1cd593287290) nd px aF bf))&&(N (O 0x48559d52354b4d111809e0c604c10271a7206c864e5940c429c6e224a1d05562617cf1d91df) qb mv aF ay))&&(N (O 0x35f31e3e14633a0422) js qb aF aF))))&&(((((((N (O 0x49c59855b51a4d95dd00a1060c908804714b11000c0cf08e04d1510047a2) 5244180 fx aF az)&&(N (O 0x11c0180db15a05909d5d410a0060c908804714b44e1428e0) vj nd aF aF))&&(N (O 0x6c344e5d474215a2c88e040d59370111928789f600) xf vz aF aF))&&(N (O 0x35530341b38946130e05400211a0081604815994875df60460a7621802de2c5) rj ya X X))&&((((N (O 0x7e14d51c904365b34f) 42540625920 tz aF aF)&&(N (O ic) 1597824 37449 aF bg))&&(N (O 0x59c4d855b49a5195dd4163523d531439345740a3063c938834744b34c34e0400427de7e0) 51118272 fx aF az))&&(N (O iq) gj ed X X)))&&((((N (O 0x25b2991dc19821a2dd5933e141f36231e3a0463101) nn ds X X)&&(ce.all (fun a=>aF.contains a)))&&(ce.all (fun a=>bj.contains a)))&&(aF.all (fun a=>a==cz||ce.contains a))))&&((((N (O 0x39845d35941c31a3db81e206080512) uj er aF aF)&&(N (O 0x2dd2e308021869e80638c51281a22029c2a225b2611d91df) rx mv ay ay))&&(N (O 0x5635054d149d58b8037cf79b88904e01a1081d019c319) nr rx aF ay))&&(N (O 0xdc01811b15a05909d5565d410a0060c908804714b3d044e0c41428628e0) 14110773 qy aF aF))))&&(((((((N (O 0x44f45530335b3894215ce4544824da4485a08cd4137817d958789f7508d660489c74a14c1527981462d18dd) mm ya X X)&&(N (O 0x8d889d7997dc81a85b5de5a349f4e252056114c11100d05008e0cf4c648b5875ca508549100045) 55848206388 mm X X))&&(N (O 0x70511d5a388b41129760049e48610271a2a058840e8947046c35615496414df4c7) wc mm X X))&&(N (O o2) 5326080 fx aF az))&&((((N (O 0x25b1d929c19821a2dd3e135f42231e3a0463) qq ds X X)&&(N (O 0x5635c55114dd58b4970e148308f05b1090150a050235a4083140624c435065c64a61649f00130d499007793600486) fd rx aF ay))&&(N (O 0x5634855114dd58b78380f7db8897a000200e05a1084947e260405065c64a4d679f30100d01930749318060c) tu rx aF ay))&&(N (O 0x5c549d5a354b4d151748071e6c664c6925021200c804e58484a7d05431cf4c1) gk ew aF ay)))&&((((N (O o2) fl gg X X)&&(N (O 0x46374b4453e16c93c341f59370788129910d31e60630012059428840271a88e70a) oo ed X X))&&(N (O 0x5a34855d155d50b4d78a178358f89b8097d57206027ce89a88865412200449079c60a05649f3014cd31948761e180) s3 gh aF ay))&&(N (O 0x55b4d95dc49851a59d8e22ca450144) gu gu aF az)))&&((((N (O 0xa368581139d20b51712170388f41b2895956a038272240405f64164d01e60060c) fz mh X X)&&(N (O 0x70a6476886066c974b) fd js aN aN))&&(bv.all (fun a=>aF.contains a)))&&(N (O 0x15c75845b5da2d98dd0965d239521381700a8c63098088c778b11014c10f08e00d8910c48801418458628df) sp rc ay az))))=true:=by decide +kernel
lemma e0:((((((((((N (O 0x3e146331e3a035f422) ru ew ay ay)&&(N (O 0x76375774b6e16d56c965f65364769e81250608021838c72089458810229a40e5a229670a) wz gv ay ay))&&(bl.all (fun a=>ay.contains a)))&&([cu,ct].all (fun r=>(cu::[ct]).contains r)))&&(((([ct].all (fun r=>(ct::[]).contains r))&&(aF.all (fun a=>a==cp||bl.contains a)))&&([co,cp].all (fun r=>(cp::[co]).contains r)))&&(aF.all (fun a=>a==co||bv.contains a))))&&(((([co].all (fun r=>(co::[]).contains r))&&(f4 dy 11 14 ce))&&(f4 nf 11 14 (B 3575)))&&((B 3575).all (fun a=>bc.contains a))))&&((((f4 em 12 14 bl)&&(N (O 0x5444d048a51c5e23c130739945f6c26087602402de161) ef ef aF aN))&&(N (O ic) ke ke aF bg))&&(N (O 0x31540345b3493a130e4945825da4c84a01932812d919f01615c0227928d88d7) iz rf aF bf)))&&(((((((N (O 0x56358b5054dd4918898037db78f70768160d81e51210608069808c408382404) 1022365500 iz aF ay)&&(N (O 0x7d68848d078a81c8623538c144d3073993df4543c25ce48845a5608d284014c8463d80de5d55c374f74945b4611572d18dd) ny qx bd aN))&&(N (O 0x7817c08038c58428847d37928558d781489679f82130734638944b3c840a61969b) og ke bd bg))&&(N (O 0x34f7d51c34db04966130e79418249a0086206537d94508d62c45dc14a7626127987578dd) ed kx bj bc))&&((((N (O 0x4cf3551c37db04966148e31418279a00862031049600461c18a7a248c1807985d12c58dd) kk kx bj bc)&&(N (O 0x65b7d91dc4d805a35d4d579319601431706181f22201e0a03a308904708a0060c83cb04f0cd09000c10e091101142) lv ds bj az))&&(N (O 0x7e166035f4e21de0631c960830748a00b05b75a4595dc01815d3430423c15443003454553543933563123d738f40d) nn eo bj bd))&&(N (O 0x34f7d51c34db04966181420281a6537d94508d62c45dc14a76244c7521408d82c65de2c5) gj kx bj bc)))&&((((N (O 0x14f01511b0490a18ce79489a7c82cd1932997506165cc) ky ky bh bj)&&(N (O iq) mf jb X X))&&(N (O 0x4814c05035c554258419f1de2212e32602a230734638944b3c840a30d38f61969b) rz jb X X))&&(N (O ic) 11451115 rz X X)))&&((((N (O 0x1962442101ca1dc2e20130c108d0c725915f3143c23c83da46079284044c1462d88de8d58c344f84915b5e12d78dd) og lu bh aN)&&(N (O 0x4805015424c35845c57868078487c988a8cb38d3ce5535547988597da81b89c8dd) qd sc X X))&&(N (O 0x2d12dd24f25b20e21a29029c1cd1d918c198) mg qd X X))&&(N (O 0x29b2591dc1982da21d5955935d44213df36231e4603a31090c704a00614808b0cf04d11000c14e091043101142) ke ej bh az))))&&(((((((N (O 0x1609004a15c0e219320d2d925f49400248e1885da5607920c054c2468d885e8d51435cf2c975b7618d7751) ny qx bg aN)&&(N (O iq) uf ec X X))&&(N (O 0x35f31e3e14633a0422) 9320675 ec X X))&&(N (O sf) ja ea X X))&&((((N (O 0x34f4d504365b1c97e1) qf ja X X)&&(N (O 0x25b1d929c19821a2dd) me ds bh az))&&(N (O 0x1c17c06433454c21c41937926153177947d621f81e6a13a31a22476866c93cb60864a64d68c70f41160e6d071975b) ja ij bw bR))&&(N (O 0x5562443d00ca6dc8625530c13cd2476d985f2021802432c5) od ik bc aN)))&&(((([63,4032,da,cu,cr,cp].all (fun r=>(da::[63,4032,cu,cr,cp]).contains r))&&(N (O 0x6cf61570375b6496a160e4945825da4c84a064d1932812d919f71001615c0225cc7928d8751) ml dl bi ay))&&(N (O 0x14345b8e174f5d52c908039881e68c51220635941c) je ek X X))&&(N (O qv) 45771 ka X X)))&&((((N (O 0x1431442c92ca44f4505d55d675b75c8e18e2) xz 45771 X X)&&(N (O 0x31e3e146335f3a0422) we ff X X))&&(N (O sg) lf ek X X))&&(N (O 0x3db56145d5e308039851e68c8122063594df41c5a2) od ek X X))))&&(((((((N (O 0x25b2991dc1982da21d8558937d67928d48173e141f36231e4603a340d44e101142) kk ds X X)&&(N (O 0x4335b7e164f4d51c904565d7e33514d71cb08039881e68c51220635941c) vs ek X X))&&(N (O 0x4805c14c25035445854865875c84c950a54b44d44e44f4505535945d55d675975a75b75c8df8e08e18e2) wd ya X X))&&(N (O 0x4365b7e14d534f1c9) fh ff be be))&&((((N (O 0x7582dd8d95dc15a45b45e26385f5620e03e12cc19118d49000e2cf14620b0c750a0880095c05055415845824835d2593554) mf ii bf bh)&&(N (O 0x4814c05035455c25845d551779f8218233073463893cb44840a44f39161969b69d) 1863687 ka X X))&&(N (O 0x8069881e51238c20608569d82351739120b) uy fu X X))&&([63,4032,da,cu,cr,cq,cz,cs,dh,cp].all (fun r=>(cz::[63,4032,da,cu,cr,cq,cs,dh,cp]).contains r))))&&(((([63,4032,da,cu,cr,cq,cs,dh,cp].all (fun r=>(cs::[63,4032,da,cu,cr,cq,dh,cp]).contains r))&&([63,4032,da,cu,cr,cq,dh,cp].all (fun r=>(cq::[63,4032,da,cu,cr,dh,cp]).contains r)))&&([63,4032,da,cu,cr,dh,cp].all (fun r=>(da::[63,4032,cu,cr,dh,cp]).contains r)))&&([63,4032,cu,cr,dh,cp].all (fun r=>(dh::[63,4032,cu,cr,cp]).contains r))))&&(((([63,4032,cu,cr,cp].all (fun r=>(cp::[63,4032,cu,cr]).contains r))&&([63,4032,cu,cr].all (fun r=>(cu::[63,4032,cr]).contains r)))&&([63,4032,cr].all (fun r=>(63::[4032,cr]).contains r)))&&([4032,cr].all (fun r=>(4032::[cr]).contains r)))))=true:=by decide +kernel
lemma d0:((((((((((X.all (fun a=>a==cr||bd.contains a))&&(N (O 0x8051281e20664d68c6cf75160e710) qc db X X))&&(N (O 0x7016006c374568264459389f28740d) ft ft bu bq))&&(N (O 0x5a371740b28589d1115616d53c93c34df65334734171e89210640059828c520694388382) nr fg aN ay))&&((((N (O 0x7858517dd88b81730335b4093957a000230e05a1080141841dc196601613480) tq md bd ay)&&(N (O 0x8907cd80e78c84f8d1) ej qx aN aN))&&(N (O 0x85585b81481a7d37d989689c7927988d78dd) fu ka bo cb))&&(N (O 0x6497e11c305b34f4d504a7e26441dc3504d674b745606600688682) eo fu bo bo)))&&((((N (O 0x9801d11905c15a0db81e82389f14c09104d11000e0cf20620b287101512517593) mq eo bn bo)&&(N (O 0x44f38c75b6981430808e181e5d55122c9206) 40802191782 fu bn bo))&&(N (O 0x7016006436856c27448937927d58178548d641f31e3613a33e04627476067096cb64868a38d44f39140e69975b69d71a) gy fh bn bl))&&(N (O 0x44e44d4506d57546936566127172432c22011c418028525b29a2d921c1981dd8498c88077ca78688b8e08df8e2) 9318435 gy bl bn)))&&((((N (O 0x5914974854dd50b56370c6124c06586866de71670435c38a3e26410870df6946822606d56c3) 818085888 s6 aF ay)&&(N (O 0x39181768509d50b2237926007863507d664405c4ca1e21d37c72148088556c3849) io xd bn bl))&&(N (O 0x85b7d979c89881a8dd8557d38967928148d77a23c934730a40638844b004) fs fl bd az))&&(N (O 0x7857dd88b8518176006587de7066cc69264205a7e01080ce6547041dc2501d66c335b3554d9) kh mv bd ay)))&&(((((((bn.all (fun a=>bd.contains a))&&(N (O 0x79c89885b81a8d97dd1962922552142d31d789078c84f80e7cd8d10041417a28df) uw fd bd az))&&(N (O 0x1c365b7e134f0554c94c565d7e33511d704b180192202214284296) kh oh bj bc))&&(N (O 0x1c14c07c31c53426442d35d28d51d745475619f1de1e12e332062228774660964b40870a60d64c70f75170e6d06d975871a) mx iz ay aF))&&((((N (O 0x6631d74cb0457dd3516e125571e29258610089840c8a059428810271a40e722296) lz mx bj ay)&&(N (O 0x3514d704565d1cb7e3) io ti bj ay))&&(N (O 0x79889d7d98dc81a85b41100610b04714a0880c9597) mq gz bd az))&&(bq.all (fun a=>bj.contains a))))&&((((N (O 0x1815d11905c09a0db89f00c15104d11008e0cf287101593) 20401095891 eo bo bo)&&(N (O 0x7977cb84581d8918216156496c369b70f19364121928d60051858c68210e704) ro 11012736 bd ay))&&(bo.all (fun a=>bd.contains a)))&&(N (O 0x49b19931c79a01d51521339679281409782125f3e20e320934a04b38f111083) 5452615680 jz be az)))&&((((bo.all (fun a=>be.contains a))&&(N (O 0x30561d02318b49179748031e3823a050e4044225903c33e154f34135f4cd) gy fz be ay))&&(N (O 0x6416006c36857027447d37928558178948d635f31e3e13a34204626476066c970b74868a) fg qb bd aF))&&(N (O 0x2d819d21929c1da25b15e02309f1220600e144c38d5d2513) jo kt X X))))&&(((((((N (O 0x18130278348460548628740888958a70b60c70d44e8cf5d07515937147d565775a81b89f8e0) gi 37449 be bg)&&(N (O 0x78589d80b8517d71180860cc05229a24e1d46d0656355) ux gb bd ay))&&(N (O 0x61b49979c19831a01d4957d61d23540577a129e4201231893c80cb30f091003) 20401094675 gu be az))&&(N (O 0x8058517dd88b79738335b40931505a1080141dc196613) 57982062006 md bd ay))&&((((N (O 0x39841d35945c31a3db81e8a308610b04714a0080c9512597) 24696157655 nx bd bd)&&(N (O 0x79788b8057dd8517a14955895034db48f61370768160d312406380394108416) oe mx bd ay))&&(N (O 0x4635c52dd3a150380f21b68909542258429c35f4c11d931e480198) 13847860 np ay ay))&&(N (O 0x5c54805426da8602483ce0d45844c1) 14913080 13847860 ay ay)))&&((((N (O 0x78589d8637cb8518171180de0460cc09210271a6e064888e71404429c2621ca7d06567db3e134935535f4c7) 42530404800 15978300 bd ay)&&(bd.all (fun a=>a==cq||bo.contains a)))&&(bd.all (fun a=>a==cs||bn.contains a)))&&(N (O 0x6cf61570375b6496a160e4945825da4c84a064d1932812d919f75031674445c2ca6225cc7926008d88d7745) ej fm aF bf)))&&((((N (O 0x30541d36338b3d711805e0860d229a1e02546626d604365b7e11c934f7d54df) 212211 fg bi ay)&&(N (O 0x35638430a3dc4625014875595df0080da1602582de761) lu lu bi aN))&&(N (O 0x82351720b68509d3916c389f59328770111940d600) 937393600 14646775 bi bi))&&(N (O 0x66371760b6856d14e159548950371b58f89378780188d29220028c11410e416) oe iz az ay))))&&(((((((N (O 0x65869c1de2e319f2222a026134c3900400844d2516) 7633633728 eo X X)&&(N (O 0x65d7e33511cb0454d7) 7633661952 mm X X))&&(N (O 0x82368539109d20b5178a170340f11b289595641600) 886259712 wd X X))&&([4032,da,cu,ct,cr,cq,cz,cs,co,cp].all (fun r=>(cs::[4032,da,cu,ct,cr,cq,cz,co,cp]).contains r)))&&(((([4032,da,cu,ct,cr,cq,cz,co,cp].all (fun r=>(cz::[4032,da,cu,ct,cr,cq,co,cp]).contains r))&&([4032,da,cu,ct,cr,cq,co,cp].all (fun r=>(ct::[4032,da,cu,cr,cq,co,cp]).contains r)))&&([4032,da,cu,cr,cq,co,cp].all (fun r=>(co::[4032,da,cu,cr,cq,cp]).contains r)))&&([4032,da,cu,cr,cq,cp].all (fun r=>(cq::[4032,da,cu,cr,cp]).contains r))))&&(((([4032,da,cu,cr,cp].all (fun r=>(cp::[4032,da,cu,cr]).contains r))&&([4032,da,cu,cr].all (fun r=>(da::[4032,cu,cr]).contains r)))&&([4032,cu,cr].all (fun r=>(cu::[4032,cr]).contains r)))&&(N (O 0x6810808035052023847535128d52d445665f69e6617631e036270738634944b28840a60d40c68f6d971871a) 58902183990 jb X X)))&&((((N (O 0x7e14d51c904365b34f) 42540466215 ea X X)&&(N (O 0x6497e10431db34f4d570a74b606688) tp tg X X))&&(N (O 0x89688a7d37c78148087927868558498d78cb) io kz X X))&&(N (O 0x7d879d8d989c81a85b8de7e31cc1912cd29020e24f2c61cb0400454d24d7) 6442475904 fx bd az))))=true:=by decide +kernel
lemma e3:((((((((((N (O 0x437db66134f4d51c904565d7e33514d71cb10089871e40c59228681a7d9) 23991418902 ek X X)&&([cq,cz,cs,co,cp].all (fun r=>(cq::[cz,cs,co,cp]).contains r)))&&(bd.all (fun a=>a==cp||bk.contains a)))&&([cz,cs,co,cp].all (fun r=>(cp::[cz,cs,co]).contains r)))&&((((bd.all (fun a=>a==cz||bq.contains a))&&([cz,cs,co].all (fun r=>(cz::[cs,co]).contains r)))&&([cs,co].all (fun r=>(cs::[co]).contains r)))&&(bd.all (fun a=>a==co||bu.contains a))))&&((((f4 dj 13 14 bu)&&(N (O 0x3a380521109d68b51742188328f11b70959522038268e21a2a240471029c35f3411cd1d931e30018c198) mg sp bf ay))&&(bn.all (fun a=>bf.contains a)))&&(f4 dj 13 14 bo)))&&((((f4 dj 13 14 bq)&&(f4 uq 10 14 ci))&&(f4 jo 10 14 bk))&&(f4 dj 13 14 bd)))&&(((((((f4 jf 11 14 aN)&&(f4 jf 11 14 bf))&&(f4 fa 11 14 be))&&(f4 dy 11 14 bj))&&((((f4 dk 11 14 bc)&&(f4 em 12 14 ay))&&(N (O 0x89b59911829a41d7d50521d43578e135f42215e2e04632c908638b44f0cc143) 528222175 di X X))&&(N (O 0x8557d38967928148d7) 25082033623 di X X)))&&((((N (O 0x5613c35a240418b4a330561d0117974df341520382) 886263092 qj bz bn)&&(N (O 0x50509d22338b81169758011829e40688c71268251a3a03885440dc2623ca8506d64c305b1e13497cf6554c14d91df347) gf ec ca bk))&&(N (O 0x68509d3a320b81151760031e6c40dc3e224a85055664305b3611c97cf4d564135f) gf ec bp bk))&&(N (O 0xc96e16c355b54f14a7628c45dc2d045600b62378549d19131760631e48004765f6414d94cd0886a068251a50e) jh gx br bn)))&&((((N (O 0x11d02308b0d10570c041831e3863cc35229a3a024e1d44226d06563e17d535f) 872631604 wy bg ay)&&(N (O 0x51c21809b39981d29211541389700930778b11000c0cf08e0cd8510437c57e1) 357913941 su bf az))&&(N (O 0x7636e16a072265f61e) qz qd X X))&&(N (O 0x31e3e146335f3a0422) ra im X X))))&&(((((((N (O 0x30539d46340b3d135709831e1060cc0523a07086ce6540c46dc3e23ca8507d63c91d535f347) 83906565 gb bi ay)&&([da,cu,ct,cp].all (fun r=>(ct::[da,cu,cp]).contains r)))&&([da,cu,cp].all (fun r=>(cu::[da,cp]).contains r)))&&([da,cp].all (fun r=>(da::[cp]).contains r)))&&((((N (O 0x2898a170311b40f59520b82368509d391517600641) el ex X X)&&(N (O 0xe310505109d00b1173e140334f39b3090550605824ce51a4881144e270465060a35f4c14d978731e600498) 613564452 rp bg ay))&&(N (O 0x509d1230cb05101778081889e8467cc11210251a5a05484ce89458489c6ca65084355b5611cf7c14d94df) 613419300 rp bg ay))&&(N (O 0x1d1230cb09105771e6c668c6524203c835484a7d61d5) jj jj bg ay)))&&((((N (O 0x1d0e308b11105708019825e20628c1d210229a3e038840e35441c6e265625b3c97d51d9347) 220533 ss bg ay)&&(N (O 0x6636d760b68571d7117e17d578980389b64f4df48750159988d51e81200608011868c08829a10e41c) lp fp az ay))&&(N (O 0x1809d11905c15a0db82389f39140d20b287517593) wx lp bg az))&&(cg.all (fun a=>bg.contains a))))&&((((N (O 0xcf6d524308e69420204d6531c101061618449c30a7a218c1801517572c5) lw sx bf bf)&&(N (O 0x68581d0a320b39151780009869e20638c51270489c6c385b6417d9) jk ew bf ay))&&(bf.all (fun a=>a==63||cg.contains a)))&&([63,4032,da,cu,ct,co].all (fun r=>(63::[4032,da,cu,ct,co]).contains r)))))&&((((((([4032,da,cu,ct,co].all (fun r=>(ct::[4032,da,cu,co]).contains r))&&(bf.all (fun a=>a==da||bp.contains a)))&&([4032,da,cu,co].all (fun r=>(da::[4032,cu,co]).contains r)))&&([4032,cu,co].all (fun r=>(4032::[cu,co]).contains r)))&&(((([cu,co].all (fun r=>(cu::[co]).contains r))&&(N (O 0x30561d02318b79149778031e3823a04044223c33e134135f) mw fc be ay))&&(N (O 0x30561d7a318b0114973824043c3341) el el be ay))&&(N (O 0x29c19825b21a1d92dd) js fd bh az)))&&((((N (O 0x45839d41935c31a3db8de82389f14c09110d05000e0cf2c620b2871015d2517593) ie gz bi az)&&(N (O 0x41c3983db31a35945d51220608081e) fx fx bi az))&&(N (O o0) mw rz X X))&&(N (O 0x7585d22c611014c0cf08e04d0118de) fc mw X X)))&&((((N (O 0x3dc39841b31a35945d5565120ca08610900804714b86281e) 5591061 s4 X X)&&(N (O 0x70511d5a340b89129768009851e38680c21210271a2a088858e4146c35613c954f6414df3474cd) 13844532 qg X X))&&([63,4032,da,cu,ct,cq,cs,co,cp].all (fun r=>(cu::[63,4032,da,ct,cq,cs,co,cp]).contains r)))&&([63,4032,da,ct,cq,cs,co,cp].all (fun r=>(63::[4032,da,ct,cq,cs,co,cp]).contains r)))))=true:=by decide +kernel
lemma t1:((((([4032,da,ct,cq,cs,co,cp].all (fun r=>(da::[4032,ct,cq,cs,co,cp]).contains r))&&(([4032,ct,cq,cs,co,cp].all (fun r=>(ct::[4032,cq,cs,co,cp]).contains r))&&([4032,cq,cs,co,cp].all (fun r=>(4032::[cq,cs,co,cp]).contains r))))&&(([cq,cs,co,cp].all (fun r=>(cp::[cq,cs,co]).contains r))&&(([cq,cs,co].all (fun r=>(cq::[cs,co]).contains r))&&(N (O 0x89688a8530c13cd5476d925f8148087927862558498d78cb) 31625170973 kz X X))))&&((N (O 0x5c01811b15a0d909d4d64d55d41ca1c92c835034f44e0c40437e27e18e0) 664697319 de X X)&&((N (O 0x6dd6da31e3e335f4224603a13913ce24b2480c50c2557554) 453097179 kt X X)&&(N (O 0x15c1180db05a01909d2d62922551d419321720a2c62c82c709014c0cf00e10d0510440800421418e28de7e08df) 869219571 di X X))))&&((N (O 0x4805014c25435845c57868077c884988a8cb38d7987d981a85b89c8dd81f) 40812306470 sc X X)&&((N (O 0x4183dd45931c35a39b29e2632df1a21e02213913cd58654b5c748a4c85091000c50c10c25924d7513554) ql kt X X)&&(N (O 0x89885d8d981c79a7db29e2632df2221a01e118c2d11cd29020e24f58654b5c750a4884c91000c50c10845124d7553516) 64440241980 kt X X))))=true:=by decide +kernel
lemma n1:(((((((a4 pf 262152 2097729 255 0 0 4 Rr)&&(a4 ft 1342177282 19377684497 oi 32 34 7 Rs))&&(a4 jp 4630511648 52076478484 it 0 0 6 Rt))&&(a4 xx 8650880 526400 511 0 0 3 Qg))&&((((a4 fg 5435822112 um du eh 0x248e3861 8 Qh)&&(a4 lp 67113122 587360581 fj eh 0x238e28a2 10 Qi))&&(a4 dk ib gw df fk 0x209248a38e3 11 Qj))&&(a4 dk ib gw df 32 32 11 Qk)))&&((((a4 ui 5435818016 34913388869 jt 2080 2210 7 Ql)&&(a4 jo 5704254496 52093258069 dd eh 0x259628a2 10 Qm))&&(a4 dk ib gw df 32 32 11 Qn))&&(a4 ni 268701696 21037056 511 0 0 4 Qo)))&&((((a4 ed 1082392704 36507748416 it 0 0 5 Qp)&&(a4 np 276824104 60806922256 jt 32 32 6 Qq))&&(a4 fp pe nv fj ia 0x258e59659638a2 10 Qr))&&(a4 dk ib gw df 32 32 11 Qs)))=true:=by decide +kernel
lemma n2:(((((((a4 ma 5704253472 52093255701 du dt 0x8e38e3861 8 Qt)&&(a4 jj 67112992 xi oi 2080 2080 5 Qu))&&(a4 ss 67112992 553797957 0x7ffffff 32 32 6 Qv))&&(a4 tv 1342181408 52093452305 jt dm 0x8a1861 6 Qw))&&((((a4 fp pe nv fj es 0x218a2924924924922 9 Qx)&&(a4 fp pe nv fj dp 0x8a2924924924922 9 Qy))&&(a4 gy 5704257536 17196728320 it 0 0 5 Ex))&&(a4 ec pg oc fv dm 0x861861 7 Ey)))&&((((a4 fa sy xu df dr vi 11 Ez)&&(a4 s4 68419584 153092928 oi 0 0 3 Fa))&&(a4 rd 336856064 157287232 du 2080 2208 6 Fb))&&(a4 dk ib gw df dp 0x9a69a69248618a2 11 Fc)))&&((((a4 gq 336594048 38273280 it 0 0 6 Fd)&&(a4 ew 1082392608 34359738369 255 0 0 4 Fe))&&(a4 ry 8650792 2097153 255 0 0 4 Ff))&&(a4 qk 1342182528 19377758272 du 2080 2080 6 Fg)))=true:=by decide +kernel
lemma n3:(((((((a4 fc xo xh cx dt 0x8e58a3922 9 Lc)&&(a4 fc xo xh cx es 0x259638e49249248a2 9 Ld))&&(a4 nq 5713952768 52097449984 du jm 0x228a0 7 Fh))&&(a4 pv 5713952800 52097450005 dg fk 0x238e49218a0 9 Fi))&&((((a4 rc 336859136 157401088 du 32 32 7 Fj)&&(a4 ef rh rv cx ee ms 9 Fk))&&(a4 ef rh rv cx ee ms 9 Fl))&&(a4 ef rh rv cx dp 0x8e48e4924924862 9 Fm)))&&((((a4 ow 336593928 140509972 du 2080 2210 7 Fn)&&(a4 et nh nl cx dm 0x8a3862 9 Fo))&&(a4 fh 1082392610 36507746305 it 0 0 6 Hf))&&(a4 ec pg oc fv jm 0x23861 8 Hg)))&&((((a4 et nh nl cx ee 0x8238a38e49249218a2 9 Le)&&(a4 et nh nl cx es 0x238a38e49249218a2 9 Lf))&&(a4 di fb fy cm 2080 2080 10 Fp))&&(a4 ql 8655912 6523473 dd 32 32 9 Fq)))=true:=by decide +kernel
lemma n4:(((((((a4 et nh nl cx ix 0x8229248e38e2 9 Fr)&&(a4 di fb fy cm 2080 2080 10 Fs))&&(a4 di fb fy cm 2080 2080 10 Ft))&&(a4 di fb fy cm 2080 2145 10 Fu))&&((((a4 di fb fy cm 32 33 10 Fv)&&(a4 di fb fy cm 32 33 10 Fw))&&(a4 di fb fy cm 32 33 10 Fx))&&(a4 ei jr iy dd jm 0x218a2 8 Fy)))&&((((a4 ei jr iy dd jm 0x23861 8 Fz)&&(a4 ei jr iy dd dm 0x8e3862 8 Ga))&&(a4 mv 277086248 694157329 du 2080 2274 7 He))&&(a4 ei jr iy dd eh 0x20863862 8 Li)))&&((((a4 ei jr iy dd eh 0x218628a2 8 Lj)&&(a4 fm os nj dd jm 0x228a2 9 Gb))&&(a4 ka 262282 2622017 it 32 34 7 Gc))&&(a4 fm os nj dd 32 33 9 Gd)))=true:=by decide +kernel
lemma n5:(((((((a4 fm os nj dd 32 33 9 Ge)&&(a4 fm os nj dd dt 0x9228e38e2 9 Gf))&&(a4 di fb fy cm dr jg 10 Gg))&&(a4 di fb fy cm dr jg 10 Gh))&&((((a4 di fb fy cm ep wp 10 Gi)&&(a4 su 336856192 191365952 o7 jm 0x21860 8 Gj))&&(a4 95703 5250 90453 jt 32 33 6 Gk))&&(a4 lu 1315970 4809045 dd dm 0x8628a1 8 Gl)))&&((((a4 dl ir gr cy lg xw 10 Gm)&&(a4 dl ir gr cy ee 0x9249249659618628a2 10 Gn))&&(a4 ej 1350829184 54279014464 dd eh 0x238e38a2 9 Go))&&(a4 dl ir gr cy 32 32 10 Gp)))&&((((a4 ii 4639949952 54262237440 cx dt 0x9218628a2 9 Gq)&&(a4 dl ir gr cy 32 32 10 Gr))&&(a4 dl ir gr cy 32 34 10 Gs))&&(a4 er vw uo du 32 32 6 Gt)))=true:=by decide +kernel
lemma n6:(((((((a4 mi 1082392576 43639635968 oi 0 0 3 Gu)&&(a4 ea jq jc dg ep wt 8 Gv))&&(a4 ea jq jc dg dm 0x8618a2 8 Gw))&&(a4 px 4639948800 52080672768 it 0 0 5 Gx))&&((((a4 uk 5378408480 34359738373 oi 32 32 4 Gy)&&(a4 er vw uo du 2080 2209 7 Gz))&&(a4 ea jq jc dg dm 0x8228a2 8 Ha))&&(a4 ea jq jc dg ep wr 8 Lk)))&&((((a4 ea jq jc dg dp 0x9249218a28a28a2 8 Ll)&&(a4 jb 1082392746 45099780673 cx fk 0x219218a28a0 8 Hb))&&(a4 uh 5445517312 34913388864 fv 32 32 4 Hc))&&(a4 dl ir gr cy dp 0x963924924961863 10 Hd)))&&((((a4 dy ld ks cy dm 0x8e28a3 11 Hh)&&(a4 dy ld ks cy dm 0x8e28a3 11 Hi))&&(a4 ec pg oc fv dm 0x8a38e1 8 Hj))&&(a4 fs vu 17196646720 it 2080 2210 7 Hk)))=true:=by decide +kernel
lemma n7:(((((((a4 ut 5704254592 19377684800 fv 32 32 8 Hl)&&(a4 dy ld ks cy fk 0x248e48628a2 11 Hm))&&(a4 dy ld ks cy dm 0x8e18a3 11 Hn))&&(a4 so 344982690 575146260 dg ju wh 9 Ho))&&((((a4 xy 1311744 4194624 511 0 0 4 Hp)&&(a4 dy ld ks cy ju wg 11 Hq))&&(a4 em vt ts fw qu qt 12 Hr))&&(a4 em vt ts fw rm rl 12 Hs)))&&((((a4 jd vv 34913533952 du 32 33 7 Ht)&&(a4 vz 9704480 4409685 dd dm 0x8a28e0 8 Hu))&&(a4 ya 1162 107024 it 0 0 4 Hv))&&(a4 qy 76812288 690143232 du 2080 2144 6 Hw)))&&((((a4 tz vv 43639816192 cx jm 0x23860 8 Hx)&&(a4 fr pd ob cm ep wq 10 Hy))&&(a4 fr pd ob cm lm ye 10 Hz))&&(a4 mb 5378412576 51544014869 cx dm 0x8e3860 8 Ia)))=true:=by decide +kernel
lemma n8:(((((((a4 pw 5378413600 51544017237 cm lg xv 10 Ib)&&(a4 lq 76812320 xi fv jm 0x21861 7 Ic))&&(a4 en lr ku dg dm 0x8a28e0 8 Id))&&(a4 fo pc nt cy ee 0x8649259618628a28a2 10 Ie))&&((((a4 el rg rb cx lm yf 9 If)&&(a4 el rg rb cx dt 0x861924922 9 Ig))&&(a4 el rg rb cx es 0x248e3924924924862 9 Ih))&&(a4 fo pc nt cy ee 0x8249259618628a28a2 10 Ii)))&&((((a4 fo pc nt cy ix 0x9249618a28a2 10 Ij)&&(a4 b3 ey fe cn dm 0x8e38e5 14 Ik))&&(a4 db dv dq cl 2080 2145 11 Il))&&(a4 ky 5378412672 36507904320 cx eh 0x228a28a2 9 Im)))&&((((a4 db dv dq cl ix 0x8a29249628a1 11 In)&&(a4 db dv dq cl 2080 2145 11 Io))&&(a4 db dv dq cl ia 0x259259628a38e1 11 Ip))&&(a4 db dv dq cl 32 32 11 Iq)))=true:=by decide +kernel
lemma n9:(((((((a4 ij 5713953792 52097452352 dg eh 0x239628a2 9 Ir)&&(a4 kv vx uc cm 32 32 10 Is))&&(a4 db dv dq cl 32 32 11 It))&&(a4 kv vx uc cm dm 0x8a28a2 9 Iu))&&((((a4 db dv dq cl fk 0x249a18a2924 11 Iv)&&(a4 db dv dq cl 32 32 11 Iw))&&(a4 db dv dq cl dt 0x9269258a3 11 Ix))&&(a4 db dv dq cl 32 33 11 Iy)))&&((((a4 db dv dq cl 32 33 11 Iz)&&(a4 db dv dq cl dn rq 11 Ja))&&(a4 b3 ey fe cn ia 0x228e38e4924925 14 Jb))&&(a4 dj gc fq cw dm 0x8e4925 13 Jc)))&&((((a4 xd 277090338 592125969 dd dt 0x8e4924862 9 Jd)&&(a4 uv vu 17196646741 du 32 32 7 Je))&&(a4 dj gc fq cw dt 0x9658e4965 13 Jf))&&(a4 ti 5704257568 52093468693 dd 32 32 9 Jg)))=true:=by decide +kernel
lemma o3:(((((((a4 dj gc fq cw dt 0x9a38e3924 13 Jh)&&(a4 dj gc fq cw 32 32 13 Ji))&&(a4 ue 5445517440 37094951232 cx 2080 2211 8 Jj))&&(a4 fr pd ob cm dt 0x924965862 10 Jk))&&((((a4 ug 5445521440 um 0xffffffffffffff 32 32 8 Jl)&&(a4 dj gc fq cw dp 0xa28a289249a68a5 13 Jm))&&(a4 15978300 9438248 6540052 fj dm 0x8e1860 8 Jn))&&(a4 en lr ku dg eh wi 8 Jo)))&&((((a4 en lr ku dg eh wi 8 Jp)&&(a4 en lr ku dg dm 0x8e18a3 8 Jq))&&(a4 dc eg dz cl es 0x249259628a28a2921 11 Jr))&&(a4 dc eg dz cl 2080 2146 11 Js)))&&((((a4 dc eg dz cl 2080 2145 11 Jt)&&(a4 14646775 9704610 4942165 cm fk 0x23924921861 10 Ju))&&(a4 dc eg dz cl 32 32 11 Jv))&&(a4 dc eg dz cl 32 32 11 Jw)))=true:=by decide +kernel
lemma m9:(((((((a4 dc eg dz cl 32 34 11 Jx)&&(a4 dc eg dz cl 32 33 11 Jy))&&(a4 dc eg dz cl 32 33 11 Jz))&&(a4 dc eg dz cl 32 34 11 Ka))&&((((a4 dc eg dz cl 32 33 11 Kb)&&(a4 dc eg dz cl ez vb 11 Kc))&&(a4 dj gc fq cw eb pa 13 Kd))&&(a4 uu 4630512770 19360907540 fv 32 32 8 Ke)))&&((((a4 qj 5704258560 17196728661 o7 32 32 9 Kf)&&(a4 b3 ey fe cn dp 0x8269a78a28a4925 14 Kg))&&(a4 de dw dx cm 2080 2145 10 Kh))&&(a4 de dw dx cm 32 32 10 Ki)))&&((((a4 de dw dx cm 32 33 10 Kj)&&(a4 de dw dx cm 32 33 10 Kk))&&(a4 de dw dx cm 32 33 10 Kl))&&(a4 wy 335545376 553650517 jt 32 32 7 Km)))=true:=by decide +kernel
lemma n0:(((((((a4 ex lx kr cx eh 0x238e2861 8 Kn)&&(a4 ex lx kr cx dm 0x8e1862 8 Ko))&&(a4 ex lx kr cx dt 0x8218618a2 8 Kp))&&(a4 ex lx kr cx dm 0x8e1862 8 Lg))&&((((a4 ex lx kr cx eh 0x238a28a2 8 Lh)&&(a4 rp 344981504 677380096 65535 32 32 5 Kq))&&(a4 de dw dx cm ia 0x208e49248618a2 10 Kr))&&(a4 de dw dx cm ix 0x9249659618a2 10 Ks)))&&((((a4 de dw dx cm 2080 2080 10 Kt)&&(a4 de dw dx cm 2080 2080 10 Ku))&&(a4 de dw dx cm 32 33 10 Kv))&&(a4 de dw dx cm 32 33 10 Kw)))&&((((a4 de dw dx cm dt 0x924965863 10 Kx)&&(a4 de dw dx cm se sd 10 Ky))&&(a4 de dw dx cm dm 0x8a28a2 10 Kz))&&(a4 de dw dx cm eu sl 10 La)))=true:=by decide +kernel
lemma Zv:(a4 b3 ey fe cn cv kg 14 Lb)=true:=by decide +kernel
lemma wX:(!t0 cn dp 0x8269a78a28a4925 14 (i8 b3 ey Kg bn))=true:=by decide +kernel
lemma T2:a6 pf 262152 2097729 255 0 0 4 [] Rr bg=true:=by decide +kernel
lemma s0:V pf bg 4:=e7 (G (G n1)) a5 T2
lemma s1:V vy bd 4:=U (G (G (G c5))) s0
lemma yT:a6 ft 1342177282 19377684497 oi 32 34 7 [] Rs bq=true:=by decide +kernel
lemma g2:V ft bq 7:=e7 (I (G n1)) (E (a3 (I (G (G c5))) s1) a5) yT
lemma yV:V 30064772892 bs 7:=U (F (G (G c5))) g2
lemma yW:V 104025 bs 7:=U (H (G (G c5))) g2
lemma Ru:V tw bk 7:=U (G (I (G c5))) g2
lemma yX:V 26843547225 bs 7:=U (I (I (G c5))) Ru
lemma yU:a6 jp 4630511648 52076478484 it 0 0 6 [] Rt ay=true:=by decide +kernel
lemma F5:V jp ay 6:=e7 (F (G n1)) a5 yU
lemma A5:V ev ay 6:=U (F (I (G c5))) F5
lemma T3:V je ay 6:=U (H (I (G c5))) A5
lemma Bx:V 37449 bg 4:=U (G (F (G c5))) s0
lemma S4:V vl bc 4:=U (I (F (G c5))) Bx
lemma By:V s5 bc 4:=U (F (F (G c5))) S4
lemma p8:V gb ay 4:=U (H (F (G c5))) By
lemma E8:V s7 ay 4:=U (G (H (G c5))) p8
lemma wY:a6 xx 8650880 526400 511 0 0 3 [] Qg X=true:=by decide +kernel
lemma Qz:a8 xx 3:=q1 (H (G n1)) a5 wY
lemma S5:a8 pb 3:=b4 (U (I (H (G c5))) (a1 Qz))
lemma Bz:a8 qh 3:=b4 (U (F (H (G c5))) (a1 S5))
set_option maxHeartbeats 0 in
lemma wZ:a6 fg 5435822112 um du eh 0x248e3861 8 [] Qh ay=true:=by decide +kernel
lemma A0:V fg ay 8:=e7 (G (I n1)) (E A5 (E T3 (E p8 (E E8 (E (Y 2047 Bz) a5))))) wZ
lemma S6:V oh bc 8:=U (H (H (G c5))) A0
lemma S7:V ek bc 6:=U (G (G (I c5))) A5
lemma Ca:V lf bc 6:=U (I (G (I c5))) S7
lemma xR:V 22548665664 bh 6:=U (F (G (I c5))) A5
lemma xS:V 117469632 bp 7:=U (H (G (I c5))) g2
lemma xT:V 117469191 bp 7:=U (G (I (I c5))) g2
lemma xU:V jj bp 7:=U (I (I (I c5))) g2
lemma Cb:V fu be 6:=U (F (I (I c5))) S7
lemma E9:V gz az 6:=U (H (I (I c5))) Cb
lemma xV:V gz bf 6:=U (G (F (I c5))) E9
lemma xW:V xz bi 6:=U (I (F (I c5))) E9
lemma xA:a6 lp 67113122 587360581 fj eh 0x238e28a2 10 [] Qi bp=true:=by decide +kernel
lemma Cc:V lp bp 10:=e7 (I (I n1)) (E xS (E xT (E xU (E (a3 (F (F (I c5))) xV) (E (a3 (H (F (I c5))) xW) a5))))) xA
lemma xX:V mo bs 10:=U (G (H (I c5))) Cc
lemma xB:a6 dk ib gw df fk 0x209248a38e3 11 [] Qj bs=true:=by decide +kernel
lemma xY:Z dk bs 11 []:=c0 (F (I n1)) (E yV (E yW (E yX (E (a3 (I (H (I c5))) S6) (E (a3 (I (H (I c5))) Ca) (E (a3 (F (H (I c5))) xR) (E xX a5))))))) xB
lemma Ra:V gm bw 10:=U (H (H (I c5))) Cc
lemma xC:a6 dk ib gw df 32 32 11 [4032] Qk bw=true:=by decide +kernel
lemma xZ:Z dk bw 11 [4032]:=c0 (H (I n1)) (E Ra a5) xC
lemma Rb:V ty bk 7:=U (G (G (F c5))) g2
lemma Cd:V py bk 7:=U (I (G (F c5))) Rb
lemma Rc:V va be 4:=U (F (G (F c5))) By
lemma Ce:V 1625 bc 4:=U (H (G (F c5))) Rc
lemma Rd:V 11012736 ay 4:=U (G (I (F c5))) Ce
lemma F0:V gu az 4:=U (I (I (F c5))) Rd
lemma p9:V fx az 4:=U (F (I (F c5))) F0
lemma S8:V nz bd 4:=U (H (I (F c5))) p9
lemma Re:V ul bd 4:=U (G (F (F c5))) F0
lemma xD:a6 ui 5435818016 34913388869 jt 2080 2210 7 [] Ql bk=true:=by decide +kernel
lemma yA:V ui bk 7:=e7 (G (F n1)) (E (a3 (I (F (F c5))) S8) (E (a3 (I (F (F c5))) Re) a5)) xD
lemma Cf:V qi bd 4:=U (F (F (F c5))) s0
lemma xE:a6 jo 5704254496 52093258069 dd eh 0x259628a2 10 [] Qm bk=true:=by decide +kernel
lemma Rf:V jo bk 10:=e7 (I (F n1)) (E Cd (E Ru (E yA (E (a3 (I (F (F c5))) S8) (E (a3 (I (F (F c5))) Cf) a5))))) xE
lemma Rg:V uq ci 10:=U (H (F (F c5))) Rf
lemma xF:a6 dk ib gw df 32 32 11 [4032,da] Qn ci=true:=by decide +kernel
lemma yB:Z dk ci 11 [4032,da]:=c0 (F (F n1)) (E Rg a5) xF
lemma u5:V gh ay 4:=U (G (H (F c5))) p8
lemma A3:V gi ay 4:=U (I (H (F c5))) u5
lemma xG:a6 ni 268701696 21037056 511 0 0 4 [] Qo az=true:=by decide +kernel
lemma K5:V ni az 4:=e7 (H (F n1)) a5 xG
lemma Cg:V qn bc 4:=U (F (H (F c5))) K5
lemma S9:V gv ay 4:=U (H (H (F c5))) Cg
lemma xH:a6 ed 1082392704 36507748416 it 0 0 5 [] Qp X=true:=by decide +kernel
lemma m6:a8 ed 5:=q1 (G (H n1)) a5 xH
lemma K6:a8 kf 5:=b4 (U (G (G (H c5))) (a1 m6))
lemma F1:a8 ka 5:=b4 (U (I (G (H c5))) (a1 K6))
lemma F2:a8 oy 5:=b4 (U (F (G (H c5))) (a1 F1))
lemma Ch:a8 sn 5:=b4 (U (H (G (H c5))) (a1 F2))
lemma xI:a6 np 276824104 60806922256 jt 32 32 6 [] Qq ay=true:=by decide +kernel
lemma Ci:V np ay 6:=e7 (I (H n1)) (E (Y 2047 Ch) a5) xI
lemma Rh:V tm bd 6:=U (G (I (H c5))) Ci
set_option maxHeartbeats 0 in
lemma xJ:a6 fp pe nv fj ia 0x258e59659638a2 10 [] Qr bk=true:=by decide +kernel
lemma yC:V fp bk 10:=e7 (F (H n1)) (E Cd (E Rb (E (a3 (I (I (H c5))) T3) (E (a3 (I (I (H c5))) A3) (E (a3 (I (F (F c5))) S8) (E (a3 (I (I (H c5))) S9) (E (a3 (I (F (F c5))) Cf) (E (a3 (I (F (F c5))) Rh) (E (a3 (I (I (H c5))) u5) a5))))))))) xJ
lemma Ri:V gm ch 10:=U (F (I (H c5))) yC
lemma xK:a6 dk ib gw df 32 32 11 [4032,da,cr] Qs ch=true:=by decide +kernel
lemma yD:Z dk ch 11 [4032,da,cr]:=c0 (H (H n1)) (E Ri a5) xK
lemma F3:V jx ay 4:=U (H (I (H c5))) p8
lemma xL:a6 ma 5704253472 52093255701 du dt 0x8e38e3861 8 [] Qt ay=true:=by decide +kernel
lemma T0:V ma ay 8:=e7 (G (G n2)) (E F5 (E A5 (E F3 (E u5 (E A3 (E p8 a5)))))) xL
lemma Cj:V sw be 8:=U (G (F (H c5))) T0
lemma yE:V ri be 8:=U (I (F (H c5))) A0
lemma Rj:V xj bc 8:=U (F (F (H c5))) T0
lemma Ck:V nm bg 8:=U (H (F (H c5))) Rj
lemma yF:V 112347 be 8:=U (G (H (H c5))) Ck
lemma F4:V s6 ay 4:=U (I (H (H c5))) u5
lemma Rk:V 3380 ay 4:=U (F (H (H c5))) p8
lemma T1:V 3185 ay 4:=U (H (H (H c5))) p8
lemma xM:a6 jj 67112992 xi oi 2080 2080 5 [] Qu ay=true:=by decide +kernel
lemma Cl:V jj ay 5:=e7 (I (G n2)) (E E8 (E p8 a5)) xM
lemma xN:a6 ss 67112992 553797957 0x7ffffff 32 32 6 [] Qv ay=true:=by decide +kernel
lemma Rl:V ss ay 6:=e7 (F (G n2)) (E Cl a5) xN
lemma Rm:V tn ay 6:=U (G (G (G e1))) Rl
lemma xO:a6 tv 1342181408 52093452305 jt dm 0x8a1861 6 [] Qw ay=true:=by decide +kernel
lemma yG:V tv ay 6:=e7 (H (G n2)) (E F3 (E F4 (E A3 (E (Y 2047 Bz) a5)))) xO
lemma Rn:V tx ay 6:=U (I (G (G e1))) yG
lemma xP:a6 fp pe nv fj es 0x218a2924924924922 9 [] Qx bk=true:=by decide +kernel
lemma yH:Z fp bk 9 []:=c0 (G (I n2)) (E (a3 (I (I (H c5))) T3) (E (a3 (I (I (H c5))) F4) (E (a3 (I (I (H c5))) Rk) (E (a3 (I (I (H c5))) T1) (E (a3 (I (I (H c5))) u5) (E (a3 (I (I (H c5))) A3) (E (a3 (I (I (H c5))) E8) (E (a3 (I (I (H c5))) S9) (E (a3 (I (I (H c5))) Rm) (E (a3 (I (I (H c5))) Rn) (E Cd a5))))))))))) xP
set_option maxHeartbeats 0 in
lemma xQ:a6 fp pe nv fj dp 0x8a2924924924922 9 [cr] Qy ay=true:=by decide +kernel
lemma yI:Z fp ay 9 [cr]:=c0 (I (I n2)) (E T3 (E F4 (E Rk (E T1 (E u5 (E A3 (E E8 (E S9 (E Rm (E Rn a5)))))))))) xQ
lemma yJ:Z fp ay 9 []:=c8 cr (F (G (G e1))) yH (c7 (H (G (G e1))) yI)
lemma Ro:V fp ay 9:=k6 yJ
lemma Rp:V mo bc 9:=U (G (I (G e1))) Ro
lemma Cm:V gm bc 9:=U (I (I (G e1))) Rp
lemma yK:V gm be 9:=U (F (I (G e1))) Cm
lemma yL:V 251720655 be 9:=U (H (I (G e1))) Cm
lemma yM:V jl be 6:=U (G (F (G e1))) A5
lemma K7:V ik aN 6:=U (I (F (G e1))) A5
lemma yN:V 79059 be 6:=U (F (F (G e1))) K7
lemma Rq:V xk bc 4:=U (H (F (G e1))) Cg
lemma A4:V pu aN 4:=U (G (H (G e1))) u5
lemma yO:V 318844928 be 4:=U (I (H (G e1))) A4
lemma yP:V 117469184 be 4:=U (F (H (G e1))) p9
lemma yQ:V pu be 4:=U (H (H (G e1))) A4
lemma yR:V 104000 be 4:=U (G (G (I e1))) A4
lemma yS:V 102425 be 4:=U (I (G (I e1))) S4
lemma gQ:V 77843 be 4:=U (F (G (I e1))) S4
lemma gR:V 29120 be 4:=U (H (G (I e1))) A4
lemma gS:V 45760 be 4:=U (G (I (I e1))) Rc
lemma Lp:V 45067 be 4:=U (I (I (I e1))) Rq
lemma Zw:a6 gy 5704257536 17196728320 it 0 0 5 [] Ex X=true:=by decide +kernel
lemma Y8:a8 gy 5:=q1 (F (I n2)) a5 Zw
lemma O6:a8 fh 5:=b4 (U (F (I (I e1))) (a1 Y8))
lemma gT:a8 vk 5:=b4 (U (H (I (I e1))) (a1 O6))
lemma Y9:a8 fu 5:=b4 (U (G (F (I e1))) (a1 F1))
lemma gU:a8 oa 5:=b4 (U (I (F (I e1))) (a1 Y9))
lemma Zx:a6 ec pg oc fv dm 0x861861 7 [] Ey X=true:=by decide +kernel
lemma D9:a8 ec 7:=q1 (H (I n2)) (E gT (E gU (E O6 (E m6 a5)))) Zx
lemma q5:a8 gn 7:=b4 (U (F (F (I e1))) (a1 D9))
lemma H3:a8 ov 7:=b4 (U (H (F (I e1))) (a1 q5))
def Ep:List J:=[⟨31,0x3fff80000007ff,0x1830c0c1c00004102100e7,0x3fff8000000718,0x1830c0c1ffff8410210718,0x1830c0c1c0000410210000,wu,0,wu,0x1040001040000001001041040⟩,⟨1984,0x3fffc00000001ff800,0xe0c30000018380204e3900,0x3fffc000000011c000,0xe0c33fffc183802051c100,0xe0c3000001838020400100,wn,0,wn,0x1001040001040001041041041⟩,⟨0x1f000,0xfc0000000000fe00000,0x70700070e0e1c0847904208,0xfc00000000008600000,0x7070fc70e0e1c0848704208,0x70700070e0e1c0840104208,vr,0,vr,0x41041041041041041041041⟩,⟨0x1f000000,0x7fff0000000007ff0000000,0xc383030607388008410,0x7fff0000000000c70000000,0x7fffc383030600c78008410,0xc383030600008008410,wj,0,wj,0x1000000000001040041040041⟩,⟨0x2002082,0x3fc07f800000f81f,0x1010411002200210080c018,0x3fc07f8000003807,0x10104113fe27fa100803807,0x10104110022002100800000,0x41040000000040000,0,0x41040000000040000,0x1041041000001041041001041⟩,⟨0x4004104,0x7f00000000003f0000000,0x25001428285050071041042,0x7f0000000000380000000,0x257f1428285050381041042,0x25001428285050001041042,wm,0,wm,0x1000040000041000001040001⟩,⟨0x8008208,0x3f8000000007e0,0x4828a2424004a4202082700,0x3f8000000000e0,0x4828a24243fca42020820e0,0x4828a2424004a4202082000,yc,0,yc,0x1041000041000000001041000⟩,⟨0x10010410,0x7f8003fc000007c001f0000,0x420800908100c04110084,0x7f8003fc0000070000e0000,0x7fc20bfc9081070040e0084,0x420800908100004000084,wl,0,wl,0x1000001041040041040041041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Yv:Ep=i8 fa sy Ez be:=by rfl
noncomputable abbrev Zk:=u6 fa sy xu df dr
abbrev Y0:=l7 df dr vi 11 [] fa Ep
abbrev X7:=Y0.flatMap (fun s=>k5 fa df dr 10 (true,s))
noncomputable abbrev X5:=v7 fa sy xu df dr 10
set_option maxHeartbeats 0 in
lemma Xl:(X7.take 34).all (X5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xm:(X7.drop 34).all (X5)=true:=by decide +kernel
lemma Zd:X7.all (X5)=true:=t5 Xl Xm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:Y0.all (Zk 11)=true:=A6 fa sy xu df dr 8 Y0 (by decide +kernel) Zd
lemma B4:V fa be 11:=Th Yv (G (F n2)) (E Cj (E yE (E yF (E yK (E yL (E yM (E yN (E yO (E yP (E yQ (E yR (E yS (E gQ (E gR (E gS (E Lp (E (Y 4031 H3) a5))))))))))))))))) Zy
lemma gV:V dk bg 11:=U (G (H (I e1))) B4
lemma gW:Z dk ck 11 [4032,da,ct,cr]:=Y7 [4032,da,ct,cr] (a3 (I (H (I e1))) gV)
lemma H4:V md ay 8:=U (F (H (I e1))) A0
lemma gX:V 30534534940 bc 8:=U (H (H (I e1))) H4
lemma gY:V 30534533148 bc 6:=U (G (G (F e1))) F5
lemma gZ:V 30064771100 bc 4:=U (I (G (F e1))) u5
lemma Lq:V ur bc 4:=U (F (G (F e1))) Ce
lemma Lr:a8 fs 5:=b4 (U (H (G (F e1))) (a1 Y8))
lemma y8:a8 gg 5:=b4 (U (G (I (F e1))) (a1 Lr))
lemma Zz:a6 s4 68419584 153092928 oi 0 0 3 [] Fa X=true:=by decide +kernel
lemma Ls:a8 s4 3:=q1 (I (F n2)) a5 Zz
lemma aA:a6 rd 336856064 157287232 du 2080 2208 6 [] Fb X=true:=by decide +kernel
lemma Z0:a8 rd 6:=q1 (F (F n2)) (E y8 (E Ls a5)) aA
def Eq:List J:=[⟨29,0x1f800000007f,0x1818181830600421082087,0x1f8000000078,0x18181818307f84210820f8,0x1818181830600421082080,0,0,0,0x41041041041041⟩,⟨1856,0xfe00000001f80,0x6060e060c0018840104708,0xfe00000001880,0x6060e060cfe18840105888,0x6060e060c0018840104008,0x40041041000040,0,0x40041041000040,0x1000000041001⟩,⟨0x1d000,0x7f000000007e000,0x18383018001861002238810,0x7f0000000046000,0x183830187f1861002246810,0x18383018001861002200810,0x41041041000001,0,0x41041041000001,0x41040⟩,⟨0x1d000000,0x7fff80000001ff80000,0x6040000010608008cc40020,0x7fff800000013380000,0x60407fff9060800933c0020,0x60400000106080080040020,0x41001000001000,0,0x41001000001000,0x40041040041⟩,⟨0x740000000,0x7fff8000000007fe0000000,0x4060608106310001040,0x7fff8000000001ce0000000,0x7fffc060608101cf0001040,0x4060608100010001040,0x1040000040000,0,0x1040000040000,0x40001041001041⟩,⟨0x41001041,0x7f80007f00003e007e000,0x228002828022880e4446101,0x7f80007f0000300038000,0x22ff8282ff2288304438101,0x22800282802288004400101,0x1001000001,0,0x1001000001,0x41040040041040⟩,⟨0x104004104,0x7f80007f800007c00f80000,0xa9500050c31c00388202,0x7f80007f800006000c00000,0x7f8a957f850c36000c08202,0xa9500050c30000008202,0x41000000000000,0,0x41000000000000,0x41041041041⟩,⟨0x410010410,0x7f8000fe0001f001f80,0x11210051420144213021884,0x7f8000fe0000c000700,0x11217fd142ff4420c020704,0x11210051420144200020004,0x40040000040,0,0x40040000040,0x41001001041001⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Yw:Eq=i8 dk ib Fc bc:=by rfl
noncomputable abbrev Zl:=u6 dk ib gw df dp
abbrev Y1:=l7 df dp 0x9a69a69248618a2 11 [63,4032,da,ct,cr] dk Eq
abbrev O2:=Y1.flatMap (fun s=>k5 dk df dp 10 (true,s))
noncomputable abbrev N9:=v7 dk ib gw df dp 10
set_option maxHeartbeats 0 in
lemma Xn:(O2.take 8).all (N9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xo:((O2.drop 8).take 6).all (N9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xp:(O2.drop 14).all (N9)=true:=by decide +kernel
lemma Ze:O2.all (N9)=true:=t5 Xn (i4 Xo Xp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:Y1.all (Zl 11)=true:=A6 dk ib gw df dp 8 Y1 (by decide +kernel) Ze
lemma hB:Z dk bc 11 [63,4032,da,ct,cr]:=F6 Yw (H (F n2)) (E gX (E S6 (E Rp (E Cm (E gY (E S7 (E gZ (E By (E Ce (E Lq a5)))))))))) aB
lemma hC:Z dk bc 11 [4032,da,ct,cr]:=c8 63 (I (I (F e1))) gW (c7 (F (I (F e1))) hB)
lemma hE:Z dk bc 11 [4032,da,cr]:=c8 ct (H (I (F e1))) yD (c7 (G (F (F e1))) hC)
lemma hG:Z dk bc 11 [4032,da]:=c8 cr (I (F (F e1))) yB (c7 (F (F (F e1))) hE)
lemma hH:Z dk bc 11 [4032]:=c8 da (H (F (F e1))) xZ (c7 (G (H (F e1))) hG)
lemma hJ:Z dk bc 11 []:=c8 4032 (I (H (F e1))) xY (c7 (F (H (F e1))) hH)
lemma O7:V dk bc 11:=k6 hJ
lemma Lt:V nf bc 11:=U (H (H (F e1))) O7
lemma Z1:V fa bi 11:=U (G (G (H e1))) Lt
lemma hO:Z b3 (B 3067) 14 (B 3067):=f7 f5 f8 (I (G (H e1))) (a3 (F (G (H e1))) Z1)
lemma hQ:Z b3 bp 14 bp:=f7 f5 f8 (H (G (H e1))) Cc
lemma hU:Z b3 (B 4027) 14 (B 4027):=f7 f5 f8 (G (I (H e1))) (a3 (I (I (H e1))) B4)
lemma hV:Z b3 (B 3963) 14 (B 3963):=f7 f5 f8 (F (I (H e1))) (a3 (H (I (H e1))) Z1)
lemma hW:Z b3 bw 14 bw:=f7 f5 f8 (G (F (H e1))) Ra
lemma hX:V 57797729653 ay 11:=U (I (F (H e1))) O7
lemma hY:Z b3 (B 2043) 14 (B 2043):=f7 f5 f8 (F (F (H e1))) (a3 (H (F (H e1))) hX)
lemma hZ:Z b3 bi 14 bi:=f7 f5 f8 (G (H (H e1))) Z1
lemma Z2:V ji ay 6:=U (I (H (H e1))) F5
lemma aC:a6 gq 336594048 38273280 it 0 0 6 [] Fd bf=true:=by decide +kernel
lemma O8:V gq bf 6:=e7 (G (H n2)) a5 aC
lemma y9:V fz ay 6:=U (F (H (H e1))) O8
lemma aD:a6 ew 1082392608 34359738369 255 0 0 4 [] Fe be=true:=by decide +kernel
lemma Lu:V ew be 4:=e7 (I (H n2)) a5 aD
lemma u8:V ew ay 4:=U (H (H (H e1))) Lu
lemma B5:V jk ay 4:=U (G (G (G b9))) u8
lemma aE:a6 ry 8650792 2097153 255 0 0 4 [] Ff bc=true:=by decide +kernel
lemma Z3:V ry bc 4:=e7 (F (H n2)) a5 aE
lemma Lv:V 3250 ay 4:=U (I (G (G b9))) Z3
lemma E0:V gk ay 4:=U (F (G (G b9))) Lv
lemma z3:a8 mr 5:=b4 (U (H (G (G b9))) (a1 F2))
lemma Z4:a8 oz 5:=b4 (U (G (I (G b9))) (a1 F2))
lemma m2:a8 ds 5:=b4 (U (I (I (G b9))) (a1 m6))
lemma B6:a8 eo 5:=b4 (U (F (I (G b9))) (a1 m2))
lemma B7:a8 jl 5:=b4 (U (H (I (G b9))) (a1 B6))
lemma Z5:a8 sr 3:=b4 (U (G (F (G b9))) (a1 Bz))
lemma iA:a8 2883595 3:=b4 (U (I (F (G b9))) (a1 Z5))
lemma Z6:a8 qe 3:=b4 (U (F (F (G b9))) (a1 iA))
lemma aG:a6 qk 1342182528 19377758272 du 2080 2080 6 [] Fg X=true:=by decide +kernel
lemma Lw:a8 qk 6:=q1 (H (H n2)) (E B7 (E B6 a5)) aG
lemma iB:a8 835132480 6:=b4 (U (H (F (G b9))) (a1 Lw))
lemma iC:a8 834931825 6:=b4 (U (G (H (G b9))) (a1 iB))
lemma Lx:a8 qo 3:=b4 (U (I (H (G b9))) (a1 Z6))
lemma I6:a8 ol 5:=b4 (U (F (H (G b9))) (a1 Lr))
lemma gE:a6 fc xo xh cx dt 0x8e58a3922 9 [] Lc bR=true:=by decide +kernel
lemma wL:Z fc bR 9 []:=c0 (G (G n3)) (E (a3 (H (H (G b9))) Z2) (E (a3 (H (H (G b9))) T1) (E (Y 2045 z3) (E (Y 2045 iC) (E (Y 2045 Lx) (E (Y 2045 I6) a5)))))) gE
set_option maxHeartbeats 0 in
lemma gF:a6 fc xo xh cx es 0x259638e49249248a2 9 [4032] Ld ay=true:=by decide +kernel
lemma wM:Z fc ay 9 [4032]:=c0 (I (G n3)) (E Z2 (E y9 (E B5 (E p8 (E E0 (E T1 (E F3 (E (Y 2047 z3) (E (Y 2047 Z4) (E (Y 2047 Lx) (E (Y 2047 Z5) a5))))))))))) gF
lemma wN:Z fc ay 9 []:=c8 4032 (G (G (I b9))) wL (c7 (F (H (F e1))) wM)
lemma O9:V fc ay 9:=k6 wN
lemma E1:V ds az 6:=U (I (G (I b9))) E9
lemma w5:V jz az 4:=U (F (G (I b9))) u8
lemma P0:V ip az 4:=U (H (G (I b9))) w5
lemma Z7:V gk az 4:=U (G (I (I b9))) w5
lemma aH:a6 nq 5713952768 52097449984 du jm 0x228a0 7 [] Fh az=true:=by decide +kernel
lemma Z8:V nq az 7:=e7 (F (G n3)) (E E1 (E P0 (E Z7 a5))) aH
lemma Ly:V er ay 7:=U (I (I (I b9))) Z8
lemma z4:a8 ga 5:=b4 (U (F (I (I b9))) (a1 F2))
lemma aI:a6 pv 5713952800 52097450005 dg fk 0x238e49218a0 9 [] Fi ay=true:=by decide +kernel
lemma Lz:V pv ay 9:=e7 (H (G n3)) (E T0 (E y9 (E Ly (E E0 (E u8 (E (Y 2047 m2) (E (Y 2047 z4) a5))))))) aI
lemma B8:V fl az 6:=U (H (I (I b9))) O8
lemma aJ:a6 rc 336859136 157401088 du 32 32 7 [] Fj az=true:=by decide +kernel
lemma Z9:V rc az 7:=e7 (G (I n3)) (E B8 a5) aJ
lemma Ma:V xm az 7:=U (G (F (I b9))) Z9
lemma H5:V lw az 4:=U (I (F (I b9))) Lv
lemma Aa:V s9 az 4:=U (F (F (I b9))) p9
lemma H6:V ox az 4:=U (H (F (I b9))) w5
lemma w6:a8 ie 5:=b4 (U (G (H (I b9))) (a1 B6))
lemma P1:V ig bj 8:=U (I (H (I b9))) A0
lemma aK:a6 ef rh rv cx ee ms 9 [] Fk cf=true:=by decide +kernel
lemma iD:Z ef cf 9 []:=c0 (I (I n3)) (E (a3 (F (H (I b9))) B8) (E (a3 (F (H (I b9))) Ma) (E (Y 3951 q5) (E (a3 (F (H (I b9))) p9) (E (a3 (F (H (I b9))) H5) (E (a3 (F (H (I b9))) Aa) (E (a3 (F (H (I b9))) H6) (E (a3 (F (H (I b9))) w5) (E (Y 3951 B7) (E (a3 (F (H (I b9))) K5) (E (Y 3951 w6) (E (a3 (H (H (I b9))) P1) a5)))))))))))) aK
lemma aL:a6 ef rh rv cx ee ms 9 [cz] Fl cc=true:=by decide +kernel
lemma iE:Z ef cc 9 [cz]:=c0 (F (I n3)) (E (a3 (G (G (F b9))) B8) (E (a3 (G (G (F b9))) Ma) (E (Y 4015 q5) (E (a3 (G (G (F b9))) p9) (E (a3 (G (G (F b9))) H5) (E (a3 (G (G (F b9))) Aa) (E (a3 (G (G (F b9))) H6) (E (a3 (G (G (F b9))) w5) (E (Y 4015 B7) (E (a3 (G (G (F b9))) K5) (E (Y 4015 w6) (E (a3 (I (G (F b9))) Cj) a5)))))))))))) aL
set_option maxHeartbeats 0 in
lemma aM:a6 ef rh rv cx dp 0x8e48e4924924862 9 [cq,cz] Fm az=true:=by decide +kernel
lemma iF:Z ef az 9 [cq,cz]:=c0 (H (I n3)) (E B8 (E (Y 4079 q5) (E p9 (E H5 (E Aa (E H6 (E w5 (E (Y 4079 B7) (E K5 (E (Y 4079 w6) a5)))))))))) aM
lemma iG:Z ef az 9 [cz]:=c8 cq (F (G (F b9))) iE (c7 (H (G (F b9))) iF)
lemma iH:Z ef az 9 []:=c8 cz (G (I (F b9))) iD (c7 (I (I (F b9))) iG)
lemma Ab:V ef az 9:=k6 iH
lemma P2:V iz ay 9:=U (F (I (F b9))) Ab
lemma Mb:V lz ay 9:=U (H (I (F b9))) P2
lemma Ac:V iv az 6:=U (G (F (F b9))) K7
lemma Mc:V xn az 6:=U (I (F (F b9))) B8
lemma iI:V 201327372 az 4:=U (F (F (F b9))) p9
lemma P3:V re az 4:=U (H (F (F b9))) p9
lemma aO:a6 ow 336593928 140509972 du 2080 2210 7 [] Fn az=true:=by decide +kernel
lemma P4:V ow az 7:=e7 (G (F n3)) (E iI (E P3 a5)) aO
lemma Md:V xr az 4:=U (G (H (F b9))) H5
lemma Me:V xq az 4:=U (I (H (F b9))) p9
lemma w7:a8 mu 5:=b4 (U (F (H (F b9))) (a1 K6))
lemma z5:a8 la 5:=b4 (U (H (H (F b9))) (a1 w7))
lemma Ad:a8 sv 5:=b4 (U (G (G (H b9))) (a1 K6))
lemma H7:a8 ou 6:=b4 (U (I (G (H b9))) (a1 Z0))
lemma P5:a8 gq 5:=b4 (U (F (G (H b9))) (a1 y8))
lemma Mf:a8 xl 5:=b4 (U (H (G (H b9))) (a1 P5))
lemma aP:a6 et nh nl cx dm 0x8a3862 9 [] Fo br=true:=by decide +kernel
lemma iJ:Z et br 9 []:=c0 (I (F n3)) (E (a3 (G (I (H b9))) Ac) (E (a3 (G (I (H b9))) P4) (E (Y 3823 z5) (E (a3 (I (I (H b9))) O8) a5)))) aP
lemma Nk:V 13110450 ay 6:=U (F (I (H b9))) y9
lemma lM:V vk aF 6:=U (H (I (H b9))) Nk
lemma cI:a6 fh 1082392610 36507746305 it 0 0 6 [] Hf bl=true:=by decide +kernel
lemma Nl:V fh bl 6:=e7 (F (F n3)) a5 cI
lemma Ay:V lc aF 4:=U (G (F (H b9))) F0
lemma cJ:a6 ec pg oc fv jm 0x23861 8 [] Hg bl=true:=by decide +kernel
lemma Az:V ec bl 8:=e7 (H (F n3)) (E (a3 (I (F (H b9))) lM) (E Nl (E (a3 (I (F (H b9))) Ay) a5))) cJ
lemma Nm:V gp bt 8:=U (F (F (H b9))) Az
lemma gG:a6 et nh nl cx ee 0x8238a38e49249218a2 9 [cs] Le bt=true:=by decide +kernel
lemma wO:Z et bt 9 [cs]:=c0 (G (H n3)) (E (a3 (H (F (H b9))) Ac) (E (a3 (H (F (H b9))) Mc) (E (a3 (H (F (H b9))) P4) (E (a3 (H (F (H b9))) Md) (E (a3 (H (F (H b9))) Me) (E (a3 (H (F (H b9))) P3) (E (a3 (H (F (H b9))) H6) (E (Y 3055 z5) (E (Y 3055 Ad) (E (Y 3055 H7) (E (Y 3055 Mf) (E Nm a5)))))))))))) gG
set_option maxHeartbeats 0 in
lemma gH:a6 et nh nl cx es 0x238a38e49249218a2 9 [cs,co] Lf az=true:=by decide +kernel
lemma wP:Z et az 9 [cs,co]:=c0 (I (H n3)) (E Ac (E Mc (E P4 (E Md (E Me (E P3 (E H6 (E (Y 4079 z5) (E (Y 4079 Ad) (E (Y 4079 H7) (E (Y 4079 Mf) a5))))))))))) gH
lemma iK:Z et az 9 [cs]:=c8 co (G (H (H b9))) wO (c7 (I (H (H b9))) wP)
lemma iL:Z et az 9 []:=c8 cs (F (H (H b9))) iJ (c7 (H (H (H b9))) iK)
lemma Mg:V et az 9:=k6 iL
lemma Mh:V rf bf 9:=U (G (G (G c9))) Mg
lemma Mi:V ef bf 9:=U (I (G (G c9))) Ab
lemma aQ:a6 di fb fy cm 2080 2080 10 [] Fp bf=true:=by decide +kernel
lemma iM:Z di bf 10 []:=c0 (F (H n3)) (E Mh (E Mi a5)) aQ
lemma Ae:V js aN 8:=U (F (G (G c9))) A0
lemma aR:a6 ql 8655912 6523473 dd 32 32 9 [] Fq aN=true:=by decide +kernel
lemma iN:V ql aN 9:=e7 (H (H n3)) (E Ae a5) aR
lemma iO:V ng be 9:=U (H (G (G c9))) iN
lemma iP:a8 kx 5:=b4 (U (G (I (G c9))) (a1 K6))
lemma Af:V sx bf 4:=U (I (I (G c9))) u8
lemma Mj:V xt bf 4:=U (F (I (G c9))) Rq
lemma Ag:V gl ay 6:=U (H (I (G c9))) A5
lemma H8:V kx bc 6:=U (G (F (G c9))) Ag
lemma Ah:V iv bf 6:=U (I (F (G c9))) H8
lemma iQ:V 7866270 bf 8:=U (F (F (G c9))) Rj
lemma aS:a6 et nh nl cx ix 0x8229248e38e2 9 [] Fr bf=true:=by decide +kernel
lemma iR:V et bf 9:=e7 (G (G n4)) (E O8 (E (Y 3839 iP) (E (Y 3839 z5) (E (Y 3839 Ad) (E Af (E Mj (E Ah (E iQ a5)))))))) aS
lemma Mk:V et bg 9:=U (H (F (G c9))) iR
lemma iS:V ef be 9:=U (G (H (G c9))) Mk
lemma aT:a6 di fb fy cm 2080 2080 10 [cs] Fs be=true:=by decide +kernel
lemma iT:Z di be 10 [cs]:=c0 (I (G n4)) (E iO (E iS a5)) aT
lemma iU:V 13581555 bg 9:=U (I (H (G c9))) P2
lemma Ml:V rf aN 9:=U (F (H (G c9))) iU
lemma Ai:V ef aN 9:=U (H (H (G c9))) Mg
lemma aU:a6 di fb fy cm 2080 2080 10 [cq,cs] Ft aN=true:=by decide +kernel
lemma iV:Z di aN 10 [cq,cs]:=c0 (F (G n4)) (E Ml (E Ai a5)) aU
lemma iW:V nm bj 8:=U (G (G (I c9))) S6
lemma aV:a6 di fb fy cm 2080 2145 10 [cq,cs,co] Fu bj=true:=by decide +kernel
lemma iX:Z di bj 10 [cq,cs,co]:=c0 (H (G n4)) (E iW (E P1 a5)) aV
lemma Mm:V ig bh 8:=U (I (G (I c9))) Ck
lemma aW:a6 di fb fy cm 32 33 10 [cq,cz,cs,co] Fv bh=true:=by decide +kernel
lemma iY:Z di bh 10 [cq,cz,cs,co]:=c0 (G (I n4)) (E Mm a5) aW
lemma B9:V fd az 8:=U (F (G (I c9))) T0
lemma iZ:V ri bi 8:=U (H (G (I c9))) B9
lemma aX:a6 di fb fy cm 32 33 10 [4032,cq,cz,cs,co] Fw bi=true:=by decide +kernel
lemma jA:Z di bi 10 [4032,cq,cz,cs,co]:=c0 (I (I n4)) (E iZ a5) aX
lemma aY:a6 di fb fy cm 32 33 10 [4032,da,cq,cz,cs,co] Fx bg=true:=by decide +kernel
lemma jB:Z di bg 10 [4032,da,cq,cz,cs,co]:=c0 (F (I n4)) (E Ck a5) aY
lemma P6:a8 gp 7:=b4 (U (G (I (I c9))) (a1 q5))
lemma Aj:a8 gx 7:=b4 (U (I (I (I c9))) (a1 q5))
lemma w8:a8 gf 7:=b4 (U (F (I (I c9))) (a1 Aj))
lemma z6:a8 ff 5:=b4 (U (H (I (I c9))) (a1 O6))
lemma P7:a8 sc 6:=b4 (U (G (F (I c9))) (a1 H7))
lemma w9:a8 im 6:=b4 (U (I (F (I c9))) (a1 P7))
lemma Mn:a8 ub 3:=b4 (U (F (F (I c9))) (a1 Z6))
lemma H9:a8 mj 6:=b4 (U (H (F (I c9))) (a1 w9))
lemma jC:a8 61218226233 6:=b4 (U (G (H (I c9))) (a1 H9))
lemma Ak:V ff be 6:=U (I (H (I c9))) y9
lemma aZ:a6 ei jr iy dd jm 0x218a2 8 [] Fy be=true:=by decide +kernel
lemma jD:Z ei be 8 []:=c0 (H (I n4)) (E (Y 4031 m2) (E (Y 4031 z4) (E Ak a5))) aZ
lemma bA:a6 ei jr iy dd jm 0x23861 8 [cq] Fz az=true:=by decide +kernel
lemma jE:Z ei az 8 [cq]:=c0 (G (F n4)) (E (Y 4079 w9) (E E1 (E P3 a5))) bA
lemma bB:a6 ei jr iy dd dm 0x8e3862 8 [ct,cq] Ga bc=true:=by decide +kernel
lemma jF:Z ei bc 8 [ct,cq]:=c0 (I (F n4)) (E (Y 3583 Ch) (E (Y 3583 w9) (E Lq (E Z3 a5)))) bB
lemma cH:a6 mv 277086248 694157329 du 2080 2274 7 [] He ay=true:=by decide +kernel
lemma I8:V mv ay 7:=e7 (F (F n4)) (E F3 (E (Y 2047 Z5) a5)) cH
lemma gK:a6 ei jr iy dd eh 0x20863862 8 [ct,cq,dh] Li ay=true:=by decide +kernel
lemma wS:Z ei ay 8 [ct,cq,dh]:=c0 (H (F n4)) (E (Y 2047 m2) (E (Y 2047 w9) (E A3 (E Ci (E I8 a5))))) gK
lemma gL:a6 ei jr iy dd eh 0x218628a2 8 [ct,cq,dh,cp] Lj X=true:=by decide +kernel
lemma wT:Z ei X 8 [ct,cq,dh,cp]:=c0 (G (H n4)) (E (a1 m2) (E (a1 Ch) (E (a1 z4) (E (a1 w9) (E (a1 jC) a5))))) gL
lemma jG:Z ei X 8 [ct,cq,dh]:=c8 cp (F (H (I c9))) wS (c7 (H (H (I c9))) wT)
lemma jH:Z ei X 8 [ct,cq]:=c8 dh (G (G (F c9))) jF (c7 (I (G (F c9))) jG)
lemma jI:Z ei X 8 [cq]:=c8 ct (F (G (F c9))) jE (c7 (H (G (F c9))) jH)
lemma jJ:Z ei X 8 []:=c8 cq (G (I (F c9))) jD (c7 (I (I (F c9))) jI)
lemma Mo:a8 ei 8:=b4 (k6 jJ)
lemma z7:a8 kz 8:=b4 (U (F (I (F c9))) (a1 Mo))
lemma Al:a8 ng 8:=b4 (U (H (I (F c9))) (a1 z7))
lemma Am:a8 s8 5:=b4 (U (G (F (F c9))) (a1 w7))
lemma P8:a8 vm 5:=b4 (U (I (F (F c9))) (a1 w7))
lemma u9:a8 ik 5:=b4 (U (F (F (F c9))) (a1 m2))
lemma C0:a8 lv 5:=b4 (U (H (F (F c9))) (a1 m2))
lemma An:a8 s2 5:=b4 (U (G (H (F c9))) (a1 w7))
lemma z8:a8 iw 5:=b4 (U (I (H (F c9))) (a1 An))
lemma P9:V eo bd 6:=U (F (H (F c9))) Cb
lemma jK:V iw bh 6:=U (H (H (F c9))) P9
lemma Mp:V kf bf 6:=U (G (G (H c9))) H8
lemma bC:a6 fm os nj dd jm 0x228a2 9 [] Gb ca=true:=by decide +kernel
lemma jL:Z fm ca 9 []:=c0 (I (H n4)) (E (a3 (I (G (H c9))) Ah) (E (a3 (F (G (H c9))) jK) (E (a3 (I (G (H c9))) Mp) a5))) bC
lemma jM:V pf aF 4:=U (H (G (H c9))) S4
lemma bD:a6 ka 262282 2622017 it 32 34 7 [] Gc cb=true:=by decide +kernel
lemma Q0:V ka cb 7:=e7 (F (H n4)) (E (a3 (G (I (H c9))) jM) a5) bD
lemma jN:V iv br 7:=U (I (I (H c9))) Q0
lemma bE:a6 fm os nj dd 32 33 9 [4032] Gd br=true:=by decide +kernel
lemma jO:Z fm br 9 [4032]:=c0 (H (H n4)) (E jN a5) bE
lemma jP:V kf bz 7:=U (F (I (H c9))) Q0
lemma bF:a6 fm os nj dd 32 33 9 [4032,ct] Ge bz=true:=by decide +kernel
lemma jQ:Z fm bz 9 [4032,ct]:=c0 (G (G n5)) (E jP a5) bF
lemma t4:a8 ek 5:=b4 (U (H (I (H c9))) (a1 F2))
lemma x0:a8 kb 5:=b4 (U (G (F (H c9))) (a1 t4))
set_option maxHeartbeats 0 in
lemma bG:a6 fm os nj dd dt 0x9228e38e2 9 [4032,cu,ct] Gf bf=true:=by decide +kernel
lemma jR:Z fm bf 9 [4032,cu,ct]:=c0 (I (G n5)) (E Mp (E (Y 3839 x0) (E (Y 3839 Am) (E (Y 3839 z8) (E Ah (E Mj a5)))))) bG
lemma jS:Z fm bf 9 [4032,ct]:=c8 cu (I (F (H c9))) jQ (c7 (F (F (H c9))) jR)
lemma jT:Z fm bf 9 [4032]:=c8 ct (H (F (H c9))) jO (c7 (G (H (H c9))) jS)
lemma jU:Z fm bf 9 []:=c8 4032 (I (H (H c9))) jL (c7 (F (H (F e1))) jT)
lemma Mq:V fm bf 9:=k6 jU
lemma I0:V ke bg 9:=U (F (H (H c9))) Mq
lemma Q1:V qx aN 9:=U (H (H (H c9))) I0
lemma jV:V lu aF 9:=U (G (G (G c6))) Q1
lemma bH:a6 di fb fy cm dr jg 10 [63,4032,da,cq,cz,cs,co] Gg aF=true:=by decide +kernel
lemma jW:Z di aF 10 [63,4032,da,cq,cz,cs,co]:=c0 (F (G n5)) (E (Y 4087 P6) (E (Y 4087 w8) (E (Y 4087 q5) (E (Y 4087 Al) (E (Y 4087 z7) (E (Y 4087 Am) (E (Y 4087 w7) (E (Y 4087 z5) (E (Y 4087 P8) (E (Y 4087 u9) (E (Y 4087 w6) (E (Y 4087 C0) (E (Y 4087 B7) (E (Y 4087 y8) (E (Y 4087 z8) (E (Y 4087 P5) (E jV a5))))))))))))))))) bH
lemma bI:a6 di fb fy cm dr jg 10 [63,4032,da,cu,cq,cz,cs,co] Gh az=true:=by decide +kernel
lemma jX:Z di az 10 [63,4032,da,cu,cq,cz,cs,co]:=c0 (H (G n5)) (E (Y 4079 P6) (E (Y 4079 w8) (E (Y 4079 q5) (E (Y 4079 Al) (E (Y 4079 z7) (E (Y 4079 Am) (E (Y 4079 w7) (E (Y 4079 z5) (E (Y 4079 P8) (E (Y 4079 u9) (E (Y 4079 w6) (E (Y 4079 C0) (E (Y 4079 B7) (E (Y 4079 y8) (E (Y 4079 z8) (E (Y 4079 P5) (E Ab a5))))))))))))))))) bI
set_option maxHeartbeats 0 in
lemma bJ:a6 di fb fy cm ep wp 10 [63,4032,da,cu,ct,cq,cz,cs,co] Gi X=true:=by decide +kernel
lemma jY:Z di X 10 [63,4032,da,cu,ct,cq,cz,cs,co]:=c0 (G (I n5)) (E (a1 P6) (E (a1 w8) (E (a1 q5) (E (a1 Al) (E (a1 z7) (E (a1 w7) (E (a1 z5) (E (a1 P8) (E (a1 u9) (E (a1 w6) (E (a1 C0) (E (a1 B7) (E (a1 y8) (E (a1 z8) (E (a1 P5) a5))))))))))))))) bJ
lemma jZ:Z di X 10 [63,4032,da,cu,cq,cz,cs,co]:=c8 ct (F (G (F c9))) jX (c7 (I (G (G c6))) jY)
lemma kA:Z di X 10 [63,4032,da,cq,cz,cs,co]:=c8 cu (F (G (G c6))) jW (c7 (H (G (G c6))) jZ)
lemma kB:Z di X 10 [4032,da,cq,cz,cs,co]:=c8 63 (G (I (G c6))) jB (c7 (I (I (G c6))) kA)
lemma kC:Z di X 10 [4032,cq,cz,cs,co]:=c8 da (F (I (G c6))) jA (c7 (H (I (G c6))) kB)
lemma kD:Z di X 10 [cq,cz,cs,co]:=c8 4032 (G (F (G c6))) iY (c7 (I (F (G c6))) kC)
lemma kE:Z di X 10 [cq,cs,co]:=c8 cz (F (F (G c6))) iX (c7 (H (F (G c6))) kD)
lemma kF:Z di X 10 [cq,cs]:=c8 co (G (H (G c6))) iV (c7 (I (H (G c6))) kE)
lemma kG:Z di X 10 [cs]:=c8 cq (G (I (F c9))) iT (c7 (F (H (G c6))) kF)
lemma kH:Z di X 10 []:=c8 cs (H (H (G c6))) iM (c7 (H (H (H b9))) kG)
lemma Q2:a8 di 10:=b4 (k6 kH)
lemma Ao:a8 qa 10:=b4 (U (G (G (I c6))) (a1 Q2))
lemma z9:a8 iu 7:=b4 (U (I (G (I c6))) (a1 q5))
lemma bK:a6 su 336856192 191365952 o7 jm 0x21860 8 [] Gj az=true:=by decide +kernel
lemma Mr:V su az 8:=e7 (I (I n5)) (E (Y 4079 q5) (E (Y 4079 H7) (E (Y 4079 Z0) a5))) bK
lemma Ms:V th az 8:=U (F (G (I c6))) Mr
lemma bM:a6 95703 5250 90453 jt 32 33 6 [] Gk aN=true:=by decide +kernel
lemma kI:V 95703 aN 6:=e7 (F (I n5)) (E A4 a5) bM
lemma bN:a6 lu 1315970 4809045 dd dm 0x8628a1 8 [] Gl aN=true:=by decide +kernel
lemma Ap:V lu aN 8:=e7 (H (I n5)) (E K7 (E (Y 3071 P8) (E (Y 3071 w7) (E kI a5)))) bN
lemma Mt:V ej bd 8:=U (H (G (I c6))) Ap
lemma Aq:V ej az 8:=U (G (I (I c6))) Mt
lemma kJ:V 18543280128 az 4:=U (I (I (I c6))) K5
lemma x1:a8 jy 5:=b4 (U (F (I (I c6))) (a1 m6))
lemma Q3:a8 gl 5:=b4 (U (H (I (I c6))) (a1 B6))
lemma Q4:V nx bd 9:=U (G (F (I c6))) I0
lemma kK:V ej be 9:=U (I (F (I c6))) Q4
lemma bO:a6 dl ir gr cy lg xw 10 [] Gm cc=true:=by decide +kernel
lemma kL:Z dl cc 10 []:=c0 (G (F n5)) (E (Y 4015 z9) (E (Y 4015 q5) (E (a3 (G (G (F b9))) Z8) (E (a3 (G (G (F b9))) Ms) (E (a3 (G (G (F b9))) Aq) (E (a3 (G (G (F b9))) Z7) (E (a3 (G (G (F b9))) w5) (E (a3 (G (G (F b9))) kJ) (E (a3 (G (G (F b9))) P0) (E (Y 4015 x1) (E (Y 4015 z8) (E (Y 4015 Q3) (E (Y 4015 B6) (E (a3 (I (G (F b9))) kK) a5)))))))))))))) bO
set_option maxHeartbeats 0 in
lemma bP:a6 dl ir gr cy ee 0x9249249659618628a2 10 [cq] Gn az=true:=by decide +kernel
lemma kM:Z dl az 10 [cq]:=c0 (I (F n5)) (E (Y 4079 z9) (E (Y 4079 q5) (E Z8 (E Ms (E Aq (E Z7 (E w5 (E P0 (E (Y 4079 x1) (E (Y 4079 z8) (E (Y 4079 Q3) (E (Y 4079 B6) a5)))))))))))) bP
lemma kN:Z dl az 10 []:=c8 cq (F (G (F b9))) kL (c7 (I (I (F c9))) kM)
lemma Mu:V dl az 10:=k6 kN
lemma Mv:V ml ay 10:=U (F (F (I c6))) Mu
lemma Mw:V ud ay 10:=U (H (F (I c6))) Mv
lemma Mx:a8 me 5:=b4 (U (G (H (I c6))) (a1 m2))
set_option maxHeartbeats 0 in
lemma bQ:a6 ej 1350829184 54279014464 dd eh 0x238e38a2 9 [] Go bk=true:=by decide +kernel
lemma kO:V ej bk 9:=e7 (F (F n5)) (E (a3 (I (I (H c5))) Ag) (E (a3 (I (F (F c5))) P9) (E (Y 2015 Mx) (E (Y 2015 m6) (E (Y 2015 m2) a5))))) bQ
lemma bS:a6 dl ir gr cy 32 32 10 [] Gp bk=true:=by decide +kernel
lemma kP:Z dl bk 10 []:=c0 (H (F n5)) (E kO a5) bS
lemma kQ:Z dl cd 10 [cr]:=Y7 [cr] (a3 (I (H (I c6))) Mu)
lemma My:V il bh 6:=U (F (H (I c6))) E1
lemma kR:V gj bh 6:=U (H (H (I c6))) E1
lemma kS:V gq bh 6:=U (G (G (F c6))) B8
lemma kT:V ly bh 7:=U (I (G (F c6))) Z9
lemma kU:V lc bh 4:=U (F (G (F c6))) F0
lemma bT:a6 ii 4639949952 54262237440 cx dt 0x9218628a2 9 [] Gq bh=true:=by decide +kernel
lemma Q5:V ii bh 9:=e7 (G (H n5)) (E My (E kR (E kS (E kT (E (Y 4093 z9) (E kU a5)))))) bT
lemma bU:a6 dl ir gr cy 32 32 10 [ct,cr] Gr bR=true:=by decide +kernel
lemma kV:Z dl bR 10 [ct,cr]:=c0 (I (H n5)) (E (a3 (H (G (F c6))) Q5) a5) bU
lemma Ar:V gl bl 7:=U (G (I (F c6))) Q0
lemma bV:a6 dl ir gr cy 32 34 10 [4032,ct,cr] Gs bl=true:=by decide +kernel
lemma kW:Z dl bl 10 [4032,ct,cr]:=c0 (F (H n5)) (E Ar a5) bV
lemma I1:a8 mh 5:=b4 (U (I (I (F c6))) (a1 z6))
lemma I2:a8 oq 5:=b4 (U (F (I (F c6))) (a1 z6))
lemma I3:a8 ev 5:=b4 (U (H (I (F c6))) (a1 t4))
lemma bW:a6 er vw uo du 32 32 6 [] Gt X=true:=by decide +kernel
lemma As:a8 er 6:=q1 (H (H n5)) (E I3 a5) bW
lemma At:a8 qp 3:=b4 (U (G (F (F c6))) (a1 Qz))
lemma Q6:a8 gv 3:=b4 (U (I (F (F c6))) (a1 Z6))
lemma bX:a6 mi 1082392576 43639635968 oi 0 0 3 [] Gu X=true:=by decide +kernel
lemma Q7:a8 mi 3:=q1 (G (G n6)) a5 bX
lemma Mz:a8 uz 6:=b4 (U (F (F (F c6))) (a1 Lw))
lemma Na:a8 ua 6:=b4 (U (H (F (F c6))) (a1 Mz))
lemma bY:a6 ea jq jc dg ep wt 8 [] Gv ay=true:=by decide +kernel
lemma kX:Z ea ay 8 []:=c0 (I (G n6)) (E (Y 2047 I1) (E (Y 2047 x0) (E (Y 2047 I2) (E (Y 2047 I3) (E (Y 2047 t4) (E (Y 2047 z6) (E (Y 2047 As) (E (Y 2047 w9) (E (Y 2047 At) (E (Y 2047 Q6) (E (Y 2047 Mn) (E (Y 2047 S5) (E (Y 2047 Q7) (E (Y 2047 Na) (E Ly a5))))))))))))))) bY
lemma bZ:a6 ea jq jc dg dm 0x8618a2 8 [cp] Gw be=true:=by decide +kernel
lemma kY:Z ea be 8 [cp]:=c0 (F (G n6)) (E (Y 4031 x0) (E (Y 4031 t4) (E (Y 4031 As) (E Ak a5)))) bZ
lemma cA:a6 px 4639948800 52080672768 it 0 0 5 [] Gx bf=true:=by decide +kernel
lemma Nb:V px bf 5:=e7 (H (G n6)) a5 cA
lemma Nc:V xg aF 5:=U (G (H (F c6))) Nb
lemma cB:a6 uk 5378408480 34359738373 oi 32 32 4 [] Gy X=true:=by decide +kernel
lemma kZ:a8 uk 4:=q1 (G (I n6)) (E Q6 a5) cB
lemma cC:a6 er vw uo du 2080 2209 7 [] Gz aF=true:=by decide +kernel
lemma I4:V er aF 7:=e7 (I (I n6)) (E Nc (E (Y 4087 kZ) a5)) cC
lemma cD:a6 ea jq jc dg dm 0x8228a2 8 [cq,cp] Ha aF=true:=by decide +kernel
lemma lA:Z ea aF 8 [cq,cp]:=c0 (F (I n6)) (E (Y 4087 x0) (E (Y 4087 I2) (E (Y 4087 z6) (E I4 a5)))) cD
lemma gM:a6 ea jq jc dg ep wr 8 [cu,cq,cp] Lk bc=true:=by decide +kernel
lemma wU:Z ea bc 8 [cu,cq,cp]:=c0 (H (I n6)) (E (Y 3583 I1) (E (Y 3583 x0) (E (Y 3583 I2) (E (Y 3583 I3) (E (Y 3583 t4) (E (Y 3583 z6) (E (Y 3583 As) (E (Y 3583 w9) (E (Y 3583 At) (E (Y 3583 Q6) (E (Y 3583 Mn) (E (Y 3583 S5) (E (Y 3583 Q7) (E (Y 3583 Na) (E S7 a5))))))))))))))) gM
lemma gN:a6 ea jq jc dg dp 0x9249218a28a28a2 8 [cu,cq,dh,cp] Ll X=true:=by decide +kernel
lemma wV:Z ea X 8 [cu,cq,dh,cp]:=c0 (G (F n6)) (E (a1 I1) (E (a1 x0) (E (a1 I2) (E (a1 I3) (E (a1 t4) (E (a1 z6) (E (a1 w9) (E (a1 At) (E (a1 Q6) (E (a1 Q7) a5)))))))))) gN
lemma lB:Z ea X 8 [cu,cq,cp]:=c8 dh (G (G (F c9))) wU (c7 (I (H (F c6))) wV)
lemma lC:Z ea X 8 [cq,cp]:=c8 cu (F (G (G c6))) lA (c7 (F (H (F c6))) lB)
lemma lD:Z ea X 8 [cp]:=c8 cq (G (I (F c9))) kY (c7 (H (H (F c6))) lC)
lemma lE:Z ea X 8 []:=c8 cp (F (H (I c9))) kX (c7 (G (G (H c6))) lD)
lemma Q8:a8 ea 8:=b4 (k6 lE)
lemma I5:a8 ij 8:=b4 (U (I (G (H c6))) (a1 Q8))
lemma cE:a6 jb 1082392746 45099780673 cx fk 0x219218a28a0 8 [] Hb X=true:=by decide +kernel
lemma C1:a8 jb 8:=q1 (I (F n6)) (E D9 (E F1 (E Y9 (E z6 (E H9 (E S5 (E Mz a5))))))) cE
lemma Nd:a8 ii 8:=b4 (U (F (G (H c6))) (a1 C1))
lemma I7:a8 il 5:=b4 (U (H (G (H c6))) (a1 m2))
lemma Nf:a8 ly 6:=b4 (U (G (I (H c6))) (a1 H7))
lemma Au:a8 qg 3:=b4 (U (I (I (H c6))) (a1 Q7))
lemma cF:a6 uh 5445517312 34913388864 fv 32 32 4 [] Hc X=true:=by decide +kernel
lemma lF:a8 uh 4:=q1 (F (F n6)) (E Au a5) cF
set_option maxHeartbeats 0 in
lemma cG:a6 dl ir gr cy dp 0x963924924961863 10 [4032,cu,ct,cr] Hd ay=true:=by decide +kernel
lemma lG:Z dl ay 10 [4032,cu,ct,cr]:=c0 (H (F n6)) (E Ag (E (Y 2047 I5) (E (Y 2047 Nd) (E E0 (E (Y 2047 I6) (E (Y 2047 I7) (E (Y 2047 m2) (E (Y 2047 x1) (E (Y 2047 Nf) (E (Y 2047 lF) a5)))))))))) cG
lemma lH:Z dl ay 10 [4032,ct,cr]:=c8 cu (F (I (H c6))) kW (c7 (H (I (H c6))) lG)
lemma lI:Z dl ay 10 [ct,cr]:=c8 4032 (G (G (I b9))) kV (c7 (G (F (H c6))) lH)
lemma lJ:Z dl ay 10 [cr]:=c8 ct (I (F (H c6))) kQ (c7 (F (F (H c6))) lI)
lemma lK:Z dl ay 10 []:=c8 cr (F (G (G e1))) kP (c7 (H (G (G e1))) lJ)
lemma Q9:V dl ay 10:=k6 lK
lemma Av:V my ay 7:=U (H (F (H c6))) I8
lemma I9:a8 ot 7:=b4 (U (G (H (H c6))) (a1 D9))
lemma Ng:a8 tg 8:=b4 (U (I (H (H c6))) (a1 z7))
lemma E2:a8 kt 8:=b4 (U (F (H (H c6))) (a1 Ng))
lemma Aw:V mz ay 4:=U (H (H (H c6))) p9
lemma Ax:a8 sq 5:=b4 (U (G (G (G c4))) (a1 F2))
lemma Nh:a8 xe 5:=b4 (U (I (G (G c4))) (a1 Y8))
lemma Ni:a8 tk 6:=b4 (U (F (G (G c4))) (a1 Z0))
lemma R0:a8 tj 6:=b4 (U (H (G (G c4))) (a1 Ni))
lemma Nj:a8 tr 6:=b4 (U (G (I (G c4))) (a1 R0))
lemma lL:V oz bL 7:=U (I (I (G c4))) Ar
lemma J0:V gx bn 8:=U (F (I (G c4))) Az
lemma lN:V gp bL 8:=U (H (I (G c4))) J0
lemma lO:V jw bL 8:=U (G (F (G c4))) J0
lemma cK:a6 dy ld ks cy dm 0x8e28a3 11 [] Hh bL=true:=by decide +kernel
lemma lP:Z dy bL 11 []:=c0 (G (H n6)) (E lL (E lN (E lO (E (Y 3069 z9) a5)))) cK
lemma lQ:V ga bt 7:=U (I (F (G c4))) Ar
lemma lR:V iu bt 8:=U (F (F (G c4))) Az
lemma Ba:a8 jw 7:=b4 (U (H (F (G c4))) (a1 H3))
lemma cL:a6 dy ld ks cy dm 0x8e28a3 11 [4032] Hi bt=true:=by decide +kernel
lemma lS:Z dy bt 11 [4032]:=c0 (I (H n6)) (E lQ (E Nm (E lR (E (Y 3055 Ba) a5)))) cL
lemma lT:V oa bd 6:=U (G (H (G c4))) E9
lemma cM:a6 ec pg oc fv dm 0x8a38e1 8 [] Hj bk=true:=by decide +kernel
lemma J1:V ec bk 8:=e7 (F (H n6)) (E (a3 (I (F (F c5))) lT) (E (a3 (I (F (F c5))) Cf) (E (a3 (I (I (H c5))) u8) (E (Y 2015 m6) a5)))) cM
lemma lU:V gp bx 8:=U (I (H (G c4))) J1
lemma lV:V 22548579648 aN 4:=U (F (H (G c4))) Cg
lemma J2:V ip bd 4:=U (H (H (G c4))) P0
lemma cN:a6 fs vu 17196646720 it 2080 2210 7 [] Hk bu=true:=by decide +kernel
lemma Nn:V fs bu 7:=e7 (H (H n6)) (E (a3 (G (G (I c4))) lV) (E (a3 (I (G (I c4))) J2) a5)) cN
lemma cO:a6 ut 5704254592 19377684800 fv 32 32 8 [] Hl bu=true:=by decide +kernel
lemma lW:V ut bu 8:=e7 (G (G n7)) (E Nn a5) cO
lemma lX:V jw bx 8:=U (F (G (I c4))) lW
lemma lY:V qm bx 8:=U (H (G (I c4))) J1
lemma No:V mx aN 9:=U (G (I (I c4))) Mk
lemma Np:V ga aN 6:=U (I (I (I c4))) K7
lemma C2:a8 jh 7:=b4 (U (F (I (I c4))) (a1 I9))
lemma Nq:V gg aN 6:=U (H (I (I c4))) Nk
lemma cP:a6 dy ld ks cy fk 0x248e48628a2 11 [4032,ct] Hm bx=true:=by decide +kernel
lemma lZ:Z dy bx 11 [4032,ct]:=c0 (I (G n7)) (E lU (E lX (E lY (E (a3 (G (F (I c4))) No) (E (a3 (G (F (I c4))) Np) (E (Y 3070 C2) (E (a3 (G (F (I c4))) Nq) a5))))))) cP
lemma mA:V gg bv 7:=U (I (F (I c4))) Nn
lemma mB:V oj bv 8:=U (F (F (I c4))) J1
lemma Nr:a8 13372659 7:=b4 (U (H (F (I c4))) (a1 Aj))
lemma cQ:a6 dy ld ks cy dm 0x8e18a3 11 [63,4032,ct] Hn bv=true:=by decide +kernel
lemma mC:Z dy bv 11 [63,4032,ct]:=c0 (F (G n7)) (E mA (E mB (E (a3 (G (H (I c4))) No) (E (Y 3063 Nr) a5)))) cQ
lemma mD:V my aN 8:=U (I (H (I c4))) B9
lemma mE:a8 851971250 7:=b4 (U (F (H (I c4))) (a1 I9))
lemma Ns:a8 qm 7:=b4 (U (H (H (I c4))) (a1 H3))
lemma Nt:a8 wf 7:=b4 (U (G (G (F c4))) (a1 H3))
lemma Nu:a8 oj 7:=b4 (U (I (G (F c4))) (a1 Nt))
lemma J3:a8 ji 5:=b4 (U (F (G (F c4))) (a1 I3))
lemma Nv:a8 gz 5:=b4 (U (H (G (F c4))) (a1 m6))
lemma cR:a6 so 344982690 575146260 dg ju wh 9 [] Ho X=true:=by decide +kernel
lemma Nw:a8 so 9:=q1 (H (G n7)) (E P6 (E C2 (E mE (E z9 (E Ns (E Ba (E Nu (E I9 (E w7 (E z3 (E J3 (E z5 (E Ax (E x1 (E Q3 (E Nv a5)))))))))))))))) cR
lemma mF:V fc aN 9:=U (G (I (F c4))) Q5
lemma cS:a6 xy 1311744 4194624 511 0 0 4 [] Hp aN=true:=by decide +kernel
lemma Nx:V xy aN 4:=e7 (G (I n7)) a5 cS
lemma mG:V qo aN 4:=U (I (I (F c4))) Nx
lemma mH:V mz aN 4:=U (F (I (F c4))) A4
lemma mI:V 3185 aN 4:=U (H (I (F c4))) A4
lemma mJ:V 12848192 aN 4:=U (G (F (F c4))) Nx
lemma mK:V jx aN 4:=U (I (F (F c4))) A4
set_option maxHeartbeats 0 in
lemma cT:a6 dy ld ks cy ju wg 11 [63,4032,cu,ct] Hq aN=true:=by decide +kernel
lemma mL:Z dy aN 11 [63,4032,cu,ct]:=c0 (I (I n7)) (E mD (E Ml (E (Y 3071 Nw) (E mF (E Nq (E Np (E (Y 3071 Ba) (E (Y 3071 z9) (E (Y 3071 Nr) (E mG (E mH (E mI (E mJ (E mK (E (Y 3071 An) (E (Y 3071 Q3) a5)))))))))))))))) cT
lemma mM:Z dy aN 11 [63,4032,ct]:=c8 cu (F (F (F c4))) mC (c7 (H (F (F c4))) mL)
lemma mN:Z dy aN 11 [4032,ct]:=c8 63 (G (H (F c4))) lZ (c7 (I (H (F c4))) mM)
lemma mO:Z dy aN 11 [4032]:=c8 ct (F (H (F c4))) lS (c7 (G (H (H c9))) mN)
lemma mP:Z dy aN 11 []:=c8 4032 (H (H (F c4))) lP (c7 (F (H (F e1))) mO)
lemma J4:V dy aN 11:=k6 mP
lemma Ny:V jn bg 11:=U (G (G (H c4))) J4
lemma cU:a6 em vt ts fw qu qt 12 [] Hr cj=true:=by decide +kernel
lemma mQ:Z em cj 12 []:=c0 (F (I n7)) (E (a3 (I (G (H c4))) H4) (E (a3 (I (G (H c4))) O9) (E (a3 (I (G (H c4))) Lz) (E (a3 (I (G (H c4))) Mb) (E (Y 2046 Ao) (E (a3 (I (G (H c4))) Mw) (E (a3 (I (G (H c4))) Q9) (E (a3 (I (G (H c4))) F5) (E (a3 (I (G (H c4))) Av) (E (Y 2046 I9) (E (Y 2046 I5) (E (Y 2046 E2) (E (a3 (I (G (H c4))) u8) (E (a3 (I (G (H c4))) p8) (E (a3 (I (G (H c4))) A3) (E (a3 (I (G (H c4))) Aw) (E (a3 (I (G (H c4))) u5) (E (a3 (I (G (H c4))) B5) (E (Y 2046 x1) (E (Y 2046 Ax) (E (Y 2046 Nh) (E (Y 2046 z3) (E (Y 2046 Nj) (E (a3 (F (G (H c4))) Ny) a5)))))))))))))))))))))))) cU
set_option maxHeartbeats 0 in
lemma cV:a6 em vt ts fw rm rl 12 [63] Hs ay=true:=by decide +kernel
lemma mR:Z em ay 12 [63]:=c0 (H (I n7)) (E H4 (E O9 (E Lz (E Mb (E (Y 2047 Ao) (E Mw (E Q9 (E F5 (E Av (E (Y 2047 I9) (E (Y 2047 I5) (E (Y 2047 E2) (E u8 (E p8 (E A3 (E Aw (E u5 (E B5 (E (Y 2047 x1) (E (Y 2047 Ax) (E (Y 2047 Nh) (E (Y 2047 z3) (E (Y 2047 Nj) a5))))))))))))))))))))))) cV
lemma mS:Z em ay 12 []:=c8 63 (H (G (H c4))) mQ (c7 (G (I (H c4))) mR)
lemma E3:V em ay 12:=k6 mS
lemma Bb:V em az 12:=U (I (I (H c4))) E3
lemma mT:Z b3 bt 14 bt:=f7 f5 f8 (F (I (H c4))) (a3 (H (F (H b9))) Bb)
lemma Nz:V jf aN 11:=U (H (I (H c4))) J4
lemma J5:V jf bf 11:=U (G (F (H c4))) Nz
lemma mU:Z b3 br 14 br:=f7 f5 f8 (I (F (H c4))) (a3 (I (I (H b9))) J5)
lemma mV:Z b3 cc 14 cc:=f7 f5 f8 (F (F (H c4))) (a3 (I (G (F b9))) B4)
lemma mW:Z b3 cf 14 cf:=f7 f5 f8 (H (F (H c4))) (a3 (F (H (I b9))) Bb)
lemma mX:Z b3 ch 14 ch:=f7 f5 f8 (G (H (H c4))) Ri
lemma mY:Z b3 cd 14 cd:=f7 f5 f8 (I (H (H c4))) (a3 (F (H (H c4))) E3)
lemma mZ:Z b3 az 14 az:=f7 f5 f8 (H (H (H c4))) Bb
lemma Oa:V nf bg 11:=U (G (G (G d4))) B4
lemma nA:Z b3 bx 14 bx:=f7 f5 f8 (I (G (G d4))) (a3 (F (G (G d4))) Oa)
lemma nB:Z b3 cg 14 cg:=f7 f5 f8 (H (G (G d4))) (a3 (G (I (G d4))) J5)
lemma nC:Z b3 (B 4030) 14 (B 4030):=f7 f5 f8 (I (I (G d4))) (a3 (F (I (G d4))) B4)
lemma R1:V dy bj 11:=U (H (I (G d4))) J4
lemma nD:Z b3 (B 3966) 14 (B 3966):=f7 f5 f8 (G (F (G d4))) (a3 (I (F (G d4))) R1)
lemma nE:Z b3 ck 14 ck:=f7 f5 f8 (F (F (G d4))) (a3 (I (H (I e1))) Oa)
lemma nF:Z b3 cj 14 cj:=f7 f5 f8 (H (F (G d4))) (a3 (I (G (H c4))) E3)
lemma nG:Z b3 bg 14 bg:=f7 f5 f8 (G (H (G d4))) Ny
lemma Bc:V jn bh 11:=U (I (H (G d4))) J4
lemma nH:Z b3 bL 14 bL:=f7 f5 f8 (F (H (G d4))) (a3 (H (H (G d4))) Bc)
lemma nI:Z b3 ca 14 ca:=f7 f5 f8 (G (G (I d4))) (a3 (I (G (H c9))) J5)
lemma nJ:Z b3 (B 4029) 14 (B 4029):=f7 f5 f8 (I (G (I d4))) (a3 (F (G (I d4))) B4)
lemma nK:Z b3 (B 3965) 14 (B 3965):=f7 f5 f8 (H (G (I d4))) (a3 (G (I (I d4))) R1)
lemma nL:Z b3 bs 14 bs:=f7 f5 f8 (I (I (I d4))) (a3 (I (H (I c5))) O7)
lemma nM:Z b3 bR 14 bR:=f7 f5 f8 (F (I (I d4))) (a3 (H (G (F c6))) Bc)
lemma nN:Z b3 bh 14 bh:=f7 f5 f8 (H (I (I d4))) Bc
lemma nO:Z b3 bv 14 bv:=f7 f5 f8 (G (F (I d4))) (a3 (G (H (I c4))) J4)
lemma nP:Z b3 bz 14 bz:=f7 f5 f8 (I (F (I d4))) (a3 (F (F (I d4))) J5)
lemma Ob:V xp aF 8:=U (H (F (I d4))) B9
lemma Oc:V ig aF 7:=U (G (H (I d4))) P4
lemma E4:V nd aF 5:=U (I (H (I d4))) Nb
set_option maxHeartbeats 0 in
lemma cW:a6 jd vv 34913533952 du 32 33 7 [] Ht aF=true:=by decide +kernel
lemma C3:V jd aF 7:=e7 (G (F n7)) (E E4 a5) cW
lemma Bd:V qb aF 7:=U (F (H (I d4))) I8
lemma Be:V js aF 7:=U (H (H (I d4))) Bd
lemma Od:V 5244180 aF 4:=U (G (G (F d4))) p9
lemma R2:V vj aF 5:=U (I (G (F d4))) E4
lemma cX:a6 vz 9704480 4409685 dd dm 0x8a28e0 8 [] Hu aF=true:=by decide +kernel
lemma Oe:V vz aF 8:=e7 (I (F n7)) (E Be (E Od (E (Y 4087 u9) (E R2 a5)))) cX
lemma Of:V xf aF 8:=U (F (G (F d4))) Oe
lemma cY:a6 ya 1162 107024 it 0 0 4 [] Hv X=true:=by decide +kernel
lemma Bf:a8 ya 4:=q1 (F (F n7)) a5 cY
lemma R3:a8 rj 4:=b4 (U (H (G (F d4))) (a1 Bf))
lemma cZ:a6 qy 76812288 690143232 du 2080 2144 6 [] Hw aF=true:=by decide +kernel
lemma Bg:V qy aF 6:=e7 (H (F n7)) (E E4 (E (Y 4087 R3) a5)) cZ
lemma dA:a6 tz vv 43639816192 cx jm 0x23860 8 [] Hx aF=true:=by decide +kernel
lemma nQ:V tz aF 8:=e7 (G (H n7)) (E C3 (E Bg (E (Y 4087 R3) a5))) dA
lemma nR:V 42540625920 aF 8:=U (G (I (F d4))) nQ
lemma Og:V 1597824 aF 4:=U (I (I (F d4))) Bx
lemma Oh:V 51118272 aF 4:=U (F (I (F d4))) p9
lemma J6:a8 gj 5:=b4 (U (H (I (F d4))) (a1 m6))
lemma J7:a8 nn 5:=b4 (U (G (F (F d4))) (a1 m2))
lemma dB:a6 fr pd ob cm ep wq 10 [] Hy ce=true:=by decide +kernel
lemma nS:Z fr ce 10 []:=c0 (I (H n7)) (E (a3 (I (F (F d4))) Oc) (E (a3 (I (F (F d4))) C3) (E (a3 (I (F (F d4))) Of) (E (a3 (I (F (F d4))) nR) (E (a3 (I (F (F d4))) Og) (E (a3 (I (F (F d4))) Ay) (E (a3 (I (F (F d4))) Oh) (E (Y 3959 J6) (E (Y 3959 x1) (E (Y 3959 C0) (E (Y 3959 z8) (E (a3 (I (F (F d4))) E4) (E (Y 3959 J7) (E (Y 3959 m6) (E (a3 (F (F (F d4))) P1) a5))))))))))))))) dB
set_option maxHeartbeats 0 in
lemma dC:a6 fr pd ob cm lm ye 10 [cz] Hz aF=true:=by decide +kernel
lemma nT:Z fr aF 10 [cz]:=c0 (F (H n7)) (E Oc (E C3 (E Of (E Og (E Ay (E Oh (E (Y 4087 J6) (E (Y 4087 x1) (E (Y 4087 C0) (E (Y 4087 z8) (E E4 (E (Y 4087 J7) (E (Y 4087 m6) a5))))))))))))) dC
lemma nU:Z fr aF 10 []:=c8 cz (H (F (F d4))) nS (c7 (I (I (F b9))) nT)
lemma Oi:V fr aF 10:=k6 nU
lemma Oj:V uj aF 7:=U (G (H (F d4))) I4
lemma R4:V rx ay 7:=U (I (H (F d4))) I8
lemma nV:V nr aF 7:=U (F (H (F d4))) R4
lemma nW:V 14110773 aF 6:=U (H (H (F d4))) Bg
lemma C4:a8 mm 4:=b4 (U (G (G (H d4))) (a1 Bf))
lemma nX:a8 55848206388 4:=b4 (U (I (G (H d4))) (a1 C4))
lemma Bh:a8 wc 4:=b4 (U (F (G (H d4))) (a1 C4))
lemma dD:a6 mb 5378412576 51544014869 cx dm 0x8e3860 8 [] Ia aF=true:=by decide +kernel
lemma R5:V mb aF 8:=e7 (H (H n7)) (E Oj (E nW (E (Y 4087 nX) (E (Y 4087 Bh) a5)))) dD
lemma nY:V 5326080 aF 4:=U (H (G (H d4))) p9
lemma J8:a8 qq 5:=b4 (U (G (I (H d4))) (a1 m2))
set_option maxHeartbeats 0 in
lemma dE:a6 pw 5378413600 51544017237 cm lg xv 10 [] Ib aF=true:=by decide +kernel
lemma Ok:V pw aF 10:=e7 (G (G n8)) (E Oj (E nV (E Bd (E Be (E R5 (E Oe (E Od (E nY (E (Y 4087 I7) (E (Y 4087 Mx) (E R2 (E (Y 4087 z3) (E (Y 4087 J8) (E (Y 4087 u9) a5)))))))))))))) dE
lemma R6:V fd aF 7:=U (I (I (H d4))) R4
lemma dF:a6 lq 76812320 xi fv jm 0x21861 7 [] Ic aF=true:=by decide +kernel
lemma E5:V lq aF 7:=e7 (I (G n8)) (E E4 (E R2 (E Nc a5))) dF
lemma Ol:V tu aF 7:=U (F (I (H d4))) R4
lemma nZ:V gk aF 4:=U (H (I (H d4))) u8
lemma C5:a8 fl 5:=b4 (U (G (F (H d4))) (a1 y8))
lemma J9:a8 oo 5:=b4 (U (I (F (H d4))) (a1 m6))
lemma dG:a6 en lr ku dg dm 0x8a28e0 8 [] Id aF=true:=by decide +kernel
lemma Om:V en aF 8:=e7 (F (G n8)) (E C3 (E nZ (E (Y 4087 C5) (E (Y 4087 J9) a5)))) dG
lemma Bi:V s3 aF 4:=U (F (F (H d4))) u5
lemma On:V gu aF 4:=U (H (F (H d4))) F0
lemma K0:a8 fz 5:=b4 (U (G (H (H d4))) (a1 I1))
lemma Oo:V fd aN 8:=U (I (H (H d4))) Ae
lemma dH:a6 fo pc nt cy ee 0x8649259618628a28a2 10 [] Ie bv=true:=by decide +kernel
lemma oA:Z fo bv 10 []:=c0 (H (G n8)) (E (a3 (F (H (H d4))) R6) (E (a3 (F (H (H d4))) E5) (E (a3 (F (H (H d4))) C3) (E (a3 (F (H (H d4))) Ol) (E (a3 (F (H (H d4))) I4) (E (a3 (F (H (H d4))) Om) (E (a3 (F (H (H d4))) R5) (E (a3 (F (H (H d4))) Bi) (E (a3 (F (H (H d4))) On) (E (Y 3063 C5) (E (Y 3063 K0) (E (a3 (G (H (I c4))) Oo) a5)))))))))))) dH
lemma Bj:V sp ay 7:=U (H (H (H d4))) Z9
lemma K1:V ru ay 4:=U (G (G (G e0))) u8
lemma Op:V wz ay 4:=U (I (G (G e0))) S9
lemma dI:a6 el rg rb cx lm yf 9 [] If cd=true:=by decide +kernel
lemma oB:Z el cd 9 []:=c0 (G (I n8)) (E (a3 (F (H (H c4))) y9) (E (a3 (F (H (H c4))) Bj) (E (a3 (F (H (H c4))) B5) (E (a3 (F (H (H c4))) E0) (E (a3 (F (H (H c4))) E8) (E (a3 (F (H (H c4))) p8) (E (a3 (F (H (H c4))) K1) (E (a3 (F (H (H c4))) F4) (E (a3 (F (H (H c4))) F3) (E (Y 2031 J9) (E (Y 2031 z4) (E (a3 (F (H (H c4))) Op) (E (a3 (I (H (I c6))) B9) a5))))))))))))) dI
lemma dJ:a6 el rg rb cx dt 0x861924922 9 [ct] Ig bl=true:=by decide +kernel
lemma oC:Z el bl 9 [ct]:=c0 (I (I n8)) (E (a3 (F (G (G e0))) y9) (E (a3 (F (G (G e0))) B5) (E (a3 (F (G (G e0))) E0) (E (a3 (F (G (G e0))) K1) (E (a3 (I (F (H b9))) R6) (E (a3 (I (F (H b9))) E5) a5)))))) dJ
set_option maxHeartbeats 0 in
lemma dK:a6 el rg rb cx es 0x248e3924924924862 9 [cu,ct] Ih ay=true:=by decide +kernel
lemma oD:Z el ay 9 [cu,ct]:=c0 (F (I n8)) (E y9 (E Bj (E B5 (E E8 (E p8 (E K1 (E F4 (E F3 (E (Y 2047 J9) (E (Y 2047 z4) (E Op a5))))))))))) dK
lemma oE:Z el ay 9 [ct]:=c8 cu (F (I (H c6))) oC (c7 (H (G (G e0))) oD)
lemma oF:Z el ay 9 []:=c8 ct (I (F (H c6))) oB (c7 (G (I (G e0))) oE)
lemma Bk:V el ay 9:=k6 oF
lemma dL:a6 fo pc nt cy ee 0x8249259618628a28a2 10 [co] Ii bl=true:=by decide +kernel
lemma oG:Z fo bl 10 [co]:=c0 (H (I n8)) (E (a3 (I (F (H b9))) R6) (E (a3 (I (F (H b9))) E5) (E (a3 (I (F (H b9))) C3) (E (a3 (I (F (H b9))) Ol) (E (a3 (I (F (H b9))) I4) (E (a3 (I (F (H b9))) Om) (E (a3 (I (F (H b9))) R5) (E (a3 (I (F (H b9))) Bi) (E (a3 (I (F (H b9))) On) (E (Y 2039 C5) (E (Y 2039 K0) (E (a3 (F (G (G e0))) Bk) a5)))))))))))) dL
set_option maxHeartbeats 0 in
lemma dM:a6 fo pc nt cy ix 0x9249618a28a2 10 [co,cp] Ij aF=true:=by decide +kernel
lemma oH:Z fo aF 10 [co,cp]:=c0 (G (F n8)) (E R6 (E E5 (E C3 (E I4 (E R5 (E Bi (E (Y 4087 C5) (E (Y 4087 K0) a5)))))))) dM
lemma oI:Z fo aF 10 [co]:=c8 cp (I (I (G e0))) oG (c7 (F (I (G e0))) oH)
lemma oJ:Z fo aF 10 []:=c8 co (H (I (G e0))) oA (c7 (G (F (G e0))) oI)
lemma Oq:V fo aF 10:=k6 oJ
abbrev Er:=i8 b3 ey Ik cb
noncomputable abbrev Zm:=u6 b3 ey fe cn dm
abbrev gO:List h8:=[⟨0,a0f 0x8e38e5 (e9 Er),Er⟩]
lemma dN:gO.all (Zm 14)=true:=by decide +kernel
lemma oK:Z b3 cb 14 cb:=T8 (I (F n8)) (E (a3 (G (I (H c9))) Ob) (E (a3 (G (I (H c9))) Oi) (E (a3 (G (I (H c9))) Ok) (E (a3 (G (I (H c9))) Oq) a5)))) dN
lemma oL:Z b3 ce 14 ce:=f7 f5 f8 (I (F (G e0))) (a3 (F (F (F d4))) R1)
lemma oM:Z b3 (B 3575) 14 (B 3575):=f7 f5 f8 (F (F (G e0))) (a3 (H (F (G e0))) Lt)
lemma oN:Z b3 bl 14 bl:=f7 f5 f8 (G (H (G e0))) (a3 (F (G (G e0))) E3)
lemma Os:V ef aF 9:=U (I (H (G e0))) Ai
lemma Ot:V ke aF 9:=U (F (H (G e0))) I0
lemma Ou:V iz aF 9:=U (H (H (G e0))) Mh
lemma oO:V 1022365500 aF 9:=U (G (G (I e0))) P2
lemma oP:V ny bd 9:=U (I (G (I e0))) Q1
lemma oQ:V og bd 9:=U (F (G (I e0))) I0
lemma dO:a6 db dv dq cl 2080 2145 11 [] Il bd=true:=by decide +kernel
lemma oR:Z db bd 11 []:=c0 (F (F n8)) (E oP (E oQ a5)) dO
lemma oS:V ed bj 6:=U (H (G (I e0))) H8
lemma oT:V kk bj 6:=U (G (I (I e0))) H8
lemma oU:V lv bj 6:=U (I (I (I e0))) E1
lemma oV:V nn bj 6:=U (F (I (I e0))) P9
lemma oW:V gj bj 6:=U (H (I (I e0))) H8
lemma dP:a6 ky 5378412672 36507904320 cx eh 0x228a28a2 9 [] Im bj=true:=by decide +kernel
lemma Ov:V ky bj 9:=e7 (H (F n8)) (E oS (E oT (E oU (E oV (E oW a5))))) dP
lemma oX:V ky bh 9:=U (G (F (I e0))) Ov
lemma Ow:a8 mf 8:=b4 (U (I (F (I e0))) (a1 C1))
lemma R7:a8 rz 8:=b4 (U (F (F (I e0))) (a1 C1))
lemma oY:a8 11451115 8:=b4 (U (H (F (I e0))) (a1 R7))
lemma oZ:V og bh 8:=U (G (H (I e0))) Ap
lemma Bl:a8 qd 6:=b4 (U (I (H (I e0))) (a1 P7))
lemma Ox:a8 mg 6:=b4 (U (F (H (I e0))) (a1 Bl))
lemma pA:V ke bh 8:=U (H (H (I e0))) Aq
lemma dQ:a6 db dv dq cl ix 0x8a29249628a1 11 [cr] In bh=true:=by decide +kernel
lemma pB:Z db bh 11 [cr]:=c0 (G (H n8)) (E oX (E (Y 4093 Ow) (E oZ (E (Y 4093 F1) (E (Y 4093 H9) (E (Y 4093 Ox) (E (Y 4093 C1) (E pA a5)))))))) dQ
lemma pC:V ny bg 9:=U (G (G (F e0))) Q1
lemma dR:a6 db dv dq cl 2080 2145 11 [4032,cr] Io bg=true:=by decide +kernel
lemma pD:Z db bg 11 [4032,cr]:=c0 (I (H n8)) (E pC (E I0 a5)) dR
lemma Oy:a8 uf 7:=b4 (U (I (G (F e0))) (a1 D9))
lemma Oz:a8 9320675 7:=b4 (U (F (G (F e0))) (a1 D9))
lemma K2:a8 ja 8:=b4 (U (H (G (F e0))) (a1 Q8))
lemma Bm:a8 qf 8:=b4 (U (G (I (F e0))) (a1 K2))
set_option maxHeartbeats 0 in
lemma dS:a6 db dv dq cl ia 0x259259628a38e1 11 [63,4032,cr] Ip aF=true:=by decide +kernel
lemma pE:Z db aF 11 [63,4032,cr]:=c0 (F (H n8)) (E Ot (E (Y 4087 Oy) (E (Y 4087 Oz) (E (Y 4087 K2) (E (Y 4087 Bm) (E (Y 4087 m6) (E (Y 4087 J7) (E (Y 4087 H9) (E R2 a5))))))))) dS
lemma dT:a6 db dv dq cl 32 32 11 [63,4032,cu,cr] Iq ay=true:=by decide +kernel
lemma pF:Z db ay 11 [63,4032,cu,cr]:=c0 (H (H n8)) (E Mv a5) dT
lemma pG:V me bh 6:=U (I (I (F e0))) E1
set_option maxHeartbeats 0 in
lemma dU:a6 ij 5713953792 52097452352 dg eh 0x239628a2 9 [] Ir bR=true:=by decide +kernel
lemma pH:V ij bR 9:=e7 (G (G n9)) (E (a3 (H (G (F c6))) My) (E (a3 (H (G (F c6))) pG) (E (Y 2045 Ni) (E (Y 2045 Au) (E (Y 2045 I6) a5))))) dU
lemma pI:V ja bw 9:=U (F (I (F e0))) pH
lemma dV:a6 kv vx uc cm 32 32 10 [] Is bw=true:=by decide +kernel
lemma pJ:V kv bw 10:=e7 (I (G n9)) (E pI a5) dV
lemma dW:a6 db dv dq cl 32 32 11 [63,4032,cu,cr,cp] It bw=true:=by decide +kernel
lemma pK:Z db bw 11 [63,4032,cu,cr,cp]:=c0 (F (G n9)) (E pJ a5) dW
lemma Pa:V od bc 6:=U (H (I (F e0))) K7
lemma dX:a6 kv vx uc cm dm 0x8a28a2 9 [] Iu bc=true:=by decide +kernel
lemma pL:V kv bc 9:=e7 (H (G n9)) (E Ca (E Pa (E (Y 3583 H9) (E (Y 3583 Ox) a5)))) dX
set_option maxHeartbeats 0 in
lemma dY:a6 db dv dq cl fk 0x249a18a2924 11 [63,4032,da,cu,cr,cp] Iv bc=true:=by decide +kernel
lemma pM:Z db bc 11 [63,4032,da,cu,cr,cp]:=c0 (G (I n9)) (E Ca (E Pa (E (Y 3583 C1) (E (Y 3583 Ow) (E pL (E Z3 (E (Y 3583 Bl) a5))))))) dY
lemma pN:Z db bc 11 [63,4032,cu,cr,cp]:=c8 da (H (F (F e1))) pK (c7 (G (F (F e0))) pM)
lemma pO:V ml bi 10:=U (I (F (F e0))) Q9
lemma dZ:a6 db dv dq cl 32 32 11 [63,4032,cu,cr,dh,cp] Iw bi=true:=by decide +kernel
lemma pP:Z db bi 11 [63,4032,cu,cr,dh,cp]:=c0 (I (I n9)) (E pO a5) dZ
lemma Pb:a8 je 5:=b4 (U (F (F (F e0))) (a1 t4))
lemma Bn:a8 45771 5:=b4 (U (H (F (F e0))) (a1 F1))
lemma pQ:a8 xz 5:=b4 (U (G (H (F e0))) (a1 Bn))
lemma Bo:a8 we 5:=b4 (U (I (H (F e0))) (a1 z6))
lemma pR:a8 lf 5:=b4 (U (F (H (F e0))) (a1 t4))
lemma R8:a8 od 5:=b4 (U (H (H (F e0))) (a1 t4))
lemma R9:a8 kk 5:=b4 (U (G (G (H e0))) (a1 m2))
lemma Pc:a8 vs 5:=b4 (U (I (G (H e0))) (a1 t4))
lemma Bp:a8 wd 4:=b4 (U (F (G (H e0))) (a1 Bf))
lemma Pd:V fh be 6:=U (H (G (H e0))) Ak
lemma eA:a6 db dv dq cl dt 0x9269258a3 11 [63,4032,da,cu,cr,dh,cp] Ix be=true:=by decide +kernel
lemma pS:Z db be 11 [63,4032,da,cu,cr,dh,cp]:=c0 (F (I n9)) (E (Y 4031 Oz) (E (Y 4031 K2) (E (Y 4031 J7) (E Cb (E Lp (E Pd a5)))))) eA
lemma pT:V mf bf 9:=U (G (I (H e0))) Q5
lemma eB:a6 db dv dq cl 32 33 11 [63,4032,da,cu,cr,cq,dh,cp] Iy bf=true:=by decide +kernel
lemma pU:Z db bf 11 [63,4032,da,cu,cr,cq,dh,cp]:=c0 (H (I n9)) (E pT a5) eB
lemma eC:a6 db dv dq cl 32 33 11 [63,4032,da,cu,cr,cq,cs,dh,cp] Iz bj=true:=by decide +kernel
lemma pV:Z db bj 11 [63,4032,da,cu,cr,cq,cs,dh,cp]:=c0 (G (F n9)) (E Ov a5) eC
lemma Pe:a8 1863687 5:=b4 (U (I (I (H e0))) (a1 F1))
lemma Pf:a8 uy 5:=b4 (U (F (I (H e0))) (a1 Y9))
def Es:List J:=[⟨47,0x7ffffffc000000000ffff,0x200806008010081800000001080220801863,0x7ffffffc000000000e79c,0x200806008010081fffffffc108022080e79c,0x200806008010081800000001080220800000,yd,0,yd,0x1041041041001041001040001041041⟩,⟨3008,0x7f8000000000000007f0000,0x1c070380700e070000e0703c21044410f2080,0x7f800000000000000700000,0x1c070380700e077f80e0703c2104441702080,0x1c070380700e070000e0703c2104441002080,te,0,te,0x1040041000041000040041040001001⟩,⟨0x2f000,0xff8000000000000001f800000,0xe0781c0380f0000e070381c0400881e104104,0xff80000000000000001800000,0xe0781c0380f0ff8e070381c04008801904104,0xe0781c0380f0000e070381c04008800104104,rr,0,rr,0x1000041041041041040001041001⟩,⟨0xbc0000,0x7fffffff000000000000007ffe0000000,0x30180000000001810180402000033180200208,0x7fffffff000000000000004ce60000000,0x301807fffffff181018040200004ce60200208,0x30180000000001810180402000000000200208,sk,0,sk,0x1001041041040001000001041041041⟩,⟨0xbc0000000,0x3ffff80000000000000000003ff80000000000,0x601c0700e06060180c038e40000408410,0x3ffff800000000000000000007180000000000,0x3ffffe01c0700e06060180c0071c0000408410,0x601c0700e06060180c000040000408410,tc,0,tc,0x1040040000000040041001041040040⟩,⟨0x40041041,0x1ff800007ffff80000000000f801ff800000,0x60000a018000000802010040180061810821,0x1ff800007ffff80000000000e0019e000000,0x7ff80a01fffff80802010040e0019e010821,0x60000a018000000802010040000000010821,si,0,si,0x1000000041041041041040041041001⟩,⟨0x80082082,0x7f80000ffc00000007f001f,0x12088240481102800290c8000821108270001c,0x7f80000ffc00000000f0003,0x1208824048110287fa90c8ffc82110820f0003,0x12088240481102800290c80008211082000000,tf,0,tf,0x1040041001041000040041040041001⟩,⟨0x100104104,0x3fe00001ff800000000000003f003e00000000,0x11894000230183024120487000e04021042,0x3fe00001ff8000000000000038003000000000,0x3fe11895ff82301830241204b8003004021042,0x11894000230183024120480000004021042,rt,0,rt,0x41041041040040041001001040041⟩,⟨0x200208208,0x1ff00000000000007e0,0x24922520922445234548006910422108040780,0x1ff0000000000000060,0x24922520922445234549ff6910422108040060,0x24922520922445234548006910422108040000,vf,0,vf,0x1041001040001041000000001001040⟩,⟨0x800820820,0x7fe0000000007fe00000007c00000f800,0x904400124488844800124922084c01008e000,0x7fe0000000007fe000000030000001800,0x90447ff2448884487ff249220830010081800,0x9044001244888448001249220800010080000,sj,0,sj,0x1001040000000001001041041041041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Yx:Es=i8 db dv Ja X:=by rfl
noncomputable abbrev Zn:=u6 db dv dq cl dn
abbrev Y2:=l7 cl dn rq 11 [63,4032,da,cu,cr,cq,cz,cs,dh,cp] db Es
abbrev B2:=Y2.flatMap (fun s=>k5 db cl dn 10 (true,s))
noncomputable abbrev G8:=v7 db dv dq cl dn 10
noncomputable abbrev X2:=v7 db dv dq cl dn 9
set_option maxHeartbeats 0 in
lemma Xq:(B2.take 1).all (G8)=true:=by decide +kernel
abbrev W7:=((B2.drop 1).take 1).flatMap (k5 db cl dn 9)
set_option maxHeartbeats 0 in
lemma Uy:(W7.take 13).all (X2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uz:(W7.drop 13).all (X2)=true:=by decide +kernel
lemma Vu:W7.all (X2)=true:=t5 Uy Uz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:((B2.drop 1).take 1).all (G8)=true:=C6 db dv dq cl dn 7 ((B2.drop 1).take 1) (by decide +kernel) Vu
set_option maxHeartbeats 0 in
lemma Xs:((B2.drop 2).take 17).all (G8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xt:(B2.drop 19).all (G8)=true:=by decide +kernel
lemma Zf:B2.all (G8)=true:=t5 Xq (i4 Xr (i4 Xs Xt))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:Y2.all (Zn 11)=true:=A6 db dv dq cl dn 8 Y2 (by decide +kernel) Zf
lemma pW:Z db X 11 [63,4032,da,cu,cr,cq,cz,cs,dh,cp]:=F6 Yx (I (F n9)) (E (a1 R7) (E (a1 I1) (E (a1 oY) (E (a1 Bm) (E (a1 K2) (E (a1 m6) (E (a1 J6) (E (a1 pQ) (E (a1 Pb) (E (a1 R9) (E (a1 Bo) (E (a1 pR) (E (a1 Bn) (E (a1 C0) (E (a1 Pe) (E (a1 R8) (E (a1 K6) (E (a1 Oy) (E (a1 Bp) (E (a1 Pf) (E (a1 C1) a5))))))))))))))))))))) eD
lemma pX:Z db X 11 [63,4032,da,cu,cr,cq,cs,dh,cp]:=c8 cz (F (F (G c6))) pV (c7 (H (I (H e0))) pW)
lemma pY:Z db X 11 [63,4032,da,cu,cr,cq,dh,cp]:=c8 cs (H (H (G c6))) pU (c7 (G (F (H e0))) pX)
lemma pZ:Z db X 11 [63,4032,da,cu,cr,dh,cp]:=c8 cq (G (I (F c9))) pS (c7 (I (F (H e0))) pY)
lemma qA:Z db X 11 [63,4032,cu,cr,dh,cp]:=c8 da (F (I (G c6))) pP (c7 (F (F (H e0))) pZ)
lemma qB:Z db X 11 [63,4032,cu,cr,cp]:=c8 dh (G (G (F c9))) pN (c7 (H (F (H e0))) qA)
lemma qC:Z db X 11 [63,4032,cu,cr]:=c8 cp (F (H (I c9))) pF (c7 (G (H (H e0))) qB)
lemma qD:Z db X 11 [63,4032,cr]:=c8 cu (F (G (G c6))) pE (c7 (I (H (H e0))) qC)
lemma qE:Z db X 11 [4032,cr]:=c8 63 (G (I (G c6))) pD (c7 (F (H (H e0))) qD)
lemma qF:Z db X 11 [cr]:=c8 4032 (G (F (G c6))) pB (c7 (H (H (H e0))) qE)
lemma qG:Z db X 11 []:=c8 cr (G (G (G d0))) oR (c7 (H (G (G e1))) qF)
lemma Bq:a8 db 11:=b4 (k6 qG)
lemma Br:a8 qc 11:=b4 (U (I (G (G d0))) (a1 Bq))
abbrev Et:=i8 b3 ey Jb aF
noncomputable abbrev Zo:=u6 b3 ey fe cn ia
abbrev gP:List h8:=[⟨0,a0f 0x228e38e4924925 (e9 Et),Et⟩]
lemma eE:gP.all (Zo 14)=true:=by decide +kernel
lemma qH:Z b3 aF 14 aF:=T8 (F (F n9)) (E Ob (E Os (E Ot (E Ou (E oO (E Oi (E Ok (E Oq (E (Y 4087 Br) a5))))))))) eE
lemma qI:V ft bu 7:=U (F (G (G d0))) g2
lemma qJ:V nr aN 8:=U (H (G (G d0))) A0
lemma Pg:V tq bd 8:=U (G (I (G d0))) H4
lemma qK:V ej aN 9:=U (I (I (G d0))) Q1
lemma eF:a6 dj gc fq cw dm 0x8e4925 13 [] Jc bu=true:=by decide +kernel
lemma qL:Z dj bu 13 []:=c0 (H (F n9)) (E qI (E (a3 (G (G (I c4))) qJ) (E (a3 (I (G (I c4))) Pg) (E (a3 (G (G (I c4))) qK) a5)))) eF
lemma Ph:V fu bo 7:=U (F (I (G d0))) Q0
lemma Pi:V eo bo 7:=U (H (I (G d0))) Ph
lemma Pj:V mq bn 7:=U (G (F (G d0))) Pi
lemma qM:V 40802191782 bn 7:=U (I (F (G d0))) Ph
lemma Pk:V gy bn 6:=U (F (F (G d0))) Nl
lemma qN:V 9318435 bl 6:=U (H (F (G d0))) Pk
lemma qO:V 818085888 aF 4:=U (G (H (G d0))) F4
lemma eG:a6 xd 277090338 592125969 dd dt 0x8e4924862 9 [] Jd bl=true:=by decide +kernel
lemma qP:V xd bl 9:=e7 (G (H n9)) (E qN (E (a3 (F (G (G e0))) Av) (E (a3 (F (G (G e0))) Aw) (E (a3 (I (F (H b9))) qO) (E (a3 (F (G (G e0))) K1) (E (Y 2039 z4) a5)))))) eG
lemma Pl:V io bn 9:=U (I (H (G d0))) qP
lemma Bs:V fs bd 6:=U (F (H (G d0))) B8
lemma eH:a6 uv vu 17196646741 du 32 32 7 [] Je bd=true:=by decide +kernel
lemma qQ:V uv bd 7:=e7 (I (H n9)) (E Bs a5) eH
lemma S0:V kh bd 7:=U (H (H (G d0))) I8
lemma eI:a6 dj gc fq cw dt 0x9658e4965 13 [co] Jf bn=true:=by decide +kernel
lemma qR:Z dj bn 13 [co]:=c0 (F (H n9)) (E Pj (E qM (E J0 (E Pl (E (a3 (G (G (I d0))) qQ) (E (a3 (G (G (I d0))) S0) a5)))))) eI
lemma Pm:V uw bd 8:=U (I (G (I d0))) B9
lemma qS:V kh bj 8:=U (F (G (I d0))) S6
lemma Pn:V mx ay 9:=U (H (G (I d0))) Ou
lemma qT:V lz bj 9:=U (G (I (I d0))) Pn
lemma eJ:a6 ti 5704257568 52093468693 dd 32 32 9 [] Jg ay=true:=by decide +kernel
lemma qU:V ti ay 9:=e7 (H (H n9)) (E A0 a5) eJ
lemma qV:V io bj 9:=U (I (I (I d0))) qU
lemma qW:V mq bd 6:=U (F (I (I d0))) E9
lemma eK:a6 dj gc fq cw dt 0x9a38e3924 13 [cs,co] Jh bq=true:=by decide +kernel
lemma qX:Z dj bq 13 [cs,co]:=c0 (G (G o3)) (E (a3 (I (G (G c5))) Pm) (E (a3 (H (I (I d0))) qS) (E (a3 (H (I (I d0))) qT) (E (a3 (H (I (I d0))) qV) (E (a3 (I (G (G c5))) Q4) (E (a3 (I (G (G c5))) qW) a5)))))) eK
lemma eL:a6 dj gc fq cw 32 32 13 [cz,cs,co] Ji bk=true:=by decide +kernel
lemma qY:Z dj bk 13 [cz,cs,co]:=c0 (I (G o3)) (E (a3 (I (I (H c5))) E3) a5) eL
lemma qZ:V 20401095891 bo 7:=U (G (F (I d0))) Pi
lemma Bt:V ro bd 4:=U (I (F (I d0))) Rd
lemma eM:a6 ue 5445517440 37094951232 cx 2080 2211 8 [] Jj bo=true:=by decide +kernel
lemma rA:V ue bo 8:=e7 (F (G o3)) (E (a3 (F (F (I d0))) Bt) (E (Y 3999 m6) a5)) eM
lemma rB:V 5452615680 be 4:=U (H (F (I d0))) w5
set_option maxHeartbeats 0 in
lemma eN:a6 fr pd ob cm dt 0x924965862 10 [] Jk bo=true:=by decide +kernel
lemma rC:V fr bo 10:=e7 (H (G o3)) (E (a3 (F (F (I d0))) S0) (E rA (E (a3 (F (F (I d0))) Bt) (E (a3 (G (H (I d0))) rB) (E (Y 3999 m6) (E (Y 3999 R9) a5)))))) eN
lemma Po:V gy be 6:=U (I (H (I d0))) y9
lemma Pp:V fg bd 7:=U (F (H (I d0))) Bd
lemma eO:a6 ug 5445521440 um 0xffffffffffffff 32 32 8 [] Jl bd=true:=by decide +kernel
lemma rD:V ug bd 8:=e7 (G (I o3)) (E Pp a5) eO
lemma Pq:a8 jo 8:=b4 (U (H (H (I d0))) (a1 E2))
lemma rE:V gi be 4:=U (G (G (F d0))) Bx
lemma Pr:V ux bd 4:=U (I (G (F d0))) p8
lemma rF:V 20401094675 be 4:=U (F (G (F d0))) F0
set_option maxHeartbeats 0 in
lemma eP:a6 dj gc fq cw dp 0xa28a289249a68a5 13 [cz,cs,co,cp] Jm bo=true:=by decide +kernel
lemma rG:Z dj bo 13 [cz,cs,co,cp]:=c0 (I (I o3)) (E qZ (E rC (E (a3 (G (H (I d0))) Pd) (E (a3 (G (H (I d0))) Po) (E (a3 (F (F (I d0))) rD) (E (Y 3999 Pq) (E (a3 (G (H (I d0))) rE) (E (a3 (G (H (I d0))) Lu) (E (a3 (F (F (I d0))) Pr) (E (a3 (G (H (I d0))) rF) a5)))))))))) eP
lemma rH:V 57982062006 bd 8:=U (H (G (F d0))) H4
lemma rI:V 24696157655 bd 9:=U (G (I (F d0))) Q4
lemma rJ:V oe bd 9:=U (I (I (F d0))) Pn
lemma Ps:V 13847860 ay 6:=U (F (I (F d0))) Ci
lemma rK:V 14913080 ay 6:=U (H (I (F d0))) Ps
lemma eQ:a6 15978300 9438248 6540052 fj dm 0x8e1860 8 [] Jn ay=true:=by decide +kernel
lemma rL:V 15978300 ay 8:=e7 (F (I o3)) (E R4 (E Ps (E rK (E (Y 2047 Bp) a5)))) eQ
lemma rM:V 42530404800 bd 8:=U (G (F (F d0))) rL
lemma eR:a6 en lr ku dg eh wi 8 [] Jo bn=true:=by decide +kernel
lemma rN:Z en bn 8 []:=c0 (H (I o3)) (E (a3 (G (G (I d0))) J2) (E (Y 3807 m2) (E (Y 3807 R0) (E (Y 3807 C4) (E Pk a5))))) eR
lemma eS:a6 en lr ku dg eh wi 8 [cs] Jp bo=true:=by decide +kernel
lemma rO:Z en bo 8 [cs]:=c0 (G (F o3)) (E (a3 (F (F (I d0))) J2) (E (Y 3999 m2) (E (Y 3999 R0) (E (Y 3999 C4) (E (a3 (G (H (I d0))) Po) a5))))) eS
lemma eT:a6 en lr ku dg dm 0x8e18a3 8 [cq,cs] Jq bd=true:=by decide +kernel
lemma rP:Z en bd 8 [cq,cs]:=c0 (I (F o3)) (E J2 (E (Y 4063 m2) (E (Y 4063 R0) (E (Y 4063 C4) a5)))) eT
lemma rQ:Z en bd 8 [cs]:=c8 cq (I (F (F d0))) rO (c7 (F (H (G c6))) rP)
lemma rR:Z en bd 8 []:=c8 cs (F (F (F d0))) rN (c7 (H (H (H b9))) rQ)
lemma Pt:V en bd 8:=k6 rR
lemma eU:a6 dc eg dz cl es 0x249259628a28a2921 11 [] Jr bd=true:=by decide +kernel
lemma Pu:V dc bd 11:=e7 (F (F o3)) (E rJ (E P9 (E (Y 4063 Nd) (E Mt (E rM (E Pt (E (Y 4063 I5) (E (Y 4063 m6) (E (Y 4063 I7) (E Rh (E (Y 4063 Nf) a5))))))))))) eU
lemma rS:Z dc bd 11 []:=Y7 [] Pu
lemma eV:a6 dc eg dz cl 2080 2146 11 [cr] Js bh=true:=by decide +kernel
lemma rT:Z dc bh 11 [cr]:=c0 (H (F o3)) (E Mm (E Q5 a5)) eV
lemma rU:V ej aF 9:=U (H (F (F d0))) Mq
lemma eW:a6 dc eg dz cl 2080 2145 11 [4032,cr] Jt aF=true:=by decide +kernel
lemma rV:Z dc aF 11 [4032,cr]:=c0 (G (H o3)) (E rU (E Os a5)) eW
lemma rW:V 212211 bi 8:=U (G (H (F d0))) A0
lemma rX:V lu bi 8:=U (I (H (F d0))) Ap
set_option maxHeartbeats 0 in
lemma eX:a6 14646775 9704610 4942165 cm fk 0x23924921861 10 [] Ju bi=true:=by decide +kernel
lemma rY:V 14646775 bi 10:=e7 (I (H o3)) (E rW (E (Y 4091 R7) (E rX (E (Y 4091 u9) (E (Y 4091 C0) (E (Y 4091 Pe) (E (Y 4091 P7) a5))))))) eX
lemma rZ:V 937393600 bi 10:=U (F (H (F d0))) rY
lemma eY:a6 dc eg dz cl 32 32 11 [4032,cu,cr] Jv bi=true:=by decide +kernel
lemma sA:Z dc bi 11 [4032,cu,cr]:=c0 (F (H o3)) (E rZ a5) eY
lemma eZ:a6 dc eg dz cl 32 32 11 [4032,da,cu,cr] Jw ay=true:=by decide +kernel
lemma sB:Z dc ay 11 [4032,da,cu,cr]:=c0 (H (H o3)) (E Q9 a5) eZ
lemma fA:a6 dc eg dz cl 32 34 11 [4032,da,cu,cr,cp] Jx be=true:=by decide +kernel
lemma sC:Z dc be 11 [4032,da,cu,cr,cp]:=c0 (G (G m9)) (E Cj a5) fA
lemma fB:a6 dc eg dz cl 32 33 11 [4032,da,cu,cr,cq,cp] Jy aN=true:=by decide +kernel
lemma sD:Z dc aN 11 [4032,da,cu,cr,cq,cp]:=c0 (I (G m9)) (E Ai a5) fB
lemma sE:V oe az 9:=U (H (H (F d0))) P2
lemma fC:a6 dc eg dz cl 32 33 11 [4032,da,cu,cr,cq,co,cp] Jz az=true:=by decide +kernel
lemma sF:Z dc az 11 [4032,da,cu,cr,cq,co,cp]:=c0 (F (G m9)) (E sE a5) fC
lemma fD:a6 dc eg dz cl 32 34 11 [4032,da,cu,ct,cr,cq,co,cp] Ka bj=true:=by decide +kernel
lemma sG:Z dc bj 11 [4032,da,cu,ct,cr,cq,co,cp]:=c0 (H (G m9)) (E P1 a5) fD
lemma fE:a6 dc eg dz cl 32 33 11 [4032,da,cu,ct,cr,cq,cz,co,cp] Kb bf=true:=by decide +kernel
lemma sH:Z dc bf 11 [4032,da,cu,ct,cr,cq,cz,co,cp]:=c0 (G (I m9)) (E Mi a5) fE
lemma sI:a8 7633633728 5:=b4 (U (G (G (H d0))) (a1 B6))
lemma sJ:a8 7633661952 4:=b4 (U (I (G (H d0))) (a1 C4))
lemma sK:a8 886259712 4:=b4 (U (F (G (H d0))) (a1 Bp))
def Eu:List J:=[⟨3520,0x7fffc0000000001fff,0x300c0e0180c0180301800002100208882387,0x7fffc0000000001c78,0x300c0e0180c0180301ffffc2100208883c78,0x300c0e0180c0180301800002100208882000,vc,0,vc,0x1040041041001041041041⟩,⟨0x37000,0xff80000000000007e000,0x1c0f0700e0700e03c0001c1c400441103c408,0xff800000000000042000,0x1c0f0700e0700e03cff81c1c4004411042408,0x1c0f0700e0700e03c0001c1c4004411000408,wv,0,wv,0x41040001041001000000000041⟩,⟨0xdc0000,0x7fffffff000000000001fff80000,0x6030080300000000006020200008066300810,0x7fffffff00000000000199c80000,0x6030080307fffffff06020200008199c80810,0x6030080300000000006020200008000000810,vo,0,vo,0x40001041041000041041041040⟩,⟨0x37000000,0x3ffff80000000000000000ffe00000000,0x380c000000180700c0181c0c00273880440020,0x3ffff800000000000000008c600000000,0x380c03ffff980700c0181c0c0028c680440020,0x380c000000180700c0181c0c00200080440020,0x41001001040000000,0,0x41001001040000000,0x41041041000040040001041041⟩,⟨0xdc0000000,0x3ffffc0000000000000000003ff00000000000,0x301c060380700e0603039c80100001040,0x3ffffc00000000000000000006300000000000,0x3fffff01c060380700e0603006380100001040,0x301c060380700e0603000080100001040,ve,0,ve,0x1040000000041041041000001⟩,⟨0x41041040,0xffc0000000007ffff800001f000007fe000,0x81000020088410800000404003108004c2081,0xffc0000000007ffff800001c0000033c000,0x81ffc020088410fffff840401c1080033c081,0x8100002008841080000040400010800000081,vg,0,vg,0x1041001041041041001040041⟩,⟨0x82082080,0x3fc000000000007f,0x1245119052310a21442a2a4008421022104078,0x3fc0000000000007,0x1245119052310a21442a2a7fc8421022104007,0x1245119052310a21442a2a4008421022104000,vd,0,vd,0x1001040001041001040041000⟩,⟨0x104104100,0x3ff00001ff803ff8000000003e003e07800000,0x2424000280000900808046000601808102,0x3ff00001ff803ff80000000038003806000000,0x3ff02425ff82bff80900808078003806008102,0x2424000280000900808040000000008102,ww,0,ww,0x41040041000041000041041041⟩,⟨0x410410400,0x3fe0000000000007fc0000fc000001f80,0x4824000a4441042104400129088c044211c00,0x3fe0000000000007fc000070000000380,0x48243fea444104210447fd290870044210380,0x4824000a44410421044001290800044210000,vn,0,vn,0x40001001040000040001041041⟩,⟨0x820820800,0x7fc00000000000000001f8000000,0x21288a4909002494a291512921042198020204,0x7fc0000000000000000060000000,0x21288a49097fe494a291512921042060020204,0x21288a4909002494a291512921042000020204,vp,0,vp,0x40040040041000041041001000⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Yy:Eu=i8 dc eg Kc X:=by rfl
noncomputable abbrev Zp:=u6 dc eg dz cl ez
abbrev Y3:=l7 cl ez vb 11 [4032,da,cu,ct,cr,cq,cz,cs,co,cp] dc Eu
abbrev O3:=Y3.flatMap (fun s=>k5 dc cl ez 10 (true,s))
noncomputable abbrev O0:=v7 dc eg dz cl ez 10
set_option maxHeartbeats 0 in
lemma Xu:(O3.take 8).all (O0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xv:((O3.drop 8).take 23).all (O0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xw:(O3.drop 31).all (O0)=true:=by decide +kernel
lemma Zg:O3.all (O0)=true:=t5 Xu (i4 Xv Xw)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:Y3.all (Zp 11)=true:=A6 dc eg dz cl ez 8 Y3 (by decide +kernel) Zg
lemma sL:Z dc X 11 [4032,da,cu,ct,cr,cq,cz,cs,co,cp]:=F6 Yy (I (I m9)) (E (a1 Aj) (E (a1 w8) (E (a1 z9) (E (a1 q5) (E (a1 I5) (E (a1 J6) (E (a1 m6) (E (a1 m2) (E (a1 R9) (E (a1 sI) (E (a1 J7) (E (a1 J8) (E (a1 C5) (E (a1 x1) (E (a1 An) (E (a1 C4) (E (a1 sJ) (E (a1 sK) a5)))))))))))))))))) fF
lemma sM:Z dc X 11 [4032,da,cu,ct,cr,cq,cz,co,cp]:=c8 cs (H (H (G c6))) sH (c7 (H (G (H d0))) sL)
lemma sN:Z dc X 11 [4032,da,cu,ct,cr,cq,co,cp]:=c8 cz (F (F (G c6))) sG (c7 (G (I (H d0))) sM)
lemma sO:Z dc X 11 [4032,da,cu,cr,cq,co,cp]:=c8 ct (F (G (F c9))) sF (c7 (I (I (H d0))) sN)
lemma sP:Z dc X 11 [4032,da,cu,cr,cq,cp]:=c8 co (G (H (G c6))) sD (c7 (F (I (H d0))) sO)
lemma sQ:Z dc X 11 [4032,da,cu,cr,cp]:=c8 cq (G (I (F c9))) sC (c7 (H (I (H d0))) sP)
lemma sR:Z dc X 11 [4032,da,cu,cr]:=c8 cp (F (H (I c9))) sB (c7 (G (F (H d0))) sQ)
lemma sS:Z dc X 11 [4032,cu,cr]:=c8 da (F (I (G c6))) sA (c7 (I (F (H d0))) sR)
lemma sT:Z dc X 11 [4032,cr]:=c8 cu (F (G (G c6))) rV (c7 (F (F (H d0))) sS)
lemma sU:Z dc X 11 [cr]:=c8 4032 (G (F (G c6))) rT (c7 (H (H (H e0))) sT)
lemma sV:Z dc X 11 []:=c8 cr (G (G (G d0))) rS (c7 (H (G (G e1))) sU)
lemma Pv:a8 dc 11:=b4 (k6 sV)
lemma sW:a8 58902183990 8:=b4 (U (H (F (H d0))) (a1 C1))
lemma sX:a8 42540466215 8:=b4 (U (G (H (H d0))) (a1 Q8))
lemma Pw:a8 tp 8:=b4 (U (I (H (H d0))) (a1 Ng))
lemma Px:a8 io 8:=b4 (U (F (H (H d0))) (a1 z7))
lemma sY:V 6442475904 bd 4:=U (H (H (H d0))) p9
lemma sZ:a8 23991418902 5:=b4 (U (G (G (G e3))) (a1 t4))
def Ev:List J:=[⟨55,0x3fffff0000000000000003fff,0x300300600600e00300180300601c000000410208010810200387,0x3fffff0000000000000003c78,0x300300600600e00300180300601ffffff0410208010810203c78,0x300300600600e00300180300601c000000410208010810200000,rk,0,rk,0x1041000000001041041041040040040001041041⟩,⟨3520,0xfffffc00000000000000000fffc000,0xc00c03801803000c00600c000000018070820010221021c1c400,0xfffffc00000000000000000e3e0000,0xc00c03801803000c00600cfffffc01807082001022102e3e0400,0xc00c03801803000c00600c000000018070820010221020000400,ph,0,ph,0x41001040001040000000001001041041041⟩,⟨0x37000,0x7ff0000000000000000000007f0000000,0x700f01c00e01c00700780000380e00e03810004204403c2020808,0x7ff000000000000000000000430000000,0x700f01c00e01c00700787ff0380e00e0381000420440432020808,0x700f01c00e01c00700780000380e00e0381000420440002020808,po,0,po,0x1000000000040000001000041001040040040000⟩,⟨0xdc0000,0x1fffffffff800000000000000000007fff800000000,0x180300200300000000000030040100300400000801986004040010,0x1fffffffff800000000000000000006679800000000,0x180300200301fffffffff830040100300400000806679804040010,0x180300200300000000000030040100300400000800000004040010,pk,0,pk,0x1041000000000000041041040000040000000⟩,⟨0x37000000,0xfffffe00000000000000000000000000fff8000000000000,0xe00c000000006003801800c0380600c018000471c2008400081020,0xfffffe000000000000000000000000008e38000000000000,0xe00c00fffffe6003801800c0380600c01800048e3a008400081020,0xe00c000000006003801800c0380600c01800040002008400081020,pm,0,pm,0x40000041001040001041001041041041001000⟩,⟨0x41041041,0xfff000000000000ffffff0000000000003f000000fff0000000,0x20500000a00a212085000000082204408810071040009c30404081,0xfff000000000000ffffff0000000000003800000063c0000000,0x205fff00a00a212085ffffff0822044088103810400063c0404081,0x20500000a00a212085000000082204408810001040000000404081,pp,0,pp,0x1001000041001041001041041001041041041040⟩,⟨0x82082082,0x1ffc007ff00000000000001fc07f,0x490510640520c405102881505480019200020820808820401e0078,0x1ffc007ff000000000000001c007,0x490510640520c40510288150549ffd927ff208208088204001c007,0x490510640520c40510288150548001920002082080882040000000,rn,0,rn,0x1041040001040040001041040041000041041041⟩,⟨0x104104104,0xfff000001ffe001fff00000000000000000fc001f81f0000000000,0x250940000a40000128050140280500a1c00038070080808102,0xfff000001ffe001fff00000000000000000e0001c0180000000000,0xfff025095ffe0a5fff0128050140280500ae0001c0180080808102,0x250940000a40000128050140280500a0000000000080808102,pt,0,pt,0x1040041040040000041001041041041041040001⟩,⟨0x410410410,0xffe000000000000000ffe00000000000fe0000000fe00000,0x122242000a45108822421222000952282504108e0110410e200204,0xffe000000000000000ffe000000000007000000001c00000,0x122242ffea45108822421222ffe952282504107001104101c00204,0x122242000a45108822421222000952282504100001104100000204,pn,0,pn,0x40001040000001001040001040001040041041⟩,⟨dt,0x1ffe000000000000003ff8000000007e00000003f80,0x848888921090001248944488a21480005248204106600201013c00,0x1ffe000000000000003ff8000000001800000000380,0x848888921091fff248944488a21483ffd248204101800201010380,0x848888921090001248944488a21480005248204100000201010000,pl,0,pl,0x1041000001000040041041040040041000041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Yz:Ev=i8 dj gc Kd bd:=by rfl
noncomputable abbrev Zq:=u6 dj gc fq cw eb
abbrev Y4:=l7 cw eb pa 13 [cq,cz,cs,co,cp] dj Ev
abbrev w4:=Y4.flatMap (fun s=>k5 dj cw eb 12 (true,s))
noncomputable abbrev w3:=v7 dj gc fq cw eb 12
set_option maxHeartbeats 0 in
lemma Xx:(w4.take 1).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xy:((w4.drop 1).take 3).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xz:((w4.drop 4).take 7).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ya:((w4.drop 11).take 1).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yb:((w4.drop 12).take 4).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yc:((w4.drop 16).take 5).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yd:((w4.drop 21).take 2).all (w3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ye:(w4.drop 23).all (w3)=true:=by decide +kernel
lemma Zh:w4.all (w3)=true:=t5 Xx (i4 Xy (i4 Xz (i4 Ya (i4 Yb (i4 Yc (i4 Yd Ye))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:Y4.all (Zq 13)=true:=A6 dj gc fq cw eb 10 Y4 (by decide +kernel) Zh
lemma tA:Z dj bd 13 [cq,cz,cs,co,cp]:=F6 Yz (F (I m9)) (E rH (E Pg (E Pm (E rI (E Q4 (E (Y 4063 Pv) (E Bs (E Pp (E S0 (E (Y 4063 sW) (E Pt (E (Y 4063 Bm) (E (Y 4063 sX) (E (Y 4063 Pw) (E (Y 4063 Px) (E S8 (E Pr (E s1 (E Re (E sY (E Bt (E J2 (E (Y 4063 I7) (E (Y 4063 J6) (E (Y 4063 O6) (E (Y 4063 sZ) (E (Y 4063 Pc) a5))))))))))))))))))))))))))) fG
lemma tB:Z dj bd 13 [cz,cs,co,cp]:=c8 cq (I (F (F d0))) rG (c7 (I (G (G e3))) tA)
lemma tC:Z dj bd 13 [cz,cs,co]:=c8 cp (F (G (G e3))) qY (c7 (H (G (G e3))) tB)
lemma tD:Z dj bd 13 [cs,co]:=c8 cz (G (I (G e3))) qX (c7 (I (I (G e3))) tC)
lemma tE:Z dj bd 13 [co]:=c8 cs (F (F (F d0))) qR (c7 (F (I (G e3))) tD)
lemma tF:Z dj bd 13 []:=c8 co (H (I (G e3))) qL (c7 (G (F (G e0))) tE)
lemma K3:V dj bd 13:=k6 tF
lemma tG:Z b3 bu 14 bu:=f7 f5 f8 (G (F (G e3))) (a3 (I (G (I c4))) K3)
lemma fH:a6 uu 4630512770 19360907540 fv 32 32 8 [] Ke bn=true:=by decide +kernel
lemma tH:V uu bn 8:=e7 (H (I m9)) (E Pj a5) fH
lemma fI:a6 qj 5704258560 17196728661 o7 32 32 9 [] Kf bn=true:=by decide +kernel
lemma Py:V qj bn 9:=e7 (G (F m9)) (E J0 a5) fI
lemma tI:V mg bf 7:=U (I (F (G e3))) Bj
lemma tJ:Z b3 bn 14 bn:=Sf (I (F m9)) (E tH (E Py (E Pl (E (a3 (G (G (I d0))) Pu) (E (Y 3807 Br) (E (Y 3807 Bq) (E (a3 (G (G (I d0))) Bs) (E (a3 (G (G (I d0))) S0) (E (a3 (F (F (G e3))) tI) (E (a3 (G (G (I d0))) K3) a5)))))))))) wX
lemma tK:Z b3 bo 14 bo:=f7 f5 f8 (H (F (G e3))) (a3 (F (F (I d0))) K3)
lemma tL:Z b3 bq 14 bq:=f7 f5 f8 (G (H (G e3))) (a3 (I (G (G c5))) K3)
lemma tM:Z b3 ci 14 ci:=f7 f5 f8 (I (H (G e3))) Rg
lemma tN:Z b3 bk 14 bk:=f7 f5 f8 (F (H (G e3))) Rf
lemma tO:Z b3 bd 14 bd:=f7 f5 f8 (H (H (G e3))) K3
lemma tP:Z b3 aN 14 aN:=f7 f5 f8 (G (G (I e3))) Nz
lemma tQ:Z b3 bf 14 bf:=f7 f5 f8 (I (G (I e3))) J5
lemma tR:Z b3 be 14 be:=f7 f5 f8 (F (G (I e3))) B4
lemma tS:Z b3 bj 14 bj:=f7 f5 f8 (H (G (I e3))) R1
lemma tT:Z b3 bc 14 bc:=f7 f5 f8 (G (I (I e3))) O7
lemma tU:Z b3 ay 14 ay:=f7 f5 f8 (I (I (I e3))) E3
lemma tV:a8 528222175 10:=b4 (U (F (I (I e3))) (a1 Q2))
lemma tW:a8 25082033623 10:=b4 (U (H (I (I e3))) (a1 Q2))
lemma fJ:a6 de dw dx cm 2080 2145 10 [] Kh aN=true:=by decide +kernel
lemma tX:Z de aN 10 []:=c0 (F (F m9)) (E Ae (E Oo a5)) fJ
lemma tY:V 886263092 bz 9:=U (G (F (I e3))) Py
lemma fK:a6 de dw dx cm 32 32 10 [co] Ki bz=true:=by decide +kernel
lemma tZ:Z de bz 10 [co]:=c0 (H (F m9)) (E tY a5) fK
lemma uA:V gf ca 8:=U (I (F (I e3))) J1
lemma fL:a6 de dw dx cm 32 33 10 [cu,co] Kj ca=true:=by decide +kernel
lemma uB:Z de ca 10 [cu,co]:=c0 (G (H m9)) (E uA a5) fL
lemma uC:V gf bp 8:=U (F (F (I e3))) J1
lemma fM:a6 de dw dx cm 32 33 10 [4032,cu,co] Kk bp=true:=by decide +kernel
lemma uD:Z de bp 10 [4032,cu,co]:=c0 (I (H m9)) (E uC a5) fM
lemma uE:V jh br 8:=U (H (F (I e3))) J0
lemma fN:a6 de dw dx cm 32 33 10 [4032,da,cu,co] Kl br=true:=by decide +kernel
lemma uF:Z de br 10 [4032,da,cu,co]:=c0 (F (H m9)) (E uE a5) fN
lemma fO:a6 wy 335545376 553650517 jt 32 32 7 [] Km ay=true:=by decide +kernel
lemma uG:V wy ay 7:=e7 (H (H m9)) (E Z2 a5) fO
lemma uH:V 872631604 bg 7:=U (G (H (I e3))) uG
lemma uI:V 357913941 bf 8:=U (I (H (I e3))) Mr
lemma S1:a8 qz 6:=b4 (U (F (H (I e3))) (a1 Bl))
lemma S2:a8 ra 6:=b4 (U (H (H (I e3))) (a1 w9))
lemma fP:a6 ex lx kr cx eh 0x238e2861 8 [] Kn ay=true:=by decide +kernel
lemma uJ:Z ex ay 8 []:=c0 (G (G n0)) (E (Y 2047 S1) (E (Y 2047 S2) (E Cl (E B5 (E K1 a5))))) fP
lemma Pz:V 83906565 bi 4:=U (G (G (F e3))) p8
lemma fQ:a6 ex lx kr cx dm 0x8e1862 8 [cp] Ko bi=true:=by decide +kernel
lemma uK:Z ex bi 8 [cp]:=c0 (I (G n0)) (E (Y 4091 R8) (E (Y 4091 S1) (E (Y 4091 S2) (E Pz a5)))) fQ
lemma fR:a6 ex lx kr cx dt 0x8218618a2 8 [da,cp] Kp aF=true:=by decide +kernel
lemma uL:Z ex aF 8 [da,cp]:=c0 (F (G n0)) (E (Y 4087 R8) (E (Y 4087 x0) (E (Y 4087 S1) (E (Y 4087 S2) (E Bg (E E5 a5)))))) fR
lemma gI:a6 ex lx kr cx dm 0x8e1862 8 [da,cu,cp] Lg az=true:=by decide +kernel
lemma wQ:Z ex az 8 [da,cu,cp]:=c0 (H (G n0)) (E (Y 4079 x0) (E (Y 4079 S1) (E (Y 4079 S2) (E H5 a5)))) gI
lemma gJ:a6 ex lx kr cx eh 0x238a28a2 8 [da,cu,ct,cp] Lh X=true:=by decide +kernel
lemma wR:Z ex X 8 [da,cu,ct,cp]:=c0 (G (I n0)) (E (a1 I2) (E (a1 Bo) (E (a1 R8) (E (a1 x0) (E (a1 R3) a5))))) gJ
lemma uM:Z ex X 8 [da,cu,cp]:=c8 ct (F (G (F c9))) wQ (c7 (I (G (F e3))) wR)
lemma uN:Z ex X 8 [da,cp]:=c8 cu (F (G (G c6))) uL (c7 (F (G (F e3))) uM)
lemma uO:Z ex X 8 [cp]:=c8 da (F (I (G c6))) uK (c7 (H (G (F e3))) uN)
lemma uQ:Z ex X 8 []:=c8 cp (F (H (I c9))) uJ (c7 (G (G (H c6))) uO)
lemma uR:a8 ex 8:=b4 (k6 uQ)
lemma K4:a8 el 8:=b4 (U (G (I (F e3))) (a1 uR))
lemma fS:a6 rp 344981504 677380096 65535 32 32 5 [] Kq ay=true:=by decide +kernel
lemma Qa:V rp ay 5:=e7 (I (I n0)) (E E0 a5) fS
lemma uS:V 613564452 bg 5:=U (I (I (F e3))) Qa
lemma uT:V 613419300 bg 5:=U (F (I (F e3))) Qa
lemma uU:V jj bg 5:=U (H (I (F e3))) Cl
lemma uV:V 220533 bg 6:=U (G (F (F e3))) Rl
lemma uW:V lp az 9:=U (I (F (F e3))) Ro
lemma Qb:V wx bg 9:=U (F (F (F e3))) uW
lemma fT:a6 de dw dx cm ia 0x208e49248618a2 10 [4032,da,cu,ct,co] Kr cg=true:=by decide +kernel
lemma uX:Z de cg 10 [4032,da,cu,ct,co]:=c0 (F (I n0)) (E (Y 3838 C2) (E (a3 (H (F (F e3))) uH) (E (a3 (G (I (G d4))) uI) (E (Y 3838 K4) (E (a3 (H (F (F e3))) uS) (E (a3 (H (F (F e3))) uT) (E (a3 (H (F (F e3))) uU) (E (a3 (H (F (F e3))) uV) (E (a3 (H (F (F e3))) Qb) a5))))))))) fT
lemma uY:V lw bf 4:=U (G (H (F e3))) Af
lemma uZ:V jk bf 4:=U (I (H (F e3))) u8
set_option maxHeartbeats 0 in
lemma fU:a6 de dw dx cm ix 0x9249659618a2 10 [63,4032,da,cu,ct,co] Ks bf=true:=by decide +kernel
lemma vA:Z de bf 10 [63,4032,da,cu,ct,co]:=c0 (H (I n0)) (E (Y 3839 w8) (E (Y 3839 C2) (E (Y 3839 K4) (E Af (E uY (E uZ (E (Y 3839 w6) (E (Y 3839 J3) a5)))))))) fU
lemma vB:Z de bf 10 [4032,da,cu,ct,co]:=c8 63 (F (H (F e3))) uX (c7 (H (H (F e3))) vA)
lemma vC:Z de bf 10 [4032,da,cu,co]:=c8 ct (H (F (H c9))) uF (c7 (G (G (H e3))) vB)
lemma vD:Z de bf 10 [4032,cu,co]:=c8 da (I (G (H e3))) uD (c7 (F (G (H e3))) vC)
lemma vE:Z de bf 10 [cu,co]:=c8 4032 (I (H (H c9))) uB (c7 (H (G (H e3))) vD)
lemma vF:Z de bf 10 [co]:=c8 cu (I (F (H c9))) tZ (c7 (G (I (H e3))) vE)
lemma vG:V mw be 9:=U (I (I (H e3))) O9
lemma vH:V el be 9:=U (F (I (H e3))) Bk
lemma fV:a6 de dw dx cm 2080 2080 10 [cs,co] Kt be=true:=by decide +kernel
lemma vI:Z de be 10 [cs,co]:=c0 (G (F n0)) (E vG (E vH a5)) fV
lemma fW:a6 de dw dx cm 2080 2080 10 [cq,cs,co] Ku ay=true:=by decide +kernel
lemma vJ:Z de ay 10 [cq,cs,co]:=c0 (I (F n0)) (E Bk (E O9 a5)) fW
lemma vK:V js bh 8:=U (H (I (H e3))) B9
lemma fX:a6 de dw dx cm 32 33 10 [cq,cs,co,cp] Kv bh=true:=by decide +kernel
lemma vL:Z de bh 10 [cq,cs,co,cp]:=c0 (F (F n0)) (E vK a5) fX
lemma fY:a6 de dw dx cm 32 33 10 [4032,cq,cs,co,cp] Kw az=true:=by decide +kernel
lemma vM:Z de az 10 [4032,cq,cs,co,cp]:=c0 (H (F n0)) (E B9 a5) fY
lemma vN:V ie bi 6:=U (G (F (H e3))) E9
lemma vO:V fx bi 4:=U (I (F (H e3))) p9
set_option maxHeartbeats 0 in
lemma fZ:a6 de dw dx cm dt 0x924965863 10 [4032,ct,cq,cs,co,cp] Kx bi=true:=by decide +kernel
lemma vQ:Z de bi 10 [4032,ct,cq,cs,co,cp]:=c0 (G (H n0)) (E vN (E (Y 4091 K4) (E vO (E Pz (E (Y 4091 J9) (E (Y 4091 u9) a5)))))) fZ
lemma Bu:a8 mw 8:=b4 (U (F (F (H e3))) (a1 R7))
lemma Qc:a8 fc 8:=b4 (U (H (F (H e3))) (a1 Bu))
lemma Qd:a8 5591061 3:=b4 (U (G (H (H e3))) (a1 Ls))
lemma Qe:a8 13844532 3:=b4 (U (I (H (H e3))) (a1 Au))
lemma gA:a6 de dw dx cm se sd 10 [4032,da,ct,cq,cs,co,cp] Ky bg=true:=by decide +kernel
lemma vR:Z de bg 10 [4032,da,ct,cq,cs,co,cp]:=c0 (I (H n0)) (E (Y 4094 w8) (E (Y 4094 C2) (E (Y 4094 Bu) (E (Y 4094 Qc) (E (Y 4094 K4) (E (Y 4094 y8) (E (Y 4094 u9) (E (Y 4094 J8) (E (Y 4094 Z4) (E (Y 4094 C5) (E (Y 4094 z4) (E (Y 4094 w6) (E (Y 4094 I6) (E (Y 4094 z3) (E (Y 4094 K0) (E (Y 4094 J3) (E (Y 4094 Bh) (E (Y 4094 Qd) (E (Y 4094 Qe) (E Qb a5)))))))))))))))))))) gA
lemma gB:a6 de dw dx cm dm 0x8a28a2 10 [63,4032,da,ct,cq,cs,co,cp] Kz aF=true:=by decide +kernel
lemma vS:Z de aF 10 [63,4032,da,ct,cq,cs,co,cp]:=c0 (F (H n0)) (E (Y 4087 w8) (E (Y 4087 C2) (E Be (E E5 a5)))) gB
def Ew:List J:=[⟨53,0x3f000000003f,0x60c1c0c0c30c00840441047,0x3f0000000038,0x60c1c0c0c30ff0840441078,0x60c1c0c0c30c00840441040,yg,0,yg,0x1041041040001001000001040040⟩,⟨3392,0xfc00000000fc0,0x3830603030c0030084882388,0xfc00000000c40,0x3830603030cfc30084882c48,0x3830603030c0030084882008,ta,0,ta,0x40041040001041040041041⟩,⟨0x35000,0x3f000000003f000,0xc0c180c1c0030c110901c410,0x3f0000000023000,0xc0c180c1c3f30c1109023410,0xc0c180c1c0030c1109000410,wk,0,wk,0x1041000000040040041001001001⟩,⟨0xd40000,0x3fffffc0000003ffc0000,0x10000000100102012100800,0x3fffffc0000002dec0000,0x103fffffd0010202dec0800,0x10000000100102000000800,wo,0,wo,0x1041001041001041041041041041⟩,⟨0x35000000,0xfffc0000000000ffc0000000,0x20302020c20c620220020,0xfffc000000000039c0000000,0xfffe0302020c2039e0220020,0x20302020c200020220020,tb,0,tb,0x41001041040000041041041⟩,⟨0x1041041,0x3fff00000003ff000,0xa16251400046142002e3081,0x3fff000000011c000,0xa162517fff461420011c081,0xa1625140004614200000081,td,0,td,0x41000000041041041041041001⟩,⟨0x4104104,0x1fc03fc00000007c3c00000,0x5400c80054518601c1c04102,0x1fc03fc0000000602000000,0x55fccbfc5451860602004102,0x5400c8005451860000004102,vq,0,vq,0x1040041041040040001041041041⟩,⟨0x10410410,0xfe000000000fc0f800000fc0,0x14910488920183812108c44,0xfe000000000fc0c000000380,0xff491048892fd8c012108384,0x14910488920180012108004,0,0,0,0x1041041041041041041041041041⟩,⟨eh,0x3fc0000003f003c00003f,0xa0a002a3228a00842c010238,0x3fc0000003f0010000007,0xa0a3fea3228a3f8410010207,0xa0a002a3228a008400010200,vh,0,vh,0x1001041041001001040001041040⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Za:Ew=i8 de dw La X:=by rfl
noncomputable abbrev Zr:=u6 de dw dx cm eu
abbrev Y5:=l7 cm eu sl 10 [63,4032,da,cu,ct,cq,cs,co,cp] de Ew
abbrev O4:=Y5.flatMap (fun s=>k5 de cm eu 9 (true,s))
noncomputable abbrev O1:=v7 de dw dx cm eu 9
set_option maxHeartbeats 0 in
lemma Yf:(O4.take 8).all (O1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yg:((O4.drop 8).take 10).all (O1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yh:(O4.drop 18).all (O1)=true:=by decide +kernel
lemma Zi:O4.all (O1)=true:=t5 Yf (i4 Yg Yh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:Y5.all (Zr 10)=true:=A6 de dw dx cm eu 7 Y5 (by decide +kernel) Zi
lemma vT:Z de X 10 [63,4032,da,cu,ct,cq,cs,co,cp]:=F6 Za (H (H n0)) (E (a1 w8) (E (a1 C2) (E (a1 Bu) (E (a1 Qc) (E (a1 K4) (E (a1 y8) (E (a1 u9) (E (a1 J8) (E (a1 Z4) (E (a1 C5) (E (a1 z4) (E (a1 w6) (E (a1 I6) (E (a1 z3) (E (a1 K0) (E (a1 J3) (E (a1 Bh) (E (a1 Qd) (E (a1 Qe) a5))))))))))))))))))) gC
lemma vU:Z de X 10 [63,4032,da,ct,cq,cs,co,cp]:=c8 cu (F (G (G c6))) vS (c7 (F (H (H e3))) vT)
lemma vV:Z de X 10 [4032,da,ct,cq,cs,co,cp]:=c8 63 (G (I (G c6))) vR (c7 (H (H (H e3))) vU)
lemma vW:Z de X 10 [4032,ct,cq,cs,co,cp]:=c8 da (F (I (G c6))) vQ (c7 (q6 (G t1)) vV)
lemma vX:Z de X 10 [4032,cq,cs,co,cp]:=c8 ct (F (G (F c9))) vM (c7 (q6 (q0 (G t1))) vW)
lemma vY:Z de X 10 [cq,cs,co,cp]:=c8 4032 (G (F (G c6))) vL (c7 (q0 (q0 (G t1))) vX)
lemma vZ:Z de X 10 [cq,cs,co]:=c8 cp (F (H (I c9))) vJ (c7 (q6 (I t1)) vY)
lemma wA:Z de X 10 [cs,co]:=c8 cq (G (I (F c9))) vI (c7 (q6 (q0 (I t1))) vZ)
lemma wB:Z de X 10 [co]:=c8 cs (H (H (G c6))) vF (c7 (F (I (G e3))) wA)
lemma wC:Z de X 10 []:=c8 co (G (H (G c6))) tX (c7 (G (F (G e0))) wB)
lemma Qf:a8 de 10:=b4 (k6 wC)
lemma wD:a8 31625170973 8:=b4 (U (q0 (q0 (I t1))) (a1 z7))
lemma wE:a8 664697319 10:=b4 (U (q6 (F t1)) (a1 Qf))
lemma wF:a8 453097179 8:=b4 (U (q6 (q0 (F t1))) (a1 E2))
lemma wG:a8 869219571 10:=b4 (U (q0 (q0 (F t1))) (a1 Q2))
lemma wH:a8 40812306470 6:=b4 (U (q6 (H t1)) (a1 P7))
lemma wI:a8 ql 8:=b4 (U (q6 (q0 (H t1))) (a1 E2))
lemma wJ:a8 64440241980 8:=b4 (U (q0 (q0 (H t1))) (a1 E2))
def X6:List J:=[⟨63,0x1fffffffffffc000000000000000003fffff,0x1800180030003000700018000c0018003000e00000000000008101020010404040038387,0x1fffffffffffc000000000000000003c7c78,0x1800180030003000700018000c0018003000ffffffffffffc081010200104040403c7c78,0x1800180030003000700018000c0018003000e00000000000008101020010404040000000,kn,0,kn,0x40041000041041041041041040040041041041041001041040040041041041⟩,⟨4032,0x7ffffffe00000000000000000000000003fffc00000,0xe000e003c001c0038000e0007000e00000000000e001c003c10200040420808783c40400,0x7ffffffe0000000000000000000000000387c000000,0xe000e003c001c0038000e0007000e7ffffffe000e001c003c1020004042080b87c040400,0xe000e003c001c0038000e0007000e00000000000e001c003c10200040420808000040400,kq,0,kq,0x41000041001040000040041041040001040040000040040041041041041041⟩,⟨0x3f000,0x3fff80000000000000000000000000000003fc000000000,0xf001f003c001e003c000f000f80000003c00f000f001e003c0200020808401f0804080808,0x3fff800000000000000000000000000000020c000000000,0xf001f003c001e003c000f000f83fff803c00f000f001e003c02000208084020c804080808,0xf001f003c001e003c000f000f80000003c00f000f001e003c020002080840000804080808,lj,0,lj,0x1001041040040040040041041041001001001001001040000000001001040000⟩,⟨0xfc0000,0xffffffffffffc000000000000000000000000000001ffffc00000000000,0x7000e000c000e00000000000000007000c00300070006000c0000004007387001008001010,0xffffffffffffc0000000000000000000000000000018c78c00000000000,0x7000e000c000e00ffffffffffffc07000c00300070006000c0000004018c78c01008001010,0x7000e000c000e00000000000000007000c00300070006000c0000004000000001008001010,li,0,li,0x1000040041001041041041040041001000000000041041001041041041001041⟩,⟨0x3f000000,0x7fffffff000000000000000000000000000000000000000fffe0000000000000000,0x78007000000000001c000f00070003800f001c0038003800700000478f08008200010102020,0x7fffffff000000000000000000000000000000000000000870e0000000000000000,0x780070007fffffff1c000f00070003800f001c00380038007000004870e8008200010102020,0x78007000000000001c000f00070003800f001c0038003800700000400008008200010102020,ll,0,ll,0x1040000000040001001001041040001040040041040041041001001041041041⟩,⟨0xfc0000000,0x7fffffff80000000000000000000000000000000000000000003fff00000000000000000000,0x7000f000e000f00078003c007000e001c001c0038003c7880010000002020204040,0x7fffffff8000000000000000000000000000000000000000000038700000000000000000000,0x7ffffffff000f000e000f00078003c007000e001c001c003800038780010000002020204040,0x7000f000e000f00078003c007000e001c001c003800000080010000002020204040,km,0,km,0x1001001041001041040000000040040001041041000000000041040040040⟩,⟨0x41041041,0x7fff80000000000000007fffffff8000000000000000000007f0000000fffc000000000,0x80280000005000504090102800000000101040208020804100400708100008e0c080408081,0x7fff80000000000000007fffffff80000000000000000000078000000071f0000000000,0x802ffff8005000504090102ffffffff81010402080208041004078081000071f0080408081,0x80280000005000504090102800000000101040208020804100400008100000000080408081,lk,0,lk,0x1001041040040041001041041041001041001041041040000000041041041040⟩,⟨0x82082082,0xfffe00000003fffc0000000000000003fc0007f,0x11101210144012202840121009080490124400005110522000004081020108101003c000078,0xfffe00000003fffc00000000000000003c00007,0x111012101440122028401210090804901244fffe51105223fffc40810201081010003c00007,0x111012101440122028401210090804901244000051105220000040810201081010000000000,kp,0,kp,0x41000000040001040041041040040001001000000000041041041040041041⟩,⟨0x104104104,0x7fff80000000ffff0000ffff8000000000000000000000000003f8000fe03f0000000000000,0x22808a00000092000000114002800a0014002400480048380000e0070020100810102,0x7fff80000000ffff0000ffff8000000000000000000000000003c0000f00380000000000000,0x7fff8022808affff0092ffff80114002800a001400240048004bc0000f00380020100810102,0x22808a00000092000000114002800a001400240048004800000000000020100810102,ln,0,ln,0x1041001001041000041041000041040040041041001041041041001041041001⟩,⟨0x208208208,0x1fffc000000000000000000000007f80,0x2224244429102448512024241222092424902920a2480000a49081020402102040201007c00,0x1fffc000000000000000000000000380,0x2224244429102448512024241222092424902920a249fffca49081020402102040201000380,0x2224244429102448512024241222092424902920a2480000a49081020402102040201000000,lh,0,lh,0x1000040000001040001040001000040041000001041001040000000040001000⟩,⟨0x410410410,0x7fff000000000000000000007fff0000000000000000000ff000000003fc0000000,0x44108810000488282044041204090410000424904808481090102087004204083840020204,0x7fff000000000000000000007fff000000000000000000078000000000780000000,0x44108817fff488282044041204090417fff424904808481090102078004204080780020204,0x44108810000488282044041204090410000424904808481090102000004204080000020204,kl,0,kl,0x41041041000001041001001000040041040041041041001001041041⟩,⟨dt,0xffff00000000000000000001fffe000000000000001fc000000003f8000,0x408841084220811000008888448422084820908000012112422204040818c001004023c0000,0xffff00000000000000000001fffe0000000000000007000000000038000,0x4088410842208110ffff88884484220848209081ffff2112422204040807000100402038000,0x408841084220811000008888448422084820908000012112422204040800000100402000000,ko,0,ko,0x40041041001041041040040040001000040040041001001041041041000041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma Zb:X6=i8 b3 ey Lb (B 4095):=by rfl
noncomputable abbrev Zs:=u6 b3 ey fe cn cv
abbrev Y6:List h8:=[⟨0,a0f kg (e9 X6),X6⟩]
abbrev i6:=Y6.flatMap (fun s=>k5 b3 cn cv 13 (true,s))
noncomputable abbrev k3:=v7 b3 ey fe cn cv 13
noncomputable abbrev r0:=v7 b3 ey fe cn cv 12
abbrev W8:=(i6.take 1).flatMap (k5 b3 cn cv 12)
set_option maxHeartbeats 0 in
lemma Va:(W8.take 30).all (r0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vb:(W8.drop 30).all (r0)=true:=by decide +kernel
lemma Vv:W8.all (r0)=true:=t5 Va Vb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:(i6.take 1).all (k3)=true:=C6 b3 ey fe cn cv 10 (i6.take 1) (by decide +kernel) Vv
abbrev W9:=((i6.drop 1).take 1).flatMap (k5 b3 cn cv 12)
set_option maxHeartbeats 0 in
lemma Vc:(W9.take 14).all (r0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vd:(W9.drop 14).all (r0)=true:=by decide +kernel
lemma Vw:W9.all (r0)=true:=t5 Vc Vd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:((i6.drop 1).take 1).all (k3)=true:=C6 b3 ey fe cn cv 10 ((i6.drop 1).take 1) (by decide +kernel) Vw
set_option maxHeartbeats 0 in
lemma Yk:((i6.drop 2).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yl:((i6.drop 3).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ym:((i6.drop 5).take 2).all (k3)=true:=by decide +kernel
abbrev X0:=((i6.drop 7).take 1).flatMap (k5 b3 cn cv 12)
set_option maxHeartbeats 0 in
lemma Ve:(X0.take 29).all (r0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vf:(X0.drop 29).all (r0)=true:=by decide +kernel
lemma Vx:X0.all (r0)=true:=t5 Ve Vf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:((i6.drop 7).take 1).all (k3)=true:=C6 b3 ey fe cn cv 10 ((i6.drop 7).take 1) (by decide +kernel) Vx
set_option maxHeartbeats 0 in
lemma Yo:((i6.drop 8).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yp:((i6.drop 9).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yq:((i6.drop 10).take 1).all (k3)=true:=by decide +kernel
abbrev N4:=((i6.drop 11).take 1).flatMap (k5 b3 cn cv 12)
set_option maxHeartbeats 0 in
lemma Vg:(N4.take 6).all (r0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vh:((N4.drop 6).take 9).all (r0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vi:(N4.drop 15).all (r0)=true:=by decide +kernel
lemma Vy:N4.all (r0)=true:=t5 Vg (i4 Vh Vi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:((i6.drop 11).take 1).all (k3)=true:=C6 b3 ey fe cn cv 10 ((i6.drop 11).take 1) (by decide +kernel) Vy
set_option maxHeartbeats 0 in
lemma Ws:((i6.drop 12).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wt:((i6.drop 13).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wu:((i6.drop 15).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wv:((i6.drop 17).take 6).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ww:((i6.drop 23).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:((i6.drop 24).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wy:((i6.drop 25).take 4).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wz:((i6.drop 29).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xa:((i6.drop 30).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xb:((i6.drop 31).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xc:((i6.drop 33).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xd:((i6.drop 35).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xe:((i6.drop 36).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xf:((i6.drop 37).take 3).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xg:(i6.drop 40).all (k3)=true:=by decide +kernel
lemma Zj:i6.all (k3)=true:=t5 Yi (i4 Yj (i4 Yk (i4 Yl (i4 Ym (i4 Yn (i4 Yo (i4 Yp (i4 Yq (i4 Yr (i4 Ws (i4 Wt (i4 Wu (i4 Wv (i4 Ww (i4 Wx (i4 Wy (i4 Wz (i4 Xa (i4 Xb (i4 Xc (i4 Xd (i4 Xe (i4 Xf Xg)))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:Y6.all (Zs 14)=true:=A6 b3 ey fe cn cv 11 Y6 (by decide +kernel) Zj
lemma wK:Z b3 (B 4095) 14 (B 4095):=Sa Zb Zv (E (Y 4095 Nw) (E (Y 4095 Ao) (E (Y 4095 tV) (E (Y 4095 tW) (E (Y 4095 Qf) (E (Y 4095 Br) (E (Y 4095 Pv) (E (Y 4095 D9) (E (Y 4095 z9) (E (Y 4095 Ns) (E (Y 4095 Nu) (E (Y 4095 H3) (E (Y 4095 Nt) (E (Y 4095 w8) (E (Y 4095 K2) (E (Y 4095 Mo) (E (Y 4095 wD) (E (Y 4095 Pq) (E (Y 4095 Pc) (E (Y 4095 J3) (E (Y 4095 Bn) (E (Y 4095 t4) (E (Y 4095 J9) (E (Y 4095 Pf) (E (Y 4095 u9) (E (Y 4095 wE) (E (Y 4095 wF) (E (Y 4095 wG) (E (Y 4095 z7) (E (Y 4095 Bq) (E (Y 4095 Q8) (E (Y 4095 wH) (E (Y 4095 Pw) (E (Y 4095 wI) (E (Y 4095 wJ) (E (Y 4095 Px) (E (Y 4095 I7) (E (Y 4095 J8) (E (Y 4095 Pb) (E (Y 4095 Bo) (E (Y 4095 R9) (E (Y 4095 Nv) (E (Y 4095 R3) a5))))))))))))))))))))))))))))))))))))))))))) gD
abbrev Wd:List ℕ:=[3067,3835,4027,3963,3579,2043,4091,3055,3823,4015,3951,3567,2031,4079,3070,3838,4030,3966,3582,2046,4094,3069,3837,4029,3965,3581,2045,4093,3063,3831,4023,3959,3575,2039,4087,3039,3807,3999,3935,3551,2015,4063,3071,3839,4031,3967,3583,2047,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:a4 b3 h9 fe cn 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:(l7 cn 0 0 14 [] b3 (i8 b3 h9 [] X)).all (fun s=>Wd.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:a8 b3 14:=Up Wh f5 Un (E hO (E hQ (E hU (E hV (E hW (E hY (E hZ (E mT (E mU (E mV (E mW (E mX (E mY (E mZ (E nA (E nB (E nC (E nD (E nE (E nF (E nG (E nH (E nI (E nJ (E nK (E nL (E nM (E nN (E nO (E nP (E oK (E oL (E oM (E oN (E qH (E tG (E tJ (E tK (E tL (E tM (E tN (E tO (E tP (E tQ (E tR (E tS (E tT (E tU (E wK a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev N5:List (Nat×Nat):=[(11,29),(11,5),(29,23),(29,17),(29,30),(0,18),(24,12),(23,34),(12,10),(6,28),(18,4),(12,22),(18,16),(17,31),(16,7),(0,25),(6,1),(12,19),(12,13),(11,32),(10,8),(4,26),(8,2),(7,20),(6,14),(5,33),(4,9),(2,27),(2,3),(1,21),(0,15)]
abbrev x5:Nat:=7036029572
lemma Dq:x5≠0/\x5≠b3:=by decide +kernel
lemma Tx:u4 (Ek.map (fun p=>(x5:ℕ).testBit (6*p.1.val+p.2.val)))=x5:=by decide +kernel
lemma Vk:k4 N5 b3=b3:=by decide +kernel
lemma Um:k4 N5 x5=h9&&&b3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:(E6 b3).image (k4 N5)=E6 b3:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,X3 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7036029572:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i9 b3 (E6 b3) (f6 v9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=a08.mp Wi i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,a0e,a1c] at hm
    rcases hm with (h0 | h1) | hmem
    . exact a0d h0
    . exact a0c (a0d h1)
    . by_cases hx0:f6 v9 i=0
      . exact a0d hx0
      . by_cases hx1:f6 v9 i=b3
        . exact a0c (a0d hx1)
        . obtain ⟨u,hu,heq⟩:=a0i.mp hmem
          exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact a0d (Uv Em (a1i h))
 have hfin:f6 (G7 C.gates v9) C.output=x5:=by
  rw [← Tx,f6,Vm,List.map_map]
  congr 1;unfold v9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=M4 (nu2:=1) (Vn x5 C.gates hF Dq.1 Dq.2 12 v9 (E6 b3) Em Xk hinv C.output hfin) hs (by rw [Rz];exact hN)
 have moved:=Ct N5 b3 x5 14 1 (E6 b3) hb
 rw [Vk,Um,Ul] at moved
 exact Ur moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Zc (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7036029572:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124827__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def X4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,9]⟩,⟨.or,[2,11]⟩,⟨.or,[0,13]⟩,⟨.or,[12,14]⟩,⟨.or,[3,7]⟩,⟨.or,[4,10]⟩,⟨.or,[1,8]⟩,⟨.or,[6,16]⟩,⟨.or,[13,19]⟩,⟨.and,[17,20]⟩,⟨.and,[15,18]⟩,⟨.or,[21,22]⟩,⟨.or,[1,12]⟩,⟨.and,[16,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem Yu:PEqualNP.MetaComplexity.FanInTwo X4:=by
 intro g hg
 simp only [X4,a0l,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124827__k15_aux
open PEqualNP.Outside.V_meta_124827__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124827__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7036029572 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7036029572 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨X4, Yu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Zc C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
