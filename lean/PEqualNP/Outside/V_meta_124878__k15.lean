import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124878__k15_aux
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
def j3:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j3 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j3 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j3 k (nu - 1) (insert z av))
def k8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k8 u (un - 1) (insert z av0) av)
def Cj (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Cj bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\p9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A0 {k nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j3 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J3 {k n nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j3 bop uop goal n nu2 av:=by
 have h1:j3 bop uop goal k nu2 av:=A0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem B6 {k nu:ℕ} {av1 av2:Finset α} (h:j3 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j3 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem P3 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k8 bop uop u un av0 av1) (e:av2 ⊆ av1):k8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Bh {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k8 bop uop u un av0 av) (hb:j3 bop uop goal m mn av) :
  j3 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A0 (B6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem At {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av) :
 k8 bop uop (u+1) un av0 av:=Or.inl h
theorem Av {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k8 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
theorem Aw {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k8 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Ar {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k8 bop uop u un av0 s) (hs:p9 bop uop isU s z s') :
  k8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Av hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Aw hr ha hz) (Finset.insert_subset_insert z f)
theorem As {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Be {k nu:ℕ} {av:Finset α} (h:j3 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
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
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inl ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,As l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inr ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
theorem Am {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j3 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,B6 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,B6 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Qs (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),i a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Qt (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem P8 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Cj bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E8 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\E8 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Qy {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Rw {isU1 isU2:Bool} {s0 s1 g8:Finset ℕ} {z1 z2:ℕ}
  (h1:p9 bop uop isU1 s0 z1 s1) (h2:p9 bop uop isU2 s1 z2 g8)
  (v:¬ E8 bop uop isU2 z1 s1 z2 g8) :
  (∃ s' ⊆ s0,p9 bop uop isU1 s' z1 g8) \/
  (z2 < z1/\∃ sm,p9 bop uop isU2 s0 z2 sm/\p9 bop uop isU1 sm z1 g8):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [Finset.mem_insert,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert];constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl p
       . exact Or.inr h
   . rw [u,f,Finset.insert_comm]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,Finset.insert_comm]
def C2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\C2 xs ys)
 | _,_=>False
lemma Qx (pfx:List ℕ) {xs ys:List ℕ} (h:C2 xs ys) :
  C2 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Si:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ C2 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [List.eq_nil_of_length_eq_zero j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,Nat.succ.inj j,m⟩
   . exact h yt (Nat.succ.inj j) m hlex'
def q7 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p9 bop uop false s0 z sm/\q7 bop uop un zs sm s) \/
   (0 < un/\p9 bop uop true s0 z sm/\q7 bop uop (un - 1) zs sm s)
lemma Ri {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g8:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:q7 bop uop u2 q s1 g8) :
  q7 bop uop (u1+u2) (p++q) s0 g8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rx {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g8:Finset ℕ} {z:ℕ}
  (h1:q7 bop uop un p s0 s1) (h2:p9 bop uop isU s1 z g8) :
  q7 bop uop (un+isU.toNat) (p++[z]) s0 g8:=by
 apply Ri h1
 cases isU with
 | false=>exact ⟨g8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qu {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q7 bop uop un p s0 s) :
  k8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g8:Finset ℕ),
   k8 bop uop u un0 av0 s1->q7 bop uop un1 p s1 g8 ->
   k8 bop uop (u+p.length) (un0+un1) av0 g8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Ar hr i;have res:=ih (u+1) un0 un1 sm g8 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ar hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g8 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Qo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q7 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q7 bop uop u_prev L s_cur s_prev/\p9 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Rg {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ C2 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q7 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   l8 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p9 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Qo prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Rw zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P3 (Qu hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j3 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Am m
       have z:j3 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A0 (Bh zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Be z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        As (Qm k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:C2 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Qx prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Rx n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Sa {k nu:ℕ} {av0:Finset ℕ} (h:j3 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Be h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Si t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Rg hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Uf {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem l4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Uf L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Tx {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ce {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,e,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,e,Or.inr rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,e,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q8 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J8 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):b6 x 0=x % 64:=by rw [J8];simp
lemma n0 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [J8,J8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma u0 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [n1] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [n0] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [n1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n1,n1,n1,i]
  | succ l=>rw [n0,n0,n0,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k3 K rest
lemma x6:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g1]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',ap];exact h1
  rw [f];unfold g1;have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  k3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (k3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k3;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have h:((32+K - p.2)+64*k3 K e)/64=k3 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma S3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K0 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Sn {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rp {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rz {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma So {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Su {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m2 n
lemma Bg (L:ℕ):m2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m2;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma I2 (L l:ℕ) (hl:l < L):b6 (m2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m2
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*m2 L)/64=m2 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Qn (L:ℕ):g1 L=32*m2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g1 m2;rw [ih];omega
lemma Rr (L:ℕ):shiftRight (g1 L) 5=m2 L:=by
 change (g1 L)>>>5=m2 L;rw [Nat.shiftRight_eq_div_pow,Qn];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma J5 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Bp {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Az:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sv {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Tc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Q6 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,Nat.testBit_xor,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,Nat.testBit_xor,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma Q3 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Q6 (a&&&b) a
lemma Ba (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact Q3 b a
end BitPacked
section MaskOps
def e3 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cb (M a b:ℕ):e3 M a b=e3 M b a:=by
 simp [e3,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E9 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ax {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e3 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e3 M' a' b'):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Ay {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ e9 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e9 M' a'):=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [E9 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r8 (M' w:ℕ):e8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e8;simp
theorem Ak {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e3 M) (e9 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e8 M' w=true)).card <= zs.length /\
    j3 (e3 M') (e9 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e8 M' target=false:=by
   cases h:e8 M' target
   . rfl
   . rcases (r8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e8 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card +
      (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true))
      (e.filter (fun w=>e8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true)).card <=
       (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e8 M' a=true->e8 M' b=true->e8 M' z=true:=by
     intro k n;rw [r8] at k n ⊢;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q6];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e8 M' a=true\/e8 M' b=true\/e8 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r8 M' a).mp k with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.zero_or];exact q
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' b).mp n with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.or_zero];exact l
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e8 M' a <;> cases n:e8 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e8 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e8 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e8 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Ax av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e8 M' z=e8 M' a:=by
     rw [zc,Bool.eq_iff_iff,r8,r8,E9 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if e8 M' a=true then {a} else ∅)
      (e.filter (fun w=>e8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e8 M' a=true
    . have j:j0 M' av (z&&&M'):=by
       rcases (r8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
    . rcases Ay za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u8 l
theorem R7 (l:List Bool) (i:ℕ):(u8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u8];cases b
   . simp
   . simp;omega
lemma L1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma kC (pairs:List (ℕ×ℕ)) (w:ℕ):q5 pairs w=u8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q5 tl w))) (Nat.mul 2 (q5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.1 <;> simp
lemma kB (pairs:List (ℕ×ℕ)) (w:ℕ):q4 pairs w=u8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q4 tl w))) (Nat.mul 2 (q4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.2 <;> simp
lemma Bn {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [kC,R7,Bn]
lemma p6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [kB,R7,Bn]
lemma Ut (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a&&&b)=q5 pairs a&&&q5 pairs b:=by
 apply ar;intro r;rw [ap,p7,p7,p7]
 split_ifs <;> simp
lemma Vw (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a|||b)=q5 pairs a|||q5 pairs b:=by
 apply ar;intro r;rw [aq,p7,p7,p7]
 split_ifs <;> simp
lemma Uk (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a&&&b)=q4 pairs a&&&q4 pairs b:=by
 apply ar;intro r;rw [ap,p6,p6,p6]
 split_ifs <;> simp
lemma Uz (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a|||b)=q4 pairs a|||q4 pairs b:=by
 apply ar;intro r;rw [aq,p6,p6,p6]
 split_ifs <;> simp
lemma Uu {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q5 pairs (M^^^a)=(2^pairs.length - 1)^^^q5 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p7,p7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ul {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q4 pairs (M^^^a)=(2^pairs.length - 1)^^^q4 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p6,p6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def R9 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>R9 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!R9 (p,q)).map fun q=>(p,q))
lemma Q2 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M target cells<->pq ∈ F2 M target cells:=by
 simp only [t0,F2,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:R9 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma R2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [Q2] at e;simp only [F2,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m1 where
 | nil:m1
 | cons:J->ℕ->m1->m1
inductive d8 where
 | nil:d8
 | cons:J->ℕ->ℕ->d8->d8
section FastEval
def d9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):d9 n f=f n:=rfl
theorem z3 {α:Type} (n:ℕ) (f:ℕ->α):I1 n f=f n:=rfl
def c0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d4 (x y:Bool):c0 x y=(x||y):=by cases x <;> rfl
lemma f6 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g7 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Uv (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ua (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y9 ls a s=true:=by
 unfold y9;simp only [d6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d6]
 by_cases h0:beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=Nat.ble_eq.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=Nat.ble_eq.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e1 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e1 d w) ih) ws
theorem y6 (d:Bool):b8 d []=0:=rfl
theorem m3 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(e1 d w)|||b8 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [y6]
 | cons x xs ih=>simp [m3,ih,Nat.or_assoc]
theorem Q8 (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y0,ih,m3,m3,y6,Nat.or_zero,Nat.or_comm]
theorem k7 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(e1 d w).testBit r):=by
 induction ws with
 | nil=>simp [y6]
 | cons w ws ih=>simp [m3,ih]
def b5 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def C6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=C6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e1 d w2) g8::e
  | _,[]=>[0]
theorem Ti (d:Bool):∀ ws:List J,
  C6 d ws=match ws with | []=>[] | _::tl=>b8 d tl::C6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C6
   simp only [ih];rfl
theorem l7 (ws:List J):b5 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b8 false ws);rw [ih]
theorem k4 (ws:List J):a7 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a7 ws)=lor w.s1 (b8 true ws);rw [ih]
def q3:List J->m1
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (q3 tl)
def e2:List J->d8
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (b5 tl) (e2 tl)
noncomputable def C1 (l:m1):List J :=
 m1.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e7 (l:d8):List J :=
 d8.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem Q1 (ws:List J):C1 (q3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::C1 (q3 tl)=w::tl;rw [ih]
theorem i6 (ws:List J):e7 (e2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e7 (e2 tl)=w::tl;rw [ih]
def K7 (ws:List J) (k:ℕ->d8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Cd (ws:List J) (k:ℕ->d8->Bool) :
  K7 ws k=k (b5 ws) (e2 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (a7 l) (e2 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a6];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def K6 (ws:List J) (k:ℕ->m1->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m1->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K1 (ws:List J):∀ k,K6 ws k=k (b5 ws) (q3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K6 tl _=_;rw [ih];simp only [a6];rfl
def f1:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def f7:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||f7 tl
lemma J4 (l1 l2:List J):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih,Nat.or_assoc]
lemma R6 (l1 l2:List J):f7 (l1++l2)=(f1 l1&&&f1 l2)|||f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp [f1,f7]
 | cons w tl ih =>
  simp only [List.cons_append,f7,f1,J4,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f1 tl).testBit r <;> cases (f1 l2).testBit r <;> cases (f7 tl).testBit r <;> cases (f7 l2).testBit r <;> rfl
lemma R3 (l:List J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,J4,ih];simp [f1,Nat.or_comm]
lemma Bv (l:List J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,R6,R3,ih];simp only [f1,f7,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Bw (ws:List J) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih]
lemma I5 (ws:List J) (r:ℕ) :
  (f7 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f7,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v9 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A3 (ws:List J):∀ s d k,
  v9 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||f7 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v9,f1,f7]
 | cons w tl ih =>
  intro s d k;change v9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f1,g9,Nat.or_assoc]
  . simp only [f1,f7,g9,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f1 tl).testBit r <;> cases (f7 tl).testBit r <;> rfl
noncomputable def R8 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Bu (ws:d8):∀ s d k,R8 ws s d k=v9 (e7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C4 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def w4 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m5 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w4 once w|||m5 once tl
lemma Q4 (once:ℕ) (l1 l2:List J) :
  m5 once (l1++l2)=m5 once l1|||m5 once l2:=by
 induction l1 with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih,Nat.or_assoc]
lemma Bd (once:ℕ) (l:List J):m5 once l.reverse=m5 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,Q4,ih];simp [m5,Nat.or_comm]
lemma Sd (once:ℕ) (ws:List J) (r:ℕ) :
  (m5 once ws).testBit r=ws.any (fun w=>(w4 once w).testBit r):=by
 induction ws with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih]
def q1 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma R4 (once:ℕ) (ws:List J):∀ cov k,
  q1 once ws cov k=(ws.all (C4 once)&&k (cov|||m5 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [q1,m5]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (q1 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (q1 once tl (lor cov w.a0) k) (q1 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d6,ih,List.all_cons,C4,w4,m5,g9,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y5 (once:ℕ) (ws:d8) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Bt (once:ℕ) (ws:d8):∀ cov k,y5 once ws cov k=q1 once (e7 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (y5 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (y5 once tl (lor cov w.a0) k) (y5 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q2 (m60:ℕ) (ws:List J):Bool :=
 v9 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   q1 once ws 0 fun cov=>beq cov m60
lemma R5 (m60:ℕ) (ws:List J) :
  q2 m60 ws=(ws.all (C4 (m60^^^f7 ws))&&beq (m5 (m60^^^f7 ws) ws) m60):=by
 unfold q2;rw [A3,R4];simp [q8]
noncomputable def B5 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d8):Bool :=
 v9 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v9 i s1 d1 fun g8 d2 =>
 R8 f g8 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (q1 once h (lor cov0 e.s0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (q1 once h (lor cov0 e.a0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (q1 once h (lor cov0 e.s1) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def J0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d8):Bool :=
 v9 f zs1 0 fun s1 d1 =>
 v9 h s1 d1 fun g8 d2 =>
 R8 e g8 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    q1 once f cov0 fun c1 =>
    q1 once h c1 fun c2 =>
    y5 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v0 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let O9:=lor e zs0;
  c0 (beq (lor O9 ks0) m60)
  (c0 (beq (lor O9 ka0) m60)
   (let o1:=lor e za0;
    c0 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g3 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x5 (m60:ℕ) (nw e:J) (h i:List J) (f:d8) :
  B5 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q2 m60 (nw::e::g3 h i (e7 f)):=by
 unfold B5;rw [A3,A3,Bu,A3,R5]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f1 h)|||f7 h) |||
    ((lor nw.s1 e.s1|||f1 h)&&&f1 i)|||f7 i) |||
    (((lor nw.s1 e.s1|||f1 h)|||f1 i)&&&f1 (e7 f))|||f7 (e7 f))) =
   f7 (nw::e::g3 h i (e7 f)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f1 h).testBit r <;>
  cases (f7 h).testBit r <;> cases (f1 i).testBit r <;> cases (f7 i).testBit r <;>
  cases (f1 (e7 f)).testBit r <;> cases (f7 (e7 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::e::g3 h i (e7 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f7 (nw::e::g3 h i (e7 f))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma I6 (m60:ℕ) (nw:J) (f h:List J) (e:d8) :
  J0 m60 nw.s0 nw.s1 nw.a0 f h e =
   q2 m60 (nw::g3 f h (e7 e)):=by
 unfold J0;rw [A3,A3,Bu,A3,R5]
 have i :
   ((((0|||(nw.s1&&&f1 f)|||f7 f) |||
    ((nw.s1|||f1 f)&&&f1 h)|||f7 h) |||
    (((nw.s1|||f1 f)|||f1 h)&&&f1 (e7 e))|||f7 (e7 e))) =
   f7 (nw::g3 f h (e7 e)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f1 f).testBit r <;> cases (f7 f).testBit r <;>
  cases (f1 h).testBit r <;> cases (f7 h).testBit r <;>
  cases (f1 (e7 e)).testBit r <;> cases (f7 (e7 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::g3 f h (e7 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f7 (nw::g3 f h (e7 e))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def A7 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Vx (z:ℕ) (ws:List J):A7 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (A7 z xs) true (beq z x.tt)=_;rw [d6,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r5 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
   false (beq z e))
  false (beq z 0)
def j6 (z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z 0)
def j7 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z e)
theorem Bo {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r5 e z ws=true:=by
 unfold r5;simp only [d6,Vx]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Qv {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j6 z ws=true:=by
 unfold r5 at h;unfold j6;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
theorem Rc {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j7 e z ws=true:=by
 unfold r5 at h;unfold j7;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
def d7 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j5 (xs:List J):∀ acc k,d7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d7 xs (x::acc) k=_;rw [ih];simp
def s5 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Bz (target:ℕ) (ws:List J):s5 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [s5];rfl
  | cons _ _=>simp [s5]
def t1 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c0 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w6 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      c0 (beq a.tt target)
      (c0 (beq b.tt target)
      (c0 (beq ab target)
      (c0 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (c0 (beq ab e)
        (c0 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          c0 (beq (land na b.tt) target)
          (c0 (beq (lor na b.tt) target)
          (c0 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       c0 (beq a.tt target)
       (c0 (beq b.tt target)
       (c0 (beq c.tt target)
       (c0 (beq (land ab c.tt) target)
       (c0 (beq (lor aob c.tt) target)
       (c0 (beq (lor ab c.tt) target)
       (c0 (beq (land aob c.tt) target)
       (c0 (beq (lor (land a.tt c.tt) b.tt) target)
       (c0 (beq (land (lor a.tt c.tt) b.tt) target)
       (c0 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f8 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u6 (ws:List J):f8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f8 _+1=_+1;rw [ih]
def g4 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g5 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def A5 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    c0
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d7 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c0
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r5 k tt ws))
          (beq (land pz0 e) e))
        (y9 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def E7 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 k (C1 h) fun m=>d7 j m fun r=>i tt pz0 (nw::r))
       (j6 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F0 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 l (C1 h) fun m=>d7 k m fun r=>i tt pz0 (nw::r))
       (j7 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F1 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (f:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      c0 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E7 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (c0 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (F0 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def B9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:m1) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) n)
  c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def J6 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (i:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      c0
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            B9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            B9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def A4 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (l2:d8):Bool :=
 let inFree (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d8.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       c0
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (c0 (inFree a [] i 0 0)
      (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    c0 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def F9 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
     (beq o m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 a i j f))
          (v0 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 b i j f))
          (v0 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      Bool.rec (motive:=fun _=>Bool) false
       (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           Bool.rec (motive:=fun _=>Bool)
            (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls s t l2
noncomputable def F8 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   c0
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
         (J0 m60 zs0 zs1 za0 i j f))
        (c0 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls p q l2
noncomputable def G0 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g4 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        (g5 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 s tt ws) o)
   c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 A4 ls p q l2
noncomputable def J9 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let e:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (K6 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (J6 k m60 i f e sz ls pz h ws l0 [] 0)
        (F1 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def K2 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let f:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (K7 ws fun e l2 =>
         c0 (G0 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (K7 ws fun e l2 =>
         c0 (F9 j m60 i h e ls pz next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (K7 ws fun e l2 =>
        c0 (F8 j m60 i h ls pz next1 ws l2)
          (A5 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (K6 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (F1 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def u4 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>s5 target ws,fun _ _ ws=>s5 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>t1 false target f ws,fun _ _ ws=>t1 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>w6 false i target f ws,fun _ _ ws=>w6 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (J9 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           K2 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i9 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (u4 h target e m60 f k).2 ls pz ws
 else (u4 h target e m60 f k).1 ls pz ws
theorem I8 (f target h m60 e k:ℕ) :
  u4 f target h m60 e (k+3) =
   (J9 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1,
    K2 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1
    (u4 f target h m60 e (k+2)).2):=by
 rfl
def y8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List g6 :=
 if chkT then (if beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j1 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List g6 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j7 l tt ws else j6 tt ws) then [] else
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
 let other:=lor pmCut (b8 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y8 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 a.s0 a.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 b.s0 b.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then y8 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def j2 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List g6
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e1 d b
  let r:=g3 j k h
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j2 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e1 d a
  j2 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List g6 :=
 let tt:=xor i a.tt
 if !y9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r5 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b8 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t4 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::post,j,e =>
  B8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t4 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def m0 (h m60 f nk:ℕ) (p:Bool×g6):List (Bool×g6) :=
 let sz:=f8 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b8 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t4 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:g6->Bool) :
  (y8 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b8 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q2 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y8;cases chkT <;> cases chkS <;> cases beq (b8 false c) m60 <;> cases q2 m60 c <;> simp
lemma I3 (nw a b:J) (f h e:List J) :
  b8 false (nw::a::b::g3 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
lemma x7 (nw a:J) (f h e:List J) :
  b8 false (nw::a::g3 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
theorem Ry (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E7 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (q3 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold E7 g4 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j6 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Sf (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (F0 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (q3 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold F0 g5 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j7 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem I9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   F1 k m60 e (shiftRight e 5) ls pz h ws (q3 rem) i pre0 =
    (i0 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q3 rem) l pm0 =
   (j2 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
    (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d4,d4,ih];simp only [j2,e1,ao];rw [Bool.or_assoc];congr 1
   . rw [a6];simpa only [g3,List.append_assoc] using Ry k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a6];simpa only [g3,List.append_assoc] using Sf k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold F1
  change c0 _ (F1 k m60 e (shiftRight e 5) ls pz h ws (q3 n) (a::i) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;exact m a i n [] pre0
theorem Bm (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (Bool.rec (motive:=fun _=>Bool) false
    (d9 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        B9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (q3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g3 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold B9 g4 g5 j1 g3
  simp only [a6,d6,j5,d4,Q1,l7,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j6 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j7 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold J6
  change c0 _ (J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 n) (a::k) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      c0
       (d9 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (land a.lo b.lo) fun zlo=>d9 (land a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (d9 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (lor a.lo b.lo) fun zlo=>d9 (lor a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q3 rem2) l pm0 =
    (j2 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change c0 (d9 (land a.tt b.tt) _) (c0 (d9 (lor a.tt b.tt) _) _)=_;rw [d4,d4,ih2];simp only [j2,e1,ao,List.append_assoc];congr 1
    . rw [a6];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hF;exact hF
    . congr 1;rw [a6];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem R1 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   A5 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t4 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change c0 _ (A5 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d4,ad] at h;simp only [t4,ao,ad];rcases h with h1 | h2
  . left;unfold B8;simp only [a6,d6,j5,d4,l7] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a6,d6] at h1
      by_cases hp:y9 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a6,d6] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a6,d6] at h1
          by_cases hf:r5 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a6,d6,j5,d4,l7,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j9,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l7,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b8 false i) (b8 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a6,d6] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a6,d6] at hk
                  by_cases p:beq (lor (lor (lor (b8 false i) (b8 false m)) a.a0) a.s0) m60=true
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
     change a.s0|||b5 i=b5 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev O6 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Z8 (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (c0 (d9 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d9 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Z7 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev U9 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Mp (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (e:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>c0 (O6 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Mq (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Z7 ls e i a f h [] pre1 pre0) (Z8 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (O6 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Mr (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (U9 ls i h a2 f e [] pre1 pre0) (V0 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem R0 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  A4 ls q v (e2 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold A4;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   O6 q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change c0 (d9 (land a.tt b.tt) fun tt=>q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true at h
   rw [d4,d4,a6,a6,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Z8 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Z7 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   V0 ls v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   U9 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a6,d6] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Mp q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Mq ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d6] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Mr ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 intro h;rw [d6] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d6] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem P6 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   A4 ls r z0 (e2 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold A4;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O6 r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j2,e1,d6,ao,ad] at h
   change c0 (d9 (land a.tt b.tt) fun tt=>r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true
   rw [d4,d4,a6,a6,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have xb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z8 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr xa,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have xc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z7 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V0 ls z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   U9 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mp r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mq ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d6]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact xc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact xb a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mr ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l ze h2
 intro h;rw [d6]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d6]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d4,ad];simp only [i0,e1,d6,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have xd:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- xd,<- xe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f0 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
noncomputable abbrev y3 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (a7 j) (a7 k)) (a7 h)) fun l =>
    d9 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq n m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 a j k (e2 h))) (v0 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 b j k (e2 h))) (v0 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev y2 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (land zlo zs1) fun zs0 =>
    d9 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (d9 (lor (lor (a7 j) (a7 l)) (a7 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (J0 m60 zs0 zs1 za0 j l (e2 h))) (c0 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y4 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (lor (a7 n) (a7 o)) (a7 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 p tt ws) f)
     c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Uc (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:Nat.succ sz=e) :
  F9 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y3 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y3,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨zd,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1
     (first | unfold g4 at h1 | unfold g5 at h1)
     simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨zb,h2⟩:=f6 h2;rw [a6,a6] at h2;obtain ⟨r,h2⟩:=f6 h2;simp only [k4] at r;obtain ⟨p,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨za,h3⟩:=f6 h3;rw [a6,a6] at h3;obtain ⟨r,h3⟩:=f6 h3;simp only [k4] at r;obtain ⟨p,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨z2,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨u,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hc:=(I3 (f0 f false a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(I3 (f0 f true a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold F9
 exact R0 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y3,a6,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y3,a6,↓reduceIte] using h))
theorem Ub (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  F8 o m60 f (shiftRight f 5) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y2 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y2,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨za,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,List.any_nil,j9,k0,ad]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6] at h1;obtain ⟨t,h1⟩:=f6 h1;simp only [k4] at t;obtain ⟨u,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
     (first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hd:=I6 m60 (f0 f false a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     | (have hd:=I6 m60 (f0 f true a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     rw [d4] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f6 h2;rw [a6] at h2;obtain ⟨z2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f6 h3;rw [a6] at h3;obtain ⟨z1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold F8
 exact R0 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [y2,a6,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [y2,a6,↓reduceIte] using h))
theorem Ud (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:Nat.succ sz < e) :
  G0 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e2 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o m60 i e sz pz m ws n a b k l f=true ->
   (j1 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y4,ac,↓reduceIte] at j h;rw [a6] at h;obtain ⟨z1,h⟩:=f6 h;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1;(first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨z0,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6,a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6,a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6,a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f6 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold G0
 exact R0 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y4,a6,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y4,a6,↓reduceIte] using h))
theorem Tr (i target m m60 f k2:ℕ) (p:Bool×g6) :
  i9 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (s5 target p.2.ws||(m0 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i9 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i9 m0;simp only [s,ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,K1,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;obtain ⟨o,e⟩:=f6 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Bm i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i9 m0;simp only [s,↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,K1,Cd,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;have hle_all:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f8 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f8 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Ud i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f8 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Uc i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f8 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Ub i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f6 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Ao (f target i m60 e k2:ℕ) (ps:List (Bool×g6))
  (k:ps.all (fun p=>!s5 target p.2.ws)=true)
  (j:(ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i9 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:s5 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Tr f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
def e6 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u9 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e6 l)) e) e &&
 beq (b8 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q2 m60 l else true)
end FastEval
section Soundness
def F4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:F4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m2 lanes.length^^^w.c
lemma p5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) :
  F4 w.c lanes.length (fun l=>e8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 i f;refine ⟨h1,fun he=>(r8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ux {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ut]
 . rw [ha.hhi,hb.hhi,Uk]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r7 ha.hb.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Vy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Vw]
 . rw [ha.hhi,hb.hhi,Uz]
 . refine ⟨r7 ha.ha.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Uy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Uu (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Ul (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,p7,p6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Tg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d0 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Bp (Bg _) (p5 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Bp (Bg _) (p5 hb).1;have v:a.c < 64^lanes.length:=(p5 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p5 hb).1
 have j:=P4 lanes.length pz (a.c&&&b.c) m (r7 v) (fun l hl=>by
  rw [u0];have:=u l hl;have:=((p5 ha).2 l hl).1;have:=((p5 hb).2 l hl).1;have:=(K0 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.ha.1) (r7 hb.ha.1);have k:zc < 64^lanes.length:=r3 (r3 ha.ha.1 hb.ha.1) (r7 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Sv h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.hb.1) (r7 hb.hb.1);have k:zc < 64^lanes.length:=r3 (r7 ha.ha.1) (r3 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Tc h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Ra {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,u0,p8]
 . exact Rp h1 h2 h3 h4
 . exact Rz h1 h2 h3 h4
lemma Uh (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Uw (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C0 (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ty (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qs (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Uh M pairs[r].1 pairs[r].2) (Uw M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l6 (i w hw)] at f;simp [hr] at f
lemma P9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Qt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (C0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma z9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (C0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l5 (j w hw)] at f;simp [hr] at f
theorem P1 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e3 M) (e9 M) target nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [zl,j]),Finset.card_insert_of_notMem p]
      have k:(insert z e).card=zs.length:=by
       rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=Finset.disjoint_left.mp n zb;have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu zc;rcases Finset.mem_insert.mp hu with rfl | zf
          . exact j (f zc)
          . rcases Finset.mem_insert.mp zf with rfl | ze
            . exact p (f zc)
            . exact Finset.disjoint_left.mp n (Finset.mem_erase.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases C0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [v,hw],z2⟩
          . exact Or.inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zg),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu zd;rcases Finset.mem_insert.mp hu with rfl | zf
            . exact j (i zd)
            . rcases Finset.mem_insert.mp zf with rfl | ze
              . exact p (i zd)
              . exact Finset.disjoint_right.mp n (Finset.mem_erase.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact Or.inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Ty M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',Finset.card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Au {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d0 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q2 (2^pairs.length - 1) ws=true:=by
 rw [R5,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f7 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l5 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,l.1,l.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t8 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,m.1,m.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold C4;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Sd,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold w4;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l5 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w4;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t8 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w4 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold w4 at n
       split_ifs at n
       . rw [l6 (h w hw)] at n;simp [hr] at n
       . rw [t8 (h w hw)] at n;simp [hr] at n
       . rw [l5 (h w hw)] at n;simp [hr] at n
lemma P5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q2 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=z9 hp l j h (Nat.le_refl _) (by omega);refine Au ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k7,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l5 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    P1 hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Au ws j R S hR hS m p
lemma Se {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b8 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=z9 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k7,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l5 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l5 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l5 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t8 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t8 e];simp [hi]
lemma Bi {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v0 (2^pairs.length - 1) (b8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=z9 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k7,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l5 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l5 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l5 f];simp [hi,p,o]
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t8 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t8 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t8 e,t8 f];simp [hi]
    . rw [t8 e,l5 f];simp [hi]
    . rw [l5 e,t8 f];simp [hi]
    . rw [l5 e,l5 f];simp [hi]
 unfold v0;simp only [a6,d4,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma Q0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  t1 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I4 k h;simp [t1,d4,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t1,d4,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t1,d4,ad,Nat.beq_eq,i2];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t1,d4,ad,Nat.beq_eq,g9];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I4 k hs';simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t1,d4,hx,u]
lemma Bb {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:target≠0) (xa:target≠M)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  w6 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=Q0 xd h h1
   cases ws with
   | nil=>simp [t1] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w6,t1] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t1,d4,ad,Nat.beq_eq] at zu;simp only [w6,a6,d4,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t1] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [List.toFinset_card_of_nodup xd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xv:∃ isU1 isU2 s1 g8,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p9 (e3 M) (e9 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p9 (e3 M) (e9 M) isU2 s1 z2 g8/\g8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩ | ⟨xw,hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g8,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g8,by cases nb <;> simp at xw xu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g8,zf,⟨A1,rest1,s,xk,hs0,rfl⟩,⟨A2,zp,o,xj,hs1,rfl⟩,zb⟩:=xv;have xr:z2 ∉ zp:=fun hm=>xj (hs1 ▸ Finset.mem_union_right _ hm)
    have xt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [Finset.card_insert_of_notMem xr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xk (hs0 ▸ Finset.mem_union_right _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);simp only [Finset.mem_singleton] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ Finset.mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_right _ hu;simpa [xs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (xs ▸ zr x (by simp));simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (e ▸ z0.1))
         . exact xa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (Nat.and_comm _ _ ▸ e ▸ z0.1))
         . exact xa (h.trans (Nat.or_comm _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xd).1
     have xh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xh] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp));have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have xi:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- xi] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases xp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xd;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xg,Finset.card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        Finset.card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [Finset.card_insert_of_notMem zj] at xm;omega
       . rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem zj] at xn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem zj] at xn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [Finset.card_insert_of_notMem zj] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zn;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xg];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def g2 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Rh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g2 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g2]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p5 f).2 l hl;simp only [g2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold g2 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def q0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k8 (e3 M_l) (e9 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g2 ws l=32+u+k
lemma Rq {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:q0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  q0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma E6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d0 M pairs lanes w)
  (j:q0 avM_fn lanes k nu pz ws)
  (z:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [x6 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Ak e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Bh q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (J3 f (by omega) y)
 have hfc:=Rh z1 x hl;omega
lemma Rd {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   (c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e false \/
    c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e true) ->
   c ∈ j2 j m60 i d f sz ls pz ws a (e1 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j2,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j2,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Re {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:g6),
   (c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,i0,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact Rd l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,i0,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Sj {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   c ∈ B8 i m60 h f sz ls pz ws a (lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t4 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t4,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t4,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,m3,e1,g9,Nat.or_assoc] using hc
lemma Bq {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g2 l1 l=g2 l2 l :=
 (hp.map _).sum_eq
lemma Qr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d0 M pairs lanes a) (o:d0 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e3 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:q0 avM_fn lanes (k+1) nu pz ws)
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
  q0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=p5 m;have i:=p5 o;have zj:a.c&&&b.c < 64^lanes.length:=r7 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact r3 (r3 m.ha.1 o.ha.1) (r7 m.hb.1)
  . exact r3 (r7 m.ha.1) (r3 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,u0,p8]
  . exact So h1 h2 h3 h4
  . exact Su h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [u0];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (K0 h1 h2).1
 have zi:=P4 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k6 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Ra m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+b6 b.c l+g2 r l:=by
   rw [Bq y l];simp only [g2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g2 (nw::r) l=b6 nw.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Ax av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,At z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Av z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r8 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r8 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Sn zu zt).2 zn;rw [u0] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::b::r) l=b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g2 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Qw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d0 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ e9 M a.tt)
  (t:ws.Perm (a::r))
  (n:q0 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  q0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=p5 z2
 have e:=k6 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+g2 r l:=by
   rw [Bq t l];simp only [g2,List.map_cons,List.sum_cons]
  have hsum_nwr:g2 (nw::r) l=b6 a.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Ay (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,At s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Aw s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,E9 (v _ z1)];rcases (r8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zb:=k6 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Bj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d0 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l7,k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q8,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem P7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d0 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t4 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t4,ao,ad] at h;change c0 _ (A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d4,ad];rcases h with h1 | h2
  . left;unfold B8 at h1
    cases hp':y9 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r5 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j9,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l7,ad] at h1;simp only [a6,d6,j5,d4,l7]
    have o:beq (lor (b8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k7,l6 n]
      have h1:ws.any (fun w=>(e1 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b8 false e) (b8 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b8 false ws|||a.s1=((b8 false e|||b8 false m)|||a.a0)|||a.s0:=by
         rw [u,y0,Q8,m3,<- Ss n];apply ar;intro j;simp only [aq,e1,d6]
         cases (b8 false e).testBit j <;> cases (b8 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem Sq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d0 M pairs lanes w) (zh:Nat.succ sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   F9 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e2 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y3 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d0 M pairs lanes a:=z a (q ▸ by simp)
  have m:d0 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨j,?_⟩;simp only [y3,ac,↓reduceIte];rw [a6];apply g7 t;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zg;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zf;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(I3 (f0 f false a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     | (
      have hc:=(I3 (f0 f true a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     rw [a6];apply g7 y;rw [a6];apply g7 z0;apply g7 hf;rw [a6];(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F9
 exact P6 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y3,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y3,a6,↓reduceIte] using hd⟩)
theorem Sp (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F8 m m60 f (shiftRight f 5) ls pz n ws (e2 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y2 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y2,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a6];simp only [<- k4] at hb;apply g7 hb;rw [a6];simp only [<- k4] at u;rw [<- d4] at u;apply g7 u
     first
     | (have hd:=I6 m60 (f0 f false a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     | (have hd:=I6 m60 (f0 f true a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     apply g7 v;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 za;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 z2;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F8
 exact P6 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [y2,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [y2,a6,↓reduceIte] using hd⟩)
theorem Sr (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:Nat.succ sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G0 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e2 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j1 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 l) (a7 m)) (g3 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨i,?_⟩;simp only [y4,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z1;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z0;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a6];apply g7 t;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g7 za hn)
 unfold G0
 exact P6 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y4,a6,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y4,a6,↓reduceIte] using hd⟩)
theorem Sm {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:g6)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (s5 target st0.ws||(m0 M (2^pairs.length - 1) (g1 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u6];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i9 m0;simp only [ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,d6,K1,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f8 st0.ws <= Nat.succ (k+2):=by
          rw [u6] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Bm M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i9 m0;simp only [↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,d6,K1,Cd,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f8 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u6] at r
       cases j:beq (f8 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f8 st0.ws) < Nat.succ (k+2):=by rw [u6];omega
           rcases e with hb | hu
           . left;exact Sr M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f8 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Sq (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f8 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Sp M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Tj {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xz:(ws.map J.tt).Nodup) (xw:∀ w ∈ ws,d0 M pairs lanes w)
  (xq:q0 avM_fn lanes (k+3) nb.toNat pz ws)
  (yy:l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (uu:zs.length <= k+3) (vd:ws.map J.tt≠[target]) :
  ∃ (c:g6) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t4 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    q0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e3 M) (e9 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ur:=m7 yy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I4 xz yy;exact absurd (by simp [hx]) vd
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g1 lanes.length
  have xo:∀ l < lanes.length,32 <= b6 pz l :=
   (x6 lanes.length pz xq.1).mp (E6 xg xz xw xq ur uu)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at uu;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e3 M) (e9 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y8 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y8;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=P5 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=z9 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ul,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩ |
            ⟨va,⟨A,f,⟨a_tt,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 zo;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have uk:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,yi,rfl⟩:=List.mem_map.mp xv;obtain ⟨wb,yh,rfl⟩:=List.mem_map.mp uk;have un:wa≠wb:=fun he=>ul (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e3 M) (e9 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b8 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        q0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e3 M) (e9 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o ug xb yu hz' yx zz uj;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [xb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have xa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xa).1 (List.mem_cons_of_mem _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xa).1 (by simp [he]);have ud:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a (u.mem_iff.mpr (by simp));have zw:d0 M pairs lanes b:=xw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have uf:h7 ls a.tt b.tt z=true:=Uv ls a.tt b.tt z yx
     have up:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=up;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m2 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Ux z0 zw
      . subst zn;exact Vy z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yu]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xf (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have ya:=Qr (nw:=nw) e z0 zw zn rfl hz' u (Rq xq ug) xo keepA keepB;have zf:=ya.1;have zg:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d0 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (yu ▸ by simp [he])
      have yr:z≠b.tt:=fun he=>xh (yu ▸ by simp [he])
      cases zr:keepA <;> cases ym:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yr,zu],List.nodup_cons.mpr ⟨yf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,yr,zu],List.nodup_cons.mpr ⟨by simp [hab',xf],List.nodup_cons.mpr ⟨yf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=yg;have hstep_inv':q0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=E6 xg hnc q hstep_inv' (z1 ▸ m) hle'
     have xm:pz0&&&gd=gd:=by
      rw [x6 lanes.length pz0 zg];intro l hl;have yk:=(x6 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=p5 z0;have xj:=p5 zw
       have um:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xo j hj;have:=(p5 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k6 lanes.length pz0 b.c zg xj.1 (fun j hj=>by
          have:=um j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have yv:=k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)
         have uz:=k6 lanes.length (pz0 - a.c) b.c yv.1 xj.1 (fun j hj=>by
          rw [yv.2 j hj];have:=um j hj;have:=(zl.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw [uz.2 l hl,yv.2 l hl];omega
      omega
     have u2:b8 d cws=m60:=uj cws hnc q z1
     have zq:lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)=b8 d r:=by
      simp [r,y0,Nat.or_assoc]
     have uo:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e1 d a) (e1 d b)
       (lor (lor 0 (b8 d l0)) (b8 d l1)) r o e:=by
      unfold j1
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g9,<- zn] using uf
      have hfr':(if e then j7 M z ws else j6 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Qv ui
       . exact Rc ui
      have uw:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xg p hp).2.1 (by rw [h0,Nat.and_zero])
      have yw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Tg uw z0 zw xq.1 xo (fun l hl=>(xq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have yd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr xm;simp only [hpor',yw,yd,ag,ac,↓reduceIte]
      have xe:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)) (if d then zs1 else zs0) =
        e1 d nw|||b8 d r:=by
       rw [zq,g9,Nat.or_comm];cases d <;> rfl
      have xu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have uy:gd>>>5=m2 lanes.length:=Rr lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,uy,i2,g9,q8]
      have uq:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yo:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e1 d nw|||b8 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g9,q8] using xe
      rw [xu,uq,yo,zq,yq,yp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases ym:keepB <;> simp only [zr,ym] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e1 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,m3] using u2
        have ux:(!(d&&beq ws.length (k+3))||(beq (lor (b8 d r) nw.s0) m60||beq (lor (b8 d r) nw.a0) m60))=true:=by
         cases ua:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,ut⟩:=ae.mp ua;have hlen0':=Nat.beq_eq.mp ut;exact Se hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,ux,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d b)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d b).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d a)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d a).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have yl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Re l0 [] 0 l1 o ⟨z,cpz,cws⟩;have v1:g3 (l0.reverse++[]) l1.reverse o=r:=by simp [g3,r]
       rw [v1]
       cases e
       . exact Or.inl uo
       . exact Or.inr uo
      rwa [<- xb] at yt
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have xn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xt with h0 | hm | us
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr us))
    by_cases xd:(!nb||beq ws.length (k+4))=true
    . have xy:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>exact P9 hp xw ur
         | true=>simp at hnb0
       . exact z9 hp xz xw ur uu (Nat.beq_eq.mp xs)
      have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp xs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have uv:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem xk];omega
         exact Qy ze uv
      have xi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b8 false cws=m60:=fun cws _ q z1 =>
       P9 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb hs hz xn zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
    . have vb:nb=true:=by
       cases nb with
       | false=>simp at xd
       | true=>rfl
      subst vb
      have xx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xd (by simp [hb])
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb hs hz xn ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at va
    | true =>
     have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by simpa using ze
     have xl:=m7 zd;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 xl;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,ub,rfl⟩:=List.mem_map.mp xv;have t:=Finset.mem_filter.mp hz;have xp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have uc:ws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have ue:y9 ls a.tt z=true:=Ua ls a.tt z (by
      rcases xt with h0 | hm | us
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr us))
     obtain ⟨l0,o,xb⟩:=List.append_of_mem ub;let r:=l0++o;have u:ws.Perm (a::r):=by rw [xb];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ud:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a ub;have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d0 M pairs lanes nw:=by
      subst xp;exact Uy (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have uh:v≠a.tt:=fun h=>xf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact ⟨hr,uh⟩
      . rintro ⟨hv,uh⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have ya:=Qw (nw:=nw) (fun p h=>(xg p h).1) z0 xp rfl hz u xq xo keepA;have zf:=ya.1;have zg:=ya.2.1;have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
     have q:∀ w ∈ cws,d0 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,z1,Finset.card_insert_of_notMem xk];omega
     have y:cpz&&&gd=gd:=E6 xg s q zf (z1 ▸ xl) hle'
     have xm:(pz - a.c)&&&gd=gd:=by
      rw [x6 lanes.length (pz - a.c) zg];intro l hl;have yk:=(x6 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at yk
      . exact yk
      . have zl:=p5 z0
        have yv:=k6 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xo j hj;have:=(zl.2 j hj).1;omega)
        rw [yv.2 l hl] at yk;omega
     have yc:b8 false cws=m60:=P9 hp q (z1 ▸ xl)
     have zq:lor (lor 0 (b8 false l0)) (b8 false o)=b8 false r:=by
      simp [r,y0]
     have vc:⟨z,cpz,cws⟩ ∈ B8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b8 false l0)) r o:=by
      unfold B8;have hpor':y9 ls a.tt (xor M a.tt)=true:=by simpa [q8,<- xp] using ue
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr xm;have hfr':r5 M (xor M a.tt) ws=true:=by simpa [q8,<- xp] using ui
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have xu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xp,q8]
      have xe:lor (lor (lor 0 (b8 false l0)) (b8 false o)) a.a0 =
        e1 false nw|||b8 false r:=by
       rw [zq,g9,Nat.or_comm];rfl
      rw [xu,xe,show xor M a.tt=z from xp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y yc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr uc;have z2:beq (e1 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,m3] using yc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g9,<- yc,m3,m3];apply ar;intro i;simp only [aq]
         change ((e1 false nw).testBit i||(b8 false r).testBit i||(e1 false a).testBit i) =
             ((e1 false nw).testBit i||((e1 false a).testBit i||(b8 false r).testBit i))
         cases (e1 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (e1 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have u1:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Sj l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using vc
      rwa [<- xb] at yt
     have yz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yz,u1,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Bf {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   q0 avM_fn lanes k nb.toNat pz ws ->
   l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i9 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=I4 f e
  cases nb <;> simp [i9,u4,z3,Bz,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Q0 f (m7 e) h
   . unfold i9 u4;simp only [z3,↓reduceIte];exact Q0 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i9 u4;simp only [z3,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Sm (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Bz,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Tj hp u f o z e h hg;unfold m0;simp only [u6]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v7 tt rest
def v8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v8 tt rest
lemma Rk (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v7;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e)/64 =
       v7 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Rl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v8;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e)/64 =
       v8 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma F3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d0 M pairs lanes w) (i:ws.length <= 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e6 ws) l=g2 ws l/\g2 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g2,J8],by simp [g2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=p5 k
  have j:=P4 lanes.length w.c (e6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e6 e) l=b6 w.c l+g2 e l /\
   b6 w.c l+g2 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def a9:ℕ:=68719476735
def h9:ℕ:=5087861853
lemma Tz:a9=2^i3 - 1:=by decide +kernel
lemma y1 (r:ℕ):a9.testBit r=decide (r < i3):=by
 rw [Tz,au]
def Cf:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Wt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w7:List (List Bool):=Cf.map Wt
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D6 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (D6 M)
def C3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q5 pairs w.tt)&&beq w.hi (q4 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v7 w.tt lanes)&&beq w.b (v8 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m2 lanes.length) w.c)
def D7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q5 pairs w
 let hi:=q4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v7 w lanes
 let b:=v8 w lanes
 let c:=lor a b
 let nc:=xor (m2 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r9 xs acc else r9 xs (x::acc)
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:C3 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold C3 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,i2,g9,q8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Rk w.tt lanes
 . rw [hb];exact Rl w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f2 (J:List (List Bool)) (i:ℕ):ℕ:=u8 (J.map fun w=>w.getD i false)
theorem Sw (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem u3 (J:List (List Bool)) (i r:ℕ) :
  (f2 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f2,R7,Sw]
theorem S2 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem S1 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Sy {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sx {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Bx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem S5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f2 (J.map (fun w=>step w g)) i=f2 J i:=by
 apply ar;intro r;rw [u3,u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Sy (by rw [hl _ (S2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [S1 (Nat.le_of_not_lt h)]
theorem Tl {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f2 J i=0:=by
 apply ar;intro r;rw [u3,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (S2 h)];exact hi)
 . rw [S1 (Nat.le_of_not_lt h)];rfl
theorem Ug {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f2 J i).testBit r=false:=by
 rw [u3,S1 (by omega)];rfl
lemma Cc {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&a9=x:=by
 apply ar;intro r;rw [ap,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Cg {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||a9=a9:=by
 apply ar;intro r;rw [aq,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def S6 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem w3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f2 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Sx (w:=J.getD r []) (g:=g);rw [hl _ (S2 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ci:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u5 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Ci g.op).length
lemma Qp (C:Circuit):u5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Tn {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,j0 a9 av (f2 J i))
  (g:Gate) (hg:S6 g) :
  ∃ z,(j0 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e3 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e9 a9 a)) /\
   f2 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Ug hN;have n:∀ r,i3 <= r->a9.testBit r=false:=fun r hr=>by rw [y1];simp;omega
 have hmk':∀ r,r < i3->a9.testBit r=true:=fun r hr=>by rw [y1];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i&&&f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i&&&f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i&&&f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Cc (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Cc (hi i)];exact e i
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f2 J i|||f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i|||f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i|||f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Cg (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Cg (hi i)] at f;exact absurd rfl f
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F5 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Ts (gs:List Gate) :
  ∀ J,F5 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [F5]
 | cons g gs ih=>intro J;show F5 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Tt (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,S6 g)
  (n:tgt≠0) (m:tgt≠a9) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,j0 a9 av (f2 J i))->∀ o,f2 (F5 gs J) o=tgt ->
   j3 (e3 a9) (e9 a9) tgt gs.length (u5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Tn hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u5 gs <= u5 (g::gs):=by
   unfold u5;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 a9 av (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [S5 hl g hi];exact e i
    exact Or.inl (A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u5 (g::gs)=u5 gs+1:=by
     unfold u5;rw [List.filter_cons,if_pos (by simp [Ci,k])];simp
    have j:u5 (g::gs) - 1=u5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma We:w7.length=i3:=by decide +kernel
lemma Ch:∀ w ∈ w7,w.length=12:=by decide +kernel
lemma Bk:h9≠0/\h9≠a9/\h9&&&a9=h9:=by decide +kernel
lemma Uj:(List.range 12).all (fun i =>
 let x:=f2 w7 i
 beq x 0||beq x a9||(Y.map (fun u=>land u a9)).contains x)=true:=by decide +kernel
def J2 (i j w:Nat):Nat :=
 I1 (Nat.pow 2 i) fun pi=>I1 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1x (i j w:Nat):J2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J2;rw [z3,z3,L1,L1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Rv (i j w k:Nat) :
  (J2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q1x]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,aq,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J2 i j (k5 xs w)
def Q9:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Q9 xs)
theorem E5 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (Q9 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Rv i j _ k).trans (ih _)
theorem Rt (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(Q9 xs).surjective k;simpa only [E5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rs (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply ar;intro j;simp only [E5,ap]
theorem Sb (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply ar;intro j;simp only [E5,aq]
theorem Ru (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply ar;intro j;simp only [E5,Nat.testBit_xor]
theorem Rm (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply ar;intro j;simp [E5]
theorem Ap (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j3 (e3 m) (e9 m) g k nu s ->
  j3 (e3 (k5 xs m)) (e9 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs;have fi:Function.Injective f:=Rt xs;have z0:f 0=0:=Rm xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Rs xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sb xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Ru xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def O (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (j8 M A)
def y7:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y7 xs (am/2) else y7 xs (am/2)
def B (am:ℕ):List ℕ:=y7 Y am
theorem Bc {M k:ℕ} (h:O M Y k):b9 M k:=h
theorem J1 (L:List ℕ):∀ (am a:ℕ),a ∈ y7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y7] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y7] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (h9&&&M) 1 0 zs S
theorem P0 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  O M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def F7 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def i8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t0 M target (List.range i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r9 raw []).map (D7 pairs lanes)
def v6 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (C3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a1 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Sg (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v6 M target f m60 h i K lanes e A =
   (a1 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Bs:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r9,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Sh:∀ (xs acc:List ℕ),acc.Nodup->(r9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r9,if_pos hc];exact ih acc h
  . rw [r9,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Wn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D7 pairs lanes w).tt=w:=rfl
theorem Tp (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D7 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Wn]
theorem Ca (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i8 M target lanes A).map J.tt =
   r9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tp _ _ _
theorem Tm {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  C3 M pairs lanes (D7 pairs lanes y)=true:=by
 unfold C3 D7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem By {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ i8 M target lanes A) :
  ∃ x ∈ A,w=D7 (t0 M target (List.range i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i8,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Bs _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem Q7 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target e m60 f i K lanes=true) :
  v6 M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Sg,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ca];exact Sh _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=By hw;exact Tm (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ca]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bs _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=By hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Tx ha hl
theorem Br {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v6 M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  N M A K req:=by
 unfold v6 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  J7 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=I7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F3 f (by omega)
 have z2:=k6 lanes.length (k3 K lanes) (e6 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j8 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e6 l)&&&j=j:=by
  rw [zw];exact E6 (avM_fn:=fun M'=>j8 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B4 s f htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u9 m60 j k K l=true:=by
  unfold u9;simp only [yh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact B4 s f htr'
    . simp only [ag];exact z9 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P5 s z1 f htr' o h
    . rfl
 have zr:F7 M req l=true:=by
  simp only [F7,List.all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Rb {K m:ℕ}
  (e:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:N a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l8 (e3 a9) (e9 a9) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp e x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&a9=h9:=Bk.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
def K4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Aj {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K4 M A<->x ∈ j8 M A:=by
 simp only [K4,j8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def V (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k5 xs M) M' &&
 beq (k5 xs (land h9 M)) (land h9 M') &&
 (K4 M A).all (fun x=>(K4 M' A').contains (k5 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:O M' A' k):O M A k:=by
 unfold U at e;simp only [af,Nat.beq_eq,i2,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Ap xs M (h9&&&M) k 1 (j8 M A) hb;rw [hM,hT] at hb';apply h;apply B6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Aj.mp (f x (Aj.mpr hx))
lemma Q5:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y7
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (J1 xs (m/2) x f),Q5 xs (m/2) e.2⟩
  . exact Q5 xs (m/2) e.2
def f3 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a9) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e8 M_sub u)).length+K_sub)
theorem f9 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (za:Y.Nodup)
  (e:f3 M_sub K_sub K (B m)=true)
  (hL:O M_sub (B m) K_sub) :
  N a9 (B m) K (B m):=by
 unfold f3 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&a9=h9:=Bk.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp r x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,j0 M_sub (j8 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Ak l z2 z1 zs 1 (B m).toFinset (j8 M_sub (B m)) z0 j;have s:(B m).Nodup:=Q5 Y m za
 have i:((B m).toFinset.filter (fun w=>e8 M_sub w=true)) =
   ((B m).filter (fun w=>e8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e8 M_sub w=true)).card =
   ((B m).filter (fun w=>e8 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (J3 zb f (le_refl 1))
def B7 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List g6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q2 m60 l) (beq len K))
       (beq (b8 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g6)
       (Bool.rec (motive:=fun _=>List g6) []
        (B7 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g6) []
       (I1 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g6) []
         (I1 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g6) []
           (B7 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m4 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List g6 :=
 B7 m60 f K req M e (C6 true e) 0 h 0 []
lemma Tk (l1 l2:List J):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Tu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b8 d ws).testBit r=false:=by
 rw [k7];simp only [List.any_eq_false];intro w hw;have h1:=Tu (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma An {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k7,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k7,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [P2 f r i,au];simp [hr]
lemma Ah {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M pairs lanes w) (f:∀ w ∈ ws,d0 M pairs lanes w)
  (e:b8 true (l1++l2)=2^pairs.length - 1) :
  lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b8 true l1)|||(b8 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y0,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k7,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b8 true ws).testBit r=true:=by
      rw [k7,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [P2 h r j,P2 f r j,au];simp [hr]
lemma Rj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d0 M pairs lanes w) (n:∀ w ∈ q,d0 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(k3 K lanes - e6 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (k3 K lanes - e6 p)&&&g1 lanes.length=g1 lanes.length:=by
 have t:=I7 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=F3 m (by omega);have j:=F3 l (by simp at s;omega)
 have i:=k6 lanes.length (k3 K lanes) (e6 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k6 lanes.length (k3 K lanes) (e6 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x6 lanes.length _ i.1] at hg;rw [x6 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g2 p idx <= g2 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g2]
  | cons w ws ih=>simp only [List.cons_append,g2];exact Nat.add_le_add_left ih _
 omega
lemma Ai {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   F7 M req (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (g1 lanes.length) (k3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,k3 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g6) ∈
    B7 (2^pairs.length - 1) (g1 lanes.length) K req M ws (C6 true ws)
     acc.length (k3 K lanes - e6 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u9 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b8 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An o hnc
  unfold B7
  have zh:(!acc.isEmpty&&beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d6,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d6,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d6,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩:g6) ∈
   Bool.rec (motive:=fun _=>List g6) [] [⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold u9 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at i
  have l:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An zl hnc
  rw [Ti true (w::ws)];unfold B7;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Ah hsub' h j l
   simp only [v,k,Nat.beq_refl,d6,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d0 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=i.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Tk];change e6 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (k3 K lanes - e6 acc.reverse) w.c =
     k3 K lanes - e6 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k3 K lanes - e6 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Rj zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,y0];change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ah hsub' m j;rw [n];exact l
   simp only [s,d6,↓reduceIte,z3,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Sc {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v6 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have zv:=za;unfold v6 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Br zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g6) ∈ m4 m60 j f K req M k:=by
  unfold m4;rw [zf,q,r]
  have h1:=Ai zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b8] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=I7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F3 zd (by omega)
 have x:=k6 lanes.length (k3 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j8 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xc xb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i9 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req :=
 Sc (Q7 j) hL i
theorem e4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K :=
 P0 (a8 j hL i)
noncomputable abbrev w5 (h target e m60 f k:ℕ) (q:Bool×g6):Bool :=
 !i9 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
theorem Td {K m60 u:ℕ} {masks:List ℕ}
  (z1:a1 a9 h9 u m60 0 0 K []=true)
  (v:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (z0:(m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,N a9 (B m) K (B m)) :
  b9 a9 K:=by
 have f:=Q7 (A:=Y) z1;have z:=f;unfold v6 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t0 a9 h9 (List.range i3)
 have o:∀ w ∈ i8 a9 h9 [] Y,d0 a9 pairs [] w :=
  fun w hw=>J7 (j w hw)
 apply Bc;apply P0;apply Br z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (i8 a9 h9 [] Y):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e6 l,l⟩:g6) ∈
   m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y):=by
  unfold m4
  have h1:=Ai (lanes:=[]) z2 (fun _ h=>by cases h)
   (i8 a9 h9 [] Y) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g1,k3] using y)
  rw [t];simpa [e6,b8,g1,k3] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e6 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Rb v (every m hm) zs hz hp

abbrev Qk:=133152
abbrev QE:=34359738367
abbrev QH:=8521760
abbrev u_3:=34905131040
abbrev u_4:=1048575
abbrev u_5:=68719476735
abbrev u_6:=2233928386592
abbrev u_7:=721591385
abbrev u_8:=38654707968
abbrev u_9:=545392672
abbrev u_a:=60129775160
abbrev u_b:=32715694110
abbrev u_c:=973319866
abbrev u_d:=147492
abbrev u_e:=183084
abbrev u_f:=216372
abbrev u_g:=141474
abbrev u_h:=48318569325
abbrev u_i:=24702185495
abbrev u_j:=22554084672
abbrev u_k:=23997186048
abbrev u_l:=12884951040
abbrev u_m:=834928689
abbrev u_n:=30064887552
abbrev u_o:=151589
abbrev u_p:=973082298
abbrev u_q:=196656
abbrev u_r:=13045809
abbrev u_s:=14913080
abbrev u_t:=64424759040
abbrev u_u:=142971416741920
abbrev u_v:=24702091287
abbrev u_w:=391999511
abbrev u_x:=32212379550
abbrev u_y:=13844532
abbrev u_z:=357912576
abbrev u_A:=886259712
abbrev u_B:=233016
abbrev u_C:=47244823340
abbrev u_D:=385970199
abbrev u_E:=477216768
abbrev u_F:=4299199581
abbrev u_G:=55848209664
abbrev u_H:=460175040
abbrev u_I:=15179385
abbrev u_J:=973319808
abbrev u_K:=805306416
abbrev u_L:=503439390
abbrev u_M:=13086277632
abbrev u_N:=872418612
abbrev u_O:=28353496730
abbrev u_P:=11717420
abbrev u_Q:=55834791168
abbrev u_R:=33294251999
abbrev u_S:=25087968727
abbrev u_T:=25088061463
abbrev u_U:=1835463
abbrev u_V:=22548665664
abbrev u_W:=436315776
abbrev u_X:=31146235712
abbrev u_Y:=24702186967
abbrev u_Z:=12779520
abbrev Qbw:=817889280
abbrev Qbx:=21480079360
abbrev Qby:=12884951052
abbrev Qbz:=872628276
abbrev QbA:=886046772
abbrev QbB:=851971200
abbrev QbC:=1125899906842623
abbrev QbD:=22554169344
abbrev QbE:=47982840620
abbrev QbF:=357912597
abbrev QbG:=4299166805
abbrev QbH:=4294967295
abbrev QbI:=25087967255
abbrev QbJ:=25082032151
abbrev QbK:=503441310
abbrev QbL:=486659904
abbrev QbM:=1090785345
abbrev QbN:=2181570690
abbrev QbO:=4363141380
abbrev QbP:=8726282760
abbrev QbQ:=17452565520
abbrev Qcv:=1022611260
abbrev Qcw:=56908537205
abbrev Qcx:=39728449893
abbrev Qcy:=47244823296
abbrev Qcz:=38654853120
abbrev QcA:=16106128335
abbrev QcB:=56720837888
abbrev QcC:=61069069880
abbrev QcD:=64424755260
abbrev QcE:=1056964608
abbrev QcF:=67645734912
abbrev QcG:=279241048324
abbrev QcH:=1116964193296
abbrev QcI:=42949673760
abbrev QcJ:=5368729600
abbrev QcK:=47244643116
abbrev QcL:=56706993460
abbrev QcM:=54525955250
abbrev QcN:=4295137357
abbrev QcO:=56706993408
abbrev QcP:=56922213749
abbrev QcQ:=25082033600
abbrev QcR:=20724842515
abbrev QcS:=22906492224
abbrev QcT:=68719476799
abbrev QcU:=137438957504
abbrev QcV:=274878164992
abbrev QcW:=549772328960
abbrev QcX:=1100568592384
abbrev QcY:=2266668990464
abbrev Qdz:=30541987868
abbrev QdA:=64424759100
abbrev QdB:=31138633565
abbrev QdC:=39728599077
abbrev QdD:=32715696030
abbrev QdE:=33294125023
abbrev QdF:=28995052418
abbrev QdG:=32220241950
abbrev QdH:=29451093723
abbrev QdI:=58888031670
abbrev QdJ:=24702092759
abbrev QdK:=22900987200
abbrev QdL:=25081939415
abbrev QdM:=22900901184
abbrev QdN:=22906404864
abbrev QdO:=28185812994
abbrev QdP:=28353601562
abbrev QdQ:=26850203200
abbrev QdR:=60144451640
abbrev QdS:=60144455168
abbrev QdT:=44023417449
abbrev QdU:=56720624896
abbrev QdV:=39258687744
abbrev QdW:=69810262081
abbrev QdX:=139620524162
abbrev QdY:=558482096648
abbrev QdZ:=3985729892026
abbrev Qea:=26847036160
abbrev Qeb:=31138633536
abbrev Qec:=22906404885
abbrev Qed:=57797512565
abbrev Qee:=55834791220
abbrev Qef:=56922210357
abbrev Qeg:=15267323918
abbrev Qeh:=55834578228
abbrev Qei:=24702185472
abbrev Qej:=65431146300
abbrev Qek:=4076264752404
lemma Qcj:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma Qel:Y.Nodup:=by decide +kernel
theorem Qsm {m u v k:Nat} (e:U [] m m (B u) (B v)=true) (h:O m (B v) k):O m (B u) k:=X e h
structure zD where
 m : ℕ
 p : ℕ
 k : ℕ
 t : ℕ
 n : ℕ
 pair : ℕ
 gd : ℕ
 bi : ℕ
 ls : List (ℕ×ℕ)
abbrev zA (d:zD):=a1 d.m d.t d.n d.pair d.gd d.bi d.k d.ls
abbrev zL (d:zD) (r:List ℕ):=(m4 d.pair d.gd d.bi d.k r d.m (i8 d.m d.t d.ls (B d.p))).map (fun s=>(true,s))
noncomputable abbrev zF (d:zD) (k:ℕ):=w5 d.m d.t d.n d.pair d.gd k
abbrev zG (d:zD) (k:ℕ) (l:List (Bool×g6)):=l.flatMap (m0 d.m d.pair d.gd k)
abbrev zS {α:Type} (l:List α) (i n:ℕ):=(l.drop i).take n
noncomputable abbrev zH (d:zD) (r:List ℕ):=(zL d r).all (zF d d.k)=true
theorem zB (d:zD) (l:∀ x ∈ d.ls,O x.1 (B d.p) (x.2-1))
 (h:zH d [] := by decide +kernel) (v:zA d=true := by decide +kernel):O d.m (B d.p) d.k:=
 e4 v l (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using h)
theorem zN (d:zD) (l:∀ x ∈ d.ls,O x.1 (B d.p) (x.2-1))
 (h:zH d (B d.p) := by decide +kernel) (v:zA d=true := by decide +kernel):N d.m (B d.p) d.k (B d.p):=
 a8 v l (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using h)
theorem zP {m v k:ℕ} (u:ℕ) (h:O m (B v) k)
 (ok:U [] m m (B u) (B v)=true := by decide +kernel):O m (B u) k:=X ok h
theorem zM {m' v k:ℕ} (m p:ℕ) (s:List (ℕ×ℕ)) (h:O m' (B v) k)
 (ok:U s m m' (B p) (B v)=true := by decide +kernel):O m (B p) k:=X ok h
theorem zR {m k p:ℕ} (h:O m (B p) k)
 (ok:f3 m k 14 (B p)=true := by decide +kernel):N a9 (B p) 14 (B p):=f9 Qcj Qel ok h
def QcZ {α:Type} (l:List α) (f:α→Bool) : List ℕ → ℕ → Prop
 | [],i=>(l.drop i).all f=true
 | n::ns,i=>(zS l i n).all f=true ∧ QcZ l f ns (i+n)
theorem Qfc {α:Type} (l:List α) (f:α→Bool) (ns:List ℕ) (i:ℕ)
 (h:QcZ l f ns i):(l.drop i).all f=true:=by
 induction ns generalizing i with
 | nil=>exact h
 | cons n ns ih=>exact l4 h.1 (ih (i+n) h.2)
theorem Qb {α:Type} {l:List α} {f:α→Bool} (ns:List ℕ) (h:QcZ l f ns 0):l.all f=true:=Qfc l f ns 0 h
theorem zJ (d:zD) (k:ℕ) (l:List (Bool×g6)) (h:(zG d (k+2) l).all (zF d (k+2))=true)
 (t:l.all (fun p=>!s5 d.t p.2.ws)=true := by decide +kernel):l.all (zF d (k+3))=true:=
 Ao d.m d.t d.n d.pair d.gd k l t h
def Qgg (a:Nat) (ws:List J):List J:=(ws.zipIdx.filter (fun w=>a.testBit w.2)).map Prod.fst
def QS (d:zD) (tags:List Nat):List (Bool×g6):=
 let w:=i8 d.m d.t d.ls (B d.p)
 tags.map fun i=>let s:=Qgg i w;(true,⟨0,d.bi-e6 s,s⟩)
theorem Qh (d:zD) (r:List Nat) (s:List (Bool×g6))
 (h:s.all (zF d d.k)=true) (ok:zL d r=s := by decide +kernel):zH d r:=by
 unfold zH;rw [ok];exact h

def zqO (gT:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (gT&&&M) k 1 (j8 M A)
def zqN (gT:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (gT&&&M) 1 0 zs S
theorem QtY {gT:Nat} {M K:ℕ} {A:List ℕ} (h:zqN gT M A K []) :
  zqO gT M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def QbR (gT:Nat) (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land gT M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land gT p.1) 0&&!beq (land gT p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (C3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Qda (gT:Nat) (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land gT M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land gT p.1) 0&&!beq (land gT p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem QtZ {gT:Nat} (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  QbR gT M target f m60 h i K lanes e A =
   (Qda gT M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Qua {gT:Nat} {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Qda gT M target e m60 f i K lanes=true) :
  QbR gT M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [QtZ,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ca];exact Sh _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=By hw;exact Tm (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ca]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bs _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=By hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem Qub {gT:Nat} {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:QbR gT M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  zqN gT M A K req:=by
 unfold QbR at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=gT&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  J7 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=I7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F3 f (by omega)
 have z2:=k6 lanes.length (k3 K lanes) (e6 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j8 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e6 l)&&&j=j:=by
  rw [zw];exact E6 (avM_fn:=fun M'=>j8 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B4 s f htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u9 m60 j k K l=true:=by
  unfold u9;simp only [yh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact B4 s f htr'
    . simp only [ag];exact z9 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P5 s z1 f htr' o h
    . rfl
 have zr:F7 M req l=true:=by
  simp only [F7,List.all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Quc {gT:Nat} {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:QbR gT M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req:=by
 have zv:=za;unfold QbR at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=gT&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Qub zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g6) ∈ m4 m60 j f K req M k:=by
  unfold m4;rw [zf,q,r]
  have h1:=Ai zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b8] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=I7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F3 zd (by omega)
 have x:=k6 lanes.length (k3 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j8 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xc xb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i9 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Qud {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:Qda gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req :=
 Quc (Qua j) hL i
theorem Que {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Qda gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqO gT M A K :=
 QtY (Qud j hL i)

theorem Qae {m d p q k t:Nat} (s:List (Nat×Nat)) (h:O d (B q) k)
 (v:k5 s m=d ∧ k5 s (t&&&m)=h9&&&d ∧ (K4 m (B p)).all (fun x=>(K4 d (B q)).contains (k5 s x))=true):
 zqO t m (B p) k:=by
 intro hb;obtain ⟨md,tt,av⟩:=v
 have moved:=Ap s m (t&&&m) k 1 (j8 m (B p)) hb
 rw [md,tt] at moved;apply h;apply B6 moved
 intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp av _ (Aj.mpr hx)))
theorem Qfd (d:zD) (hs:∀ x ∈ d.ls,zqO d.t x.1 (B d.p) (x.2-1))
 (w:zH d []) (v:Qda d.t d.m d.t d.n d.pair d.gd d.bi d.k d.ls=true := by decide +kernel):
 zqO d.t d.m (B d.p) d.k:=Que v hs (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using w)
lemma Qfe {m e z:Nat} (sub:m&&&e=m) (b:Bool) (a:Finset Nat)
 (f:Nat→Nat) (ok:∀ x∈a,f x&&&m=x) (h:Cj (e3 m) (e9 m) b a z):
 ∃ w,w&&&m=z ∧ Cj (e3 e) (e9 e) b (a.image f) w:=by
 have proper (w:Nat) (hw:w&&&m=z) (nz:z≠0 ∧ z≠m):w≠0 ∧ w≠e:=by
  constructor
  · intro he;subst w;simp at hw;exact nz.1 hw.symm
  · intro he;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
 cases b with
 | false=>
  obtain ⟨x,y,ne,rfl,hh⟩:=h
  have hx:=ok x (by simp)
  have hy:=ok y (by simp)
  have nd:f x≠f y:=by intro eq;rw [eq,hy] at hx;exact ne hx.symm
  obtain ⟨hm,hp⟩:=Finset.mem_filter.mp hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have go (w:Nat) (hw:w&&&m=z) (oo:w=f x&&&f y ∨ w=f x|||f y):
   ∃ u,u&&&m=z ∧ Cj (e3 e) (e9 e) false (({x,y}:Finset Nat).image f) u:=
   ⟨w,hw,f x,f y,nd,by simp,Finset.mem_filter.mpr
    ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using oo,proper w hw hp⟩⟩
  rcases hm with h1|h2
  · exact go _ (by rw [q6,hx,hy,h1]) (Or.inl rfl)
  · exact go _ (by rw [r4,hx,hy,h2]) (Or.inr rfl)
 | true=>
  obtain ⟨x,rfl,hh⟩:=h
  have hx:=ok x (by simp)
  obtain ⟨hm,hp⟩:=Finset.mem_filter.mp hh
  have hw:(e^^^f x)&&&m=z:=by rw [E9 sub,hx,Finset.mem_singleton.mp hm]
  exact ⟨_,hw,f x,by simp,Finset.mem_filter.mpr ⟨by simp,proper _ hw hp⟩⟩
lemma Qdb {m e z:Nat} (sub:m&&&e=m) (b:Bool) {s s':Finset Nat}
 (f:Nat→Nat) (ok:∀ x∈s,f x&&&m=x) (h:p9 (e3 m) (e9 m) b s z s'):
 ∃ w g,(∀ x∈s',g x&&&m=x) ∧ p9 (e3 e) (e9 e) b (s.image f) w (s'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
 have hr:r⊆s:=by rw [eq];exact Finset.subset_union_right
 obtain ⟨w,hw,hs⟩:=Qfe sub b a f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx)) hg
 have hn:w∉s.image f:=by
  intro hh;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
  have ee:=ok x hx;rw [he,hw] at ee
  exact fresh (ee.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x
 have gz:g z=w:=by simp [g]
 have gr:∀ x∈r,g x=f x:=by intro x hx;have ne:x≠z:=fun hh=>fresh (hh ▸ hr hx);simp [g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],?_⟩
 · intro x hx;rcases Finset.mem_insert.mp hx with rfl|hh
   · exact gz ▸ hw
   · rw [gr _ hh,ok _ (hr hh)]
 · rw [Finset.image_insert,gz,Finset.image_congr gr]
lemma QeO {m e t:Nat} (sub:m&&&e=m) (zs:List Nat):
 ∀ (nu:Nat) (s:Finset Nat) (f:Nat→Nat),i1 (e3 m) (e9 m) t nu zs s →
 (∀ x∈s,f x&&&m=x) →
 ∃ y vs,y&&&m=t ∧ vs.length=zs.length ∧ i1 (e3 e) (e9 e) y nu vs (s.image f):=by
 induction zs with
 | nil=>
  intro nu s f tr ok;change s={t} at tr;subst s
  exact ⟨f t,[],ok t (by simp),rfl,by simp [i1]⟩
 | cons z zs ih=>
  intro nu s f tr ok
  obtain ⟨ss,⟨h,ht⟩|⟨pos,h,ht⟩⟩:=tr
  · obtain ⟨w,g,good,step⟩:=Qdb sub false f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inl ⟨step,tr⟩⟩
  · obtain ⟨w,g,good,step⟩:=Qdb sub true f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inr ⟨pos,step,tr⟩⟩
def Qf (d:Nat):=2^(36+d)-1
def Qbk (v:Nat):=h9+68719476736*v
lemma Qgh (d y:Nat) (hy:y&&&a9=h9):
 ∃ j<2^d,y&&&Qf d=Qbk j:=by
 rw [Tz,Nat.and_two_pow_sub_one_eq_mod] at hy
 change y % 68719476736=h9 at hy
 unfold Qf Qbk
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
 change ∃ j<2^d,y % (68719476736*2^d)=h9+68719476736*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
 refine ⟨y % (68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
structure QI (e:Nat) (u:List Nat) where
 m:Nat
 val:Nat
 ref:∀ y zs,y&&&m=val → zs.length≤14 → ¬i1 (e3 e) (e9 e) y 1 zs u.toFinset
 sub:m&&&e=m
def Qa {e dst p k:Nat} (m t goal:Nat) (u:List Nat) (ss:List (Nat×Nat)) (h:¬j3 (e3 dst) (e9 dst) (goal&&&dst) k 1 (j8 dst (B p)))
 (valid:m&&&e=m ∧ t≠0 ∧ t≠m ∧ 14≤k+(u.toFinset.filter (fun w=>e8 m w=true)).card ∧
  k5 ss m=dst ∧ k5 ss t=goal&&&dst ∧ (K4 m u).all (fun x=>(K4 dst (B p)).contains (k5 ss x))=true := by decide +kernel):
 QI e u:=by
 refine ⟨m,t,?_,valid.1⟩
 obtain ⟨sub,nz,nm,bd,md,tt,avail⟩:=valid
 intro y zs eq len tr
 have av:∀ w∈u.toFinset,j0 m (j8 m u) (w&&&m):=by
  intro w hw;by_cases h0:w&&&m=0
  · exact Or.inl h0
  by_cases h1:w&&&m=m
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
   (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),h0,h1⟩))
 obtain ⟨n,hn,b⟩:=Ak sub (eq ▸ nz) (eq ▸ nm) zs 1 _ _ tr av
 rw [eq] at b
 have moved:=Ap ss m t k 1 (j8 m u) (J3 b (by omega) (le_refl 1))
 rw [md,tt] at moved;apply h;apply B6 moved
 intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp avail _ (Aj.mpr hw)))
theorem QJ (a d:Nat) (u:List Nat) (f:Nat→Nat)
 (cuts:List (QI (Qf d) u))
 (v:a9&&&Qf d=a9 ∧ (B a).all (fun w=>f (w&&&a9)&&&a9==w&&&a9)=true ∧
 (j8 a9 (B a)).image f=u.toFinset)
 (all:(List.range (2^d)).all (fun j=>cuts.any (fun c=>Qbk j&&&c.m==c.val))=true):
 N a9 (B a) 14 (B a):=by
 intro zs s len av req tr
 have eq:s=j8 a9 (B a):=by
  apply Finset.Subset.antisymm av;intro w hw
  simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨⟨x,hx,rfl⟩,_,_⟩:=hw;exact req x hx
 have ok:∀ x∈s,f x&&&a9=x:=by
  intro x hx;have hw:=av hx
  simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hw
  exact beq_iff_eq.mp (List.all_eq_true.mp v.2.1 w hw)
 obtain ⟨y,vs,hy,hl,trace⟩:=QeO v.1 zs 1 s f (m7 tr) ok
 rw [eq,v.2.2] at trace
 have ey:h9&&&a9=h9:=Bk.2.2;rw [ey] at hy
 obtain ⟨j,hj,ee⟩:=Qgh d y hy
 obtain ⟨c,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))
 have h:y&&&c.m=c.val:=by
  have g:=beq_iff_eq.mp hit
  rw [←ee,Nat.and_assoc,Nat.and_comm (Qf d) c.m,c.sub] at g
  exact g
 exact c.ref y vs h (by omega) trace

def Ql (u:List Nat) (w:Nat):Nat:=(u.find? (fun x=>land x a9==w)).getD w

abbrev Qab:=72057594037927935
abbrev Quf:=(V 0x15c2da2826510501ce)
abbrev Qug:=(V 457701887576458062)
abbrev Qg:=9223372036854775807
abbrev Quh:=(V 107428221825807)
abbrev Qui:=(V 96565048323166665)
abbrev QA:=18446744073709551615
abbrev Quj:=(V 111758609277384)
abbrev Qe:=0x7ffffffffffffffffffffffff
abbrev Quk:=(V 0x8d774b8945a040e70829a)
abbrev Qsn:=(V 128741914538262)
abbrev Qso:=(V 0x5d014e2cc3a35220a021e423584120280)
abbrev Qsp:=(V 0x5d014e2cf3a35220a0221423584120283)
abbrev Qsq:=(V 527326904362480137)
abbrev Qsr:=(V 0x75114e2cf70e10228364f0481c9)
abbrev Qss:=(V 0x75170560b5ce58248815000a)
abbrev Qst:=(V 0x75170e68f60c5e35a052149e10208344b408389306)
abbrev Qsu:=(V 0x74b7056115c858248e14910300f)
abbrev Qsv:=(V 0x74b70968a1030832d128f210)
abbrev Qsw:=(V 128329468911874)
abbrev QD:=1152921504606846975
abbrev Qsx:=(V 55218651005256650)
abbrev Qsy:=(V 0x8c54427432c489741471529680268f214)
abbrev Qsz:=(V 0x8c54437442c28854217052a0802389682)
abbrev QsA:=(V 0x7461492ca68c08f210)
abbrev QsB:=(V 0x7461472ca69809921c)
abbrev QsC:=(V 0x7461492ca69809b21c)
abbrev QsD:=(V 0x8e22d644a85e2523c6214394)
abbrev Qge:=(V 0x8e289e5d058c50e44c412)
abbrev QsE:=(V 0x8e28a15d058f50e44a409388)
abbrev QsF:=(V 0x15c0990da2d62132544443813d9)
abbrev QsG:=(V 0x15c0990dd2c420125c44a3873c4)
abbrev QsH:=(V 0x15c0990dd2d621325744a3873d6)
abbrev QsI:=(V 0x15c09d0da2d621725444439c3dd)
abbrev QsJ:=(V 128329463509280)
abbrev QsK:=(V 0x2d68d015c74425484e0da6c221280c098680)
abbrev QsL:=(V 0x45639441715c09a11d)
abbrev QsM:=(V 0x75671060459148510c)
abbrev QsN:=(V 0x8d088e80c5ce58c51e44c41e392)
abbrev QsO:=(V 0x8d088e80f5ce58f52144a408389)
abbrev QsP:=(V 154309621518862)
abbrev QsQ:=(V 0x15004e08f0cc2d61d421525244a3553923c6)
abbrev QsR:=(V 0x1500620960ca2cf1e121544c35e3923c6)
abbrev QsS:=(V 0x74a70968b15010f0912cf283210)
abbrev QsT:=(V 0x74a70868b14810b08a)
abbrev QsU:=(V 0x2ca8d015c74424884e0da6c280f)
abbrev QsV:=(V 0x2ca8c814974a25084e0cf6d121c81a09168a)
abbrev QsW:=(V 0x2c444274321068f25c)
abbrev QsX:=(V 0x5e115e46050908638858f10c408)
abbrev QsY:=(V 0x5e215e46051008c58a106408)
abbrev QsZ:=(V 24064165462542)
abbrev Qta:=(V 24270323905038)
abbrev Qtb:=(V 0x8578a378581125429118220e3d64233043a3)
abbrev Qtc:=(V 202979607943906250)
abbrev Qtd:=(V 0x5d08e215c4562ca50e09a11d)
abbrev Qte:=(V 0x2d145d08421039c0c425c3da)
abbrev Qtf:=(V 23583078834716)
abbrev Qtg:=(V 0x5d015c4562ca74450e09a)
abbrev Qth:=(V 0x86289079c81625c28c1982123d640e31a394)
abbrev Qti:=(V 100000380148286426)
abbrev Qtj:=(V 0x8d015c2d674484e0da2546c280c098212680)
abbrev Qtk:=(V 0x8e215c2d674485e0d82526c009a214)
abbrev Qtl:=(V 0x1502d64440cc2523c0)
abbrev Qtm:=(V 0x1622d64440e02543c2)
abbrev Qtn:=(V 0x89058a78e32061a48800280f3a169b509083)
abbrev Qto:=(V 0x89078e32061a49400280f3a169b515083)
abbrev Qtp:=(V 0x1504562ca74408f395209683116417717)
abbrev Qtq:=(V 0x5e21502d64445230842223905610cf261)
abbrev Qtr:=(V 0x5e21502d644a52108f2153895630ca2623d6)
abbrev Qts:=0xffffffffffffffffffffffffffffffffffff
abbrev Qtt:=(V 639894419403736143)
abbrev Qtu:=(V 0x8e15c97432cf8a158f70529150868220e)
abbrev Qtv:=(V 0x8e11492cf4438620ca2503c4)
abbrev Qtw:=(V 0x75b69b14910a08b2c3209)
abbrev Qtx:=(V 530040001716592711)
abbrev Qty:=(V 0x75b15c2d9683084201)
abbrev Qtz:=(V 0x75b1492c369b083209)
abbrev QtA:=(V 0x75b15c2db68308421c)
abbrev QtB:=(V 0x8d58948165e144f40e)
abbrev Qq:=0xffffffffffffffffffffffff
abbrev QtC:=(V 0x8d52cf45b85424e3da81621039c)
abbrev QtD:=(V 0x8d581b1540db09a2d626221c)
abbrev QtE:=(V 0x8e285080a15e0cc0862ca24e)
abbrev QtF:=(V 0x89542158f29b10379432048e19a00280f39552121c083)
abbrev QtG:=(V 0x8d51497432cf89710f70929181609168f210)
abbrev QtH:=(V 0x8d51497432db89711b70928381608369b209)
abbrev QtI:=(V 0x8d579281614900608a2db19821c)
abbrev QtJ:=(V 0x8d52cf743816210684)
abbrev QtK:=(V 0x8d52db74381621c684)
abbrev QtL:=(V (Nat.lor (Nat.shiftLeft 0x8d51497432db89711b70928379200 64) 7351705693250499081))
abbrev QtM:=(V 0x8d51492cf7437d40481ce64289710f291709)
abbrev QtN:=(V 0x8d51612c374f7d70551e165189412028270e)
abbrev Qar:=18014398509481983
abbrev QaJ:zD:=⟨47256357676,2343,9,4295133196,42961224480,Qar,2080,2145,[(u_P,8),(47256354860,8)]⟩
abbrev Qff:=zL QaJ []
abbrev Qgi:=zS Qff 0 1
abbrev Qgj:=zG QaJ 8 Qgi
abbrev Qbc:=0x7fffffffffffffffffffffffffffffffffff
abbrev Qem:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev QtO:=585610922974906400
abbrev QtP:=604786963069692322
abbrev QL:zD:=⟨66537906045,3447,13,5054307421,61483598624,Qem,QtO,QtP,[(65514495808,11),(u_E,7),(30541873152,7),(Qdz,10),(Qcv,11),(425985600,6),(6389784,5),(408944664,5),(971247225,9),(49085340525,12)]⟩
abbrev Qen:=QS QL [511]
abbrev Qgk:=zS Qen 0 1
abbrev Qeo:=zG QL 12 Qgk
abbrev Qgl:=zS Qeo 1 1
abbrev Qgm:=zG QL 11 Qgl
abbrev Qgn:=zS Qeo 5 1
abbrev Qfg:=zG QL 11 Qgn
abbrev Qgo:=zS Qfg 8 1
abbrev Qgp:=zG QL 10 Qgo
abbrev QtQ:=(V 0x74f71069114910a08b2c3209)
abbrev QtR:=(V 0x74f8c95e12c370e8885a0282691803509205)
abbrev QtS:=(V 0x74f1552c37101162966510571d5)
abbrev Qgq:=(V 128604475576598)
abbrev Qgr:=(V 526662645834068494)
abbrev Qgs:=(V 0x3905615225a05e3084)
abbrev Qgt:=(V 0x74f70e6918c988880b2c3282205)
abbrev Qgu:=(V 128604475527434)
abbrev Qgv:=(V 128604442071328)
abbrev Qgw:=(V 0x8c988880a5e158a50844f40e)
abbrev Qgx:=(V 0x8c95e174f2c38885a070e282803509691205)
abbrev Qgy:=(V 0x8c944f7432db88740d70129981938d684201)
abbrev Qgz:=(V 0x8c92cf45b84824e3da80a21039c)
abbrev QgA:=(V 0x8c981b1480db09a2ca26221c)
abbrev QgB:=(V 154584650363397)
abbrev Qan:=0xfffffffffffffffffffffffffffffffffffffff
abbrev QgC:=(V 0x6c370564274428b1c80cf11104e150)
abbrev QgD:=(V 0x60c71075168f083209)
abbrev QgE:=(V 0x74c8ce1502d160678800a19168a802084210)
abbrev QgF:=(V 0x74c1502cf68608a209)
abbrev QgG:=(V 525818220903924238)
abbrev QgH:=(V 0x3063874093cb44a1802012832452c401809911b0dd15c)
abbrev Qd:=0xfffffffffffffffffffffffff
abbrev QgI:=(V 0x8d05e274a2c488e5a0708282811510684205)
abbrev QgJ:=(V 0x85780b1620d608a254)
abbrev QgK:=(V 0x3063874083cb44a1802012822452c401809911a0dd15c)
abbrev QgL:=(V 0x75b15c2d945a64f0501cd34e6c30c42503c2)
abbrev QgM:=(V 0x75b1612cf44305f1cd35f6da0e024e3c2)
abbrev QgN:=(V 530041651184927246)
abbrev QgO:=(V 0x5a040870e10252138968f0835e344b74b49e306606)
abbrev QgP:=(V 0x8d45ce4607422da88e5a0414705282684205)
abbrev QgQ:=(V 0x88e58f28c854252788)
abbrev QgR:=(V 0x8c888980a5ce58f51044a421389)
abbrev QgS:=(V 154309655122460)
abbrev QgT:=(V 0x1485ce46074208a5103a268410b5a0423708)
abbrev QgU:=(V 154309655073296)
abbrev QgV:=(V 0x1485c944b2c60a05213a321e12058341e280)
abbrev QgW:=(V 0x6c270866075a24528b1e32da0c411a062148)
abbrev QgX:=(V 0x5de16246051209639258610a408)
abbrev QgY:=(V 24339043410452)
abbrev QgZ:=(V 0x78848930a18b88e58f291521223)
abbrev Qha:=(V 0x14e2e04422230cf261)
abbrev Qhb:=(V 0x1482e04420a02233a30ca2623c4)
abbrev Qhc:=(V 0x1502d64440842173900cc2523c0)
abbrev Qhd:=(V 0x5d015c45650e09a58c118412)
abbrev Qhe:=(V 0x15c2d644409d21739c0d82523c0)
abbrev Qhf:=(V 0x15c2d644409d21739c0da2543dd)
abbrev Qhg:=(V 0x5d015c45650e09a11d)
abbrev Qhh:=(V 0x40870e5a010238968f52108344b74b5e330660649e)
abbrev Qhi:=(V 0x40e7085a010268a52274b5e360649e)
abbrev Qhj:=(V 0x78848930a88e58f521)
abbrev Qhk:=(V 0x8c814e2e07428490cf6cf80608c21e680)
abbrev Qhl:=(V 0x8ce1482e07428500ca2626c480c08621e680)
abbrev Qhm:=(V 94063238044250721)
abbrev Qhn:=(V 0x1482e04420ca2623c4)
abbrev Qho:=(V 0x1482e04420a02233a30c625e3c0)
abbrev Qhp:=(V 0x14e2e04422230cc25e3c0)
abbrev Qhq:=(V 0x5c814e46050908f3a158b120423)
abbrev Qhr:=(V 0x5ce14846051008a3a25a010b423)
abbrev Qhs:=(V 22552337056291)
abbrev Qht:=(V 22964653855267)
abbrev Qhu:=(V 0x14e09100c2d120e18c)
abbrev Qhv:=0x20820820820820820820
abbrev Qhw:=0x269a79e4924921861862
abbrev QaK:zD:=⟨65498505085,3687,11,4295138397,61203366688,Qe,Qhv,Qhw,[(u_t,9),(QdA,10),(u_h,10),(Qcw,10),(QdB,10),(Qcx,7),(QdC,7),(Qcy,7),(u_Q,7),(u_8,4),(Qcz,4),(2405,5),(u_o,5)]⟩
abbrev Qfh:=zL QaK []
abbrev Qhx:=zS Qfh 4 1
abbrev Qhy:=zG QaK 10 Qhx
abbrev Qdc:=36028797018963967
abbrev Qhz:=(V 0x89f41f71e2a07cd64c1ce84e3e06c6248781304600182)
abbrev QhA:=(V 0x89f41e71f2a07d33526561d48543c66e0248781300604182)
abbrev Qaz:=0x3fffffffffffffffffffffffffffffffffffff
abbrev QeP:=(V 147288708380377)
abbrev QhB:=(V 0x5df54d5075998e285080a89c15e0cc0861182ca24e29a)
abbrev QhC:=(V 156086947813209)
abbrev QhD:=(V 0x8df5c714175958a508)
abbrev QhE:=(V 639331332011362137)
abbrev QhF:=(V 0x8df5d314145931841c)
abbrev QhG:=(V 0x4c758a7a130f48900361b508)
abbrev QhH:=(V 0x5df8e115e2e05478490c624850d80f08c20e)
abbrev QhI:=(V 0x8df7a18a15c7489586508141003103)
abbrev QaA:=0x7ffffffffffffffffffffff
abbrev QhJ:=(V 0x8df5d314745900631810a41c)
abbrev QhK:=(V 0x8df5c71414597a148900331b58a41c)
abbrev QhL:=(V 0x8df7a18a15c7489586141003103)
abbrev QT:zD:=⟨33814345695,1887,13,4550857821,29263487874,Qem,u_u,151975849764961,[(u_R,12),(33814345664,12),(u_S,11),(25082033623,11),(u_T,11),(QdD,11),(16110121935,10),(29451204315,11)]⟩
abbrev Qep:=QS QT [511]
abbrev QhM:=zS Qep 0 1
abbrev Qeq:=zG QT 12 QhM
abbrev QhN:=zS Qeq 0 1
abbrev QhO:=zG QT 11 QhN
abbrev QhP:=zS Qeq 7 1
abbrev QhQ:=zG QT 11 QhP
abbrev QhR:=(V 0x7517056115d058448514e10201a)
abbrev QhS:=(V 0x45915c2dd75b38108421c68340710a29b709)
abbrev QhT:=(V 529609261870285078)
abbrev QhU:=(V 107421683503107)
abbrev QhV:=(V 81932406730047189003)
abbrev QhW:=(V 0x8d484e81a1520cc0982d625021c)
abbrev QhX:=(V 0x8d484e81a1550cf09b2d625021c)
abbrev QhY:=(V 155340749251100)
abbrev QhZ:=(V 0x8d45d515245678848900630a88e58f10a)
abbrev Qia:=(V 89275311380121)
abbrev Qib:=(V 0x8d35df1412d97921988945a010229a21c)
abbrev Qic:=(V 0x8d35cd1412d979448e00219a88e58c10229880c51021c)
abbrev Qid:=(V 0x8d35cd1412d979448e00219a89558f10329b80f51008321c)
abbrev Qie:=(V 0x7d389479281640e102)
abbrev Qif:=(V 0x7d389479581640e30f4a1102003)
abbrev Qig:=(V 563945318845080590)
abbrev Qih:=(V 0x7d389479581640e30f4a1)
abbrev Qii:=(V 0x8d35d515245678748900630a88d58f10a)
abbrev QeQ:=0xfffffffffffffffffffff
abbrev Qij:=(V 0x8d37948928165cd48e58c510141002102)
abbrev Qik:=(V 0x8d37948958165cd48e58f510141002103083)
abbrev Qil:=(V 0x8d37958925c7489586141003103)
abbrev Qim:=(V 0x8d37928948165df141102)
abbrev Qin:=(V 0x8d37958948165df4a1141003102)
abbrev Qio:=(V 0x8d37948925c7488586141002102)
abbrev QaL:zD:=⟨QdE,1891,9,4299162717,28994962306,Qq,QH,9853090,[(u_v,7),(32220119070,7),(u_U,4),(2884299,4)]⟩
abbrev Qfi:=zL QaL []
abbrev Qip:=zS Qfi 0 1
abbrev Qiq:=zG QaL 8 Qip
abbrev QaM:zD:=⟨u_R,1895,11,u_F,QdF,Qaz,u_9,562436258,[(u_i,9),(QdG,9),(33294251968,10),(8255455,10),(QdE,10)]⟩
abbrev Qfj:=zL QaM []
abbrev Qir:=zS Qfj 0 1
abbrev Qis:=zG QaM 10 Qir
abbrev Qit:=(V 89412780701339)
abbrev QU:zD:=⟨33814345695,1911,13,4550857821,29263487874,Qem,u_3,38143932514,[(29451204288,11),(33814218719,12),(u_w,10),(511303710,10),(u_R,12),(QdH,10)]⟩
abbrev Qer:=QS QU [511]
abbrev Qiu:=zS Qer 0 1
abbrev Qes:=zG QU 12 Qiu
abbrev Qiv:=zS Qes 0 1
abbrev Qiw:=zG QU 11 Qiv
abbrev Qix:=zS Qes 1 1
abbrev Qiy:=zG QU 11 Qix
abbrev Qiz:=(V 0x8e11492db4438620ca25c3c411b29d41c)
abbrev QiA:=(V 0x84d2506d10cf88128470510f8c72cf74f15081921068f091)
abbrev QiB:=(V 0x8e215c2ca4440db3db11d41c)
abbrev QeR:=(V 0x5e215c2ca44451f0992073815610db3db)
abbrev QeS:=(V 0x5e215c2c444a51f0992013875630dd25c3c4)
abbrev QeT:=(V 0x88d71029110f7d36561d70558556cf2458d7751)
abbrev QiC:=(V 0x5cd1502cf44c5130962153925470ca3c6)
abbrev QiD:=(V 0x8cd89080c5d3512759698)
abbrev QiE:=(V 0x8cd89080f5c758a50975969b)
abbrev QiF:=(V 0x8cd89080f5d351575969b)
abbrev QiG:=(V 0x3d13115574971c12842451836dd61d)
abbrev QiH:=(V 53964504086045)
abbrev QiI:=(V 0x8cd8908115d3513759699)
abbrev QiJ:=(V 0x8cd2d174f7c11c5643885291709)
abbrev QiK:=(V 0x8cd5c714175989058a80f50908369b)
abbrev Qas:zD:=⟨988524218,3611,11,709004312,279519906,Qd,u_6,2514259155041,[(u_c,10),(15445690,10),(988520506,10),(988524160,10),(852172800,6),(174762,6),(436315802,7)]⟩
abbrev Qet:=QS Qas [127]
abbrev QiL:=zS Qet 0 1
abbrev QiM:=zG Qas 10 QiL
abbrev QiN:=(V 0x8c75c81492ca44a84d54e0cf2503ca88158210a)
abbrev QiO:=(V 0x8c714944a0613623c4)
abbrev QiP:=(V 0x8d78548160c20842d124e210)
abbrev QiQ:=(V 0x8d774b2d189510370928f81608368f210)
abbrev QeU:=(V 0x5c714844a51f0a02233a25410e02633c459911a29d41c)
abbrev QiR:=(V 0x8c714874b2ca88110270828281909a)
abbrev QiS:=(V 0x8c714974b2ca88110370928381909b683209)
abbrev QiT:=(V 0x8d384d8191520cc0982d625021c)
abbrev QiU:=(V 0x8d385f8191540d909a2d626221c)
abbrev QiV:=(V 0x4c77cd48878e32061a50980f3a169b58a890)
abbrev QiW:=(V 0x7c788878980a40e30f4c758a4a1508102003)
abbrev QaN:zD:=⟨67612438462,3893,12,5066886172,62545552290,Qan,u_6,2442302466146,[(257982,10),(63250345658,11),(QdI,10),(905973174,8),(u_p,8),(32715696000,10),(u_x,9)]⟩
abbrev Qfk:=zL QaN []
abbrev QiX:=zS Qfk 0 1
abbrev QiY:=zG QaN 11 QiX
abbrev QiZ:=(V 0x8c14422c47407cd34e1d064c893414296712)
abbrev Qja:=(V 0x8c14442c27407cd3501ce64c8902a071e)
abbrev Qjb:=(V 0x8c14402c27447d33521d465689341e2a0713)
abbrev Qjc:=(V 0x8c12c47407cd1d064c893296712)
abbrev Qjd:=(V 0x8c12c27407cd1ce64c88d2a071e)
abbrev Qje:=(V 0x8c12c27447d31d46568932a0713)
abbrev Qjf:=(V 0x10300334738840930a4c750858f4898a17a1)
abbrev Qjg:=(V 0x8c14422c37447c73481c964a88840e28f70e)
abbrev Qjh:=(V 0x8c774a7c11c564488d291710)
abbrev Qji:=(V 0x8c72ca7467cd1d064c893296712)
abbrev Qjj:=(V 0x1c12c31802845d514944f)
abbrev Qjk:=(V 0x8c12c24407d31d43528542483c6)
abbrev Qjl:=(V 0x8c14432c27407c73491c86468884212a071e)
abbrev Qjm:=(V 0x8c14432c27447c73491c864a8884212a0708)
abbrev Qjn:=(V 0x8815832804e11de252)
abbrev QaO:zD:=⟨u_R,1902,12,u_F,QdF,Qaz,u_6,2649533847714,[(u_i,10),(u_x,10),(8255455,11),(QdE,11),(QcA,8),(7190235,9),(7516221447,6)]⟩
abbrev Qfl:=zL QaO []
abbrev Qjo:=zS Qfl 0 1
abbrev Qjp:=zG QaO 11 Qjo
abbrev Qjq:=(V 0x7cd89078e32049400261a)
abbrev Qjr:=(V 0x8c75cd1412d978848e00219a88958f10329b81b51008321c)
abbrev Qjs:=(V 0x8c54402c27447d73521d465688541e2a0705)
abbrev Qjt:=(V 0x8c52c04427d71d235484525e3e0)
abbrev Qju:=(V 0x8c52c04447c51de3628572523d6)
abbrev Qjv:=(V 0x1410020841035cd48e51058f8c778880a8892d919a21c29b)
abbrev Qjw:=(V 0x8cd1502d144f8410c42503c488710a)
abbrev Qjx:=(V 0x44c3cc2c01c12842457586d8)
abbrev Qjy:=(V 0x58c5cd51048e1001410802982d921c19a)
abbrev Qjz:=(V 0x4422c374438808320968a40910328f709)
abbrev QjA:=(V 0x8621cd2502d118c20e0c43ca)
abbrev QjB:=(V 0x8621cd25018c2d120e3ca)
abbrev QjC:=(V 0x5e21634605100a058a10b408)
abbrev QjD:=(V 0x5e31624605230963a358b10a408)
abbrev QaP:zD:=⟨59070447095,3407,11,4299299925,54771147170,Qaz,u_6,2513169422434,[(u_i,9),(59056029175,10),(59070447040,10),(u_V,7),(u_j,7),(u_Q,7),(u_G,7)]⟩
abbrev Qfm:=zL QaP []
abbrev QjE:=zS Qfm 0 1
abbrev QjF:=zG QaP 10 QjE
abbrev QjG:=(V 0x3d15571c12842451806dd)
abbrev QjH:=(V 0x51f5635e249e5a02012452c41802823873c44423004010990dd15c01811a)
abbrev Qat:zD:=⟨59992968695,3419,11,4953476181,55039492514,Qan,u_3,39268538465,[(59978550775,10),(59992968640,10),(23991420288,6),(u_k,6),(u_j,7),(u_G,7)]⟩
abbrev Qeu:=QS Qat [255]
abbrev QjI:=zS Qeu 0 1
abbrev QjJ:=zG Qat 10 QjI
abbrev QjK:=(V 0x5cd14e2d144f51f0a02233a15410e02613e0)
abbrev QjL:=(V 0x8cd14e2cf7517c70481c964f88810228370e)
abbrev QjM:=(V 0x8cd8478812cf283405)
abbrev QeV:=(V 0x5c12c244450d08420e3905470c42503ca59911d29a41c)
abbrev QjN:=(V 0x8df5df15e46078148130288758b106408)
abbrev QjO:=(V 0x8df5df1624607814a200430288758b10a408)
abbrev Qaf:zD:=⟨59070221815,3403,10,4299164757,54771057058,Qq,u_3,38177487073,[(QdJ,9),(u_j,7),(u_G,7),(41875933671,7),(57982062006,7),(u_v,7)]⟩
abbrev Qev:=QS Qaf [127]
abbrev QjP:=zS Qev 0 1
abbrev Qfn:=zG Qaf 9 QjP
abbrev QjQ:=zS Qfn 11 1
abbrev QjR:=zG Qaf 8 QjQ
abbrev QjS:=0x7fffffffffffffffffffffffffffffffff
abbrev QjT:=(V 0x8817051032838c774b1492c381968309b209)
abbrev QjU:=(V 22071183163932)
abbrev QjV:=(V 22483500048924)
abbrev QjW:=(V 0x78d88781949058a51c60f70969b)
abbrev QjX:=(V 0x78d88181949058451c61170569d)
abbrev QjY:=(V 0x8412453c30c488728b40510b8cd2d1)
abbrev QjZ:=(V 0x7c788178d04910300f64b705611)
abbrev QaQ:zD:=⟨u_c,3607,9,704810008,268509858,Qg,u_6,2511004916065,[(u_p,8),(301989906,4),(301991040,4),(u_W,6),(839065650,6),(241338,7),(174762,5)]⟩
abbrev Qfo:=zL QaQ []
abbrev Qka:=zS Qfo 4 1
abbrev Qkb:=zG QaQ 8 Qka
abbrev Qkc:=(V 0x8df78d8818195c149058451c14d00c10c098)
abbrev Qkd:=(V 0x8df78d8878195c749058a51c14d00c106098)
abbrev Qke:=(V 0x7e104910a00664f71060c)
abbrev Qkf:=(V 0x7e38a104510364b709606)
abbrev Qkg:=(V 568302746758874636)
abbrev Qkh:=(V 0x7e38a104510364b7096066ca)
abbrev Qki:=(V 0x7e304565171060c6cf)
abbrev Qkj:=(V 0x7e186304910a0060cb64f71060c6d1)
abbrev Qkk:=37479099070394009632
abbrev Qkl:=45677651644082428001
abbrev QM:zD:=⟨1005567739,3671,11,u_7,283976354,Qan,Qkk,Qkl,[(u_c,10),(460175067,10),(869219571,10),(851971250,7),(u_H,8),(869216307,8),(u_I,9),(9177315,4),(9318435,4),(11182122,4),(11184768,4)]⟩
abbrev Qew:=QS QM [255]
abbrev Qkm:=zS Qew 0 1
abbrev Qdd:=zG QM 10 Qkm
abbrev Qkn:=zS Qdd 18 1
abbrev Qko:=zG QM 9 Qkn
abbrev Qkp:=zS Qdd 19 1
abbrev Qkq:=zG QM 9 Qkp
abbrev Qkr:=zS Qdd 26 1
abbrev Qks:=zG QM 9 Qkr
abbrev Qkt:=(V 639050607616164550)
abbrev Qku:=(V 96565048306385352)
abbrev Qkv:=(V 529328974430782150)
abbrev Qkw:=(V 529196195312132179)
abbrev Qkx:=(V 0x74a70868b8d088e8112c4282205)
abbrev Qky:=(V 0x74a1502c4684091210)
abbrev Qkz:=(V 0x74a1502d668608c212)
abbrev QkA:=(V 0x29821e2c618041c3a245830459951f5c748111a0a015e020)
abbrev QkB:=(V 0x6d82523cc0c02961d3214)
abbrev QkC:=(V 0x7585d215e2c644005f35f6da5540e02483c2)
abbrev QkD:=(V 0x8d25de44c7462d88945a040e70829a)
abbrev QkE:=(V 0x7581522c611665a0541c8)
abbrev QkF:=(V 0x7581522c01162966580571d2)
abbrev QkG:=(V 0x60c71068f515209083751)
abbrev QkH:=(V 0x74c1522c671011664f0551c9)
abbrev QkI:=(V 128398317134102)
abbrev QkJ:=(V 0x74c1502d1680084210)
abbrev Qau:zD:=⟨16244605,3851,11,4365405,11879200,Qe,u_u,169778572831009,[(u_I,10),(6657600,7),(14110773,9),(253821,10),(4526080,4),(104000,5),(u_o,5),(200753,5)]⟩
abbrev Qex:=QS Qau [127]
abbrev QkK:=zS Qex 0 1
abbrev QkL:=zG Qau 10 QkK
abbrev QkM:=(V 0x74670968a8d28958162d829b209)
abbrev QkN:=(V 0x7468d25de2d87088945a029a)
abbrev QkO:=(V 0x74615e44c2d870812040e29a65a06234e1c8)
abbrev QkP:=(V 0x74b16370812029a65a0621c8)
abbrev QkQ:=(V 0x74b8c95c844a7098a15a042168a80f50e3a1)
abbrev QkR:=(V 0x74b8c81492ca6d184e0cf25068a80a09121c)
abbrev QkS:=(V 48828917270360)
abbrev QkT:=(V 0x74b70968a8d78958162d128f210)
abbrev QkU:=(V 0x74b70768a8d7893816299207)
abbrev QkV:=(V 0x74b8c71492ca6d184d0cf25068a81909121c)
abbrev QkW:=(V 0x2c65d244c7581c84d434e65a)
abbrev QkX:=(V 0x74b8d77088945a040e68a)
abbrev QkY:=(V 48815835833420)
abbrev QkZ:=(V 0x7468d244c2d870889440e29a816)
abbrev QaR:zD:=⟨31632774976,1852,11,4517303360,27115471616,Qe,u_6,2441177610404,[(425985600,7),(22906406208,9),(QdK,8),(31625172800,10),(494262080,10),(u_X,10),(357913920,8)]⟩
abbrev Qfp:=zL QaR []
abbrev Qla:=zS Qfp 0 1
abbrev Qlb:=zG QaR 10 Qla
abbrev Qlc:=(V 0x7401522cc684096210)
abbrev Qld:=(V 0x74015e2cc6820a020e)
abbrev Qle:=(V 0x7437056848d58978162cf291210)
abbrev Qlf:=(V 0x7437056848d58978162db283205)
abbrev Qlg:=(V 523310525825225230)
abbrev Qlh:=(V 0xc055e3cc6c65e374b08452239068a5a0708)
abbrev Qli:=(V 0x2802122cc405397582)
abbrev Qlj:=(V 0x7407016848d28938162d8299201)
abbrev Qlk:=(V 0x44035e4123d82c41e229625c7426607146da)
abbrev Qll:=(V 0x7401522d868409621c)
abbrev Qlm:=(V 0x7401412c469809921c)
abbrev Qln:=(V 0x4402c27443521d465641e2a0722)
abbrev Qlo:=(V 0x451027927d78948164e360664b70868a)
abbrev Qlp:=(V 0x7407056848d28978162cc291210)
abbrev Qlq:=(V 0x7407056828de89e2cc29120e)
abbrev Qlr:=0x1ffffffffffffffffffff
abbrev Qls:=(V 0x74071264c6d844241434e3da2c42961d4252)
abbrev Qlt:=(V 0x7401412c444264c04d1d034e6d80cc25c3da)
abbrev Qlu:=(V 0x44f40d8e189f743701644682)
abbrev Qlv:=(V 0x74f1612c370e120282)
abbrev Qlw:=(V 0x74f1612db70e12029a)
abbrev QeW:=(V 310515515575243396)
abbrev Qlx:=(V 0x3d985c0da6d87d004e64c12071e680)
abbrev Qly:=(V 0x6c06436826042521d521419685e7de7a23d635239430a)
abbrev Qlz:=(V 522441620510482592)
abbrev QlA:=(V 0x1801c12452843d16dd)
abbrev QlB:=(V 0x75865a44c34e2c61c8)
abbrev QlC:=(V 0x75815c2d945a68608a2073876c00c42413ca)
abbrev QlD:=(V 0x75815c2d945b68608a2073896c00c42413c4)
abbrev QlE:=(V 0x75815c2d945a64c0501cd34e6c00c42503c2)
abbrev QlF:=(V 0x44c34e2c61c875865a)
abbrev QlG:=(V 0x74c8d014e2d179c01a18c80420e)
abbrev QlH:=(V 0x3c638940844a55e5215a05e20d809b11a15c)
abbrev QlI:=(V 0x3d985c0da7d004e120)
abbrev QlJ:=(V 156011674829510)
abbrev QlK:=(V 550337543973418525)
abbrev QeX:=0xfffffffffffffffffffffffffffffffffff
abbrev QlL:=(V 0x8e144f2c375b1c1284)
abbrev QlM:=(V 639841238326710916)
abbrev QlN:=(V 0x8413c40c26c27cd35004e64489012070e09a)
abbrev QlO:=(V 0x75815244c2c611665a05434e1c8)
abbrev QlP:=(V 0x2982521802c041c3d63044585995534815c7)
abbrev QlQ:=(V 0x8d544f7432db89340d70129981638d684201)
abbrev QlR:=(V 0x8dc2da45885024e3cc816214392)
abbrev QlS:=(V 0x8dc2d945a86225f3e0816213394)
abbrev QlT:=(V 0x8dc7e28508162d91e224d21345835e3cc392)
abbrev QlU:=(V 0xc055e3c66cc5e344b74b0805213896861005a0408709)
abbrev QlV:=(V 0x75b5c91612cf4434c705f1cd35f6da5480e024e3c2)
abbrev QlW:=(V 0x75815e2c644005f35f6da0e02483c2)
abbrev QlX:=(V 129230705050310)
abbrev QlY:=(V 0x75815c2d968608a207)
abbrev QlZ:=(V 0x3473883ca44b2508620c4)
abbrev Qma:=(V 0x8d774b89340d70729981638d699207)
abbrev Qmb:=(V 0x44f40d34e8c98877c880a743701642684)
abbrev Qmc:=(V 0x58f5cd51048e10314108300329b2d921c19a)
abbrev Qmd:=(V 0x74f5cd14e603481002)
abbrev Qme:=(V 0x74f5d014d61b49c019)
abbrev Qmf:=(V 0x74f5d014e61b49c01a)
abbrev Qmg:=(V 0x3cc2520c06d81d3214296)
abbrev QeY:=(V 0x7cd88e79080f34740830a3894c758f489521102002083)
abbrev Qmh:=(V 0x7cd88e79080f35341431639558f495521102002083)
abbrev Qmi:=(V 0x4cd50e49031618a7a2004)
abbrev Qmj:=(V 0x5cd4df51f5474811500620960ca0042cf1e122118a44c35e3a23ca304)
abbrev Qmk:=(V 0x1502cf44c0962153920ca3c6)
abbrev QaS:zD:=⟨u_R,1899,11,u_F,QdF,Qaz,u_9,612767906,[(u_x,9),(QdG,9),(u_Y,10),(28998219483,10),(6657600,7)]⟩
abbrev Qfq:=zL QaS []
abbrev Qml:=zS Qfq 0 1
abbrev Qmm:=zG QaS 10 Qml
abbrev Qmn:=(V 203090940141543950)
abbrev Qmo:=(V 0x7cd89078e80f30f3a100208361a69b)
abbrev Qmp:=(V 23101807567369)
abbrev Qmq:=(V 22964368704033)
abbrev Qmr:=(V 0x78d89080f48758a50961969b)
abbrev Qms:=(V 0x78e89080f48858a50961a69b)
abbrev Qmt:=(V 0x7cd4c778e48800261a89058a)
abbrev Qag:zD:=⟨QdD,1971,10,4529882140,28185813890,Qe,u_6,2444450490465,[(u_x,9),(u_b,9),(99840,4),(u_l,4),(u_W,6),(469878528,6),(369190294,7)]⟩
abbrev Qde:=QS Qag [239,223,191,127,255]
abbrev Qmu:=zS Qde 0 1
abbrev Qmv:=zG Qag 9 Qmu
abbrev Qmw:=zS Qde 4 1
abbrev Qmx:=zG Qag 9 Qmw
abbrev Qmy:=(V 0x1d32962143cc85e2520c06d8)
abbrev Qmz:=(V 0x1482e045a08a22239c0c625e3d8)
abbrev QmA:=(V 0x4422c474034e1d064c414296712)
abbrev QmB:=(V 0xa051f3a221e0204813041a011a59941c298)
abbrev QmC:=(V 22552236302876)
abbrev QmD:=(V 22552336949790)
abbrev QmE:=(V 0x1482da4420ca25c3c4)
abbrev QmF:=(V 0x1482e04420c625e3c0)
abbrev QmG:=(V 0x1482e045a0c625e3d8)
abbrev Qey:zD:=⟨QdL,1267,9,4412408917,20669530498,Qg,u_u,160842844100706,[(QdM,7),(25081937943,8),(335545600,4),(5368709440,4),(335545620,5),(5368709445,5),(5452595520,5),(21474837780,5)]⟩
abbrev QmH:=zL Qey []
abbrev QmI:=(V 0x85079c81624e29619a21431b395)
abbrev QmJ:=(V 49550033486794)
abbrev QmK:=(V 206397920875234250)
abbrev Qez:zD:=⟨u_c,1687,9,704810008,268509858,Qg,u_u,160842844100961,[(u_J,8),(2600,4),(u_q,4),(u_K,4),(166440,5),(199728,5),(671091240,5),(805309488,5)]⟩
abbrev QmL:=zL Qez []
abbrev QmM:=(V 0x14944f2c375b04710a)
abbrev QmN:=(V 0x1502d144c0962173920c42503c0)
abbrev QmO:=(V 23101757284882)
abbrev QmP:=(V 23101841170967)
abbrev QmQ:=(V 0x14e2d144c0c224e3c0)
abbrev QmR:=(V 0x1502d144c0c42503c0)
abbrev QmS:=(V 544523272617281050)
abbrev QeA:zD:=⟨903303221,3417,9,625086485,278216736,Qg,u_u,156444814366882,[(u_r,7),(u_y,7),(u_d,4),(4526080,4),(u_Z,4),(u_o,5),(200753,5),(u_z,6)]⟩
abbrev QmT:=zL QeA []
abbrev QmU:=(V 0x1484602da74208a3a221c684423)
abbrev QmV:=(V 0x5e344b5210833895a0103408)
abbrev QmW:=(V 76762912687066)
abbrev QmX:=(V 0x8c71492ca74a84d0cf2506d188110f28f71081909121068f)
abbrev QmY:=(V 0x5d215445651e0a03a259811a41c)
abbrev QmZ:=(V 0x1544565230a03a259d11a41c)
abbrev Qna:=(V 0x5e215e46049c01831a58a106408)
abbrev Qnb:=(V 0x5e315e46049e30258b106408)
abbrev Qnc:=(V 0x5e31624604a200430258b10a408)
abbrev Qnd:=(V 0x8d789479281610274b70860668a)
abbrev Qne:=(V 23239364018716)
abbrev Qnf:=(V 23376802980380)
abbrev Qng:=(V 23582961422876)
abbrev Qnh:=(V 23376803004962)
abbrev QaT:zD:=⟨57811406197,3443,10,4919921749,52891484448,Qe,u_6,2652789938403,[(QdN,7),(56720621568,7),(903089525,9),(289669120,4),(340787200,4),(Qbw,4),(Qbx,4)]⟩
abbrev Qfr:=zL QaT []
abbrev Qni:=zS Qfr 0 1
abbrev Qnj:=zG QaT 9 Qni
abbrev Qnk:=(V 0x5d315445651f0a03a259911a41c)
abbrev Qnl:=(V 23308083499548)
abbrev Qnm:=(V 0x79289481660670868a)
abbrev Qnn:=(V 563940920792481986)
abbrev QV:zD:=⟨u_S,1523,10,4416603221,20671365506,Qd,u_u,169641118427363,[(QdN,7),(u_k,7),(289669120,4),(306708480,4),(340787200,4),(Qbx,4),(u_j,6),(u_U,4)]⟩
abbrev QbS:=QS QV [239,223,191,127,255]
abbrev Qno:=zS QbS 0 1
abbrev Qnp:=zG QV 9 Qno
abbrev Qnq:=zS QbS 1 1
abbrev Qnr:=zG QV 9 Qnq
abbrev Qns:=zS QbS 4 1
abbrev Qnt:=zG QV 9 Qns
abbrev Qnu:=(V 0x5d415545650e08f39059a11b41c)
abbrev Qnv:=(V 0x5d415445650e09639059a11d41c)
abbrev Qnw:=(V 0x89570910328f8d774b2d181668f083210)
abbrev Qnx:=(V 0x89470810229a8d774b816)
abbrev Qny:=(V 0x89570910329b8d774b81669b083209)
abbrev Qnz:=(V 0x5d315545650d08f39059911b41c)
abbrev QnA:=(V 0x5d315345650d09639059911d41c)
abbrev QnB:=(V 0x15709d00b2d621c18a)
abbrev QnC:=(V 0x15508f0db2d621025c)
abbrev QaU:zD:=⟨988524218,3735,10,709004312,279519906,Qd,u_3,40358258915,[(443129856,7),(852172800,7),(u_s,8),(954207800,8),(817892352,5),(409042944,5)]⟩
abbrev Qfs:=zL QaU []
abbrev QnD:=zS Qfs 0 1
abbrev QnE:=zG QaU 9 QnD
abbrev QnF:=(V 0x45b3614093c32dd1e329d24575a6607086c2)
abbrev QnG:=(V 0x45b3494212da1c82a024e65a723)
abbrev QnH:=(V 0x9950738120d01b48930318f11d58b405291)
abbrev QnI:=(V 0x9950d39f20101a49f32019911b58f421283)
abbrev QnJ:=(V 0x4592dd75a3411c564240128270e)
abbrev QnK:=(V 0x4592dd75b3411c564340529b709)
abbrev QnL:=(V 0x4592da75b1ce64f41f2a0721)
abbrev QnM:=(V 0x4592da3471c865a41f2a0723)
abbrev QnN:=(V 0x8f50d39021000348130418f11b59941c29a)
abbrev QnO:=(V 24270038761998)
abbrev QnP:=(V 0x1612cf4430e024e3c2)
abbrev QnQ:=(V 0x1612cf45b0e024e3da)
abbrev QnR:=(V 0x72164f68361b41f38130f8047a1)
abbrev QN:zD:=⟨u_b,1461,9,4529881116,QdO,QA,u_3,37104011617,[(u_L,8),(u_l,4),(Qby,5),(u_M,5),(436314138,6),(QdP,7)]⟩
abbrev Qbl:=QS QN [126,125,123,119,127]
abbrev QnS:=zS Qbl 0 1
abbrev QnT:=zG QN 8 QnS
abbrev QnU:=zS Qbl 2 1
abbrev QnV:=zG QN 8 QnU
abbrev QnW:=zS Qbl 3 1
abbrev QnX:=zG QN 8 QnW
abbrev QnY:=zS Qbl 4 1
abbrev QnZ:=zG QN 8 QnY
abbrev Qoa:=(V 0x15c0960ca2da21425429645d3973da41c)
abbrev Qob:=(V 0x15c2da4580962143920ca2543c6)
abbrev Qoc:=(V 0x15c2dd4580962173920c425c3c0)
abbrev Qod:=(V 0x71075168f60c515083209)
abbrev Qoe:=(V 0x15c0990dd11b2db20125c29d45d3873db41c)
abbrev Qof:=(V 23582877508112)
abbrev Qog:=(V 0x910cb11d2d120e24e29a45d3903da41c)
abbrev Qoh:=(V 0x2c244474008420e39068c0c42503ca6c6)
abbrev Qoi:=(V 0x2c444274021068c0c025c3cc6d8)
abbrev Qoj:=(V 198796103605584838)
abbrev Qok:=(V 198796103572054988)
abbrev Qol:=(V 199359053525484492)
abbrev Qom:=(V 199359054012072920)
abbrev Qon:=(V 0x70874b68a6065a05e352249e102)
abbrev Qoo:=(V 0x7e14d504964f00660c10a710)
abbrev Qop:=(V 0x7e34d704565160c710)
abbrev Qoq:=(V 0x7e34d70456517a149500360f710)
abbrev Qor:=(V 0x7e14d504964f7a349700b61110a710)
abbrev Qos:=(V 0x7e13550496438a341710b7057a331600a60b)
abbrev Qot:=(V 134228817753627)
abbrev Qou:=(V 0x7e34d704565160c6cf710)
abbrev Qov:=(V 0x7e38a17a104510300364b70960a)
abbrev Qow:=(V 0x7e37a104500365171060f)
abbrev Qox:=(V 0x7e17a304910a00b64f710611)
abbrev Qoy:=(Nat.lor (Nat.shiftLeft 34087042 64) 585610922974906400)
abbrev Qoz:=0x259659659628a38e38e38e1
abbrev Qc:zD:=⟨61218463353,3663,10,4365401,61214097952,Qd,Qoy,Qoz,[(61203521145,9),(u_a,7),(QdQ,7),(52626395185,7),(QdR,7),(QdS,7),(60144225848,7),(61218229881,8),(61218459705,8),(26843649600,5),(QdT,5),(52613550129,5),(60129545784,5),(60129771576,5),(60129775104,5)]⟩
abbrev QaV:=QS Qc [239,223,191,127,255]
abbrev QoA:=zS QaV 0 1
abbrev QoB:=zG Qc 9 QoA
abbrev QoC:=zS QaV 1 1
abbrev QoD:=zG Qc 9 QoC
abbrev QoE:=zS QaV 2 1
abbrev QoF:=zG Qc 9 QoE
abbrev QoG:=zS QaV 3 1
abbrev QoH:=zG Qc 9 QoG
abbrev QoI:=zS QaV 4 1
abbrev QY:=zG Qc 9 QoI
abbrev QoJ:=zS QY 2 1
abbrev QoK:=zG Qc 8 QoJ
abbrev QoL:=zS QY 5 1
abbrev QoM:=zG Qc 8 QoL
abbrev QoN:=zS QY 6 1
abbrev QoO:=zG Qc 8 QoN
abbrev QoP:=zS QY 17 1
abbrev QoQ:=zG Qc 8 QoP
abbrev QoR:=zS QY 18 1
abbrev QoS:=zG Qc 8 QoR
abbrev QoT:=zS QY 20 1
abbrev QoU:=zG Qc 8 QoT
abbrev QoV:=zS QY 21 1
abbrev QoW:=zG Qc 8 QoV
abbrev QoX:=zS QY 22 1
abbrev QoY:=zG Qc 8 QoX
abbrev QoZ:=zS QY 31 1
abbrev Qpa:=zG Qc 8 QoZ
abbrev Qpb:=zS QY 33 1
abbrev Qpc:=zG Qc 8 Qpb
abbrev Qpd:=zS QY 37 1
abbrev Qpe:=zG Qc 8 Qpd
abbrev Qpf:=zS QY 38 1
abbrev Qpg:=zG Qc 8 Qpf
abbrev Qph:=zS QY 39 1
abbrev Qpi:=zG Qc 8 Qph
abbrev Qpj:=zS QY 40 1
abbrev Qpk:=zG Qc 8 Qpj
abbrev Qpl:=zS QY 43 1
abbrev Qpm:=zG Qc 8 Qpl
abbrev Qpn:=(V 0x5ce1502cf0962150ca)
abbrev QeZ:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qul:Qgj.all (zF QaJ 8)=true:=by
 apply Qb [13,13]
 refine ⟨?_,?_,(show (List.drop 26 Qgj).all (zF QaJ 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qum:Qff.all (zF QaJ 9)=true:=by
 apply Qb [1]
 refine ⟨zJ QaJ 6 Qgi Qul,(show (List.drop 1 Qff).all (zF QaJ 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qun:Qgm.all (zF QL 11)=true:=by
 apply Qb [1,8]
 refine ⟨?_,?_,(show (List.drop 9 Qgm).all (zF QL 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quo:Qgp.all (zF QL 10)=true:=by
 apply Qb [5,6]
 refine ⟨?_,?_,(show (List.drop 11 Qgp).all (zF QL 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qup:Qfg.all (zF QL 11)=true:=by
 apply Qb [1,2,5,1,3]
 refine ⟨?_,?_,?_,zJ QL 8 Qgo Quo,?_,(show (List.drop 12 Qfg).all (zF QL 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quq:Qeo.all (zF QL 12)=true:=by
 apply Qb [1,1,1,1,1,1,9]
 refine ⟨?_,zJ QL 9 Qgl Qun,?_,?_,?_,zJ QL 9 Qgn Qup,?_,(show (List.drop 15 Qeo).all (zF QL 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qur:Qen.all (zF QL 13)=true:=by
 apply Qb [1]
 refine ⟨zJ QL 10 Qgk Quq,(show (List.drop 1 Qen).all (zF QL 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qus:zH QL []:=Qh QL [] Qen Qur
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qut:Qhy.all (zF QaK 10)=true:=by
 apply Qb [8,11]
 refine ⟨?_,?_,(show (List.drop 19 Qhy).all (zF QaK 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quu:Qfh.all (zF QaK 11)=true:=by
 apply Qb [4,1]
 refine ⟨?_,zJ QaK 8 Qhx Qut,(show (List.drop 5 Qfh).all (zF QaK 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quv:QhO.all (zF QT 11)=true:=by
 apply Qb [4,10]
 refine ⟨?_,?_,(show (List.drop 14 QhO).all (zF QT 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quw:QhQ.all (zF QT 11)=true:=by
 apply Qb [7,7]
 refine ⟨?_,?_,(show (List.drop 14 QhQ).all (zF QT 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qux:Qeq.all (zF QT 12)=true:=by
 apply Qb [1,3,1,1,1,1,3,5]
 refine ⟨zJ QT 9 QhN Quv,?_,?_,?_,?_,zJ QT 9 QhP Quw,?_,?_,(show (List.drop 16 Qeq).all (zF QT 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quy:Qep.all (zF QT 13)=true:=by
 apply Qb [1]
 refine ⟨zJ QT 10 QhM Qux,(show (List.drop 1 Qep).all (zF QT 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quz:zH QT []:=Qh QT [] Qep Quy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuA:Qiq.all (zF QaL 8)=true:=by
 apply Qb [25,1]
 refine ⟨?_,?_,(show (List.drop 26 Qiq).all (zF QaL 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuB:Qfi.all (zF QaL 9)=true:=by
 apply Qb [1]
 refine ⟨zJ QaL 6 Qip QuA,(show (List.drop 1 Qfi).all (zF QaL 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuC:Qis.all (zF QaM 10)=true:=by
 apply Qb [5,4,7]
 refine ⟨?_,?_,?_,(show (List.drop 16 Qis).all (zF QaM 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuD:Qfj.all (zF QaM 11)=true:=by
 apply Qb [1]
 refine ⟨zJ QaM 8 Qir QuC,(show (List.drop 1 Qfj).all (zF QaM 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuE:Qiw.all (zF QU 11)=true:=by
 apply Qb [8,3]
 refine ⟨?_,?_,(show (List.drop 11 Qiw).all (zF QU 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuF:Qiy.all (zF QU 11)=true:=by
 apply Qb [5,4]
 refine ⟨?_,?_,(show (List.drop 9 Qiy).all (zF QU 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuG:Qes.all (zF QU 12)=true:=by
 apply Qb [1,1,2,3,3]
 refine ⟨zJ QU 9 Qiv QuE,zJ QU 9 Qix QuF,?_,?_,?_,(show (List.drop 10 Qes).all (zF QU 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuH:Qer.all (zF QU 13)=true:=by
 apply Qb [1]
 refine ⟨zJ QU 10 Qiu QuG,(show (List.drop 1 Qer).all (zF QU 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuI:zH QU []:=Qh QU [] Qer QuH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuJ:QiM.all (zF Qas 10)=true:=by
 apply Qb [1,4,4,6,1]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 16 QiM).all (zF Qas 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuK:Qet.all (zF Qas 11)=true:=by
 apply Qb [1]
 refine ⟨zJ Qas 8 QiL QuJ,(show (List.drop 1 Qet).all (zF Qas 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuL:zH Qas []:=Qh Qas [] Qet QuK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuM:QiY.all (zF QaN 11)=true:=by
 apply Qb [2,5]
 refine ⟨?_,?_,(show (List.drop 7 QiY).all (zF QaN 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuN:Qfk.all (zF QaN 12)=true:=by
 apply Qb [1]
 refine ⟨zJ QaN 9 QiX QuM,(show (List.drop 1 Qfk).all (zF QaN 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuO:Qjp.all (zF QaO 11)=true:=by
 apply Qb [5,5]
 refine ⟨?_,?_,(show (List.drop 10 Qjp).all (zF QaO 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuP:Qfl.all (zF QaO 12)=true:=by
 apply Qb [1]
 refine ⟨zJ QaO 9 Qjo QuO,(show (List.drop 1 Qfl).all (zF QaO 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuQ:QjF.all (zF QaP 10)=true:=by
 apply Qb [9,9,8]
 refine ⟨?_,?_,?_,(show (List.drop 26 QjF).all (zF QaP 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuR:Qfm.all (zF QaP 11)=true:=by
 apply Qb [1]
 refine ⟨zJ QaP 8 QjE QuQ,(show (List.drop 1 Qfm).all (zF QaP 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuS:QjJ.all (zF Qat 10)=true:=by
 apply Qb [2,4,6,3,6,9,13]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,(show (List.drop 43 QjJ).all (zF Qat 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuT:Qeu.all (zF Qat 11)=true:=by
 apply Qb [1]
 refine ⟨zJ Qat 8 QjI QuS,(show (List.drop 1 Qeu).all (zF Qat 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuU:zH Qat []:=Qh Qat [] Qeu QuT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuV:QjR.all (zF Qaf 8)=true:=by
 apply Qb [24,1]
 refine ⟨?_,?_,(show (List.drop 25 QjR).all (zF Qaf 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuW:Qfn.all (zF Qaf 9)=true:=by
 apply Qb [6,5,1,5,10,10]
 refine ⟨?_,?_,zJ Qaf 6 QjQ QuV,?_,?_,?_,(show (List.drop 37 Qfn).all (zF Qaf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuX:Qev.all (zF Qaf 10)=true:=by
 apply Qb [1]
 refine ⟨zJ Qaf 7 QjP QuW,(show (List.drop 1 Qev).all (zF Qaf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuY:zH Qaf []:=Qh Qaf [] Qev QuX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuZ:Qkb.all (zF QaQ 8)=true:=by
 apply Qb [25,20]
 refine ⟨?_,?_,(show (List.drop 45 Qkb).all (zF QaQ 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qva:Qfo.all (zF QaQ 9)=true:=by
 apply Qb [2,1,1,1]
 refine ⟨?_,?_,?_,zJ QaQ 6 Qka QuZ,(show (List.drop 5 Qfo).all (zF QaQ 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvb:Qko.all (zF QM 9)=true:=by
 apply Qb [9,5,2,5,4]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 25 Qko).all (zF QM 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvc:Qkq.all (zF QM 9)=true:=by
 apply Qb [13,9]
 refine ⟨?_,?_,(show (List.drop 22 Qkq).all (zF QM 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvd:Qks.all (zF QM 9)=true:=by
 apply Qb [26,2]
 refine ⟨?_,?_,(show (List.drop 28 Qks).all (zF QM 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qve:Qdd.all (zF QM 10)=true:=by
 apply Qb [4,5,1,1,7,1,1,4,1,1,1,5,2,3]
 refine ⟨?_,?_,?_,?_,?_,zJ QM 7 Qkn Qvb,zJ QM 7 Qkp Qvc,?_,?_,?_,zJ QM 7 Qkr Qvd,?_,?_,?_,(show (List.drop 37 Qdd).all (zF QM 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvf:Qew.all (zF QM 11)=true:=by
 apply Qb [1]
 refine ⟨zJ QM 8 Qkm Qve,(show (List.drop 1 Qew).all (zF QM 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvg:zH QM []:=Qh QM [] Qew Qvf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvh:QkL.all (zF Qau 10)=true:=by
 apply Qb [3,2,2,3,3,5]
 refine ⟨?_,?_,?_,?_,?_,?_,(show (List.drop 18 QkL).all (zF Qau 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvi:Qex.all (zF Qau 11)=true:=by
 apply Qb [1]
 refine ⟨zJ Qau 8 QkK Qvh,(show (List.drop 1 Qex).all (zF Qau 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvj:zH Qau []:=Qh Qau [] Qex Qvi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvk:Qlb.all (zF QaR 10)=true:=by
 apply Qb [8,3]
 refine ⟨?_,?_,(show (List.drop 11 Qlb).all (zF QaR 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvl:Qfp.all (zF QaR 11)=true:=by
 apply Qb [1]
 refine ⟨zJ QaR 8 Qla Qvk,(show (List.drop 1 Qfp).all (zF QaR 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvm:Qmm.all (zF QaS 10)=true:=by
 apply Qb [8,10]
 refine ⟨?_,?_,(show (List.drop 18 Qmm).all (zF QaS 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvn:Qfq.all (zF QaS 11)=true:=by
 apply Qb [1]
 refine ⟨zJ QaS 8 Qml Qvm,(show (List.drop 1 Qfq).all (zF QaS 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvo:Qmv.all (zF Qag 9)=true:=by
 apply Qb [12,16]
 refine ⟨?_,?_,(show (List.drop 28 Qmv).all (zF Qag 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvp:Qmx.all (zF Qag 9)=true:=by
 apply Qb [15,27]
 refine ⟨?_,?_,(show (List.drop 42 Qmx).all (zF Qag 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvq:Qde.all (zF Qag 10)=true:=by
 apply Qb [1,1,1,1,1]
 refine ⟨zJ Qag 7 Qmu Qvo,?_,?_,?_,zJ Qag 7 Qmw Qvp,(show (List.drop 5 Qde).all (zF Qag 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvr:zH Qag []:=Qh Qag [] Qde Qvq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvs:QmH.all (zF Qey 9)=true:=by
 apply Qb [4,1]
 refine ⟨?_,?_,(show (List.drop 5 QmH).all (zF Qey 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvt:QmL.all (zF Qez 9)=true:=by
 apply Qb [4,1]
 refine ⟨?_,?_,(show (List.drop 5 QmL).all (zF Qez 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvu:QmT.all (zF QeA 9)=true:=by
 apply Qb [3,2]
 refine ⟨?_,?_,(show (List.drop 5 QmT).all (zF QeA 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvv:Qnj.all (zF QaT 9)=true:=by
 apply Qb [18,1]
 refine ⟨?_,?_,(show (List.drop 19 Qnj).all (zF QaT 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvw:Qfr.all (zF QaT 10)=true:=by
 apply Qb [1,2,1,1]
 refine ⟨zJ QaT 7 Qni Qvv,?_,?_,?_,(show (List.drop 5 Qfr).all (zF QaT 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvx:Qnp.all (zF QV 9)=true:=by
 apply Qb [13,12]
 refine ⟨?_,?_,(show (List.drop 25 Qnp).all (zF QV 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvy:Qnr.all (zF QV 9)=true:=by
 apply Qb [7,18]
 refine ⟨?_,?_,(show (List.drop 25 Qnr).all (zF QV 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvz:Qnt.all (zF QV 9)=true:=by
 apply Qb [18,13]
 refine ⟨?_,?_,(show (List.drop 31 Qnt).all (zF QV 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvA:QbS.all (zF QV 10)=true:=by
 apply Qb [1,1,2,1]
 refine ⟨zJ QV 7 Qno Qvx,zJ QV 7 Qnq Qvy,?_,zJ QV 7 Qns Qvz,(show (List.drop 5 QbS).all (zF QV 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvB:zH QV []:=Qh QV [] QbS QvA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvC:QnE.all (zF QaU 9)=true:=by
 apply Qb [7,11]
 refine ⟨?_,?_,(show (List.drop 18 QnE).all (zF QaU 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvD:Qfs.all (zF QaU 10)=true:=by
 apply Qb [1,4]
 refine ⟨zJ QaU 7 QnD QvC,?_,(show (List.drop 5 Qfs).all (zF QaU 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvE:QnT.all (zF QN 8)=true:=by
 apply Qb [14,11]
 refine ⟨?_,?_,(show (List.drop 25 QnT).all (zF QN 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvF:QnV.all (zF QN 8)=true:=by
 apply Qb [15,10]
 refine ⟨?_,?_,(show (List.drop 25 QnV).all (zF QN 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvG:QnX.all (zF QN 8)=true:=by
 apply Qb [15,18]
 refine ⟨?_,?_,(show (List.drop 33 QnX).all (zF QN 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvH:QnZ.all (zF QN 8)=true:=by
 apply Qb [16,12,14]
 refine ⟨?_,?_,?_,(show (List.drop 42 QnZ).all (zF QN 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvI:Qbl.all (zF QN 9)=true:=by
 apply Qb [1,1,1,1,1]
 refine ⟨zJ QN 6 QnS QvE,?_,zJ QN 6 QnU QvF,zJ QN 6 QnW QvG,zJ QN 6 QnY QvH,(show (List.drop 5 Qbl).all (zF QN 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvJ:zH QN []:=Qh QN [] Qbl QvI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvK:QoB.all (zF Qc 9)=true:=by
 apply Qb [4,5,6,7,7,12,1]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,(show (List.drop 42 QoB).all (zF Qc 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvL:QoD.all (zF Qc 9)=true:=by
 apply Qb [11,8,4,5,8]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 36 QoD).all (zF Qc 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvM:QoF.all (zF Qc 9)=true:=by
 apply Qb [23,11]
 refine ⟨?_,?_,(show (List.drop 34 QoF).all (zF Qc 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvN:QoH.all (zF Qc 9)=true:=by
 apply Qb [7,11,8,11]
 refine ⟨?_,?_,?_,?_,(show (List.drop 37 QoH).all (zF Qc 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvO:QoK.all (zF Qc 8)=true:=by
 apply Qb [17,11]
 refine ⟨?_,?_,(show (List.drop 28 QoK).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvP:QoM.all (zF Qc 8)=true:=by
 apply Qb [26,4]
 refine ⟨?_,?_,(show (List.drop 30 QoM).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvQ:QoO.all (zF Qc 8)=true:=by
 apply Qb [18,17]
 refine ⟨?_,?_,(show (List.drop 35 QoO).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvR:QoQ.all (zF Qc 8)=true:=by
 apply Qb [25,4]
 refine ⟨?_,?_,(show (List.drop 29 QoQ).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvS:QoS.all (zF Qc 8)=true:=by
 apply Qb [14,14,7]
 refine ⟨?_,?_,?_,(show (List.drop 35 QoS).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvT:QoU.all (zF Qc 8)=true:=by
 apply Qb [4,1,8,3,14]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 30 QoU).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvU:QoW.all (zF Qc 8)=true:=by
 apply Qb [9,8]
 refine ⟨?_,?_,(show (List.drop 17 QoW).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvV:QoY.all (zF Qc 8)=true:=by
 apply Qb [7,17]
 refine ⟨?_,?_,(show (List.drop 24 QoY).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvW:Qpa.all (zF Qc 8)=true:=by
 apply Qb [8,8,8]
 refine ⟨?_,?_,?_,(show (List.drop 24 Qpa).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvX:Qpc.all (zF Qc 8)=true:=by
 apply Qb [23,6]
 refine ⟨?_,?_,(show (List.drop 29 Qpc).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvY:Qpe.all (zF Qc 8)=true:=by
 apply Qb [10,18,16]
 refine ⟨?_,?_,?_,(show (List.drop 44 Qpe).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvZ:Qpg.all (zF Qc 8)=true:=by
 apply Qb [11,8]
 refine ⟨?_,?_,(show (List.drop 19 Qpg).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwa:Qpi.all (zF Qc 8)=true:=by
 apply Qb [18,15,11]
 refine ⟨?_,?_,?_,(show (List.drop 44 Qpi).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwb:Qpk.all (zF Qc 8)=true:=by
 apply Qb [18,14,6]
 refine ⟨?_,?_,?_,(show (List.drop 38 Qpk).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwc:Qpm.all (zF Qc 8)=true:=by
 apply Qb [10,7]
 refine ⟨?_,?_,(show (List.drop 17 Qpm).all (zF Qc 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwd:QY.all (zF Qc 9)=true:=by
 apply Qb [2,1,2,1,1,4,3,3,1,1,1,1,1,1,3,5,1,1,1,3,1,1,1,1,1,1,1,2,8,8]
 refine ⟨?_,zJ Qc 6 QoJ QvO,?_,zJ Qc 6 QoL QvP,zJ Qc 6 QoN QvQ,?_,?_,?_,zJ Qc 6 QoP QvR,zJ Qc 6 QoR QvS,?_,zJ Qc 6 QoT QvT,zJ Qc 6 QoV QvU,zJ Qc 6 QoX QvV,?_,?_,zJ Qc 6 QoZ QvW,?_,zJ Qc 6 Qpb QvX,?_,zJ Qc 6 Qpd QvY,zJ Qc 6 Qpf QvZ,zJ Qc 6 Qph Qwa,zJ Qc 6 Qpj Qwb,?_,?_,zJ Qc 6 Qpl Qwc,?_,?_,?_,(show (List.drop 62 QY).all (zF Qc 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwe:QaV.all (zF Qc 10)=true:=by
 apply Qb [1,1,1,1,1]
 refine ⟨zJ Qc 7 QoA QvK,zJ Qc 7 QoC QvL,zJ Qc 7 QoE QvM,zJ Qc 7 QoG QvN,zJ Qc 7 QoI Qwd,(show (List.drop 5 QaV).all (zF Qc 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwf:zH Qc []:=Qh Qc [] QaV Qwe
def Qi:=zB ⟨55848419328,1292,7,4299292672,51549126656,262143,0,0,[]⟩ a3
def j_1:=zP 1310 Qi
def j_2:=zB ⟨u_8,258,3,4294969344,34359738624,15,0,0,[]⟩ a3
def j_3:=zP 1306 j_2
def j_4:=zB ⟨QdU,1306,8,4903144448,51817480448,u_5,32,36,[(u_8,4)]⟩ (E j_3 a3)
def j_5:=zP 1310 j_4
def j_6:=zB ⟨QdV,274,4,4898949120,34359738624,255,0,0,[]⟩ a3
def j_7:=zP 1302 j_6
def j_8:=zM 39258832896 276 (V 2953742) j_6
def j_9:=zP 1302 j_8
def j_a:=zB ⟨56707206400,1302,8,4899081216,51808125184,u_5,2080,2275,[(QdV,5),(39258832896,5)]⟩ (E j_7 (E j_9 a3))
def j_b:=zP 1310 j_a
def j_c:=zP 1310 j_2
def j_d:=zB ⟨QcB,1310,10,4903275520,51817562368,Qab,QH,10098786,[(55848419328,8),(QdU,9),(56707206400,9),(u_8,4)]⟩ (E j_1 (E j_5 (E j_b (E j_c a3))))
def j_e:=zP 2015 j_d
def Qpo:=zR j_e
def QC:=zB ⟨u_N,1283,7,603982868,268435744,262143,0,0,[]⟩ a3
def j_g:=zP 1807 QC
def j_h:=zM 939527736 1539 (V 28370809353) QC
def j_i:=zP 1807 j_h
def j_j:=zB ⟨u_m,1097,6,557842449,277086240,u_4,0,0,[]⟩ a3
def j_k:=zP 1357 j_j
def j_l:=zB ⟨838864050,1155,6,570428432,268435618,u_4,0,0,[]⟩ a3
def j_m:=zM Qbz 1285 Quf j_l
def j_n:=zP 1357 j_m
def j_o:=zM QbA 1289 (V 26210811906) j_j
def j_p:=zP 1357 j_o
def j_q:=zB ⟨839065650,1157,5,570556432,268509218,u_4,0,0,[]⟩ a3
def j_r:=zM u_A 1292 Qug j_q
def j_s:=zP 1357 j_r
def j_t:=zB ⟨903303221,1357,9,625086485,278216736,Qg,QH,9316514,[(u_m,7),(Qbz,7),(QbA,7),(u_A,6)]⟩ (E j_k (E j_n (E j_p (E j_s a3))))
def j_u:=zM 1022607420 1805 Quh j_t
def j_v:=zP 1807 j_u
def j_w:=zM QbB 1162 (V 5755723859) j_l
def j_x:=zP 1678 j_w
def j_y:=zM 954207744 1546 Qui j_l
def j_z:=zP 1678 j_y
def j_A:=zB ⟨u_J,1670,7,704809984,268509824,QE,0,0,[]⟩ a3
def j_B:=zP 1678 j_A
def j_C:=zB ⟨988524160,1678,9,709004288,279519872,QA,Qk,137378,[(QbB,7),(954207744,7),(u_J,8)]⟩ (E j_x (E j_z (E j_B a3)))
def j_D:=zM 1022611200 1806 Quj j_C
def j_E:=zP 1807 j_D
def j_F:=zB ⟨Qcv,1807,11,742558748,280052512,Qe,QH,8788195,[(u_N,8),(939527736,8),(1022607420,10),(1022611200,10)]⟩ (E j_g (E j_i (E j_v (E j_E a3))))
def j_G:=zP 2031 j_F
def Qpq:=zR j_G
def j_H:=zM QcB 1334 Quk j_d
def j_I:=zP 2039 j_H
def Qpr:=zR j_I
def j_J:=zB ⟨u_K,1025,3,536870928,268435488,15,0,0,[]⟩ a3
def j_K:=zM u_d 257 (V 31431123202) j_J
def j_L:=zP 1291 j_K
def j_M:=zM u_q 1025 (V 7673616) j_J
def j_N:=zP 1291 j_M
def j_O:=zM u_Z 1032 Qsn j_J
def j_P:=zP 1291 j_O
def j_Q:=zB ⟨13847860,1291,8,4328468,9519392,u_5,Qk,149796,[(u_d,4),(u_q,4),(u_Z,4)]⟩ (E j_L (E j_N (E j_P a3)))
def j_R:=zM 56908533813 1377 Qso j_Q
def j_S:=zP 1891 j_R
def j_T:=zP 1571 j_h
def j_U:=zB ⟨QcC,1571,8,671091736,60397978144,u_5,32,32,[(939527736,8)]⟩ (E j_T a3)
def j_V:=zM u_a 1571 (V 31431132879) j_U
def j_W:=zP 1891 j_V
def j_X:=zM QcD 1825 Qsp j_Q
def j_Y:=zP 1891 j_X
def j_Z:=zB ⟨u_N,1283,6,603982868,268435744,262143,0,0,[]⟩ a3
def Qwg:=zM u_B 1539 Qsq j_Z
def Qwh:=zP 1859 Qwg
def Qps:=zM u_e 771 Qsr j_l
def Qwi:=zP 1859 Qps
def Qpt:=zM u_f 1283 Qss j_j
def Qwj:=zP 1859 Qpt
def Qwk:=zB ⟨253821,1859,9,171101,82720,QbC,Qk,u_g,[(u_B,7),(u_e,7),(u_f,7)]⟩ (E Qwh (E Qwi (E Qwj a3)))
def Qwl:=zP 1891 Qwk
def Qwm:=zM u_h 867 Qst j_t
def Qwn:=zP 1891 Qwm
def Qwo:=zP 1891 Qps
def Qwp:=zB ⟨65498505085,1891,11,4295138397,61203366688,Qe,u_3,39217146018,[(56908533813,9),(u_a,9),(QcD,9),(253821,10),(u_h,10),(u_e,7)]⟩ (E j_S (E j_W (E j_Y (E Qwl (E Qwn (E Qwo a3))))))
def Qwq:=zP 2043 Qwp
def Qpu:=zR Qwq
def Qwr:=zM u_e 773 Qsu j_j
def Qws:=zP 1813 Qwr
def Qwt:=zM u_B 1541 Qsv QC
def Qwu:=zP 1813 Qwt
def Qwv:=zM u_N 1297 Qsw QC
def Qww:=zP 1813 Qwv
def Qpv:=zB ⟨1006882620,1813,10,738364444,268518176,QD,Qk,141475,[(u_e,7),(u_B,8),(u_N,8)]⟩ (E Qws (E Qwu (E Qww a3)))
def Qwx:=zP 2045 Qpv
def Qpw:=zR Qwx
def Qah:=zB ⟨u_e,774,7,165900,17184,u_4,0,0,[]⟩ a3
def Qwy:=zP 1838 Qah
def Qwz:=zM u_f 1286 Qsx Qah
def QwA:=zP 1838 Qwz
def Qpx:=zM 15974460 1804 Qsy j_a
def QwB:=zP 1838 Qpx
def QwC:=zM 64424513340 1826 Qsz j_a
def QwD:=zP 1838 QwC
def Qpy:=zM 2600 514 (V 37673251337) j_2
def QwE:=zP 1838 Qpy
def QwF:=zB ⟨64440487740,1838,11,4299328540,60141159200,Qe,u_9,663365859,[(u_e,8),(u_f,8),(15974460,9),(64424513340,9),(2600,4)]⟩ (E Qwy (E QwA (E QwB (E QwD (E QwE a3)))))
def QwG:=zP 2046 QwF
def Qpz:=zR QwG
abbrev Qai:List Nat:=[63,4032,258048,16515072,QcE,QcF,QdW,QdX,QcG,QdY,QcH]
def QO:=zB ⟨603982116,259,4,603981828,288,255,0,0,[]⟩ a3
def QwH:=zM 104000 1540 QsA QO
def QwI:=zP 1684 QwH
def QwJ:=zM 318768320 1168 QsB QO
def QwK:=zP 1684 QwJ
def QwL:=zM 419432000 1552 QsC QO
def QwM:=zP 1684 QwL
def Qdh:=zB ⟨453097152,1684,8,184587328,268509824,QE,Qk,145635,[(104000,5),(318768320,5),(419432000,5)]⟩ (E QwI (E QwK (E QwM a3)))
def QwN:=zP 1685 Qdh
def QbT:=zB ⟨453097179,1685,9,184587353,268509826,QD,32,32,[(453097152,9)]⟩ (E QwN a3)
def Qak:=zB ⟨u_y,1289,7,4325396,9519136,u_4,0,0,[]⟩ a3
def Qbm:=zB ⟨u_a,1543,8,166936,60129608224,u_5,0,0,[]⟩ a3
def QwO:=zP 1671 Qbm
def Qft:=zB ⟨62277267130,1671,9,166936,62277100194,QD,32,32,[(u_a,9)]⟩ (E QwO a3)
abbrev QwP:List (QI (Qf 6) Qai):=[Qa 2542620641637 2473901164613 h9 Qai (V 534083678579458694) QC,Qa 2611340118438 137438955524 h9 Qai (V 0x8e98a68255c558250144b408387) Qi,Qa 3573426634752 274882232320 h9 Qai (V 38277908518) Qi,Qa 3574285205556 3299138863124 h9 Qai (V 0x7697266a81022e92a8226) QC,Qa 3642146377781 3642136596501 h9 Qai (V 0x1a93260246281d73540526562453c20e46c429140e12670e) QbT,Qa 3573413006592 1374389668864 h9 Qai (V 0x1690a60e82d120e2503ca) Qah,Qa 3573426421812 2199027449876 h9 Qai (V 18945303592) Qak,Qa 3070901619456 554050783232 h9 Qai (V 0x8e98a68275e95a752144b408389) Qi,Qa 3573412793652 2473901165588 h9 Qai (V 31833884326) QC,Qa QdZ 166936 h9 Qai (V 156783042001064) Qft,Qa 3629247578112 1103806726144 h9 Qai (V 0x8e98a68285e95a852640e) Qi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QwQ:N a9 (B 2047) 14 (B 2047):=QJ 2047 6 Qai (Ql Qai) QwP (by decide +kernel) (by decide +kernel)
def QaX:=zB ⟨Qcy,774,6,4295133184,42949690112,u_4,0,0,[]⟩ a3
def QpA:=zM u_j 330 QsD QaX
def QwR:=zP 846 QpA
def QwS:=zM QbD 332 Qge Qi
def QwT:=zP 846 QwS
def QwU:=zM u_n 774 QsE Qi
def QwV:=zP 846 QwU
def QpB:=zB ⟨u_X,846,10,4299199552,Qea,QD,Qk,141475,[(u_j,7),(QbD,8),(u_n,8)]⟩ (E QwR (E QwT (E QwV a3)))
def QwW:=zP 3039 QpB
def QpC:=zR QwW
def QwX:=zM 374865942 393 QsF Qah
def QwY:=zP 2443 QwX
def QwZ:=zM 838864050 2179 QsG Qah
def Qxa:=zP 2443 QwZ
def Qxb:=zM QbB 2186 QsH Qah
def Qxc:=zP 2443 Qxb
def Qxd:=zM QbA 2313 QsI Qah
def Qxe:=zP 2443 Qxd
def Qxf:=zB ⟨920128950,2443,10,641731604,278397346,QA,QH,9054370,[(374865942,8),(838864050,8),(QbB,8),(QbA,8)]⟩ (E QwY (E Qxa (E Qxc (E Qxe a3))))
def Qxg:=zP 3055 Qxf
def QpD:=zR Qxg
def Qxh:=zM 2600 513 (V 31330439427) j_J
def Qxi:=zP 817 Qxh
def QpE:=zM u_8 288 QsJ j_J
def Qxj:=zP 817 QpE
def Qfu:=zB ⟨QbE,817,8,5033166860,QcI,QE,2080,2340,[(2600,4),(u_8,4)]⟩ (E Qxi (E Qxj a3))
def Qxk:=zM QbF 341 QsK Qfu
def Qxl:=zP 2389 Qxk
def Qxm:=zM u_A 2324 QsL Qak
def Qxn:=zP 2389 Qxm
def Qxo:=zM u_r 2117 QsM j_j
def Qxp:=zP 2389 Qxo
def Qxq:=zM u_m 2129 (V 31513920645) j_j
def Qxr:=zP 2389 Qxq
def QpF:=zB ⟨903303221,2389,10,625086485,278216736,Qg,QH,9320609,[(QbF,9),(u_A,8),(u_r,7),(u_m,7)]⟩ (E Qxl (E Qxn (E Qxp (E Qxr a3))))
def Qxs:=zP 3063 QpF
def QpG:=zR Qxs
def Qxt:=zM QbD 360 QsN Qi
def Qxu:=zP 874 Qxt
def Qxv:=zM u_n 802 QsO Qi
def Qxw:=zP 874 Qxv
def Qxx:=zP 902 Qpy
def Qfv:=zM u_d 260 QsP j_2
def Qxy:=zP 902 Qfv
def QpH:=zB ⟨191406,902,8,165900,25506,QE,2080,2340,[(2600,4),(u_d,4)]⟩ (E Qxx (E Qxy a3))
def Qxz:=zM 7722816 842 QsQ QpH
def QxA:=zP 874 Qxz
def QxB:=zM QdQ 618 QsR QpH
def QxC:=zP 874 QxB
def QxD:=zB ⟨u_X,874,10,4299199552,Qea,QD,QH,8788130,[(QbD,8),(u_n,8),(7722816,9),(QdQ,9)]⟩ (E Qxu (E Qxw (E QxA (E QxC a3))))
def QxE:=zP 3067 QxD
def QpI:=zR QxE
def QxF:=zM u_B 2565 QsS QC
def QxG:=zP 2837 QxF
def QxH:=zM u_N 2321 QsT QC
def QxI:=zP 2837 QxH
def QxJ:=zM 469878556 789 QsU Qfu
def QxK:=zP 2837 QxJ
def QxL:=zM 1006882560 2836 QsV Qfu
def QxM:=zP 2837 QxL
def QxN:=zB ⟨1006882620,2837,10,738364444,268518176,QD,QH,8788130,[(u_B,8),(u_N,8),(469878556,9),(1006882560,9)]⟩ (E QxG (E QxI (E QxK (E QxM a3))))
def QxO:=zP 3069 QxN
def QpJ:=zR QxO
def QxP:=zM 1006882620 2838 QsW Qpv
def QxQ:=zP 3070 QxP
def QpK:=zR QxQ
def QQ:=zB ⟨u_y,1293,6,4325396,9519136,u_4,0,0,[]⟩ a3
def QxR:=zM 13958697792 838 QsX QQ
def QxS:=zP 1862 QxR
def Qfw:=zM u_V 1350 QsY QQ
def QxT:=zP 1862 Qfw
def Qj:=zB ⟨2340,259,3,2052,288,15,0,0,[]⟩ a3
def QxU:=zM 5368709440 322 (V 5875040390) Qj
def QxV:=zP 1862 QxU
def QeB:=zM QcJ 324 QsZ Qj
def QxW:=zP 1862 QeB
def QxX:=zM u_l 772 Qta Qj
def QxY:=zP 1862 QxX
def QxZ:=zM 21474837760 1282 (V 5942149258) Qj
def Qya:=zP 1862 QxZ
def QeC:=zB ⟨Qeb,1862,8,4295005248,26843628288,QE,u_3,39268272225,[(13958697792,7),(u_V,7),(5368709440,4),(QcJ,4),(u_l,4),(21474837760,4)]⟩ (E QxS (E QxT (E QxV (E QxW (E QxY (E Qya a3))))))
def Qyb:=zM 55848419380 1325 Qtb QeC
def Qyc:=zP 1327 Qyb
def Qad:=zB ⟨u_e,775,6,165900,17184,u_4,0,0,[]⟩ a3
def Qfx:=zM u_f 1287 Qtc Qad
def Qyd:=zP 1327 Qfx
def QpL:=zM u_8 290 (V 1454240) Qj
def Qye:=zP 1327 QpL
def Qyf:=zB ⟨55848422708,1327,9,4299295764,51549126944,Qab,Qk,153760,[(55848419380,9),(u_f,7),(u_8,4)]⟩ (E Qyc (E Qyd (E Qye a3)))
def Qyg:=zM QcB 2366 Qtd Qyf
def Qyh:=zP 2879 Qyg
def Qyi:=zP 1303 Qfx
def Qyj:=zM Qbz 1301 Qte Qad
def Qyk:=zP 1303 Qyj
def Qyl:=zP 1303 Qj
def Qym:=zM u_d 261 (V 2953742) Qj
def Qyn:=zP 1303 Qym
def Qfy:=zM u_q 1029 (V 12096913936) Qj
def Qyo:=zP 1303 Qfy
def Qfz:=zM u_K 1041 (V 12298240540) Qj
def Qyp:=zP 1303 Qfz
def QfA:=zB ⟨872631604,1303,8,604113940,268517664,QE,u_3,39268272225,[(u_f,7),(Qbz,7),(2340,4),(u_d,4),(u_q,4),(u_K,4)]⟩ (E Qyi (E Qyk (E Qyl (E Qyn (E Qyo (E Qyp a3))))))
def Qyq:=zP 1311 QfA
def Qyr:=zP 1311 QQ
def Qys:=zM Qbw 1048 Qtf Qj
def Qyt:=zP 1311 Qys
def Qyu:=zB ⟨886263092,1311,9,608308244,277954848,Qab,Qk,153760,[(872631604,9),(u_y,7),(Qbw,4)]⟩ (E Qyq (E Qyr (E Qyt a3)))
def Qyv:=zM 886263092 2335 Qtg Qyu
def Qyw:=zP 2879 Qyv
def Qyx:=zM 22906490880 380 Qth QeC
def Qyy:=zP 381 Qyx
def QP:=zB ⟨166440,519,4,165896,544,255,0,0,[]⟩ a3
def Qyz:=zM QdV 306 Qti QP
def QyA:=zP 819 Qyz
def QeD:=zM 2600 515 (V 537097) Qj
def QyB:=zP 819 QeD
def QeE:=zB ⟨QbE,819,7,5033166860,QcI,QE,2080,2274,[(QdV,5),(2600,4)]⟩ (E QyA (E QyB a3))
def QyC:=zM QbF 349 Qtj QeE
def QyD:=zP 381 QyC
def QyE:=zM Qec 377 Qtk QeE
def QyF:=zP 381 QyE
def QyG:=zM 4526097 77 Qtl QP
def QyH:=zP 381 QyG
def QyI:=zM 21480079380 297 Qtm QP
def QyJ:=zP 381 QyI
def QpM:=zB ⟨22906490901,381,9,4383051797,18523439104,Qab,u_9,613554272,[(22906490880,9),(QbF,8),(Qec,8),(4526097,5),(21480079380,5)]⟩ (E Qyy (E QyD (E QyF (E QyH (E QyJ a3)))))
def QyK:=zM 30534649628 823 Qtn QpM
def QyL:=zP 2879 QyK
def QyM:=zM Qdz 829 Qto QpM
def QyN:=zP 2879 QyM
def QyO:=zM u_s 2575 Qtp QfA
def QyP:=zP 2607 QyO
def Qdi:=zB ⟨u_P,783,7,165900,11551520,QE,0,0,[]⟩ a3
def QyQ:=zM QdR 2605 Qtq Qdi
def QyR:=zP 2607 QyQ
def QyS:=zM QdS 2606 Qtr Qdi
def QyT:=zP 2607 QyS
def QpN:=zB ⟨60144455224,2607,9,4361240,60140093984,Qab,Qk,137312,[(u_s,9),(QdR,8),(QdS,8)]⟩ (E QyP (E QyR (E QyT a3)))
def QyU:=zP 2879 QpN
def QyV:=zM 61083749944 2619 (V 17653675101) QpN
def QyW:=zP 2879 QyV
def QyX:=zB ⟨65447120700,2879,12,5037526044,60409594656,Qts,u_3,37086701730,[(QcB,10),(886263092,10),(30534649628,10),(Qdz,10),(60144455224,10),(61083749944,10)]⟩ (E Qyh (E Qyw (E QyL (E QyN (E QyU (E QyW a3))))))
def QyY:=zP 3071 QyX
def QpO:=zR QyY
def QyZ:=zM u_n 1286 Qtt Qi
def Qza:=zP 3335 QyZ
def QpP:=zM u_C 2311 Qtu j_4
def Qzb:=zP 3335 QpP
def Qzc:=zM u_a 3079 Qtv Qbm
def Qzd:=zP 3335 Qzc
def Qze:=zB ⟨QdA,3335,10,4295134236,60129624864,QA,Qk,137314,[(u_n,8),(u_C,9),(u_a,9)]⟩ (E Qza (E Qzb (E Qzd a3)))
def Qzf:=zP 3551 Qze
def QpQ:=zR Qzf
def Qzg:=zM 939527736 3075 Qtw QC
def Qzh:=zP 3203 Qzg
def QpR:=zM 436209306 1155 Qtx j_l
def Qzi:=zP 3203 QpR
def QfB:=zM 402654720 1026 (V 31592845578) j_J
def Qzj:=zP 3203 QfB
def QfC:=zM 436207642 1153 Qty QO
def Qzk:=zP 3203 QfC
def Qzl:=zM 671091240 2051 Qtz QO
def Qzm:=zP 3203 Qzl
def Qzn:=zM 939524152 3073 QtA QO
def Qzo:=zP 3203 Qzn
def QeF:=zB ⟨u_p,3203,9,704646168,268436130,QE,u_3,39268276385,[(939527736,8),(436209306,7),(402654720,4),(436207642,5),(671091240,5),(939524152,5)]⟩ (E Qzh (E Qzi (E Qzj (E Qzk (E Qzm (E Qzo a3))))))
def Qzp:=zP 3567 QeF
def QpS:=zR Qzp
def Qzq:=zM 30072225792 1316 QtB Qi
def Qzr:=zP 3430 Qzq
def Qzs:=zB ⟨65514495808,3430,10,4299332672,61215163136,Qq,32,34,[(30072225792,8)]⟩ (E Qzr a3)
def Qzt:=zP 3447 Qzs
def QpT:=zM u_E 1300 QtC QaX
def Qzu:=zP 3447 QpT
def Qao:=zB ⟨QcK,771,6,4294969356,QcI,u_4,0,0,[]⟩ a3
def Qzv:=zM 30541873152 1328 QtD Qao
def Qzw:=zP 3447 Qzv
def Qzx:=zB ⟨55848419328,1292,6,4299292672,51549126656,262143,0,0,[]⟩ a3
def Qzy:=zM QbD 332 Qge Qzx
def Qzz:=zP 335 Qzy
def QzA:=zM u_V 326 QtE Qao
def QzB:=zP 335 QzA
def QzC:=zP 335 QpA
def QzD:=zB ⟨22554170709,335,9,QbG,18255003904,Qab,Qk,u_g,[(QbD,7),(u_V,7),(u_j,7)]⟩ (E Qzz (E QzB (E QzC a3)))
def QzE:=zM Qdz 1333 QtF QzD
def QzF:=zP 3447 QzE
def QzG:=zP 3351 QpT
def Qdj:=zB ⟨QcL,1299,7,4898950164,51808043296,QE,0,0,[]⟩ a3
def QzH:=zM u_s 3079 QtG Qdj
def QzI:=zP 3351 QzH
def QzJ:=zM 954207800 3091 QtH Qdj
def QzK:=zP 3351 QzJ
def QzL:=zB ⟨Qcv,3351,10,742558748,280052512,Qe,Qk,141475,[(u_E,7),(u_s,8),(954207800,8)]⟩ (E QzG (E QzI (E QzK a3)))
def QzM:=zP 3447 QzL
def QzN:=zB ⟨Qcx,323,5,4294969413,35433480480,u_4,0,0,[]⟩ a3
def QzO:=zM 425985600 1106 QtI QzN
def QzP:=zP 3447 QzO
def QzQ:=zM 6389784 1029 QtJ j_6
def QzR:=zP 3447 QzQ
def QzS:=zM 408944664 1041 QtK j_6
def QzT:=zP 3447 QzS
def QzU:=zB ⟨Qed,1363,8,4915727445,52881785120,QD,0,0,[]⟩ a3
def QzV:=zM 971247225 3155 QtL QzU
def QzW:=zP 3447 QzV
def QfD:=zB ⟨QcM,1171,7,570428432,53955526818,QE,0,0,[]⟩ a3
def QzX:=zM u_P 2311 QtM QfD
def QzY:=zP 2343 QzX
def QzZ:=zM 47256354860 2341 QtN QfD
def QAa:=zP 2343 QzZ
def QpU:=zB QaJ (E QzY (E QAa a3)) Qum
def QAb:=zP 2407 QpU
def QAc:=zB ⟨48330365805,2407,10,QcN,44035228448,Qe,32,32,[(47256357676,10)]⟩ (E QAb a3)
def QAd:=zP 2423 QAc
def QAe:=zB ⟨49085340525,2423,11,5050112077,44035228448,Qbc,32,32,[(48330365805,11)]⟩ (E QAd a3)
def QAf:=zP 3447 QAe
def QAg:=zB QL (E Qzt (E Qzu (E Qzw (E QzF (E QzM (E QzP (E QzR (E QzT (E QzW (E QAf a3)))))))))) Qus
def QAh:=zP 3575 QAg
def QpV:=zR QAh
def QAi:=zM u_B 3075 QtQ QC
def QAj:=zP 3363 QAi
def Qam:=zB ⟨QcO,1314,6,4898950144,51808043264,u_4,0,0,[]⟩ a3
def QAk:=zP 1322 Qam
def QAl:=zM Qbw 1032 (V 1405206) j_J
def QAm:=zP 1322 QAl
def QpW:=zB ⟨QdU,1322,8,4903144448,51817480448,u_5,2080,2337,[(QcO,7),(Qbw,4)]⟩ (E QAk (E QAm a3))
def QpX:=zM u_C 2339 QtR QpW
def QAn:=zP 3363 QpX
def QAo:=zM 14909496 3081 QtS j_l
def QAp:=zP 3337 QAo
def QAq:=zM 6389760 1032 Qgq j_J
def QAr:=zP 3337 QAq
def QAs:=zM 180268 2305 Qgr QO
def QAt:=zP 3337 QAs
def QeG:=zB ⟨15974460,3337,8,4358172,11616288,u_5,Qk,145697,[(14909496,7),(6389760,4),(180268,5)]⟩ (E QAp (E QAr (E QAt a3)))
def QpY:=zM QcD 3361 Qgs QeG
def QAu:=zP 3363 QpY
def QAv:=zM u_e 2307 Qgt Qam
def QAw:=zP 3363 QAv
def QpZ:=zM 99840 1026 Qgu j_J
def QAx:=zP 3363 QpZ
def QAy:=zM u_l 288 Qgv j_J
def QAz:=zP 3363 QAy
def QAA:=zB ⟨QdA,3363,10,4295134236,60129624864,QA,u_3,41449035874,[(u_B,8),(u_C,9),(QcD,9),(u_e,7),(99840,4),(u_l,4)]⟩ (E QAj (E QAn (E QAu (E QAw (E QAx (E QAz a3))))))
def QAB:=zP 3579 QAA
def Qqa:=zR QAB
def QAC:=zM u_n 1316 Qgw Qi
def QAD:=zP 3509 QAC
def QAE:=zM u_C 2341 Qgx j_4
def QAF:=zP 3509 QAE
def QAG:=zM 436315802 1173 Qgy j_a
def QAH:=zP 3509 QAG
def QAI:=zM 469878528 1300 Qgz QaX
def QAJ:=zP 3509 QAI
def QAK:=zM 30534534912 1328 QgA Qao
def QAL:=zP 3509 QAK
def QAM:=zM 2600 2049 QgB j_2
def QAN:=zP 3509 QAM
def QAO:=zB ⟨67612438462,3509,12,5066886172,62545552290,Qan,u_3,43580274916,[(u_n,8),(u_C,9),(436315802,9),(469878528,7),(30534534912,7),(2600,4)]⟩ (E QAD (E QAF (E QAH (E QAJ (E QAL (E QAN a3))))))
def QAP:=zP 3581 QAO
def Qqb:=zR QAP
def QAQ:=zM 249660 3334 QgC QeF
def QAR:=zP 3582 QAQ
def Qqc:=zR QAR
abbrev QZ:List Nat:=[63,4032,258048,16515072,QcE,QcF,QdW,QdX,QcG,QcH,u_6]
def Qqd:=zB ⟨889195893,3331,7,620760149,268435744,134217727,0,0,[]⟩ a3
def Qqe:=zM 237177 3587 QgD Qqd
def QAS:=zP 3843 Qqe
def Qqf:=zB ⟨40349206885,355,7,4915726405,35433480480,QbH,0,0,[]⟩ a3
def QfE:=zM 220533 3331 QgE Qqf
def QAT:=zP 3843 QfE
def Qqg:=zM 104000 1538 QgF QO
def QAU:=zP 3843 Qqg
def Qqh:=zM u_o 2305 QgG QO
def QAV:=zP 3843 Qqh
def QfF:=zB ⟨253821,3843,9,171101,82720,QbC,QH,9586785,[(237177,8),(220533,8),(104000,5),(u_o,5)]⟩ (E QAS (E QAT (E QAU (E QAV a3))))
def QAW:=zM 989859579 3729 QgH QfF
def QAX:=zP 3761 QAW
def QAY:=zB ⟨64340627195,3761,10,721423449,63619203746,Qd,32,32,[(989859579,10)]⟩ (E QAX a3)
def QAZ:=zM Qee 2339 QgI j_4
def QBa:=zP 2403 QAZ
def QBb:=zB ⟨Qcw,2403,9,4295105621,52613431584,Qg,32,32,[(Qee,9)]⟩ (E QBa a3)
def Qqi:=zM u_G 1290 QgJ Qao
def QBc:=zP 1355 Qqi
def QBd:=zP 1355 j_2
def Qav:=zB ⟨Qef,1353,6,4299161621,52623048736,QE,0,0,[]⟩ a3
def QBe:=zP 1355 Qav
def Qdk:=zB ⟨QcP,1355,9,4299164757,52623048992,QA,Qk,141666,[(u_G,7),(u_8,4),(Qef,7)]⟩ (E QBc (E QBd (E QBe a3)))
def QBf:=zP 1483 Qdk
def QBg:=zB ⟨59070221815,1483,10,4299164757,54771057058,Qq,32,32,[(QcP,10)]⟩ (E QBf a3)
def QBh:=zM 922750455 3473 QgK QfF
def QBi:=zP 3477 QBh
def Qqj:=zB ⟨922975735,3477,10,654449749,268525986,Qq,32,32,[(922750455,10)]⟩ (E QBi a3)
def QbU:=zB ⟨704817834,647,7,704808968,8866,QE,0,0,[]⟩ a3
def Qqk:=zM u_L 1413 QgL QbU
def QBj:=zP 1445 Qqk
def QBk:=zM Qeg 421 QgM QbU
def QBl:=zP 1445 QBk
def QBm:=zP 1445 QfC
def Qql:=zM u_M 292 QgN QO
def QBn:=zP 1445 Qql
def QBo:=zB ⟨u_b,1445,9,4529881116,QdO,QA,QH,9586785,[(u_L,8),(Qeg,8),(436207642,5),(u_M,5)]⟩ (E QBj (E QBl (E QBm (E QBn a3))))
def QBp:=zP 3493 QBo
def Qqm:=zB ⟨67612434494,3493,10,5066883100,62545551394,Qd,32,32,[(u_b,10)]⟩ (E QBp a3)
abbrev QBq:List (QI (Qf 6) QZ):=[Qa 977105117184 141733953536 h9 QZ (V 0x8e78a68255e15a551f44f40e38d) Qi,Qa 1717987022400 1649267479616 h9 QZ (V 0x7677246a814910608a2cf28c210) QC,Qa 1924145465088 274877940736 h9 QZ (V 0x8e78a88265c958a50844f) Qi,Qa 3848290700856 2748779072536 h9 QZ (V 0x7677286a914910a08b2c3209) QC,Qa 1924615225344 1374590894080 h9 QZ (V 0x1670a80e62cf21024e45b39c3da) Qah,Qa 3848305380864 549760011264 h9 QZ (V 0x4673a94285d551514908b10a) Qak,Qa 1954210234368 1103806627840 h9 QZ (V 0x8e78a68285e15a852644f40e) Qi,Qa 3848290930176 1649267608576 h9 QZ (V 0x7677296a814910b08a2cf291210) QC,Qa QdZ 166936 h9 QZ (V 0x8e71492cf4437e50471cd8680ca2503c48a9) Qft,Qa 3985745096378 3848295058456 h9 QZ (V 0x1a71d52c328f7a57d38558c188d0290571116286566cf751710) QAY,Qa 3917025349689 2267747094553 h9 QZ (V 0x42789528f1033a88162270834698d72e93247921a4) QBb,Qa 4054464597755 2199027453017 h9 QZ (V 0x8e77e57a48a88295d551514904700610a08b2c3209) QBg,Qa 4123184582460 4123172965404 h9 QZ (V (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a71d520928f2c33263543894 64) 667694005314683664) 64) 3902480568284124995)) Qqj,Qa 4260624064574 3985734008860 h9 QZ (V 0x6e77266657696a88558947d38d781640e102) Qqm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QBr:N a9 (B 3583) 14 (B 3583):=QJ 3583 6 QZ (Ql QZ) QBq (by decide +kernel) (by decide +kernel)
def QBs:=zM u_h 2631 QgO QpF
def QBt:=zP 3807 QBs
def Qqn:=zR QBt
def QBu:=zM 905973174 3203 (V 29429629122) QeF
def QBv:=zP 3823 QBu
def Qqo:=zR QBv
def QBw:=zM 56720834612 3125 QgP j_d
def QBx:=zP 3831 QBw
def Qqp:=zR QBx
def QBy:=zM u_X 1642 QgQ QpB
def QBz:=zP 3835 QBy
def Qqq:=zR QBz
def QBA:=zM u_n 1572 QgR Qi
def QBB:=zP 3685 QBA
def QBC:=zP 1308 Qfv
def QBD:=zM u_K 1040 QgS j_2
def QBE:=zP 1308 QBD
def QBF:=zB ⟨886259764,1308,8,608305172,277954592,u_5,2080,2340,[(u_d,4),(u_K,4)]⟩ (E QBC (E QBE a3))
def QBG:=zM Qee 3109 QgT QBF
def QBH:=zP 3685 QBG
def Qqr:=zM 2340 258 (V 9197570) j_2
def QBI:=zP 1294 Qqr
def QBJ:=zP 1294 Qfv
def QBK:=zM u_q 1028 QgU j_2
def QBL:=zP 1294 QBK
def QBM:=zB ⟨13847860,1294,8,4328468,9519392,u_5,Qk,149796,[(2340,4),(u_d,4),(u_q,4)]⟩ (E QBI (E QBJ (E QBL a3)))
def QBN:=zM 48318385005 2657 QgV QBM
def QBO:=zP 3685 QBN
def QBP:=zB ⟨65498505085,3685,11,4295138397,61203366688,Qe,Qk,141475,[(u_n,8),(Qee,9),(48318385005,9)]⟩ (E QBB (E QBH (E QBO a3)))
def QBQ:=zP 3837 QBP
def Qqs:=zR QBQ
def QBR:=zM QcL 3122 QgW QeF
def QBS:=zP 3838 QBR
def Qqt:=zR QBS
def QBT:=zP 1358 Qfw
def QeH:=zM u_j 1354 QgX QQ
def QBU:=zP 1358 QeH
def QBV:=zP 1358 QeB
def Qqu:=zM Qbx 1288 QgY Qj
def QBW:=zP 1358 Qqu
def QeI:=zB ⟨22554170688,1358,8,4299166784,18255003904,QE,QH,9586785,[(u_V,7),(u_j,7),(QcJ,4),(Qbx,4)]⟩ (E QBT (E QBU (E QBV (E QBW a3))))
def Qqv:=zM u_t 3622 QgZ QeI
def QBX:=zP 3687 Qqv
def QBY:=zP 3623 Qqv
def QBZ:=zM 47244820524 2597 Qha Qad
def QCa:=zP 3623 QBZ
def QCb:=zM Qeh 3107 Qhb Qad
def QCc:=zP 3623 QCb
def QCd:=zB ⟨QdA,3623,9,4295134236,60129624864,QA,Qk,141472,[(u_t,9),(47244820524,7),(Qeh,7)]⟩ (E QBY (E QCa (E QCc a3)))
def QCe:=zP 3687 QCd
def QCf:=zM u_r 2125 Qhc Qad
def QCg:=zP 2397 QCf
def QCh:=zM u_z 348 Qhd QQ
def QCi:=zP 2397 QCh
def QCj:=zM u_m 2137 Qhe Qad
def QCk:=zP 2397 QCj
def QCl:=zM QbA 2329 Qhf Qad
def QCm:=zP 2397 QCl
def QCn:=zM u_A 2332 Qhg QQ
def QCo:=zP 2397 QCn
def Qqw:=zB ⟨903303221,2397,9,625086485,278216736,Qg,u_9,579479714,[(u_r,7),(u_z,7),(u_m,7),(QbA,7),(u_A,7)]⟩ (E QCg (E QCi (E QCk (E QCm (E QCo a3)))))
def QCp:=zM u_h 2663 Qhh Qqw
def QCq:=zP 3687 QCp
def QCr:=zM Qcw 3175 Qhi Qqw
def QCs:=zP 3687 QCr
def QCt:=zM Qeb 1638 Qhj QeI
def QCu:=zP 1639 QCt
def QCv:=zM 13958697805 615 Qhk QeE
def QCw:=zP 1639 QCv
def QCx:=zM 22548665685 1127 Qhl QeE
def QCy:=zP 1639 QCx
def QCz:=zM Qby 549 Qhm QP
def QCA:=zP 1639 QCz
def Qqx:=zM 21474837780 1059 Qhn QP
def QCB:=zP 1639 Qqx
def QCC:=zB ⟨QdB,1639,9,4295005277,26843628288,Qg,u_9,613554272,[(Qeb,9),(13958697805,8),(22548665685,8),(Qby,5),(21474837780,5)]⟩ (E QCu (E QCw (E QCy (E QCA (E QCB a3)))))
def QCD:=zP 3687 QCC
def QCE:=zM Qcx 2147 Qho Qad
def QCF:=zP 3687 QCE
def QCG:=zM QdC 2149 Qhp Qad
def QCH:=zP 3687 QCG
def QCI:=zM Qcy 2598 Qhq QQ
def QCJ:=zP 3687 QCI
def QCK:=zM u_Q 3110 Qhr QQ
def QCL:=zP 3687 QCK
def QCM:=zM u_8 2082 Qhs Qj
def QCN:=zP 3687 QCM
def QCO:=zM Qcz 2084 Qht Qj
def QCP:=zP 3687 QCO
def QeJ:=zB ⟨2405,323,4,2117,288,255,0,0,[]⟩ a3
def QCQ:=zM 2405 2115 (V 5503496198) QeJ
def QCR:=zP 3687 QCQ
def QCS:=zM u_o 2117 Qhu QeJ
def QCT:=zP 3687 QCS
def QCU:=zB QaK (E QBX (E QCe (E QCq (E QCs (E QCD (E QCF (E QCH (E QCJ (E QCL (E QCN (E QCP (E QCR (E QCT a3))))))))))))) Quu
def QCV:=zP 3839 QCU
def Qqy:=zR QCV
def Qqz:=zB ⟨24702186944,1358,8,4299166784,20403020160,Qdc,0,0,[]⟩ a3
def QCW:=zP 1359 Qqz
def QqA:=zB ⟨29444126400,726,8,184587328,29259539072,Qg,0,0,[]⟩ a3
def QqB:=zM 24696157655 1351 Qhz QqA
def QCX:=zP 1359 QqB
def QfG:=zM QdJ 1355 QhA QqA
def QCY:=zP 1359 QfG
def QaY:=zB ⟨u_i,1357,8,4299165717,20403019778,QD,0,0,[]⟩ a3
def QCZ:=zP 1359 QaY
def QDa:=zB ⟨u_Y,1359,10,QbG,20403020162,Qq,QH,8788065,[(24702186944,9),(24696157655,9),(QdJ,9),(u_i,9)]⟩ (E QCW (E QCX (E QCY (E QCZ a3))))
def QDb:=zP 1871 QDa
def QqC:=zB ⟨u_R,1871,11,u_F,QdF,Qaz,32,32,[(u_Y,11)]⟩ (E QDb a3)
def QDc:=zP 1887 QqC
def QDd:=zB ⟨31632656192,1370,8,4517266496,27115389696,Qg,0,0,[]⟩ a3
def QqD:=zM 25087968704 1370 QeP QDd
def QDe:=zP 1374 QqD
def QDf:=zP 1374 Qqz
def QDg:=zB ⟨64440241980,1827,8,4299164700,60141077280,Qg,0,0,[]⟩ a3
def QqE:=zM QcQ 1366 QhB QDg
def QDh:=zP 1374 QqE
def QbV:=zB ⟨56720621568,1304,5,4903141376,51817480192,u_4,0,0,[]⟩ a3
def QfH:=zM u_k 1304 (V 38107166553) QbV
def QDi:=zP 1374 QfH
def QqF:=zB ⟨25088062912,1374,10,4416607296,20671455616,Qq,QH,9574497,[(25087968704,9),(24702186944,9),(QcQ,9),(u_k,6)]⟩ (E QDe (E QDf (E QDh (E QDi a3))))
def QDj:=zP 1886 QqF
def QqG:=zB ⟨33814345664,1886,11,4550857792,29263487872,Qaz,32,32,[(25088062912,11)]⟩ (E QDj a3)
def QDk:=zP 1887 QqG
def QDl:=zP 1371 QqD
def QDm:=zP 1371 QfG
def QDn:=zB ⟨57811402805,1369,8,4919918613,52891484192,QA,0,0,[]⟩ a3
def QqH:=zM QbI 1369 QhC QDn
def QDo:=zP 1371 QqH
def QqI:=zB ⟨56720621620,1305,6,4903141396,51817480224,u_5,0,0,[]⟩ a3
def QDp:=zM 23991420310 1299 QhD QqI
def QDq:=zP 1371 QDp
def QDr:=zB ⟨u_S,1371,10,4416603221,20671365506,Qd,QH,9312353,[(25087968704,9),(QdJ,9),(QbI,9),(23991420310,7)]⟩ (E QDl (E QDm (E QDo (E QDq a3))))
def QDs:=zP 1887 QDr
def QDt:=zP 1367 QqB
def QDu:=zP 1367 QqE
def QqJ:=zB ⟨QbJ,1365,8,4412411925,20669620226,QA,0,0,[]⟩ a3
def QDv:=zP 1367 QqJ
def QqK:=zM 23991420288 1298 QhE QbV
def QDw:=zP 1367 QqK
def QDx:=zB ⟨25082033623,1367,10,4412413013,20669620610,Qd,QH,9574497,[(24696157655,9),(QcQ,9),(QbJ,9),(23991420288,6)]⟩ (E QDt (E QDu (E QDv (E QDw a3))))
def QDy:=zP 1887 QDx
def QDz:=zP 1373 QaY
def QDA:=zP 1373 QqH
def QDB:=zP 1373 QqJ
def QDC:=zP 1373 QfH
def QaZ:=zB ⟨52626395185,1101,6,4329489,52622065696,QE,0,0,[]⟩ a3
def QqL:=zM QcR 1113 QhF QaZ
def QDD:=zP 1373 QqL
def QfI:=zB ⟨u_T,1373,10,4416606229,20671455234,Qe,u_9,596777057,[(u_i,9),(QbI,9),(QbJ,9),(u_k,6),(QcR,7)]⟩ (E QDz (E QDA (E QDB (E QDC (E QDD a3)))))
def QDE:=zP 1887 QfI
def QDF:=zM QdD 1815 QhG QfI
def QDG:=zP 1887 QDF
def QDH:=zB ⟨47256177452,803,6,4294969356,42961208096,QbH,0,0,[]⟩ a3
def QDI:=zM 16106189760 838 QhH QDH
def QDJ:=zP 847 QDI
def QDK:=zM QcA 835 QhI Qav
def QDL:=zP 847 QDK
def QDM:=zB ⟨16110121935,847,9,4295004237,11815117698,QaA,2080,2210,[(16106189760,7),(QcA,7)]⟩ (E QDJ (E QDL a3))
def QDN:=zP 1887 QDM
def QDO:=zP 1627 QqL
def QDP:=zM 20724843712 1114 QhJ QaZ
def QDQ:=zP 1627 QDP
def QqM:=zM u_O 1555 QhK QaZ
def QDR:=zP 1627 QqM
def Qbn:=zB ⟨52626194481,1097,3,4194321,52622000160,262143,0,0,[]⟩ a3
def QDS:=zM 11811160779 579 QhL Qbn
def QDT:=zP 1627 QDS
def QDU:=zB ⟨QdH,1627,9,188744793,29262348930,Qe,QH,9840802,[(QcR,7),(20724843712,7),(u_O,7),(11811160779,4)]⟩ (E QDO (E QDQ (E QDR (E QDT a3))))
def QDV:=zP 1631 QDU
def QDW:=zB ⟨29451204315,1631,10,188781657,29262422658,Qbc,32,32,[(QdH,10)]⟩ (E QDV a3)
def QDX:=zP 1887 QDW
def QDY:=zB QT (E QDc (E QDk (E QDs (E QDy (E QDE (E QDG (E QDN (E QDX a3)))))))) Quz
def QDZ:=zP 3935 QDY
def QqN:=zR QDZ
def QEa:=zP 1299 Qpt
def QEb:=zM Qbz 1297 QhR j_j
def QEc:=zP 1299 QEb
def QEd:=zP 1299 j_K
def QEe:=zP 1299 j_M
def QqO:=zB ⟨872631604,1299,8,604113940,268517664,QE,QH,9586785,[(u_f,7),(Qbz,7),(u_d,4),(u_q,4)]⟩ (E QEa (E QEc (E QEd (E QEe a3))))
def QEf:=zM u_p 3587 QhS QqO
def QEg:=zP 3599 QEf
def QEh:=zB ⟨817889328,1033,4,541065232,276824096,511,0,0,[]⟩ a3
def QEi:=zM 306708498 1033 (V 31559259603) QEh
def QEj:=zP 1101 QEi
def QEk:=zB ⟨52344913968,1057,4,536870928,51808043040,255,0,0,[]⟩ a3
def QEl:=zM 306782208 1036 QhT QEk
def QEm:=zP 1101 QEl
def QqP:=zB ⟨323825683,1101,8,54530065,269295618,u_5,2080,2275,[(306708498,5),(306782208,5)]⟩ (E QEj (E QEm a3))
def QqQ:=zM 443129882 1549 QhU QqP
def QEn:=zP 3599 QqQ
def QEo:=zM 852176000 3086 QhV QqP
def QEp:=zP 3599 QEo
def QEq:=zB ⟨988524218,3599,11,709004312,279519906,Qd,Qk,u_g,[(u_p,9),(443129882,9),(852176000,9)]⟩ (E QEg (E QEn (E QEp a3)))
def QEr:=zP 3951 QEq
def QqR:=zR QEr
def QEs:=zM u_z 1108 QhW Qao
def QEt:=zP 1622 QEs
def QEu:=zM u_E 1556 QhX Qao
def QEv:=zP 1622 QEu
def QEw:=zM 340787200 1040 QhY j_2
def QEx:=zP 1622 QEw
def QEy:=zM 7722816 1606 QhZ QaZ
def QEz:=zP 1622 QEy
def QqS:=zB ⟨494262080,1622,9,222336064,271926016,QA,QH,9066658,[(u_z,7),(u_E,7),(340787200,4),(7722816,7)]⟩ (E QEt (E QEv (E QEx (E QEz a3))))
def QEA:=zM u_H 1622 Qia QqS
def QEB:=zP 1654 QEA
def QEC:=zB ⟨29451204288,1654,10,188781632,29262422656,Qq,32,32,[(u_H,10)]⟩ (E QEB a3)
def QED:=zP 1911 QEC
def QEE:=zM QbI 1393 Qib Qdk
def QEF:=zP 1395 QEE
def QEG:=zB ⟨u_S,1395,10,4416603221,20671365506,Qd,32,32,[(QbI,10)]⟩ (E QEF a3)
def QEH:=zP 1907 QEG
def QEI:=zB ⟨33814218719,1907,11,4550820957,29263397762,Qan,32,32,[(u_S,11)]⟩ (E QEH a3)
def QEJ:=zP 1911 QEI
def QEK:=zM u_w 1365 Qic Qdk
def QEL:=zP 1911 QEK
def QqT:=zM 511303710 1813 Qid Qdk
def QEM:=zP 1911 QqT
def QEN:=zM u_i 1381 Qie QaY
def QEO:=zP 1895 QEN
def QEP:=zM QdG 1829 Qif QaY
def QEQ:=zP 1895 QEP
def QqU:=zB ⟨Qei,1356,6,4299165696,20403019776,134217727,0,0,[]⟩ a3
def QqV:=zM Qei 1380 Qig QqU
def QER:=zP 1894 QqV
def QES:=zM 32220241920 1828 Qih QqU
def QET:=zP 1894 QES
def QqW:=zM 7190208 1606 Qii QaZ
def QEU:=zP 1894 QqW
def QEV:=zB ⟨33294251968,1894,9,4299199552,28995052416,QeQ,Qk,u_g,[(Qei,7),(32220241920,7),(7190208,7)]⟩ (E QER (E QET (E QEU a3)))
def QEW:=zP 1895 QEV
def QEX:=zP 1863 QqW
def QqX:=zM 6123543 1349 Qij Qav
def QEY:=zP 1863 QqX
def QEZ:=zM 7987230 1797 Qik Qav
def QFa:=zP 1863 QEZ
def QqY:=zM 2884299 579 Qil Qbn
def QFb:=zP 1863 QqY
def QFc:=zB ⟨8255455,1863,9,4232285,4023170,Qe,QH,9840802,[(7190208,7),(6123543,7),(7987230,7),(2884299,4)]⟩ (E QEX (E QEY (E QFa (E QFb a3))))
def QFd:=zP 1895 QFc
def QqZ:=zM u_v 1377 Qim Qav
def QFe:=zP 1891 QqZ
def QFf:=zM 32220119070 1825 Qin Qav
def QFg:=zP 1891 QFf
def QFh:=zM u_U 323 Qio Qbn
def QFi:=zP 1891 QFh
def QFj:=zP 1891 QqY
def QFk:=zB QaL (E QFe (E QFg (E QFi (E QFj a3)))) QuB
def QFl:=zP 1895 QFk
def QFm:=zB QaM (E QEO (E QEQ (E QEW (E QFd (E QFl a3))))) QuD
def QFn:=zP 1911 QFm
def QFo:=zB ⟨391906775,1363,8,121635925,270270850,Qg,0,0,[]⟩ a3
def QFp:=zM 460064475 1619 Qit QFo
def QFq:=zP 1651 QFp
def QFr:=zB ⟨QdH,1651,9,188744793,29262348930,Qe,32,32,[(460064475,9)]⟩ (E QFq a3)
def QFs:=zP 1911 QFr
def QFt:=zB QU (E QED (E QEJ (E QEL (E QEM (E QFn (E QFs a3)))))) QuI
def QFu:=zP 3959 QFt
def Qra:=zR QFu
def QFv:=zM QcC 3091 Qiz Qbm
def QFw:=zP 3347 QFv
def QFx:=zB ⟨Qej,3347,9,5033167900,60397978400,Qg,32,32,[(QcC,9)]⟩ (E QFw a3)
def QFy:=zM u_c 3603 QiA QFx
def QFz:=zP 3611 QFy
def QFA:=zB ⟨u_a,1543,7,166936,60129608224,u_5,0,0,[]⟩ a3
def QFB:=zM QcC 2579 QiB QFA
def QFC:=zP 2707 QFB
def Qdl:=zB ⟨u_P,775,7,165900,11551520,QE,0,0,[]⟩ a3
def QFD:=zM u_O 659 QeR Qdl
def QFE:=zP 2707 QFD
def QFF:=zM QcM 2195 QeS Qdl
def QFG:=zP 2707 QFF
def QFH:=zB ⟨63250108090,2707,9,704646168,62545461922,Qg,Qk,137313,[(QcC,8),(u_O,8),(QcM,8)]⟩ (E QFC (E QFE (E QFG a3)))
def QFI:=zM 15445690 3595 QeT QFH
def QFJ:=zP 3611 QFI
def QFK:=zM 7190208 1610 QiC Qdl
def QFL:=zP 1626 QFK
def QFM:=zM 323825664 1112 QiD QbV
def QFN:=zP 1626 QFM
def QFO:=zM u_W 1554 QiE QbV
def QFP:=zP 1626 QFO
def QFQ:=zM 443129856 1560 QiF QbV
def QFR:=zP 1626 QFQ
def Qdm:=zB ⟨u_H,1626,9,188781632,271393408,QA,QH,9320673,[(7190208,8),(323825664,6),(u_W,6),(443129856,6)]⟩ (E QFL (E QFN (E QFP (E QFR a3))))
def QFS:=zM 988520506 3609 QiG Qdm
def QFT:=zP 3611 QFS
def QFU:=zM 988524160 3610 QiH Qdm
def QFV:=zP 3611 QFU
def QFW:=zM 852172800 3096 QiI QbV
def QFX:=zP 3611 QFW
def Qbo:=zB ⟨54525955200,1170,5,570428416,53955526784,u_4,0,0,[]⟩ a3
def QFY:=zM 174762 2563 QiJ Qbo
def QFZ:=zP 3611 QFY
def QGa:=zM 436315802 1555 QiK QqI
def QGb:=zP 3611 QGa
def QGc:=zB Qas (E QFz (E QFJ (E QFT (E QFV (E QFX (E QFZ (E QGb a3))))))) QuL
def QGd:=zP 3963 QGc
def Qrb:=zR QGd
def QGe:=zP 1551 Qbm
def QfJ:=zB ⟨60144455224,1551,9,4361240,60140093984,Qab,32,32,[(u_a,9)]⟩ (E QGe a3)
def QGf:=zM 257982 3845 QiN QfJ
def QGg:=zP 3893 QGf
def QGh:=zM 62277267130 3621 QiO Qft
def QGi:=zP 3637 QGh
def QGj:=zB ⟨63250345658,3637,10,704810008,62545535650,Qe,32,32,[(62277267130,10)]⟩ (E QGi a3)
def QGk:=zP 3893 QGj
def QGl:=zM u_y 1285 QiP Qao
def QGm:=zP 1799 QGl
def QGn:=zM u_s 1543 QiQ Qdj
def QGo:=zP 1799 QGn
def QGp:=zP 1799 Qdl
def Qrc:=zB ⟨15978300,1799,9,4361244,11617056,QA,Qk,137314,[(u_y,7),(u_s,8),(u_P,8)]⟩ (E QGm (E QGo (E QGp a3)))
def QGq:=zM QdI 3377 QeU Qrc
def QGr:=zP 3893 QGq
def QGs:=zM 905973174 3345 QiR Qdj
def QGt:=zP 3893 QGs
def QGu:=zM u_p 3601 QiS Qdj
def QGv:=zP 3893 QGu
def QGw:=zM 323825664 1108 QiT Qao
def QGx:=zP 1396 QGw
def QGy:=zM u_k 1328 QiU Qao
def QGz:=zP 1396 QGy
def QGA:=zP 1396 QqV
def Qrd:=zB ⟨25088061440,1396,9,4416606208,20671455232,QD,Qk,u_g,[(323825664,7),(u_k,7),(Qei,7)]⟩ (E QGx (E QGz (E QGA a3)))
def Qre:=zM 32715696000 1844 QiV Qrd
def QGB:=zP 3893 Qre
def QGC:=zM u_x 1829 QiW QaY
def QGD:=zP 3893 QGC
def QGE:=zB QaN (E QGg (E QGk (E QGr (E QGt (E QGv (E QGB (E QGD a3))))))) QuN
def QGF:=zP 3965 QGE
def Qrf:=zR QGF
def Qba:=zB ⟨54526160000,1174,7,570559488,53955600512,QE,0,0,[]⟩ a3
def Qrg:=zM 6123543 1356 QiZ Qba
def QGG:=zP 1388 Qrg
def QGH:=zM 24696156183 1380 Qja Qba
def QGI:=zP 1388 QGH
def Qrh:=zM u_v 1384 Qjb Qba
def QGJ:=zP 1388 Qrh
def QGK:=zM 5058579 1100 Qjc Qbo
def QGL:=zP 1388 QGK
def Qri:=zM 7516221447 356 Qjd Qbo
def QGM:=zP 1388 Qri
def QGN:=zM 23628087318 1320 Qje Qbo
def QGO:=zP 1388 QGN
def QfK:=zB ⟨u_i,1388,9,4299165717,20403019778,QD,u_3,38177478753,[(6123543,8),(24696156183,8),(u_v,8),(5058579,6),(7516221447,6),(23628087318,6)]⟩ (E QGG (E QGI (E QGJ (E QGL (E QGM (E QGO a3))))))
def QGP:=zP 1902 QfK
def QGQ:=zM u_x 1830 Qjf QfK
def QGR:=zP 1902 QGQ
def QGS:=zM 124830 1798 Qjg Qba
def QGT:=zP 1870 QGS
def QGU:=zP 1870 Qrg
def QGV:=zM 208050 3077 Qjh Qbo
def QGW:=zP 3149 QGV
def QGX:=zM 5059776 1100 Qji Qbo
def QGY:=zP 3149 QGX
def QGZ:=zB ⟨13581555,3149,8,4332625,9248930,QA,2080,2210,[(208050,6),(5059776,6)]⟩ (E QGW (E QGY a3))
def Qrj:=zM 7190235 1614 Qjj QGZ
def QHa:=zP 1870 Qrj
def QfL:=zB ⟨45097331328,646,4,165888,45097165440,262143,0,0,[]⟩ a3
def QHb:=zM u_U 330 Qjk QfL
def QHc:=zP 1870 QHb
def QHd:=zB ⟨8255455,1870,10,4232285,4023170,Qe,QH,9836706,[(124830,8),(6123543,8),(7190235,9),(u_U,5)]⟩ (E QGT (E QGU (E QHa (E QHc a3))))
def QHe:=zP 1902 QHd
def Qrk:=zM QcA 866 Qjl Qba
def QHf:=zP 1898 Qrk
def QHg:=zP 1898 Qrh
def QHh:=zM 32212256670 1826 Qjm Qba
def QHi:=zP 1898 QHh
def QHj:=zB ⟨28998108891,715,7,4195417,28993913474,QD,0,0,[]⟩ a3
def QHk:=zM 28998108891 1642 Qjn QHj
def QHl:=zP 1898 QHk
def QHm:=zB ⟨QdE,1898,10,4299162717,28994962306,Qq,QH,9054370,[(QcA,8),(u_v,8),(32212256670,8),(28998108891,8)]⟩ (E QHf (E QHg (E QHi (E QHl a3))))
def QHn:=zP 1902 QHm
def QHo:=zP 1902 Qrk
def QHp:=zP 1902 Qrj
def QHq:=zP 1902 Qri
def QHr:=zB QaO (E QGP (E QGR (E QHe (E QHn (E QHo (E QHp (E QHq a3))))))) QuP
def QHs:=zP 3966 QHr
def Qrl:=zR QHs
abbrev Qz:List Nat:=[63,4032,258048,16515072,QcE,QcF,QdW,QcG,QdY,QcH,u_6]
def QHt:=zM u_T 1401 Qjq QfI
def QHu:=zP 1403 QHt
def QHv:=zB ⟨25088062935,1403,11,4416607317,20671455618,Qbc,32,32,[(u_T,11)]⟩ (E QHu a3)
def QHw:=zP 1607 Qbm
def QHx:=zB ⟨61203521145,1607,9,171097,61203350048,Qg,32,32,[(u_a,9)]⟩ (E QHw a3)
def QHy:=zP 1877 QqT
def QHz:=zB ⟨528347167,1877,10,255889437,272457730,Qe,32,32,[(511303710,10)]⟩ (E QHy a3)
def QHA:=zM QbK 1813 Qjr Qdk
def QHB:=zP 1877 QHA
def QHC:=zB ⟨520222687,1877,10,251696221,268526466,Qq,32,32,[(QbK,10)]⟩ (E QHB a3)
def QHD:=zM Qef 1384 Qjs Qba
def QHE:=zP 1386 QHD
def QHF:=zP 1386 Qqr
def QHG:=zM 39738146853 360 Qjt QfL
def QHH:=zP 1386 QHG
def QHI:=zM 52626194481 1128 Qju QfL
def QHJ:=zP 1386 QHI
def QHK:=zB ⟨QcP,1386,9,4299164757,52623048992,QA,QH,9587041,[(Qef,8),(2340,4),(39738146853,5),(52626194481,5)]⟩ (E QHE (E QHF (E QHH (E QHJ a3))))
def QHL:=zM QbK 1814 Qjv QHK
def QHM:=zP 1878 QHL
def QHN:=zB ⟨520222687,1878,10,251696221,268526466,Qq,32,32,[(QbK,10)]⟩ (E QHM a3)
def QHO:=zM 241338 3587 Qjw Qbm
def QHP:=zP 3651 QHO
def QfM:=zB ⟨245499,3651,9,171097,74402,Qar,32,32,[(241338,9)]⟩ (E QHP a3)
def QfN:=zB ⟨u_J,1682,7,704809984,268509824,QE,0,0,[]⟩ a3
def QHQ:=zM 855846963 3217 Qjx QfN
def QHR:=zP 3475 QHQ
def QHS:=zP 3475 QfE
def Qrm:=zB ⟨13897077,2371,7,4197461,9699616,QE,0,0,[]⟩ a3
def QHT:=zM u_D 1425 Qjy Qrm
def QHU:=zP 3475 QHT
def Qrn:=zB ⟨922975735,3475,10,654449749,268525986,Qq,Qk,u_g,[(855846963,8),(220533,8),(u_D,8)]⟩ (E QHR (E QHS (E QHU a3)))
def QHV:=zM 249660 3590 Qjz QqO
def QHW:=zP 3654 QHV
def Qro:=zB ⟨253821,3654,9,171101,82720,QbC,32,32,[(249660,9)]⟩ (E QHW a3)
def QHX:=zP 3407 QaY
def QHY:=zB ⟨50466061295,2887,9,QcN,46170923938,Qe,0,0,[]⟩ a3
def QHZ:=zM 59056029175 3399 QjA QHY
def QIa:=zP 3407 QHZ
def QIb:=zB ⟨50466061248,2886,7,4295137344,46170923904,Qar,0,0,[]⟩ a3
def QIc:=zM 59056029120 3398 QjB QIb
def QId:=zP 3406 QIc
def QIe:=zB ⟨65514245952,3402,7,4299164736,61215081216,QbC,0,0,[]⟩ a3
def QIf:=zM 59070221760 3402 (V 35959157319) QIe
def QIg:=zP 3406 QIf
def QIh:=zB ⟨33294249984,1868,7,4299198464,28995051520,17592186044415,0,0,[]⟩ a3
def QIi:=zM 59070443520 3404 (V 36026282961) QIh
def QIj:=zP 3406 QIi
def QIk:=zB ⟨59070447040,3406,9,4299299904,54771147136,QaA,Qk,137313,[(59056029120,8),(59070221760,8),(59070443520,8)]⟩ (E QId (E QIg (E QIj a3)))
def QIl:=zP 3407 QIk
def QIm:=zP 3407 Qfw
def QIn:=zP 3407 QeH
def QIo:=zM u_Q 3334 QjC QQ
def QIp:=zP 3407 QIo
def QfO:=zM u_G 3338 QjD QQ
def QIq:=zP 3407 QfO
def Qrp:=zB QaP (E QHX (E QIa (E QIl (E QIm (E QIn (E QIp (E QIq a3))))))) QuR
def QIr:=zM 869216307 3161 QjG Qdm
def QIs:=zP 3417 QIr
def QIt:=zB ⟨937390135,3417,10,658640917,278749218,Qd,32,32,[(869216307,10)]⟩ (E QIs a3)
def QIu:=zB ⟨16244605,3655,9,4365405,11879200,Qe,0,0,[]⟩ a3
def QIv:=zM 59978550775 3411 QjH QIu
def QIw:=zP 3419 QIv
def QIx:=zB ⟨66537656128,3418,9,5054139456,61483516672,Qe,0,0,[]⟩ a3
def QIy:=zM 59992968640 3418 QeP QIx
def QIz:=zP 3419 QIy
def QIA:=zP 3419 QqK
def QIB:=zP 3419 QfH
def QIC:=zP 3419 QeH
def QID:=zP 3419 QfO
def QIE:=zB Qat (E QIw (E QIz (E QIA (E QIB (E QIC (E QID a3)))))) QuU
def QIF:=zP 1559 Qbm
def Qrq:=zB ⟨61069299256,1559,9,671255576,60398043680,Qab,32,32,[(u_a,9)]⟩ (E QIF a3)
def QIG:=zM 49392312366 2849 QjK Qdl
def QIH:=zP 2851 QIG
def QII:=zM 191406 2819 QjL QfD
def QIJ:=zP 2851 QII
def QIK:=zB ⟨62277267072,1670,6,166912,62277100160,QbH,0,0,[]⟩ a3
def QIL:=zM 45097331370 2595 QjM QIK
def QIM:=zP 2851 QIL
def Qrr:=zB ⟨49392315310,2851,9,4295133196,45097182114,QD,Qk,141409,[(49392312366,8),(191406,8),(45097331370,7)]⟩ (E QIH (E QIJ (E QIM a3)))
def QIN:=zP 2915 Qrr
def QIO:=zB ⟨50466061295,2915,10,QcN,46170923938,Qe,32,32,[(49392315310,10)]⟩ (E QIN a3)
def QIP:=zM 906194358 3350 QeV Qrc
def QIQ:=zP 3414 QIP
def QIR:=zB ⟨922975735,3414,10,654449749,268525986,Qq,32,32,[(906194358,10)]⟩ (E QIQ a3)
def QIS:=zP 3670 QqS
def QIT:=zB ⟨1039654720,3670,10,759340096,280314624,Qe,32,32,[(494262080,10)]⟩ (E QIS a3)
def QIU:=zP 3403 QfG
def QIV:=zP 3403 QeH
def QIW:=zP 3403 QfO
def QIX:=zM 41875933671 2371 QjN QaZ
def QIY:=zP 3403 QIX
def QIZ:=zM 57982062006 3331 QjO QaZ
def QJa:=zP 3403 QIZ
def QJb:=zM u_v 1353 (V 38107164993) Qav
def QJc:=zP 3403 QJb
def QJd:=zB Qaf (E QIU (E QIV (E QIW (E QIY (E QJa (E QJc a3)))))) QuY
def QJe:=zP 3915 QJd
def QJf:=zB ⟨67662254079,3915,11,4299164765,63363089314,QjS,32,32,[(59070221815,11)]⟩ (E QJe a3)
def QeK:=zB ⟨QcL,3347,7,4898950164,51808043296,QE,0,0,[]⟩ a3
def QJg:=zM u_p 3603 QjT QeK
def QJh:=zP 3607 QJg
def QJi:=zM 301989906 1041 QjU Qj
def QJj:=zP 3607 QJi
def QJk:=zM 301991040 1042 QjV Qj
def QJl:=zP 3607 QJk
def QbW:=zB ⟨QdN,1368,5,4383047680,18523357184,u_4,0,0,[]⟩ a3
def QJm:=zM u_W 1558 QjW QbW
def QJn:=zP 3607 QJm
def QJo:=zM 839065650 3093 QjX QbW
def QJp:=zP 3607 QJo
def QfP:=zB ⟨u_a,3591,6,166936,60129608224,u_5,0,0,[]⟩ a3
def QJq:=zM 241338 3591 QjY QfP
def QJr:=zP 3607 QJq
def Qbb:=zB ⟨20719861779,1233,4,50331665,20669530114,u_4,0,0,[]⟩ a3
def QJs:=zM 174762 2567 QjZ Qbb
def QJt:=zP 3607 QJs
def Qrs:=zB QaQ (E QJh (E QJj (E QJl (E QJn (E QJp (E QJr (E QJt a3))))))) Qva
def QJu:=Qae (t:=u_7) (m:=u_c) (p:=3671) [] Qrs (by decide +kernel)
def QJv:=zP 1623 QqM
def QJw:=zM 20719939603 1109 Qkc Qav
def QJx:=zP 1623 QJw
def QJy:=zM 20719940800 1110 Qkd Qav
def QJz:=zP 1623 QJy
def Qrt:=zB ⟨29444126427,1623,9,184587353,29259539074,Qd,Qk,u_g,[(u_O,7),(20719939603,7),(20719940800,7)]⟩ (E QJv (E QJx (E QJz a3)))
def QJA:=Qae (t:=u_7) (m:=460175067) (p:=3671) (V 137681996961682) Qrt (by decide +kernel)
def QJB:=Qae (t:=u_7) (m:=869219571) (p:=3671) (V 0x7d31c18962848573d12450cb6dd792180) Qrt (by decide +kernel)
def QJC:=Qae (t:=u_7) (m:=851971250) (p:=3671) (V 0x8d35c114745978148700b31d89658410a41c) QaZ (by decide +kernel)
def Qru:=zB ⟨29444126400,1622,7,184587328,29259539072,Qg,0,0,[]⟩ a3
def QJD:=Qae (t:=u_7) (m:=u_H) (p:=3671) (V 137681996961682) Qru (by decide +kernel)
def QJE:=Qae (t:=u_7) (m:=869216307) (p:=3671) (V 0x7d31c18962848573d12456dd792180) Qru (by decide +kernel)
def QJF:=zP 3655 QfP
def Qrv:=zM 26843649600 1606 Qke Qbb
def QJG:=zP 3655 Qrv
def QfQ:=zM QdT 2627 Qkf Qbb
def QJH:=zP 3655 QfQ
def Qrw:=zM 52613550129 3141 Qkg Qbb
def QJI:=zP 3655 Qrw
def QeL:=zB ⟨29444014107,1745,5,184549401,29259464706,u_5,0,0,[]⟩ a3
def QJJ:=zM 61203287673 3651 Qkh QeL
def QJK:=zP 3655 QJJ
def QJL:=zM 61203517497 3653 Qki QeL
def QJM:=zP 3655 QJL
def QJN:=zM 61203521088 3654 Qkj QeL
def QJO:=zP 3655 QJN
def Qrx:=zB ⟨61203521145,3655,8,171097,61203350048,Qg,u_6,2373549177057,[(u_a,7),(26843649600,5),(QdT,5),(52613550129,5),(61203287673,6),(61203517497,6),(61203521088,6)]⟩ (E QJF (E QJG (E QJH (E QJI (E QJK (E QJM (E QJO a3)))))))
def QJP:=Qae (t:=u_7) (m:=u_I) (p:=3671) (V 155547970660242) Qrx (by decide +kernel)
def QJQ:=Qae (t:=u_7) (m:=9177315) (p:=3671) (V 0x8d37978925c148558014700b106) Qbn (by decide +kernel)
def QJR:=Qae (t:=u_7) (m:=9318435) (p:=3671) (V 0x8d37978925c148558014d01110c) Qbn (by decide +kernel)
def QJS:=Qae (t:=u_7) (m:=11182122) (p:=3671) (V 0x8d37978955c148558314d01110f) Qbn (by decide +kernel)
def QJT:=Qae (t:=u_7) (m:=11184768) (p:=3671) (V 0x8d37958975c748958b14d00f111) Qbn (by decide +kernel)
def QJU:=Qfd QM (E QJu (E QJA (E QJB (E QJC (E QJD (E QJE (E QJP (E QJQ (E QJR (E QJS (E QJT a3))))))))))) Qvg
abbrev QJV:List (QI (Qf 6) Qz):=[Qa 1305988825107 1237000912913 h9 Qz (V 0x7657246a81411000802d9298224) QC,Qa 1605635933655 73136079957 h9 Qz (V 59732899562276) QHv,Qa 1855425984219 1649267479641 h9 Qz (V 0x8e51642e74688470c63ca88d10c781) QHx,Qa 1305670135827 137438957585 h9 Qz (V 0x4653a84245cd52458c141084100) Qak,Qa 1512197586966 1237051244564 h9 Qz (V 0x7657266a81411022d92a8226) QC,Qa 2130823999519 1099763322909 h9 Qz (V 352778738025788840) QHz,Qa 2130823999519 1168482799645 h9 Qz (V 136553169737646500) QHC,Qa 2130824001472 1993116521536 h9 Qz (V 28440385047916580) QHN,Qa 3229815409647 2473901164621 h9 Qz (V 0x8e55e71642e64698475490c62483e6881586100282424) QfJ,Qa 3229815599151 2542620807181 h9 Qz (V 0x3654274693e63241030c21e52a62e924e1a4) QfM,Qa 3711757938102 3711489412116 h9 Qz (V 0x3253874014591a62822da02815c629) Qrn,Qa 3779571224055 2680059595861 h9 Qz (V 0xa51680e91260242012e62682a51a43874653e6401324) Qro,Qa 3779585867255 274882239573 h9 Qz (V 569017709883983910) Qrp,Qa 3780508388800 344255892544 h9 Qz (V 0x3653a942846632451704708b10a14800669d) QIt,Qa 3780508388855 2199681764437 h9 Qz (V 0x7e50478e65d41482c275a7a40068a810a829) QIE,Qa 1511828489622 137438954516 h9 Qz (V 0x4653a64285c750858a141) Qak,Qa 3436812700800 1237521009664 h9 Qz (V 0x7657296a814710b08a2d92a5229) QC,Qa 3229815409647 3023656978509 h9 Qz (V 0x8e51644667672e98871064087092a98410c03c26c0264) Qrq,Qa 3280281275375 2821793515597 h9 Qz (V 244665955517895460) QIO,Qa 3779571224055 2542620642389 h9 Qz (V 0x3654284693e63240c2248) QfM,Qa 3780494196160 1443763461184 h9 Qz (V 28453783165108260) QIR,Qa 4054449372864 1717987089472 h9 Qz (V 0x3654294673e832404710b1490ca0061e52a72e82691a4) QfM,Qa 4055439224891 1100233216025 h9 Qz (V 0x5255694a45e75a82012451802c328438d3d16996dd) QIT,Qa 4329343553535 549760011357 h9 Qz (V 0x7e58668e97a48a88275542480c2) QJf,Qa 3435973840050 137438956560 h9 Qz (V 0x4653a94285c150558414708b10a) Qak,Qa 4055439228667 u_7 u_7 Qz (V 352787674829853860) QJU]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJW:N a9 (B 3967) 14 (B 3967):=QJ 3967 6 Qz (Ql Qz) QJV (by decide +kernel) (by decide +kernel)
def QJX:=zM QcS 1310 Qkt j_d
def QJY:=zP 3999 QJX
def Qry:=zR QJY
def QJZ:=zM 886050048 1290 Qku j_l
def QKa:=zP 1326 QJZ
def QKb:=zP 1326 Qam
def QfR:=zB ⟨56720834560,1324,7,4903272448,51817562112,QE,0,0,[]⟩ a3
def QKc:=zP 1326 QfR
def QKd:=zB ⟨QcB,1326,9,4903275520,51817562368,Qab,Qk,137378,[(886050048,7),(QcO,7),(56720834560,8)]⟩ (E QKa (E QKb (E QKc a3)))
def QKe:=zM QcS 1326 Qkv QKd
def QKf:=zP 1455 QKe
def QKg:=zM 323749056 1162 Qkw j_l
def QKh:=zP 1455 QKg
def QKi:=zM u_f 2309 Qkx Qam
def QKj:=zP 2381 QKi
def QKk:=zM 3380 2305 (V 31307630212) QO
def QKl:=zP 2381 QKk
def QKm:=zM 199728 2053 Qky QO
def QKn:=zP 2381 QKm
def QKo:=zM 4527168 76 Qkz QO
def QKp:=zP 2381 QKo
def Qrz:=zB ⟨14114165,2381,9,4332629,9781536,Qg,QH,9586978,[(u_f,7),(3380,5),(199728,5),(4527168,5)]⟩ (E QKj (E QKl (E QKn (E QKp a3))))
def QKq:=zM QdL 1443 QkA Qrz
def QKr:=zP 1455 QKq
def QKs:=zP 1415 QpR
def QKt:=zP 1415 Qqk
def QKu:=zP 1415 QfB
def QKv:=zB ⟨QbK,1415,9,234914844,268526466,QA,Qk,153698,[(436209306,7),(u_L,8),(402654720,4)]⟩ (E QKs (E QKt (E QKu a3)))
def QKw:=zM u_w 1421 QkB QKv
def QKx:=zP 1455 QKw
def QKy:=zP 655 QbU
def QrA:=zB ⟨715827882,655,8,704808968,11018914,Qab,32,32,[(704817834,8)]⟩ (E QKy a3)
def QKz:=zM 7635468743 427 QkC QrA
def QKA:=zP 1455 QKz
def QKB:=zB ⟨25088062935,1455,12,4416607317,20671455618,Qbc,u_9,596257122,[(QcS,10),(323749056,7),(QdL,10),(u_w,10),(7635468743,9)]⟩ (E QKf (E QKh (E QKr (E QKx (E QKA a3)))))
def QKC:=zP 4015 QKB
def QrB:=zR QKC
def QKD:=zM QcS 1334 QkD j_d
def QKE:=zP 4023 QKD
def QrC:=zR QKE
def QKF:=zM 357827904 1290 QkE j_l
def QKG:=zP 3339 QKF
def QKH:=zM u_m 3081 QkF j_l
def QKI:=zP 3339 QKH
def QKJ:=zP 3339 Qqd
def QKK:=zB ⟨903089525,3339,9,624954453,278135072,QD,Qk,137378,[(357827904,7),(u_m,7),(889195893,8)]⟩ (E QKG (E QKI (E QKJ a3)))
def QrD:=zM u_I 3595 QkG QKK
def QKL:=zP 3851 QrD
def QKM:=zM 6657600 1546 QkH j_l
def QKN:=zP 3851 QKM
def QKO:=zM 14110773 3337 (V 16313032896) QeG
def QKP:=zP 3851 QKO
def QKQ:=zP 3851 QfF
def QKR:=zM 4526080 1032 QkI j_J
def QKS:=zP 3851 QKR
def QKT:=zP 3851 Qqg
def QKU:=zP 3851 Qqh
def QKV:=zM 200753 3073 QkJ QO
def QKW:=zP 3851 QKV
def QKX:=zB Qau (E QKL (E QKN (E QKP (E QKQ (E QKS (E QKT (E QKU (E QKW a3)))))))) Qvj
def QKY:=zP 4027 QKX
def QrE:=zR QKY
def QKZ:=zM 425985600 1560 QkM Qam
def QLa:=zP 1852 QKZ
def QLb:=zM 22906406208 1336 QkN QpW
def QLc:=zP 1852 QLb
def QrF:=zB ⟨839068850,1159,7,570559504,268509346,u_5,0,0,[]⟩ a3
def QLd:=zM QdK 1332 QkO QrF
def QLe:=zP 1852 QLd
def QLf:=zM QcO 1328 QkP j_l
def QLg:=zP 1844 QLf
def QrG:=zM u_t 1828 QkQ QfR
def QLh:=zP 1844 QrG
def QLi:=zB ⟨QbE,803,7,5033166860,QcI,QE,0,0,[]⟩ a3
def QLj:=zM 1006882560 1812 QkR QLi
def QLk:=zP 1844 QLj
def QLl:=zB ⟨65431392000,1844,9,5033331712,60398060288,QA,Qk,137314,[(QcO,7),(u_t,8),(1006882560,8)]⟩ (E QLg (E QLh (E QLk a3)))
def QLm:=zM 31625172800 1844 QkS QLl
def QLn:=zP 1852 QLm
def QrH:=zM 14913024 1548 QkT Qam
def QLo:=zP 1692 QrH
def QLp:=zM QbB 1176 QkU Qam
def QLq:=zP 1692 QLp
def QLr:=zB ⟨QbE,803,6,5033166860,QcI,QE,0,0,[]⟩ a3
def QLs:=zM u_J 1684 QkV QLr
def QLt:=zP 1692 QLs
def QLu:=zB ⟨988524160,1692,9,709004288,279519872,QA,Qk,u_g,[(14913024,7),(QbB,7),(u_J,7)]⟩ (E QLo (E QLq (E QLt a3)))
def QLv:=zM 494262080 1820 QkW QLu
def QLw:=zP 1852 QLv
def QLx:=zP 1836 QrH
def QLy:=zM 55848422656 1324 QkX QfR
def QLz:=zP 1836 QLy
def QLA:=zP 1836 QrG
def QLB:=zP 1836 QpE
def QLC:=zB ⟨64440487680,1836,9,4299328512,60141159168,QD,QH,9836642,[(14913024,7),(55848422656,8),(u_t,8),(u_8,4)]⟩ (E QLx (E QLz (E QLA (E QLB a3))))
def QLD:=zM u_X 1836 QkY QLC
def QLE:=zP 1852 QLD
def QLF:=zB ⟨56707206400,1318,7,4899081216,51808125184,u_5,0,0,[]⟩ a3
def QLG:=zM 357913920 1308 QkZ QLF
def QLH:=zP 1852 QLG
def QLI:=zB QaR (E QLa (E QLc (E QLe (E QLn (E QLw (E QLE (E QLH a3))))))) Qvl
def QLJ:=zP 4029 QLI
def QrI:=zR QLJ
def QfS:=zM 4526097 1036 Qlc QO
def QLK:=zP 1324 QfS
def QrJ:=zM 5368729605 292 Qld QO
def QLL:=zP 1324 QrJ
def QLM:=zB ⟨22554169365,1324,8,4299165717,18255003648,u_5,2080,2275,[(4526097,5),(5368729605,5)]⟩ (E QLK (E QLL a3))
def QLN:=zP 3374 QLM
def QLO:=zM 14909496 3084 Qle Qam
def QLP:=zP 3356 QLO
def QLQ:=zM 954204216 3096 Qlf Qam
def QLR:=zP 3356 QLQ
def QLS:=zM 180268 2308 Qlg QO
def QLT:=zP 3356 QLS
def QrK:=zB ⟨1022607420,3356,9,742555676,280051744,Qg,Qk,149666,[(14909496,7),(954204216,7),(180268,5)]⟩ (E QLP (E QLR (E QLT a3)))
def QLU:=zM Qcw 3366 Qlh QrK
def QLV:=zP 3374 QLU
def QLW:=zM 14114165 3342 Qli Qrz
def QLX:=zP 3374 QLW
def QrL:=zM 323747859 1176 Qlj Qam
def QLY:=zP 1464 QrL
def QLZ:=zM Qec 1336 Qlk QfN
def QMa:=zP 1464 QLZ
def QMb:=zM 289669137 1048 Qll QO
def QMc:=zP 1464 QMb
def QMd:=zM 318767123 1168 Qlm QO
def QMe:=zP 1464 QMd
def QrM:=zB ⟨839068800,1170,5,570559488,268509312,u_4,0,0,[]⟩ a3
def QMf:=zM 22554083349 1320 Qln QrM
def QMg:=zP 1464 QMf
def QMh:=zB ⟨QbI,1464,9,4416602133,20671365122,QA,u_9,596789346,[(323747859,7),(Qec,8),(289669137,5),(318767123,5),(22554083349,6)]⟩ (E QLY (E QMa (E QMc (E QMe (E QMg a3)))))
def QMi:=zM QcP 3370 Qlo QMh
def QMj:=zP 3374 QMi
def QMk:=zM u_r 3084 Qlp Qam
def QMl:=zP 3374 QMk
def QMm:=zM QdC 2340 Qlq Qam
def QMn:=zP 3374 QMm
def QMo:=zB ⟨56922430837,3374,11,4299299925,52623130912,Qd,u_3,39267473506,[(22554169365,9),(Qcw,10),(14114165,10),(QcP,10),(u_r,7),(QdC,7)]⟩ (E QLN (E QLV (E QLX (E QMj (E QMl (E QMn a3))))))
def QMp:=zP 4030 QMo
def QrN:=zR QMp
abbrev QF:List Nat:=[63,4032,258048,16515072,QcE,QcF,QdX,QcG,QdY,QcH,u_6]
def QMq:=zP 2359 QpU
def QMr:=zB ⟨47994555180,2359,10,5033330700,42961224480,Qlr,32,32,[(47256357676,10)]⟩ (E QMq a3)
def QMs:=zP 1436 QrL
def QMt:=zM QbF 1308 Qls j_A
def QMu:=zP 1436 QMt
def QMv:=zM u_D 1428 Qlt QbU
def QMw:=zP 1436 QMv
def QMx:=zP 1436 QfS
def QMy:=zB ⟨u_w,1436,9,121638933,270360578,QA,QH,9574498,[(323747859,7),(QbF,8),(u_D,8),(4526097,5)]⟩ (E QMs (E QMu (E QMw (E QMx a3))))
def QMz:=zP 1438 QMy
def QMA:=zB ⟨392000983,1438,10,121640021,270360962,Qd,32,32,[(u_w,10)]⟩ (E QMz a3)
def QfT:=zB ⟨58888249344,1456,7,4932632576,53955616768,QE,0,0,[]⟩ a3
def QMB:=zM 32212377630 1441 Qlu QfT
def QMC:=zP 1457 QMB
def QMD:=zM 32715694080 1456 (V 18514581339) QfT
def QME:=zP 1457 QMD
def QrO:=zB ⟨805309488,1027,4,536874000,268435488,255,0,0,[]⟩ a3
def QMF:=zM Qby 289 Qlv QrO
def QMG:=zP 1457 QMF
def QMH:=zM u_M 304 Qlw QrO
def QMI:=zP 1457 QMH
def QMJ:=zM 436314138 1169 QeW QrM
def QMK:=zP 1457 QMJ
def QrP:=zB ⟨u_b,1457,9,4529881116,QdO,QA,u_9,596789345,[(32212377630,8),(32715694080,8),(Qby,5),(u_M,5),(436314138,6)]⟩ (E QMC (E QME (E QMG (E QMI (E QMK a3)))))
def QML:=zM QbJ 1381 Qlx QrP
def QMM:=zP 3429 QML
def QMN:=zB ⟨59978772535,3429,10,4949413909,55029358626,Qd,32,32,[(QbJ,10)]⟩ (E QMM a3)
def QMO:=zP 1716 Qdh
def QMP:=zB ⟨29444126400,1716,9,184587328,29259539072,Qg,32,32,[(453097152,9)]⟩ (E QMO a3)
def QMQ:=zB ⟨QdB,1830,8,4295005277,26843628288,Qg,0,0,[]⟩ a3
def QMR:=zP 1838 QMQ
def QMS:=zB ⟨16357848000,486,8,4546662464,11811185536,QA,0,0,[]⟩ a3
def QMT:=zM 31146116957 1834 Qly QMS
def QMU:=zP 1838 QMT
def QMV:=zP 1838 QfS
def QMW:=zM 5368709445 290 Qlz QO
def QMX:=zP 1838 QMW
def QMY:=zP 1838 QrJ
def QMZ:=zB ⟨31146235741,1838,10,u_F,Qea,Qd,u_9,630610017,[(QdB,9),(31146116957,9),(4526097,5),(5368709445,5),(5368729605,5)]⟩ (E QMR (E QMU (E QMV (E QMX (E QMY a3)))))
def QNa:=zM 855846963 3220 QlA Qdh
def QNb:=zP 3476 QNa
def QfU:=zB ⟨922972215,3476,9,654446613,268525602,Qar,32,32,[(855846963,9)]⟩ (E QNb a3)
def QNc:=zM QbL 1798 QlB j_A
def QNd:=zP 1927 QNc
def QrQ:=zB ⟨738380588,775,7,738363404,17184,QbH,0,0,[]⟩ a3
def QNe:=zM 385877463 1411 QlC QrQ
def QNf:=zP 1927 QNe
def QNg:=zM 452986587 1667 QlD QrQ
def QNh:=zP 1927 QNg
def QfV:=zM u_D 1413 QlE QbU
def QNi:=zP 1927 QfV
def QfW:=zB ⟨520222687,1927,10,251696221,268526466,Qq,QH,9054370,[(QbL,8),(385877463,8),(452986587,8),(u_D,8)]⟩ (E QNd (E QNf (E QNh (E QNi a3))))
def QNj:=zP 3465 QeG
def QrR:=zB ⟨16506942,3465,9,4358172,12148770,Qar,32,32,[(15974460,9)]⟩ (E QNj a3)
def QNk:=zP 3723 QrD
def QNl:=zB ⟨15711995,3723,10,4365401,11346594,Qd,32,32,[(u_I,10)]⟩ (E QNk a3)
def QNm:=zP 3859 Qqe
def QNn:=zM QbL 1810 QlF QfN
def QNo:=zP 3859 QNn
def QNp:=zP 3859 QfE
def QNq:=zM 889409589 3345 QlG Qqf
def QNr:=zP 3859 QNq
def QNs:=zB ⟨1023663997,3859,10,755145821,268518176,QeQ,QH,9054370,[(237177,8),(QbL,8),(220533,8),(889409589,8)]⟩ (E QNm (E QNo (E QNp (E QNr a3))))
def QNt:=zP 1940 Qdh
def QNu:=zB ⟨520222656,1940,9,251696192,268526464,Qab,32,32,[(453097152,9)]⟩ (E QNt a3)
abbrev QNv:List (QI (Qf 6) QF):=[Qa 1466015417685 4383048789 h9 QF (V 0x56425285e3c60d86c05262263a609a5e82d68e244a15c744) QMr,Qa 1443114602496 274882105344 h9 QF (V 640789364357276748) Qi,Qa 1465657675776 1103806599168 h9 QF (V 0x8e48a68285de5a852644c40e) Qi,Qa 1580939965888 1443230651456 h9 QF (V 2475596341544) QMA,Qa 3642146381173 68723809365 h9 QF (V 0x66471274c6066807e68948ce78880236941730b38506811615700a096) QMN,Qa 1443109098816 1374389539904 h9 QF (V 0x1640a60e82cc20e2504463ca) Qah,Qa 3092388436800 343597553728 h9 QF (V 0x1a47923246241e77d534964f2698573cb6d12a689440870e) QMP,Qa 2024011061056 1997164024896 h9 QF (V 2477777379624) QMZ,Qa 2130303905823 1305670094877 h9 QF (V 0x240661671250a834e44f40e6246687437266a5) QfU,Qa 2130303907807 1030792189021 h9 QF (V 442604584941807335) QfW,Qa 3779585638455 2267746926613 h9 QF (V 0x3e43653a64284695520c0) QrR,Qa 3779585641975 2542624836693 h9 QF (V 0x3243654284693e65540c2248) QNl,Qa 3780494192695 3367908806677 h9 QF (V 118252828394947305) Qqj,Qa 4192911495037 1718741896285 h9 QF (V 0x3243a64293e746828b6006827056c3744) QNs,Qa 2130303780831 206158431325 h9 QF (V 0x1a41e62272682a53243673a83e54266006426836c4701) QNu,Qa 2130303780831 481036338269 h9 QF (V 0x240671681250a630634944a4073886246437657276a6) QfU,Qa 2130303780831 755914245213 h9 QF (V (Nat.lor (Nat.shiftLeft 0x240661681250a730634844a40738 64) 10818884867839911555)) QfU,Qa 2130303907807 1580548002909 h9 QF (V 0x6247276656a66e83064093473883ca103) QfW,Qa 3779585641920 343601581120 h9 QF (V 0x3e43653a94284665525170c604708b10a148) QrR,Qa 3779585863735 3504697643029 h9 QF (V 0x6e47266657696a88528947d38d78163cc40e0c0102) Qqm,Qa 4191888334717 1168231275613 h9 QF (V 0x3243663a74294681c820928b02406708f12816962464f683729768) Qrn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QNw:N a9 (B 4031) 14 (B 4031):=QJ 4031 6 QF (Ql QF) QNv (by decide +kernel) (by decide +kernel)
abbrev QR:List Nat:=[QcT,QcU,QcV,QcW,QcX,QbM,QbN,QbO,QbP,QbQ,u_3]
def QNx:=zM 31625054016 1840 QlH QeG
def QNy:=zP 1841 QNx
def QNz:=zB ⟨31625054045,1841,9,4513072221,27111981824,QD,32,32,[(31625054016,9)]⟩ (E QNy a3)
def QNA:=zM QbL 1812 (V 7653877338) Qdh
def QNB:=zP 1813 QNA
def QNC:=zB ⟨486659933,1813,9,218141789,268518144,Qdc,32,32,[(QbL,9)]⟩ (E QNB a3)
def QND:=zP 839 Qao
def QNE:=zP 839 QaX
def QrS:=zM Qcz 260 (V 2953742) j_2
def QNF:=zP 839 QrS
def QrT:=zB ⟨u_h,839,9,QcN,44023431968,Qg,Qk,153762,[(QcK,7),(Qcy,7),(Qcz,4)]⟩ (E QND (E QNE (E QNF a3)))
def QNG:=zP 967 QrT
def QNH:=zB ⟨50466061295,967,10,QcN,46170923938,Qe,32,32,[(u_h,10)]⟩ (E QNG a3)
def QNI:=zP 855 QrT
def QNJ:=zB ⟨49073544045,855,10,5050112077,44023431968,QaA,32,32,[(u_h,10)]⟩ (E QNI a3)
def QNK:=zM u_b 1829 QlI QrP
def QNL:=zP 1893 QNK
def QNM:=zB ⟨33806217247,1893,10,4546662429,29259554818,Qe,32,32,[(u_b,10)]⟩ (E QNL a3)
def QNN:=zM QdK 1302 QlJ j_a
def QNO:=zP 1303 QNN
def QNP:=zB ⟨22900987221,1303,9,4378858581,18522128640,Qar,32,32,[(QdK,9)]⟩ (E QNO a3)
def QNQ:=zM 58902408576 3358 QlK QqF
def QNR:=zP 3359 QNQ
def QrU:=zB ⟨58902408630,3359,11,4936829972,53965578658,QeX,32,32,[(58902408576,11)]⟩ (E QNR a3)
abbrev QNS:List (QI (Qf 6) QR):=[Qa 2410550395205 2340757176389 h9 QR (V 0x7697246a515e1000862e0286) QC,Qa 2624225067776 141733953536 h9 QR (V 0x8e98a68255e158f50946540e388) Qi,Qa 2632815035648 279172875264 h9 QR (V 0x8e98a58265e558a510466408) Qi,Qa 2694018290509 2546915643469 h9 QR (V 0x1a97a56260242616cf22582968c0a42a98a570e124) QNz,Qa 2694018290509 2684354596941 h9 QR (V 0x1a932562602422138968f08325e3e96e50e42a042171e124) QNC,Qa 2696165782479 416611864653 h9 QR (V 156755102159974) QNH,Qa 2414845362761 2199023255625 h9 QR (V 0x4693a54245e150958315e086100) Qak,Qa 2891588043072 554050781248 h9 QR (V 0x8e98a58275de586512467408392) Qi,Qa 3260961642333 u_F h9 QR (V 570073078922895460) QqC,Qa 3793748022093 485549445197 h9 QR (V 0x8e91682e54667640db01809a) QNJ,Qa 3800291161299 3504743650385 h9 QR (V 0x6697266246e56a888d7818478293043ca3a60c60a4) QNM,Qa 3801381684500 1584910042132 h9 QR (V 552027843670462500) QNP,Qa 2621003829824 2199023292480 h9 QR (V 0x4693a54265e150958f15e08610c) Qak,Qa 3441426432320 2340841062464 h9 QR (V 0x7697286a515e1180862e02a5) QC,Qa 4292240332608 1104028931136 h9 QR (V 570073078922897000) QqG,Qa 4386047872308 73622752276 h9 QR (V 0x7e94e60683671e56648e25d015c4562ca74450e09a) QrU]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QNT:N a9 (B 4063) 14 (B 4063):=QJ 4063 6 QR (Ql QR) QNS (by decide +kernel) (by decide +kernel)
abbrev QK:List Nat:=[QcT,QcU,QcV,QcW,QcY,QbM,QbN,QbO,QbP,QbQ,u_3]
def QNU:=zM QdP 1173 QlL Qba
def QNV:=zP 1429 QNU
def QNW:=zM u_l 260 (V 38137557518) j_2
def QNX:=zP 1429 QNW
def QNY:=zM 28353495066 1169 QlM Qbo
def QNZ:=zP 1429 QNY
def QOa:=zB ⟨u_b,1429,9,4529881116,QdO,QA,Qk,145761,[(QdP,8),(u_l,4),(28353495066,6)]⟩ (E QNV (E QNX (E QNZ a3)))
def QOb:=zM u_b 1844 QlN QOa
def QOc:=zP 1908 QOb
def QOd:=zB ⟨33806217247,1908,10,4546662429,29259554818,Qe,32,32,[(u_b,10)]⟩ (E QOc a3)
def QOe:=zM 357913920 1294 QlO QrF
def QOf:=zP 1423 QOe
def QOg:=zB ⟨15179328,2636,7,4365376,10813952,QE,0,0,[]⟩ a3
def QOh:=zM 323749075 1163 QlP QOg
def QOi:=zP 1423 QOh
def QOj:=zP 1423 QfV
def QOk:=zB ⟨392000983,1423,10,121640021,270360962,Qd,Qk,u_g,[(357913920,8),(323749075,8),(u_D,8)]⟩ (E QOf (E QOi (E QOj a3)))
def QOl:=zM 443129882 1173 QlQ j_a
def QOm:=zP 1429 QOl
def QOn:=zB ⟨511303710,1429,9,239108124,272195586,QA,32,32,[(443129882,9)]⟩ (E QOm a3)
def QOo:=zM u_z 332 QlR QaX
def QOp:=zP 492 QOo
def QOq:=zM u_k 424 QlS QaX
def QOr:=zP 492 QOq
def QOs:=zB ⟨49392315264,902,7,4295133184,45097182080,QbH,0,0,[]⟩ a3
def QOt:=zM 20724920320 236 QlT QOs
def QOu:=zP 492 QOt
def QOv:=zB ⟨25088061440,492,9,4416606208,20671455232,QD,Qk,137378,[(u_z,7),(u_k,7),(20724920320,8)]⟩ (E QOp (E QOr (E QOu a3)))
def QOw:=zP 1551 QqQ
def QOx:=zB ⟨443131546,1551,9,172000280,271131266,Qab,32,32,[(443129882,9)]⟩ (E QOw a3)
def QOy:=zP 2355 QpX
def QOz:=zB ⟨47983020844,2355,9,5033330700,42949690144,Qar,32,32,[(u_C,9)]⟩ (E QOy a3)
def QOA:=zM u_h 2854 QlU QrK
def QOB:=zP 2870 QOA
def QOC:=zB ⟨49073544045,2870,10,5050112077,44023431968,QaA,32,32,[(u_h,10)]⟩ (E QOB a3)
def QOD:=zM 15267324814 423 QlV QrA
def QOE:=zP 1447 QOD
def QOF:=zP 1447 QfB
def QOG:=zP 1447 QfC
def QOH:=zP 1447 Qql
def QOI:=zB ⟨QdD,1447,10,4529882140,28185813890,Qe,QH,9853345,[(15267324814,9),(402654720,4),(436207642,5),(u_M,5)]⟩ (E QOE (E QOF (E QOG (E QOH a3))))
def QOJ:=zP 1447 QfV
def QOK:=zM 7633633735 419 QlW QbU
def QOL:=zP 1447 QOK
def QOM:=zB ⟨58888252800,1446,8,4932635648,53955617152,Qg,0,0,[]⟩ a3
def QON:=zM QcQ 1446 QlX QOM
def QOO:=zP 1447 QON
def QOP:=zM 318768320 1154 QlY QO
def QOQ:=zP 1447 QOP
def QOR:=zB ⟨25082033623,1447,10,4412413013,20669620610,Qd,QH,9836706,[(u_D,8),(7633633735,8),(QcQ,9),(318768320,5)]⟩ (E QOJ (E QOL (E QOO (E QOQ a3))))
def QOS:=zM 57982283190 3365 QlZ Qrr
def QOT:=zP 3373 QOS
def QrV:=zB ⟨57996438966,3373,10,4299295764,53697143202,QaA,32,32,[(57982283190,10)]⟩ (E QOT a3)
abbrev QOU:List (QI (Qf 6) QK):=[Qa 1306005603604 1237017691156 h9 QK (V 0x7687246a516408a2e5) QC,Qa 1306475367472 1168767978512 h9 QK (V 0x7687256a416510a08a2e82a8225) QC,Qa 1443411075090 274911461392 h9 QK (V 0x8e88a48265dc58451045940138d) Qi,Qa 3518870061901 3303047954509 h9 QK (V 0x1a831b01a1e53490486682643c30c26da2a942112071e) QbT,Qa 3658490114063 73266139149 h9 QK (V 0x681190180db09a7e98a9366426664728) QOd,Qa 3455603180672 2199056811008 h9 QK (V 0x8e88a58295dc58a52545940739f) Qi,Qa 1305770721670 206259093508 h9 QK (V 0x1680a50e42d920724145a3873e5) Qah,Qa 1993256824855 1992986464277 h9 QK (V 0x6286e83263e61a72961d32142520240e4) QfW,Qa 2130678736278 1580652823572 h9 QK (V 443686421716946980) QOk,Qa 3512326947271 141851361349 h9 QK (V 0x5683d90d86da4e935f05e66052439e0806805a5407106708) QOn,Qa 3993365119424 554168221760 h9 QK (V 0x7284253473883068a95a7) QOv,Qa Qek 1103877899284 h9 QK (V 0x6683691e54e70644226da3e02485540c2) QOx,Qa 1718276587537 1649288413201 h9 QK (V 0x7687246a71640962d8280212) QC,Qa 3386883702802 2199056810000 h9 QK (V 0x8e88a48295dc58452445940139f) Qi,Qa Qek 1310036329492 h9 QK (V 0x3e82698670e56e439c22281608a6844442d68d416274a) QOz,Qa 4077355533653 1859808920661 h9 QK (V 0x287a91a732562415c8e22d644a7440e48692523e76e809a214394) QOC,Qa 4212613001235 3367308890129 h9 QK (V 0x6e88662673e90e48902967cd1d369880c21239e080) QOI,Qa 4212613001235 3917064704017 h9 QK (V 0x6287a63291a70248902967cd1d36a88293a62120a4) QOR,Qa 4283514049856 4383052864 h9 QK (V 0x1e84e63697e706521c5103a281608a2da5e24568d015c29858c41e892106) QrV,Qa 1512130552960 274911462400 h9 QK (V 0x8e88a58265dc58a51045940738d) Qi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QOV:N a9 (B 4079) 14 (B 4079):=QJ 4079 6 QK (Ql QK) QOU (by decide +kernel) (by decide +kernel)
abbrev QG:List Nat:=[QcT,QcU,QcV,QcX,QcY,QbM,QbN,QbO,QbP,QbQ,u_3]
def QOW:=zP 3377 QpY
def QrW:=zB ⟨65431388220,3377,9,5033328668,60398059552,Qg,32,32,[(QcD,9)]⟩ (E QOW a3)
def QOX:=zP 1398 Qrd
def QOY:=zB ⟨25088062912,1398,10,4416607296,20671455616,Qq,32,32,[(25088061440,10)]⟩ (E QOX a3)
def QOZ:=zP 1627 Qdm
def QPa:=zB ⟨460175067,1627,10,188781657,271393410,Qe,32,32,[(u_H,10)]⟩ (E QOZ a3)
def QPb:=zP 1868 Qpx
def QPc:=zB ⟨16240701,1868,9,4362269,11878432,Qab,32,32,[(15974460,9)]⟩ (E QPb a3)
def QPd:=zM 852176000 1174 Qma j_a
def QPe:=zP 1239 QPd
def QPf:=zB ⟨869219571,1239,10,591535185,277684386,Qe,32,33,[(852176000,9)]⟩ (E QPe a3)
def QPg:=zP 1307 j_4
def QPh:=zB ⟨56720624948,1307,9,4903144468,51817480480,Qab,32,32,[(QdU,9)]⟩ (E QPg a3)
def QPi:=zP 2327 QpP
def QPj:=zB ⟨47983020844,2327,9,5033330700,42949690144,Qar,32,32,[(u_C,9)]⟩ (E QPi a3)
abbrev QPk:List (QI (Qf 6) QG):=[Qa 893357723665 824637919249 h9 QG (V 0x7677246a615210008c2d6280210) QC,Qa 1924452130816 274915655680 h9 QG (V 0x8e78a88265d359950d45941c39c) Qi,Qa 3041915113472 2199027453952 h9 QG (V 0x8e78a68295d258c51e44c3a6) Qi,Qa 1993188651027 1718041448465 h9 QG (V 0x3e78666e40e841388d70111939280c6800984568d3759141) QrW,Qa 1993188651027 1992919355409 h9 QG (V 0x1a73260246281d32523e60e46e8296) QbT,Qa 1924196478976 549806149632 h9 QG (V 0x4673a64285d350d59915208c118) Qak,Qa 1718276587537 1649288413201 h9 QG (V 0x7677246a81521000982d6280224) QC,Qa 3045137137664 279177068544 h9 QG (V 0x8e78a98265d45a650e4664293a9) Qi,Qa 4249699700789 4920053781 h9 QG (V 0x7e78d77928948164e906410236640e1e82dd19829a21c) Qrp,Qa 4283514049856 1103894680640 h9 QG (V 353310889861879400) QOY,Qa 962077201472 824637920320 h9 QG (V 0x7677256a615210608c2d6210) QC,Qa 1855817778647 206280066133 h9 QG (V 0x3671d405265642829a1183e55542480c66da324182) QPa,Qa 2130610562194 1580585714704 h9 QG (V 0x1670a60240e51285d350d4815475994593903283ca41c) QPc,Qa 2130627605715 1443163542609 h9 QG (V 0x5e71654662e476804700610a) QPf,Qa 3235185447237 2478196133957 h9 QG (V 0x8e75e51642e64698545480c224e3e089258610028c41e) QfJ,Qa 3235185447237 2615635087429 h9 QG (V 0x8e71644657662e989410240870e2a08520c03c66cc25e) Qrq,Qa 4059903033669 2959316353093 h9 QG (V 0xa71680e91250242122d825e2861a439445a3e0412327) Qro,Qa Qek 1241316852756 h9 QG (V 0x8e75e91647652e88945a010270829a) QPh,Qa Qek 1310036329492 h9 QG (V 0x8672690e53e86e48d42e014845a74281622208a39c684) QPj,Qa 4386047872308 73622752276 h9 QG (V 0x7e74e60653691e86648d45ce1484602da74288e5a011a414282708) QrU,Qa 3853744603136 554134667264 h9 QG (V 0x4673a94285d251e59815e0a011a) Qak]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QPl:N a9 (B 4087) 14 (B 4087):=QJ 4087 6 QG (Ql QG) QPk (by decide +kernel) (by decide +kernel)
abbrev QW:List Nat:=[QcT,QcU,QcW,QcX,QcY,QbM,QbN,QbO,QbP,QbQ,u_3]
def QPm:=zM 124830 1411 Qmb QfT
def QPn:=zP 1427 QPm
def QPo:=zM u_L 1425 Qmc Qrm
def QPp:=zP 1427 QPo
def QPq:=zP 1427 QpZ
def QfX:=zB ⟨562298913,73,3,553648129,8650784,511,0,0,[]⟩ a3
def QPr:=zM 57358 385 Qmd QfX
def QPs:=zP 1427 QPr
def QPt:=zM 436314112 1168 Qme QfX
def QPu:=zP 1427 QPt
def QPv:=zM 469876736 1296 Qmf QfX
def QPw:=zP 1427 QPv
def QPx:=zB ⟨QbK,1427,9,234914844,268526466,QA,u_3,40359057505,[(124830,8),(u_L,8),(99840,4),(57358,4),(436314112,4),(469876736,4)]⟩ (E QPn (E QPp (E QPq (E QPs (E QPu (E QPw a3))))))
def QPy:=zM u_w 1433 Qmg QPx
def QPz:=zP 1435 QPy
def QPA:=zB ⟨392000983,1435,10,121640021,270360962,Qd,32,32,[(u_w,10)]⟩ (E QPz a3)
def QPB:=zM u_x 1827 QeY QaY
def QPC:=zP 1899 QPB
def QPD:=zM QdG 1833 Qmh QaY
def QPE:=zP 1899 QPD
def QPF:=zP 1383 QqX
def QPG:=zP 1383 QqZ
def QPH:=zB ⟨u_Y,1383,9,QbG,20403020162,Qq,2080,2210,[(6123543,7),(u_v,7)]⟩ (E QPF (E QPG a3))
def QPI:=zM u_Y 1387 Qmi QPH
def QPJ:=zP 1899 QPI
def QPK:=zB ⟨12516335,967,9,170061,12346274,Qq,0,0,[]⟩ a3
def QPL:=zM 28998219483 1643 Qmj QPK
def QPM:=zP 1899 QPL
def QPN:=zM 6657600 1610 Qmk Qad
def QPO:=zP 1899 QPN
def QPP:=zB QaS (E QPC (E QPE (E QPJ (E QPM (E QPO a3))))) Qvn
def QPQ:=zP 1803 Qao
def QPR:=zP 1803 Qqi
def QPS:=zM 64440238140 1801 (V 32770707459) Qav
def QPT:=zP 1803 QPS
def QPU:=zB ⟨64440241980,1803,9,4299164700,60141077280,Qg,Qk,u_g,[(QcK,7),(u_G,7),(64440238140,7)]⟩ (E QPQ (E QPR (E QPT a3)))
def QPV:=zP 1931 QPU
def QPW:=zB ⟨66588250046,1931,10,4299164700,62289085346,QaA,32,32,[(64440241980,10)]⟩ (E QPV a3)
def QPX:=zP 1658 Qdm
def QPY:=zB ⟨29451204288,1658,10,188781632,29262422656,Qq,32,32,[(u_H,10)]⟩ (E QPX a3)
abbrev QPZ:List (QI (Qf 6) QW):=[Qa 481036437016 412316894232 h9 QW (V 0x7667246a515008a2cf283209) QC,Qa 481036536880 343597517840 h9 QW (V 0x7667256a415010a08a2d1291210) QC,Qa 893362782244 549755944964 h9 QW (V 0x8e68a48275ce582405) Qi,Qa 3041915113472 2199027453952 h9 QW (V 0x8e68a78295d052744c41239e) Qi,Qa 1030805998900 1030796479508 h9 QW (V 0x1a63270256241ce3540486422503d60ca6c429141710b705) QbT,Qa 481036420372 274877907988 h9 QW (V 0x4663a54245e550858216408a) Qak,Qa 2624225067776 141733953536 h9 QW (V 0x8e68a98255ce5a550844f421389) Qi,Qa 2130678736278 1580652823572 h9 QW (V 226950683188938280) QPA,Qa 3260961642333 u_F h9 QW (V 244969480826818660) QPP,Qa 1443713138724 344201494532 h9 QW (V 0x7667286a414e1242d12a620e) QC,Qa 2637110019584 2199023289344 h9 QW (V 0x8e68a58295d058a52544f4093a1) Qi,Qa 3029027016704 554050785280 h9 QW (V 0x8e68a98275ce5a744c41e392) Qi,Qa 4233337921574 73652109316 h9 QW (V 0x8e67e78698a88245cd56759950114e0e411a2d11cd26629d20e) QPW,Qa 4287877191232 1099666854976 h9 QW (V 245022407736055400) QPY,Qa 962075071040 687194804288 h9 QW (V 0x1660a70e52cf21544c3923c6) Qah]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QQa:N a9 (B 4091) 14 (B 4091):=QJ 4091 6 QW (Ql QW) QPZ (by decide +kernel) (by decide +kernel)
abbrev QX:List Nat:=[QcT,QcV,QcW,QcX,QcY,QbM,QbN,QbO,QbP,QbQ,u_3]
def QQb:=zP 1908 Qre
def QQc:=zB ⟨33806219200,1908,10,4546663488,29259555712,Qe,32,32,[(32715696000,10)]⟩ (E QQb a3)
abbrev QQd:List (QI (Qf 6) QX):=[Qa 481036437016 412316894232 h9 QX (V 0x7657246a614910308f2ca283210) QC,Qa 481036503592 206158596104 h9 QX (V 0x7657266a414910f083291209) QC,Qa 755923683620 549755815940 h9 QX (V 0x8e58a48275c858244b405388) Qi,Qa 1512130552960 274911462400 h9 QX (V 0x8e58a88265c759950d44a41c39c) Qi,Qa 2637110019584 2199023289344 h9 QX (V 0x8e58a68295c958f52144a3a6) Qi,Qa 3742476916544 1104024736832 h9 QX (V 33362923644520) QQc,Qa 1306005603604 1237017691156 h9 QX (V 0x7657246a81481020a82ca2a8224) QC,Qa 1306274040100 206762412036 h9 QX (V 0x7657286a41481242a5) QC,Qa 3528684733846 1310065689620 h9 QX (V 0x3e58696e40e840789f70111938868244a8df759141) QrW,Qa 3528684733846 3509088945172 h9 QX (V 0x1a532902462835f2483e00c26da422) QbT,Qa 4283514049856 4383052864 h9 QX (V 0x1e54e63677e906850e09a2ca5d04568e215c28658c41289e118) QrV,Qa 1305770721670 137539616772 h9 QX (V 0x4653a44285c750159914811a) Qak,Qa 2632815035648 279172875264 h9 QX (V 0x8e58a98265c85a650e44a4293a9) Qi,Qa 2629593797696 2473901167680 h9 QX (V 0x1650a90e62ca22225044639e3cc) Qah,Qa 2891588043072 554050781248 h9 QX (V 0x8e58a98275c85a744641e392) Qi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QQe:N a9 (B 4093) 14 (B 4093):=QJ 4093 6 QX (Ql QX) QQd (by decide +kernel) (by decide +kernel)
abbrev Qaa:List Nat:=[QcU,QcV,QcW,QcX,QcY,QbM,QbN,QbO,QbP,QbQ,u_3]
def QQf:=zP 1798 QaX
def QQg:=zM u_Q 1286 Qmn QaX
def QQh:=zP 1798 QQg
def QQi:=zP 1798 j_2
def QQj:=zP 1798 QrS
def QQk:=zB ⟨u_t,1798,8,4295134208,60129624832,QE,QH,9586785,[(Qcy,7),(u_Q,7),(u_8,4),(Qcz,4)]⟩ (E QQf (E QQh (E QQi (E QQj a3))))
def QQl:=zP 1926 QQk
def QQm:=zB ⟨66572251008,1926,9,4295134208,62277116800,QbC,32,32,[(u_t,9)]⟩ (E QQl a3)
def QQn:=zP 1390 QfK
def QQo:=zB ⟨u_Y,1390,10,QbG,20403020162,Qq,32,32,[(u_i,10)]⟩ (E QQn a3)
abbrev QQp:List (QI (Qf 6) Qaa):=[Qa 481036503592 206158596104 h9 Qaa (V 0x7647266a511108b2c328f209) QC,Qa 481036536880 343597517840 h9 Qaa (V 0x7647256a610b091210) QC,Qa 755923683620 549755815940 h9 Qaa (V 0x8e48a58275c558b505442408385) Qi,Qa 1581387033778 1581118524432 h9 Qaa (V 0x1a43260256281c12453d10cb6dd284) QbT,Qa 481036387084 412316893196 h9 Qaa (V 0x1640a50e62e524e466) Qah,Qa 2594160443440 2199023386640 h9 Qaa (V 0x8e48a68295c55915244443a6) Qi,Qa 1306274040100 206762412036 h9 Qaa (V 0x7647286a512408b2a5) QC,Qa 1306475367472 1168767978512 h9 Qaa (V 0x7647256a810b0a4225) QC,Qa 3242703504140 141733953548 h9 Qaa (V 0x8e47e78668a98252c21d424e2a5443355426) QQm,Qa 3252369577301 QbG h9 Qaa (V 28233755212535785) QQo,Qa 1306240485538 69289904128 h9 Qaa (V 0x4643a54285c150759908b11d) Qak,Qa 893362782244 549755944964 h9 Qaa (V 0x8e48a68275c559150544240e385) Qi,Qa 1443411075090 274911461392 h9 Qaa (V 0x8e48a88265c159950d44441c39c) Qi,Qa 1443444637716 1374456643604 h9 Qaa (V 0x1640a60e82c421025c4663da) Qah]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QQq:N a9 (B 4094) 14 (B 4094):=QJ 4094 6 Qaa (Ql Qaa) QQp (by decide +kernel) (by decide +kernel)
abbrev QB:List Nat:=[63,4032,258048,16515072,QcE,QcF,QdW,QdX,QcG,QdY,QcH,u_6]
def QQr:=zP 1359 QeI
def QQs:=zB ⟨22554170709,1359,9,QbG,18255003904,Qab,32,32,[(22554170688,9)]⟩ (E QQr a3)
def QQt:=zP 1799 Qad
def QQu:=zP 1799 Qfx
def QQv:=zP 1799 Qj
def QQw:=zP 1799 QeD
def QQx:=zP 1799 Qfy
def Qdn:=zB ⟨249660,1799,8,166940,82720,QE,u_9,613566561,[(u_e,7),(u_f,7),(2340,4),(2600,4),(u_q,4)]⟩ (E QQt (E QQu (E QQv (E QQw (E QQx a3)))))
def QQy:=zP 1863 Qdn
def QQz:=zB ⟨253821,1863,9,171101,82720,QbC,32,32,[(249660,9)]⟩ (E QQy a3)
def QQA:=zP 1485 QeB
def QQB:=zP 1485 Qqu
def QQC:=zB ⟨u_i,1485,8,4299165717,20403019778,QD,2080,2340,[(QcJ,4),(Qbx,4)]⟩ (E QQA (E QQB a3))
def QQD:=zM u_x 1955 QeY QQC
def QQE:=zP 1971 QQD
def QQF:=zP 1493 QeB
def QQG:=zP 1493 Qbb
def QQH:=zB ⟨QbJ,1493,8,4412411925,20669620226,QA,2080,2276,[(QcJ,4),(20719861779,5)]⟩ (E QQF (E QQG a3))
def QQI:=zM u_b 1969 Qmo QQH
def QQJ:=zP 1971 QQI
def QQK:=zM 99840 1538 Qmp Qj
def QQL:=zP 1971 QQK
def QQM:=zM u_l 800 Qmq Qj
def QQN:=zP 1971 QQM
def QQO:=zM u_W 1682 Qmr QbW
def QQP:=zP 1971 QQO
def QQQ:=zM 469878528 1810 Qms QbW
def QQR:=zP 1971 QQQ
def Qbp:=zB ⟨QcR,1241,6,54525969,20670316546,QE,0,0,[]⟩ a3
def QQS:=zM 369190294 1427 Qmt Qbp
def QQT:=zP 1971 QQS
def QQU:=zB Qag (E QQE (E QQJ (E QQL (E QQN (E QQP (E QQR (E QQT a3))))))) Qvr
def QQV:=zM u_T 1529 Qmy QQU
def QQW:=zP 1531 QQV
def QQX:=zB ⟨25088062935,1531,11,4416607317,20671455618,Qbc,32,32,[(u_T,11)]⟩ (E QQW a3)
def QQY:=zM QdM 1138 Qmz Qad
def QQZ:=zP 1267 QQY
def QbX:=zB ⟨839068800,1174,5,570559488,268509312,u_4,0,0,[]⟩ a3
def QRa:=zM 5591061 1356 QmA QbX
def QRb:=zP 1358 QRa
def QeM:=zB ⟨5592405,1358,7,4199509,1392896,QE,32,33,[(5591061,6)]⟩ (E QRb a3)
def QRc:=zM 25081937943 1265 QmB QeM
def QRd:=zP 1267 QRc
def QRe:=zM 335545600 1042 QmC Qj
def QRf:=zP 1267 QRe
def QRg:=zM 5368709440 98 QmD Qj
def QRh:=zP 1267 QRg
def QRi:=zM 335545620 1043 QmE QP
def QRj:=zP 1267 QRi
def QRk:=zM 5368709445 99 QmF QP
def QRl:=zP 1267 QRk
def QRm:=zM 5452595520 114 QmG QP
def QRn:=zP 1267 QRm
def QRo:=zP 1267 Qqx
def QRp:=zB Qey (E QQZ (E QRd (E QRf (E QRh (E QRj (E QRl (E QRn (E QRo a3)))))))) Qvs
def QRq:=zP 1779 QRp
def QRr:=zB ⟨33806092255,1779,10,4546626653,29259465602,Qe,32,32,[(QdL,10)]⟩ (E QRq a3)
def QRs:=zM 30541987840 828 QmI QeC
def QRt:=zP 892 QRs
def QRu:=zB ⟨31632773120,892,9,4517302272,27115470848,Qg,32,32,[(30541987840,9)]⟩ (E QRt a3)
def QRv:=zP 1374 QeI
def QRw:=zB ⟨QcS,1374,9,4383052864,18523439360,Qab,32,32,[(22554170688,9)]⟩ (E QRv a3)
def QfY:=zB ⟨u_J,1686,7,704809984,268509824,QE,0,0,[]⟩ a3
def QRx:=zP 1687 QfY
def QRy:=zP 1687 QeD
def QRz:=zP 1687 Qfy
def QRA:=zP 1687 Qfz
def QRB:=zP 1687 QP
def QRC:=zM 199728 1031 QmJ QP
def QRD:=zP 1687 QRC
def QrX:=zM 671091240 531 (V 4576219) QP
def QRE:=zP 1687 QrX
def QrY:=zM 805309488 1043 QmK QP
def QRF:=zP 1687 QrY
def QRG:=zB Qez (E QRx (E QRy (E QRz (E QRA (E QRB (E QRD (E QRE (E QRF a3)))))))) Qvt
def QRH:=zM u_c 3223 QmM QRG
def QRI:=zP 3479 QRH
def QRJ:=zB ⟨1040445374,3479,10,771918876,268526498,Qe,32,32,[(u_c,10)]⟩ (E QRI a3)
def QRK:=zM u_r 3145 QmN Qad
def QRL:=zP 3417 QRK
def QRM:=zM u_y 3337 (V 24932319382) QQ
def QRN:=zP 3417 QRM
def QRO:=zM u_d 2305 (V 5606543886) Qj
def QRP:=zP 3417 QRO
def QRQ:=zM 4526080 1096 QmO Qj
def QRR:=zP 3417 QRQ
def QRS:=zM u_Z 3080 QmP Qj
def QRT:=zP 3417 QRS
def QRU:=zM u_o 2369 QmQ QP
def QRV:=zP 3417 QRU
def QRW:=zM 200753 3137 QmR QP
def QRX:=zP 3417 QRW
def QRY:=zM u_z 1368 QmS QbW
def QRZ:=zP 3417 QRY
def QSa:=zB QeA (E QRL (E QRN (E QRP (E QRR (E QRT (E QRV (E QRX (E QRZ a3)))))))) Qvu
def QSb:=zP 3419 QSa
def QSc:=zB ⟨903306613,3419,10,625089621,278216992,Qq,32,32,[(903303221,10)]⟩ (E QSb a3)
def QSd:=zM QcL 3123 QmU QfA
def QSe:=zP 3635 QSd
def QrZ:=zB ⟨Qej,3635,9,5033167900,60397978400,Qg,32,32,[(QcL,9)]⟩ (E QSe a3)
def QSf:=zM QcK 803 QmV QQ
def QSg:=zP 1843 QSf
def QSh:=zP 1843 QeD
def QSi:=zP 1843 Qfz
def QSj:=zP 1843 QpL
def QSk:=zM 3380 1283 (V 16778) QeJ
def QSl:=zP 1843 QSk
def QSm:=zM 603982116 275 QmW QP
def QSn:=zP 1843 QSm
def QSo:=zP 1843 QrX
def QSp:=zP 1843 QrY
def Qsa:=zB ⟨Qej,1843,9,5033167900,60397978400,Qg,u_u,160842844100962,[(QcK,7),(2600,4),(u_K,4),(u_8,4),(3380,5),(603982116,5),(671091240,5),(805309488,5)]⟩ (E QSg (E QSh (E QSi (E QSj (E QSl (E QSn (E QSo (E QSp a3))))))))
def QSq:=zM u_c 3733 QmX Qsa
def QSr:=zP 3741 QSq
def Qsb:=zB ⟨988524218,3741,10,709004312,279519906,Qd,32,32,[(u_c,10)]⟩ (E QSr a3)
def QSs:=zP 3863 Qrs
def QSt:=zB ⟨1040445374,3863,10,771918876,268526498,Qe,32,32,[(u_c,10)]⟩ (E QSs a3)
def Qsc:=zM QdN 1392 QmY QQ
def QSu:=zP 3443 Qsc
def QSv:=zM 56720621568 3376 QmZ QQ
def QSw:=zP 3443 QSv
def QfZ:=zB ⟨u_r,1101,5,4329489,8716320,u_4,0,0,[]⟩ a3
def QSx:=zM QdM 1362 Qna QfZ
def QSy:=zP 3411 QSx
def QSz:=zM Qcx 2371 Qnb QfZ
def QSA:=zP 3411 QSz
def QSB:=zM Qeh 3331 Qnc QfZ
def QSC:=zP 3411 QSB
def QSD:=zB ⟨Qed,3411,8,4915727445,52881785120,QD,Qk,u_g,[(QdM,6),(Qcx,6),(Qeh,6)]⟩ (E QSy (E QSA (E QSC a3)))
def QSE:=zM 903089525 3411 Qnd QSD
def QSF:=zP 3443 QSE
def Qsd:=zM 289669120 1104 Qne Qj
def QSG:=zP 3443 Qsd
def Qse:=zM 340787200 1296 Qnf Qj
def QSH:=zP 3443 Qse
def QSI:=zM Qbw 3088 Qng Qj
def QSJ:=zP 3443 QSI
def Qsf:=zM Qbx 1312 Qnh Qj
def QSK:=zP 3443 Qsf
def QSL:=zB QaT (E QSu (E QSw (E QSF (E QSG (E QSH (E QSJ (E QSK a3))))))) Qvw
def QSM:=zP 3571 QSL
def QSN:=zP 1523 Qsc
def QSO:=zM u_k 1456 Qnk QQ
def QSP:=zP 1523 QSO
def QSQ:=zP 1523 Qsd
def QSR:=zM 306708480 1168 Qnl Qj
def QSS:=zP 1523 QSR
def QST:=zP 1523 Qse
def QSU:=zP 1523 Qsf
def QSV:=zM u_j 1378 Qnm QbW
def QSW:=zP 1523 QSV
def QSX:=zB ⟨11811160779,707,3,73,11811160706,262143,0,0,[]⟩ a3
def QSY:=zM u_U 451 Qnn QSX
def QSZ:=zP 1523 QSY
def QTa:=zB QV (E QSN (E QSP (E QSQ (E QSS (E QST (E QSU (E QSW (E QSZ a3)))))))) QvB
def QTb:=zP 3571 QTa
def QTc:=zB ⟨59992968695,3571,11,4953476181,55039492514,Qan,2080,2080,[(57811406197,11),(u_S,11)]⟩ (E QSM (E QTb a3))
def QTd:=zM u_E 1812 Qnu QQ
def QTe:=zP 3863 QTd
def QTf:=zM u_A 3348 Qnv QQ
def QTg:=zP 3863 QTf
def Qsg:=zM u_s 3591 Qnw QeK
def QTh:=zP 3863 Qsg
def QTi:=zM 886050100 3347 Qnx QeK
def QTj:=zP 3863 QTi
def Qsh:=zM 954207800 3603 Qny QeK
def QTk:=zP 3863 Qsh
def QTl:=zB ⟨Qcv,3863,10,742558748,280052512,Qe,u_9,579479779,[(u_E,7),(u_A,7),(u_s,8),(886050100,8),(954207800,8)]⟩ (E QTe (E QTg (E QTh (E QTj (E QTk a3)))))
def QTm:=zP 3991 QTl
def QTn:=zM 443129856 1684 Qnz QQ
def QTo:=zP 3735 QTn
def QTp:=zM 852172800 3220 QnA QQ
def QTq:=zP 3735 QTp
def QTr:=zP 3735 Qsg
def QTs:=zP 3735 Qsh
def QTt:=zM 817892352 3090 QnB QeJ
def QTu:=zP 3735 QTt
def QTv:=zB ⟨2860,771,4,2060,800,511,0,0,[]⟩ a3
def QTw:=zM 409042944 1556 QnC QTv
def QTx:=zP 3735 QTw
def QTy:=zB QaU (E QTo (E QTq (E QTr (E QTs (E QTu (E QTx a3)))))) QvD
def QTz:=zP 3991 QTy
def QTA:=zB ⟨1056698302,3991,11,776113180,280585122,Qan,2080,2080,[(Qcv,11),(988524218,11)]⟩ (E QTm (E QTz a3))
def QTB:=zP 1907 Qsa
def QTC:=zB ⟨66521665405,1907,10,5049945181,61471720224,Qq,32,32,[(Qej,10)]⟩ (E QTB a3)
def QTD:=zP 1870 QeC
def QTE:=zB ⟨u_X,1870,9,4299199552,Qea,QD,32,32,[(Qeb,9)]⟩ (E QTD a3)
def QTF:=zM QbE 2851 QnF QfY
def QTG:=zP 2983 QTF
def QTH:=zM 47983020800 2854 QnG QfY
def QTI:=zP 2983 QTH
def QTJ:=zM 704817834 2695 QnH QeM
def QTK:=zP 2983 QTJ
def QTL:=zM Qeg 933 QnI QeM
def QTM:=zP 2983 QTL
def QTN:=zM 637689894 2437 QnJ QbX
def QTO:=zP 2983 QTN
def QTP:=zM 704645802 2691 QnK QbX
def QTQ:=zP 2983 QTP
def QTR:=zM 15267323904 932 QnL QbX
def QTS:=zP 2983 QTR
def QTT:=zM 41439725952 2466 QnM QbX
def QTU:=zP 2983 QTT
def QTV:=zB ⟨50164067246,2983,10,5066885132,45097182114,Qd,u_u,160842843302050,[(QbE,8),(47983020800,8),(704817834,8),(Qeg,8),(637689894,6),(704645802,6),(15267323904,6),(41439725952,6)]⟩ (E QTG (E QTI (E QTK (E QTM (E QTO (E QTQ (E QTS (E QTU a3))))))))
def QTW:=zP 2991 QTV
def QTX:=zB ⟨50176125870,2991,11,5066885132,45109240738,QeX,32,32,[(50164067246,11)]⟩ (E QTW a3)
def QTY:=zM u_L 1429 QnN QeM
def QTZ:=zP 1461 QTY
def QUa:=zM u_l 292 QnO Qj
def QUb:=zP 1461 QUa
def QUc:=zM Qby 293 QnP QP
def QUd:=zP 1461 QUc
def QUe:=zM u_M 308 QnQ QP
def QUf:=zP 1461 QUe
def QUg:=zM 436314138 1173 QeW QbX
def QUh:=zP 1461 QUg
def QUi:=zB ⟨25082032128,1508,6,4412411904,20669620224,QE,0,0,[]⟩ a3
def QUj:=zM QdP 1205 QnR QUi
def QUk:=zP 1461 QUj
def QUl:=zB QN (E QTZ (E QUb (E QUd (E QUf (E QUh (E QUk a3)))))) QvJ
def QUm:=zP 3509 QUl
def QUn:=zB ⟨67612434494,3509,10,5066883100,62545551394,Qd,32,32,[(u_b,10)]⟩ (E QUm a3)
def QUo:=zM 886050100 3339 Qoa Qdn
def QUp:=zP 3403 QUo
def QUq:=zM 357827904 1354 Qob Qad
def QUr:=zP 3403 QUq
def QUs:=zM u_m 3145 Qoc Qad
def QUt:=zP 3403 QUs
def Qsi:=zB ⟨903089525,3403,9,624954453,278135072,QD,Qk,141472,[(886050100,9),(357827904,7),(u_m,7)]⟩ (E QUp (E QUr (E QUt a3)))
def QUu:=zM u_I 3659 Qod Qsi
def QUv:=zP 3787 QUu
def QUw:=zM u_p 2707 Qoe Qdn
def QUx:=zP 2739 QUw
def QUy:=zM u_O 691 QeR Qdi
def QUz:=zP 2739 QUy
def QUA:=zM QcM 2227 QeS Qdi
def QUB:=zP 2739 QUA
def QUC:=zB ⟨63250108090,2739,9,704646168,62545461922,Qg,Qk,137312,[(u_p,9),(u_O,8),(QcM,8)]⟩ (E QUx (E QUz (E QUB a3)))
def Qsj:=zM 15445690 3723 QeT QUC
def QUD:=zP 3787 Qsj
def QUE:=zB ⟨15711995,3787,10,4365401,11346594,Qd,2080,2080,[(u_I,10),(15445690,10)]⟩ (E QUv (E QUD a3))
def QUF:=zP 1807 Qdn
def QUG:=zP 1807 QQ
def QUH:=zP 1807 Qdi
def QUI:=zM u_Z 1036 Qof Qj
def QUJ:=zP 1807 QUI
def Qga:=zB ⟨15978300,1807,9,4361244,11617056,QA,QH,9836704,[(249660,9),(u_y,7),(u_P,8),(u_Z,4)]⟩ (E QUF (E QUG (E QUH (E QUJ a3))))
def QUK:=zM 906194358 3478 QeV Qga
def QUL:=zP 3542 QUK
def QUM:=zM 872631604 3350 Qog Qdn
def QUN:=zP 3414 QUM
def Qsk:=zB ⟨738380588,791,7,738363404,17184,QbH,0,0,[]⟩ a3
def QUO:=zM 220533 3398 Qoh Qsk
def QUP:=zP 3414 QUO
def QUQ:=zM 889409589 3412 Qoi Qsk
def QUR:=zP 3414 QUQ
def QUS:=zM 2405 2370 Qoj QP
def QUT:=zP 3414 QUS
def QUU:=zM u_o 2372 Qok QP
def QUV:=zP 3414 QUU
def QUW:=zM 200753 3140 Qol QP
def QUX:=zP 3414 QUW
def QUY:=zM 822083633 3152 Qom QP
def QUZ:=zP 3414 QUY
def QVa:=zB ⟨889412981,3414,9,620895317,268517664,Qdc,u_6,2513169422432,[(872631604,9),(220533,8),(889409589,8),(2405,5),(u_o,5),(200753,5),(822083633,5)]⟩ (E QUN (E QUP (E QUR (E QUT (E QUV (E QUX (E QUZ a3)))))))
def QVb:=zP 3542 QVa
def QVc:=zB ⟨922975735,3542,10,654449749,268525986,Qq,2080,2080,[(906194358,10),(889412981,10)]⟩ (E QUL (E QVb a3))
def QVd:=zM QdI 3505 QeU Qga
def QVe:=zP 3569 QVd
def QVf:=zM Qed 3441 Qon Qsi
def QVg:=zP 3569 QVf
def QVh:=zB ⟨59978550775,3569,10,4949281877,55029268898,Qe,2080,2080,[(QdI,10),(Qed,10)]⟩ (E QVe (E QVg a3))
def QVi:=zP 3663 Qrx
def QVj:=zP 3663 QfP
def QVk:=zM QdQ 1614 Qoo Qbp
def QVl:=zP 3663 QVk
def QVm:=zM 52626395185 3149 Qop Qbp
def QVn:=zP 3663 QVm
def QVo:=zM QdR 3597 Qoq Qbp
def QVp:=zP 3663 QVo
def QVq:=zM QdS 3598 Qor Qbp
def QVr:=zP 3663 QVq
def QVs:=zB ⟨20719939603,1237,6,50335761,20669603842,QE,0,0,[]⟩ a3
def Qsl:=zM 60144225848 3595 Qos QVs
def QVt:=zP 3663 Qsl
def QVu:=zP 3659 Qsl
def QVv:=zP 3659 QfQ
def QVw:=zB ⟨61218229881,3659,7,4197465,61214032416,Qg,2080,2208,[(60144225848,7),(QdT,5)]⟩ (E QVu (E QVv a3))
def QVx:=zP 3663 QVw
def QVy:=zP 1753 Qbp
def QVz:=zM 28360310810 1689 Qot Qbp
def QVA:=zP 1753 QVz
def QVB:=zP 1753 QeL
def QVC:=zB ⟨29451091995,1753,7,188743705,29262348290,Qg,Qk,137248,[(QcR,7),(28360310810,7),(29444014107,6)]⟩ (E QVy (E QVA (E QVB a3)))
def QVD:=zM 61218459705 3661 Qou QVC
def QVE:=zP 3663 QVD
def QVF:=zP 3663 Qrv
def QVG:=zP 3663 QfQ
def QVH:=zP 3663 Qrw
def QVI:=zM 60129545784 3587 Qov Qbb
def QVJ:=zP 3663 QVI
def QVK:=zM 60129771576 3589 Qow Qbb
def QVL:=zP 3663 QVK
def QVM:=zM 60129775104 3590 Qox Qbb
def QVN:=zP 3663 QVM
def QVO:=zB Qc (E QVi (E QVj (E QVl (E QVn (E QVp (E QVr (E QVt (E QVx (E QVE (E QVF (E QVG (E QVH (E QVJ (E QVL (E QVN a3))))))))))))))) Qwf
def QVP:=zP 3679 QVO
def QVQ:=zB ⟨62174764665,3679,11,692231257,61482533408,Qbc,32,32,[(61218463353,11)]⟩ (E QVP a3)
def QVR:=zM 15978300 3851 Qpn Qga
def QVS:=zP 3979 QVR
def QVT:=zP 3979 Qsj
def QVU:=zB ⟨16510910,3979,10,4361244,12149666,Qq,2080,2080,[(15978300,10),(15445690,10)]⟩ (E QVS (E QVT a3))
abbrev QVV:List (QI (Qf 6) QB):=[Qa 1443114603861 274882106453 h9 QB (V 32825313318) QQs,Qa 1443461420373 1374473426005 h9 QB (V 0x16408c0c61182e620e24e29a18c4683903da41c318) QQz,Qa 1605635933655 73136079957 h9 QB (V 59732899562276) QQX,Qa 1855433062107 1305674290265 h9 QB (V 0x2271d528f1838257d385588d7810a405210c6a86566cf71060c) QRr,Qa 2680059754983 137439090757 h9 QB (V 0x8a64297245a578830b60648784e3d16cb54d802385680501) QRu,Qa 3573426638132 274882235412 h9 QB (V 0x8a941770559128b7a831160449718b826394682) QRw,Qa 3711757938102 3436611505172 h9 QB (V 0x2661ce2822da3e54014590e815c6e9) QRJ,Qa 3917025353337 2267747097689 h9 QB (V (Nat.lor (Nat.shiftLeft 67396740098944959298 64) 9739111810307606052)) QSc,Qa QdZ 2886218189848 h9 QB (V 0x2288256a90a725084d6d10cf28488170510f2cf8c774f150) QrZ,Qa 3986718171194 3299243884568 h9 QB (V 33339267257000) Qsb,Qa 3986718174848 1649976445952 h9 QB (V 0x1e50652695570cb3d16dd2e71692a8128) Qsb,Qa QdZ 1786706562072 h9 QB (V 0x2298256a70a82458416c30c428b88770510b2d18cd74f150) QrZ,Qa 4124175486780 550494178332 h9 QB (V 0x3664083da4421e825c2c40690dd667) QSt,Qa 4191904325501 2199027620957 h9 QB (V 0x4e65e74a45285a97e88d57a48298a704814900608a10b1ce2cf18c21029165174360c68f709) QTc,Qa 4261648003006 1100283546652 h9 QB (V 352778741297878440) QTA,Qa 1855878969051 1649452029017 h9 QB (V 0x8e584d8877818191640cc1060982e825021c7676cf71060c68f) QTC,Qa 3161096121262 137439119372 h9 QB (V 0x8667a78a982554848958b50724e18f29120d3c2303405381) QTE,Qa 3210500303790 3165391063052 h9 QB (V 112523435730793) QTX,Qa 3769739993142 3578345422868 h9 QB (V 0x86588d8c18193e844439c0e909d6e6) QUn,Qa 3779585641975 2542624836693 h9 QB (V 0x3654284693e63245540c2248) QUE,Qa 3780494196160 1443763461184 h9 QB (V 28453783165108260) QVc,Qa 3839549767735 3372203638805 h9 QB (V 136553171918684580) QVh,Qa 3917981654649 692231257 h9 QB (V 147853871302824) QVQ,Qa 4260623814590 2748783266844 h9 QB (V 244665956607882345) QVU]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QVW:N a9 (B 4095) 14 (B 4095):=QJ 4095 6 QB (Ql QB) QVV (by decide +kernel) (by decide +kernel)
abbrev Qgb:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qgc:a1 a9 h9 63631614882 QeZ 0 0 14 []=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QeN:(m4 QeZ 0 0 14 [] a9 (i8 a9 h9 [] Y)).all (fun s=>Qgb.any (fun m=>s.ws.map J.tt==B m))=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:b9 a9 14:=Td Qgc Qcj QeN (E Qpo (E Qpq (E Qpr (E Qpu (E Qpw (E Qpz (E QwQ (E QpC (E QpD (E QpG (E QpI (E QpJ (E QpK (E QpO (E QpQ (E QpS (E QpV (E Qqa (E Qqb (E Qqc (E QBr (E Qqn (E Qqo (E Qqp (E Qqq (E Qqs (E Qqt (E Qqy (E QqN (E QqR (E Qra (E Qrb (E Qrf (E Qrl (E QJW (E Qry (E QrB (E QrC (E QrE (E QrI (E QrN (E QNw (E QNT (E QOV (E QPl (E QQa (E QQe (E QQq (E QVW a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev K3:List (Nat×Nat):=[]
abbrev x8:Nat:=5087861853
lemma Bl:x8≠0/\x8≠a9:=by decide +kernel
lemma Sk:u8 (Cf.map (fun p=>(x8:ℕ).testBit (6*p.1.val+p.2.val)))=x8:=by decide +kernel
lemma Tq:k5 K3 a9=a9:=by decide +kernel
lemma Ta:k5 K3 x8=h9&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:(D6 a9).image (k5 K3)=D6 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5087861853:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 a9 (D6 a9) (f2 w7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Uj i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f2 w7 i=0
      . exact Or.inl hx0
      . by_cases hx1:f2 w7 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tl Ch (Nat.le_of_not_lt h))
 have hfin:f2 (F5 C.gates w7) C.output=x8:=by
  rw [← Sk,f2,Ts,List.map_map]
  congr 1;unfold w7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J3 (nu2:=1) (Tt x8 C.gates hF Bl.1 Bl.2 12 w7 (D6 a9) Ch We hinv C.output hfin) hs (by rw [Qp];exact hN)
 have moved:=Ap K3 a9 x8 14 1 (D6 a9) hb
 rw [Tq,Ta,Sz] at moved
 exact Th moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xh (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5087861853:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124878__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,11]⟩,⟨.or,[2,12]⟩,⟨.or,[6,12]⟩,⟨.and,[1,14]⟩,⟨.or,[0,10]⟩,⟨.or,[8,16]⟩,⟨.and,[13,17]⟩,⟨.or,[4,18]⟩,⟨.or,[2,16]⟩,⟨.or,[7,19]⟩,⟨.or,[15,20]⟩,⟨.and,[20,21]⟩,⟨.not,[23]⟩,⟨.or,[19,22]⟩,⟨.and,[24,25]⟩],26⟩
theorem Wu:PEqualNP.MetaComplexity.FanInTwo S7:=by
 intro g hg
 simp only [S7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124878__k15_aux
open PEqualNP.Outside.V_meta_124878__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124878__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S7, Wu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xh C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
