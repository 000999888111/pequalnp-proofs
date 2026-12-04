import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124966__k15_aux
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
def h9:ℕ:=19102182053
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

abbrev QA:=19092482721
abbrev QE:=34359738367
abbrev QN:=51539607600
abbrev QX:=1048575
abbrev QY:=8521760
abbrev u_5:=133152
abbrev u_6:=68719476735
abbrev u_7:=34905131040
abbrev u_8:=2233928386592
abbrev u_9:=19092482213
abbrev u_a:=545392672
abbrev u_b:=587345955
abbrev u_c:=53435433009
abbrev u_d:=54760836339
abbrev u_e:=53435436145
abbrev u_f:=21474836500
abbrev u_g:=38168166435
abbrev u_h:=19058919457
abbrev u_i:=145635
abbrev u_j:=50331651
abbrev u_k:=59055803895
abbrev u_l:=15477411
abbrev u_m:=35433482304
abbrev u_n:=178923
abbrev u_o:=139298
abbrev u_p:=57797509173
abbrev u_q:=184550091
abbrev u_r:=26843547225
abbrev u_s:=2181570690
abbrev u_t:=27917395584
abbrev u_u:=27262977625
abbrev u_v:=318768339
abbrev u_w:=318844947
abbrev u_x:=191406
abbrev u_y:=51539610624
abbrev u_z:=53435633713
abbrev u_A:=53687296050
abbrev u_B:=52613352561
abbrev u_C:=721599211
abbrev u_D:=419432025
abbrev u_E:=23991418902
abbrev u_F:=771943342
abbrev u_G:=956305017
abbrev u_H:=50164067200
abbrev u_I:=65431146300
abbrev u_J:=32715573120
abbrev u_K:=57982062006
abbrev u_L:=44711283264
abbrev u_M:=1090785345
abbrev u_N:=4363141380
abbrev u_O:=8726282760
abbrev u_P:=17452565520
abbrev u_Q:=142971416741920
abbrev u_R:=721423083
abbrev u_S:=822083633
abbrev u_T:=234881934
abbrev u_U:=65498255229
abbrev u_V:=67612184510
abbrev u_W:=11811205824
abbrev u_X:=61069299200
abbrev u_Y:=13958644557
abbrev u_Z:=369100182
abbrev Qbl:=906194358
abbrev Qbm:=56706990132
abbrev Qbn:=335544340
abbrev Qbo:=855850227
abbrev Qbp:=285212689
abbrev Qbq:=67612438400
abbrev Qbr:=58888249344
abbrev Qbs:=32212379550
abbrev Qbt:=58888249398
abbrev Qbu:=55616679987
abbrev Qbv:=38168309795
abbrev Qbw:=20719939584
abbrev Qbx:=38168309760
abbrev Qby:=37581109440
abbrev Qbz:=1056964608
abbrev QbA:=67645734912
abbrev QbB:=69810262081
abbrev QbC:=139620524162
abbrev QbD:=279241048324
abbrev QbE:=558482096648
abbrev QbF:=1116964193296
abbrev QbG:=25769805312
abbrev QbH:=19327353984
abbrev QbI:=23622321558
abbrev QbJ:=23622410262
abbrev QbK:=19327426560
abbrev QbL:=20401095891
abbrev QbM:=137438957504
abbrev QbN:=274878164992
abbrev QbO:=1100568592384
abbrev QbP:=2266668990464
abbrev QcE:=41876093415
abbrev QcF:=31625052189
abbrev QcG:=27263080025
abbrev QcH:=37580966115
abbrev QcI:=21206926720
abbrev QcJ:=57797512565
abbrev QcK:=18018738212
abbrev QcL:=56707203124
abbrev QcM:=31625054045
abbrev QcN:=20719861779
abbrev QcO:=37581107235
abbrev QcP:=62159588985
abbrev QcQ:=51254590400
abbrev QcR:=19058917409
abbrev QcS:=55616474355
abbrev QcT:=20719862976
abbrev QcU:=25082032151
abbrev QcV:=18522046977
abbrev QcW:=1125899906842623
abbrev QcX:=68719476799
abbrev QcY:=549772328960
abbrev Qdy:=585610922974906400
abbrev Qdz:=41439879206
abbrev QdA:=41875933671
abbrev QdB:=42530242599
abbrev QdC:=35433482337
abbrev QdD:=46892318763
abbrev QdE:=29444015835
abbrev QdF:=28353496730
abbrev QdG:=28991141595
abbrev QdH:=44023585385
abbrev QdI:=47982840620
abbrev QdJ:=19092471841
abbrev QdK:=58888028214
abbrev QdL:=46892494891
abbrev QdM:=67612434494
abbrev QdN:=64424513340
abbrev QdO:=20401172499
abbrev QdP:=65431146240
abbrev QdQ:=52613553265
abbrev QdR:=18253613089
abbrev QdS:=35987128320
abbrev QdT:=62159588928
abbrev QdU:=34376516688
abbrev QdV:=56908320117
abbrev QdW:=18253613221
abbrev QdX:=40802190674
abbrev QdY:=17481867904
abbrev QdZ:=25081939415
abbrev Qea:=33806217247
abbrev Qeb:=32715573150
abbrev Qec:=68987912704
abbrev Qed:=154618822660
abbrev Qee:=60129545784
abbrev Qef:=21474837780
abbrev Qeg:=27917395610
abbrev Qeh:=61203287673
abbrev Qei:=53435436096
abbrev Qej:=11995710144
abbrev Qek:=23991509014
lemma Qcp:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma Qel:Y.Nodup:=by decide +kernel
theorem QqC {m u v k:Nat} (e:U [] m m (B u) (B v)=true) (h:O m (B v) k):O m (B u) k:=X e h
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
 (ok:f3 m k 14 (B p)=true := by decide +kernel):N a9 (B p) 14 (B p):=f9 Qcp Qel ok h
def QcZ {α:Type} (l:List α) (f:α→Bool) : List ℕ → ℕ → Prop
 | [],i=>(l.drop i).all f=true
 | n::ns,i=>(zS l i n).all f=true ∧ QcZ l f ns (i+n)
theorem Qfg {α:Type} (l:List α) (f:α→Bool) (ns:List ℕ) (i:ℕ)
 (h:QcZ l f ns i):(l.drop i).all f=true:=by
 induction ns generalizing i with
 | nil=>exact h
 | cons n ns ih=>exact l4 h.1 (ih (i+n) h.2)
theorem Qc {α:Type} {l:List α} {f:α→Bool} (ns:List ℕ) (h:QcZ l f ns 0):l.all f=true:=Qfg l f ns 0 h
theorem zJ (d:zD) (k:ℕ) (l:List (Bool×g6)) (h:(zG d (k+2) l).all (zF d (k+2))=true)
 (t:l.all (fun p=>!s5 d.t p.2.ws)=true := by decide +kernel):l.all (zF d (k+3))=true:=
 Ao d.m d.t d.n d.pair d.gd k l t h
def Qgh (a:Nat) (ws:List J):List J:=(ws.zipIdx.filter (fun w=>a.testBit w.2)).map Prod.fst
def QR (d:zD) (tags:List Nat):List (Bool×g6):=
 let w:=i8 d.m d.t d.ls (B d.p)
 tags.map fun i=>let s:=Qgh i w;(true,⟨0,d.bi-e6 s,s⟩)
theorem Qz (d:zD) (r:List Nat) (s:List (Bool×g6))
 (h:s.all (zF d d.k)=true) (ok:zL d r=s := by decide +kernel):zH d r:=by
 unfold zH;rw [ok];exact h

def zqO (gT:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (gT&&&M) k 1 (j8 M A)
def zqN (gT:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (gT&&&M) 1 0 zs S
theorem Qsk {gT:Nat} {M K:ℕ} {A:List ℕ} (h:zqN gT M A K []) :
  zqO gT M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def QbQ (gT:Nat) (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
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
theorem Qsl {gT:Nat} (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  QbQ gT M target f m60 h i K lanes e A =
   (Qda gT M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Qsm {gT:Nat} {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Qda gT M target e m60 f i K lanes=true) :
  QbQ gT M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Qsl,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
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
theorem Qsn {gT:Nat} {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:QbQ gT M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  zqN gT M A K req:=by
 unfold QbQ at zp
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
theorem Qso {gT:Nat} {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:QbQ gT M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req:=by
 have zv:=za;unfold QbQ at za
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
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Qsn zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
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
theorem Qsp {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:Qda gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req :=
 Qso (Qsm j) hL i
theorem Qsq {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Qda gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqO gT M A K :=
 Qsk (Qsp j hL i)

theorem Qd {m d p q k t:Nat} (s:List (Nat×Nat)) (h:O d (B q) k)
 (v:k5 s m=d ∧ k5 s (t&&&m)=h9&&&d ∧ (K4 m (B p)).all (fun x=>(K4 d (B q)).contains (k5 s x))=true):
 zqO t m (B p) k:=by
 intro hb;obtain ⟨md,tt,av⟩:=v
 have moved:=Ap s m (t&&&m) k 1 (j8 m (B p)) hb
 rw [md,tt] at moved;apply h;apply B6 moved
 intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp av _ (Aj.mpr hx)))
theorem Qay (d:zD) (hs:∀ x ∈ d.ls,zqO d.t x.1 (B d.p) (x.2-1))
 (w:zH d []) (v:Qda d.t d.m d.t d.n d.pair d.gd d.bi d.k d.ls=true := by decide +kernel):
 zqO d.t d.m (B d.p) d.k:=Qsq v hs (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using w)
lemma Qfh {m e z:Nat} (sub:m&&&e=m) (b:Bool) (a:Finset Nat)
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
 obtain ⟨w,hw,hs⟩:=Qfh sub b a f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx)) hg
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
lemma QeW {m e t:Nat} (sub:m&&&e=m) (zs:List Nat):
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
def Qh (d:Nat):=2^(36+d)-1
def Qaz (v:Nat):=h9+68719476736*v
lemma Qgi (d y:Nat) (hy:y&&&a9=h9):
 ∃ j<2^d,y&&&Qh d=Qaz j:=by
 rw [Tz,Nat.and_two_pow_sub_one_eq_mod] at hy
 change y % 68719476736=h9 at hy
 unfold Qh Qaz
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
 change ∃ j<2^d,y % (68719476736*2^d)=h9+68719476736*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
 refine ⟨y % (68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
structure Ql (e:Nat) (u:List Nat) where
 m:Nat
 val:Nat
 ref:∀ y zs,y&&&m=val → zs.length≤14 → ¬i1 (e3 e) (e9 e) y 1 zs u.toFinset
 sub:m&&&e=m
def Qa {e dst p k:Nat} (m t goal:Nat) (u:List Nat) (ss:List (Nat×Nat)) (h:¬j3 (e3 dst) (e9 dst) (goal&&&dst) k 1 (j8 dst (B p)))
 (valid:m&&&e=m ∧ t≠0 ∧ t≠m ∧ 14≤k+(u.toFinset.filter (fun w=>e8 m w=true)).card ∧
  k5 ss m=dst ∧ k5 ss t=goal&&&dst ∧ (K4 m u).all (fun x=>(K4 dst (B p)).contains (k5 ss x))=true := by decide +kernel):
 Ql e u:=by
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
theorem Qk (a d:Nat) (u:List Nat) (f:Nat→Nat)
 (cuts:List (Ql (Qh d) u))
 (v:a9&&&Qh d=a9 ∧ (B a).all (fun w=>f (w&&&a9)&&&a9==w&&&a9)=true ∧
 (j8 a9 (B a)).image f=u.toFinset)
 (all:(List.range (2^d)).all (fun j=>cuts.any (fun c=>Qaz j&&&c.m==c.val))=true):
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
 obtain ⟨y,vs,hy,hl,trace⟩:=QeW v.1 zs 1 s f (m7 tr) ok
 rw [eq,v.2.2] at trace
 have ey:h9&&&a9=h9:=Bk.2.2;rw [ey] at hy
 obtain ⟨j,hj,ee⟩:=Qgi d y hy
 obtain ⟨c,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))
 have h:y&&&c.m=c.val:=by
  have g:=beq_iff_eq.mp hit
  rw [←ee,Nat.and_assoc,Nat.and_comm (Qh d) c.m,c.sub] at g
  exact g
 exact c.ref y vs h (by omega) trace

def Qi (u:List Nat) (w:Nat):Nat:=(u.find? (fun x=>land x a9==w)).getD w

abbrev QJ:=9223372036854775807
abbrev Qsr:=(V 0x45b8d815c32102264b3497c604a)
abbrev Qss:=(V 0x74544314064b349046)
abbrev Qst:=(V 0x74544414064035c058)
abbrev Qsu:=(V 0x15d11b0d801c2dd29825c19b)
abbrev QD:=72057594037927935
abbrev Qsv:=(V 0x6d162370564b0d002204a24d19f)
abbrev QZ:=1152921504606846975
abbrev Qfi:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev Qsw:=(V 0x7458d114b60178d0076477cc046)
abbrev QqD:=(V 0x7458d160178d0197cc)
abbrev QqE:=(V 127912742033293)
abbrev QqF:=(V 0x74544114064b347046)
abbrev QqG:=(V 0x745441140640340058)
abbrev QG:=18446744073709551615
abbrev QaG:zD:=⟨u_C,726,10,570436257,151162954,QG,u_Q,165310716319971,[(u_i,7),(u_b,7),(u_n,9),(u_R,9),(u_o,4),(2275,5),(2665,5),(587202595,5)]⟩
abbrev Qfj:=zL QaG []
abbrev Qgj:=zS Qfj 0 1
abbrev Qgk:=zG QaG 9 Qgj
abbrev QM:=0x7ffffffffffffffffffffffff
abbrev QqH:=(V 0xc43d074b6ca64760668825c)
abbrev QqI:=(V 0x7458d114b60178d0076427ce048)
abbrev QqJ:=(V 0x74560164046331f35e14b007046)
abbrev Qgb:=(V 0x74560164046331f35e)
abbrev QqK:=(V 50379314274712)
abbrev QqL:=(V 0x74546314b5cb60131f78d0074996470464c6)
abbrev QqM:=(V 0x74b0c43d06ca25c64700230e60819a)
abbrev QqN:=(V 0x7454418c414060431f7a202264b3477ca046)
abbrev QqO:=(V 127912790460322)
abbrev QqP:=(V 0x7458c41406047a202264b7ca046)
abbrev QqQ:=(V 0x74546314b64035e046)
abbrev QqR:=(V 523902130477981784)
abbrev QqS:=(V 0x8c42c27402a071e19a)
abbrev QqT:=(V 0x7456a36117058c181f78d8992c221f18e281)
abbrev QqU:=(V 0x74560170264046331f42035e14b007108046)
abbrev QqV:=(V 0x74560170264046331f42035e11a)
abbrev QqW:=(V 0x7458c41406047a2022)
abbrev QqX:=(V 0x7454448c160431078d)
abbrev QqY:=(V 523902129420760973)
abbrev QqZ:=(V 0x74544114264b347048)
abbrev Qra:=(V 0x74544114264234205a)
abbrev Qrb:=(V 0x74544414264235c05a)
abbrev Qgc:=(Nat.lor (Nat.shiftLeft 2342443691899625602 64) Qdy)
abbrev Qrc:=0x28a28a28a28a28a259658e39218e38e1
abbrev QK:zD:=⟨59978776055,1526,13,u_9,40886293842,Qfi,Qgc,Qrc,[(922975735,12),(QcE,10),(42530402343,10),(38168312035,10),(58888252854,12),(u_d,9),(u_e,10),(u_p,10),(Qdz,8),(QdA,8),(QdB,8),(52613349425,5),(204850,5),(36507361314,5),(2275,5),(2470,5),(587202595,5),(637534246,5),(u_S,5),(872415284,5),(QdC,5)]⟩
abbrev Qem:=QR QK [255]
abbrev Qgl:=zS Qem 0 1
abbrev Qen:=zG QK 12 Qgl
abbrev Qgm:=zS Qen 0 1
abbrev Qgn:=zG QK 11 Qgm
abbrev Qgo:=zS Qen 3 1
abbrev Qgp:=zG QK 11 Qgo
abbrev Qrd:=(V 155133422391364)
abbrev Qre:=(V 0x8d115d2dd7cc35e0581c0019198)
abbrev Qrf:=(V 0x7598d815960178001964d7cc051)
abbrev Qrg:=(V 0x2d98d815c28188019f)
abbrev Qrh:=(V 0x7598d815c61f02264d7cc050)
abbrev Qri:=(V 0x2d98d815d29f89e11818178001d)
abbrev Qrj:=(V 0x1591010df00d2dc2812621907196e3611)
abbrev Qrk:=(V 0x64b62371d74504601e12315e7ca7a234932141b443)
abbrev Qrl:=(V 0x8c42c27402a071e686)
abbrev Qrm:=(V 0x15c1160d00222d929324d19f7176d1623)
abbrev QaA:=18014398509481983
abbrev Qrn:=(V 128187771000738)
abbrev Qro:=(V 0x7498ca14761b79c019)
abbrev Qrp:=(V 0x74944f8db60a31079c)
abbrev Qrq:=(V 0x76262371e8c4785880)
abbrev Qrr:=(V 129906110146439)
abbrev Qrs:=(V 129906177230725)
abbrev Qrt:=(V 0x7628ca15c61f7870196477c6046)
abbrev Qru:=(V 0x15c8d82d988028119f)
abbrev Qrv:=(V 0x8c47c388044a34940615c05b118)
abbrev Qrw:=(V 0x8c47c388244a349408142061120)
abbrev Qrx:=(V 0x8c444a2dc16288240829a120780306198)
abbrev Qry:=(V 0x8c44432c214089c41b29a11879c3211a001c)
abbrev Qrz:=(V 0x8c444a1622dc7c13471d988240812029a780306198)
abbrev QrA:=(V 0x8c47c188244a347408142120)
abbrev QrB:=(V 0x8c47c188245040e142120)
abbrev QrC:=(V 595456016153371016)
abbrev Qeo:=36028797018963967
abbrev QrD:=(V 0x8c44501622dc7c11d988240e12029a780198)
abbrev Qaa:=0x7ffffffffffffffffffffff
abbrev QrE:=(V 0x8c47c388244a34940815c05b11a)
abbrev Qep:=0xffffffffffffffffffffffffffffffffffff
abbrev QrF:=(V 19107588685842)
abbrev QrG:=(V 0x8d07ce88d44434240114206010e)
abbrev QrH:=(V 0x8d07d188d444345401)
abbrev QrI:=(V 0x4508c42e215c40e8822a011a30e79c19a01d)
abbrev QrJ:=(V 155063572898207)
abbrev QrK:=(V 0x10a0c80890071817226e06a161f799)
abbrev QrL:=(V 310902612404086656)
abbrev QrM:=(V 0x74585f6c12477a260418a)
abbrev QrN:=(V 0x74b2c58606c82427a260a184)
abbrev QrO:=(V 0x8e17db80388915e0580801062c91dc206)
abbrev QrP:=(V 0x46176215e30360441b)
abbrev QrQ:=(V 0x8e145b2c97e135d1c9318)
abbrev QrR:=(V 0x8e14432c97e13451c97a230418a)
abbrev QrS:=(V 0x45b8d815c4038803213497c604a64b)
abbrev QrT:=(V 0x8c44411402c07ca3470461c07a230a022184)
abbrev QrU:=(V 154238804959620)
abbrev QrV:=(V 0x8c444a2e27823081a0)
abbrev QrW:=(V 0x8c42c21407a21a0022)
abbrev QrX:=(V 0x8c44412c51407a231f184022)
abbrev QrY:=(V 0x8c44412c27457a231f1a0604)
abbrev QrZ:=(V 0x1030430052a11e22201a32de8897e1)
abbrev Qsa:=(V 0x4032818827053a121f6a345b2d9349)
abbrev Qsb:=(V 0x8c37c488045b35c41814904a106)
abbrev Qsc:=(V 0x4438c42c214041b89c29a11832179c1a001c)
abbrev Qsd:=(V 0x1030052a12201a32de889)
abbrev Qse:=(V 0x8ca4442e27c63401de301)
abbrev Qsf:=(V 0x8ca4442e27c63401de7893031a1)
abbrev Qsg:=(V 0x8ca7492c78506cf24d7a261019f)
abbrev Qgq:=(V 0x2831812421c042131f3e035e11b0190da0588827998487d8)
abbrev Qgr:=(V 0x8c345b2c97c1359780318)
abbrev Qgs:=(V 0x8c345b2c97c135978231a188)
abbrev Qgt:=(V 0x8c34412c514082139f20309e7db3591dd058)
abbrev Qgu:=(V 0x8c37422c081b21825e)
abbrev Qgv:=(V 154170035048840)
abbrev QaH:zD:=⟨51254397935,2546,11,1644169893,49610228042,QM,u_Q,174242051278946,[(48318385005,9),(16357786575,10),(u_q,7),(u_T,7),(QdD,8),(49073356845,8),(585,4),(780,4)]⟩
abbrev Qfk:=zL QaH []
abbrev Qgw:=zS Qfk 0 1
abbrev Qgx:=zG QaH 10 Qgw
abbrev Qgy:=(V 0x8c34442c07e13621de78930a)
abbrev Qgz:=(V 0x40332145b34928119f2d902215c)
abbrev QgA:=(V 0x4033014443402a119f2e21de11b01915c058)
abbrev QaI:zD:=⟨QdE,1266,10,18555601537,10888414298,QJ,u_7,38178273506,[(u_D,8),(u_q,7),(u_r,7),(585,4),(QdF,7),(29444014107,7)]⟩
abbrev Qfl:=zL QaI []
abbrev QgB:=zS Qfl 0 1
abbrev QgC:=zG QaI 9 QgB
abbrev QgD:=0x7fffffffffffffffffffffffffffffffffff
abbrev Qab:zD:=⟨68702703615,3570,13,19092474533,49610229082,QgD,u_8,2854569269346,[(u_U,11),(u_V,12),(u_D,8),(QcF,8),(51254397935,12),(QdE,11),(585,4)]⟩
abbrev Qeq:=QR Qab [255]
abbrev QgE:=zS Qeq 0 1
abbrev Qfm:=zG Qab 12 QgE
abbrev QgF:=zS Qfm 0 1
abbrev QgG:=zG Qab 11 QgF
abbrev QgH:=(V 0x8c47622dc8416df25978262019a)
abbrev QgI:=(V 0x1152968947120db25285a6d805a1d47e065e092216816686)
abbrev QgJ:=(V 0x8c47c178044a347306162)
abbrev QgK:=(V 631766288116810082)
abbrev QgL:=(V 0x8c47c378044a349306162061)
abbrev QgM:=(V 0xd004a02234932119f)
abbrev QgN:=(V 0x10f0d004c00d2a12621de19f)
abbrev QgO:=(V 0x8cf7cc78d443340301149046007)
abbrev QgP:=(V 0x8cf7cc78d461149046007)
abbrev QgQ:=(V 0x8cf7d078d46136231014904a007)
abbrev QgR:=(V 292498341046030744)
abbrev QgS:=(V 0x40f28f11170d3031910056013e12620e36df)
abbrev QgT:=(V 0x10f0d104c00d4213e335e31f2912451de19f)
abbrev QgU:=(V 0x84c6d10d024d8d815c2d902219f04a)
abbrev QgV:=(V (Nat.lor (Nat.shiftLeft 0x6d00d184c24d31160400578518 64) 1446062442018263711))
abbrev QgW:=(V 0x40f29b1982dd1d9103)
abbrev QgX:=(V 0x40f44f29b1982dc1d912101e16205f)
abbrev QgY:=(V 0x40f3214433492831a32c51c512101e15e063)
abbrev QgZ:=(V 0x40f32145b34929b1a32dd1dd10f02215c05b)
abbrev Qha:=(V 0x40328410170530f18300d6113e12620df6e34632c5159)
abbrev Qhb:=(V 0x40332145b34928119f2d902215c623)
abbrev Qhc:=(V 0x10340f29b25c1d92dd)
abbrev Qhd:=(V 0x8c37c478546136230314904a00b)
abbrev Qhe:=(V 0xcf3d084c6d124d1108807052810513457d865d1dd8c674b)
abbrev Qhf:=(V 0xcf1100513457e365d1cb)
abbrev Qhg:=(Nat.lor (Nat.shiftLeft u_s 64) Qdy)
abbrev Qhh:=0x8619659658e38a29659a69a2
abbrev Qf:zD:=⟨64340868859,3315,12,QA,45248386138,Qfi,Qhg,Qhh,[(QdG,10),(45771,6),(u_W,6),(u_t,6),(419534425,7),(62277263418,7),(46892497643,10),(64340868800,10),(QcG,9),(63351009339,9),(721596459,7),(29444124672,7),(QdH,7),(u_X,7),(990101243,11),(63250345658,11)]⟩
abbrev Qer:=QR Qf [255]
abbrev Qhi:=zS Qer 0 1
abbrev Qau:=zG Qf 11 Qhi
abbrev Qhj:=zS Qau 0 1
abbrev Qhk:=zG Qf 10 Qhj
abbrev Qhl:=zS Qau 1 1
abbrev Qhm:=zG Qf 10 Qhl
abbrev Qhn:=zS Qau 2 1
abbrev Qho:=zG Qf 10 Qhn
abbrev Qhp:=zS Qau 3 1
abbrev Qhq:=zG Qf 10 Qhp
abbrev Qhr:=zS Qau 11 1
abbrev Qhs:=zG Qf 10 Qhr
abbrev Qht:=zS Qau 20 1
abbrev Qhu:=zG Qf 10 Qht
abbrev Qhv:=zS Qau 21 1
abbrev Qhw:=zG Qf 10 Qhv
abbrev Qhx:=zS Qau 23 1
abbrev Qhy:=zG Qf 10 Qhx
abbrev Qhz:=(V 0x8897ca8c678b1030431402a11c9)
abbrev QhA:=(V 0x8897c68ca78b11b05815c01d2a11cb2c91a1)
abbrev QhB:=(V 0x8898487c64083e035e2832421c0)
abbrev QhC:=(V 0x3c34041cb3457e365d)
abbrev QhD:=(V 0x74944a8c6603304780)
abbrev QhE:=(V 0x74944a8c8603304782)
abbrev QhF:=(V 0x74945b8c360831a782)
abbrev QhG:=(V 0x1032838827000db24085a6d805a1c27e065e080218818686)
abbrev QhH:=(V 0x8447c17823ca34730825c1d919a)
abbrev QhI:=(V 0x8417c47823c43623202591dc19a)
abbrev QhJ:=(V 74840915865672)
abbrev QhK:=(V 75047074381914)
abbrev QhL:=(V 75047074406496)
abbrev QhM:=(V 0x437c41c26401212a071e089686)
abbrev QhN:=(V 0x8437c17803db359318)
abbrev QhO:=(V 0x8447c17803ca34730625c1d9198)
abbrev QhP:=(V 74840882311238)
abbrev QhQ:=(V 74978321272902)
abbrev QhR:=(V 74840882384984)
abbrev QhS:=(V 75047040827480)
abbrev QhT:=(V 0x11b0610092981de662)
abbrev QhU:=(V 0x7c37893e03423081c0)
abbrev QhV:=(V 0x8437c37893c436230a2401c0)
abbrev QhW:=(V 0x85b7db7893d834930625c1e218a)
abbrev QhX:=(V 0x40f29b10370930e19a002608)
abbrev QhY:=(V 0x40f2a110370930e1a00026082626e1)
abbrev QeX:=0xfffffffffffffffffffff
abbrev QaJ:zD:=⟨31625172829,1395,10,18522046981,13103125848,QeX,u_8,2443359172705,[(31138514781,9),(u_u,9),(u_Y,7),(u_r,7),(27262977600,7),(469878556,7),(30064887580,7)]⟩
abbrev Qfn:=zL QaJ []
abbrev QhZ:=zS Qfn 0 1
abbrev Qia:=zG QaJ 9 QhZ
abbrev Qib:=0xffffffffffffffffffffffffffffffff
abbrev Qic:=(V 0x1200e105f0a240e288)
abbrev Qid:=(V 0x8da7db89c44834940a142043)
abbrev Qie:=(V 0x11a09c01d15928e2101912cd89c81a7998c1)
abbrev Qif:=(V 0x11a09901d15c2a021f1a32e289980179c8da)
abbrev Qig:=(V 0x8da45b2d97c8349882403281705)
abbrev Qih:=(V 0x8da45b2d915c3a121f0a234904a)
abbrev Qii:=(V 0x8da45b2dd15c3a121a0a27da3491dd04a)
abbrev Qij:=(V 0x8da2dc15980e69121008d84e6d12620df)
abbrev Qik:=(V 0x8da45b15c84e0d07c834904a64b)
abbrev QO:=0xffffffffffffffffffffffff
abbrev Qil:=(V 155750968861057)
abbrev Qdc:=0x3fffffffffffffffffffffffffffffffffffff
abbrev Qim:=(V 0x8828437c141a3db359288)
abbrev Qin:=(V 0x8828447c14083ca34729a25c1d9)
abbrev Qio:=(V 0x8828447c140e3ce29a25c1d9)
abbrev Qip:=(V 0x8828417c44203c434229a2591dc)
abbrev Qiq:=(V 129906110171021)
abbrev Qir:=(V 129906143700873)
abbrev QeY:=(V 0x88240328170584e24d6d17c864b)
abbrev Qis:=(V 0x2c28c128e88d111188787002)
abbrev Qit:=(V 0x2c28c128e88d11119a79901d)
abbrev Qiu:=(V 127706583566215)
abbrev Qiv:=(V 127706617120649)
abbrev Qiw:=(V 127706583590797)
abbrev Qix:=(V 127706583639961)
abbrev Qiy:=(V 0xc43d06886ca64774b25c)
abbrev Qiz:=(V 613197874276131464)
abbrev QiA:=(V 0x7424438c161a31b799)
abbrev QiB:=(V 0x74244e8da60431079c)
abbrev QiC:=(V 0x7424608ce60131f78d)
abbrev QiD:=(V 0x7424488e060430a7a2)
abbrev QiE:=(V 0x8821032817057da05b1d965d8c81492dd)
abbrev QiF:=(V 0x8822817057c864b8da)
abbrev QiG:=(V 0x8821034012838600e03df2427da05b3591dc)
abbrev QiH:=(V 0x2422032842c58606da)
abbrev QiI:=(V 0x7424448c160830a78700b)
abbrev QiJ:=(V 0x7424448c360830a78900b)
abbrev QiK:=(V 0x2c28c42a019a79c01d)
abbrev QiL:=(V 0x2423c88606da2844041c534b7e365d)
abbrev QiM:=(V 0x7426ce6886088c485080a79c0d108b00b)
abbrev QiN:=(V 0x7426e06088c378900b)
abbrev QiO:=(V 127706633971612)
abbrev QiP:=(V 127706633996194)
abbrev QiQ:=0x29a69a69a659649a69a18638a2965965
abbrev Qb:zD:=⟨67612438462,3766,13,18018740900,49593697562,Qdc,Qgc,QiQ,[(u_T,8),(u_Z,8),(369188886,8),(u_E,8),(u_F,11),(Qbl,11),(257982,10),(32715696030,12),(u_V,12),(158118,7),(637689894,7),(Qbm,7),(56706993460,9),(872631604,8),(QdI,8),(390,4),(780,4),(24582,4),(100663302,4),(Qbn,4),(u_f,4)]⟩
abbrev Qes:=QR Qb [255]
abbrev QiR:=zS Qes 0 1
abbrev QT:=zG Qb 12 QiR
abbrev QiS:=zS QT 0 1
abbrev QiT:=zG Qb 11 QiS
abbrev QiU:=zS QT 1 1
abbrev QiV:=zG Qb 11 QiU
abbrev QiW:=zS QT 2 1
abbrev QiX:=zG Qb 11 QiW
abbrev QiY:=zS QT 3 1
abbrev Qfo:=zG Qb 11 QiY
abbrev QiZ:=zS Qfo 13 1
abbrev Qja:=zG Qb 10 QiZ
abbrev Qjb:=zS QT 5 1
abbrev Qjc:=zG Qb 11 Qjb
abbrev Qjd:=zS QT 6 1
abbrev Qet:=zG Qb 11 Qjd
abbrev Qje:=zS Qet 0 1
abbrev Qjf:=zG Qb 10 Qje
abbrev Qjg:=zS Qet 1 1
abbrev Qjh:=zG Qb 10 Qjg
abbrev Qji:=zS QT 7 1
abbrev Qjj:=zG Qb 11 Qji
abbrev Qjk:=zS QT 8 1
abbrev Qeu:=zG Qb 11 Qjk
abbrev Qjl:=zS Qeu 9 1
abbrev Qjm:=zG Qb 10 Qjl
abbrev Qjn:=zS Qeu 12 1
abbrev Qjo:=zG Qb 10 Qjn
abbrev Qjp:=zS QT 10 1
abbrev Qjq:=zG Qb 11 Qjp
abbrev Qjr:=zS QT 12 1
abbrev Qfp:=zG Qb 11 Qjr
abbrev Qjs:=zS Qfp 10 1
abbrev Qjt:=zG Qb 10 Qjs
abbrev Qju:=zS QT 13 1
abbrev Qev:=zG Qb 11 Qju
abbrev Qjv:=zS Qev 1 1
abbrev Qjw:=zG Qb 10 Qjv
abbrev Qjx:=zS Qev 5 1
abbrev Qjy:=zG Qb 10 Qjx
abbrev Qjz:=zS QT 14 1
abbrev Qfq:=zG Qb 11 Qjz
abbrev QjA:=zS Qfq 9 1
abbrev QjB:=zG Qb 10 QjA
abbrev QjC:=zS QT 18 1
abbrev Qfr:=zG Qb 11 QjC
abbrev QjD:=zS Qfr 6 1
abbrev QjE:=zG Qb 10 QjD
abbrev QjF:=(V 41672938466127890)
abbrev QjG:=(V 0xce04c11000d85a7d889c7996e02421cd29018c)
abbrev QjH:=(V 0x1088897070e06df05a)
abbrev QjI:=(V 0x10f0ce04c00d4213e035e31f28e2421de19f882848)
abbrev QjJ:=(V 0x8df4601622de7c13420441c088040810a28679931a01c198)
abbrev QjK:=(V 0x10100529f1e22201a32de)
abbrev QjL:=(V 0x8c14442c03621de28c)
abbrev QjM:=(V 0x8df7e189e15905b11801c2c71c9286)
abbrev QjN:=(V 0x8df89e2cd28c19015911801c)
abbrev QjO:=(V 639358120747660812)
abbrev QjP:=(V 0x8df74d2c76cf7a261018a)
abbrev QjQ:=(V 0x7c13426451c08413e06e325e78230e61118e88040870b28e)
abbrev QjR:=(V (Nat.lor (Nat.shiftLeft 9627106837060 64) 4846508722174165262))
abbrev QjS:=(V 0x8c17c4885444345401)
abbrev QjT:=(V 0x8c18807852cd28c19114711100d)
abbrev QjU:=(V 0x8c18827852cd28e19114710800d)
abbrev QjV:=(V 154032562557324)
abbrev QjW:=(V 154032596111758)
abbrev QjX:=(V 630860476296229642)
abbrev QjY:=(V 630833832500164104)
abbrev QjZ:=37479099070394009632
abbrev Qka:=45677937655635122273
abbrev Qkb:=(V 0x1130d609401729f2622201a370d6d068e61188785f78b)
abbrev Qkc:=(V 0x88d84e7cc40c3e035e2812421c0)
abbrev Qkd:=(V 0x24d84c6d12814038807057c664b)
abbrev Qke:=(V 0x24d84e6d12814038827057c864b)
abbrev Qkf:=(V 0x2cd18c28e8c1780882)
abbrev Qkg:=(V 0x8878487c64063e035e2812421c0)
abbrev Qkh:=(V 529529272292635652)
abbrev Qki:=(V 0x64760670974b10340f29b)
abbrev Qkj:=(V 0x64760870974b00210330e40f19a29b)
abbrev Qkk:=(V 0x1010c100529f2622201a370d6d068e61188785f78b)
abbrev Qkl:=(V 0x8d12c580f3a12030897cc35e1c0046)
abbrev Qkm:=(V 0x8d18507cf80c0c404408074b6ca649686)
abbrev Qkn:=(V 0x15d0db40c89e11828601c)
abbrev Qko:=(V 98279196665675804)
abbrev Qkp:=(V 621005833197949574)
abbrev Qkq:=(V 0x89e86340c3d128624b)
abbrev Qkr:=(V 0x89e86340c3d129825d1d9)
abbrev Qks:=(V 0x89e7e34183db35d2861cb)
abbrev Qkt:=(V 0x8d845b15c2d97c634904a880403321)
abbrev QaK:zD:=⟨55616471091,1264,9,QdJ,36523999250,QE,u_a,613570721,[(u_c,8),(u_g,7),(QN,4),(587202595,5),(u_S,5)]⟩
abbrev Qfs:=zL QaK []
abbrev Qku:=zS Qfs 0 1
abbrev Qkv:=zG QaK 8 Qku
abbrev Qkw:=(V 0x14004611801e8d87ca89c79c75c64b)
abbrev Qkx:=(V 0x800c438c3d06866ca64774b21825c)
abbrev Qky:=(V 0x7406047058c4785880)
abbrev Qkz:=(V 0x8808447c14063ca34729825c1d9)
abbrev QkA:=(V 0x8808447c140c3cc29825c1d9)
abbrev QkB:=(V 0x7404448c160630a78700b647362)
abbrev QkC:=(V 0x2c08c128c88d111787)
abbrev QkD:=(V 0x7408c160678700b647)
abbrev QkE:=(V 127569144604551)
abbrev QkF:=(V 127569144629133)
abbrev QkG:=(V 127569144584089)
abbrev QkH:=(V 127569194928028)
abbrev Qdd:=0xfffffffffffffffffffffffff
abbrev QkI:=0x20820820820820820820
abbrev QkJ:=0x28a28a259658e4924862
abbrev Qav:zD:=⟨55616683251,3254,12,19092482209,36524201042,Qdd,QkI,QkJ,[(u_e,10),(Qbo,11),(u_c,8),(u_v,8),(u_w,8),(u_d,9),(u_i,7),(QcH,7),(u_g,7),(195,4),(12291,4),(u_j,4),(Qbp,4)]⟩
abbrev Qew:=QR Qav [127]
abbrev QkK:=zS Qew 0 1
abbrev QkL:=zG Qav 11 QkK
abbrev QkM:=(V 0x8921162937177c605364b8d8157012)
abbrev QkN:=(V 0x84c8d88800d015c6d124d2d928119f)
abbrev QkO:=(V 0x7c634964b84c6d1623880403705281)
abbrev QkP:=(V 0x8802817057c664b8d8)
abbrev QkQ:=(V 0x7454438c41406043217a202264b3497ca046)
abbrev QkR:=(V 0xc474b6ca64760625c)
abbrev QeZ:=(V 0x7452c560319b0096c425c0ca)
abbrev QaL:zD:=⟨989859579,1746,10,838863521,150996058,QD,u_8,2514259417185,[(u_G,9),(u_R,9),(855641331,9),(973082298,8),(2665,5),(u_S,5),(939527736,6)]⟩
abbrev Qft:=zL QaL []
abbrev QkS:=zS Qft 0 1
abbrev QkT:=zG QaL 9 QkS
abbrev QkU:=0x1ffffffffffffffffffff
abbrev Qde:=0xffffffffffffffffffff
abbrev QkV:=(V 0x8d644a1622dc7d33470531d989440812029a792306012198)
abbrev QkW:=(V 0x8c18807852cd28c19115911801d)
abbrev QkX:=(V 630914696081586048)
abbrev QkY:=(V 154032646443409)
abbrev QkZ:=(V 0x8c14432c079931b198)
abbrev Qla:=(V 631424182315128704)
abbrev Qlb:=(V 0x1030cf05b14940f35c44a29b25c1d92d9)
abbrev QaM:zD:=⟨453097179,1238,10,301998721,151098458,QZ,u_a,597309666,[(u_D,8),(45771,7),(u_q,7),(585,4),(436315802,7)]⟩
abbrev Qfu:=zL QaM []
abbrev Qlc:=zS Qfu 0 1
abbrev Qld:=zG QaM 9 Qlc
abbrev Qle:=(V 0xce04c11000d85a7d889c7996e02541d2296193)
abbrev Qlf:=(V 0x8c17c488244434242014704a108)
abbrev Qlg:=(V 0x8c17472d98446ca25c780606)
abbrev Qlh:=(V 0x8c17422c085f6e025e79961a19a)
abbrev Qli:=(V 154032596087176)
abbrev Qlj:=(V 154032562606488)
abbrev Qlk:=(V 31690686783884)
abbrev Qll:=(V 0xc10440024633df3623202dd2591dc19a)
abbrev Qlm:=(V 0xc400274b6ca64760825c19a)
abbrev Qln:=(V 0x7456047a201c6427e005a)
abbrev QaN:zD:=⟨58888031670,1458,10,18018732196,40869299474,QG,u_8,2582979950689,[(QdK,9),(905973174,9),(Qbm,7),(QN,4),(2470,5),(637534246,5),(872415284,5)]⟩
abbrev Qfv:=zL QaN []
abbrev Qlo:=zS Qfv 0 1
abbrev Qlp:=zG QaN 9 Qlo
abbrev Qlq:=0x7fffffffffffffffffffffffffffffffff
abbrev Qac:zD:=⟨67645997055,2022,12,18253621925,49392375130,Qlq,u_a,579479714,[(257982,10),(u_k,10),(63350771451,10),(u_U,10),(QcE,10)]⟩
abbrev Qex:=QR Qac [255]
abbrev Qlr:=zS Qex 0 1
abbrev Qfw:=zG Qac 11 Qlr
abbrev Qls:=zS Qfw 5 1
abbrev Qlt:=zG Qac 10 Qls
abbrev Qlu:=(V 0x4508ca2e215c40f8892a111b30f7891a101d)
abbrev Qlv:=(V 0x447c31c264510a88928870b0898212216a3)
abbrev Qlw:=(V 53745207485978)
abbrev Qlx:=(V 0x40328170288024d6ce84c19f620)
abbrev Qly:=(V 0x8447c17803d025c1d9198)
abbrev Qlz:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev QlA:=Qdy
abbrev QlB:=695408503124801763
abbrev Qam:zD:=⟨68702961663,3574,13,u_9,49610479450,Qlz,QlA,QlB,[(62159818809,10),(46171077355,10),(QdL,10),(QdM,11),(33806092255,11),(u_x,8),(721596459,8),(QdD,8),(u_w,7),(u_Z,7)]⟩
abbrev Qfx:=zL Qam []
abbrev QlC:=zS Qfx 0 1
abbrev Qfy:=zG Qam 12 QlC
abbrev QlD:=zS Qfy 3 1
abbrev QlE:=zG Qam 11 QlD
abbrev QlF:=(V 0x15c0d604a0227596d364761f2c72571a3)
abbrev QlG:=(V 0x11b0da0580194213e035e31f2952541d21938948487d3792)
abbrev QlH:=(V 0x10e0d105014d4203e336245f29a25d1dc2d9)
abbrev QlI:=(V 0xcf0517e365d1cb110)
abbrev QlJ:=(V 0x84e6d124d6a321f2d9)
abbrev QaO:zD:=⟨Qbq,3762,9,18018740864,49593697536,QO,u_5,141474,[(Qbr,7),(u_X,7),(u_H,7)]⟩
abbrev Qfz:=zL QaO []
abbrev QlK:=zS Qfz 0 1
abbrev QlL:=zG QaO 8 QlK
abbrev QF:zD:=⟨59992968695,3322,11,QcI,38786041975,Qep,u_5,137506,[(QcJ,9),(7518028231,7),(58902187446,10)]⟩
abbrev Qey:=QR QF [255]
abbrev QlM:=zS Qey 0 1
abbrev Qdf:=zG QF 10 QlM
abbrev QlN:=zS Qdf 14 1
abbrev QlO:=zG QF 9 QlN
abbrev QlP:=zS Qdf 22 1
abbrev QlQ:=zG QF 9 QlP
abbrev QlR:=zS Qdf 24 1
abbrev QlS:=zG QF 9 QlR
abbrev QlT:=(V 0x45b8d815d2d984c0db24d40c89e11829f315792017193)
abbrev QlU:=(V 0x467d81c065e10a89c08981b2036a1)
abbrev QlV:=(V 0x7e378b8851c518a28464b604700)
abbrev QlW:=(V 0x8636df0e026278560100218488b707108)
abbrev QlX:=(V 77177529163846)
abbrev QlY:=(V 77177529180234)
abbrev QlZ:=(V 0x46314b3e00c824235e0461c0)
abbrev Qma:=(V 0x7c479c1c219a2a0640)
abbrev Qmb:=(V 0x7c47a289c1c21a029a64562371d)
abbrev Qmc:=(V 75047510474840)
abbrev Qmd:=(V 75047611277411)
abbrev Qme:=(V 0x447c41c264510a88228870b8086a3)
abbrev Qmf:=(V 0x74b6ca6066470c425c)
abbrev Qmg:=(V 0x74b6063d06ca25c0c4)
abbrev Qmh:=(V 0x7452c530f60319b0093d06c425c0ca)
abbrev Qmi:=(V 206392561813271001)
abbrev Qmj:=(V 0x74b3d00c46ca25c647)
abbrev Qmk:=(V 0x74b3d06ca0c425c606647)
abbrev Qml:=10579949195237538
abbrev QaP:zD:=⟨990101243,1751,10,838871713,151229530,QM,9150170671482912,Qml,[(u_R,8),(855641331,8),(956538489,9),(973319866,9),(u_C,9),(Qbo,9),(u_o,4),(141474,5),(570564642,5)]⟩
abbrev QfA:=zL QaP []
abbrev Qmm:=zS QfA 4 1
abbrev Qmn:=zG QaP 9 Qmm
abbrev Qfa:=0xfffffffffffffffffffffffffffffffffff
abbrev Qmo:=(V 74978354827336)
abbrev Qez:zD:=⟨Qbs,1958,9,17179878020,15032501530,Qeo,u_a,630610274,[(58254,7),(390,4),(780,4),(24582,4),(u_f,4)]⟩
abbrev Qmp:=zL Qez []
abbrev Qmq:=(V 0xd004a0a23493a17c8)
abbrev Qmr:=(V 0x5f1cd64d12388529170b085823210691)
abbrev Qms:=(V 0x7e378b89d1cb29865d)
abbrev Qmt:=(V 77177831153752)
abbrev Qmu:=(V 316146784751862236)
abbrev Qmv:=(V 0x8637d189d7850e004e11a0026d164d70d60e)
abbrev Qmw:=(V 0x8517e389d7850ce06011a0026d065d61a)
abbrev QeA:zD:=⟨Qbt,1461,9,QcK,40869511186,QJ,u_7,37087234405,[(u_o,4),(QN,4),(570564642,5),(52344913968,5),(Qdz,7),(QcL,7)]⟩
abbrev Qmx:=zL QeA []
abbrev Qmy:=(V 0x8da45b15c3a10a27c834964b04a894415717116)
abbrev Qmz:=(V 0x1100ce04c00d2962541d21937226e065e61f)
abbrev QmA:=(V 0x8c68087ca88978b1c92a1140044103)
abbrev QmB:=(V 0x1200ce05a00229f24d1d919a7226d0662620)
abbrev QmC:=(V 0x8636e30e026278562000218488b70b108)
abbrev QmD:=(V 0x46314b2dd36204a1dc)
abbrev QmE:=(V 0x74b60819a0026ca25c0c4)
abbrev QeB:zD:=⟨u_I,1843,9,17985178148,47445968152,QJ,u_Q,156376078112865,[(QdN,8),(1006636860,8),(QN,4),(u_y,4),(52344913968,5),(52344916992,5),(738200364,6),(872418612,6)]⟩
abbrev QmF:=zL QeB []
abbrev QmG:=(V 0x8da2dc15980e69121008d84e6d12620df894717296113)
abbrev QmH:=(V 0x45b41532134915c1160d502204a2d929319f717623)
abbrev QmI:=(V 0x14b7e00481c2821089203)
abbrev QmJ:=(V 0x15c1160d004a2d929324d7176d1)
abbrev QmK:=(V 0x19a01d79c2a01232c2)
abbrev QmL:=(V 76971756494916)
abbrev QmM:=(V 77177915056196)
abbrev QmN:=(V 0x8da7c88823a145b34940364b70504a)
abbrev QmO:=(V 76903037038666)
abbrev QmP:=(V 77040476000330)
abbrev QmQ:=(V 0x85a8087c88826d868665e7000d808904611824020a1c0298)
abbrev QmR:=(V 0x19a2a02c271e7408c4)
abbrev QmS:=(V 75321952211011)
abbrev QmT:=(V 76558902870084)
abbrev QmU:=(V 76971219755076)
abbrev QmV:=(V 0x7c87822211c9183043)
abbrev Qan:zD:=⟨66521665405,3699,10,19058919973,47462745432,QM,u_Q,160982463027298,[(u_p,8),(u_I,9),(QcM,9),(QcJ,9),(780,4),(Qbn,4),(u_f,4),(u_Y,6)]⟩
abbrev QeC:=zL Qan []
abbrev QmW:=zS QeC 2 1
abbrev QmX:=zG Qan 9 QmW
abbrev QmY:=zS QeC 4 1
abbrev QmZ:=zG Qan 9 QmY
abbrev QeD:zD:=⟨15711995,3655,9,u_l,234584,QO,u_8,2513169434916,[(4981971,5),(5058579,5),(6817434,5),(6923904,5),(9320640,5),(11182122,5),(13315200,5)]⟩
abbrev Qna:=zL QeD []
abbrev Qnb:=(V 0x30144434019f2e21de01915c058)
abbrev Qnc:=(V 0x30644a3471982dc1d901e16205f)
abbrev Qnd:=(V 0x3ca3063470c425c1981d9)
abbrev Qne:=(V 0x3c43013400ca00704626219f1de)
abbrev Qnf:=(V 0x29112371d88518c01e1cd05f)
abbrev Qng:=(V 0x4501982dc1d901e16205f)
abbrev Qnh:=(V 0x31f46335e1812c51c001915d058)
abbrev Qni:=(V 274733056422150617)
abbrev Qnj:=(V 0x3c43013400d026219f1de)
abbrev Qnk:=(V 0x3e331f35e0d101e05f24519f1de)
abbrev Qnl:=(V 0x3d10e301e05f25d1981d9)
abbrev Qnm:=0x820820820820820820
abbrev Qnn:=0x8a38e38e38e38e3861
abbrev Qaw:zD:=⟨Qbu,3317,9,19092480033,36524199954,QG,Qnm,Qnn,[(20719939603,8),(Qbv,8),(u_c,6),(u_b,6),(QcN,6),(Qbw,6),(u_g,6),(u_w,6),(QdO,6),(QcO,6),(Qbx,6),(u_z,7)]⟩
abbrev QeE:=QR Qaw [238,222,190,126,254,237,221,189,125,253,235,219,187,123,251,231,215,183,119,247,239,223,191,127,255]
abbrev Qno:=zS QeE 24 1
abbrev Qnp:=zG Qaw 8 Qno
abbrev Qnq:=(V 0xe06df26205a1dc108)
abbrev Qnr:=(V 0xe06e326205a7e365d1dc10870b)
abbrev Qns:=(V 0xce3d16d024d12042372229f05a35d6621e2)
abbrev Qnt:=(V 0x1080e005a2621dc70b6e365d)
abbrev Qnu:=(V 0x84e6d10d024d6a30a221f64b04a)
abbrev Qnv:=(V 0x84e8da7c845b34964b)
abbrev Qad:zD:=⟨Qbq,3766,9,18018740864,49593697536,QO,u_7,37087226018,[(u_J,7),(QdP,7),(Qbr,7),(56706993408,5),(66572251008,7),(u_H,7)]⟩
abbrev Qdg:=QR Qad [254,253,251,247,255]
abbrev Qnw:=zS Qdg 1 1
abbrev Qnx:=zG Qad 8 Qnw
abbrev Qny:=zS Qdg 4 1
abbrev Qnz:=zG Qad 8 Qny
abbrev QnA:=(V 0x3db3183590e101e05f)
abbrev QnB:=(V 275016652071236171)
abbrev QnC:=(V 0x3db31835d0e101e0631cb)
abbrev QnD:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev QnE:=(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2287542667870728 64) 2342443691899625602) 64) Qdy)
abbrev QnF:=0xa28a28a28a28a28a28a239659659659659658a28a28a2
abbrev QB:zD:=⟨u_6,3831,12,QA,49626994014,QnD,QnE,QnF,[(Qbu,10),(QcP,10),(732871403,10),(869219571,10),(u_V,10),(Qbq,10),(25082032128,7),(u_J,7),(QdA,7),(QdB,7),(57797512512,7),(u_x,7),(443131520,7),(698616425,7),(834931825,7),(906190902,7),(QcQ,9),(3728256,4),(10119552,4),(11537196,4),(238551936,4),(374867328,4),(374956032,4),(630456357,4),(886050048,4),(22554083349,4),(22906404864,4),(23997186048,4),(39738146853,4),(56720621568,4)]⟩
abbrev QeF:=QR QB [1023]
abbrev QnG:=zS QeF 0 1
abbrev QbR:=zG QB 11 QnG
abbrev QnH:=zS QbR 5 1
abbrev QnI:=zG QB 10 QnH
abbrev QnJ:=zS QbR 6 1
abbrev QnK:=zG QB 10 QnJ
abbrev QnL:=zS QbR 7 1
abbrev QnM:=zG QB 10 QnL
abbrev QnN:=zS QbR 15 1
abbrev QnO:=zG QB 10 QnN
abbrev Qfb:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qsx:Qgk.all (zF QaG 9)=true:=by
 apply Qc [7,11]
 refine ⟨?_,?_,(show (List.drop 18 Qgk).all (zF QaG 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qsy:Qfj.all (zF QaG 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaG 7 Qgj Qsx,(show (List.drop 1 Qfj).all (zF QaG 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qsz:Qgn.all (zF QK 11)=true:=by
 apply Qc [6,1,1]
 refine ⟨?_,?_,?_,(show (List.drop 8 Qgn).all (zF QK 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsA:Qgp.all (zF QK 11)=true:=by
 apply Qc [3,4]
 refine ⟨?_,?_,(show (List.drop 7 Qgp).all (zF QK 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsB:Qen.all (zF QK 12)=true:=by
 apply Qc [1,2,1,4,4]
 refine ⟨zJ QK 9 Qgm Qsz,?_,zJ QK 9 Qgo QsA,?_,?_,(show (List.drop 12 Qen).all (zF QK 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsC:Qem.all (zF QK 13)=true:=by
 apply Qc [1]
 refine ⟨zJ QK 10 Qgl QsB,(show (List.drop 1 Qem).all (zF QK 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsD:zH QK []:=Qz QK [] Qem QsC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsE:Qgx.all (zF QaH 10)=true:=by
 apply Qc [2,5,9,5]
 refine ⟨?_,?_,?_,?_,(show (List.drop 21 Qgx).all (zF QaH 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsF:Qfk.all (zF QaH 11)=true:=by
 apply Qc [1]
 refine ⟨zJ QaH 8 Qgw QsE,(show (List.drop 1 Qfk).all (zF QaH 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsG:QgC.all (zF QaI 9)=true:=by
 apply Qc [2,3,6,9]
 refine ⟨?_,?_,?_,?_,(show (List.drop 20 QgC).all (zF QaI 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsH:Qfl.all (zF QaI 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaI 7 QgB QsG,(show (List.drop 1 Qfl).all (zF QaI 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsI:QgG.all (zF Qab 11)=true:=by
 apply Qc [7,3,5]
 refine ⟨?_,?_,?_,(show (List.drop 15 QgG).all (zF Qab 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsJ:Qfm.all (zF Qab 12)=true:=by
 apply Qc [1,3,1,1,6]
 refine ⟨zJ Qab 9 QgF QsI,?_,?_,?_,?_,(show (List.drop 12 Qfm).all (zF Qab 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsK:Qeq.all (zF Qab 13)=true:=by
 apply Qc [1]
 refine ⟨zJ Qab 10 QgE QsJ,(show (List.drop 1 Qeq).all (zF Qab 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsL:zH Qab []:=Qz Qab [] Qeq QsK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsM:Qhk.all (zF Qf 10)=true:=by
 apply Qc [12,6,4]
 refine ⟨?_,?_,?_,(show (List.drop 22 Qhk).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsN:Qhm.all (zF Qf 10)=true:=by
 apply Qc [10,4,6]
 refine ⟨?_,?_,?_,(show (List.drop 20 Qhm).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsO:Qho.all (zF Qf 10)=true:=by
 apply Qc [11,7,8]
 refine ⟨?_,?_,?_,(show (List.drop 26 Qho).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsP:Qhq.all (zF Qf 10)=true:=by
 apply Qc [13,10]
 refine ⟨?_,?_,(show (List.drop 23 Qhq).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsQ:Qhs.all (zF Qf 10)=true:=by
 apply Qc [9,12]
 refine ⟨?_,?_,(show (List.drop 21 Qhs).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsR:Qhu.all (zF Qf 10)=true:=by
 apply Qc [1,2,4,2,2,3,3,9]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 26 Qhu).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsS:Qhw.all (zF Qf 10)=true:=by
 apply Qc [8,14]
 refine ⟨?_,?_,(show (List.drop 22 Qhw).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsT:Qhy.all (zF Qf 10)=true:=by
 apply Qc [10,12]
 refine ⟨?_,?_,(show (List.drop 22 Qhy).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsU:Qau.all (zF Qf 11)=true:=by
 apply Qc [1,1,1,1,2,1,2,2,1,2,1,1,1,3,1,1,1,1,2,4]
 refine ⟨zJ Qf 8 Qhj QsM,zJ Qf 8 Qhl QsN,zJ Qf 8 Qhn QsO,zJ Qf 8 Qhp QsP,?_,?_,?_,?_,zJ Qf 8 Qhr QsQ,?_,?_,?_,?_,?_,zJ Qf 8 Qht QsR,zJ Qf 8 Qhv QsS,?_,zJ Qf 8 Qhx QsT,?_,?_,(show (List.drop 30 Qau).all (zF Qf 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsV:Qer.all (zF Qf 12)=true:=by
 apply Qc [1]
 refine ⟨zJ Qf 9 Qhi QsU,(show (List.drop 1 Qer).all (zF Qf 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsW:zH Qf []:=Qz Qf [] Qer QsV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsX:Qia.all (zF QaJ 9)=true:=by
 apply Qc [16,7,9]
 refine ⟨?_,?_,?_,(show (List.drop 32 Qia).all (zF QaJ 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsY:Qfn.all (zF QaJ 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaJ 7 QhZ QsX,(show (List.drop 1 Qfn).all (zF QaJ 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsZ:QiT.all (zF Qb 11)=true:=by
 apply Qc [1,2,2,2,3,4,3]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,(show (List.drop 17 QiT).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qta:QiV.all (zF Qb 11)=true:=by
 apply Qc [6,1,6]
 refine ⟨?_,?_,?_,(show (List.drop 13 QiV).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtb:QiX.all (zF Qb 11)=true:=by
 apply Qc [5,6,3]
 refine ⟨?_,?_,?_,(show (List.drop 14 QiX).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtc:Qja.all (zF Qb 10)=true:=by
 apply Qc [12,3]
 refine ⟨?_,?_,(show (List.drop 15 Qja).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtd:Qfo.all (zF Qb 11)=true:=by
 apply Qc [1,6,1,2,1,1,1,1,5,1]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,zJ Qb 8 QiZ Qtc,?_,?_,(show (List.drop 20 Qfo).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qte:Qjc.all (zF Qb 11)=true:=by
 apply Qc [4,5,3,2]
 refine ⟨?_,?_,?_,?_,(show (List.drop 14 Qjc).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtf:Qjf.all (zF Qb 10)=true:=by
 apply Qc [1,4,4,3]
 refine ⟨?_,?_,?_,?_,(show (List.drop 12 Qjf).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtg:Qjh.all (zF Qb 10)=true:=by
 apply Qc [7,4]
 refine ⟨?_,?_,(show (List.drop 11 Qjh).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qth:Qet.all (zF Qb 11)=true:=by
 apply Qc [1,1,5,1]
 refine ⟨zJ Qb 8 Qje Qtf,zJ Qb 8 Qjg Qtg,?_,?_,(show (List.drop 8 Qet).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qti:Qjj.all (zF Qb 11)=true:=by
 apply Qc [2,8]
 refine ⟨?_,?_,(show (List.drop 10 Qjj).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtj:Qjm.all (zF Qb 10)=true:=by
 apply Qc [9,6]
 refine ⟨?_,?_,(show (List.drop 15 Qjm).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtk:Qjo.all (zF Qb 10)=true:=by
 apply Qc [3,7]
 refine ⟨?_,?_,(show (List.drop 10 Qjo).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtl:Qeu.all (zF Qb 11)=true:=by
 apply Qc [1,1,6,1,1,2,1,4,3]
 refine ⟨?_,?_,?_,?_,zJ Qb 8 Qjl Qtj,?_,zJ Qb 8 Qjn Qtk,?_,?_,(show (List.drop 20 Qeu).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtm:Qjq.all (zF Qb 11)=true:=by
 apply Qc [2,2,1,4,3]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 12 Qjq).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtn:Qjt.all (zF Qb 10)=true:=by
 apply Qc [5,6]
 refine ⟨?_,?_,(show (List.drop 11 Qjt).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qto:Qfp.all (zF Qb 11)=true:=by
 apply Qc [5,5,1,4]
 refine ⟨?_,?_,zJ Qb 8 Qjs Qtn,?_,(show (List.drop 15 Qfp).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtp:Qjw.all (zF Qb 10)=true:=by
 apply Qc [12,2]
 refine ⟨?_,?_,(show (List.drop 14 Qjw).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtq:Qjy.all (zF Qb 10)=true:=by
 apply Qc [3,4]
 refine ⟨?_,?_,(show (List.drop 7 Qjy).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtr:Qev.all (zF Qb 11)=true:=by
 apply Qc [1,1,3,1,4]
 refine ⟨?_,zJ Qb 8 Qjv Qtp,?_,zJ Qb 8 Qjx Qtq,?_,(show (List.drop 10 Qev).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qts:QjB.all (zF Qb 10)=true:=by
 apply Qc [2,1,7]
 refine ⟨?_,?_,?_,(show (List.drop 10 QjB).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtt:Qfq.all (zF Qb 11)=true:=by
 apply Qc [5,4,1,1,3,2]
 refine ⟨?_,?_,zJ Qb 8 QjA Qts,?_,?_,?_,(show (List.drop 16 Qfq).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtu:QjE.all (zF Qb 10)=true:=by
 apply Qc [5,2]
 refine ⟨?_,?_,(show (List.drop 7 QjE).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtv:Qfr.all (zF Qb 11)=true:=by
 apply Qc [6,1,3]
 refine ⟨?_,zJ Qb 8 QjD Qtu,?_,(show (List.drop 10 Qfr).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtw:QT.all (zF Qb 12)=true:=by
 apply Qc [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,2]
 refine ⟨zJ Qb 9 QiS QsZ,zJ Qb 9 QiU Qta,zJ Qb 9 QiW Qtb,zJ Qb 9 QiY Qtd,?_,zJ Qb 9 Qjb Qte,zJ Qb 9 Qjd Qth,zJ Qb 9 Qji Qti,zJ Qb 9 Qjk Qtl,?_,zJ Qb 9 Qjp Qtm,?_,zJ Qb 9 Qjr Qto,zJ Qb 9 Qju Qtr,zJ Qb 9 Qjz Qtt,?_,zJ Qb 9 QjC Qtv,?_,(show (List.drop 21 QT).all (zF Qb 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtx:Qes.all (zF Qb 13)=true:=by
 apply Qc [1]
 refine ⟨zJ Qb 10 QiR Qtw,(show (List.drop 1 Qes).all (zF Qb 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qty:zH Qb []:=Qz Qb [] Qes Qtx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtz:Qkv.all (zF QaK 8)=true:=by
 apply Qc [16,3]
 refine ⟨?_,?_,(show (List.drop 19 Qkv).all (zF QaK 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtA:Qfs.all (zF QaK 9)=true:=by
 apply Qc [1]
 refine ⟨zJ QaK 6 Qku Qtz,(show (List.drop 1 Qfs).all (zF QaK 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtB:QkL.all (zF Qav 11)=true:=by
 apply Qc [2,3,4,3,3,5,2]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,(show (List.drop 22 QkL).all (zF Qav 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtC:Qew.all (zF Qav 12)=true:=by
 apply Qc [1]
 refine ⟨zJ Qav 9 QkK QtB,(show (List.drop 1 Qew).all (zF Qav 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtD:zH Qav []:=Qz Qav [] Qew QtC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtE:QkT.all (zF QaL 9)=true:=by
 apply Qc [5,4,3]
 refine ⟨?_,?_,?_,(show (List.drop 12 QkT).all (zF QaL 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtF:Qft.all (zF QaL 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaL 7 QkS QtE,(show (List.drop 1 Qft).all (zF QaL 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtG:Qld.all (zF QaM 9)=true:=by
 apply Qc [5,9,5]
 refine ⟨?_,?_,?_,(show (List.drop 19 Qld).all (zF QaM 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtH:Qfu.all (zF QaM 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaM 7 Qlc QtG,(show (List.drop 1 Qfu).all (zF QaM 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtI:Qlp.all (zF QaN 9)=true:=by
 apply Qc [9,12]
 refine ⟨?_,?_,(show (List.drop 21 Qlp).all (zF QaN 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtJ:Qfv.all (zF QaN 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaN 7 Qlo QtI,(show (List.drop 1 Qfv).all (zF QaN 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtK:Qlt.all (zF Qac 10)=true:=by
 apply Qc [2,1,1,3,1]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 8 Qlt).all (zF Qac 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtL:Qfw.all (zF Qac 11)=true:=by
 apply Qc [2,1,2,1,1,1]
 refine ⟨?_,?_,?_,zJ Qac 8 Qls QtK,?_,?_,(show (List.drop 8 Qfw).all (zF Qac 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtM:Qex.all (zF Qac 12)=true:=by
 apply Qc [1]
 refine ⟨zJ Qac 9 Qlr QtL,(show (List.drop 1 Qex).all (zF Qac 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtN:zH Qac []:=Qz Qac [] Qex QtM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtO:QlE.all (zF Qam 11)=true:=by
 apply Qc [2,2,7]
 refine ⟨?_,?_,?_,(show (List.drop 11 QlE).all (zF Qam 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtP:Qfy.all (zF Qam 12)=true:=by
 apply Qc [3,1,5]
 refine ⟨?_,zJ Qam 9 QlD QtO,?_,(show (List.drop 9 Qfy).all (zF Qam 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtQ:Qfx.all (zF Qam 13)=true:=by
 apply Qc [1]
 refine ⟨zJ Qam 10 QlC QtP,(show (List.drop 1 Qfx).all (zF Qam 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtR:QlL.all (zF QaO 8)=true:=by
 apply Qc [11,18,1]
 refine ⟨?_,?_,?_,(show (List.drop 30 QlL).all (zF QaO 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtS:Qfz.all (zF QaO 9)=true:=by
 apply Qc [1]
 refine ⟨zJ QaO 6 QlK QtR,(show (List.drop 1 Qfz).all (zF QaO 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtT:QlO.all (zF QF 9)=true:=by
 apply Qc [20,14]
 refine ⟨?_,?_,(show (List.drop 34 QlO).all (zF QF 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtU:QlQ.all (zF QF 9)=true:=by
 apply Qc [14,15]
 refine ⟨?_,?_,(show (List.drop 29 QlQ).all (zF QF 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtV:QlS.all (zF QF 9)=true:=by
 apply Qc [17,12]
 refine ⟨?_,?_,(show (List.drop 29 QlS).all (zF QF 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtW:Qdf.all (zF QF 10)=true:=by
 apply Qc [1,2,5,6,1,7,1,1,1,12]
 refine ⟨?_,?_,?_,?_,zJ QF 7 QlN QtT,?_,zJ QF 7 QlP QtU,?_,zJ QF 7 QlR QtV,?_,(show (List.drop 37 Qdf).all (zF QF 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtX:Qey.all (zF QF 11)=true:=by
 apply Qc [1]
 refine ⟨zJ QF 8 QlM QtW,(show (List.drop 1 Qey).all (zF QF 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtY:zH QF []:=Qz QF [] Qey QtX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtZ:Qmn.all (zF QaP 9)=true:=by
 apply Qc [22]
 refine ⟨?_,(show (List.drop 22 Qmn).all (zF QaP 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qua:QfA.all (zF QaP 10)=true:=by
 apply Qc [2,2,1]
 refine ⟨?_,?_,zJ QaP 7 Qmm QtZ,(show (List.drop 5 QfA).all (zF QaP 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qub:Qmp.all (zF Qez 9)=true:=by
 apply Qc [4,1]
 refine ⟨?_,?_,(show (List.drop 5 Qmp).all (zF Qez 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quc:Qmx.all (zF QeA 9)=true:=by
 apply Qc [2,1,1,1]
 refine ⟨?_,?_,?_,?_,(show (List.drop 5 Qmx).all (zF QeA 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qud:QmF.all (zF QeB 9)=true:=by
 apply Qc [4,1]
 refine ⟨?_,?_,(show (List.drop 5 QmF).all (zF QeB 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Que:QmX.all (zF Qan 9)=true:=by
 apply Qc [17,2]
 refine ⟨?_,?_,(show (List.drop 19 QmX).all (zF Qan 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quf:QmZ.all (zF Qan 9)=true:=by
 apply Qc [23,8]
 refine ⟨?_,?_,(show (List.drop 31 QmZ).all (zF Qan 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qug:QeC.all (zF Qan 10)=true:=by
 apply Qc [2,1,1,1]
 refine ⟨?_,zJ Qan 7 QmW Que,?_,zJ Qan 7 QmY Quf,(show (List.drop 5 QeC).all (zF Qan 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quh:Qna.all (zF QeD 9)=true:=by
 apply Qc [1]
 refine ⟨?_,(show (List.drop 1 Qna).all (zF QeD 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qui:Qnp.all (zF Qaw 8)=true:=by
 apply Qc [18,12,15,21]
 refine ⟨?_,?_,?_,?_,(show (List.drop 66 Qnp).all (zF Qaw 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quj:QeE.all (zF Qaw 9)=true:=by
 apply Qc [3,2,3,2,3,3,2,3,2,1,1]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,zJ Qaw 6 Qno Qui,(show (List.drop 25 QeE).all (zF Qaw 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quk:zH Qaw []:=Qz Qaw [] QeE Quj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qul:Qnx.all (zF Qad 8)=true:=by
 apply Qc [11,18,1]
 refine ⟨?_,?_,?_,(show (List.drop 30 Qnx).all (zF Qad 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qum:Qnz.all (zF Qad 8)=true:=by
 apply Qc [5,16,3]
 refine ⟨?_,?_,?_,(show (List.drop 24 Qnz).all (zF Qad 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qun:Qdg.all (zF Qad 9)=true:=by
 apply Qc [1,1,2,1]
 refine ⟨?_,zJ Qad 6 Qnw Qul,?_,zJ Qad 6 Qny Qum,(show (List.drop 5 Qdg).all (zF Qad 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quo:zH Qad []:=Qz Qad [] Qdg Qun
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qup:QnI.all (zF QB 10)=true:=by
 apply Qc [3,3,2,12]
 refine ⟨?_,?_,?_,?_,(show (List.drop 20 QnI).all (zF QB 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quq:QnK.all (zF QB 10)=true:=by
 apply Qc [10,5]
 refine ⟨?_,?_,(show (List.drop 15 QnK).all (zF QB 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qur:QnM.all (zF QB 10)=true:=by
 apply Qc [9,7]
 refine ⟨?_,?_,(show (List.drop 16 QnM).all (zF QB 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qus:QnO.all (zF QB 10)=true:=by
 apply Qc [7,10]
 refine ⟨?_,?_,(show (List.drop 17 QnO).all (zF QB 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qut:QbR.all (zF QB 11)=true:=by
 apply Qc [2,3,1,1,1,1,5,1,1,7,4]
 refine ⟨?_,?_,zJ QB 8 QnH Qup,zJ QB 8 QnJ Quq,zJ QB 8 QnL Qur,?_,?_,?_,zJ QB 8 QnN Qus,?_,?_,(show (List.drop 27 QbR).all (zF QB 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quu:QeF.all (zF QB 12)=true:=by
 apply Qc [1]
 refine ⟨zJ QB 9 QnG Qut,(show (List.drop 1 QeF).all (zF QB 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quv:zH QB []:=Qz QB [] QeF Quu
def Qe:=zB ⟨u_A,1157,7,17179877408,36507418642,262143,0,0,[]⟩ a3
def j_1:=zP 1223 Qe
def j_2:=zB ⟨u_m,66,3,1073743872,34359738432,15,0,0,[]⟩ a3
def j_3:=zP 1095 j_2
def j_4:=zM QN 1025 (V 32785584516) j_2
def j_5:=zP 1095 j_4
def j_6:=zB ⟨QdQ,1095,8,QdR,34359940176,QE,2080,2340,[(u_m,4),(QN,4)]⟩ (E j_3 (E j_5 a3))
def j_7:=zP 1223 j_6
def j_8:=zP 1219 j_2
def j_9:=zP 1219 j_4
def j_a:=zB ⟨u_d,1219,8,18253613217,36507223122,u_6,2080,2340,[(u_m,4),(QN,4)]⟩ (E j_8 (E j_9 a3))
def j_b:=zP 1223 j_a
def j_c:=zB ⟨Qby,198,6,1073752192,36507357248,QX,0,0,[]⟩ a3
def j_d:=zP 1223 j_c
def j_e:=zB ⟨54761045235,1223,10,18253621409,36507423826,QJ,QY,9312354,[(u_A,8),(QdQ,9),(u_d,9),(Qby,7)]⟩ (E j_1 (E j_7 (E j_b (E j_d a3))))
def j_f:=zP 2015 j_e
def QnR:=zR j_f
def j_g:=zB ⟨u_b,197,6,570433569,16912386,QX,0,0,[]⟩ a3
def j_h:=zP 229 j_g
def QP:=zB ⟨QdS,96,3,1610612736,34376515584,15,0,0,[]⟩ a3
def j_j:=zP 229 QP
def j_k:=zB ⟨Qbv,229,8,1644175393,36524134402,u_6,2080,2337,[(u_b,7),(QdS,4)]⟩ (E j_h (E j_j a3))
def j_l:=zM QdT 1634 Qsr j_k
def j_m:=zP 1767 j_l
def j_n:=zB ⟨570564642,133,4,570433568,131074,255,0,0,[]⟩ a3
def j_o:=zM 2665 578 Qss j_n
def j_p:=zP 1618 j_o
def j_q:=zM u_S 1104 Qst j_n
def j_r:=zP 1618 j_q
def j_s:=zB ⟨u_G,1618,8,805308961,150996056,u_6,2080,2275,[(2665,5),(u_S,5)]⟩ (E j_p (E j_r a3))
def j_t:=zM u_G 1603 Qsu j_s
def j_u:=zP 1731 j_t
def j_v:=zB ⟨989859579,1731,9,838863521,150996058,QD,32,32,[(u_G,9)]⟩ (E j_u a3)
def j_w:=zP 1767 j_v
def j_x:=zM 54526160050 1191 Qsv j_v
def j_y:=zP 1767 j_x
def j_z:=zP 741 j_k
def j_A:=zB ⟨QdL,741,9,1644175393,45248319498,QZ,32,32,[(Qbv,9)]⟩ (E j_z a3)
def j_B:=zP 1767 j_A
def QS:=zB ⟨u_c,1121,7,QcR,34376515600,262143,0,0,[]⟩ a3
def j_D:=zP 1251 QS
def j_E:=zB ⟨QcS,1251,9,19092474017,36524000338,QJ,32,33,[(u_c,8)]⟩ (E j_D a3)
def j_F:=zP 1767 j_E
def j_G:=zB ⟨64340868859,1767,12,QA,45248386138,Qfi,u_a,579479715,[(QdT,9),(989859579,10),(54526160050,10),(QdL,10),(QcS,10)]⟩ (E j_m (E j_w (E j_y (E j_B (E j_F a3)))))
def j_H:=zP 2031 j_G
def QnS:=zR j_H
def j_I:=zB ⟨u_g,225,6,1644167201,36523999234,QX,0,0,[]⟩ a3
def j_J:=zM u_i 198 Qsw j_I
def j_K:=zP 726 j_J
def j_L:=zM u_b 212 QqD j_I
def j_M:=zP 726 j_L
def j_N:=zM u_o 132 QqE QP
def j_O:=zP 710 j_N
def j_P:=zM 2275 194 QqF j_n
def j_Q:=zP 710 j_P
def j_R:=zP 710 j_o
def j_S:=zB ⟨u_n,710,8,10913,168010,u_6,u_5,145636,[(u_o,4),(2275,5),(2665,5)]⟩ (E j_O (E j_Q (E j_R a3)))
def j_T:=zP 726 j_S
def j_U:=zP 722 j_P
def j_V:=zP 722 j_o
def j_W:=zM 587202595 208 QqG j_n
def j_X:=zP 722 j_W
def j_Y:=zB ⟨u_R,722,8,570428065,150995018,QE,u_5,u_i,[(2275,5),(2665,5),(587202595,5)]⟩ (E j_U (E j_V (E j_X a3)))
def j_Z:=zP 726 j_Y
def Quw:=zP 726 j_N
def Qux:=zP 726 j_P
def Quy:=zP 726 j_o
def Quz:=zP 726 j_W
def QnT:=zB QaG (E j_K (E j_M (E j_T (E j_Z (E Quw (E Qux (E Quy (E Quz a3)))))))) Qsy
def QuA:=zM u_F 918 (V 150565134728) QnT
def QuB:=zP 982 QuA
def QuC:=zB ⟨788724719,982,11,570436261,218288458,QM,32,32,[(u_F,11)]⟩ (E QuB a3)
def QuD:=zM 922975735 1494 QqH QuC
def QuE:=zP 1526 QuD
def QuF:=zM 158118 390 QqI j_I
def QuG:=zP 486 QuF
def QnU:=zM QcH 226 QqJ j_g
def QuH:=zP 486 QnU
def QuI:=zB ⟨Qbx,228,5,1644175360,36524134400,QX,0,0,[]⟩ a3
def QuJ:=zM QcO 228 Qgb QuI
def QuK:=zP 486 QuJ
def QfB:=zB ⟨QcE,486,9,1073752229,40802341186,QJ,u_5,145570,[(158118,7),(QcH,7),(QcO,6)]⟩ (E QuG (E QuH (E QuK a3)))
def QuL:=zP 1526 QfB
def QuM:=zM 42530402343 500 QqK QfB
def QuN:=zP 1526 QuM
def QuO:=zP 237 j_I
def QuP:=zM 596520960 204 (V 5754658899) j_g
def QuQ:=zP 237 QuP
def QuR:=zB ⟨35995914273,109,6,1619263521,34376650752,16777215,0,0,[]⟩ a3
def QuS:=zP 237 QuR
def QnV:=zB ⟨38177484835,237,9,1652826145,36524658690,QD,u_5,141474,[(u_g,7),(596520960,7),(35995914273,7)]⟩ (E QuO (E QuQ (E QuS a3)))
def QuT:=zM 38168312035 246 QqL QnV
def QuU:=zP 1526 QuT
def QuV:=zM Qbl 1430 QqM QnT
def QuW:=zP 1462 QuV
def QuX:=zB ⟨58888252854,1462,11,18018740388,40869512466,QM,32,32,[(Qbl,11)]⟩ (E QuW a3)
def QuY:=zP 1526 QuX
def QuZ:=zM u_d 1250 QqN j_k
def Qva:=zP 1526 QuZ
def QnW:=zM u_c 1136 QqO QS
def Qvb:=zP 1138 QnW
def Qvc:=zM u_B 1122 QqP j_I
def Qvd:=zP 1138 Qvc
def QeG:=zM QN 1056 (V 31228708770) QP
def Qve:=zP 1138 QeG
def Qvf:=zP 1138 j_q
def QnX:=zM QdC 98 QqQ j_n
def Qvg:=zP 1138 QnX
def Qvh:=zM 35987128353 112 QqR j_n
def Qvi:=zP 1138 Qvh
def QbS:=zB ⟨u_e,1138,9,u_h,QdU,QE,u_7,39268276385,[(u_c,8),(u_B,7),(QN,4),(u_S,5),(QdC,5),(35987128353,5)]⟩ (E Qvb (E Qvd (E Qve (E Qvf (E Qvg (E Qvi a3))))))
def Qvj:=zP 1526 QbS
def QnY:=zM u_p 1392 QqS QbS
def Qvk:=zP 1526 QnY
def Qvl:=zB ⟨57797512512,1378,7,19058919424,38738593088,QE,0,0,[]⟩ a3
def Qvm:=zM Qdz 436 QqT Qvl
def Qvn:=zP 1526 Qvm
def QnZ:=zB ⟨855846963,1221,7,838869025,16977938,u_6,0,0,[]⟩ a3
def Qvo:=zM QdA 482 QqU QnZ
def Qvp:=zP 1526 Qvo
def Qvq:=zM QdB 496 QqV QnZ
def Qvr:=zP 1526 Qvq
def Qoa:=zB ⟨35987128353,97,4,1610612769,34376515584,255,0,0,[]⟩ a3
def Qvs:=zM 52613349425 1120 QqW Qoa
def Qvt:=zP 1526 Qvs
def Qax:=zB ⟨35987263488,100,4,1610612736,34376650752,255,0,0,[]⟩ a3
def Qvu:=zM 204850 1156 QqX Qax
def Qvv:=zP 1526 Qvu
def Qvw:=zM 36507361314 164 QqY Qax
def Qvx:=zP 1526 Qvw
def Qvy:=zP 1526 j_P
def Qob:=zM 2470 386 QqZ j_n
def Qvz:=zP 1526 Qob
def QvA:=zP 1526 j_W
def Qoc:=zM 637534246 400 Qra j_n
def QvB:=zP 1526 Qoc
def QvC:=zP 1526 j_q
def Qod:=zM 872415284 1296 Qrb j_n
def QvD:=zP 1526 Qod
def QvE:=zP 1526 QnX
def QvF:=zB QK (E QuE (E QuL (E QuN (E QuU (E QuY (E Qva (E Qvj (E Qvk (E Qvn (E Qvp (E Qvr (E Qvt (E Qvv (E Qvx (E Qvy (E Qvz (E QvA (E QvB (E QvC (E QvD (E QvE a3))))))))))))))))))))) QsD
def QvG:=zP 2038 QvF
def Qoe:=zR QvG
def QvH:=zM 53448281152 1138 (V 5755723794) QbS
def QvI:=zP 2039 QvH
def Qof:=zR QvI
def QvJ:=zM u_A 1185 Qrd Qe
def QvK:=zP 1265 QvJ
def QvL:=zP 199 j_2
def QfC:=zB ⟨37581109475,199,8,1073752225,36507357250,u_6,32,36,[(u_m,4)]⟩ (E QvL a3)
def QvM:=zM Qbv 241 Qre QfC
def QvN:=zP 1265 QvM
def Qdi:=zB ⟨u_z,1137,8,QcR,34376716304,u_6,0,0,[]⟩ a3
def QvO:=zP 1265 Qdi
def Qog:=zB ⟨Qbu,1265,10,19092480033,36524199954,QG,u_5,137314,[(u_A,8),(Qbv,9),(u_z,9)]⟩ (E QvK (E QvN (E QvO a3)))
def QvP:=zP 2043 Qog
def Qoh:=zR QvP
def Qoi:=zM u_b 2117 Qrf j_I
def QvQ:=zP 3173 Qoi
def QaR:=zB ⟨u_B,1121,6,QdR,34359739472,QX,0,0,[]⟩ a3
def QvR:=zM QcN 1121 Qrg QaR
def QvS:=zP 3173 QvR
def QvT:=zM Qbw 1124 Qrh j_I
def QvU:=zP 3173 QvT
def QvV:=zM u_g 2145 Qri QaR
def QvW:=zP 3173 QvV
def QvX:=zM 54526156850 3109 Qrj j_s
def QvY:=zP 3173 QvX
def Qoj:=zM u_j 65 (V 31567124352) QP
def QvZ:=zP 3173 Qoj
def Qwa:=zM 3271557120 96 (V 7706847) QP
def Qwb:=zP 3173 Qwa
def Qok:=zB ⟨Qbu,3173,10,19092480033,36524199954,QG,u_8,2652705274083,[(u_b,7),(QcN,7),(Qbw,7),(u_g,7),(54526156850,9),(u_j,4),(3271557120,4)]⟩ (E QvQ (E QvS (E QvU (E QvW (E QvY (E QvZ (E Qwb a3)))))))
def Qwc:=zM QcP 1649 Qrk Qok
def Qwd:=zP 2045 Qwc
def Qol:=zR Qwd
def Qwe:=zP 2046 QbS
def Qom:=zR Qwe
abbrev QU:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbB,QbC,QbD,QbE,QbF]
def Qwf:=zP 1506 QnU
def Qwg:=zB ⟨56706993460,1330,7,17985177636,38721815824,u_6,0,0,[]⟩ a3
def Qwh:=zM QdV 1378 Qrl Qwg
def Qwi:=zP 1506 Qwh
def Qwj:=zB ⟨u_K,1442,7,17179871396,40802190610,QE,0,0,[]⟩ a3
def Qwk:=zP 1506 Qwj
def Qwl:=zP 1506 QeG
def QeH:=zB ⟨u_k,1506,9,QdW,QdX,QD,QY,9836642,[(QcH,7),(QdV,8),(u_K,8),(QN,4)]⟩ (E Qwf (E Qwi (E Qwk (E Qwl a3))))
def Qwm:=zP 1874 j_s
def QfD:=zB ⟨1023414141,1874,9,805308965,218105176,QD,32,32,[(u_G,9)]⟩ (E Qwm a3)
def Qwn:=zP 207 QfC
def Qwo:=zB ⟨37590284515,207,9,1082402977,36507881538,QD,32,32,[(37581109475,9)]⟩ (E Qwn a3)
def Qwp:=zP 1139 Qdi
def Qon:=zB ⟨53435636849,1139,9,u_h,34376717392,QD,32,32,[(u_z,9)]⟩ (E Qwp a3)
def Qae:=zB ⟨u_B,1091,7,QdR,34359739472,QX,0,0,[]⟩ a3
def Qwq:=zM 54539264000 2220 Qrm j_s
def Qwr:=zP 2221 Qwq
def QbT:=zB ⟨54539264050,2221,9,18027126816,36512137234,QD,32,32,[(54539264000,9)]⟩ (E Qwr a3)
def Qws:=zP 1734 j_S
def QaY:=zB ⟨245499,1734,9,10913,234586,QaA,32,32,[(u_n,9)]⟩ (E Qws a3)
def Qwt:=zM QbG 1056 Qrn QP
def Qwu:=zP 1204 Qwt
def Qwv:=zM 436209280 1168 Qro Qoa
def Qww:=zP 1204 Qwv
def Qwx:=zM 402753024 1044 Qrp Qax
def Qwy:=zP 1204 Qwx
def Qdj:=zB ⟨28353603200,1204,8,QdY,10871735296,u_6,u_5,145636,[(QbG,4),(436209280,5),(402753024,5)]⟩ (E Qwu (E Qww (E Qwy a3)))
def Qwz:=zP 1205 Qdj
def QwA:=zB ⟨28353603226,1205,9,QdY,10871735322,QaA,32,32,[(28353603200,9)]⟩ (E Qwz a3)
abbrev QwB:List (Ql (Qh 6) QU):=[Qa 3489661136050 3315714762912 h9 QU (V 0x1690631110a900b8e588d8257872e81cd290211190) QeH,Qa 3489674240050 3453162102816 h9 QU (V 0x1691230d10290972e529f24d1812137687226d0623696) QfD,Qa 2405191006435 68728137889 h9 QU (V 38277109668) Qwo,Qa 3420689796209 u_h h9 QU (V 18944771112) Qon,Qa 3420689793024 2286801649664 h9 QU (V 0x7696287247a2169024128) QS,Qa 2442771968035 2337544609825 h9 QU (V 31832819301) QnV,Qa 3435973840050 1236950583456 h9 QU (V 0x8e98a87a52c5284181007) Qae,Qa 3435974041650 1099511636000 h9 QU (V 38277109928) Qe,Qa 3489660928050 154618822688 h9 QU (V 0x8e97e88a5469365428044) Qe,Qa 4055438983227 2749617930273 h9 QU (V 0x7291255a84248a76454e53407c35e94588db) QbT,Qa 3229815602112 2473901173376 h9 QU (V 0x1691240e706502640c30e286188) QaY,Qa 3838627020855 2217276866597 h9 QU (V 0x2690e53e68686e42a311f42071e1c5342640) QwA]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QwC:N a9 (B 2047) 14 (B 2047):=Qk 2047 6 QU (Qi QU) QwB (by decide +kernel) (by decide +kernel)
def QwD:=zM u_c 2129 Qrq QS
def QwE:=zP 2259 QwD
def QfE:=zM QbH 130 Qrr QP
def QwF:=zP 2195 QfE
def Qoo:=zM QN 2049 Qrs QP
def QwG:=zP 2195 Qoo
def QfF:=zB ⟨54525955250,2195,8,18018732192,36507223058,QE,2080,2340,[(QbH,4),(QN,4)]⟩ (E QwF (E QwG a3))
def QwH:=zP 2259 QfF
def QwI:=zP 2243 QfE
def QwJ:=zP 2243 Qoo
def QfG:=zB ⟨u_d,2243,8,18253613217,36507223122,u_6,2080,2340,[(QbH,4),(QN,4)]⟩ (E QwI (E QwJ a3))
def QwK:=zP 2259 QfG
def QwL:=zM QcT 210 Qrt j_I
def QwM:=zP 2259 QwL
def QfH:=zB ⟨QcS,2259,10,19092474017,36524000338,QJ,QY,9312354,[(u_c,8),(54525955250,9),(u_d,9),(QcT,7)]⟩ (E QwE (E QwH (E QwK (E QwM a3))))
def QwN:=zP 3039 QfH
def Qop:=zR QwN
def Qoq:=zM 55616471091 2273 Qru QbS
def QwO:=zP 3055 Qoq
def Qor:=zR QwO
def Qos:=zM u_D 594 Qrv Qe
def QwP:=zP 882 Qos
def Qot:=zM 30064772892 802 Qrw Qe
def QwQ:=zP 882 Qot
def QwR:=zM 22900901205 370 Qrx j_6
def QwS:=zP 882 QwR
def QwT:=zM QcF 880 Qry j_6
def QwU:=zP 882 QwT
def QbU:=zB ⟨QcM,882,10,18522046981,13103007064,QZ,QY,8788130,[(u_D,8),(30064772892,8),(22900901205,9),(QcF,9)]⟩ (E QwP (E QwQ (E QwS (E QwU a3))))
def QwV:=zP 1014 QbU
def QwW:=zM QdZ 498 Qrz j_e
def QwX:=zP 1014 QwW
def QfI:=zM QbI 418 QrA Qe
def QwY:=zP 934 QfI
def QwZ:=zM QbJ 420 QrB Qe
def Qxa:=zP 934 QwZ
def Qxb:=zP 934 Qot
def Qas:=zB ⟨u_W,710,6,1073750656,10737455168,QX,0,0,[]⟩ a3
def Qou:=zM 58254 902 QrC Qas
def Qxc:=zP 934 Qou
def Qov:=zB ⟨Qbs,934,10,17179878020,15032501530,Qeo,QY,9316514,[(QbI,8),(QbJ,8),(30064772892,8),(58254,7)]⟩ (E QwY (E Qxa (E Qxb (E Qxc a3))))
def Qxd:=zP 1014 Qov
def Qxe:=zM QcU 500 QrD j_e
def Qxf:=zP 1012 Qxe
def Qxg:=zB ⟨Qea,1012,11,18555609093,15250608154,Qaa,32,32,[(QcU,11)]⟩ (E Qxf a3)
def Qxh:=zP 1014 Qxg
def Qxi:=zP 1014 Qos
def Qow:=zM 469763868 786 QrE Qe
def Qxj:=zP 1014 Qow
def Qxk:=zB ⟨33806219231,1014,13,18555609733,15250609498,Qep,u_7,40357996706,[(QcM,11),(QdZ,11),(Qbs,11),(Qea,12),(u_D,8),(469763868,8)]⟩ (E QwV (E QwX (E Qxd (E Qxh (E Qxi (E Qxj a3))))))
def Qxl:=zP 3062 Qxk
def Qox:=zR Qxl
def Qxm:=zM 31632656192 882 QrF QbU
def Qxn:=zP 3063 Qxm
def Qoy:=zR Qxn
def Qxo:=zM QbJ 417 QrG Qe
def Qxp:=zP 2481 Qxo
def Qxq:=zM u_A 2209 QrH Qe
def Qxr:=zP 2481 Qxq
def QbV:=zB ⟨QdQ,1123,7,QdR,34359940176,QE,0,0,[]⟩ a3
def Qoz:=zM QcL 2353 QrI QbV
def Qxs:=zP 2481 Qoz
def Qxt:=zM QbK 160 QrJ j_2
def Qxu:=zP 2481 Qxt
def QoA:=zB ⟨Qbt,2481,10,QcK,40869511186,QJ,QY,10102946,[(QbJ,8),(u_A,8),(QcL,8),(QbK,4)]⟩ (E Qxp (E Qxr (E Qxs (E Qxu a3))))
def Qxv:=zP 2993 QoA
def Qxw:=zB ⟨QdM,2993,11,QcK,49593696282,Qaa,32,32,[(Qbt,11)]⟩ (E Qxv a3)
def Qxx:=zP 3067 Qxw
def QoB:=zR Qxx
def Qxy:=zM Qeb 945 QrK QbU
def Qxz:=zP 3069 Qxy
def QoC:=zR Qxz
def QxA:=zP 3070 QbU
def QoD:=zR QxA
abbrev QH:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbB,QbC,QbD,QbE,u_8]
def QxB:=zM u_z 2161 QrL Qdi
def QxC:=zP 2163 QxB
def QbW:=zB ⟨53435636849,2163,9,u_h,34376717392,QD,32,32,[(u_z,9)]⟩ (E QxC a3)
def Qj:=zB ⟨u_t,646,7,17179878016,10737517568,QX,0,0,[]⟩ a3
abbrev QxD:List (Ql (Qh 6) QH):=[Qa 1814623790746 1254130459264 h9 QH (V 0x1680d004a0224673493212e519f) QaY,Qa 1718412904025 1718255616513 h9 QH (V 0x72840a8a86670434d53497db7641405d24468d8) QbT,Qa 3420689796209 u_h h9 QH (V 17854252137) QbW,Qa 1718406350400 Qec h9 QH (V 0x8e87e78a444a34940615c05b118) Qe,Qa 1786706503296 1099511636608 h9 QH (V 37187123173) Qj,Qa 1924615110684 550024249348 h9 QH (V 0x8e87e68a744434240315c05a11b) Qe,Qa 1787142604416 1649569432192 h9 QH (V 0x7686257278ca78788916701911b) QS,Qa 1535450809728 292057776256 h9 QH (V 0x8e87e58a644a347408166065120) Qe,Qa 1535450899862 1529008365700 h9 QH (V 0x72810a59040a6660484ce3427e07651475c24488e0) QbT,Qa 1466009911296 362119430144 h9 QH (V 0x8e88a67a42dc29a198166120024) Qae,Qa 3849230224896 1650072750592 h9 QH (V 0x7686297278ca78b88916702811b) QS,Qa 3419867709489 3316788494369 h9 QH (V 0x7686247298c4780885) QS,Qa 1924615112448 275146342912 h9 QH (V 0x8e87e78a644a34940815c05b11a) Qe,Qa 1718406348825 550024249345 h9 QH (V 0x8e87e48a744434040315c05811b) Qe,Qa 1535450808342 Qed h9 QH (V 0x8e87e68a5444342401165060126) Qe,Qa 3489661132800 2216203132928 h9 QH (V 0x8e87e58a9450169065128) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QxE:N a9 (B 3071) 14 (B 3071):=Qk 3071 6 QH (Qi QH) QxD (by decide +kernel) (by decide +kernel)
def QaB:=zB ⟨u_L,594,6,1610615296,43100667968,QX,0,0,[]⟩ a3
def QxF:=zM 53687094450 1155 QrM QaB
def QxG:=zP 1411 QxF
def QxH:=zM 55834578228 1283 QrN QaB
def QxI:=zP 1411 QxH
def QxJ:=zP 1411 j_4
def QxK:=zM u_y 1026 (V 8003978) j_2
def QxL:=zP 1411 QxK
def QxM:=zB ⟨u_K,1411,8,17179871396,40802190610,QE,QY,9586785,[(53687094450,7),(55834578228,7),(QN,4),(u_y,4)]⟩ (E QxG (E QxI (E QxJ (E QxL a3))))
def QoE:=zM u_u 1107 QrO QxM
def QxN:=zP 3155 QoE
def QxO:=zM 62159585337 3153 QrP Qdi
def QxP:=zP 3155 QxO
def QxQ:=zM u_L 2130 QrQ j_c
def QxR:=zP 3155 QxQ
def QxS:=zM Qee 3075 QrR j_c
def QxT:=zP 3155 QxS
def QoF:=zB ⟨QcP,3155,10,19058919969,43100669016,QG,QY,9320545,[(u_u,9),(62159585337,9),(u_L,7),(Qee,7)]⟩ (E QxN (E QxP (E QxR (E QxT a3))))
def QxU:=zP 3551 QoF
def QoG:=zR QxU
def QxV:=zM QcP 3171 QrS Qog
def QxW:=zP 3567 QxV
def QoH:=zR QxW
def QxX:=zP 2530 QfI
def QxY:=zM u_d 2274 QrT QfC
def QxZ:=zP 2530 QxY
def Qya:=zM QN 2080 QrU j_2
def Qyb:=zP 2402 Qya
def QfJ:=zB ⟨35433617472,70,4,1073743872,34359873600,255,0,0,[]⟩ a3
def Qyc:=zM Qef 290 QrV QfJ
def Qyd:=zP 2402 Qyc
def Qye:=zB ⟨QdC,67,4,1073743905,34359738432,255,0,0,[]⟩ a3
def Qyf:=zM 22548578325 352 QrW Qye
def Qyg:=zP 2402 Qyf
def QeI:=zB ⟨QdV,2402,8,18253613093,38654707024,u_6,u_5,145636,[(QN,4),(Qef,5),(22548578325,5)]⟩ (E Qyb (E Qyd (E Qyg a3)))
def Qyh:=zP 2530 QeI
def Qyi:=zB ⟨35433617505,71,5,1073743905,34359873600,65535,0,0,[]⟩ a3
def Qyj:=zM 54760833075 2272 QrX Qyi
def Qyk:=zP 2530 Qyj
def Qyl:=zB ⟨35987265600,86,5,1610614784,34376650816,32767,0,0,[]⟩ a3
def Qym:=zM 57982058550 2464 QrY Qyl
def Qyn:=zP 2530 Qym
def QfK:=zB ⟨u_k,2530,10,QdW,QdX,QD,u_a,613554274,[(QbI,8),(u_d,9),(QdV,9),(54760833075,6),(57982058550,6)]⟩ (E QxX (E QxZ (E Qyh (E Qyk (E Qyn a3)))))
def Qyo:=zM u_U 3426 QrZ QfK
def Qyp:=zP 3570 Qyo
def Qyq:=zP 2483 QoA
def Qyr:=zB ⟨58888252854,2483,11,18018740388,40869512466,QM,32,32,[(Qbt,11)]⟩ (E Qyq a3)
def Qys:=zM u_V 3506 Qsa Qyr
def Qyt:=zP 3570 Qys
def QfL:=zM u_D 1106 Qsb Qe
def Qyu:=zP 3570 QfL
def QoI:=zM QcF 1392 Qsc QbV
def Qyv:=zP 3570 QoI
def Qyw:=zM 48318385005 2402 Qsd QeI
def Qyx:=zP 2546 Qyw
def Qyy:=zM QbL 225 Qse j_c
def Qyz:=zP 741 Qyy
def QyA:=zM u_r 609 Qsf j_c
def QyB:=zP 741 QyA
def QyC:=zM u_t 676 Qsg QaB
def QyD:=zP 741 QyC
def QyE:=zB ⟨QdG,741,9,18253619841,10737521754,QZ,u_5,141474,[(QbL,7),(u_r,7),(u_t,7)]⟩ (E Qyz (E QyB (E QyD a3)))
def QyF:=zM 16357786575 498 Qgq QyE
def QyG:=zP 2546 QyF
def QfM:=zM u_q 210 Qgr j_c
def QyH:=zP 2546 QfM
def QyI:=zM u_T 402 Qgs j_c
def QyJ:=zP 2546 QyI
def Qdk:=zB ⟨40802347430,391,7,10404,40802337026,QE,0,0,[]⟩ a3
def QyK:=zM QdD 2288 Qgt Qdk
def QyL:=zP 2546 QyK
def QfN:=zB ⟨QdI,787,7,536873508,47445967112,QE,0,0,[]⟩ a3
def QyM:=zM 49073356845 2416 Qgu QfN
def QyN:=zP 2546 QyM
def QeJ:=zM 585 66 (V 37639160521) j_2
def QyO:=zP 2546 QeJ
def QyP:=zM 780 258 Qgv j_2
def QyQ:=zP 2546 QyP
def QyR:=zB QaH (E Qyx (E QyG (E QyH (E QyJ (E QyL (E QyN (E QyO (E QyQ a3)))))))) QsF
def QyS:=zP 3570 QyR
def QyT:=zP 1266 QfL
def QyU:=zP 1266 QfM
def QyV:=zM u_r 1122 Qgy j_c
def QyW:=zP 1266 QyV
def QyX:=zP 1266 QeJ
def QbX:=zB ⟨212211,2243,6,10401,201810,QE,0,0,[]⟩ a3
def QoJ:=zM QdF 1202 Qgz QbX
def QyY:=zP 1266 QoJ
def QyZ:=zM 29444014107 1264 QgA QbX
def Qza:=zP 1266 QyZ
def QfO:=zB QaI (E QyT (E QyU (E QyW (E QyX (E QyY (E Qza a3)))))) QsH
def Qzb:=zP 3570 QfO
def Qzc:=zP 3570 QeJ
def Qzd:=zB Qab (E Qyp (E Qyt (E Qyu (E Qyv (E QyS (E Qzb (E Qzc a3))))))) QsL
def Qze:=zP 3574 Qzd
def QoK:=zR Qze
def Qzf:=zM u_E 432 QgH QaB
def Qzg:=zP 946 Qzf
def Qzh:=zP 946 Qow
def Qzi:=zP 946 QfI
def QfP:=zB ⟨Qeb,946,10,17481859716,15233713434,QZ,u_5,141475,[(u_E,7),(469763868,8),(QbI,8)]⟩ (E Qzg (E Qzh (E Qzi a3)))
def Qzj:=zM 31632656192 1394 QgI QfP
def Qzk:=zP 3575 Qzj
def QoL:=zR Qzk
def QaZ:=zB ⟨QcO,197,5,1073750049,36507357186,QX,0,0,[]⟩ a3
def Qzl:=zM QbL 226 QgJ QaZ
def Qzm:=zP 742 Qzl
def Qzn:=zM QdO 228 QgK QaZ
def Qzo:=zP 742 Qzn
def Qzp:=zM u_r 610 QgL QaZ
def Qzq:=zP 742 Qzp
def QoM:=zB ⟨112347,710,6,8833,103514,4294967295,0,0,[]⟩ a3
def Qzr:=zM Qeg 678 QgM QoM
def Qzs:=zP 742 Qzr
def QfQ:=zB ⟨QdG,742,9,18253619841,10737521754,QZ,QY,9058531,[(QbL,6),(QdO,6),(u_r,6),(Qeg,7)]⟩ (E Qzm (E Qzo (E Qzq (E Qzs a3))))
def Qzt:=zM QdG 1251 QgN QfQ
def Qzu:=zP 3315 Qzt
def QoN:=zM 45771 195 QgO QaZ
def Qzv:=zP 3315 QoN
def QoO:=zM u_W 226 QgP QaZ
def Qzw:=zP 3315 QoO
def Qzx:=zM u_t 1186 QgQ QaZ
def Qzy:=zP 3315 Qzx
def QeK:=zB ⟨419534425,595,6,268435969,151098456,134217727,0,0,[]⟩ a3
def Qzz:=zM 419534425 1107 QgR QeK
def QzA:=zP 3315 Qzz
def QzB:=zM 62277263418 3233 QgS QeK
def QzC:=zP 3315 QzB
def QzD:=zP 2291 QoN
def QzE:=zP 2291 QoO
def QzF:=zM 46171074603 2273 QgT QoM
def QzG:=zP 2291 QzF
def QoP:=zB ⟨46892497643,2291,9,1644178081,45248319562,QM,u_5,141539,[(45771,6),(u_W,6),(46171074603,7)]⟩ (E QzD (E QzE (E QzG a3)))
def QzH:=zP 3315 QoP
def QzI:=zM 64340868800 3314 QgU QoP
def QzJ:=zP 3315 QzI
def QoQ:=zB ⟨QcG,1139,8,QcV,8741033048,QcW,0,0,[]⟩ a3
def QzK:=zP 3315 QoQ
def QzL:=zM 63351009339 3297 QgV QoQ
def QzM:=zP 3315 QzL
def QzN:=zM 721596459 2257 QgW QbX
def QzO:=zP 3315 QzN
def QzP:=zM 29444124672 1264 QgX QbX
def QzQ:=zP 3315 QzP
def QzR:=zM QdH 2147 QgY QbX
def QzS:=zP 3315 QzR
def QzT:=zM u_X 3122 QgZ QbX
def QzU:=zP 3315 QzT
def QfR:=zB ⟨956538489,2643,8,805308961,151229528,QZ,0,0,[]⟩ a3
def QzV:=zM 63250341946 3252 Qha QfR
def QzW:=zP 3254 QzV
def QzX:=zB ⟨Qbo,2259,8,838871201,16979026,QG,0,0,[]⟩ a3
def QzY:=zM 63250108090 3250 Qhb QzX
def QzZ:=zP 3254 QzY
def QAa:=zB ⟨973319866,2710,8,838871712,134448154,QG,0,0,[]⟩ a3
def QAb:=zM 973319866 3222 Qhc QAa
def QAc:=zP 3254 QAb
def QAd:=zM Qee 3106 Qhd QaZ
def QAe:=zP 3254 QAd
def QAf:=zP 3254 QoJ
def QoR:=zB ⟨63250345658,3254,10,18018740896,45231604762,QM,u_a,596777057,[(63250341946,9),(63250108090,9),(973319866,9),(Qee,6),(QdF,7)]⟩ (E QzW (E QzZ (E QAc (E QAe (E QAf a3)))))
def QAg:=zM 990101243 3283 Qhe QoR
def QAh:=zP 3315 QAg
def QAi:=zM 63250345658 3251 Qhf QoR
def QAj:=zP 3315 QAi
def QAk:=zB Qf (E Qzu (E Qzv (E Qzw (E Qzy (E QzA (E QzC (E QzH (E QzJ (E QzK (E QzM (E QzO (E QzQ (E QzS (E QzU (E QAh (E QAj a3)))))))))))))))) QsW
def QAl:=zP 3579 QAk
def QoS:=zR QAl
def QAm:=zM Qeh 3169 Qhz QfG
def QAn:=zP 3441 QAm
def QAo:=zM QdT 3184 QhA QfG
def QAp:=zP 3441 QAo
def QAq:=zM u_Y 353 QhB Qj
def QAr:=zP 3441 QAq
def QAs:=zM 61069069880 3121 QhC Qdj
def QAt:=zP 3377 QAs
def QoT:=zB ⟨u_I,3377,9,17985178148,47445968152,QJ,32,32,[(61069069880,9)]⟩ (E QAt a3)
def QAu:=zP 3441 QoT
def QAv:=zM 1625 1089 QhD Qax
def QAw:=zP 3441 QAv
def QAx:=zM 1820 1281 QhE Qax
def QAy:=zP 3441 QAx
def QAz:=zM 201327372 273 QhF Qax
def QAA:=zP 3441 QAz
def QAB:=zB ⟨66521665405,3441,11,19058919973,47462745432,QM,u_8,2652788635810,[(Qeh,9),(QdT,9),(u_Y,8),(u_I,10),(1625,5),(1820,5),(201327372,5)]⟩ (E QAn (E QAp (E QAr (E QAu (E QAw (E QAy (E QAA a3)))))))
def QAC:=zP 3581 QAB
def QoU:=zR QAC
def QAD:=zM QcM 1394 QhG QfP
def QAE:=zP 3582 QAD
def QoV:=zR QAE
abbrev Qaf:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbB,QbC,QbD,QbF,u_8]
def QAF:=zP 1111 QoE
def QeL:=zB ⟨QcG,1111,9,QcV,8741033048,QcW,32,32,[(u_u,9)]⟩ (E QAF a3)
def QAG:=zM u_Z 1426 QhH Qas
def QAH:=zP 1458 QAG
def QAI:=zM u_E 1456 QhI Qas
def QAJ:=zP 1458 QAI
def QC:=zB ⟨u_o,133,3,8224,131074,15,0,0,[]⟩ a3
def QoW:=zM 390 386 QhJ QC
def QAK:=zP 1458 QoW
def QAL:=zM Qbn 1296 QhK QC
def QAM:=zP 1458 QAL
def QoX:=zM u_f 1312 QhL QC
def QAN:=zP 1458 QoX
def Qba:=zB ⟨23991420310,1458,8,17481859204,6509561106,QE,u_a,613566561,[(u_Z,7),(u_E,7),(390,4),(Qbn,4),(u_f,4)]⟩ (E QAH (E QAJ (E QAK (E QAM (E QAN a3)))))
def QAO:=zM 31138514781 1379 QhM Qba
def QAP:=zP 1395 QAO
def QAQ:=zM u_q 722 QhN Qas
def QAR:=zP 1746 QAQ
def QAS:=zM u_v 1234 QhO Qas
def QAT:=zP 1746 QAS
def QAU:=zM 195 194 QhP QC
def QAV:=zP 1746 QAU
def QAW:=zM 585 578 QhQ QC
def QAX:=zP 1746 QAW
def QAY:=zM u_j 208 QhR QC
def QAZ:=zP 1746 QAY
def QBa:=zM Qbp 1104 QhS QC
def QBb:=zP 1746 QBa
def Qdl:=zB ⟨452986587,1746,8,301990529,150996058,QE,u_7,39268272225,[(u_q,7),(u_v,7),(195,4),(585,4),(u_j,4),(Qbp,4)]⟩ (E QAR (E QAT (E QAV (E QAX (E QAZ (E QBb a3))))))
def QBc:=zM u_u 1139 QhT Qdl
def QBd:=zP 1395 QBc
def QBe:=zM u_Y 355 QhU Qas
def QBf:=zP 1395 QBe
def QBg:=zM u_r 1123 QhV Qas
def QBh:=zP 1395 QBg
def QBi:=zM 27262977600 1138 QhW Qas
def QBj:=zP 1395 QBi
def QBk:=zM 469878556 1299 QhX QeK
def QBl:=zP 1395 QBk
def QBm:=zM 30064887580 1315 QhY QeK
def QBn:=zP 1395 QBm
def QoY:=zB QaJ (E QAP (E QBd (E QBf (E QBh (E QBj (E QBl (E QBn a3))))))) QsY
def QBo:=zP 1403 QoY
def QBp:=zB ⟨31632775005,1403,11,18523357701,13109417304,Qib,32,32,[(31625172829,11)]⟩ (E QBo a3)
abbrev QBq:List (Ql (Qh 6) Qaf):=[Qa 1718406452825 1168499540481 h9 Qaf (V 36095805608) QeL,Qa 1718412904025 1718255616513 h9 Qaf (V 0x72710359541b8896680434d53677ca7641405d24588c6) QbT,Qa 1744830568025 636728902145 h9 Qaf (V 0x16710f06100946836230a2e41de) QaY,Qa 1718406350400 Qec h9 Qaf (V 0x8e77e88a445b35c41814904a106) Qe,Qa 1717986920025 1099511628289 h9 Qaf (V 0x8e77e48a844334040414904610a) Qe,Qa 1924622452508 1924414833156 h9 Qaf (V 0x72710359541b8896680434d53677ca7661425d445a8c8) QbT,Qa 2024497481565 18523357701 h9 Qaf (V 68666430473256) QBp,Qa 907311841293 550829555717 h9 Qaf (V 0x8a78667e44263e035e2832421c0) Qj,Qa 1924615112448 275146342912 h9 Qaf (V 0x8e77e88a645b35c41a14904a108) Qe,Qa 1744830464025 568009424897 h9 Qaf (V 0x8a78687e44033c43402a82671de) Qj]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QBr:N a9 (B 3583) 14 (B 3583):=Qk 3583 6 Qaf (Qi Qaf) QBq (by decide +kernel) (by decide +kernel)
def QBs:=zM Qbs 1671 Qic Qov
def QBt:=zP 3807 QBs
def QoZ:=zR QBt
def QBu:=zM 469763868 1539 Qid Qe
def QBv:=zP 3751 QBu
def QBw:=zM 906190902 3205 Qie QeI
def QBx:=zP 3207 QBw
def QBy:=zB ⟨Qbl,3207,9,838871204,67323154,QG,32,32,[(906190902,9)]⟩ (E QBx a3)
def QBz:=zP 3751 QBy
def QBA:=zM QdK 3233 Qif QeI
def QBB:=zP 3751 QBA
def QBC:=zB ⟨54526160000,1174,7,18018740352,36507419648,QE,0,0,[]⟩ a3
def QBD:=zM 771754926 2691 Qig QBC
def QBE:=zP 3751 QBD
def Qpa:=zM u_J 1698 Qih Qdk
def QBF:=zP 3750 Qpa
def QBG:=zM QdP 3618 Qii Qdk
def QBH:=zP 3750 QBG
def QBI:=zM Qbr 3236 Qij QfN
def QBJ:=zP 3750 QBI
def QBK:=zB ⟨45801971754,661,6,570433568,45231538186,4294967295,0,0,[]⟩ a3
def QBL:=zM 1006882560 3590 Qik QBK
def QBM:=zP 3750 QBL
def QBN:=zB ⟨Qbq,3750,10,18018740864,49593697536,QO,QY,9316514,[(u_J,8),(QdP,8),(Qbr,8),(1006882560,7)]⟩ (E QBF (E QBH (E QBJ (E QBM a3))))
def QBO:=zP 3751 QBN
def QBP:=zP 3751 Qpa
def QBQ:=zM 100663302 129 Qil j_2
def QBR:=zP 3751 QBQ
def QBS:=zB ⟨67612438462,3751,12,18018740900,49593697562,Qdc,u_8,2787997005988,[(469763868,8),(Qbl,10),(QdK,9),(771754926,8),(Qbq,11),(u_J,8),(100663302,4)]⟩ (E QBv (E QBz (E QBB (E QBE (E QBO (E QBP (E QBR a3)))))))
def QBT:=zP 3823 QBS
def Qpb:=zR QBT
def QfS:=zM u_T 658 Qim Qj
def QBU:=zP 3766 QfS
def QBV:=zM u_Z 1170 Qin Qj
def QBW:=zP 3766 QBV
def Qpc:=zM 369188886 1172 Qio Qj
def QBX:=zP 3766 Qpc
def Qpd:=zM u_E 1200 Qip Qj
def QBY:=zP 3766 Qpd
def QBZ:=zP 2710 QfS
def QCa:=zP 662 QfE
def QCb:=zM QbK 132 Qiq QP
def QCc:=zP 662 QCb
def QCd:=zM QbG 514 Qir QP
def QCe:=zP 662 QCd
def QCf:=zB ⟨28353603200,662,8,QdY,10871735296,u_6,u_5,149796,[(QbH,4),(QbK,4),(QbG,4)]⟩ (E QCa (E QCc (E QCe a3)))
def QCg:=zM u_x 2694 QeY QCf
def QCh:=zP 2710 QCg
def Qpe:=zM 158118 2182 Qis QaR
def QCi:=zP 2710 Qpe
def Qpf:=zM 637689894 2196 Qit QaR
def QCj:=zP 2710 Qpf
def Qpg:=zM 390 130 Qiu QP
def QCk:=zP 2710 Qpg
def Qph:=zM 780 514 Qiv QP
def QCl:=zP 2710 Qph
def Qpi:=zM 24582 132 Qiw QP
def QCm:=zP 2710 Qpi
def Qpj:=zM 100663302 144 Qix QP
def QCn:=zP 2710 Qpj
def QeM:=zB ⟨u_F,2710,10,570436260,201507082,QG,u_Q,169778556581986,[(u_T,8),(u_x,9),(158118,7),(637689894,7),(390,4),(780,4),(24582,4),(100663302,4)]⟩ (E QBZ (E QCh (E QCi (E QCj (E QCk (E QCl (E QCm (E QCn a3))))))))
def QCo:=zP 3766 QeM
def QCp:=zM Qbl 3222 Qiy QeM
def QCq:=zP 3766 QCp
def QCr:=zP 647 Qj
def Qpk:=zB ⟨Qeg,647,8,17179878016,10737517594,4294967295,32,32,[(u_t,8)]⟩ (E QCr a3)
def QCs:=zP 663 Qpk
def QCt:=zB ⟨28353603226,663,9,QdY,10871735322,QaA,32,32,[(Qeg,9)]⟩ (E QCs a3)
def QCu:=zM 257982 3718 QeY QCt
def QCv:=zP 3766 QCu
def QCw:=zM 58254 646 Qiz Qj
def QCx:=zP 1718 QCw
def QCy:=zP 1718 QfS
def QCz:=zP 1718 Qpc
def QCA:=zP 1718 Qpd
def QCB:=zM 234881038 656 QiA Qax
def QCC:=zP 1718 QCB
def QCD:=zM 335626260 1044 QiB Qax
def QCE:=zP 1718 QCD
def QCF:=zM 6442475526 164 QiC Qax
def QCG:=zP 1718 QCF
def QCH:=zM Qef 1058 QiD Qax
def QCI:=zP 1718 QCH
def Qpl:=zB ⟨32715696030,1718,11,17481867908,15233828122,Qaa,u_Q,169778556582115,[(58254,8),(u_T,8),(369188886,8),(u_E,8),(234881038,5),(335626260,5),(6442475526,5),(Qef,5)]⟩ (E QCx (E QCy (E QCz (E QCA (E QCC (E QCE (E QCG (E QCI a3))))))))
def QCJ:=zP 3766 Qpl
def QCK:=zM 771754926 2706 QiE QfF
def QCL:=zP 3762 QCK
def QCM:=zM 905973174 3218 QiF QfF
def QCN:=zP 3762 QCM
def QCO:=zM 32715571230 1712 QiG Qpk
def QCP:=zP 3762 QCO
def QCQ:=zM u_I 3634 QiH QoT
def QCR:=zP 3762 QCQ
def Qpm:=zB ⟨35987263521,101,5,1610612769,34376650752,65535,0,0,[]⟩ a3
def QCS:=zM 3510 3202 QiI Qpm
def QCT:=zP 3762 QCS
def QCU:=zM 3900 3586 QiJ Qpm
def QCV:=zP 3762 QCU
def QCW:=zB ⟨u_V,3762,11,18018732708,49593451802,QM,u_7,40357996706,[(771754926,9),(905973174,9),(32715571230,9),(u_I,10),(3510,6),(3900,6)]⟩ (E QCL (E QCN (E QCP (E QCR (E QCT (E QCV a3))))))
def QCX:=zP 3766 QCW
def QCY:=zP 3766 Qpe
def QCZ:=zP 3766 Qpf
def QDa:=zM Qbm 3120 QiK QaR
def QDb:=zP 3766 QDa
def QDc:=zM 56706993460 3122 QiL Qdj
def QDd:=zP 3766 QDc
def Qpn:=zB ⟨49073356845,865,7,1610612773,47462744072,QE,0,0,[]⟩ a3
def QDe:=zM 872631604 3094 QiM Qpn
def QDf:=zP 3766 QDe
def QDg:=zM QdI 2610 QiN Qpn
def QDh:=zP 3766 QDg
def QDi:=zP 3766 Qpg
def QDj:=zP 3766 Qph
def QDk:=zP 3766 Qpi
def QDl:=zP 3766 Qpj
def QDm:=zM Qbn 1040 QiO QP
def QDn:=zP 3766 QDm
def QDo:=zM u_f 1056 QiP QP
def QDp:=zP 3766 QDo
def QDq:=zB Qb (E QBU (E QBW (E QBX (E QBY (E QCo (E QCq (E QCv (E QCJ (E QCX (E QCY (E QCZ (E QDb (E QDd (E QDf (E QDh (E QDi (E QDj (E QDk (E QDl (E QDn (E QDp a3))))))))))))))))))))) Qty
def QDr:=zP 3830 QDq
def Qpo:=zR QDr
def QDs:=zP 1782 Qpl
def Qpp:=zB ⟨33806219231,1782,12,18555609733,15250609498,Qep,32,32,[(32715696030,12)]⟩ (E QDs a3)
def QDt:=zM 33814345664 1782 QjF Qpp
def QDu:=zP 3831 QDt
def Qpq:=zR QDu
def QDv:=zM QcU 1265 QjG QfO
def QDw:=zP 3835 QDv
def Qpr:=zR QDw
def QDx:=zM Qeb 1713 QjH QfP
def QDy:=zP 3837 QDx
def Qps:=zR QDy
def QDz:=zP 3838 Qpp
def Qpt:=zR QDz
abbrev QV:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbB,QbC,QbE,QbF,u_8]
def QDA:=zP 966 j_S
def QbY:=zB ⟨195567,966,9,10917,184650,QD,32,32,[(u_n,9)]⟩ (E QDA a3)
def QDB:=zP 978 j_Y
def Qbb:=zB ⟨788532207,978,9,570428069,218104138,QD,32,32,[(u_R,9)]⟩ (E QDB a3)
def QDC:=zM 16106189775 483 QjI QfQ
def QDD:=zP 2531 QDC
def QDE:=zB ⟨50466061295,2531,10,1073752741,49392308554,QO,32,32,[(16106189775,10)]⟩ (E QDD a3)
abbrev QDF:List (Ql (Qh 6) QV):=[Qa 1924615227164 1649535877636 h9 QV (V 0x8663ce6da0c82427a730e61a0021888a810a) QeL,Qa 962076402574 412317917828 h9 QV (V 0x1660ce04800209446734930e3952e5188213) QbY,Qa 962076402574 962073731716 h9 QV (V 0x1660ce0480020947676cf64960e6952e524d188213) Qbb,Qa 1535450808342 Qed h9 QV (V 0x8e67e88a5460365428142044) Qe,Qa 1924145350428 1099511628292 h9 QV (V 0x8e67e78a844834940a142043) Qe,Qa 1924622452508 1924414833156 h9 QV (V 0x16611a0c80020942e729b18821576861a696) QfD,Qa 1512197588352 275179896960 h9 QV (V 0x8a68687e54083ca34729a25c1d9) Qj,Qa 962072731662 549755822084 h9 QV (V 0x8e67e58a744e40f142103) Qe,Qa 962072732544 274877915776 h9 QV (V 623333447942857352) Qj,Qa 3229815602159 68719487653 h9 QV (V 0x3e63a74693253648678268e97a47e50c808914b007046) QDE,Qa 3839549767680 2286835204096 h9 QV (V 0x4262a51287298a432019f02462345a2d9169) QbW,Qa 2094299875230 17481859716 h9 QV (V 0x3e66e085a0c82423a732561f79900718142872210a) QoY]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QDG:N a9 (B 3839) 14 (B 3839):=Qk 3839 6 QV (Qi QV) QDF (by decide +kernel) (by decide +kernel)
def QDH:=zM QdZ 1363 QjJ j_e
def QDI:=zP 3935 QDH
def Qpu:=zR QDI
def QDJ:=zP 3951 Qok
def Qpv:=zR QDJ
def QDK:=zM u_k 3426 QjK QfK
def QDL:=zP 3430 QDK
def QDM:=zM 54761045235 3174 QjL j_e
def QDN:=zP 3430 QDM
def QDO:=zM 29444015808 1618 QjM j_a
def QDP:=zP 1622 QDO
def QDQ:=zM Qbw 1108 QjN Qae
def QDR:=zP 1622 QDQ
def QDS:=zM u_W 582 QjO QaB
def QDT:=zP 1622 QDS
def QDU:=zM u_t 1542 QjP QaB
def QDV:=zP 1622 QDU
def Qpw:=zB ⟨29444126400,1622,10,18555609728,10888516672,QJ,QY,9320609,[(29444015808,9),(Qbw,8),(u_W,7),(u_t,7)]⟩ (E QDP (E QDR (E QDT (E QDV a3))))
def QDW:=zM QcE 2406 QjQ Qpw
def QDX:=zP 3430 QDW
def QDY:=zM QbJ 1316 QjR Qe
def QDZ:=zP 3430 QDY
def QEa:=zM u_A 3108 QjS Qe
def QEb:=zP 3430 QEa
def Qpx:=zM u_i 2118 QjT Qae
def QEc:=zP 3430 Qpx
def QEd:=zM 158118 2310 QjU Qae
def QEe:=zP 3430 QEd
def Qpy:=zM 12291 68 QjV j_2
def QEf:=zP 3430 Qpy
def QEg:=zM 24582 260 QjW j_2
def QEh:=zP 3430 QEg
def QEi:=zM 1235 1090 QjX QfJ
def QEj:=zP 3430 QEi
def QEk:=zB ⟨35987130432,82,4,1610614784,34376515648,511,0,0,[]⟩ a3
def QEl:=zM 455 322 QjY QEk
def QEm:=zP 3430 QEl
def QEn:=zB ⟨59056029175,3430,12,18253621413,40802407762,QO,QjZ,Qka,[(u_k,11),(54761045235,11),(QcE,11),(QbJ,8),(u_A,8),(u_i,8),(158118,8),(12291,4),(24582,4),(1235,5),(455,5)]⟩ (E QDL (E QDN (E QDX (E QDZ (E QEb (E QEc (E QEe (E QEf (E QEh (E QEj (E QEm a3)))))))))))
def QEo:=zP 3958 QEn
def Qpz:=zR QEo
def QEp:=zM 57996438912 3366 Qkb QbU
def QEq:=zP 3959 QEp
def QpA:=zR QEq
def QEr:=zM 7516221447 353 Qkc Qj
def QEs:=zP 2915 QEr
def QEt:=zM u_n 2627 Qkd Qdj
def QEu:=zP 2915 QEt
def QEv:=zM u_x 2819 Qke Qdj
def QEw:=zP 2915 QEv
def QEx:=zM 3221237760 96 (V 31362959583) QP
def QEy:=zP 2915 QEx
def QEz:=zB ⟨52613352512,1120,4,18253613056,34359739456,511,0,0,[]⟩ a3
def QEA:=zM 28679 321 Qkf QEz
def QEB:=zP 2915 QEA
def QEC:=zB ⟨50466061295,2915,11,1073752741,49392308554,QO,u_a,647899299,[(7516221447,8),(u_n,9),(u_x,9),(3221237760,4),(28679,5)]⟩ (E QEs (E QEu (E QEw (E QEy (E QEB a3)))))
def QED:=zP 3963 QEC
def QpB:=zR QED
def QEE:=zM 7516193223 353 Qkg Qj
def QEF:=zP 2933 QEE
def QEG:=zP 3143 Qoi
def QEH:=zB ⟨839068850,1159,7,838871200,197650,QE,0,0,[]⟩ a3
def QEI:=zM 839068850 3079 Qkh QEH
def QEJ:=zP 3143 QEI
def QEK:=zP 3143 Qoj
def QpC:=zB ⟨Qbo,3143,9,838871201,16979026,QG,u_5,153698,[(u_b,7),(839068850,8),(u_j,4)]⟩ (E QEG (E QEJ (E QEK a3)))
def QEL:=zM u_C 2645 Qki QpC
def QEM:=zP 2933 QEL
def QEN:=zM u_F 2837 Qkj QpC
def QEO:=zP 2933 QEN
def QEP:=zB ⟨46892497600,2676,8,1644178048,45248319552,QJ,0,0,[]⟩ a3
def QEQ:=zP 2932 QEP
def QER:=zB ⟨QcQ,2932,9,1644178048,49610412352,Qaa,32,32,[(46892497600,9)]⟩ (E QEQ a3)
def QES:=zP 2933 QER
def QET:=zB ⟨51254590447,2933,12,1644178085,49610412362,Qdc,QY,9054372,[(7516193223,8),(u_C,10),(u_F,10),(QcQ,10)]⟩ (E QEF (E QEM (E QEO (E QES a3))))
def QEU:=zP 3965 QET
def QpD:=zR QEU
def QEV:=zM 57982283190 3366 Qkk QbU
def QEW:=zP 3966 QEV
def QpE:=zR QEW
abbrev QQ:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbB,QbD,QbE,QbF,u_8]
def QEX:=zP 1635 QbV
def QEY:=zM QdH 611 Qkl Qdk
def QEZ:=zP 1635 QEY
def QFa:=zB ⟨50163875886,913,6,570425380,49593450506,4294967295,0,0,[]⟩ a3
def QFb:=zM 237177 1603 Qkm QFa
def QFc:=zP 1635 QFb
def QeN:=zB ⟨61203521145,1635,9,18253613601,42949907544,QZ,u_5,141409,[(QdQ,8),(QdH,8),(237177,7)]⟩ (E QEX (E QEZ (E QFc a3)))
def QFd:=zM 62159822400 1650 Qkn QeN
def QFe:=zP 1906 QFd
def QFf:=zB ⟨66521915200,1906,10,19058919936,47462995264,QeX,32,32,[(62159822400,10)]⟩ (E QFe a3)
def QFg:=zP 1137 QaR
def QFh:=zM Qei 1136 Qko QaR
def QFi:=zP 1137 QFh
def QFj:=zM u_m 96 (V 7648774) QP
def QFk:=zP 1137 QFj
def QFl:=zM u_y 1056 (V 31329396642) QP
def QFm:=zP 1137 QFl
def QFn:=zB ⟨u_e,1137,8,u_h,QdU,QE,QY,9586785,[(u_B,7),(Qei,7),(u_m,4),(u_y,4)]⟩ (E QFg (E QFi (E QFk (E QFm a3))))
def QFo:=zP 1145 QFn
def QpF:=zB ⟨53448281201,1145,9,19067570209,34380710992,QaA,32,32,[(u_e,9)]⟩ (E QFo a3)
abbrev QFp:List (Ql (Qh 6) QQ):=[Qa 488552559047 207232180357 h9 QQ (V 0x1650df00708d4663e03082e425e) QbY,Qa 488552559047 482110087301 h9 QQ (V 0x1650df00708d7666e064d60868e2e425e20c) Qbb,Qa 962072731662 549755822084 h9 QQ (V 0x8e57e68a744134240314204e10f) Qe,Qa 1535450809728 292057776256 h9 QQ (V 0x8e57e88a646836642014704a108) Qe,Qa 1326071152659 155692564481 h9 QQ (V 0x8a58687e44013c43402a42651de) Qj,Qa 1305670059219 1099511627905 h9 QQ (V 0x8e57e48a844134040414704610a) Qe,Qa 2130303780831 1511828488837 h9 QQ (V 0x1650671240a80268e77c38a68247a82c71c9286206) QeH,Qa 2130823874496 69021467264 h9 QQ (V 0x8653e66e80e726478730860a02489941a128) QeL,Qa 2164109871040 18555601536 h9 QQ (V 0x4653a63e73244288df7592c7) QFf,Qa 488552529927 138512695301 h9 QQ (V 0x8a58667e44243e035e2812421c0) Qj,Qa 3435974041650 1099511636000 h9 QQ (V 0x8e57e98a8441345404) Qe,Qa 2405181831360 2267742742656 h9 QQ (V 0x8e58a47a92cd28c19114711100d) Qae,Qa 3838627020855 3729105354789 h9 QQ (V 0x2e58e41665e976829f89e1205a471e1817800024a6620) QpF,Qa 2611340118438 412316862628 h9 QQ (V 0x7656297268c178588214700b108) QS]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QFq:N a9 (B 3967) 14 (B 3967):=Qk 3967 6 QQ (Qi QQ) QFp (by decide +kernel) (by decide +kernel)
def QFr:=zM Qej 658 Qkp Qj
def QFs:=zP 2710 QFr
def QFt:=zM Qby 2182 Qkq Qj
def QFu:=zP 2710 QFt
def QFv:=zM Qbx 2196 Qkr Qj
def QFw:=zP 2710 QFv
def QFx:=zM u_L 2578 Qks Qj
def QFy:=zP 2710 QFx
def QFz:=zB ⟨46892497600,2710,10,1644178048,45248319552,QJ,QY,9054370,[(Qej,8),(Qby,8),(Qbx,8),(u_L,8)]⟩ (E QFs (E QFu (E QFw (E QFy a3))))
def QFA:=zP 3999 QFz
def QpG:=zR QFA
def QFB:=zM QdE 1699 Qkt j_e
def QFC:=zP 4015 QFB
def QpH:=zR QFC
def QFD:=zP 1264 QnW
def QFE:=zM u_g 240 Qgb j_g
def QFF:=zP 1264 QFE
def QFG:=zP 1264 QeG
def QFH:=zP 1264 j_W
def QFI:=zP 1264 j_q
def QFJ:=zB QaK (E QFD (E QFF (E QFG (E QFH (E QFI a3))))) QtA
def QFK:=zM u_e 3122 Qkw QFJ
def QFL:=zP 3254 QFK
def QFM:=zM Qbo 3222 Qkx QeM
def QFN:=zP 3254 QFM
def QFO:=zM u_c 3120 Qky QS
def QFP:=zP 3254 QFO
def QFQ:=zM u_v 1170 Qkz Qj
def QFR:=zP 3254 QFQ
def QFS:=zM u_w 1172 QkA Qj
def QFT:=zP 3254 QFS
def QFU:=zM u_d 3234 QkB j_k
def QFV:=zP 3254 QFU
def QFW:=zM u_i 2182 QkC QaR
def QFX:=zP 3254 QFW
def QFY:=zM QcH 2210 QkD j_I
def QFZ:=zP 3254 QFY
def QGa:=zM u_g 2224 (V 31147693977) j_I
def QGb:=zP 3254 QGa
def QGc:=zM 195 130 QkE QP
def QGd:=zP 3254 QGc
def QGe:=zM 12291 132 QkF QP
def QGf:=zP 3254 QGe
def QGg:=zM u_j 144 QkG QP
def QGh:=zP 3254 QGg
def QGi:=zM Qbp 1040 QkH QP
def QGj:=zP 3254 QGi
def QGk:=zB Qav (E QFL (E QFN (E QFP (E QFR (E QFT (E QFV (E QFX (E QFZ (E QGb (E QGd (E QGf (E QGh (E QGj a3))))))))))))) QtD
def QGl:=zP 4022 QGk
def QpI:=zR QGl
def QGm:=zM 55629843648 3250 QkM QfH
def QGn:=zP 4023 QGm
def QpJ:=zR QGn
def QGo:=zM Qbu 3249 QkN QoF
def QGp:=zP 4027 QGo
def QpK:=zR QGp
def QGq:=zM 46171077355 2725 QkO Qpw
def QGr:=zP 4029 QGq
def QpL:=zR QGr
def QGs:=zM QcS 3250 QkP QfH
def QGt:=zP 4030 QGs
def QpM:=zR QGt
abbrev QW:List Nat:=[63,4032,258048,16515072,Qbz,QbA,QbC,QbD,QbE,QbF,u_8]
abbrev QGu:List (Ql (Qh 6) QW):=[Qa 755917173451 206158701185 h9 QW (V 0x1640cc0460924673493952e5213) QbY,Qa 755917173451 755914515073 h9 QW (V 0x1640cc0460927676cf64960c6952e524d213) Qbb,Qa 3420689796209 u_h h9 QW (V 0x42428611870089e32846915d) QbW,Qa 1717986920025 1099511628289 h9 QW (V 0x8e47e78a844634940a140043) Qe,Qa 1718412904025 1718255616513 h9 QW (V 0x1641180c60922e729b215768696) QfD,Qa 755914289856 68719485568 h9 QW (V 622770497989427846) Qj,Qa 755914289163 549755822081 h9 QW (V 0x8e47e58a744c40f140103) Qe,Qa 2442762649635 2337535950881 h9 QW (V 0x8e48a57a92e929f1a4140101) Qae,Qa 2817498548841 618475293217 h9 QW (V 0x7646297278c678b889140103) QS,Qa 3420689793024 2286801649664 h9 QW (V 0x7646287298e87a98a4169024128) QS,Qa 2862209826816 551366426624 h9 QW (V 0x8e47e98a745835d41b15e064121) Qe,Qa 2442762792960 2200097005568 h9 QW (V 0x8e47e58a944c40c15e065124) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QGv:N a9 (B 4031) 14 (B 4031):=Qk 4031 6 QW (Qi QW) QGu (by decide +kernel) (by decide +kernel)
abbrev QL:List Nat:=[QcX,QbM,QbN,QcY,QbO,u_M,u_s,u_N,u_O,u_P,u_7]
abbrev QGw:List (Ql (Qh 6) QL):=[Qa 2627446305728 2337535959680 h9 QL (V 0x1691200e105f01e46640e2e5288) QaY,Qa 2640331257536 2629593735808 h9 QL (V 0x1690e105f01e0a27666cf64d60c6902e520a) Qbb,Qa 3422870831155 QdJ h9 QL (V 0x42929f12372289e3241810056237854682d915d) QbW,Qa 2561948065810 85899354112 h9 QL (V 0x8e97e68a4466401164) Qe,Qa 2622077575808 2199023264384 h9 QL (V 0x8a98667e54263492a5) Qj,Qa 2621003829824 275951649280 h9 QL (V 0x8e97e58a646134940f15e04610c) Qe,Qa 3593042206720 2491383029760 h9 QL (V 0x7696287268df79988d14d026110) QS,Qa 2907698103552 154619871232 h9 QL (V 0x8e97e78a546035440816505610a) Qe,Qa 3403241488417 3300145496097 h9 QL (V 0x7696247287858a9124) QS,Qa 3042989121536 566935691264 h9 QL (V 0x8e97e68a7466413167053116) Qe,Qa 3266331682978 3092384852128 h9 QL (V 0x2e98e51645e776629f88710159370d1a57a90244a7611) QpF,Qa 2423435297873 224412041217 h9 QL (V 0x8e98a57a42e5184164) Qae,Qa 3884286476288 3300154146816 h9 QL (V 0x7696277287978a9157012127) QS,Qa 3445788508736 1100585370112 h9 QL (V 0x8e97e58a846134941b15e046118) Qe,Qa 2426656523540 Qed h9 QL (V 0x8e97e48a546034240816504410a) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QGx:N a9 (B 4063) 14 (B 4063):=Qk 4063 6 QL (Qi QL) QGw (by decide +kernel) (by decide +kernel)
abbrev Qao:List Nat:=[QcX,QbM,QbN,QcY,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
def QGy:=zM Qeh 1634 QkQ j_k
def QGz:=zP 1762 QGy
def QpN:=zB ⟨63350771451,1762,9,18253613729,45097157722,QD,32,32,[(Qeh,9)]⟩ (E QGz a3)
abbrev QGA:List (Ql (Qh 6) Qao):=[Qa 1306156599133 1305938493957 h9 Qao (V 0x72811859a41b8a86650464c83497ca7641405c24438d8) QbT,Qa 1305921717199 1168264659589 h9 Qao (V 0x1680580da11b0198e57c68488897872e41d924229a198) QpN,Qa 3422870831155 QdJ h9 Qao (V 0x4688d82d975c15c32478018160401c42989c29f) Qon,Qa 3403241488417 3300145496097 h9 Qao (V 0x7686247298e4780880168028124) QS,Qa 3854835384320 2199057858560 h9 Qao (V 0x8e87e78a945a354420159053127) Qe,Qa 3372706955269 1100585369605 h9 Qao (V 0x8a88697e441a3e034229825e1c0) Qj,Qa 1306072712728 Qec h9 Qao (V 0x8e87e58a445b34940315c04a) Qe,Qa 1305972049042 206460420224 h9 Qao (V 0x8e88a47a52dc284184159101007) Qae,Qa 3373797474310 2199056809988 h9 Qao (V 0x8e87e48a945a342420159124) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QGB:N a9 (B 4079) 14 (B 4079):=Qk 4079 6 Qao (Qi Qao) QGA (by decide +kernel) (by decide +kernel)
abbrev Qq:List Nat:=[QbM,QbN,QbO,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
def QGC:=zP 2529 Qoq
def QfT:=zB ⟨59978547255,2529,10,19092471845,40886075410,QD,32,32,[(55616471091,10)]⟩ (E QGC a3)
def QGD:=zP 1746 j_s
def QGE:=zP 1746 j_Y
def QGF:=zM 855641331 1234 QkR j_Y
def QGG:=zP 1746 QGF
def QpO:=zB ⟨973082298,1682,7,838863520,134218778,QE,0,0,[]⟩ a3
def QGH:=zP 1746 QpO
def QGI:=zP 1746 j_o
def QGJ:=zP 1746 j_q
def QGK:=zB ⟨687868521,579,5,536873505,150995016,QX,0,0,[]⟩ a3
def QGL:=zM 939527736 1554 QeZ QGK
def QGM:=zP 1746 QGL
def QGN:=zB QaL (E QGD (E QGE (E QGG (E QGH (E QGI (E QGJ (E QGM a3))))))) QtF
def QGO:=zP 2002 QGN
def QpP:=zB ⟨1056968703,2002,11,838863525,218105178,QkU,32,32,[(989859579,11)]⟩ (E QGO a3)
def QGP:=zP 3042 QfK
def QpQ:=zB ⟨67645739007,3042,11,18253613733,49392125274,Qde,32,32,[(u_k,11)]⟩ (E QGP a3)
def QGQ:=zP 1520 QnY
def QpR:=zB ⟨59978547255,1520,10,19092471845,40886075410,QD,32,32,[(u_p,10)]⟩ (E QGQ a3)
def QGR:=zP 1142 QbS
def QGS:=zB ⟨53435636849,1142,10,u_h,34376717392,QD,32,32,[(u_e,10)]⟩ (E QGR a3)
def QGT:=zM 25087968704 498 QkV j_e
def QpS:=zB ⟨25087968727,498,10,18556911749,6531056978,QM,32,31,[(25087968704,11)]⟩ (E QGT a3)
def QGU:=zP 2646 Qpx
def QGV:=zM u_b 2132 QkW Qae
def QGW:=zP 2646 QGV
def QGX:=zM u_q 594 QkX QaB
def QGY:=zP 2646 QGX
def QGZ:=zM 195 66 (V 37605606087) j_2
def QHa:=zP 2646 QGZ
def QHb:=zP 2646 Qpy
def QHc:=zM u_o 2052 QkY j_2
def QHd:=zP 2646 QHc
def QHe:=zM 184549387 592 QkZ QfJ
def QHf:=zP 2646 QHe
def QHg:=zB ⟨u_C,2646,10,570436257,151162954,QG,u_8,2584070469794,[(u_i,8),(u_b,8),(u_q,7),(195,4),(12291,4),(u_o,4),(184549387,5)]⟩ (E QGU (E QGW (E QGY (E QHa (E QHb (E QHd (E QHf a3)))))))
def QHh:=zB ⟨732871403,2646,10,579087009,153784394,Qdd,32,31,[(u_C,11)]⟩ (E QHg a3)
def QHi:=zP 1238 QfL
def QHj:=zM 45771 198 Qla j_c
def QHk:=zP 1238 QHj
def QHl:=zP 1238 QfM
def QHm:=zP 1238 QeJ
def QfU:=zB ⟨241338,2694,6,10912,230426,QE,0,0,[]⟩ a3
def QHn:=zM 436315802 1174 Qlb QfU
def QHo:=zP 1238 QHn
def QpT:=zB QaM (E QHi (E QHk (E QHl (E QHm (E QHo a3))))) QtH
def QHp:=zP 1270 QpT
def QpU:=zB ⟨29444126427,1270,11,18555609729,10888516698,QO,32,32,[(453097179,11)]⟩ (E QHp a3)
def QHq:=zM 25088061440 1272 Qle QfO
def QHr:=zP 1273 QHq
def QHs:=zB ⟨25088061463,1273,11,18556919813,6531141650,QM,32,32,[(25088061440,11)]⟩ (E QHr a3)
def QHt:=zP 2742 QeM
def QpV:=zB ⟨50164067246,2742,11,570436260,49593630986,QO,32,32,[(u_F,11)]⟩ (E QHt a3)
def QpW:=zB ⟨460175067,1238,10,302260865,157914202,Qaa,32,31,[(453097179,11)]⟩ (E QpT a3)
def QHu:=zM QbI 1314 Qlf Qe
def QHv:=zP 1394 QHu
def QHw:=zM u_v 1106 Qlg QaB
def QHx:=zP 1394 QHw
def QHy:=zM 7633633287 368 Qlh QaB
def QHz:=zP 1394 QHy
def QHA:=zM 390 258 Qli j_2
def QHB:=zP 1394 QHA
def QHC:=zM u_j 80 Qlj j_2
def QHD:=zP 1394 QHC
def QHE:=zB ⟨QdZ,1394,10,18555601029,6526338386,QJ,u_a,647641314,[(QbI,8),(u_v,7),(7633633287,7),(390,4),(u_j,4)]⟩ (E QHv (E QHx (E QHz (E QHB (E QHD a3)))))
def QHF:=zM QcU 1396 Qlk QHE
def QHG:=zP 1908 QHF
def QpX:=zB ⟨Qea,1908,11,18555609093,15250608154,Qaa,32,32,[(QcU,11)]⟩ (E QHG a3)
def QHH:=zM QdK 1456 Qll j_S
def QHI:=zP 1458 QHH
def QHJ:=zM 905973174 1426 Qlm j_Y
def QHK:=zP 1458 QHJ
def QHL:=zM Qbm 1328 Qln j_I
def QHM:=zP 1458 QHL
def QHN:=zP 1458 QeG
def QHO:=zP 1458 Qob
def QHP:=zP 1458 Qoc
def QHQ:=zP 1458 Qod
def QHR:=zB QaN (E QHI (E QHK (E QHM (E QHN (E QHO (E QHP (E QHQ a3))))))) QtJ
def QHS:=zB ⟨58902187446,1458,10,18028169380,40874018066,Qdd,32,31,[(58888031670,11)]⟩ (E QHR a3)
def QHT:=zM 257982 1926 (V 36757896) QaY
def QHU:=zP 2022 QHT
def QHV:=zP 2022 QeH
def QHW:=zP 2022 QpN
def QHX:=zM u_U 1890 (V 1132335561) QeH
def QHY:=zP 2022 QHX
def QHZ:=zP 2022 QfB
def QIa:=zB Qac (E QHU (E QHV (E QHW (E QHY (E QHZ a3))))) QtN
def QIb:=zP 1649 Qdi
def QIc:=zB ⟨62159818809,1649,9,QcR,43100901400,QZ,32,32,[(u_z,9)]⟩ (E QIb a3)
def QId:=Qd (t:=u_9) (m:=62159818809) (p:=3574) (V 0x4438c47408506cc79c) QIc (by decide +kernel)
def QIe:=Qd (t:=u_9) (m:=46171077355) (p:=3574) (V 0x4438c12c03e185f0c125e41f88d10128c31e787) QeN (by decide +kernel)
def QIf:=Qd (t:=u_9) (m:=QdL) (p:=3574) (V 0x4438c12c03e185f0c125e41f88d10128c31b79901d198) QeN (by decide +kernel)
def QIg:=zP 2867 Qoz
def QIh:=zM u_X 2610 Qlu QbV
def QIi:=zP 2867 QIh
def QIj:=zM QdN 2851 Qlv Qba
def QIk:=zP 2867 QIj
def QIl:=zM 1006882620 2835 Qlw QfR
def QIm:=zP 2867 QIl
def QIn:=zB ⟨65431392060,2867,10,17985178148,47446213912,Qaa,QY,8788130,[(QcL,8),(u_X,8),(QdN,9),(1006882620,9)]⟩ (E QIg (E QIi (E QIk (E QIm a3))))
def QIo:=Qd (t:=u_9) (m:=QdM) (p:=3574) (V 0x40328410188270538f20308d80f6913e124d0df6e34632c5159) QIn (by decide +kernel)
def QIp:=zP 1524 QoI
def QIq:=zM Qek 1460 (V 7736984078) Qba
def QIr:=zP 1524 QIq
def QIs:=zB ⟨QcG,627,8,QcV,8741033048,QcW,0,0,[]⟩ a3
def QIt:=zM 33286123551 1508 Qlx QIs
def QIu:=zP 1524 QIt
def QIv:=zM u_w 1236 Qly Qas
def QIw:=zP 1524 QIv
def QIx:=zB ⟨Qea,1524,10,18555609093,15250608154,Qaa,QY,9312354,[(QcF,8),(Qek,9),(33286123551,9),(u_w,7)]⟩ (E QIp (E QIr (E QIu (E QIw a3))))
def QIy:=Qd (t:=u_9) (m:=33806092255) (p:=3574) (V 272820322451358470) QIx (by decide +kernel)
def QIz:=Qd (t:=u_9) (m:=u_x) (p:=3574) (V 0x4438c12c240f88d28e103309787188002) QbV (by decide +kernel)
def QIA:=Qd (t:=u_9) (m:=721596459) (p:=3574) (V 0x4438c12c040f88d28c10331b79919801d) QbV (by decide +kernel)
def QIB:=Qd (t:=u_9) (m:=QdD) (p:=3574) (V 0x8c34412c514082139f20309e7db3591dd058) Qdk (by decide +kernel)
def QIC:=Qd (t:=u_9) (m:=u_w) (p:=3574) (V 0x8447c17803d025c1d9198) Qas (by decide +kernel)
def QID:=Qd (t:=u_9) (m:=u_Z) (p:=3574) (V 0x8447c17823ca34730825c1d919a) Qas (by decide +kernel)
def QIE:=Qay Qam (E QId (E QIe (E QIf (E QIo (E QIy (E QIz (E QIA (E QIB (E QIC (E QID a3)))))))))) QtQ
abbrev QIF:List (Ql (Qh 6) Qq):=[Qa 3907192881152 2766807236608 h9 Qq (V (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 120023350 64) 1613774480780334082) 64) 8093836563299039145)) QfT,Qa 1787234617280 1787009696384 h9 Qq (V 0x1671160d50530120942e5768) QpP,Qa 2936696212416 2200106699392 h9 Qq (V 0x1270530d50940121572a58a9) QpQ,Qa 962084125376 824642382464 h9 Qq (V (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2013658206135591 64) 6274165780228621844) 64) 13305463949831751889)) QfT,Qa 3392336298007 1186786705413 h9 Qq (V 5982033768) QpR,Qa 1443830607915 344167817249 h9 Qq (V 0x1644438c12c076412841b89929872402630f78d18f603) QGS,Qa 3237333463495 2337537269893 h9 Qq (V 0x1245a72a68a97251cd64d20e68e18c60c) QpS,Qa 1306190153695 1305972048517 h9 Qq (V 5975725928) QpP,Qa 2131002563177 1512374012449 h9 Qq (V 28233755217265125) QHh,Qa 4281332479168 155994824832 h9 Qq (V 0xe73e68696e8265116053012) QpU,Qa 3800291161299 430872469633 h9 Qq (V 0x3a46a98280a552630161f79900748d40472210a58a3470464c6) QHs,Qa 3825373194922 69289912992 h9 Qq (V 46305466844348965) QpV,Qa 2455647554543 2200097000101 h9 Qq (V 4901722281) QpQ,Qa 3426142388278 2285761462308 h9 Qq (V (Nat.lor (Nat.shiftLeft 32165668824957556 64) 5847926627245356969)) QfT,Qa 4062084596167 2337570816133 h9 Qq (V 0x1245a72a88a97251d921a198) QpS,Qa 2130491257547 274911732353 h9 Qq (V 0xe45673e86e52661245a74257262a8359647318606) QpW,Qa 2130491257547 1099545453185 h9 Qq (V 0xe45673e66e52681245a74267282a5647606) QpW,Qa 3873378664448 1667824353280 h9 Qq (V 0x1670531160940128e9768) QpR,Qa 3802472207701 1392911581189 h9 Qq (V 0x640e51290a60287e984a81079c3663c831a6686c6) QpX,Qa 4078446314902 3934493081732 h9 Qq (V 0x1645e78e52e97680444d67ca1e265c808) QHS,Qa 2713345718239 224412050053 h9 Qq (V 24483034206949) QIa,Qa 3800291161299 155994562689 h9 Qq (V 64244912856400485) QpU,Qa 3802472207701 1255472627717 h9 Qq (V 0x640e61290a50287e985080a79c3653ce40a38831a6686da686) QpX,Qa 4306420542080 550334638720 h9 Qq (V 0xa78293a66a82250d5053157) QpV,Qa 3839549996535 u_9 u_9 Qq (V 64244887021065960) QIE]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QIG:N a9 (B 4086) 14 (B 4086):=Qk 4086 6 Qq (Qi Qq) QIF (by decide +kernel) (by decide +kernel)
abbrev Qag:List Nat:=[QcX,QbM,QbN,QbO,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
abbrev QIH:List (Ql (Qh 6) Qag):=[Qa 962076668864 687196086912 h9 Qag (V 0x1670d50530120944662e5) QbY,Qa 962076668864 962073993856 h9 Qag (V 0x1670d50530120947666cf64d60c68e2e5) Qbb,Qa 3903920537600 19101122560 h9 Qag (V 0x42729311671789232919f0126234682d9157) QbW,Qa 962081728640 824642119808 h9 Qag (V 0x7676257268d378788d15700b111) QS,Qa 3030101024768 2199024312320 h9 Qag (V 0x8e77e68a945342615404e120) Qe,Qa 962075337344 549755822720 h9 Qag (V 0x8a78667e5415349293) Qj,Qa 962075071040 274878169600 h9 Qag (V 0x8e77e58a645534940f15204610c) Qe,Qa 2907698103552 154619871232 h9 Qag (V 0x8e77e98a545636540a154060108) Qe,Qa 2891588043072 2337537261568 h9 Qag (V 0x8e78a57a92d42881a0152120029) Qae,Qa 1786859749952 1099511890432 h9 Qag (V 0x8e77e58a845534941b152046118) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QII:N a9 (B 4087) 14 (B 4087):=Qk 4087 6 Qag (Qi Qag) QIH (by decide +kernel) (by decide +kernel)
abbrev QI:List Nat:=[QcX,QbM,QcY,QbO,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
def QIJ:=zM 54539062400 2218 QlF j_Y
def QIK:=zP 2219 QIJ
def QIL:=zB ⟨54539062450,2219,9,18027120800,36511941650,QD,32,32,[(54539062400,9)]⟩ (E QIK a3)
def QIM:=zM 16361718720 490 QlG QfQ
def QIN:=zP 491 QIM
def QpY:=zB ⟨16361718735,491,10,1108607621,15253111114,QO,32,32,[(16361718720,10)]⟩ (E QIN a3)
def QIO:=Qd (t:=QcI) (m:=QcJ) (p:=3322) (V 0x40229a12070830019801e3c525d0e36cb4602c816275a) QfR (by decide +kernel)
def QIP:=Qd (t:=QcI) (m:=7518028231) (p:=3322) (V 0x1020d40601484003d235e4462a02531df2df) QfU (by decide +kernel)
def QIQ:=zM Qbr 3248 QlH QfU
def QIR:=zP 3762 QIQ
def QaS:=zB ⟨QdF,1714,6,17481859712,10871637018,QE,0,0,[]⟩ a3
def QIS:=zM u_X 3634 QlI QaS
def QIT:=zP 3762 QIS
def QIU:=zB ⟨u_H,2454,6,570436224,49593630976,QZ,0,0,[]⟩ a3
def QIV:=zM u_H 2738 QlJ QIU
def QIW:=zP 3762 QIV
def QIX:=zB QaO (E QIR (E QIT (E QIW a3))) QtS
def QIY:=Qd (t:=QcI) (m:=58902187446) (p:=3322) (V 0x3823d446041a34880585789d7cb6846d664a201253) QIX (by decide +kernel)
def QIZ:=Qay QF (E QIO (E QIP (E QIY a3))) QtY
abbrev QJa:List (Ql (Qh 6) QI):=[Qa 481036478626 343597394080 h9 QI (V 0x7666257248d178b88514d007101) QS,Qa 2561948065810 85899354112 h9 QI (V 0x8e67e98a4450364404164069129) Qe,Qa 3030101024768 2199024312320 h9 QI (V 0x8e67e78a944e354420154053127) Qe,Qa 481036474465 274877909025 h9 QI (V 0x8a68657e440c3c634029124b1c5) Qj,Qa 3593042206720 2491383029760 h9 QI (V 0x7666287298d07a914d01911f) QS,Qa 3042989121536 566935691264 h9 QI (V 0x8e67e98a7450367416167069113) Qe,Qa 2549063114758 2199023263748 h9 QI (V 0x8e67e48a944e342420142124) Qe,Qa 2547989368837 275951648773 h9 QI (V 0x8a68697e440e3e034228c25e1c0) Qj,Qa 2574833016862 2284922609668 h9 QI (V 0x8666d00ce24d7a430e6040021818a942672912029f) QeL,Qa 1443679576098 344167817248 h9 QI (V 0x7666287248d17a688514d019101) QS,Qa 2584496730151 2543694389285 h9 QI (V 0x72610e59128c88d6690604e31de7641425c22c08e0) QIL,Qa 2558726828047 344671133701 h9 QI (V 0x16610f0ce04c00d4694213e035e31f2e428e2421de19f) QaY,Qa 2571611779099 2492154781697 h9 QI (V 0x16610f0d004c00d4642e92a12621de19f) QaY,Qa 3237333463495 138514014341 h9 QI (V 0x6e68690e456726568e60c64d) QpY,Qa 4199523577863 1100620242949 h9 QI (V 0x6e68690e456726868e20e60c18c64d1cd) QpY,Qa 3842821566138 18018740896 QcI QI (V 0x240650a61281691a520d2992df4834c950f59b5e16286907627a9811) QIZ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJb:N a9 (B 4091) 14 (B 4091):=Qk 4091 6 QI (Qi QI) QJa (by decide +kernel) (by decide +kernel)
abbrev Qah:List Nat:=[QcX,QbN,QcY,QbO,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
def QJc:=zM 46903767040 2284 QlT QeN
def QJd:=zP 2285 QJc
def QJe:=zB ⟨46903767083,2285,10,1652826145,45250940938,QO,32,32,[(46903767040,10)]⟩ (E QJd a3)
abbrev QJf:List (Ql (Qh 6) Qah):=[Qa 2421287814095 207232172677 h9 Qah (V 0x1650c80460070894693e035e31f3a12e4) QbY,Qa 2421287814095 2406255428229 h9 Qah (V 0x1650c80460070897696e065e61f6a12e4) Qbb,Qa 2440615168097 2337535952929 h9 Qah (V 0x7656247298c678088014b00b106) QS,Qa 962075071040 274878169600 h9 Qah (V 0x8e57e78a644635240c14905510f) Qe,Qa 2905550095488 566935683200 h9 Qah (V 0x8e57e98a744a367416147069113) Qe,Qa 2410550395205 138512695301 h9 Qah (V 0x8a58697e44083e034228625e1c0) Qj,Qa 2411624137094 2199023255684 h9 Qah (V 0x8e57e48a9448342420147124) Qe,Qa 1306072712728 Qec h9 Qah (V 0x8e57e88a444a35c40414905b103) Qe,Qa 3267405691107 1082402977 h9 Qah (V 0x6e53e68690e456760674b647) QJe,Qa 1305837830794 1168264659584 h9 Qah (V 0x8e58a47a82c928319b147101019) Qae]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJg:N a9 (B 4093) 14 (B 4093):=Qk 4093 6 Qah (Qi Qah) QJf (by decide +kernel) (by decide +kernel)
abbrev Qai:List Nat:=[QbM,QbN,QcY,QbO,QbP,u_M,u_s,u_N,u_O,u_P,u_7]
abbrev QJh:List (Ql (Qh 6) Qai):=[Qa 481036399567 206158439045 h9 Qai (V 5977301733) QbY,Qa 481036399567 481036345989 h9 Qai (V 0x1647666cf64d60c68e2e5) Qbb,Qa 3422870831155 QdJ h9 Qai (V 0x42428170588032919f6234682d9) QbW,Qa 481036478626 343597394080 h9 Qai (V 0x7646257268c178788d00b111) QS,Qa 2549063114758 2199023263748 h9 Qai (V 0x8e47e68a944142614204e120) Qe,Qa 481036378762 68719485568 h9 Qai (V 0x8a48667e5403349281) Qj,Qa 481036374601 274877907457 h9 Qai (V 0x8e47e58a644334940f14004610c) Qe,Qa 2426656523540 Qed h9 Qai (V 0x8e47e98a544436540a142060108) Qe,Qa 2410550395205 2337535950853 h9 Qai (V 0x8e48a57a92c22881a0140120029) Qae,Qa 1305821053513 1099511628289 h9 Qai (V 0x8e47e58a844334941b140046118) Qe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJi:N a9 (B 4094) 14 (B 4094):=Qk 4094 6 Qai (Qi Qai) QJh (by decide +kernel) (by decide +kernel)
abbrev Qg:List Nat:=[4398046511167,8796093026240,17592186302464,35184388603904,70369801142272,140805134090240,QbB,QbC,QbD,QbE,QbF,u_8]
def QJj:=zP 1462 Qba
def QpZ:=zB ⟨23991510422,1462,9,17481867396,6509643026,QaA,32,32,[(23991420310,9)]⟩ (E QJj a3)
def QJk:=zM u_u 1649 QlU Qba
def QJl:=zP 1653 QJk
def Qqa:=zB ⟨QcG,1653,9,QcV,8741033048,QcW,32,32,[(u_u,9)]⟩ (E QJl a3)
def QeO:=zB ⟨QcT,1234,6,18555601024,2164261952,QX,0,0,[]⟩ a3
def Qqb:=zM u_B 1123 QlV QeO
def QJm:=zP 1507 Qqb
def Qqc:=zB ⟨u_u,1619,7,QcV,8740930648,QE,0,0,[]⟩ a3
def QJn:=zM u_K 1443 QlW Qqc
def QJo:=zP 1507 QJn
def Qqd:=zM u_m 98 QlX QC
def QJp:=zP 1507 Qqd
def QeP:=zM QN 1057 (V 18844360772) QC
def QJq:=zP 1507 QeP
def QfV:=zM u_y 1058 QlY QC
def QJr:=zP 1507 QfV
def QJs:=zB ⟨174762,647,5,10912,163850,QX,0,0,[]⟩ a3
def QJt:=zM 39728449893 355 QlZ QJs
def QJu:=zP 1507 QJt
def Qqe:=zB ⟨u_k,1507,9,QdW,QdX,QD,u_7,38211573858,[(u_B,7),(u_K,8),(u_m,4),(QN,4),(u_y,4),(39728449893,6)]⟩ (E QJm (E QJo (E QJp (E QJq (E QJr (E QJu a3))))))
def QJv:=zP 2019 Qqe
def Qqf:=zB ⟨67645739007,2019,10,18253613733,49392125274,Qde,32,32,[(u_k,10)]⟩ (E QJv a3)
def QJw:=zM 22900899861 369 Qma QeO
def QJx:=zP 2417 QJw
def QJy:=zM Qbm 2353 Qmb QeO
def QJz:=zP 2417 QJy
def QJA:=zM Qbp 81 Qmc QC
def QJB:=zP 2417 QJA
def QJC:=zM QN 2081 Qmd QC
def QJD:=zP 2417 QJC
def Qqg:=zB ⟨u_p,2417,8,19058917413,38738591760,QE,QY,9586785,[(22900899861,7),(Qbm,7),(Qbp,4),(QN,4)]⟩ (E QJx (E QJz (E QJB (E QJD a3))))
def QJE:=zP 2545 Qqg
def QeQ:=zB ⟨59978547255,2545,9,19092471845,40886075410,QD,32,32,[(u_p,9)]⟩ (E QJE a3)
def QJF:=zM u_K 2467 Qme Qba
def QJG:=zP 2531 QJF
def Qqh:=zB ⟨u_k,2531,9,QdW,QdX,QD,32,32,[(u_K,9)]⟩ (E QJG a3)
def Qqi:=zB ⟨u_R,723,7,570428065,150995018,QE,0,0,[]⟩ a3
def QJH:=zP 1751 Qqi
def QJI:=zM 855641331 1235 Qmf Qqi
def QJJ:=zP 1751 QJI
def Qqj:=zB ⟨u_G,1619,7,805308961,150996056,u_6,0,0,[]⟩ a3
def QJK:=zP 1623 Qqj
def QfW:=zB ⟨688036457,599,6,536873505,151162952,QE,0,0,[]⟩ a3
def QJL:=zP 1623 QfW
def QJM:=zM 822287473 1111 Qmg QfW
def QJN:=zP 1623 QJM
def QJO:=zM 939757112 1559 Qmh QfW
def QJP:=zP 1623 QJO
def QJQ:=zB ⟨956538489,1623,8,805308961,151229528,QZ,QY,8788064,[(u_G,8),(688036457,7),(822287473,7),(939757112,7)]⟩ (E QJK (E QJL (E QJN (E QJP a3))))
def QJR:=zP 1751 QJQ
def Qqk:=zB ⟨208050,1159,5,10400,197650,QX,0,0,[]⟩ a3
def QJS:=zP 1687 Qqk
def QJT:=zM 704815146 661 Qmi Qqk
def QJU:=zP 1687 QJT
def QeR:=zB ⟨687868521,595,5,536873505,150995016,QX,0,0,[]⟩ a3
def QJV:=zM 939527736 1555 QeZ QeR
def QJW:=zP 1687 QJV
def QfX:=zB ⟨704817834,663,6,570436256,134381578,QE,0,0,[]⟩ a3
def QJX:=zP 1687 QfX
def QJY:=zM 839068850 1175 Qmj QfX
def QJZ:=zP 1687 QJY
def QKa:=zB ⟨973319866,1687,8,838871712,134448154,QG,u_a,562440354,[(208050,6),(704815146,6),(939527736,6),(704817834,7),(839068850,7)]⟩ (E QJS (E QJU (E QJW (E QJX (E QJZ a3)))))
def QKb:=zP 1751 QKa
def QKc:=zP 727 QeR
def QKd:=zB ⟨u_n,711,6,10913,168010,u_6,0,0,[]⟩ a3
def QKe:=zP 727 QKd
def QKf:=zB ⟨587348195,215,6,570435745,16912450,QE,0,0,[]⟩ a3
def QKg:=zP 727 QKf
def QKh:=zP 727 QfX
def Qql:=zB ⟨u_C,727,8,570436257,151162954,QG,QY,8788066,[(687868521,6),(u_n,7),(587348195,7),(704817834,7)]⟩ (E QKc (E QKe (E QKg (E QKh a3))))
def QKi:=zP 1751 Qql
def QKj:=zM Qbo 1239 Qmk Qql
def QKk:=zP 1751 QKj
def QKl:=zP 1751 QC
def QeS:=zB ⟨141474,135,4,10400,131074,255,0,0,[]⟩ a3
def QKm:=zP 1751 QeS
def Qqm:=zM 570564642 149 (V 3002841) QeS
def QKn:=zP 1751 Qqm
def Qqn:=zB QaP (E QJH (E QJJ (E QJR (E QKb (E QKi (E QKk (E QKl (E QKm (E QKn a3))))))))) Qua
def QKo:=zP 2007 Qqn
def QKp:=zB ⟨1057226751,2007,11,838871717,218355034,Qfa,32,32,[(990101243,11)]⟩ (E QKo a3)
def QKq:=zP 1778 Qdl
def QKr:=zB ⟨QdE,1778,9,18555601537,10888414298,QJ,32,32,[(452986587,9)]⟩ (E QKq a3)
def QKs:=zP 1958 Qou
def QKt:=zP 1958 QoW
def QKu:=zM 780 770 Qmo QC
def QKv:=zP 1958 QKu
def QKw:=zM 24582 388 (V 18271707214) QC
def QKx:=zP 1958 QKw
def QKy:=zP 1958 QoX
def QKz:=zB Qez (E QKs (E QKt (E QKv (E QKx (E QKy a3))))) Qub
def QKA:=zM Qbs 935 Qmq QKz
def QKB:=zP 999 QKA
def QKC:=zB ⟨33286125535,999,10,18253619845,15032505690,Qaa,32,32,[(Qbs,10)]⟩ (E QKB a3)
def QKD:=zM 53687299250 3207 Qmr Qba
def QKE:=zP 3223 QKD
def QKF:=zB ⟨54526160050,3223,9,18018740384,36507419666,QD,32,32,[(53687299250,9)]⟩ (E QKE a3)
def QKG:=zP 1139 Qqb
def QKH:=zM Qei 1138 Qms QeO
def QKI:=zP 1139 QKH
def QKJ:=zP 1139 Qqd
def QKK:=zM QdS 112 Qmt QC
def QKL:=zP 1139 QKK
def QKM:=zP 1139 QeP
def QKN:=zP 1139 QfV
def QKO:=zB ⟨u_e,1139,8,u_h,QdU,QE,u_7,39268272225,[(u_B,7),(Qei,7),(u_m,4),(QdS,4),(QN,4),(u_y,4)]⟩ (E QKG (E QKI (E QKJ (E QKL (E QKM (E QKN a3))))))
def QKP:=zP 1267 QKO
def Qqo:=zB ⟨QcS,1267,9,19092474017,36524000338,QJ,32,32,[(u_e,9)]⟩ (E QKP a3)
def QKQ:=zP 2929 Qqg
def QeT:=zB ⟨66521661501,2929,9,19058917413,47462744088,QD,32,32,[(u_p,9)]⟩ (E QKQ a3)
def QKR:=zP 1750 Qdl
def QKS:=zB ⟨453097179,1750,9,301998721,151098458,QZ,32,32,[(452986587,9)]⟩ (E QKR a3)
def QKT:=zP 1461 QC
def QKU:=zP 1461 QeP
def QKV:=zP 1461 Qqm
def Qqp:=zM 52344913968 1073 Qmu QeS
def QKW:=zP 1461 Qqp
def Qqq:=zB ⟨29444014107,1745,6,18555600897,10888413210,QE,0,0,[]⟩ a3
def QKX:=zM Qdz 437 Qmv Qqq
def QKY:=zP 1461 QKX
def QKZ:=zM QcL 1333 Qmw Qqq
def QLa:=zP 1461 QKZ
def Qqr:=zB QeA (E QKT (E QKU (E QKV (E QKW (E QKY (E QLa a3)))))) Quc
def QLb:=zM 65446874880 3882 Qmy Qqr
def QLc:=zP 3883 QLb
def QLd:=zB ⟨65446874940,3883,10,17994615332,47452259608,QM,32,32,[(65446874880,10)]⟩ (E QLc a3)
def QLe:=zM 24702185472 1512 Qmz Qdl
def QLf:=zP 1513 QLe
def QLg:=zB ⟨24702185495,1513,9,18254929925,6447255570,QJ,32,32,[(24702185472,9)]⟩ (E QLf a3)
def QLh:=zP 1973 Qqr
def QLi:=zB ⟨QdM,1973,10,QcK,49593696282,Qaa,32,32,[(Qbt,10)]⟩ (E QLh a3)
def QLj:=zM u_U 3875 QmA Qqe
def QLk:=zP 4003 QLj
def QLl:=zB ⟨67645739007,4003,10,18253613733,49392125274,Qde,32,32,[(u_U,10)]⟩ (E QLk a3)
def QLm:=zM Qek 1205 QmB Qdl
def QLn:=zP 1717 QLm
def QLo:=zB ⟨32715694110,1717,9,17481867268,15233826842,Qeo,32,32,[(Qek,9)]⟩ (E QLn a3)
def QLp:=zM QdN 1827 QmC Qqc
def QLq:=zP 1843 QLp
def QLr:=zM 1006636860 1811 (V 35161626) Qqj
def QLs:=zP 1843 QLr
def QLt:=zP 1843 QeP
def QLu:=zP 1843 QfV
def QLv:=zP 1843 Qqp
def QLw:=zM 52344916992 1074 QmD QeS
def QLx:=zP 1843 QLw
def QLy:=zM 738200364 787 (V 26207617026) QeR
def QLz:=zP 1843 QLy
def QLA:=zM 872418612 1299 QmE QeR
def QLB:=zP 1843 QLA
def QLC:=zB QeB (E QLq (E QLs (E QLt (E QLu (E QLv (E QLx (E QLz (E QLB a3)))))))) Qud
def QLD:=zM 58902405120 3500 QmG QLC
def QLE:=zP 3501 QLD
def QLF:=zB ⟨58902405174,3501,10,18028175396,40874229778,QM,32,32,[(58902405120,10)]⟩ (E QLE a3)
def QLG:=zM 63265549952 3758 QmH Qqn
def QLH:=zP 3759 QLG
def QLI:=zB ⟨63265550010,3759,11,18027129504,45238420506,Qfa,32,32,[(63265549952,11)]⟩ (E QLH a3)
def Qqs:=zB ⟨40802191782,387,5,2212,40802189570,QX,0,0,[]⟩ a3
def QLJ:=zM 41439723558 401 (V 12299637274) Qqs
def QLK:=zP 915 QLJ
def QLL:=zM 47244643116 771 QmI Qqs
def QLM:=zP 915 QLL
def QLN:=zB ⟨50163878830,915,8,570428068,49593450762,QJ,2080,2210,[(41439723558,6),(47244643116,6)]⟩ (E QLK (E QLM a3))
def QLO:=zB ⟨53448281201,1115,8,19067570209,34380710992,QaA,0,0,[]⟩ a3
def QLP:=zB ⟨53700406450,2191,8,17188268192,36512138258,QaA,0,0,[]⟩ a3
def QLQ:=zP 795 QfN
def QLR:=zB ⟨47994374956,795,8,546310692,47448064264,QD,32,32,[(QdI,8)]⟩ (E QLQ a3)
def QLS:=zM 852176000 2190 QmJ QpO
def QLT:=zP 2191 QLS
def Qqt:=zB ⟨852176050,2191,8,847259808,4916242,QD,32,32,[(852176000,8)]⟩ (E QLT a3)
def QLU:=zB ⟨u_e,3185,7,u_h,QdU,QE,0,0,[]⟩ a3
def QLV:=zM u_p 3185 QmK QLU
def QLW:=zP 3699 QLV
def QLX:=zM QbK 1156 (V 18775154768) QC
def QLY:=zP 3477 QLX
def Qqu:=zM u_f 1281 QmL QC
def QLZ:=zP 3477 Qqu
def QMa:=zM QN 3073 QmM QC
def QMb:=zP 3477 QMa
def QMc:=zB ⟨Qbt,3477,8,QcK,40869511186,QJ,u_5,149796,[(QbK,4),(u_f,4),(QN,4)]⟩ (E QLY (E QLZ (E QMb a3)))
def QMd:=zM u_I 3635 QmN QMc
def QMe:=zP 3699 QMd
def QMf:=zM QbH 1154 QmO QC
def QMg:=zP 1939 QMf
def QMh:=zP 1939 Qqu
def QMi:=zM QbG 1538 QmP QC
def QMj:=zP 1939 QMi
def QMk:=zB ⟨Qeb,1939,8,17481859716,15233713434,QZ,u_5,149796,[(QbH,4),(u_f,4),(QbG,4)]⟩ (E QMg (E QMh (E QMj a3)))
def QMl:=zM QcM 1651 QmQ QMk
def QMm:=zP 3699 QMl
def QMn:=zB ⟨QcJ,3441,8,19058919461,38738593104,QG,0,0,[]⟩ a3
def QMo:=zM QcJ 3187 QmR QMn
def QMp:=zP 3699 QMo
def QMq:=zM 780 515 QmS QC
def QMr:=zP 3699 QMq
def QMs:=zM Qbn 1041 QmT QC
def QMt:=zP 3699 QMs
def QMu:=zM u_f 1057 QmU QC
def QMv:=zP 3699 QMu
def QMw:=zB ⟨7516193223,451,5,1073741957,6442451266,QX,0,0,[]⟩ a3
def QMx:=zM u_Y 611 QmV QMw
def QMy:=zP 3699 QMx
def QMz:=zB Qan (E QLW (E QMe (E QMm (E QMp (E QMr (E QMt (E QMv (E QMy a3)))))))) Qug
def Qbc:=zB ⟨838864050,1155,4,838863008,1042,262143,0,0,[]⟩ a3
def QMA:=Qd (t:=u_l) (m:=4981971) (p:=3655) (V 0x75371665214710a0462c61c0) Qbc (by decide +kernel)
def QMB:=Qd (t:=u_l) (m:=5058579) (p:=3655) (V 0x75371665214d11004c2cc2901c0) Qbc (by decide +kernel)
def QMC:=Qd (t:=u_l) (m:=6817434) (p:=3655) (V 0x7537166551410432c71c9) Qbc (by decide +kernel)
def QMD:=Qd (t:=u_l) (m:=6923904) (p:=3655) (V 0x75371665514d11004f2c71c9) Qbc (by decide +kernel)
def QME:=Qd (t:=u_l) (m:=9320640) (p:=3655) (V 0x75371265714d10c0512c7286) Qbc (by decide +kernel)
def QMF:=Qd (t:=u_l) (m:=11182122) (p:=3655) (V 0x75371565714d10f0512d12831cd) Qbc (by decide +kernel)
def QMG:=Qd (t:=u_l) (m:=13315200) (p:=3655) (V 0x75371665714d1100512c7) Qbc (by decide +kernel)
def QMH:=Qay QeD (E QMA (E QMB (E QMC (E QMD (E QME (E QMF (E QMG a3))))))) Quh
def Qdm:=zB ⟨u_i,2247,5,10401,135234,QX,0,0,[]⟩ a3
def Qqv:=zM QcN 1265 Qnb Qdm
def QMI:=zP 1267 Qqv
def QMJ:=zM QcT 1266 Qnc Qdm
def QMK:=zP 1267 QMJ
def QaC:=zB ⟨45771,711,5,8833,36938,QX,0,0,[]⟩ a3
def QML:=zM u_v 1235 Qnd QaC
def QMM:=zP 1267 QML
def QMN:=zM QbL 1251 Qne QaC
def QMO:=zP 1267 QMN
def Qqw:=zB ⟨20719862995,1267,7,18555601025,2164261970,u_6,QY,8788065,[(QcN,6),(QcT,6),(u_v,6),(QbL,6)]⟩ (E QMI (E QMK (E QMM (E QMO a3))))
def QMP:=zM 20719939603 1269 (V 11007476173) Qqw
def QMQ:=zP 3317 QMP
def QMR:=zM Qbv 2293 Qnf Qqw
def QMS:=zP 3317 QMR
def QMT:=zB ⟨u_c,3185,5,QcR,34376515600,262143,0,0,[]⟩ a3
def QMU:=zP 3317 QMT
def QMV:=zM u_b 2261 (V 6848106969) Qdm
def QMW:=zP 3317 QMV
def QMX:=zP 3317 Qqv
def QMY:=zM Qbw 1268 Qng Qdm
def QMZ:=zP 3317 QMY
def QNa:=zM u_g 2289 Qnh Qdm
def QNb:=zP 3317 QNa
def QNc:=zM u_w 1237 Qni QaC
def QNd:=zP 3317 QNc
def QNe:=zM QdO 1253 Qnj QaC
def QNf:=zP 3317 QNe
def QNg:=zM QcO 2277 Qnk QaC
def QNh:=zP 3317 QNg
def Qqx:=zM Qbx 2292 Qnl QaC
def QNi:=zP 3317 Qqx
def QNj:=zB ⟨u_z,3189,6,QcR,34376716304,u_6,0,0,[]⟩ a3
def QNk:=zP 3317 QNj
def Qqy:=zB Qaw (E QMQ (E QMS (E QMU (E QMW (E QMX (E QMZ (E QNb (E QNd (E QNf (E QNh (E QNi (E QNk a3)))))))))))) Quk
def QNl:=Qd (t:=QA) (m:=Qbu) (p:=3831) [] Qqy (by decide +kernel)
def QNm:=Qd (t:=QA) (m:=QcP) (p:=3831) (V 0x40388070545b8d832134904a7c664b) Qqy (by decide +kernel)
def QNn:=zM u_J 1714 Qnq QaS
def QNo:=zP 3766 QNn
def QNp:=zM QdP 3634 Qnr QaS
def QNq:=zP 3766 QNp
def QbZ:=zB ⟨436315802,1686,6,301998720,134317082,QE,0,0,[]⟩ a3
def QNr:=zM Qbr 3252 Qns QbZ
def QNs:=zP 3766 QNr
def QNt:=zB ⟨436209306,1682,4,301990528,134218778,QX,0,0,[]⟩ a3
def QNu:=zM 56706993408 3122 Qnt QNt
def QNv:=zP 3766 QNu
def QNw:=zB ⟨15267324814,919,6,33563268,15233761546,QcW,0,0,[]⟩ a3
def QNx:=zM 66572251008 3750 Qnu QNw
def QNy:=zP 3766 QNx
def QNz:=zB ⟨u_H,2966,6,570436224,49593630976,QZ,0,0,[]⟩ a3
def Qqz:=zM u_H 2742 Qnv QNz
def QNA:=zP 3766 Qqz
def QeU:=zB Qad (E QNo (E QNq (E QNs (E QNv (E QNy (E QNA a3)))))) Quo
def QNB:=Qd (t:=QA) (m:=732871403) (p:=3831) (V 0x39545b40334981284c8d88807c669770564b213281) QeU (by decide +kernel)
def QNC:=Qd (t:=QA) (m:=869219571) (p:=3831) (V 0x3963d044a40435c81284c8c68807d86976ca74b70564b2132452c7281) QeU (by decide +kernel)
def QND:=Qd (t:=QA) (m:=u_V) (p:=3831) (V 0x3823c34414043458df7592c7) QeU (by decide +kernel)
def QNE:=Qd (t:=QA) (m:=Qbq) (p:=3831) [] QeU (by decide +kernel)
def QNF:=Qd (t:=QA) (m:=25082032128) (p:=3831) (V 0xce84c6d024d05a7d865c1dc12089e71e298) QaS (by decide +kernel)
def QNG:=Qd (t:=QA) (m:=u_J) (p:=3831) (V 0xe06df26205a1dc108) QaS (by decide +kernel)
def QNH:=Qd (t:=QA) (m:=QdA) (p:=3831) (V 0xe085f6e325e0427c26451c010888070b286) QaS (by decide +kernel)
def QNI:=Qd (t:=QA) (m:=QdB) (p:=3831) (V 0xe085f6e325e0427c26451c011a88571d298) QaS (by decide +kernel)
def QNJ:=Qd (t:=QA) (m:=57797512512) (p:=3831) (V 0xc88466ca24b05a7d865c1dd12089e71e2a3) QaS (by decide +kernel)
def QNK:=Qd (t:=QA) (m:=u_x) (p:=3831) (V 0xc23c26c124510e40270d2910483456471cb) QbZ (by decide +kernel)
def QNL:=Qd (t:=QA) (m:=443131520) (p:=3831) (V 3574685779) QbZ (by decide +kernel)
def QNM:=Qd (t:=QA) (m:=698616425) (p:=3831) (V (Nat.lor (Nat.shiftLeft 0xd23d86c624011540670 64) 185216527721869765)) QbZ (by decide +kernel)
def QNN:=Qd (t:=QA) (m:=834931825) (p:=3831) (V 0xd23c66d824011640a29605734b65d1c5) QbZ (by decide +kernel)
def QNO:=Qd (t:=QA) (m:=906190902) (p:=3831) (V 0xc23c46c124510e70d29105a1dd) QbZ (by decide +kernel)
def QNP:=zM Qej 754 QnA QaC
def QNQ:=zP 2806 QNP
def QNR:=zM Qby 2278 QnB QaC
def QNS:=zP 2806 QNR
def QNT:=zP 2806 Qqx
def QNU:=zM u_L 2674 QnC QaC
def QNV:=zP 2806 QNU
def QNW:=zP 2806 Qqz
def QNX:=zB ⟨QcQ,2806,8,1644178048,49610412352,Qaa,u_a,562702498,[(Qej,6),(Qby,6),(Qbx,6),(u_L,6),(u_H,7)]⟩ (E QNQ (E QNS (E QNT (E QNV (E QNW a3)))))
def QNY:=Qd (t:=QA) (m:=QcQ) (p:=3831) [] QNX (by decide +kernel)
def Qaj:=zB ⟨108186,646,3,8832,99354,262143,0,0,[]⟩ a3
def QNZ:=Qd (t:=QA) (m:=3728256) (p:=3831) (V 77701732217447048) Qaj (by decide +kernel)
def QOa:=Qd (t:=QA) (m:=10119552) (p:=3831) (V 0x1140d705340e3d128824b) Qaj (by decide +kernel)
def QOb:=Qd (t:=QA) (m:=11537196) (p:=3831) (V 0x1140d50574023d53452881cb) Qaj (by decide +kernel)
def QOc:=Qd (t:=QA) (m:=238551936) (p:=3831) (V 0x1140d505341a3db359288) Qaj (by decide +kernel)
def QOd:=Qd (t:=QA) (m:=374867328) (p:=3831) (V 0x1140d60534083ca34729a25c1d9) Qaj (by decide +kernel)
def QOe:=Qd (t:=QA) (m:=374956032) (p:=3831) (V 0x1140d605340e3ce29a25c1d9) Qaj (by decide +kernel)
def QOf:=Qd (t:=QA) (m:=630456357) (p:=3831) (V 0x1140d205741a3d835d2822401c5) Qaj (by decide +kernel)
def QOg:=Qd (t:=QA) (m:=886050048) (p:=3831) (V 0x1140d60574083ca34b29a25c1dd) Qaj (by decide +kernel)
def QOh:=Qd (t:=QA) (m:=22554083349) (p:=3831) (V 0x1140d60524023d43402a02621de) Qaj (by decide +kernel)
def QOi:=Qd (t:=QA) (m:=22906404864) (p:=3831) (V 0x1140d205641a3d835c2a025e1e2) Qaj (by decide +kernel)
def QOj:=Qd (t:=QA) (m:=23997186048) (p:=3831) (V 0x1140d30564203df36229a2591dc) Qaj (by decide +kernel)
def QOk:=Qd (t:=QA) (m:=39738146853) (p:=3831) (V 0x1140d70524203e335e2822451c0) Qaj (by decide +kernel)
def QOl:=Qd (t:=QA) (m:=56720621568) (p:=3831) (V 0x1140d70564203e336229a25d1dc) Qaj (by decide +kernel)
def QOm:=Qay QB (E QNl (E QNm (E QNB (E QNC (E QND (E QNE (E QNF (E QNG (E QNH (E QNI (E QNJ (E QNK (E QNL (E QNM (E QNN (E QNO (E QNY (E QNZ (E QOa (E QOb (E QOc (E QOd (E QOe (E QOf (E QOg (E QOh (E QOi (E QOj (E QOk (E QOl a3)))))))))))))))))))))))))))))) Quv
abbrev QqA:List (Ql (Qh 13) Qg):=[Qa 3435987152050 1099520026784 h9 Qg (V 0x12528141388d7070691c53577d164b0a82253968136a9) QpZ,Qa 1815059996698 567237681152 h9 Qg (V 0x1a530161f00d7992a84047222673c36e1) Qqa,Qa 1535825675670 429799768196 h9 Qg (V 0x8e87c485680a79c1650d30870192e625419a) Qqf,Qa 153973503822311 149534655121573 h9 Qg (V 0x12a8af72b64768874b606) QeQ,Qa 153973503822311 140738562099365 h9 Qg (V 11460061359) Qqh,Qa 193545192722432 17610440966144 h9 Qg (V 0x1ad3156160147922af42172212089226c6e10ce855) Qqa,Qa 215563167072310 145153553596452 h9 Qg (V 0x12e05a09915d01c8af7e07af72a62e) QeQ,Qa 83563403806687 74767092679301 h9 Qg (V 0x8eb7c684880a88978716e0580da09c11b0192ea1d925c21b29a198) Qqf,Qa 153988536208757 8814346635301 h9 Qg (V 0x2af2201a31e22de12a00506a8ab7ef) Qqh,Qa 101155589978079 83563185709701 h9 Qg (V 77802988036458) QKp,Qa 233117185028115 4416602120193 h9 Qg (V 0xec06e12f02a84c7d889e7aa6d065c72a62f24d1ea2af1ae) QKr,Qa 224316729852879 70369851474565 h9 Qg (V 0x42f3a131f3e035e2aa2031812421c012b8ae81b79985a7d8) QKC,Qa 114350197575296 35185219340928 h9 Qg (V 0x7eb04a34964b8ee15c45b8ad116415293717) QKF,Qa 184759839623616 149534664820864 h9 Qg (V 0x12d0530941570128af72b64768874b606) QeQ,Qa 92359832580147 21991071424545 h9 Qg (V 0x12e05809c15d0198ac7cc8108d178d72a6ae) QeQ,Qa 224321091929299 83581439312001 h9 Qg (V 157167519709038) Qqo,Qa 3368076647537 1169036412961 h9 Qg (V 0x1290d108b01d7246cc6868a885080a7a48e9) QeT,Qa 1787142710938 1649569440384 h9 Qg (V 0x1250c108d0191477276c168f6017498a88658107a78ca) QeT,Qa 3559454149875 3454227450017 h9 Qg (V 0x8e41682e57697c604a665880728624) Qqo,Qa 1855878969024 69021475456 h9 Qg (V 20344841064484) QKS,Qa 1605250057687 224413352069 h9 Qg (V 0x6e884a0c45562626a68087648c61405d22de72588710159329f) QLd,Qa 1605250056215 155693875205 h9 Qg (V 73133196460901) QLg,Qa 4187593363260 3315714755108 h9 Qg (V 0x4663ce3a04083428e78608897c37696e66a770b6451680c808910a04a) QLi,Qa 3574285421876 1375194843172 h9 Qg (V 0x1290d108b01d7266ce68860874b8a885080a7a68e9) QeT,Qa 1535819998614 1391871402116 h9 Qg (V 0x1a521f28124d2d97a688284e8da0280d015c) QLl,Qa 1535819998592 292359774336 h9 Qg (V 4966469798) QpZ,Qa 3917010411129 1099511630369 h9 Qg (V 0x8273a46a90a884f3cc6d10d07d034064504488940670b10a) QLo,Qa 3849230454328 1650072750624 h9 Qg (V 0x1290d108501d14b7276cf69160f7498a88508297a78ca) QeT,Qa 1993358968669 1718256665093 h9 Qg (V 0x6a68263887648d84461405d26677db3490434d57288a840a) QLF,Qa 4048022122170 3453162105504 h9 Qg (V 121458057959273) QLI,Qa 313017216578251 30786325586561 h9 Qg (V 0x8f076c16a2eb8676cf82468c0802067e564d) QLN,Qa 296249664210391 14774687498373 h9 Qg (V 0x8f02e81645e67658ab1065887077aa482601) QLO,Qa 297349175839207 281474976712869 h9 Qg (V 0x8b01245a64252a97eb0464c83471cb8ea1405c24462c0) QLP,Qa 296249664210391 1580547965061 h9 Qg (V 0x8f07681645e62e586b6ca0c654824782a684080500201) QLR,Qa 297349175839207 294669116246181 h9 Qg (V 0x7301245a64252a966b0464c83471cb76a1405c24462c0) Qqt,Qa 349782145640610 283811447318688 h9 Qg (V 0x73012a5ad42c2ab665769) Qqt,Qa 3560309993523 2218115735585 h9 Qg (V 0x6a86d060475c72282484c7808c488022524d1812d929f0a90d1005) QMz,Qa 316178312699513 316178312464929 u_l Qg (V 0x4f05a85674a45e936c06a1eb) QMH,Qa 527486324817659 QA QA Qg (V 0x5305675a84a45e94e53ac0aa6ae82f22b) QOm]
abbrev QqB (j:Nat):=QqA.any (fun c=>Qaz j&&&c.m==c.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QOn:N a9 (B 4095) 14 (B 4095):=Qk 4095 13 Qg (Qi Qg) QqA (by decide +kernel) (by
  change (List.range 8192).all QqB=true
  apply Qc [128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 8192 (List.range 8192)).all QqB=true from by decide +kernel)⟩ <;> decide +kernel)
abbrev QfY:List ℕ:=[2015,2031,2038,2039,2043,2045,2046,2047,3039,3055,3062,3063,3067,3069,3070,3071,3551,3567,3574,3575,3579,3581,3582,3583,3807,3823,3830,3831,3835,3837,3838,3839,3935,3951,3958,3959,3963,3965,3966,3967,3999,4015,4022,4023,4027,4029,4030,4031,4063,4079,4086,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QfZ:a1 a9 h9 49617294682 Qfb 0 0 14 []=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QeV:(m4 Qfb 0 0 14 [] a9 (i8 a9 h9 [] Y)).all (fun s=>QfY.any (fun m=>s.ws.map J.tt==B m))=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:b9 a9 14:=Td QfZ Qcp QeV (E QnR (E QnS (E Qoe (E Qof (E Qoh (E Qol (E Qom (E QwC (E Qop (E Qor (E Qox (E Qoy (E QoB (E QoC (E QoD (E QxE (E QoG (E QoH (E QoK (E QoL (E QoS (E QoU (E QoV (E QBr (E QoZ (E Qpb (E Qpo (E Qpq (E Qpr (E Qps (E Qpt (E QDG (E Qpu (E Qpv (E Qpz (E QpA (E QpB (E QpD (E QpE (E QFq (E QpG (E QpH (E QpI (E QpJ (E QpK (E QpL (E QpM (E QGv (E QGx (E QGB (E QIG (E QII (E QJb (E QJg (E QJi (E QOn a3))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev K3:List (Nat×Nat):=[]
abbrev x8:Nat:=19102182053
lemma Bl:x8≠0/\x8≠a9:=by decide +kernel
lemma Sk:u8 (Cf.map (fun p=>(x8:ℕ).testBit (6*p.1.val+p.2.val)))=x8:=by decide +kernel
lemma Tq:k5 K3 a9=a9:=by decide +kernel
lemma Ta:k5 K3 x8=h9&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:(D6 a9).image (k5 K3)=D6 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19102182053:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (19102182053:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124966__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[1,9]⟩,⟨.or,[5,11]⟩,⟨.or,[0,3]⟩,⟨.or,[10,14]⟩,⟨.or,[4,6]⟩,⟨.or,[1,16]⟩,⟨.or,[15,17]⟩,⟨.and,[13,18]⟩,⟨.or,[2,17]⟩,⟨.and,[7,20]⟩,⟨.or,[8,16]⟩,⟨.and,[15,22]⟩,⟨.or,[21,23]⟩,⟨.or,[19,24]⟩,⟨.or,[12,25]⟩],26⟩
theorem Wu:PEqualNP.MetaComplexity.FanInTwo S7:=by
 intro g hg
 simp only [S7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124966__k15_aux
open PEqualNP.Outside.V_meta_124966__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124966__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S7, Wu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xh C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
