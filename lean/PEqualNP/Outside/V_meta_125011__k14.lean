import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125011__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Ra (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Ew (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ra bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i7:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Ew bop uop s z s'/\i7 zs s'
variable {bop uop goal}
theorem k5 {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem F3 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
  obtain ⟨w,hw,hD⟩:=ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem A8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
def u5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u5 xs ys)
 | _,_=>False
lemma Cd (pfx:List ℕ) {xs ys:List ℕ} (h:u5 xs ys) :
  u5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma De:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u5 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,hlen,hP⟩
  have hx:xs=[]:=List.eq_nil_of_length_eq_zero hlen
  subst hx
  exact ⟨[],rfl,hP,fun ys hly _=>by rw [List.eq_nil_of_length_eq_zero hly];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have hex_hd:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,hlen,hP⟩
   cases xs with
   | nil=>simp at hlen
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
  let a0:=Nat.find hex_hd
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec hex_hd
  obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
  refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
  cases ys with
  | nil=>simp at hly
  | cons b yt =>
   rcases hlex with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
   . exact htl_min yt (Nat.succ.inj hly) hPy hlex'
end Por
section Lists
theorem y4 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem y6 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ec {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem v8 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma B8 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl hab
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma e3 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d6 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem h5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y2 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g6 (x:ℕ):a7 x 0=x % 64:=by rw [y2];simp
lemma g5 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y2,y2,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m1 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w5 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 x l+a7 y l < 64) ->
  x+y < 64^L/\∀ l < L,a7 (x+y) l=a7 x l+a7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hsum
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [g6] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g5] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g6,g6,g6,hmod]
    | succ l=>rw [g5,g5,g5,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 y l<=a7 x l) ->
  x - y < 64^L/\∀ l < L,a7 (x - y) l=a7 x l - a7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hle
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [g6] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [g5] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a7 b l<=a7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [g6] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g5] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g6,g6,g6,hmod]
  | succ l=>rw [g5,g5,g5,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def j6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j6 K rest
lemma t4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f9]
 | succ L ih =>
  intro x hx
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hsplit:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b
   constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have h64:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
       simp only [hr,decide_true,Bool.true_and] at h1
       rw [Nat.testBit_land];exact h1
     . have h64:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
       rw [hr',Nat.testBit_land];exact h1
  rw [hsplit]
  unfold f9
  have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g6];exact h0
    | succ l=>rw [g5];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g6] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g5] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F9 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j6
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g6];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g5]
     have hdiv:((32+K - p.2)+64*j6 K rest)/64=j6 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma B9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma B5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Dg {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cx {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dh {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma y5 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w4 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma G2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d7 M' av (a&&&M')) (hb:d7 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g7];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m2 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma G3 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d7 M' av (a&&&M')) (hz:z ∈ d0 M a) :
  d7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d0 M' a'):=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w4 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i2 (M' w:ℕ):c7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c7;simp
end MaskOps
section Encoding
def l5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l5 l
theorem B3 (l:List Bool) (i:ℕ):(l5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l5,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l5];cases b
   . simp
   . simp;omega
def e8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l5 (pairs.map fun pq=>w.testBit pq.1)
def f3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l5 (pairs.map fun pq=>w.testBit pq.2)
lemma G9 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e8,B3,G9]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f3,B3,G9]
lemma Ex (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a&&&b)=e8 pairs a&&&e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Gr (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a|||b)=e8 pairs a|||e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Ep (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a&&&b)=f3 pairs a&&&f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Go (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a|||b)=f3 pairs a|||f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Ey {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e8 pairs (M^^^a)=(2^pairs.length - 1)^^^e8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Eq {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f3 pairs (M^^^a)=(2^pairs.length - 1)^^^f3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma H2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j7 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j7,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure l9 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d2 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x6 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k3 (n:ℕ) (f:ℕ->Bool):d2 n f=f n:=by cases n <;> rfl
theorem Qz {α:Type} (n:ℕ) (f:ℕ->α):x6 n f=f n:=by cases n <;> rfl
def c3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e7 (x y:Bool):c3 x y=(x||y):=by cases x <;> rfl
def q1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r7 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fb (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q1 ls a b s=true:=by
 unfold q1;simp only [h5]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ei (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r7 ls a s=true:=by
 unfold r7;simp only [h5]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c9 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c9 d w) ih) ws
theorem q8 (d:Bool):a9 d []=0:=rfl
theorem h8 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(c9 d w)|||a9 d ws:=rfl
theorem H6 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [q8]
 | cons x xs ih=>simp [h8,ih,Nat.or_assoc]
theorem y0 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp [q8]
 | cons w ws ih=>simp [h8,ih]
def t7 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b8 sA=>Nat.beq (Nat.lor b8 sA) m60)
  (fun w tl ih =>
   x6 (Nat.land w.hi w.s1) (fun wA =>
   x6 (a9 true tl) (fun suf =>
   fun b8 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d2 (Nat.lor b8 w.s0) (fun r1 =>
      d2 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c3
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60))
        (Nat.beq r1 b8))))
     true (Nat.beq (Nat.lor b8 sA) m60))))
  ws
def t9 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t7 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def C7 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gs (z:ℕ) (ws:List E):C7 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (C7 z xs) true (Nat.beq z x.tt)=_
  rw [h5,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i9 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (C7 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem H0 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i9 cell z ws=true:=by
 unfold i9;simp only [h5,Gs]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def x2 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem M3 (xs:List E):∀ acc k,x2 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change x2 xs (x::acc) k=_;rw [ih];simp
def g2 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem I1 (target:ℕ) (ws:List E):g2 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g2];rfl
  | cons _ _=>simp [g2]
def j8 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c3 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r5 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c3 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d2 (Nat.land a.tt b.tt) fun ab =>
     d2 (Nat.lor a.tt b.tt) fun aob =>
      c3 (Nat.beq a.tt target)
      (c3 (Nat.beq b.tt target)
      (c3 (Nat.beq ab target)
      (c3 (Nat.beq aob target)
      (c3 (Nat.beq ab ngoal)
      (c3 (Nat.beq aob ngoal)
       (d2 (Nat.xor cell a.tt) fun na =>
       d2 (Nat.xor cell b.tt) fun nb =>
        c3 (Nat.beq (Nat.land na b.tt) target)
        (c3 (Nat.beq (Nat.lor na b.tt) target)
        (c3 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d2 (Nat.land a.tt b.tt) fun ab =>
      d2 (Nat.lor a.tt b.tt) fun aob =>
       c3 (Nat.beq a.tt target)
       (c3 (Nat.beq b.tt target)
       (c3 (Nat.beq c.tt target)
       (c3 (Nat.beq (Nat.land ab c.tt) target)
       (c3 (Nat.beq (Nat.lor aob c.tt) target)
       (c3 (Nat.beq (Nat.lor ab c.tt) target)
       (c3 (Nat.beq (Nat.land aob c.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem M1 (ws:List E):v0 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v0 _+1=_+1;rw [ih]
def u4 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (t9 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def S5 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d2 (Nat.xor zlo zhi) fun zs1 =>
  d2 (Nat.land zlo zs1) fun zs0 =>
  d2 (Nat.lor (Nat.lor pmCut (a9 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  x2 mid post fun m=>x2 pre m fun r =>
   c3
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (u4 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c3
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c3
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (u4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def S6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d2 (Nat.lor x y) fun zc =>
 d2 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S5 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S6 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q1 ls a.tt b.tt tt)
def y8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d2 (c9 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def x0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d2 (c9 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (y8 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def o7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List l9 :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if t9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dt (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u4 m60 chkT chkS next ls pz c=(o7 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u4 o7;simp only [h5]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases t9 m60 c <;> simp
def j0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List l9 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q1 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i9 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o7 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o7 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List l9
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c9 d b
  let r:=j1 pre mid post
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m5 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c9 d a
  m5 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i5 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B2 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem L9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u8 S6 S5 j0 j1
 simp only [k3,h5,M3,e7,Dt]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B2,hd,Bool.and_assoc]
 . cases q1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B2,hd,Bool.and_assoc]
theorem Eb (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   y8 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m5 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d2 (c9 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (y8 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k3,h5,h5,ih,L9,L9]
  simp only [m5,List.any_append]
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (c9 d b) pmCut (j1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (c9 d b) pmCut (j1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem I7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   x0 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i5 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d2 (c9 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (x0 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (y8 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k3,h5,ih,Eb]
  simp only [i5,List.any_append]
  cases (m5 cell m60 guard d maxNext sz ls pz ws a (c9 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def T (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def Y (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (T l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then t9 m60 l else true)
end FastEval
section Soundness
def w8 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e8 pairs w.tt
 hhi:w.hi=f3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  w8 w.c lanes.length (fun l=>c7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w5]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=B9 ha1 hb1
 refine ⟨h1,fun he=>(i2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Fw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ex]
 . rw [ha.hhi,hb.hhi,Ep]
 . refine ⟨q6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g7]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v7 ha.hb.1,fun l hl=>?_⟩
   rw [m1]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g7,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Lj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gr]
 . rw [ha.hhi,hb.hhi,Go]
 . refine ⟨v7 ha.ha.1,fun l hl=>?_⟩
   rw [m1]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m2 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Fx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ey (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Eq (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w4 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w4 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Cg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m1,w5]
 . exact Cr h1 h2 h3 h4
 . exact Cx h1 h2 h3 h4
lemma El (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ff (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t8 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ed (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [y0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=F3 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (El M pairs[r].1 pairs[r].2) (Ff M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w2 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w2 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=k5 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [y0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=A8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m0 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bv {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i7 (b2 M) (d0 M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard:=k5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card>=zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases hreuse with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have ht_eq:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem hzr];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=A8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at hreuse;obtain ⟨ha_nr,hb_nr⟩:=hreuse
      have hsc:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
      have ht_eq:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
      have hsubR:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have hsubS:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases hzR:z ∈ R'
      . have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
        have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
         hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu huS
          rcases Finset.mem_insert.mp hu with rfl | hu1
          . exact ha_nr (hSrest huS)
          . rcases Finset.mem_insert.mp hu1 with rfl | hu2
            . exact hb_nr (hSrest huS)
            . exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
        . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
          . by_cases hwz:w=z
            . subst hwz
              rcases t8 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
          . exact Or.inr ⟨w,hw,hwA⟩
      . by_cases hzS:z ∈ S'
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu huR
            rcases Finset.mem_insert.mp hu with rfl | hu1
            . exact ha_nr (hRrest huR)
            . rcases Finset.mem_insert.mp hu1 with rfl | hu2
              . exact hb_nr (hRrest huR)
              . exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
          . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            . exact Or.inl ⟨w,hw,hw0⟩
            . by_cases hwz:w=z
              . subst hwz
                rcases Ed M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=A8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b9 M pairs lanes w)
  (R S:Finset ℕ) (b8 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b8 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d6,d6]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,y0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w2 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w2 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c9 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c9 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w2 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Cc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b8 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) ->
   t7 (2^pairs.length - 1) ws b8 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b8 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d6];apply Nat.eq_of_testBit_eq;intro r
  rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  . simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
    . exact Or.inl h1
    . exact Or.inr h2
    . simp at hw
    . simp at hw
  . simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);simp [h1,h2]
 | cons w rest ih =>
  intro hnd hwf R S b8 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (x6 (Nat.land w.hi w.s1) (fun wA=>x6 (a9 true rest) (fun suf =>
   fun b8 sA=>Bool.rec (d2 (Nat.lor b8 w.s0) (fun r1=>d2 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c3
     (Bool.rec false (t7 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t7 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t7 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t7 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b8))))
    true (Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1))))) b8 sA=true
  simp only [Qz,k3,h5]
  by_cases hdone:Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b8 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d6,Nat.testBit_lor,m0 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b8.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d6,Nat.testBit_lor,e3,x8 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d6,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d6,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d6,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d6,Nat.testBit_lor,e3,x8 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b8 w.s0) b8=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b8 w.s0=b8:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d6,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d6,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d6,Nat.testBit_lor,e3,x8 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y3 rest hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d6,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d6,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d6,Nat.testBit_lor,e3,x8 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y3 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e7,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y3 rest hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y3 rest hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma A5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  t9 (2^pairs.length - 1) ws=true:=by
 unfold t9;rw [h5]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t5 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bv hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Cc ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G6 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j8 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v8 hnd h
  simp [j8,e7,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  change insert z rest={target} at htl
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0:rest=∅:=by
   have hc:=congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j8,e7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j8,e7,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j8,e7,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=v8 hnd hs'
    simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j8,e7,hx,hae]
lemma G7 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  r5 M target (M^^^target) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=G6 hnd h h1
   cases ws with
   | nil=>simp [j8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r5,j8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j8,e7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r5,k3,e7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j8] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f1,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
    change insert z2 rest2={target} at htl
    have hzr2:z2 ∉ rest2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
    have hr20:rest2=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr20
    have hz2g:z2=target:=Finset.singleton_injective (by simpa using htl)
    subst z2
    have hs1':insert z1 rest1=A2:=by simpa using hs1
    have hzr1:z1 ∉ rest1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
    have hws_ne:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . exfalso
       have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     . have hxa:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
        exact (Finset.mem_singleton.mp ha).symm
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       have hr1_sub:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
        simpa [hxa] using this
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . exfalso
         have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
         have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
         have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
         have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at this
         have hxt:x.tt=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
         simp [r5,e7,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [r5,k3,e7,Bool.or_eq_true,Nat.beq_eq,e3,d6,u7]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
        rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz1.1
        . rcases hz1.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
         . right;right;left;rw [h,(habsorb x.tt y.tt).1]
         . left;rw [h,(habsorb x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
         . left;rw [h,(habsorb x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rw [← hu_eq] at h1
          have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
         rcases hz1_op with he | he
         . right;right;right;right;left;exact he.symm.trans hz2_eq
         . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     . have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
         . exfalso
           have hza:=hcomp_and_or x.tt (hsub x (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases htz with h | h
           . right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
         . rcases htz with h | h
           . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (hz1_eq ▸ h).symm
         . exfalso
           have hza:=hcomp_and_or y.tt (hsub y (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at h1
         have hat:a=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases ha_xy with rfl | rfl
         . left;exact hat
         . right;left;exact hat
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
     . rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
       . have hrcard:rest1.card=1:=by
          have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
         obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
         subst hc_eq
         have huv_pair:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have habc:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
          rw [h3fs];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
         have ha_nc:a≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hb_nc:b≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hperm3:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
          rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl hab
           | exact absurd rfl ha_nc
           | exact absurd rfl hb_nc
           | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
           | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
           | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [r5,k3,e7,Bool.or_eq_true,Nat.beq_eq,e3,d6]
         have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
            cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
         rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
         all_goals
          try (rw [Nat.and_comm y.tt x.tt] at h)
          try (rw [Nat.or_comm y.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt x.tt] at h)
          try (rw [Nat.or_comm w.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt y.tt] at h)
          try (rw [Nat.or_comm w.tt y.tt] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp [← h]
       . exfalso
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1
         have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
         have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have hrcard:rest1.card<=1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def d3 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Ck {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d3 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k6 hwf_w).2 l hl
  simp only [d3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d3 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Ci {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:l9),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a9 d l1)) (j1 pre (l1.reverse++acc) post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a9 d l1)) (j1 pre (l1.reverse++acc) post) post true) ->
   c ∈ m5 cell m60 guard d maxNext sz ls pz ws a (c9 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m5,List.mem_append,List.reverse_nil,q8,d6,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h8,d6,Nat.or_assoc] using hc
lemma Cj {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:l9),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i5 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i5,List.mem_append,List.reverse_nil,q8,d6,Nat.or_zero] at hc ⊢
  left;exact Ci l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h8,d6,Nat.or_assoc] using hc
lemma H1 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d3 l1 l=d3 l2 l :=
 (hp.map _).sum_eq
def i0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i0 tt rest
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i1 tt rest
lemma Cl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w8 (i0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i0
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g5]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest)/64 =
       i0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w8 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g5]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma I5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length<=63) :
  T ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (T ws) l=d3 ws l/\d3 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [T,d3,y2],by simp [d3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k6 hwf_w
  have hadd:=F6 lanes.length w.c (T rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+T rest) l=a7 w.c l+d3 rest l /\
   a7 w.c l+d3 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def d8:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>d8 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,d8 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,d8 false k (insert z av))
def e0:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e0 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e0 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e0 false u (insert z av0) av)
def J4:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g8 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,J4 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d9:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g8 bop uop false s z s'/\d9 nb zs s') \/
   (nb=true/\∃ s',g8 bop uop true s z s'/\d9 false zs s')
variable {bop uop goal}
theorem H3 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) (hle:k<=n) :
  d8 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem A6 {k:ℕ} {av:Finset α} (h:d8 bop uop goal false k av) :
  d8 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x9 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d8 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  d8 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem A3 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e0 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e0 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem F5 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av) :
  e0 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem G1 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e0 bop uop (!nb) u av0 av) (hb:d8 bop uop goal nb m av) :
  d8 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e0 bop uop used u av0 av->d8 bop uop goal nb' m av ->
   d8 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x9 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact A6 hsub
   . exact hsub
  | succ u ih =>
   intro av0 hdisj hr hb
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
   . exact Or.inl (ih used av0 hdisj skip hb)
   . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih used (insert z av0) hdisj tail hb⟩)
   . subst hu
     have hnb0:nb'=false:=hdisj rfl
     subst hnb0
     have htl:=ih false (insert z av0) (fun h=>Bool.noConfusion h) tail hb
     exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,htl⟩)
 have hres:=go (!nb) nb u av0 (by cases nb <;> simp) hr hb
 cases nb <;> simpa using hres
theorem F4 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av) :
  e0 bop uop used (u+1) av0 av:=Or.inl h
theorem F7 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e0 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem F8 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e0 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Bp {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop used u av0 s) (hs:g8 bop uop false s z s') :
  e0 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A3 (F7 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Bq {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop false u av0 s) (hs:g8 bop uop true s z s') :
  e0 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A3 (F8 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem A4 {zs:List α} {s:Finset α} (h:d9 bop uop goal false zs s) :
  d9 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h6 {nb:Bool} {zs:List α} {s:Finset α}
  (h:d9 bop uop goal nb zs s):i7 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Bo {zs:List α} {s:Finset α}
  (h:d9 bop uop goal false zs s):i7 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem G4 {nb:Bool} {k:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,d9 bop uop goal nb zs s:=by
 induction k generalizing nb av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inl ⟨insert z rest,
       ⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . subst hnb
    obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,A4 htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inr ⟨rfl,insert z rest,
       ⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem Bu {nb:Bool} {zs:List α} {s:Finset α} (h:d9 bop uop goal nb zs s) :
  d8 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x9 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x9 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def w3 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,J4 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g1:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',w3 bop uop false ls s z s'/\g1 nb z zs s') \/
   (nb=true/\∃ s',w3 bop uop true ls s z s'/\g1 false z zs s')
def j4:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g8 bop uop false s0 z sm/\j4 used zs sm s) \/
   (used=true/\∃ sm,g8 bop uop true s0 z sm/\j4 false zs sm s)
variable {bop uop goal}
theorem k4 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g1 bop uop goal nb ls zs s):d9 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cp {u1 u2:Bool} {s0 s1 f1:Finset ℕ} {z1 z2:ℕ}
  (h1:g8 bop uop u1 s0 z1 s1) (h2:g8 bop uop u2 s1 z2 f1)
  (hnot:¬ w3 bop uop u2 z1 s1 z2 f1) :
  (∃ s' ⊆ s0,g8 bop uop u1 s' z1 f1) \/
  (z2 < z1/\∃ sm,g8 bop uop u2 s0 z2 sm/\g8 bop uop u1 sm z1 f1):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j2:=by
  have hm:z1 ∈ A2 ∪ j2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j2
 have hr2_eq:j2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ r1:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ r1:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
   have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   . rw [hs0,hr1_eq];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl hz2_A1
       . exact Or.inr h
   . rw [hs2,hr2_eq,Finset.insert_comm]
 . right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
    ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   . rw [hs0,hr1_eq];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact hne he
     . exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [hs2,hr2_eq,Finset.insert_comm]
lemma Cq {u1 u2:Bool} {p:List ℕ} {s0 s1 f1:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j4 bop uop u1 p s0 s1) (h2:g8 bop uop u2 s1 z f1) :
  j4 bop uop (u1||u2) (p++[z]) s0 f1:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨f1,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,f1,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Bm {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j4 bop uop used p s0 s1) (h2:d9 bop uop goal nb q s1) :
  d9 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact A4 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:d9 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Bw {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j4 bop uop used p s0 s) :
  e0 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 f1:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e0 bop uop u_pre u av0 s1->j4 bop uop u_rem p s1 f1 ->
   e0 bop uop (u_pre||u_rem) (u+p.length) av0 f1:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 f1 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 f1 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Bp hr hst
     have res:=ih (u+1) u_pre u_rem sm f1 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Bq hr hst
     have res:=ih (u+1) true false sm f1 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Bt {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j4 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j4 bop uop u_pre L s0 s_prev/\g8 bop uop u1 s_prev z1 s:=by
 induction L generalizing used s0 with
 | nil =>
  simp only [List.nil_append] at h
  rcases h with ⟨sm,hs1,hsm⟩ | ⟨hu,sm,hs1,hsm⟩
  . rcases hsm with ⟨rfl,rfl⟩
    exact ⟨false,false,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
  . subst hu;rcases hsm with ⟨_,rfl⟩
    exact ⟨false,true,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
 | cons w L ih =>
  rcases h with ⟨sm,hsw,htl⟩ | ⟨hu,sm,hsw,htl⟩
  . obtain ⟨u_pre,u1,s_prev,hdisj,hor,htr_p,hst1⟩:=ih htl
    exact ⟨u_pre,u1,s_prev,hdisj,hor,Or.inl ⟨sm,hsw,htr_p⟩,hst1⟩
  . subst hu
    obtain ⟨u_pre,u1,s_prev,_,hor,htr_p,hst1⟩:=ih htl
    have hu0:u_pre=false/\u1=false:=by cases u_pre <;> cases u1 <;> simp at hor ⊢
    obtain ⟨rfl,rfl⟩:=hu0
    exact ⟨true,false,s_prev,fun _=>rfl,rfl,Or.inr ⟨rfl,sm,hsw,htr_p⟩,hst1⟩
lemma Cf {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d9 bop uop goal true ys s')->¬ u5 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j4 bop uop used pfx s0 s ->
   d9 bop uop goal (!used) sfx s ->
   g1 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g8 bop uop u2 s z2 s_next ->
    d9 bop uop goal (!(used||u2)) sfx s_next ->
    w3 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g1 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:w3 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
    cases hpeq:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
     subst hp
     rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
     exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have hlast:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [hlast]
     by_contra hnot
     rw [hp] at hreach
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Bt hreach
     rcases Cp hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e0 bop uop u_pre prev_rev.reverse.length av0 s' :=
        A3 (Bw hs0 hr_prev) hs'sub
       have htr_short:d9 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact A4 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d8 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Bu htr_short
       have hinv_u:e0 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d8 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        G1 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=G4 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:d9 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:d9 bop uop goal true ys s0 :=
        Bm (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u5 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Cd prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j4 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Cq hdisj2 hreach hst2
   have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (pfx++[z2]) (used||u2) s_next heq' hlen hreach' htr_tl
   rw [hlast'] at htl_por
   exact ⟨hpor2,htl_por⟩
  rcases htr with ⟨s_next,hst2,htr_tl⟩ | ⟨hnb,s_next,hst2,htr_tl⟩
  . have ⟨hpor2,htl_por⟩:=step_case false s_next (fun _=>rfl) hst2 (by simpa using htr_tl)
    exact Or.inl ⟨s_next,hpor2,by simpa using htl_por⟩
  . have hu0:used=false:=by cases used;rfl;simp at hnb
    subst hu0
    have ⟨hpor2,htl_por⟩:=step_case true s_next (fun h=>Bool.noConfusion h) hst2 (by simpa using htr_tl)
    exact Or.inr ⟨rfl,s_next,hpor2,by simpa using htl_por⟩
theorem Cs {k:ℕ} {av0:Finset ℕ} (h:d8 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g1 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=G4 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  De t (fun xs=>∃ s ⊆ av0,d9 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Cf hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Br {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d9 (b2 M) (d0 M) target nb zs s ->
   (∀ w ∈ s,d7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c7 M' w=true)).card<=zs.length /\
    d8 (b2 M') (d0 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c7 M' target=false:=by
   cases h:c7 M' target
   . rfl
   . rcases (i2 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c7 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [hnf]
  refine ⟨0,by simp [hfc],?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
          ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c7 M' w=true)).card <=
      (rest.filter (fun w=>c7 M' w=true)).card +
      (if c7 M' a=true then 1 else 0)+(if c7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c7 M' w=true))
      (rest.filter (fun w=>c7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c7 M' w=true)).card <=
       (if c7 M' a=true then 1 else 0)+(if c7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c7 M' w=true)).card =
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c7 M' a=true->c7 M' b=true->c7 M' z=true:=by
     intro hfa hfb
     rw [i2] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c7 M' a=true\/c7 M' b=true\/c7 M' z=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i2 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g7,h0];left;simp
           . rw [h7,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h7,h1,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g7,h0];left;simp
           . rw [h7,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g7,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h7,h1,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c7 M' a <;> cases hfb:c7 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c7 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c7 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c7 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases G2 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . subst hnb
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c7 M' z=c7 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i2,i2,w4 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c7 M' w=true)).card <=
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c7 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c7 M' w=true)).card =
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c7 M' a=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases (i2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,A6 hb'⟩
    . rcases G3 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,A6 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma G8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 have hm:=Bo h
 apply Nat.eq_of_testBit_eq;intro r
 rw [y0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=F3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m0 (hwf w hw)] at hwr;simp [hr] at hwr
def j9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w7 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq a.tt target)
    (c3 (Nat.beq b.tt target)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d2 (Nat.land a.tt b.tt) fun ab =>
      d2 (Nat.lor a.tt b.tt) fun aob =>
       c3 (Nat.beq a.tt target)
       (c3 (Nat.beq b.tt target)
       (c3 (Nat.beq c.tt target)
       (c3 (Nat.beq (Nat.land ab c.tt) target)
       (c3 (Nat.beq (Nat.lor aob c.tt) target)
       (c3 (Nat.beq (Nat.lor ab c.tt) target)
       (c3 (Nat.beq (Nat.land aob c.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma G0 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j9 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v8 hnd h
  simp [j9,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . change insert z rest={target} at htl
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j9,e7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j9,e7,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j9,e7,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Co {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  w7 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=G0 hnd h h1
   cases ws with
   | nil=>simp [j9] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [j9,w7] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j9,e7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [w7,e7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [j9] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨f1,⟨A2,j2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j2={target} at htl2
        have hz2_nr2:z2 ∉ j2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j2=∅:=by
         have hc:=congrArg Finset.card htl2
         rw [Finset.card_insert_of_notMem hz2_nr2,Finset.card_singleton] at hc
         exact Finset.card_eq_zero.mp (by omega)
        subst hr2_0
        have hz2_eq:z2=target:=Finset.singleton_injective (by simpa using htl2)
        subst hz2_eq
        have hs1':insert z1 r1={u,v}:=by simpa using hs1
        have hz1_nr1:z1 ∉ r1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
        have hr1_card:r1.card=1:=by
         have hc:=congrArg Finset.card hs1'
         rw [Finset.card_insert_of_notMem hz1_nr1,Finset.card_pair huv] at hc;omega
        obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp hr1_card
        have hz1_nc:z1≠c:=fun he=>hz1_nr1 (he ▸ Finset.mem_singleton_self _)
        have huv_eq:({u,v}:Finset ℕ)={z1,c}:=by simpa using hs1'.symm
        have hz2_zc:z2 ∈ b2 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact y5 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
          rcases hz1.1 with hz1e | hz1e <;> rcases hc_ab with hce | hce <;> rcases hz2_zc.1 with he | he
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
         match ws,hlen,hs0' with
         | [x,y],_,hs0' =>
          have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs0'
          have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
           have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
           have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
           rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
          simp only [w7,e7,Bool.or_eq_true,Nat.beq_eq,e3,d6]
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . rcases hz2_simpl with he | he | he | he <;> simp [he]
          . rcases hz2_simpl with he | he | he | he
            . exact Or.inr (Or.inl he.symm)
            . exact Or.inl he.symm
            . exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm,← he])))
            . exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm,← he])))
        ·
         have hca:c≠a:=fun h=>hc_ab (Or.inl h)
         have hcb:c≠b:=fun h=>hc_ab (Or.inr h)
         have hlen3:ws.length=3:=by
          rw [← hcard_s,hs0]
          have h1:(({a,b}:Finset ℕ) ∪ {c})=insert c {a,b}:=by ext x;simp;tauto
          rw [h1,Finset.card_insert_of_notMem (by simp [hca,hcb]),Finset.card_pair hab]
         have h3:=G7 hnd hsub ht0 ht1 (h6 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def S3 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d2 (Nat.xor m60 a.lo) fun zlo =>
  d2 (Nat.xor m60 a.hi) fun zhi =>
  d2 (Nat.land a.hi a.s1) fun zs0 =>
  d2 (Nat.lor (Nat.lor preCut0 (a9 false post)) zs0) fun baseZ0 =>
  x2 pre post fun r =>
   c3
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def S4 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d2 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S3 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def y9 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d2 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S4 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (r7 ls a.tt tt)
def C6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (y9 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List l9 :=
 let tt:=Nat.xor cell a.tt
 if !r7 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i9 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a9 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q0 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Fe (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  y9 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold y9 S4 S3 q7
 simp only [k3,h5,M3,e7]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r7 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i9 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,B2,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Fd (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   C6 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (C6 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (y9 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [h5,ih,Fe]
  simp only [q0,List.any_append]
  cases (q7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Df {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:l9),
   c ∈ q7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a9 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q0 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,q8,d6,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q0,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h8,c9,d6,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def C0 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d2 (v0 ws) fun sz =>
  c3 (g2 target ws) (x0 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def C3 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d2 (v0 ws) fun sz =>
  d2 (Nat.succ nk) fun maxNext =>
   c3 (g2 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c3 (x0 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (C6 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (x0 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a9 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def u3 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g2 target ws,fun _ _ ws=>g2 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j8 target ngoal ws,fun _ _ ws=>j9 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>r5 cell target ngoal ws,fun _ _ ws=>w7 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (C3 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          C0 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def N (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (u3 cell target ngoal m60 guard k).2
  (u3 cell target ngoal m60 guard k).1
  nb ls pz ws
def g9 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=v0 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a9 false st0.ws) m60 then
    (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i5 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q0 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem J0 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  N cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g2 target st0.ws||(g9 cell m60 guard (k+2) st0).any
    (fun s=>N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold N g9
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change C0 cell target m60 guard (k+2) (u3 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C0
   simp only [k3,e7,I7,List.any_map,Function.comp_def]
 . unfold N g9
   simp only [hnb,↓reduceIte]
   change C3 cell target m60 guard (k+2)
    (u3 cell target ngoal m60 guard (k+2)).1
    (u3 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C3
   simp only [k3,e7,h5,I7,Fd]
   congr 1
   cases Nat.beq (v0 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a9 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem A7 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g2 target s.ws)=true)
  (h2:(L.flatMap (g9 cell m60 guard (k+2))).all
   (fun s=>!N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!N cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [J0]
 have hng:g2 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g9 cell m60 guard (k+2) s).any (fun c=>N cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g9 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
theorem Dn (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g2 target st0.ws=true)
  (h2:(g9 cell m60 guard (k+2) st0).all
   (fun s=>!N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  !N cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=A7 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
def i6 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e0 (b2 M_l) (d0 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d7 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d3 ws l=32+u+k
lemma w1 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes k pz ws)
  (htr:d9 (b2 M) (d0 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 lanes.length=f9 lanes.length:=by
 rw [t4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Br hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=G1 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (H3 hb_all (by omega))
 have hfc:=Ck hnd hwf hl
 omega
lemma Bx {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i6 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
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
  i6 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k6 hwf_a
 have hbc_bl:=k6 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v7 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q6 (q6 hwf_a.ha.1 hwf_b.ha.1) (v7 hwf_a.hb.1)
  . exact q6 (v7 hwf_a.ha.1) (q6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m1,w5]
  . exact Dh h1 h2 h3 h4
  . exact Dj h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m1]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (B5 h1 h2).1
 have hadd:=F6 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Cg hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a7 ((pz+(a.c&&&b.c)) - nw.c) l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a7 (a.c&&&b.c) l<=a7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e0 (b2 M_l) (d0 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+a7 b.c l+d3 r l:=by
   rw [H1 hperm l];simp only [d3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d3 (nw::r) l=a7 nw.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases G2 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,F4 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m1,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F7 hr_av ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases hav_ws b hb_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m1,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g7,h0];left;simp
         . rw [h7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h7,h1,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g7,h0];left;simp
         . rw [h7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g7,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h7,h1,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Dg hca1 hcb1).2 hone
      rw [m1] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::b::r) l=a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ca {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d0 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i6 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i6 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k6 hwf_a
 have hsub0:=g4 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e0 (b2 M_l) (d0 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+d3 r l:=by
   rw [H1 hperm l];simp only [d3,List.map_cons,List.sum_cons]
  have hsum_nwr:d3 (nw::r) l=a7 a.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases G3 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,F5 (F4 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F8 hr_av ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a7 a.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w4 (hL_sub _ hmem)]
     rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,F5 hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=g4 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Dr {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes (k+3) pz ws)
  (hpor:g1 (b2 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g9 M (2^pairs.length - 1) (f9 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    i6 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g1 (b2 M) (d0 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k4 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=v8 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (t4 lanes.length pz hinv.1).mp (w1 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f9 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k4 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k5 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ o7 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold o7;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=A5 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=t5 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a9 d cws=m60) ->
      ∃ c ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        i6 nb avM_fn lanes (k+2) c.pz c.ws /\
        g1 (b2 M) (d0 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:b9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:i9 M z ws=true :=
      H0 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q1 ls a.tt b.tt z=true:=Fb ls a.tt b.tt z hpor_ab
     have hz_op:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,hz_eq⟩:=hz_op
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:b9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Fw hwf_a hwf_b
      . subst hz_eq;exact Lj hwf_a hwf_b
     have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(hperm.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← hbase,← hset]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
      constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
        have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ rest)
     let keepB:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Bx (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=b.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h1⟩)
        have hlen_c:(nw::b::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have hlen_c:(nw::a::b::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':i6 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w1 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=k6 hwf_a;have hbc_bl:=k6 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a7 pz0 j:=by
       intro j hj
       have hrel:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a7 nw.c j<=1:=((k6 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g4 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g4 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,H6,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j0 M m60 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j1 (l0.reverse++[]) l1.reverse post=r:=by simp [j1,r,List.append_assoc]
      rw [hr_of]
      unfold j0
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':q1 ls a.tt b.tt z=true:=hpor_b
      have hpz0_eq':Nat.sub (Nat.add pz (Nat.land a.c b.c))
        (Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       simp only [pz0,nw,zc,za,zb];cases isOr <;> rfl
      have hpz0_gd':Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      simp only [htt_eq,hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0_eq',hpz0_gd',hfr]
      have hnw_eq:(⟨z,if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:E)=nw:=by
       cases isOr <;> rfl
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c9 d nw|||a9 d r:=by
       rw [hbase_cut,d6,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c9 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||a9 d r) (c9 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c9 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||a9 d r) (c9 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c9 d a)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cj l0 [] 0 l1 post ⟨z,cpz,cws⟩
       cases isOr
       . exact Or.inl hmem_one
       . exact Or.inr hmem_one
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr hlt))
    unfold g9;simp only [M1]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60 :=
       fun _ _ hwfc hfc=>G8 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=B8 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y5 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact t5 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=B8 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y5 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=t5 hp hnd hwf (h6 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=B8 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>t6 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y5 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>t6 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k4 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k5 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i9 M z ws=true :=
     H0 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:r7 ls a.tt z=true:=Ei ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:b9 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b9 M pairs lanes nw:=by
     subst hzeq
     exact Fx (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
      ext x;simp [(hperm.map E.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
     simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
     constructor
     . intro hv;have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
       rcases he.mp (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact ⟨hr,hne⟩
     . rintro ⟨hv,hne⟩
       rcases he.mpr (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact hr
    let keepA:Bool:=decide (a.tt ∈ rest)
    have hli:=Ca (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map E.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,b9 M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map E.tt).toFinset=insert z rest:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl
         by_cases h1:v=a.tt
         . exact Or.inr (Or.inl h1)
         . exact Or.inr (Or.inr ⟨hv,h1⟩)
    have hlen_c:cws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=w1 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t4 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k6 hwf_a
       have hsa:=g4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a9 false cws=m60:=G8 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)=a9 false r:=by
     simp [r,H6]
    have hun:⟨z,cpz,cws⟩ ∈ q7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 false l0)) r post:=by
     unfold q7
     have hpor':r7 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u7,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i9 M (Nat.xor M a.tt) ws=true:=by simpa [u7,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)) (Nat.land a.hi a.s1)=c9 false nw|||a9 false r:=by
      rw [hbase_cut0,d6,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c9 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c9 false nw|||a9 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h8,h8] at hcut0;simp only [c9] at hcut0
        change (nw.s0|||a9 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a9 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Df l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g9;simp only [M1,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Cz {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   i6 nb avM_fn lanes k pz ws ->
   g1 (b2 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   N M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=v8 hnd hpor
  cases nb <;> simp [N,u3,I1,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact G0 hnd (k4 hpor) hle
   . exact G6 hnd (h6 (k4 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Co hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k4 hpor) hle
    . exact G7 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h6 (k4 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=J0 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [I1,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Dr hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d4:ℕ:=36
def d1:ℕ:=68719476735
def e1:ℕ:=14708399466
lemma Ee:d1=2^d4 - 1:=by decide +kernel
lemma m4 (r:ℕ):d1.testBit r=decide (r < d4):=by
 rw [Ee,Nat.testBit_two_pow_sub_one]
def J1:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qv (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l4:List (List Bool):=J1.map Qv
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D7 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e8 pairs w.tt)&&Nat.beq w.hi (f3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i0 w.tt lanes)&&Nat.beq w.b (i1 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v3 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e8 pairs w
 let hi:=f3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i0 w lanes
 let b:=i1 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i8 xs acc else i8 xs (x::acc)
lemma H9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u6 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold u6 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e3,d6,u7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Cl w.tt lanes
 . rw [hb];exact Cm w.tt lanes
def f5 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c1 (E:List (List Bool)) (i:ℕ):ℕ:=l5 (E.map fun w=>w.getD i false)
theorem Dk (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j5 (E:List (List Bool)) (i r:ℕ) :
  (c1 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c1,B3,Dk]
theorem B7 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem B6 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dm {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f5 w g).getD i false=w.getD i false:=by
 simp only [f5,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dl {w:List Bool} {g:Gate} :
  (f5 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f5,List.getD_eq_getElem?_getD]
theorem H7 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f5 w g)).getD r []=if r < E.length then f5 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem C1 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c1 (E.map (fun w=>f5 w g)) i=c1 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j5,j5,H7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dm (by rw [hl _ (B7 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [B6 (Nat.le_of_not_lt h)]
theorem Ds {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c1 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j5,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (B7 h)];exact hi)
 . rw [B6 (Nat.le_of_not_lt h)];rfl
theorem Ek {E:List (List Bool)} (hN:E.length=d4) (i r:ℕ) (hr:d4<=r) :
  (c1 E i).testBit r=false:=by
 rw [j5,B6 (by omega)];rfl
lemma I9 {x:ℕ} (hx:∀ r,d4<=r->x.testBit r=false):x&&&d1=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m4]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma J3 {x:ℕ} (hx:∀ r,d4<=r->x.testBit r=false):x|||d1=d1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m4]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def C2 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem k9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d4<=r->z.testBit r=false)) :
  c1 (E.map (fun w=>f5 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j5,H7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dl (w:=E.getD r []) (g:=g)
   rw [hl _ (B7 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w9 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f5 w g)) E
theorem Dx (gs:List Gate) :
  ∀ E,w9 gs E=E.map (fun w=>gs.foldl f5 w):=by
 induction gs with
 | nil=>intro E;simp [w9]
 | cons g gs ih=>intro E;show w9 gs (E.map (fun w=>f5 w g))=_;rw [ih,List.map_map];rfl
lemma Oj:l4.length=d4:=by decide +kernel
lemma M0:∀ w ∈ l4,w.length=12:=by decide +kernel
lemma A9:e1≠0/\e1≠d1/\e1&&&d1=e1:=by decide +kernel
lemma Eo:(List.range 12).all (fun i =>
  let x:=c1 l4 i
  Nat.beq x 0||Nat.beq x d1||(F.map (fun u=>Nat.land u d1)).contains x)=true:=by decide +kernel
lemma En:l5 (J1.map (fun p=>(14708399466:ℕ).testBit (6*p.1.val+p.2.val)))=e1:=by decide +kernel
def m3 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cw (i j w k:Nat) :
  (m3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m3]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m3,if_pos h] using h
   . simp only [m3,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m3,if_pos h] using h.symm
   . simp only [m3,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m3
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e2:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m3 i j (e2 xs w)
def B1:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B1 xs)
theorem v9 (xs:List (Nat×Nat)) (w k:Nat) :
  (e2 xs w).testBit k=w.testBit (B1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cw i j _ k).trans (ih _)
theorem Cu (xs:List (Nat×Nat)):Function.Injective (e2 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B1 xs).surjective k
 simpa only [v9] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ct (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a&&&b)=e2 xs a&&&e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_land]
theorem Da (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a|||b)=e2 xs a|||e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_lor]
theorem Cv (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a^^^b)=e2 xs a^^^e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_xor]
theorem Cn (xs:List (Nat×Nat)):e2 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v9]
def e5 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u0:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u0 xs (am/2) else u0 xs (am/2)
def B (am:ℕ):List ℕ:=u0 F am
theorem Ea {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e5 M A ⊆ e5 M A':=by
 intro x hx
 simp only [e5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem H5 (L:List ℕ):∀ (am a:ℕ),a ∈ u0 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u0] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u0] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d5 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j7 M target (List.range d4)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i8 raw []).map (v3 pairs lanes)
def k7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j7 M target (List.range d4)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (j6 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u6 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j7 M target (List.range d4)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (j6 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Db (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k7 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u6 M (j7 M target (List.range d4)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem H4:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i8 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i8]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i8,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i8,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Dd:∀ (xs acc:List ℕ),acc.Nodup->(i8 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i8,if_pos hc];exact ih acc h
  . rw [i8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Om (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v3 pairs lanes w).tt=w:=rfl
theorem Dw (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v3 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Om]
theorem I3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   i8 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Dw _ _ _
theorem Du {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u6 M pairs lanes (v3 pairs lanes y)=true:=by
 have e:u6 M pairs lanes (v3 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e8 pairs y) (e8 pairs y)&&Nat.beq (f3 pairs y) (f3 pairs y) &&
   Nat.beq (Nat.xor (e8 pairs y) (f3 pairs y)) (Nat.xor (e8 pairs y) (f3 pairs y)) &&
   Nat.beq (Nat.land (e8 pairs y) (Nat.xor (e8 pairs y) (f3 pairs y)))
    (Nat.land (e8 pairs y) (Nat.xor (e8 pairs y) (f3 pairs y))) &&
   Nat.beq (i0 y lanes) (i0 y lanes)&&Nat.beq (i1 y lanes) (i1 y lanes) &&
   Nat.beq (Nat.lor (i0 y lanes) (i1 y lanes))
    (Nat.lor (i0 y lanes) (i1 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem H8 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=v3 (j7 M target (List.range d4)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(H4 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  k7 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Db,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [I3];exact Dd _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=H8 hw
   exact Du (by rw [e3,e3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [I3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (H4 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=H8 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ec ha hl
theorem a4 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a5 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a4 (a4 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a5 (a4 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a4 (a5 h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a5 (a5 h)
def y7 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e2 xs M) M' &&
 Nat.beq (e2 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 let L1:=(y7 M A).map (e2 xs)
 let x7:=y7 M' A'
 L1.all (fun x=>x7.contains x)&&x7.all (fun x=>L1.contains x)
theorem Bs {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ y7 M A<->x ∈ e5 M A:=by
 simp only [y7,e5,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e3]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bz {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length<=l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card<=(l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
section CircPNB
def h9 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem By (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h9).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Di {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (av:Finset ℕ) (hinv:∀ i,d7 d1 av (c1 E i))
  (g:Gate) (hg:C2 g) :
  ∃ z,(d7 d1 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 d1 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d0 d1 a)) /\
   c1 (E.map (fun w=>f5 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ek hN
 have hmk:∀ r,d4<=r->d1.testBit r=false:=fun r hr=>by rw [m4];simp;omega
 have hmk':∀ r,r < d4->d1.testBit r=true:=fun r hr=>by rw [m4];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),k9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c1 E i,Or.inl (hinv i),k9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j5,GateOp.eval],hi i r⟩
  . refine ⟨c1 E i,Or.inl (hinv i),k9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j5,GateOp.eval],hi i r⟩
  . refine ⟨d1^^^c1 E i,?_,k9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c1 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c1 E i&&&c1 E j,?_,k9 hl hN _ _ ?_⟩
    . by_cases hz0:c1 E i&&&c1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c1 E i&&&c1 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,I9 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,I9 (hi i)];exact hinv i
            . by_cases he:c1 E i=c1 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j5,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c1 E i|||c1 E j,?_,k9 hl hN _ _ ?_⟩
    . by_cases hz0:c1 E i|||c1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c1 E i|||c1 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,J3 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,J3 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c1 E i=c1 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j5,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d1^^^c1 E i,?_,k9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c1 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Dy (gs:List Gate) (hg:∀ g ∈ gs,C2 g)
  (ht0:e1≠0) (ht1:e1≠d1) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h9).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d4 ->
   (∀ i,d7 d1 av (c1 E i))->∀ o,c1 (w9 gs E) o=e1 ->
   d8 (b2 d1) (d0 d1) e1 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Di hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f5 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f5,hl w0 hw0]
  have hN':(E.map (fun w=>f5 w g)).length=d4:=by simp [hN]
  have hnot_tail:(gs.filter h9).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h9).length =
     (if h9 g then 1 else 0)+(gs.filter h9).length:=by
    cases h:h9 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d7 d1 av (c1 (E.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [C1 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d7 d1 (insert z av) (c1 (E.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C1 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter h9).length=1+(gs.filter h9).length:=by
     have hng:h9 g=true:=by simp [h9,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter h9).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d7 d1 (insert z av) (c1 (E.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C1 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Cb (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d8 (b2 m) (d0 m) g nb k s ->
  d8 (b2 (e2 xs m)) (d0 (e2 xs m))
   (e2 xs g) nb k (s.image (e2 xs)):=by
 let f:=e2 xs
 have fi:Function.Injective f:=Cu xs
 have z0:f 0=0:=Cn xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nb s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hnb,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nb s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Ct xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Da xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cv xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def y1 (M:ℕ) (k:ℕ):Prop :=
 ¬ d8 (b2 M) (d0 M) (e1&&&M) true k (D7 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d8 (b2 M) (d0 M) (e1&&&M) true k (e5 M A)
theorem a2 {M k:ℕ} (h:H M F k):y1 M k:=h
theorem F2 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (x9 hb (Ea h))
theorem c5 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 F2 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a3 (am:ℕ) {M k:ℕ} (h:y1 M k):H M (B am) k :=
 F2 (H5 F am) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e5 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g1 (b2 M) (d0 M) (e1&&&M) true 0 zs S
theorem q5 {M K:ℕ} {A:List ℕ} (h:X M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Cs hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem g0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
 intro zs S hle hS hreq hpor
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S hle hS ?_ hpor
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact hreq r hr'
 . refine h1 zs S hle ?_ hreq hpor
   intro x hx
   have hxA:=hS hx
   simp only [e5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem G5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d5 M req l&&Y m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 unfold k7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,u7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j7 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=H2 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup :=
  hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  H9 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k4 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k5 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F9 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=I5 hwf_l (by omega)
 have hsub_bi:=g4 lanes.length (j6 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e5 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e5 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - T l)&&&guard=guard:=by
  rw [hguard]
  exact w1 (avM_fn:=fun M'=>e5 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t6 hpairs hwf_l htr_u
    rw [hl,q8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d4,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d4,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j7,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:Y m60 guard binit K l=true:=by
  unfold Y
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t6 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t5 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A5 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Y m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Cz (avM_fn:=fun M'=>e5 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - T l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (T l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !N M target ngoal m60 guard true K 0 (binit - T l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def w6:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::w6 ws (m/2) else w6 ws (m/2)
theorem B4 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Ce {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a6 M req I:=by
 induction hsub with
 | slnil=>simp [a6]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a6,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a6 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a6]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (V M target lanes A)).filter
   (fun l=>d5 M req l&&Y m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 have hchkA:=B0 (A:=A) hchk
 apply G5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold k7 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (V M target lanes A):=Ce hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (V M target lanes A)).filter
   (Y m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine q5 (e6 (req:=[]) hchk hL ?_)
 simpa [d5] using hRoots
theorem b5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if Y m60 guard binit K inpw then
        !N M target ngoal m60 guard true K 0 (Nat.sub binit (T inpw)) inpw
       else true)=true) :
  X M A K A:=by
 have hchkA:=B0 (A:=A) hchk
 apply G5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold k7 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k7 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Bz hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Bn {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g2 target (V M target lanes A)=true)
  (h2:(g9 M m60 guard (k+2) ⟨true,0,Nat.sub binit (T (V M target lanes A)),V M target lanes A⟩).all
   (fun s=>!N M target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  X M A (k+3) A:=by
 apply b5 hchk hL
 dsimp only
 split_ifs
 . exact Dn M target ngoal m60 guard k _ h1 h2
 . rfl
theorem Dp (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e2 xs M=M')
  (hT:e2 xs (e1&&&M)=e1&&&M')
  (hA:(e5 M A).image (e2 xs)=e5 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cb xs M (e1&&&M) true k (e5 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem U (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Dp xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bs]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Dc {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Y m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset) :
  X M A K req:=by
 unfold k7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,u7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j7 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=H2 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup:=hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>H9 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k4 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k5 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F9 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=I5 hwf_l (by omega)
 have hsub_bi:=g4 lanes.length (j6 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e5 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e5 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - T l)&&&guard=guard:=by
  rw [hguard]
  exact w1 (avM_fn:=fun M'=>e5 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t6 hpairs hwf_l htr_u
    rw [hl,q8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d4,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d4,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j7,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:Y m60 guard binit K l=true:=by
  unfold Y
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t6 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t5 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A5 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Y m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Bg:List (ℕ×ℕ):=[]
abbrev mD:List E:=V 2275 2146 Bg F
abbrev mN (k:ℕ) (s:J):Bool:=!N 2275 2146 129 0xff 0 s.nb k s.ls s.pz s.ws
abbrev b8:List J:=((a6 2275 [] mD).filter (Y 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev x7:List (ℕ×ℕ):=[(39738146816,4)]
abbrev mE:List E:=V 39738146853 5378146336 x7 (B 2015)
abbrev mO (k:ℕ) (s:J):Bool:=!N 39738146853 5378146336 34360000517 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j2:List J:=((a6 39738146853 [] mE).filter (Y 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Bh:List (ℕ×ℕ):=[]
abbrev mF:List E:=V 455 322 Bh F
abbrev mP (k:ℕ) (s:J):Bool:=!N 455 322 133 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev mX:List J:=((a6 455 [] mF).filter (Y 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(143395,4)]
abbrev mG:List E:=V 9318435 8392738 Bi (B 4027)
abbrev mQ (k:ℕ) (s:J):Bool:=!N 9318435 8392738 925697 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev mY:List J:=((a6 9318435 [] mG).filter (Y 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(1235,4)]
abbrev mH:List E:=V 79059 5186 Bj F
abbrev mR (k:ℕ) (s:J):Bool:=!N 79059 5186 73873 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev mZ:List J:=((a6 79059 [] mH).filter (Y 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(143395,4)]
abbrev dZ:List E:=V 145635 6242 Y4 F
abbrev gK (k:ℕ) (s:J):Bool:=!N 145635 6242 139393 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jH:List J:=((a6 145635 [] dZ).filter (Y 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(2860,4)]
abbrev eA:List E:=V 11537196 11536680 Y5 (B 4094)
abbrev gL (k:ℕ) (s:J):Bool:=!N 11537196 11536680 516 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev jI:List J:=((a6 11537196 [] eA).filter (Y 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(143395,4)]
abbrev eB:List E:=V 145635 6242 Y6 (B 4094)
abbrev gM (k:ℕ) (s:J):Bool:=!N 145635 6242 139393 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jJ:List J:=((a6 145635 [] eB).filter (Y 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(1235,4)]
abbrev eC:List E:=V 79059 5186 Y7 (B 4094)
abbrev gN (k:ℕ) (s:J):Bool:=!N 79059 5186 73873 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jK:List J:=((a6 79059 [] eC).filter (Y 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(151589,4)]
abbrev eD:List E:=V 153957 22880 Y8 F
abbrev gO (k:ℕ) (s:J):Bool:=!N 153957 22880 131077 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jL:List J:=((a6 153957 [] eD).filter (Y 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(158118,6),(145635,6),(153957,5),(28679,4),(455,4)]
abbrev eE:List E:=V 162279 22882 Y9 F
abbrev gP (k:ℕ) (s:J):Bool:=!N 162279 22882 139397 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev jM:List J:=((a6 162279 [] eE).filter (Y 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (T l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(9850917,8)]
abbrev Lg:List E:=V 10385895 9460066 S0 (B 2043)
abbrev Og (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qw:List J:=((a6 10385895 [] Lg).filter (fun l=>d5 10385895 [] l&&Y 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(9318435,8)]
abbrev Lh:List E:=V 10385895 9460066 S1 (B 4027)
abbrev Oh (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qx:List J:=((a6 10385895 [34905131040] Lh).filter (fun l=>d5 10385895 [34905131040] l&&Y 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(1863687,6),(158118,6),(9853248,6),(9850917,7),(9318435,7),(10117158,6),(162279,7),(145635,6)]
abbrev Li:List E:=V 10385895 9460066 S2 (B 4091)
abbrev Oi (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Qy:List J:=((a6 10385895 [1090785345,34905131040] Li).filter (fun l=>d5 10385895 [1090785345,34905131040] l&&Y 0x7fffffffffffffff 142971416741920 156306250545379 9 l)).map (fun l=>⟨true,0,Nat.sub 156306250545379 (T l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(3408717,6),(10750569,5)]
abbrev eF:List E:=V 11799405 11536744 Z0 F
abbrev gQ (k:ℕ) (s:J):Bool:=!N 11799405 11536744 262661 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev jN:List J:=((a6 11799405 [] eF).filter (Y 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(44023414825,4)]
abbrev eG:List E:=V 44023417449 9663678568 Z1 F
abbrev gR (k:ℕ) (s:J):Bool:=!N 44023417449 9663678568 34359738881 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jO:List J:=((a6 44023417449 [] eG).filter (Y 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(3250,4)]
abbrev eH:List E:=V 208050 3106 Z2 F
abbrev gS (k:ℕ) (s:J):Bool:=!N 208050 3106 204944 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jP:List J:=((a6 208050 [] eH).filter (Y 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(14913024,5)]
abbrev eI:List E:=V 15978240 11554048 Z3 F
abbrev gT (k:ℕ) (s:J):Bool:=!N 15978240 11554048 4424192 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev jQ:List J:=((a6 15978240 [] eI).filter (Y 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(49404182574,7),(12061614,7),(40812150822,6),(15032386446,6),(47244643116,6),(45108169386,6),(45108169344,5),(40802191782,6),(3670926,6)]
abbrev eJ:List E:=V 49404185518 12896438570 Z4 F
abbrev gU (k:ℕ) (s:J):Bool:=!N 49404185518 12896438570 36507746948 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev jR:List J:=((a6 49404185518 [] eJ).filter (Y 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l=>⟨true,0,Nat.sub 9722125057927265 (T l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(44034165312,6),(37590141120,5),(11814044352,5),(45108169344,5)]
abbrev eK:List E:=V 46182173376 9674164288 Z5 F
abbrev gV (k:ℕ) (s:J):Bool:=!N 46182173376 9674164288 36508009088 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev jS:List J:=((a6 46182173376 [] eK).filter (Y 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨true,0,Nat.sub 8788064 (T l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(46182173376,7),(64440241920,7)]
abbrev eL:List E:=V 67662254016 13970181440 Z6 F
abbrev gW (k:ℕ) (s:J):Bool:=!N 67662254016 13970181440 53692072576 0xffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev jT:List J:=((a6 67662254016 [] eL).filter (Y 0xffffffffffffffffffff 2080 2145 8)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(3727374,7)]
abbrev eM:List E:=V 7987230 3162122 Z7 (B 4094)
abbrev gX (k:ℕ) (s:J):Bool:=!N 7987230 3162122 4825108 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev jU:List J:=((a6 7987230 [] eM).filter (Y 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(7720989,8),(2928651,7)]
abbrev eN:List E:=V 8253471 3166218 Z8 (B 4091)
abbrev gY (k:ℕ) (s:J):Bool:=!N 8253471 3166218 5087253 0x3fffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev jV:List J:=((a6 8253471 [] eN).filter (Y 0x3fffffffffffff 2080 2144 8)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(2470,4)]
abbrev eO:List E:=V 9963942 9439522 Z9 (B 4094)
abbrev gZ (k:ℕ) (s:J):Bool:=!N 9963942 9439522 524420 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jW:List J:=((a6 9963942 [] eO).filter (Y 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(3670926,7),(9963942,6),(11537196,6)]
abbrev eP:List E:=V 12061614 11536682 Aa (B 4094)
abbrev hB (k:ℕ) (s:J):Bool:=!N 12061614 11536682 524932 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev jX:List J:=((a6 12061614 [] eP).filter (Y 0xffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (T l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(3670926,6),(2884299,6),(1835463,6),(3408717,6)]
abbrev eQ:List E:=V 3933135 3146058 Ab F
abbrev hC (k:ℕ) (s:J):Bool:=!N 3933135 3146058 787077 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev jY:List J:=((a6 3933135 [] eQ).filter (Y 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (T l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(2275,4)]
abbrev eR:List E:=V 9177315 8390754 Ac (B 4094)
abbrev hE (k:ℕ) (s:J):Bool:=!N 9177315 8390754 786561 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jZ:List J:=((a6 9177315 [] eR).filter (Y 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(1835463,7),(9963942,6),(9177315,6)]
abbrev eS:List E:=V 10226151 9439586 Ad (B 4094)
abbrev hG (k:ℕ) (s:J):Bool:=!N 10226151 9439586 786565 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev kA:List J:=((a6 10226151 [] eS).filter (Y 0x7ffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (T l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(42960161280,4)]
abbrev eT:List E:=V 45108169344 8600422400 Ae (B 3943)
abbrev hH (k:ℕ) (s:J):Bool:=!N 45108169344 8600422400 36507746944 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev kB:List J:=((a6 45108169344 [] eT).filter (Y 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(45108169344,6)]
abbrev eU:List E:=V 62292233856 8600423424 Af (B 3943)
abbrev hI (k:ℕ) (s:J):Bool:=!N 62292233856 8600423424 53691810432 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kC:List J:=((a6 62292233856 [] eU).filter (Y 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(7987230,8),(7720989,8)]
abbrev Y3:List E:=V 8253471 3166218 Ag (B 3047)
abbrev v2 (k:ℕ) (s:J):Bool:=!N 8253471 3166218 5087253 0x3fffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Aq:List J:=((a6 8253471 [] Y3).filter (Y 0x3fffffffffffff 2080 2145 9)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev x3:List J:=[63].map (fun m=>let l:=w6 Y3 m;⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev z5:List J:=x3.flatMap (g9 8253471 0x3fffffffffffff 2080 8)
abbrev Ah:List (ℕ×ℕ):=[(2884299,7),(1835463,6),(3408717,6)]
abbrev eV:List E:=V 3933135 3146058 Ah (B 4007)
abbrev hJ (k:ℕ) (s:J):Bool:=!N 3933135 3146058 787077 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev kD:List J:=((a6 3933135 [] eV).filter (Y 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (T l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(10383399,9)]
abbrev eW:List E:=V 10385895 9460066 Ai (B 4007)
abbrev hO (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kE:List J:=((a6 10385895 [] eW).filter (Y 0x7fffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(3408704,4)]
abbrev eX:List E:=V 3408717 3146056 Aj (B 3815)
abbrev hQ (k:ℕ) (s:J):Bool:=!N 3408717 3146056 262661 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev kF:List J:=((a6 3408717 [] eX).filter (Y 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(3670926,7),(3408717,7),(1835463,6)]
abbrev eY:List E:=V 3933135 3146058 Ak (B 3815)
abbrev hU (k:ℕ) (s:J):Bool:=!N 3933135 3146058 787077 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev kG:List J:=((a6 3933135 [] eY).filter (Y 0xfffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(10383399,9)]
abbrev eZ:List E:=V 10385895 9460066 Al (B 3815)
abbrev hV (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kH:List J:=((a6 10385895 [] eZ).filter (Y 0x7fffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(10383399,9)]
abbrev fA:List E:=V 10385895 9460066 Am (B 3943)
abbrev hW (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kI:List J:=((a6 10385895 [] fA).filter (Y 0x7fffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev An:List (ℕ×ℕ):=[(1835463,6)]
abbrev fB:List E:=V 10226151 9439586 An F
abbrev hX (k:ℕ) (s:J):Bool:=!N 10226151 9439586 786565 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kJ:List J:=((a6 10226151 [] fB).filter (Y 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(3461133,6),(7454748,5)]
abbrev fC:List E:=V 7720989 3166216 Ao F
abbrev hY (k:ℕ) (s:J):Bool:=!N 7720989 3166216 4554773 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev kK:List J:=((a6 7720989 [] fC).filter (Y 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(9320640,5)]
abbrev fD:List E:=V 13581504 8395840 Ap F
abbrev hZ (k:ℕ) (s:J):Bool:=!N 13581504 8395840 5185664 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kL:List J:=((a6 13581504 [] fD).filter (Y 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(14159286,7),(14377014,7),(10117158,6),(5768598,6),(13315250,6),(13844532,5)]
abbrev Tt:List E:=V 14380470 9456930 S8 (B 4071)
abbrev Wf (k:ℕ) (s:J):Bool:=!N 14380470 9456930 4923540 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Yt:List J:=((a6 14380470 [] Tt).filter (Y 0xffffffffffffffff 34905131040 38160443489 8)).map (fun l=>⟨true,0,Nat.sub 38160443489 (T l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(14643255,10)]
abbrev Fg:List E:=V 14646775 9461090 J6 (B 3047)
abbrev Fy (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hk:List J:=((a6 14646775 [] Fg).filter (fun l=>d5 14646775 [] l&&Y 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(10385895,10)]
abbrev Fh:List E:=V 14646775 9461090 J7 (B 4007)
abbrev Fz (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hl:List J:=((a6 14646775 [17452565520] Fh).filter (fun l=>d5 14646775 [17452565520] l&&Y 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(10383399,9)]
abbrev Fi:List E:=V 14646775 9461090 J8 (B 2023)
abbrev Ga (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hm:List J:=((a6 14646775 [1090785345,17452565520] Fi).filter (fun l=>d5 14646775 [1090785345,17452565520] l&&Y 0xfffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev J9:List (ℕ×ℕ):=[(10385895,10)]
abbrev Fj:List E:=V 14646775 9461090 J9 (B 3815)
abbrev Gb (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hn:List J:=((a6 14646775 [34905131040,1090785345,17452565520] Fj).filter (fun l=>d5 14646775 [34905131040,1090785345,17452565520] l&&Y 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev K0:List (ℕ×ℕ):=[(10385895,10)]
abbrev Fk:List E:=V 14646775 9461090 K0 (B 3943)
abbrev Gc (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ho:List J:=((a6 14646775 [4363141380,34905131040,1090785345,17452565520] Fk).filter (fun l=>d5 14646775 [4363141380,34905131040,1090785345,17452565520] l&&Y 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(14380470,9),(10383399,8),(9853248,6),(1863687,6),(9850917,6),(9318435,6),(1835463,6),(10226151,7)]
abbrev Fl:List E:=V 14646775 9461090 K1 (B 4071)
abbrev Gd (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Hp:List J:=((a6 14646775 [2181570690,4363141380,34905131040,1090785345,17452565520] Fl).filter (fun l=>d5 14646775 [2181570690,4363141380,34905131040,1090785345,17452565520] l&&Y 0xfffffffffffffffffffffffff 142971416741920 156444797323425 10 l)).map (fun l=>⟨true,0,Nat.sub 156444797323425 (T l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(3933135,8),(11799405,7),(11274987,7),(10226151,7),(12061614,7)]
abbrev Tu:List E:=V 12323823 11536746 S9 F
abbrev Wg (k:ℕ) (s:J):Bool:=!N 12323823 11536746 787077 0x3fffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yu:List J:=((a6 12323823 [] Tu).filter (Y 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (T l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(79059,6),(104025,6),(45067,4),(1690,4),(715,4)]
abbrev Tv:List E:=V 112347 5194 T0 F
abbrev Wh (k:ℕ) (s:J):Bool:=!N 112347 5194 107153 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yv:List J:=((a6 112347 [] Tv).filter (Y 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (T l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(7866270,8),(124830,7),(7987230,7),(91542,6),(116508,6),(3727374,6)]
abbrev Tw:List E:=V 7989150 3163402 T1 F
abbrev Wi (k:ℕ) (s:J):Bool:=!N 7989150 3163402 4825748 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Yw:List J:=((a6 7989150 [] Tw).filter (Y 0x7fffffffffffffff 34905131040 37086697568 8)).map (fun l=>⟨true,0,Nat.sub 37086697568 (T l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(44034330624,7),(10918464,7),(44034165312,6)]
abbrev Tx:List E:=V 44034333248 9674168384 T2 (B 4087)
abbrev Wj (k:ℕ) (s:J):Bool:=!N 44034333248 9674168384 34360164864 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yx:List J:=((a6 44034333248 [] Tx).filter (Y 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(10383399,8),(9853285,7),(162279,7),(10226151,7),(1835463,6),(145635,6),(158118,6)]
abbrev Ty:List E:=V 10385895 9460066 T3 F
abbrev Wk (k:ℕ) (s:J):Bool:=!N 10385895 9460066 925829 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Yy:List J:=((a6 10385895 [] Ty).filter (Y 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (T l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(9853285,7),(14110773,7),(13847860,6)]
abbrev Tz:List E:=V 14114165 9461088 T4 F
abbrev Wl (k:ℕ) (s:J):Bool:=!N 14114165 9461088 4653077 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yz:List J:=((a6 14114165 [] Tz).filter (Y 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨true,0,Nat.sub 137248 (T l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(10385895,9),(14114165,8),(13581504,6),(14377014,7),(79059,6),(91542,6),(5768598,6)]
abbrev Ua:List E:=V 14646775 9461090 T5 F
abbrev Wm (k:ℕ) (s:J):Bool:=!N 14646775 9461090 5185685 0xfffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Za:List J:=((a6 14646775 [] Ua).filter (Y 0xfffffffffffffffffffffffff 2233928386592 2443358910560 9)).map (fun l=>⟨true,0,Nat.sub 2443358910560 (T l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(46182170667,7),(11274987,7),(46182173376,7),(44034165312,6),(37580966115,6),(11811160779,6),(2884299,6),(44023417449,6),(37590138915,6),(45108169344,5)]
abbrev Ub:List E:=V 46182173419 9674164330 T6 F
abbrev Wn (k:ℕ) (s:J):Bool:=!N 46182173419 9674164330 36508009089 0x7fffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Zb:List J:=((a6 46182173419 [] Ub).filter (Y 0x7fffffffffffffff 585610922974906400 640226004170315873 8)).map (fun l=>⟨true,0,Nat.sub 640226004170315873 (T l),l⟩)
abbrev K2:List (ℕ×ℕ):=[(41886157287,10),(64440241980,9),(67662254016,9),(59070218295,9),(48330178605,8),(28991031003,8),(46182170667,8)]
abbrev Fm:List E:=V 67662254079 13970181482 K2 (B 4063)
abbrev Ge (k:ℕ) (s:J):Bool:=!N 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Hq:List J:=((a6 67662254079 [] Fm).filter (fun l=>d5 67662254079 [] l&&Y 0x7fffffffffffffffffffffffffffffffffff 2233928386592 2443358906529 11 l)).map (fun l=>⟨true,0,Nat.sub 2443358906529 (T l),l⟩)
abbrev K3:List (ℕ×ℕ):=[(59070221815,11),(64440241980,9),(67662254016,9),(3933135,8),(50478186543,9),(28998108891,9)]
abbrev Fn:List E:=V 67662254079 13970181482 K3 (B 4087)
abbrev Gf (k:ℕ) (s:J):Bool:=!N 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Hr:List J:=((a6 67662254079 [67645734912] Fn).filter (fun l=>d5 67662254079 [67645734912] l&&Y 0x7fffffffffffffffffffffffffffffffffff 34905131040 37086963872 11 l)).map (fun l=>⟨true,0,Nat.sub 37086963872 (T l),l⟩)
abbrev K4:List (ℕ×ℕ):=[(46170901227,9)]
abbrev Fo:List E:=V 67662254079 13970181482 K4 (B 4031)
abbrev Gg (k:ℕ) (s:J):Bool:=!N 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hs:List J:=((a6 67662254079 [16515072,67645734912] Fo).filter (fun l=>d5 67662254079 [16515072,67645734912] l&&Y 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K5:List (ℕ×ℕ):=[(32212256670,8),(12323823,9),(64440241980,9),(59070221815,10),(50478186543,9),(67662254016,9),(7866270,8),(28991031003,8),(46182173419,9),(41886154791,8)]
abbrev J5:List E:=V 67662254079 13970181482 K5 F
abbrev q9 (k:ℕ) (s:J):Bool:=!N 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev M2:List J:=((a6 67662254079 [1090785345,16515072,67645734912] J5).filter (fun l=>d5 67662254079 [1090785345,16515072,67645734912] l&&Y 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 640230470936045731 11 l)).map (fun l=>⟨true,0,Nat.sub 640230470936045731 (T l),l⟩)
abbrev r3:List J:=[990,958,894,766,510,1022,989,957,893,765,509,1021,991,959,895,767,511,1023].map (fun m=>let l:=w6 J5 m;⟨true,0,Nat.sub 640230470936045731 (T l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(44722028544,5),(153354816,4)]
abbrev Uc:List E:=V 44722031168 10345252928 T7 (B 3559)
abbrev Wo (k:ℕ) (s:J):Bool:=!N 44722031168 10345252928 34376778240 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zc:List J:=((a6 44722031168 [] Uc).filter (Y 0xffffffff 2080 2274 7)).map (fun l=>⟨true,0,Nat.sub 2274 (T l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(44722031168,8),(60144225792,7),(52626197568,6)]
abbrev S7:List E:=V 62174531136 10345253952 T8 (B 2023)
abbrev u9 (k:ℕ) (s:J):Bool:=!N 62174531136 10345253952 51829277184 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev W0:List J:=((a6 62174531136 [] S7).filter (Y 0x7fffffffffffffff 133152 145569 9)).map (fun l=>⟨true,0,Nat.sub 145569 (T l),l⟩)
abbrev x1:List J:=[31].map (fun m=>let l:=w6 S7 m;⟨true,0,Nat.sub 145569 (T l),l⟩)
abbrev z3:List J:=x1.flatMap (g9 62174531136 0x7fffffffffffffff 133152 8)
abbrev T9:List (ℕ×ℕ):=[(44034333248,9),(61218459648,8),(6657600,7),(26850100800,6),(60144225792,6)]
abbrev Ud:List E:=V 61218463296 9674169408 T9 (B 4071)
abbrev Wp (k:ℕ) (s:J):Bool:=!N 61218463296 9674169408 51544293888 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Zd:List J:=((a6 61218463296 [] Ud).filter (Y 0xffffffffffffffff 545392672 596519008 9)).map (fun l=>⟨true,0,Nat.sub 596519008 (T l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(44034333248,9),(11451072,8),(46182346752,8),(46182173376,7)]
abbrev Ue:List E:=V 46182349504 9674168384 U0 (B 4071)
abbrev Wq (k:ℕ) (s:J):Bool:=!N 46182349504 9674168384 36508181120 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ze:List J:=((a6 46182349504 [] Ue).filter (Y 0x7fffffffffffffff 8521760 9050208 9)).map (fun l=>⟨true,0,Nat.sub 9050208 (T l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(61218463296,10),(46182349504,10)]
abbrev Uf:List E:=V 63366479552 9674169408 U1 (B 4071)
abbrev Wr (k:ℕ) (s:J):Bool:=!N 63366479552 9674169408 53692310144 0xffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zf:List J:=((a6 63366479552 [] Uf).filter (Y 0xffffffffffffffffffffffff 2080 2080 10)).map (fun l=>⟨true,0,Nat.sub 2080 (T l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(63366479552,11)]
abbrev Ug:List E:=V 64356335296 10345258048 U2 (B 4071)
abbrev Ws (k:ℕ) (s:J):Bool:=!N 64356335296 10345258048 54011077248 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zg:List J:=((a6 64356335296 [] Ug).filter (Y 0x3fffffffffffffffffffffffffffffffffffff 32 31 10)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(44023582761,6),(170601,6)]
abbrev Uh:List E:=V 44023585385 9663682664 U3 (B 4091)
abbrev Wt (k:ℕ) (s:J):Bool:=!N 44023585385 9663682664 34359902721 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zh:List J:=((a6 44023585385 [] Uh).filter (Y 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(65431146300,9),(62159588928,8),(57797509173,8),(27262977600,6),(469763868,6),(61069069824,6)]
abbrev Ui:List E:=V 66521665405 14696844648 U4 (B 3047)
abbrev Wu (k:ℕ) (s:J):Bool:=!N 66521665405 14696844648 51824820757 0xffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Zi:List J:=((a6 66521665405 [] Ui).filter (Y 0xffffffffffffffffffffffff 34905131040 39268264097 10)).map (fun l=>⟨true,0,Nat.sub 39268264097 (T l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(66521665405,11)]
abbrev Uj:List E:=V 66537656189 14708378984 U5 (B 3047)
abbrev Wv (k:ℕ) (s:J):Bool:=!N 66537656189 14708378984 51829277205 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zj:List J:=((a6 66537656189 [] Uj).filter (Y 0x3fffffffffffffffffffffffffffffffffffff 32 31 10)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(8253471,10)]
abbrev Uk:List E:=V 33294250015 13961809930 U6 (B 3047)
abbrev Ww (k:ℕ) (s:J):Bool:=!N 33294250015 13961809930 19332440085 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zk:List J:=((a6 33294250015 [] Uk).filter (Y 0x7ffffffffffffffffffffffff 32 32 10)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(33806217247,11)]
abbrev Ul:List E:=V 33814343711 14163136522 U7 (B 3047)
abbrev Wx (k:ℕ) (s:J):Bool:=!N 33814343711 14163136522 19651207189 0x3ffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zl:List J:=((a6 33814343711 [] Ul).filter (Y 0x3ffffffffffffffffffffffffffffffffffffff 32 31 10)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(1863687,7)]
abbrev Um:List E:=V 6123543 1069058 U8 (B 4094)
abbrev Wy (k:ℕ) (s:J):Bool:=!N 6123543 1069058 5054485 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zm:List J:=((a6 6123543 [] Um).filter (Y 0xffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(6923930,7),(7188507,7),(6657600,6),(104025,6),(79059,6)]
abbrev Un:List E:=V 7190235 2102346 U9 (B 3067)
abbrev Wz (k:ℕ) (s:J):Bool:=!N 7190235 2102346 5087889 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Zn:List J:=((a6 7190235 [] Un).filter (Y 0xfffffffffffffff 545392672 596523170 9)).map (fun l=>⟨true,0,Nat.sub 596523170 (T l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(11537196,6),(11714604,6)]
abbrev Uo:List E:=V 11717420 11553064 V0 (B 3815)
abbrev Xa (k:ℕ) (s:J):Bool:=!N 11717420 11553064 164356 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zo:List J:=((a6 11717420 [] Uo).filter (Y 0xffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev K6:List (ℕ×ℕ):=[(10918464,7),(9850917,7),(11717420,7),(11799405,7),(9853248,6)]
abbrev Fp:List E:=V 11983725 11557224 K6 (B 2023)
abbrev Gh (k:ℕ) (s:J):Bool:=!N 11983725 11557224 426501 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ht:List J:=((a6 11983725 [] Fp).filter (fun l=>d5 11983725 [] l&&Y 0xfffffffffffffff 545392672 596256930 9 l)).map (fun l=>⟨true,0,Nat.sub 596256930 (T l),l⟩)
abbrev K7:List (ℕ×ℕ):=[(3461133,7),(3408717,7),(11983680,8),(11717420,8),(9850917,7)]
abbrev Fq:List E:=V 11983725 11557224 K7 (B 3815)
abbrev Gi (k:ℕ) (s:J):Bool:=!N 11983725 11557224 426501 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hu:List J:=((a6 11983725 [34905131040] Fq).filter (fun l=>d5 11983725 [34905131040] l&&Y 0xfffffffffffffff 545392672 579213474 9 l)).map (fun l=>⟨true,0,Nat.sub 579213474 (T l),l⟩)
abbrev K8:List (ℕ×ℕ):=[(10918464,8)]
abbrev Fr:List E:=V 11983725 11557224 K8 (B 4007)
abbrev Gj (k:ℕ) (s:J):Bool:=!N 11983725 11557224 426501 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hv:List J:=((a6 11983725 [4363141380,34905131040] Fr).filter (fun l=>d5 11983725 [4363141380,34905131040] l&&Y 0xfffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev K9:List (ℕ×ℕ):=[(10918464,7),(11717420,7),(3461133,6),(3408717,6),(11983680,8),(3461952,6),(11980845,7),(11799405,7),(9853248,6),(9850917,6)]
abbrev Fs:List E:=V 11983725 11557224 K9 (B 4071)
abbrev Gk (k:ℕ) (s:J):Bool:=!N 11983725 11557224 426501 0xfffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Hw:List J:=((a6 11983725 [1090785345,4363141380,34905131040] Fs).filter (fun l=>d5 11983725 [1090785345,4363141380,34905131040] l&&Y 0xfffffffffffffff 585610922974906400 640507480204261538 9 l)).map (fun l=>⟨true,0,Nat.sub 640507480204261538 (T l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(153354816,4),(408946176,4),(153391104,4)]
abbrev Up:List E:=V 426088000 136320064 V1 (B 3559)
abbrev Xb (k:ℕ) (s:J):Bool:=!N 426088000 136320064 289767936 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zp:List J:=((a6 426088000 [] Up).filter (Y 0x7ffffffff 133152 145635 7)).map (fun l=>⟨true,0,Nat.sub 145635 (T l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(7456512,6),(3461952,6)]
abbrev Uq:List E:=V 7722816 3167552 V2 (B 3815)
abbrev Xc (k:ℕ) (s:J):Bool:=!N 7722816 3167552 4555264 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zq:List J:=((a6 7722816 [] Uq).filter (Y 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (T l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(3993615,9)]
abbrev Ur:List E:=V 8253471 3166218 V3 (B 3815)
abbrev Xd (k:ℕ) (s:J):Bool:=!N 8253471 3166218 5087253 0x3fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zr:List J:=((a6 8253471 [] Ur).filter (Y 0x3fffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(45108169344,6)]
abbrev Us:List E:=V 46182173376 9674164288 V4 (B 3943)
abbrev Xe (k:ℕ) (s:J):Bool:=!N 46182173376 9674164288 36508009088 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zs:List J:=((a6 46182173376 [] Us).filter (Y 0xfffffffff 32 34 8)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(153391104,4),(153354816,4),(562434048,4)]
abbrev Ut:List E:=V 698784320 681580608 V5 (B 4007)
abbrev Xf (k:ℕ) (s:J):Bool:=!N 698784320 681580608 17203712 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zt:List J:=((a6 698784320 [] Ut).filter (Y 0x7ffffffff 133152 145635 7)).map (fun l=>⟨true,0,Nat.sub 145635 (T l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(3993615,8),(7987230,7),(7720989,7)]
abbrev Uu:List E:=V 8253471 3166218 V6 (B 4071)
abbrev Xg (k:ℕ) (s:J):Bool:=!N 8253471 3166218 5087253 0x3fffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zu:List J:=((a6 8253471 [] Uu).filter (Y 0x3fffffffffffff 133152 137312 8)).map (fun l=>⟨true,0,Nat.sub 137312 (T l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(2928651,7),(6657600,6),(104025,6),(79059,6)]
abbrev Uv:List E:=V 7190235 2102346 V7 (B 4091)
abbrev Xh (k:ℕ) (s:J):Bool:=!N 7190235 2102346 5087889 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zv:List J:=((a6 7190235 [] Uv).filter (Y 0xfffffffffffffff 8521760 9054369 8)).map (fun l=>⟨true,0,Nat.sub 9054369 (T l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(5768598,6),(79059,6),(1835463,6),(91542,6)]
abbrev Uw:List E:=V 6125015 1070402 V8 F
abbrev Xi (k:ℕ) (s:J):Bool:=!N 6125015 1070402 5054613 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zw:List J:=((a6 6125015 [] Uw).filter (Y 0x7fffffffffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (T l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(8253471,9),(7190235,9),(7722816,8),(6125015,8),(3933135,8),(7866270,8),(7079643,7),(7720989,7),(7456512,6),(3408717,6),(1835463,6)]
abbrev Ux:List E:=V 8255455 3167562 V9 (B 4071)
abbrev Xj (k:ℕ) (s:J):Bool:=!N 8255455 3167562 5087893 0x7ffffffffffffffffffffffff 37479099070394009632 s.nb k s.ls s.pz s.ws
abbrev Zx:List J:=((a6 8255455 [] Ux).filter (Y 0x7ffffffffffffffffffffffff 37479099070394009632 42163981985245702241 10)).map (fun l=>⟨true,0,Nat.sub 42163981985245702241 (T l),l⟩)
abbrev L3:List (ℕ×ℕ):=[(7866270,9)]
abbrev Ft:List E:=V 66588250046 12896439594 L3 (B 3559)
abbrev Gl (k:ℕ) (s:J):Bool:=!N 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hx:List J:=((a6 66588250046 [] Ft).filter (fun l=>d5 66588250046 [] l&&Y 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(16256958,9),(40812150822,7),(60144225792,7),(15732540,7),(12061614,7)]
abbrev Fu:List E:=V 66588250046 12896439594 L5 (B 2023)
abbrev Gm (k:ℕ) (s:J):Bool:=!N 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hy:List J:=((a6 66588250046 [8726282760] Fu).filter (fun l=>d5 66588250046 [8726282760] l&&Y 0x7ffffffffffffffffffffffff 545392672 596523233 10 l)).map (fun l=>⟨true,0,Nat.sub 596523233 (T l),l⟩)
abbrev L7:List (ℕ×ℕ):=[(57996217782,9),(7866270,8),(64440241980,9),(49404185518,9),(62292233914,9),(57996214326,7),(16256958,9),(5768598,6),(7341852,6),(3670926,6),(40812150822,6),(62292233856,7),(64440241920,7)]
abbrev Fv:List E:=V 66588250046 12896439594 L7 (B 4071)
abbrev Gn (k:ℕ) (s:J):Bool:=!N 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 153514389792333863454752 s.nb k s.ls s.pz s.ws
abbrev Hz:List J:=((a6 66588250046 [34905131040,8726282760] Fv).filter (fun l=>d5 66588250046 [34905131040,8726282760] l&&Y 0x7ffffffffffffffffffffffff 153514389792333863454752 167907535057003829663905 10 l)).map (fun l=>⟨true,0,Nat.sub 167907535057003829663905 (T l),l⟩)
abbrev M4:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jd:List E:=V 68719476735 14708399466 M4 (B 2015)
abbrev M5:List (ℕ×ℕ):=[(62174531136,10)]
abbrev Je:List E:=V 68719476735 14708399466 M5 (B 2023)
abbrev M6:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jf:List E:=V 68719476735 14708399466 M6 (B 2031)
abbrev M7:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jg:List E:=V 68719476735 14708399466 M7 (B 2039)
abbrev M8:List (ℕ×ℕ):=[(10385895,10)]
abbrev Jh:List E:=V 68719476735 14708399466 M8 (B 2043)
abbrev M9:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ji:List E:=V 68719476735 14708399466 M9 (B 2045)
abbrev N0:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jj:List E:=V 68719476735 14708399466 N0 (B 2046)
abbrev N1:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jk:List E:=V 68719476735 14708399466 N1 (B 2047)
abbrev N2:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jl:List E:=V 68719476735 14708399466 N2 (B 3039)
abbrev N3:List (ℕ×ℕ):=[(64356335296,11),(66537656189,11),(33814343711,11),(503318430,9),(14646775,11)]
abbrev Jm:List E:=V 68719476735 14708399466 N3 (B 3047)
abbrev N4:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jn:List E:=V 68719476735 14708399466 N4 (B 3055)
abbrev N5:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jo:List E:=V 68719476735 14708399466 N5 (B 3063)
abbrev N6:List (ℕ×ℕ):=[(7190235,10)]
abbrev Jp:List E:=V 68719476735 14708399466 N6 (B 3067)
abbrev N7:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jq:List E:=V 68719476735 14708399466 N7 (B 3069)
abbrev N8:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jr:List E:=V 68719476735 14708399466 N8 (B 3070)
abbrev N9:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Js:List E:=V 68719476735 14708399466 N9 (B 3071)
abbrev O0:List (ℕ×ℕ):=[(61203287673,9)]
abbrev Jt:List E:=V 68719476735 14708399466 O0 (B 3551)
abbrev O1:List (ℕ×ℕ):=[(7866270,9),(48330362925,10),(426088000,8),(44722031168,8)]
abbrev Ju:List E:=V 68719476735 14708399466 O1 (B 3559)
abbrev O2:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Jv:List E:=V 68719476735 14708399466 O2 (B 3567)
abbrev O3:List (ℕ×ℕ):=[(44034333248,9)]
abbrev Jw:List E:=V 68719476735 14708399466 O3 (B 3575)
abbrev O4:List (ℕ×ℕ):=[(419534400,7),(116508,7),(218157069,7),(104025,7)]
abbrev Jx:List E:=V 68719476735 14708399466 O4 (B 3579)
abbrev O5:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Jy:List E:=V 68719476735 14708399466 O5 (B 3581)
abbrev O6:List (ℕ×ℕ):=[(61203287673,9)]
abbrev Jz:List E:=V 68719476735 14708399466 O6 (B 3582)
abbrev O7:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ka:List E:=V 68719476735 14708399466 O7 (B 3583)
abbrev O8:List (ℕ×ℕ):=[(41886157287,10)]
abbrev Kb:List E:=V 68719476735 14708399466 O8 (B 3807)
abbrev O9:List (ℕ×ℕ):=[(11983725,10),(503318430,9),(7722816,9),(8253471,10),(922972215,10)]
abbrev Kc:List E:=V 68719476735 14708399466 O9 (B 3815)
abbrev P0:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kd:List E:=V 68719476735 14708399466 P0 (B 3823)
abbrev P1:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Ke:List E:=V 68719476735 14708399466 P1 (B 3831)
abbrev P2:List (ℕ×ℕ):=[(10385895,10)]
abbrev Kf:List E:=V 68719476735 14708399466 P2 (B 3835)
abbrev P3:List (ℕ×ℕ):=[(49392126894,9)]
abbrev Kg:List E:=V 68719476735 14708399466 P3 (B 3837)
abbrev P4:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kh:List E:=V 68719476735 14708399466 P4 (B 3838)
abbrev P5:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ki:List E:=V 68719476735 14708399466 P5 (B 3839)
abbrev P6:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Kj:List E:=V 68719476735 14708399466 P6 (B 3935)
abbrev P7:List (ℕ×ℕ):=[(654471207,9),(7866270,9),(46182173376,9)]
abbrev Kk:List E:=V 68719476735 14708399466 P7 (B 3943)
abbrev P8:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kl:List E:=V 68719476735 14708399466 P8 (B 3951)
abbrev P9:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Km:List E:=V 68719476735 14708399466 P9 (B 3959)
abbrev Q0:List (ℕ×ℕ):=[(10385895,10)]
abbrev Kn:List E:=V 68719476735 14708399466 Q0 (B 3963)
abbrev Q1:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ko:List E:=V 68719476735 14708399466 Q1 (B 3965)
abbrev Q2:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kp:List E:=V 68719476735 14708399466 Q2 (B 3966)
abbrev Q3:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Kq:List E:=V 68719476735 14708399466 Q3 (B 3967)
abbrev Q4:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Kr:List E:=V 68719476735 14708399466 Q4 (B 3999)
abbrev Q5:List (ℕ×ℕ):=[(698784320,8),(44722196480,8),(3933135,9),(654471207,9),(3993615,9)]
abbrev Ks:List E:=V 68719476735 14708399466 Q5 (B 4007)
abbrev Q6:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kt:List E:=V 68719476735 14708399466 Q6 (B 4015)
abbrev Q7:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Ku:List E:=V 68719476735 14708399466 Q7 (B 4023)
abbrev Q8:List (ℕ×ℕ):=[(10385895,10)]
abbrev Kv:List E:=V 68719476735 14708399466 Q8 (B 4027)
abbrev Q9:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Kw:List E:=V 68719476735 14708399466 Q9 (B 4029)
abbrev R0:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kx:List E:=V 68719476735 14708399466 R0 (B 4030)
abbrev R1:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ky:List E:=V 68719476735 14708399466 R1 (B 4031)
abbrev R2:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Kz:List E:=V 68719476735 14708399466 R2 (B 4063)
abbrev R3:List (ℕ×ℕ):=[(44711451200,9),(8255455,11),(67612184510,11),(14646775,11),(48330362925,10),(755161965,10)]
abbrev C5:List E:=V 68719476735 14708399466 R3 (B 4071)
abbrev k0:List J:=g9 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 12 ⟨true,0,Nat.sub 38177220772 (T C5),C5⟩
abbrev R4:List (ℕ×ℕ):=[(68702703615,12)]
abbrev La:List E:=V 68719476735 14708399466 R4 (B 4079)
abbrev R5:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Lb:List E:=V 68719476735 14708399466 R5 (B 4087)
abbrev R6:List (ℕ×ℕ):=[(10385895,10)]
abbrev Lc:List E:=V 68719476735 14708399466 R6 (B 4091)
abbrev R7:List (ℕ×ℕ):=[(68702703615,12)]
abbrev Ld:List E:=V 68719476735 14708399466 R7 (B 4093)
abbrev R8:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Le:List E:=V 68719476735 14708399466 R8 (B 4094)
abbrev R9:List (ℕ×ℕ):=[(67662254079,12)]
abbrev Lf:List E:=V 68719476735 14708399466 R9 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mI:Z 2275 2146 129 0xff 0 0 3 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mJ:Z 39738146853 5378146336 34360000517 0xfffff 32 35 7 x7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mK:Z 455 322 133 0x1ff 0 0 3 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mL:Z 9318435 8392738 925697 0xfffff 32 35 7 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mM:Z 79059 5186 73873 0xfffff 32 33 5 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:Z 145635 6242 139393 0xfffff 32 33 5 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:Z 11537196 11536680 516 0x3fff 32 33 5 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:Z 145635 6242 139393 0xfffff 32 34 6 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:Z 79059 5186 73873 0xfffff 32 34 6 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:Z 153957 22880 131077 0x3ffff 32 32 4 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:Z 162279 22882 139397 0x7ffffffff 545392672 579475488 6 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:Z 10385895 9460066 925829 0x7fffffffffffffff 32 33 9 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:Z 10385895 9460066 925829 0x7fffffffffffffff 32 33 9 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:Z 10385895 9460066 925829 0x7fffffffffffffff 142971416741920 156306250545379 9 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:Z 11799405 11536744 262661 0xffffffff 2080 2144 6 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:Z 44023417449 9663678568 34359738881 0x3ffff 32 33 5 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:Z 208050 3106 204944 0xfffff 32 32 4 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:Z 15978240 11554048 4424192 0x7ffffffff 32 32 5 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:Z 49404185518 12896438570 36507746948 0xfffffffffffffff 9150170671482912 9722125057927265 8 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:Z 46182173376 9674164288 36508009088 0xfffffffff 8521760 8788064 6 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:Z 67662254016 13970181440 53692072576 0xffffffffffffffffffff 2080 2145 8 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:Z 7987230 3162122 4825108 0x7ffffffff 32 32 7 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:Z 8253471 3166218 5087253 0x3fffffffffffff 2080 2144 8 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:Z 9963942 9439522 524420 0x3ffff 32 33 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:Z 12061614 11536682 524932 0xffffffff 133152 137312 7 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fV:Z 3933135 3146058 787077 0xfffffffff 8521760 8788065 7 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:Z 9177315 8390754 786561 0xfffff 32 33 5 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:Z 10226151 9439586 786565 0x7ffffffff 133152 137312 7 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:Z 45108169344 8600422400 36507746944 0xfffff 32 33 5 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:Z 62292233856 8600423424 53691810432 0x7ffffffff 32 33 7 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:Z 8253471 3166218 5087253 0x3fffffffffffff 2080 2145 9 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:Z 3933135 3146058 787077 0xfffffffff 133152 141473 8 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:Z 10385895 9460066 925829 0x7fffffffffffffff 32 32 9 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:Z 3408717 3146056 262661 0xfffff 32 34 6 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:Z 3933135 3146058 787077 0xfffffffff 133152 141409 8 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:Z 10385895 9460066 925829 0x7fffffffffffffff 32 32 9 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:Z 10385895 9460066 925829 0x7fffffffffffffff 32 32 9 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:Z 10226151 9439586 786565 0x7ffffffff 32 32 6 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:Z 7720989 3166216 4554773 0x7ffffffff 2080 2144 6 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:Z 13581504 8395840 5185664 0x7ffffffff 32 32 5 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Z 14380470 9456930 4923540 0xffffffffffffffff 34905131040 38160443489 8 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 32 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 32 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 33 10 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 32 10 J9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 32 32 10 K0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 142971416741920 156444797323425 10 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:Z 12323823 11536746 787077 0x3fffffffffffff 545392672 562436192 8 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:Z 112347 5194 107153 0x7ffffffff 545392672 579479584 6 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:Z 7989150 3163402 4825748 0x7fffffffffffffff 34905131040 37086697568 8 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Z 44034333248 9674168384 34360164864 0x7ffffffff 133152 141409 8 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:Z 10385895 9460066 925829 0x7fffffffffffffff 2233928386592 2373548644448 8 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Z 14114165 9461088 4653077 0x7fffffffffffffff 133152 137248 7 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Z 14646775 9461090 5185685 0xfffffffffffffffffffffffff 2233928386592 2443358910560 9 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Z 46182173419 9674164330 36508009089 0x7fffffffffffffff 585610922974906400 640226004170315873 8 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Z 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 2233928386592 2443358906529 11 K2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Z 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 34905131040 37086963872 11 K3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Z 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 32 34 11 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Z 67662254079 13970181482 53692072597 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 640230470936045731 11 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Z 44722031168 10345252928 34376778240 0xffffffff 2080 2274 7 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:Z 62174531136 10345253952 51829277184 0x7fffffffffffffff 133152 145569 9 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:Z 61218463296 9674169408 51544293888 0xffffffffffffffff 545392672 596519008 9 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:Z 46182349504 9674168384 36508181120 0x7fffffffffffffff 8521760 9050208 9 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:Z 63366479552 9674169408 53692310144 0xffffffffffffffffffffffff 2080 2080 10 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:Z 64356335296 10345258048 54011077248 0x3fffffffffffffffffffffffffffffffffffff 32 31 10 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:Z 44023585385 9663682664 34359902721 0x7ffffffff 2080 2145 7 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:Z 66521665405 14696844648 51824820757 0xffffffffffffffffffffffff 34905131040 39268264097 10 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:Z 66537656189 14708378984 51829277205 0x3fffffffffffffffffffffffffffffffffffff 32 31 10 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:Z 33294250015 13961809930 19332440085 0x7ffffffffffffffffffffffff 32 32 10 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:Z 33814343711 14163136522 19651207189 0x3ffffffffffffffffffffffffffffffffffffff 32 31 10 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:Z 6123543 1069058 5054485 0xffffffff 32 31 6 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:Z 7190235 2102346 5087889 0xfffffffffffffff 545392672 596523170 9 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:Z 11717420 11553064 164356 0xffffffff 2080 2145 7 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Z 11983725 11557224 426501 0xfffffffffffffff 545392672 596256930 9 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Z 11983725 11557224 426501 0xfffffffffffffff 545392672 579213474 9 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Z 11983725 11557224 426501 0xfffffffffffffff 32 33 9 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:Z 11983725 11557224 426501 0xfffffffffffffff 585610922974906400 640507480204261538 9 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:Z 426088000 136320064 289767936 0x7ffffffff 133152 145635 7 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:Z 7722816 3167552 4555264 0x7ffffffff 2080 2210 8 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:Z 8253471 3166218 5087253 0x3fffffffffffff 32 32 9 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:Z 46182173376 9674164288 36508009088 0xfffffffff 32 34 8 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:Z 698784320 681580608 17203712 0x7ffffffff 133152 145635 7 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:Z 8253471 3166218 5087253 0x3fffffffffffff 133152 137312 8 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:Z 7190235 2102346 5087889 0xfffffffffffffff 8521760 9054369 8 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:Z 6125015 1070402 5054613 0x7fffffffffffffff 8521760 8788065 7 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:Z 8255455 3167562 5087893 0x7ffffffffffffffffffffffff 37479099070394009632 42163981985245702241 10 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:Z 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 32 33 10 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Z 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 545392672 596523233 10 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Z 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 153514389792333863454752 167907535057003829663905 10 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 580004002 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853156 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 10119590 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596527395 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149796 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566821 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177220772 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((O [(7,11),(1,5),(11,35),(7,32),(6,30),(5,23),(1,20),(0,18)] 39738146816 2275 F F&&O [(17,35),(14,32),(12,30)] 9850917 39738146853 (B 2043) (B 2015))&&(O [(2,17),(0,13),(1,12),(2,8),(2,5),(1,6),(0,7)] 143395 455 F F&&O [(8,10),(2,4)] 1235 455 F F))&&((O [(12,13),(13,16),(16,20),(13,7),(12,10),(10,19),(7,18),(6,14),(2,0),(0,4)] 1863687 79059 F F&&O [(12,14),(6,8),(0,2)] 158118 145635 F F)&&(O [(7,9),(6,8),(1,3),(0,2)] 2860 2275 F F&&O [(18,9),(9,2),(11,20),(9,17),(8,23),(2,21),(5,14),(3,12),(2,6)] 9853248 11537196 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((O [(6,0),(6,5),(0,23),(5,1),(11,20),(7,18),(6,14),(5,12),(1,17),(1,2),(0,13)] 9850917 145635 (B 4091) (B 4094)&&O [(12,16),(13,0),(16,23),(13,4),(12,1),(1,19),(0,18),(4,17),(4,6),(4,5),(1,10),(0,7)] 9318435 79059 (B 4091) (B 4094))&&(O [(11,6),(6,12),(12,23),(11,20),(7,19),(6,14),(0,2)] 10117158 145635 F F&&O [(7,8),(8,17),(7,14),(6,12),(1,5)] 151589 455 F F))&&((O [(8,14),(7,13),(6,12)] 28679 455 F F&&((B 4091)).all (fun a=>a==1090785345||((B 4027)).contains a))&&(((B 4091)).all (fun a=>a==34905131040||((B 2043)).contains a)&&O [(17,35),(14,32),(13,31),(12,30)] 41886157287 10385895 (B 4063) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((O [(6,21),(11,20),(7,18),(11,9),(9,0),(7,5),(7,8),(6,1),(5,3),(3,12),(1,17),(1,2),(0,13)] 3408717 145635 F F&&O [(8,23),(14,21),(2,18),(8,17),(8,9),(5,6),(2,12),(2,3)] 10750569 153957 F F)&&(O [(2,5),(2,3),(5,0),(20,23),(20,21),(0,18),(18,35),(3,33),(2,32),(5,31),(0,19),(5,8),(3,11),(2,9),(0,6),(0,1)] 49404182574 11799405 F F&&O [(20,21),(18,19),(0,7),(5,11),(3,8),(2,9),(0,6),(0,1)] 12061614 11799405 F F))&&((O [(12,13),(6,7),(17,35),(13,32),(12,31),(11,23),(7,20),(6,19),(0,2)] 40812150822 145635 F F&&O [(6,7),(11,33),(7,32),(6,31),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] 15032386446 145635 F F)&&(O [(7,11),(11,35),(7,33),(6,30),(1,5),(1,3)] 44023414825 2275 F F&&O [(30,32),(6,8),(0,2)] 47244643116 44023417449 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((O [(6,10),(0,4)] 3250 2275 F F&&O [(11,10),(10,13),(10,16),(13,23),(11,5),(10,1),(1,4),(7,22),(5,21),(4,15),(1,9)] 14913024 208050 F F)&&(O [(22,35),(10,33),(16,17),(17,31),(16,19),(10,5),(11,21),(10,3),(3,1),(7,15),(5,20),(3,8),(1,14)] 45108169386 15978240 F F&&O [(7,1),(1,17),(17,35),(7,33),(13,31),(11,10),(10,23),(1,4),(7,16),(5,21),(4,19),(1,9)] 45108169344 208050 F F))&&((O [(12,13),(17,35),(13,32),(12,31),(6,8),(0,2)] 40802191782 145635 F F&&O [(6,7),(11,21),(7,20),(6,19),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] 3670926 145635 F F)&&(O [(32,33),(31,34),(20,21),(19,22),(1,10),(5,11),(1,7),(3,8),(2,9),(1,4)] 64440241980 49404185518 F F&&O [(30,33),(11,5),(9,0),(6,3),(5,23),(3,21),(0,18)] 44034165312 44023417449 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((O [(13,1),(1,16),(7,35),(16,31),(13,30),(10,23),(7,17),(1,5),(5,19),(4,18),(1,6)] 37590141120 208050 F F&&O [(11,17),(11,10),(10,16),(5,4),(17,33),(16,31),(4,30),(11,21),(10,19),(4,7),(7,13),(5,18),(4,9),(1,6)] 11814044352 208050 F F)&&(O [(3,5),(2,18),(20,23),(18,35),(0,6),(8,11),(6,34),(5,33),(3,32),(2,22),(0,10)] 64440241920 11799405 F F&&O [(11,7),(7,21),(7,17),(6,12),(12,20),(11,19),(7,15),(6,14),(3,5),(0,2)] 3727374 145635 (B 4094) (B 4094)))&&((O [(20,21),(18,19),(12,1),(4,16),(3,14),(2,15),(1,0),(0,13)] 7720989 7987230 (B 4091) (B 4094)&&O [(12,16),(16,21),(13,0),(13,4),(12,1),(1,19),(0,18),(4,15),(4,3),(3,6),(1,10),(0,7)] 2928651 79059 (B 4091) (B 4094))&&(O [(15,14),(14,13),(13,12),(12,21),(21,35),(16,34),(15,32),(14,31),(13,30),(12,23),(3,5)] 59070218295 8253471 (B 4063) (B 4091)&&O [(6,7),(11,21),(7,20),(6,19),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] 3670926 145635 (B 4094) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((O [(6,8),(0,2)] 2470 2275 F F&&O [(2,5),(2,3),(5,1),(20,23),(20,21),(1,35),(1,19),(3,33),(2,32),(5,30),(1,18),(5,8),(3,11),(2,9),(1,0),(0,7)] 48330178605 12061614 (B 4063) (B 4094))&&(O [(12,16),(12,13),(16,21),(13,19),(12,18),(9,0),(0,4),(4,1),(4,3),(3,6),(1,10),(0,7)] 2884299 79059 F F&&O [(12,16),(16,20),(13,19),(12,18),(8,6),(6,10),(2,0),(0,4)] 1835463 79059 F F))&&((O [(18,21),(18,20),(21,34),(20,33),(19,31),(18,30),(6,10),(6,8),(0,4),(0,2)] 28991031003 3933135 F F&&O [(12,16),(16,20),(13,19),(12,18),(8,6),(6,10),(2,0),(0,4)] 1835463 79059 (B 4094) (B 4094))&&(O [(2,5),(5,0),(0,1),(1,20),(1,23),(20,35),(18,19),(2,33),(5,31),(0,30),(1,21),(5,8),(2,11),(2,3),(1,6),(0,7)] 46182170667 10226151 (B 4063) (B 4094)&&O [(1,11),(1,5),(11,6),(7,35),(6,33),(5,23),(1,21),(0,9)] 42960161280 2275 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((O [(20,16),(16,15),(16,14),(20,13),(20,23),(20,21),(19,22),(16,31),(15,35),(14,33),(13,34),(4,3),(4,1),(4,7),(3,11),(2,9),(1,10)] 7987230 62292233856 (B 3047) (B 3943)&&O [(18,16),(20,15),(20,14),(18,19),(20,23),(19,12),(18,22),(16,7),(15,9),(14,11),(12,10),(11,4),(10,3),(9,2),(7,0),(4,31),(3,33),(2,35),(0,34)] 7720989 62292233856 (B 3047) (B 3943))&&(O [(21,23),(15,17),(3,5)] 14643255 8253471 (B 3047) (B 3047)&&O [(10,16),(16,21),(10,19),(4,18),(10,9),(9,7),(7,13),(4,1),(4,3),(3,6),(1,12)] 2884299 79059 (B 4031) (B 4094)))&&((((B 4007)).all (fun a=>((B 4031)).contains a)&&O [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] 10383399 3933135 (B 4007) (B 4007))&&(O [(11,5),(5,17),(17,21),(11,20),(5,19),(11,9),(9,7),(5,1),(7,13),(5,8),(5,3),(3,6),(1,12),(0,2)] 3670926 145635 (B 3839) (B 4094)&&O [(6,11),(6,7),(11,21),(6,0),(0,5),(7,20),(6,1),(5,18),(1,9),(0,8)] 3408704 2275 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((B 3815)).all (fun a=>((B 3839)).contains a)&&O [(20,23),(20,21),(18,19),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] 10383399 3933135 (B 2023) (B 3815))&&(O [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] 10383399 3933135 (B 3815) (B 3815)&&O [(20,23),(20,21),(18,19),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] 10383399 3933135 (B 3943) (B 4007)))&&((O [(18,22),(6,10),(0,4)] 14159286 10226151 F F&&O [(11,7),(6,21),(7,0),(6,5),(0,20),(5,1),(11,18),(7,15),(6,14),(5,3),(3,12),(1,17),(1,2),(0,13)] 3461133 145635 F F)&&(O [(11,5),(17,22),(5,13),(5,7),(7,1),(13,21),(11,20),(5,15),(7,14),(5,3),(1,16),(3,10),(1,4),(1,2)] 7454748 208050 F F&&O [(20,23),(20,21),(18,19),(2,17),(0,13),(3,14),(4,16),(3,5),(2,15),(0,12),(0,1)] 14377014 7720989 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((O [(12,13),(16,22),(13,20),(12,19),(6,8),(0,2)] 5768598 79059 F F&&O [(10,16),(16,23),(4,1),(10,19),(7,17),(1,5),(5,18),(4,12),(1,6)] 9320640 208050 F F)&&(O [(16,19),(5,4),(10,23),(7,17),(5,1),(5,6),(4,18),(1,12)] 13315250 13581504 F F&&O [(11,17),(17,7),(7,13),(7,1),(13,23),(11,22),(5,20),(7,14),(5,10),(1,16),(1,4),(1,2)] 13844532 208050 F F))&&((O [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] 10383399 3933135 F F&&O [(18,5),(18,2),(5,11),(3,8),(11,21),(9,17),(8,23),(2,20),(5,14),(3,12),(2,6)] 9853248 11537196 (B 4087) (B 4094))&&(O [(6,0),(6,5),(0,23),(5,1),(11,20),(7,18),(6,14),(5,12),(1,17),(1,2),(0,13)] 9850917 145635 F F&&O [(12,16),(13,0),(16,23),(13,4),(12,1),(1,19),(0,18),(4,17),(4,6),(4,5),(1,10),(0,7)] 9318435 79059 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:(((((B 4071)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>a==2181570690||((B 3943)).contains a))&&(((B 4071)).all (fun a=>a==4363141380||((B 3815)).contains a)&&((B 4071)).all (fun a=>a==34905131040||((B 2023)).contains a)))&&((((B 4071)).all (fun a=>a==1090785345||((B 4007)).contains a)&&((B 4071)).all (fun a=>a==17452565520||((B 3047)).contains a))&&(O [(17,35),(16,34),(14,32),(13,31),(12,30)] 59070221815 14646775 (B 4087) (B 4071)&&O [(20,21),(18,19),(2,9),(5,11),(2,8),(2,3),(1,6),(0,7)] 11274987 10226151 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m6:(((O [(9,11),(21,23),(11,35),(9,33),(8,32),(7,31),(6,30),(3,5)] 50478186543 12323823 F F&&O [(18,22),(6,10),(0,4)] 7866270 3933135 F F)&&(O [(13,15),(7,9),(1,3)] 104025 79059 F F&&O [(2,15),(0,13),(1,12),(2,8),(2,3),(1,6),(0,7)] 45067 455 F F))&&((O [(1,2),(2,10),(2,0),(1,9),(2,7),(0,8),(2,4),(1,6),(0,3)] 1690 455 F F&&O [(2,9),(2,8),(2,3),(1,6),(0,7)] 715 455 F F)&&(O [(12,14),(6,8),(0,2)] 124830 112347 F F&&O [(20,21),(18,19),(0,13),(4,16),(3,14),(2,15),(0,12),(0,1)] 7987230 7720989 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((O [(12,14),(6,8),(0,2)] 91542 79059 F F&&O [(13,15),(12,14),(7,9),(6,8),(1,3),(0,2)] 116508 79059 F F)&&(O [(11,7),(7,21),(7,17),(6,12),(12,20),(11,19),(7,15),(6,14),(3,5),(0,2)] 3727374 145635 F F&&O [(19,20),(22,13),(21,14),(20,34),(19,16),(13,15),(16,33),(15,31),(14,30),(13,18),(6,3),(4,7),(3,8),(2,0),(1,10),(0,9)] 28998108891 7989150 F F))&&((O [(7,6),(6,1),(1,0),(0,13),(0,17),(13,35),(11,33),(7,30),(6,23),(5,21),(1,18),(0,15)] 44034330624 145635 (B 4087) (B 4094)&&O [(5,1),(5,0),(1,13),(13,23),(0,7),(7,21),(5,18),(1,15),(0,9)] 10918464 145635 (B 4087) (B 4094))&&(O [(17,23),(23,31),(17,7),(7,5),(17,3),(7,1),(1,0),(11,33),(7,15),(3,21),(5,30),(3,6),(1,12),(0,18)] 46170901227 44034333248 (B 4031) (B 4087)&&O [(18,21),(18,20),(18,19),(21,34),(20,33),(19,32),(18,31),(6,10),(0,4)] 32212256670 3933135 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((O [(17,9),(9,21),(9,14),(8,23),(5,6),(3,12),(2,18)] 9853285 11799405 F F&&O [(21,23),(15,17),(3,5)] 14110773 7720989 F F)&&(O [(17,22),(11,20),(10,14),(5,21),(4,15),(2,9)] 13847860 15978240 F F&&O [(17,35),(16,34),(14,32),(13,31),(12,30)] 59070221815 14646775 F F))&&((O [(2,5),(5,0),(0,1),(1,20),(1,23),(20,35),(18,19),(2,33),(5,31),(0,30),(1,21),(5,8),(2,11),(2,3),(1,6),(0,7)] 46182170667 10226151 F F&&O [(17,35),(13,31),(12,30)] 37580966115 145635 F F)&&(O [(11,33),(7,31),(6,30),(11,9),(9,17),(7,13),(6,12),(3,5)] 11811160779 145635 F F&&O [(1,12),(0,16),(4,13),(16,35),(13,31),(12,30),(1,23),(0,19),(4,18),(4,6),(4,5),(1,10),(0,7)] 37590138915 79059 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((O [(9,8),(8,7),(7,6),(6,21),(21,35),(9,32),(8,31),(7,30),(6,23),(3,5)] 41886154791 3933135 F F&&(F).all (fun a=>a==1090785345||((B 4031)).contains a))&&((F).all (fun a=>a==16515072||((B 4087)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a)))&&((O [(11,14),(5,12),(2,6),(17,35),(14,33),(12,30),(11,29),(8,27),(6,24),(5,23),(2,21),(0,18)] 44722028544 153957 F F&&O [(2,6),(6,0),(0,7),(8,27),(7,24),(6,1),(2,21),(1,18),(0,9)] 153354816 455 F F)&&(O [(27,29),(21,23),(11,33),(9,35),(6,30)] 44722031168 44722031168 (B 2023) (B 3559)&&O [(2,0),(2,3),(0,20),(3,18),(20,35),(18,34),(2,8),(0,6),(8,33),(6,23),(3,22),(2,11),(0,10)] 60144225792 3408717 (B 2023) (B 3815))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k8:(((O [(0,1),(1,19),(19,35),(18,7),(6,5),(0,23),(7,34),(6,11),(5,30),(1,22),(0,10)] 52626197568 9177315 (B 2047) (B 4094)&&((B 2023)).all (fun a=>((B 2047)).contains a))&&(O [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24)] 68702703615 67662254079 F F&&O [(19,22),(22,21),(21,20),(22,1),(22,4),(21,3),(20,35),(19,34),(3,2),(2,13),(1,33),(13,30),(1,14),(4,23),(3,18),(2,17),(1,12)] 61218459648 7987230 (B 4087) (B 4094)))&&((O [(4,1),(4,0),(1,13),(13,22),(0,7),(7,21),(4,18),(1,15),(0,9)] 6657600 79059 (B 4087) (B 4094)&&O [(7,6),(7,11),(11,13),(7,12),(6,17),(17,34),(13,33),(12,30),(11,22),(7,21),(6,5),(5,18),(1,10),(0,9)] 26850100800 145635 F F)&&(O [(11,7),(11,6),(17,35),(13,34),(12,33),(11,5),(7,23),(6,22),(5,21),(1,10),(0,9)] 60144225792 145635 F F&&((B 4071)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((((B 4071)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>((B 4087)).contains a))&&(O [(3,23),(3,1),(1,18),(3,4),(18,2),(15,17),(15,13),(13,16),(12,14),(4,21),(3,19),(2,22),(1,20),(4,11),(3,9),(2,7),(1,6)] 11451072 7987230 (B 4087) (B 4094)&&O [(19,21),(21,22),(19,20),(19,1),(22,35),(21,3),(20,33),(19,4),(3,2),(2,13),(13,31),(1,30),(13,16),(1,14),(4,23),(3,18),(2,17),(1,12)] 46182346752 7987230 (B 4087) (B 4094)))&&((((B 4071)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>((B 4087)).contains a))&&(O [(32,33),(31,34),(19,21),(23,29),(21,28),(20,27),(19,26),(1,10),(5,11),(1,7),(3,8),(2,9),(1,4)] 65431146300 49404185518 F F&&O [(7,6),(6,13),(6,17),(13,35),(11,33),(7,30),(6,15),(1,5),(1,3)] 44023582761 145635 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((O [(13,15),(7,9),(1,3)] 170601 145635 F F&&O [(5,33),(5,15),(5,3),(3,9),(17,34),(15,29),(9,28),(11,30),(9,12),(9,0),(5,27),(3,24),(0,10)] 62159588928 44023585385 (B 3071) (B 4091))&&(O [(32,11),(30,10),(21,23),(19,22),(23,29),(22,28),(21,26),(19,24),(11,5),(10,4),(9,2),(7,0),(5,33),(4,31),(2,35),(0,34)] 57797509173 62292233856 (B 3047) (B 3943)&&O [(7,6),(7,11),(11,13),(7,12),(6,17),(17,34),(13,33),(12,30),(11,28),(7,27),(6,5),(5,24),(1,10),(0,9)] 27262977600 145635 F F))&&((O [(7,28),(6,27),(11,26),(11,10),(10,1),(7,0),(6,5),(7,9),(6,8),(5,4),(4,13),(1,12),(0,17),(1,3),(0,2)] 469763868 145635 F F&&O [(11,7),(11,6),(17,35),(13,34),(12,33),(11,5),(7,29),(6,28),(5,27),(1,10),(0,9)] 61069069824 145635 F F)&&(((B 3047)).all (fun a=>((B 3071)).contains a)&&O [(22,28),(21,27),(20,26),(19,25),(18,24)] 33806217247 33294250015 (B 3047) (B 3047))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((O [(18,21),(18,20),(18,19),(21,28),(20,27),(19,26),(18,25),(6,10),(0,4)] 503318430 3933135 (B 3047) (B 4007)&&O [(12,13),(13,16),(16,20),(13,7),(12,10),(10,19),(7,18),(6,14),(2,0),(0,4)] 1863687 79059 (B 4094) (B 4094))&&(O [(0,12),(0,21),(18,15),(15,4),(15,16),(0,10),(12,22),(12,9),(10,1),(9,13),(4,19),(4,2),(0,14),(2,7),(1,20),(0,3)] 6923930 6123543 (B 3071) (B 4094)&&O [(20,21),(18,19),(2,15),(4,16),(2,14),(2,3),(1,12),(0,13)] 7188507 6123543 (B 4091) (B 4094)))&&((O [(4,1),(4,0),(1,13),(13,22),(0,7),(7,21),(4,18),(1,15),(0,9)] 6657600 79059 F F&&((B 3067)).all (fun a=>((B 3071)).contains a))&&(((B 3067)).all (fun a=>((B 4091)).contains a)&&O [(17,23),(23,34),(17,10),(10,5),(17,4),(4,3),(10,0),(11,30),(10,12),(0,18),(5,33),(4,15),(3,21),(0,9)] 61203287673 44034333248 (B 3583) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((O [(20,21),(19,18),(18,22),(1,10),(0,7),(3,8),(2,9),(1,6),(0,4)] 7866270 3933135 (B 3559) (B 3815)&&O [(5,17),(17,0),(0,23),(11,20),(5,18),(6,14),(5,1),(1,7),(1,2),(0,13)] 9850917 145635 (B 2047) (B 4094))&&(O [(17,18),(0,6),(11,20),(6,15),(5,21),(2,9),(0,14)] 11717420 11799405 F F&&O [(9,15),(8,14),(6,12)] 3461133 3408717 (B 3815) (B 3815)))&&((O [(3,1),(1,5),(5,18),(18,2),(5,9),(5,7),(3,11),(2,8),(11,21),(9,19),(8,23),(7,17),(1,20),(5,15),(3,14),(2,12),(1,6)] 11983680 12061614 (B 4087) (B 4094)&&O [(11,21),(5,20),(3,8)] 11537196 11537196 (B 3839) (B 4094))&&(O [(11,21),(11,19),(7,1),(11,17),(1,15),(7,14),(5,20),(1,8),(1,3)] 11714604 9963942 (B 3839) (B 4094)&&((B 3815)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((((B 3815)).all (fun a=>((B 3839)).contains a)&&O [(21,23),(9,17),(8,14),(6,12),(3,5)] 9850917 3408717 (B 3815) (B 3815))&&(O [(21,17),(21,15),(15,32),(21,30),(17,35),(17,2),(15,0),(12,5),(5,20),(2,18),(0,23),(5,11),(2,9),(0,6)] 10918464 39738146853 (B 4007) (B 2015)&&O [(21,1),(1,18),(18,2),(1,19),(2,23),(5,20),(1,15),(2,7),(1,11),(7,14),(1,8),(5,12),(2,9),(1,6)] 3461952 9963942 (B 4087) (B 4094)))&&((O [(8,6),(8,11),(6,0),(0,23),(11,21),(8,20),(7,18),(6,15),(5,14),(1,12),(2,17),(1,3),(0,13)] 11980845 162279 F F&&((B 2023)).all (fun a=>((B 4087)).contains a))&&(((B 2023)).all (fun a=>((B 2047)).contains a)&&((B 2023)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((((B 3815)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>((B 4087)).contains a))&&(((B 4071)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>((B 4087)).contains a)))&&((((B 4071)).all (fun a=>a==1090785345||((B 4007)).contains a)&&((B 4071)).all (fun a=>a==4363141380||((B 3815)).contains a))&&(((B 4071)).all (fun a=>a==34905131040||((B 2023)).contains a)&&O [(9,11),(21,23),(15,17),(11,35),(9,33),(8,32),(6,30),(3,5)] 48330362925 11983725 (B 4071) (B 4071))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((O [(2,8),(2,0),(2,6),(0,7),(8,28),(7,27),(6,22),(2,21),(1,10),(0,9)] 408946176 455 F F&&O [(2,0),(0,7),(0,1),(8,27),(7,24),(6,21),(2,18),(1,15),(0,12)] 153391104 455 F F)&&(O [(1,7),(1,4),(13,28),(10,12),(7,27),(4,24),(1,15),(0,9)] 419534400 79059 (B 3583) (B 4094)&&O [(4,15),(10,14),(10,12),(0,9),(6,8),(4,13),(0,7),(1,3),(0,2)] 116508 79059 (B 3583) (B 4094)))&&((O [(11,7),(6,27),(7,0),(6,5),(0,26),(5,1),(11,24),(7,15),(6,14),(5,3),(3,12),(1,17),(1,2),(0,13)] 218157069 145635 (B 4091) (B 4094)&&O [(4,15),(10,12),(0,9),(4,13),(1,3),(0,7)] 104025 79059 (B 3583) (B 4094))&&(O [(18,21),(18,20),(18,19),(21,28),(20,27),(19,26),(18,25),(6,10),(0,4)] 503318430 3933135 (B 3815) (B 3815)&&O [(22,0),(0,5),(1,21),(0,20),(0,18),(1,19),(5,23),(0,16),(5,6),(1,7),(0,11),(7,15),(6,14),(5,10),(1,9),(0,8)] 7456512 9177315 (B 4087) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((((B 3815)).all (fun a=>((B 4087)).contains a)&&((B 3815)).all (fun a=>((B 4087)).contains a))&&(O [(9,15),(8,14),(7,13),(6,12)] 3993615 3933135 (B 3815) (B 3815)&&O [(21,22),(22,29),(21,28),(20,26),(19,25),(18,24),(15,17),(3,5)] 922972215 8253471 (B 3815) (B 3815)))&&((O [(23,17),(17,32),(23,31),(17,5),(7,3),(3,2),(11,33),(8,21),(7,15),(3,1),(5,30),(3,6),(2,18),(1,12)] 49392126894 44034333248 (B 3839) (B 4087)&&O [(20,21),(18,19),(21,29),(20,26),(19,25),(18,24),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] 654471207 3933135 (B 3943) (B 4007))&&(O [(20,21),(19,18),(18,22),(1,10),(0,7),(3,8),(2,9),(1,6),(0,4)] 7866270 3933135 (B 3943) (B 4007)&&O [(2,0),(0,7),(0,1),(8,29),(7,24),(6,23),(2,18),(1,17),(0,12)] 562434048 455 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((O [(9,11),(27,29),(21,23),(15,17),(11,35),(9,33),(6,30)] 44722196480 698784320 (B 4007) (B 4007)&&O [(21,29),(20,26),(19,25),(18,24),(9,17),(8,14),(7,13),(6,12),(3,5)] 654471207 3933135 (B 4007) (B 4007))&&(O [(9,15),(8,14),(7,13),(6,12)] 3993615 3933135 (B 4007) (B 4007)&&O [(23,29),(21,27),(18,24)] 44711451200 44034333248 (B 4079) (B 4087)))&&((O [(9,15),(8,14),(7,13),(6,12)] 3993615 3933135 F F&&O [(16,19),(15,18),(13,22),(12,21),(4,7),(3,6),(1,10),(0,9)] 7190235 7190235 (B 4071) (B 4091))&&(O [(22,0),(0,1),(1,5),(0,21),(1,2),(1,18),(0,19),(5,23),(2,20),(1,16),(1,6),(0,7),(6,11),(7,15),(6,8),(5,14),(2,12),(1,10),(0,9)] 7722816 10226151 (B 4087) (B 4094)&&O [(15,12),(12,16),(12,13),(16,22),(15,21),(13,19),(12,18),(0,4),(3,1),(4,9),(3,6),(1,10),(0,7)] 7079643 112347 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((((B 4071)).all (fun a=>((B 4087)).contains a)&&((B 4071)).all (fun a=>((B 4087)).contains a))&&(O [(18,22),(6,10),(0,4)] 16256958 12323823 F F&&O [(2,3),(2,0),(3,20),(20,35),(20,21),(0,18),(18,32),(2,31),(3,23),(0,19),(3,8),(3,5),(2,9),(0,6),(0,1)] 40812150822 3408717 (B 2023) (B 3815)))&&((O [(18,22),(6,10),(0,4)] 15732540 11799405 F F&&O [(17,35),(16,34),(14,32),(13,31)] 57996217782 14380470 (B 4071) (B 4071))&&(O [(17,13),(14,16),(13,20),(20,35),(19,22),(17,34),(16,33),(14,31),(13,21),(2,9),(5,11),(4,7),(2,8),(2,3),(1,10)] 62292233914 14380470 (B 4071) (B 4071)&&O [(2,4),(4,3),(2,0),(3,20),(20,35),(20,21),(0,18),(18,34),(4,32),(2,31),(3,23),(0,19),(3,14),(4,16),(3,5),(2,15),(0,12),(0,1)] 57996214326 7720989 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((O [(7,22),(6,21),(11,20),(11,10),(10,1),(7,0),(6,5),(7,9),(6,8),(5,4),(4,13),(1,12),(0,17),(1,3),(0,2)] 7341852 145635 F F&&O [(0,3),(2,4),(4,20),(3,18),(20,35),(3,22),(18,34),(0,33),(2,31),(4,23),(3,19),(4,14),(3,12),(2,15),(0,16),(4,11),(3,10),(2,9),(0,7)] 62292233856 7720989 F F)&&(((B 4071)).all (fun a=>a==34905131040||((B 2023)).contains a)&&((B 4071)).all (fun a=>a==8726282760||((B 3559)).contains a)))&&((O [(23,29),(22,28),(21,27),(20,26),(19,25)] 67612184510 66588250046 (B 4071) (B 4071)&&O [(23,29),(21,27),(20,26),(18,24)] 755161965 11983725 (B 4071) (B 4071))&&(((B 2043)).all (fun a=>((B 4091)).contains a)&&((B 3047)).all (fun a=>((B 4071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3047)).all (fun a=>((B 4071)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))&&(((B 3559)).all (fun a=>((B 4071)).contains a)&&((B 3575)).all (fun a=>((B 4087)).contains a)))&&((((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((((B 3582)).all (fun a=>((B 3583)).contains a)&&((B 3807)).all (fun a=>((B 4063)).contains a))&&(((B 3815)).all (fun a=>((B 4071)).contains a)&&((B 3835)).all (fun a=>((B 4091)).contains a)))&&((((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3963)).all (fun a=>((B 4091)).contains a))&&(((B 4027)).all (fun a=>((B 4091)).contains a)&&((B 4071)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:!g2 14708399466 C5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mS:b8.all (mN 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:j2.all (mO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mU:mX.all (mP 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mV:mY.all (mQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:mZ.all (mR 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iB:jH.all (gK 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iC:jI.all (gL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:jJ.all (gM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:jK.all (gN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iF:jL.all (gO 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iG:jM.all (gP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:Qw.all (Og 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:Qx.all (Oh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:Qy.all (Oi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:jN.all (gQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iI:jO.all (gR 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:jP.all (gS 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:jQ.all (gT 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:jR.all (gU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:jS.all (gV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:jT.all (gW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:jU.all (gX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:jV.all (gY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:jW.all (gZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:jX.all (hB 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:jY.all (hC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:jZ.all (hE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:kA.all (hG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iV:kB.all (hH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iW:kC.all (hI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:Aq=x3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:x3.all (fun s=>!g2 3166218 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:(z5.take 20).all (v2 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:(z5.drop 20).all (v2 8)=true:=by decide +kernel
lemma Yr:z5.all (v2 8)=true:=y4 z5 (v2 8) 20 Ok Ol
lemma Ys:x3.all (v2 9)=true:=A7 8253471 3166218 5087253 0x3fffffffffffff 2080 6 x3 iA Yr
lemma iX:Aq.all (v2 9)=true:=B4 We Ys
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:kD.all (hJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:kE.all (hO 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:kF.all (hQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:kG.all (hU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:kH.all (hV 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:kI.all (hW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:kJ.all (hX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:kK.all (hY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:kL.all (hZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Yt.all (Wf 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:Hk.all (Fy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:Hl.all (Fz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:Hm.all (Ga 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:Hn.all (Gb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:Ho.all (Gc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:Hp.all (Gd 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Yu.all (Wg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Yv.all (Wh 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Yw.all (Wi 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Yx.all (Wj 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Yy.all (Wk 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Yz.all (Wl 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Za.all (Wm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Zb.all (Wn 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:Hq.all (Ge 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hr.all (Gf 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:Hs.all (Gg 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:M2=r3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:(r3.take 14).all (q9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:((r3.drop 14).take 3).all (q9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:(r3.drop 17).all (q9 11)=true:=by decide +kernel
lemma Fa:r3.all (q9 11)=true:=y4 r3 (q9 11) 14 Ef (y6 r3 (q9 11) 14 3 Eg Eh)
lemma Hc:M2.all (q9 11)=true:=B4 Em Fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Zc.all (Wo 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:W0=x1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:x1.all (fun s=>!g2 10345253952 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gp:(z3.take 14).all (u9 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gq:(z3.drop 14).all (u9 8)=true:=by decide +kernel
lemma Tr:z3.all (u9 8)=true:=y4 z3 (u9 8) 14 Gp Gq
lemma Ts:x1.all (u9 9)=true:=A7 62174531136 10345253952 51829277184 0x7fffffffffffffff 133152 6 x1 Xk Tr
lemma Xv:W0.all (u9 9)=true:=B4 Tp Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Zd.all (Wp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Ze.all (Wq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Zf.all (Wr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Zg.all (Ws 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Zh.all (Wt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Zi.all (Wu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Zj.all (Wv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Zk.all (Ww 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Zl.all (Wx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Zm.all (Wy 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Zn.all (Wz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Zo.all (Xa 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hd:Ht.all (Gh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:Hu.all (Gi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:Hv.all (Gj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hg:Hw.all (Gk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Zp.all (Xb 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Zq.all (Xc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Zr.all (Xd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Zs.all (Xe 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:Zt.all (Xf 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:Zu.all (Xg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:Zv.all (Xh 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:Zw.all (Xi 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:Zx.all (Xj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:Hx.all (Gl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:Hy.all (Gm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:Hz.all (Gn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:(let inpw:=Jd;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:(let inpw:=Je;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Jf;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Jg;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Jh;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Ji;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Jj;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jk;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jl;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Jm;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 580004002 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 580004002 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Jn;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Jo;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Jp;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Jq;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Jr;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Js;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jt;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Ju;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853156 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853156 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Jv;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Jw;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Jx;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 10119590 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 10119590 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Jy;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Jz;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Ka;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Kb;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Kc;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596527395 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 596527395 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Kd;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Ke;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Kf;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Kg;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Kh;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Ki;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Kj;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kk;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149796 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 149796 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Kl;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Km;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Kn;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Ko;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Kp;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Kq;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Kr;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Ks;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566821 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 613566821 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Kt;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Ku;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Kv;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Kw;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Kx;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Ky;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Kz;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:(k0.take 1).all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:((k0.drop 1).take 4).all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:((k0.drop 5).take 1).all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:((k0.drop 6).take 2).all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(k0.drop 8).all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ql:k0.all (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=y4 k0 (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 1 Er (y6 k0 (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 1 4 Es (y6 k0 (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 5 1 Et (y6 k0 (fun s=>!N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 6 2 Eu Ev)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=La;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Lb;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Lc;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Ld;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Le;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Lf;if Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 2275 F 3:=a8 mI a1 mS
lemma s1:H 39738146816 F 3:=U (M':=2275) (A':=F) [(7,11),(1,5),(11,35),(7,32),(6,30),(5,23),(1,20),(0,18)] (a4 (b3 o9)) s0
lemma f1:H 39738146853 (B 2015) 7:=a8 mJ (G (a3 2015 (a2 s1)) a1) mT
lemma nA:H 9850917 (B 2043) 7:=U (M':=39738146853) (A':=(B 2015)) [(17,35),(14,32),(12,30)] (a5 (b3 o9)) f1
lemma j3:H 455 F 3:=a8 mK a1 mU
lemma F1:H 143395 F 3:=U (M':=455) (A':=F) [(2,17),(0,13),(1,12),(2,8),(2,5),(1,6),(0,7)] (a4 (b6 o9)) j3
lemma nB:H 9318435 (B 4027) 7:=a8 mL (G (a3 4027 (a2 F1)) a1) mV
lemma Bk:H 1235 F 3:=U (M':=455) (A':=F) [(8,10),(2,4)] (a5 (b6 o9)) j3
lemma g3:H 79059 F 5:=a8 mM (G Bk a1) mW
lemma Bl:H 1863687 F 5:=U (M':=79059) (A':=F) [(12,13),(13,16),(16,20),(13,7),(12,10),(10,19),(7,18),(6,14),(2,0),(0,4)] (a4 (b7 o9)) g3
lemma e4:H 145635 F 5:=a8 fE (G F1 a1) iB
lemma D8:H 158118 F 5:=U (M':=145635) (A':=F) [(12,14),(6,8),(0,2)] (a5 (b7 o9)) e4
lemma kM:H 2860 F 3:=U (M':=2275) (A':=F) [(7,9),(6,8),(1,3),(0,2)] (a4 (b4 o9)) s0
lemma z6:H 11537196 (B 4094) 5:=a8 fF (G (a3 4094 (a2 kM)) a1) iC
lemma kN:H 9853248 (B 4091) 5:=U (M':=11537196) (A':=(B 4094)) [(18,9),(9,2),(11,20),(9,17),(8,23),(2,21),(5,14),(3,12),(2,6)] (a5 (b4 o9)) z6
lemma q2:H 145635 (B 4094) 6:=a8 fG (G (a3 4094 (a2 F1)) a1) iD
lemma kO:H 9850917 (B 4091) 6:=U (M':=145635) (A':=(B 4094)) [(6,0),(6,5),(0,23),(5,1),(11,20),(7,18),(6,14),(5,12),(1,17),(1,2),(0,13)] (a4 (b3 p0)) q2
lemma l6:H 79059 (B 4094) 6:=a8 fH (G (a3 4094 (a2 Bk)) a1) iE
lemma kP:H 9318435 (B 4091) 6:=U (M':=79059) (A':=(B 4094)) [(12,16),(13,0),(16,23),(13,4),(12,1),(1,19),(0,18),(4,17),(4,6),(4,5),(1,10),(0,7)] (a5 (b3 p0)) l6
lemma Ar:H 10117158 F 5:=U (M':=145635) (A':=F) [(11,6),(6,12),(12,23),(11,20),(7,19),(6,14),(0,2)] (a4 (b6 p0)) e4
lemma kQ:H 151589 F 3:=U (M':=455) (A':=F) [(7,8),(8,17),(7,14),(6,12),(1,5)] (a5 (b6 p0)) j3
lemma D9:H 153957 F 4:=a8 fI (G kQ a1) iF
lemma kR:H 28679 F 3:=U (M':=455) (A':=F) [(8,14),(7,13),(6,12)] (a4 (b7 p0)) j3
lemma E0:H 162279 F 6:=a8 fJ (G D8 (G e4 (G D9 (G kR (G j3 a1))))) iG
lemma Tg:X 10385895 (B 2043) 9 []:=e6 Tm (G nA a1) Qs
lemma Th:X 10385895 (B 4027) 9 [34905131040]:=e6 Tn (G nB a1) Qt
lemma Ti:X 10385895 (B 4091) 9 [1090785345,34905131040]:=e6 To (G (a3 4091 (a2 Bl)) (G (a3 4091 (a2 D8)) (G kN (G kO (G kP (G (a3 4091 (a2 Ar)) (G (a3 4091 (a2 E0)) (G (a3 4091 (a2 e4)) a1)))))))) Qu
lemma Tj:X 10385895 (B 4091) 9 [34905131040]:=g0 1090785345 (a5 (b7 p0)) Th Ti
lemma Tk:X 10385895 (B 4091) 9 []:=g0 34905131040 (a4 (b4 p0)) Tg Tj
lemma v4:H 10385895 (B 4091) 9:=q5 Tk
lemma As:H 41886157287 (B 4063) 9:=U (M':=10385895) (A':=(B 4091)) [(17,35),(14,32),(13,31),(12,30)] (a5 (b4 p0)) v4
lemma x4:H 3408717 F 5:=U (M':=145635) (A':=F) [(6,21),(11,20),(7,18),(11,9),(9,0),(7,5),(7,8),(6,1),(5,3),(3,12),(1,17),(1,2),(0,13)] (a4 (b3 p3)) e4
lemma kS:H 10750569 F 4:=U (M':=153957) (A':=F) [(8,23),(14,21),(2,18),(8,17),(8,9),(5,6),(2,12),(2,3)] (a5 (b3 p3)) D9
lemma l7:H 11799405 F 6:=a8 fK (G x4 (G kS a1)) iH
lemma kT:H 49404182574 F 6:=U (M':=11799405) (A':=F) [(2,5),(2,3),(5,0),(20,23),(20,21),(0,18),(18,35),(3,33),(2,32),(5,31),(0,19),(5,8),(3,11),(2,9),(0,6),(0,1)] (a4 (b6 p3)) l7
lemma E1:H 12061614 F 6:=U (M':=11799405) (A':=F) [(20,21),(18,19),(0,7),(5,11),(3,8),(2,9),(0,6),(0,1)] (a5 (b6 p3)) l7
lemma At:H 40812150822 F 5:=U (M':=145635) (A':=F) [(12,13),(6,7),(17,35),(13,32),(12,31),(11,23),(7,20),(6,19),(0,2)] (a4 (b7 p3)) e4
lemma kU:H 15032386446 F 5:=U (M':=145635) (A':=F) [(6,7),(11,33),(7,32),(6,31),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] (a5 (b7 p3)) e4
lemma kV:H 44023414825 F 3:=U (M':=2275) (A':=F) [(7,11),(11,35),(7,33),(6,30),(1,5),(1,3)] (a4 (b4 p3)) s0
lemma E2:H 44023417449 F 5:=a8 fL (G kV a1) iI
lemma kW:H 47244643116 F 5:=U (M':=44023417449) (A':=F) [(30,32),(6,8),(0,2)] (a5 (b4 p3)) E2
lemma kX:H 3250 F 3:=U (M':=2275) (A':=F) [(6,10),(0,4)] (a4 (b3 p4)) s0
lemma t0:H 208050 F 4:=a8 fM (G kX a1) iJ
lemma kY:H 14913024 F 4:=U (M':=208050) (A':=F) [(11,10),(10,13),(10,16),(13,23),(11,5),(10,1),(1,4),(7,22),(5,21),(4,15),(1,9)] (a5 (b3 p4)) t0
lemma Au:H 15978240 F 5:=a8 fN (G kY a1) iK
lemma kZ:H 45108169386 F 5:=U (M':=15978240) (A':=F) [(22,35),(10,33),(16,17),(17,31),(16,19),(10,5),(11,21),(10,3),(3,1),(7,15),(5,20),(3,8),(1,14)] (a4 (b6 p4)) Au
lemma E3:H 45108169344 F 4:=U (M':=208050) (A':=F) [(7,1),(1,17),(17,35),(7,33),(13,31),(11,10),(10,23),(1,4),(7,16),(5,21),(4,19),(1,9)] (a5 (b6 p4)) t0
lemma lA:H 40802191782 F 5:=U (M':=145635) (A':=F) [(12,13),(17,35),(13,32),(12,31),(6,8),(0,2)] (a4 (b7 p4)) e4
lemma E4:H 3670926 F 5:=U (M':=145635) (A':=F) [(6,7),(11,21),(7,20),(6,19),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] (a5 (b7 p4)) e4
lemma E5:H 49404185518 F 8:=a8 fO (G kT (G E1 (G At (G kU (G kW (G kZ (G E3 (G lA (G E4 a1))))))))) iL
lemma z7:H 64440241980 F 8:=U (M':=49404185518) (A':=F) [(32,33),(31,34),(20,21),(19,22),(1,10),(5,11),(1,7),(3,8),(2,9),(1,4)] (a4 (b4 p4)) E5
lemma E6:H 44034165312 F 5:=U (M':=44023417449) (A':=F) [(30,33),(11,5),(9,0),(6,3),(5,23),(3,21),(0,18)] (a5 (b4 p4)) E2
lemma lB:H 37590141120 F 4:=U (M':=208050) (A':=F) [(13,1),(1,16),(7,35),(16,31),(13,30),(10,23),(7,17),(1,5),(5,19),(4,18),(1,6)] (a4 (b3 p5)) t0
lemma lC:H 11814044352 F 4:=U (M':=208050) (A':=F) [(11,17),(11,10),(10,16),(5,4),(17,33),(16,31),(4,30),(11,21),(10,19),(4,7),(7,13),(5,18),(4,9),(1,6)] (a5 (b3 p5)) t0
lemma E7:H 46182173376 F 6:=a8 fP (G E6 (G lB (G lC (G E3 a1)))) iM
lemma Av:H 64440241920 F 6:=U (M':=11799405) (A':=F) [(3,5),(2,18),(20,23),(18,35),(0,6),(8,11),(6,34),(5,33),(3,32),(2,22),(0,10)] (a4 (b6 p5)) l7
lemma E8:H 67662254016 F 8:=a8 fQ (G E7 (G Av a1)) iN
lemma lD:H 3727374 (B 4094) 6:=U (M':=145635) (A':=(B 4094)) [(11,7),(7,21),(7,17),(6,12),(12,20),(11,19),(7,15),(6,14),(3,5),(0,2)] (a5 (b6 p5)) q2
lemma z8:H 7987230 (B 4094) 7:=a8 fR (G lD a1) iO
lemma lE:H 7720989 (B 4091) 7:=U (M':=7987230) (A':=(B 4094)) [(20,21),(18,19),(12,1),(4,16),(3,14),(2,15),(1,0),(0,13)] (a4 (b7 p5)) z8
lemma Aw:H 2928651 (B 4091) 6:=U (M':=79059) (A':=(B 4094)) [(12,16),(16,21),(13,0),(13,4),(12,1),(1,19),(0,18),(4,15),(4,3),(3,6),(1,10),(0,7)] (a5 (b7 p5)) l6
lemma lF:H 8253471 (B 4091) 8:=a8 fS (G lE (G Aw a1)) iP
lemma lG:H 59070218295 (B 4063) 8:=U (M':=8253471) (A':=(B 4091)) [(15,14),(14,13),(13,12),(12,21),(21,35),(16,34),(15,32),(14,31),(13,30),(12,23),(3,5)] (a4 (b4 p5)) lF
lemma lH:H 3670926 (B 4094) 6:=U (M':=145635) (A':=(B 4094)) [(6,7),(11,21),(7,20),(6,19),(11,9),(9,17),(6,12),(7,13),(6,8),(3,5),(0,2)] (a5 (b4 p5)) q2
lemma lI:H 2470 F 3:=U (M':=2275) (A':=F) [(6,8),(0,2)] (a4 (b3 p6)) s0
lemma z9:H 9963942 (B 4094) 5:=a8 fT (G (a3 4094 (a2 lI)) a1) iQ
lemma Ax:H 12061614 (B 4094) 7:=a8 fU (G lH (G z9 (G z6 a1))) iR
lemma lJ:H 48330178605 (B 4063) 7:=U (M':=12061614) (A':=(B 4094)) [(2,5),(2,3),(5,1),(20,23),(20,21),(1,35),(1,19),(3,33),(2,32),(5,30),(1,18),(5,8),(3,11),(2,9),(1,0),(0,7)] (a5 (b3 p6)) Ax
lemma Ay:H 2884299 F 5:=U (M':=79059) (A':=F) [(12,16),(12,13),(16,21),(13,19),(12,18),(9,0),(0,4),(4,1),(4,3),(3,6),(1,10),(0,7)] (a4 (b6 p6)) g3
lemma q3:H 1835463 F 5:=U (M':=79059) (A':=F) [(12,16),(16,20),(13,19),(12,18),(8,6),(6,10),(2,0),(0,4)] (a5 (b6 p6)) g3
lemma l8:H 3933135 F 7:=a8 fV (G E4 (G Ay (G q3 (G x4 a1)))) iS
lemma Az:H 28991031003 F 7:=U (M':=3933135) (A':=F) [(18,21),(18,20),(21,34),(20,33),(19,31),(18,30),(6,10),(6,8),(0,4),(0,2)] (a4 (b7 p6)) l8
lemma lK:H 1835463 (B 4094) 6:=U (M':=79059) (A':=(B 4094)) [(12,16),(16,20),(13,19),(12,18),(8,6),(6,10),(2,0),(0,4)] (a5 (b7 p6)) l6
lemma E9:H 9177315 (B 4094) 5:=a8 fW (G (a3 4094 (a2 s0)) a1) iT
lemma Ba:H 10226151 (B 4094) 7:=a8 fX (G lK (G z9 (G E9 a1))) iU
lemma lL:H 46182170667 (B 4063) 7:=U (M':=10226151) (A':=(B 4094)) [(2,5),(5,0),(0,1),(1,20),(1,23),(20,35),(18,19),(2,33),(5,31),(0,30),(1,21),(5,8),(2,11),(2,3),(1,6),(0,7)] (a4 (b4 p6)) Ba
lemma lM:H 42960161280 F 3:=U (M':=2275) (A':=F) [(1,11),(1,5),(11,6),(7,35),(6,33),(5,23),(1,21),(0,9)] (a5 (b4 p6)) s0
lemma Bb:H 45108169344 (B 3943) 5:=a8 fY (G (a3 3943 (a2 lM)) a1) iV
lemma F0:H 62292233856 (B 3943) 7:=a8 fZ (G Bb a1) iW
lemma lN:H 7987230 (B 3047) 7:=U (M':=62292233856) (A':=(B 3943)) [(20,16),(16,15),(16,14),(20,13),(20,23),(20,21),(19,22),(16,31),(15,35),(14,33),(13,34),(4,3),(4,1),(4,7),(3,11),(2,9),(1,10)] (a4 (b3 p7)) F0
lemma lO:H 7720989 (B 3047) 7:=U (M':=62292233856) (A':=(B 3943)) [(18,16),(20,15),(20,14),(18,19),(20,23),(19,12),(18,22),(16,7),(15,9),(14,11),(12,10),(11,4),(10,3),(9,2),(7,0),(4,31),(3,33),(2,35),(0,34)] (a5 (b3 p7)) F0
lemma Bc:H 8253471 (B 3047) 9:=a8 gA (G lN (G lO a1)) iX
lemma lP:H 14643255 (B 3047) 9:=U (M':=8253471) (A':=(B 3047)) [(21,23),(15,17),(3,5)] (a4 (b6 p7)) Bc
lemma lQ:H 2884299 (B 4031) 6:=U (M':=79059) (A':=(B 4094)) [(10,16),(16,21),(10,19),(4,18),(10,9),(9,7),(7,13),(4,1),(4,3),(3,6),(1,12)] (a5 (b6 p7)) l6
lemma q4:H 3933135 (B 4007) 8:=a8 gB (G (c5 (a4 (b7 p7)) lQ) (G (a3 4007 (a2 q3)) (G (a3 4007 (a2 x4)) a1))) iY
lemma lR:H 10383399 (B 4007) 8:=U (M':=3933135) (A':=(B 4007)) [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] (a5 (b7 p7)) q4
lemma lS:H 10385895 (B 4007) 9:=a8 gC (G lR a1) iZ
lemma lT:H 3670926 (B 3839) 6:=U (M':=145635) (A':=(B 4094)) [(11,5),(5,17),(17,21),(11,20),(5,19),(11,9),(9,7),(5,1),(7,13),(5,8),(5,3),(3,6),(1,12),(0,2)] (a4 (b4 p7)) q2
lemma lU:H 3408704 F 3:=U (M':=2275) (A':=F) [(6,11),(6,7),(11,21),(6,0),(0,5),(7,20),(6,1),(5,18),(1,9),(0,8)] (a5 (b4 p7)) s0
lemma v5:H 3408717 (B 3815) 6:=a8 gD (G (a3 3815 (a2 lU)) a1) jA
lemma x5:H 3933135 (B 3815) 8:=a8 gE (G (c5 (a4 (b3 p8)) lT) (G v5 (G (a3 3815 (a2 q3)) a1))) jB
lemma lV:H 10383399 (B 2023) 8:=U (M':=3933135) (A':=(B 3815)) [(20,23),(20,21),(18,19),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] (a5 (b3 p8)) x5
lemma lW:H 10383399 (B 3815) 8:=U (M':=3933135) (A':=(B 3815)) [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] (a4 (b6 p8)) x5
lemma lX:H 10385895 (B 3815) 9:=a8 gF (G lW a1) jC
lemma lY:H 10383399 (B 3943) 8:=U (M':=3933135) (A':=(B 4007)) [(20,23),(20,21),(18,19),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] (a5 (b6 p8)) q4
lemma lZ:H 10385895 (B 3943) 9:=a8 gG (G lY a1) jD
lemma v6:H 10226151 F 6:=a8 gH (G q3 a1) jE
lemma mA:H 14159286 F 6:=U (M':=10226151) (A':=F) [(18,22),(6,10),(0,4)] (a4 (b7 p8)) v6
lemma Bd:H 3461133 F 5:=U (M':=145635) (A':=F) [(11,7),(6,21),(7,0),(6,5),(0,20),(5,1),(11,18),(7,15),(6,14),(5,3),(3,12),(1,17),(1,2),(0,13)] (a5 (b7 p8)) e4
lemma mB:H 7454748 F 4:=U (M':=208050) (A':=F) [(11,5),(17,22),(5,13),(5,7),(7,1),(13,21),(11,20),(5,15),(7,14),(5,3),(1,16),(3,10),(1,4),(1,2)] (a4 (b4 p8)) t0
lemma t1:H 7720989 F 6:=a8 gI (G Bd (G mB a1)) jF
lemma Be:H 14377014 F 6:=U (M':=7720989) (A':=F) [(20,23),(20,21),(18,19),(2,17),(0,13),(3,14),(4,16),(3,5),(2,15),(0,12),(0,1)] (a5 (b4 p8)) t1
lemma A0:H 5768598 F 5:=U (M':=79059) (A':=F) [(12,13),(16,22),(13,20),(12,19),(6,8),(0,2)] (a4 (b3 p9)) g3
lemma mC:H 9320640 F 4:=U (M':=208050) (A':=F) [(10,16),(16,23),(4,1),(10,19),(7,17),(1,5),(5,18),(4,12),(1,6)] (a5 (b3 p9)) t0
lemma Bf:H 13581504 F 5:=a8 gJ (G mC a1) jG
lemma Zy:H 13315250 F 5:=U (M':=13581504) (A':=F) [(16,19),(5,4),(10,23),(7,17),(5,1),(5,6),(4,18),(1,12)] (a4 (b6 p9)) Bf
lemma Zz:H 13844532 F 4:=U (M':=208050) (A':=F) [(11,17),(17,7),(7,13),(7,1),(13,23),(11,22),(5,20),(7,14),(5,10),(1,16),(1,4),(1,2)] (a5 (b6 p9)) t0
lemma C8:H 14380470 (B 4071) 8:=a8 Uy (G (a3 4071 (a2 mA)) (G (a3 4071 (a2 Be)) (G (a3 4071 (a2 Ar)) (G (a3 4071 (a2 A0)) (G (a3 4071 (a2 Zy)) (G (a3 4071 (a2 Zz)) a1)))))) Xl
lemma W1:H 10383399 F 7:=U (M':=3933135) (A':=F) [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] (a4 (b7 p9)) l8
lemma C9:H 9853248 (B 4087) 5:=U (M':=11537196) (A':=(B 4094)) [(18,5),(18,2),(5,11),(3,8),(11,21),(9,17),(8,23),(2,20),(5,14),(3,12),(2,6)] (a5 (b7 p9)) z6
lemma W2:H 9850917 F 5:=U (M':=145635) (A':=F) [(6,0),(6,5),(0,23),(5,1),(11,20),(7,18),(6,14),(5,12),(1,17),(1,2),(0,13)] (a4 (b4 p9)) e4
lemma aA:H 9318435 F 5:=U (M':=79059) (A':=F) [(12,16),(13,0),(16,23),(13,4),(12,1),(1,19),(0,18),(4,17),(4,6),(4,5),(1,10),(0,7)] (a5 (b4 p9)) g3
lemma Ia:X 14646775 (B 3047) 10 []:=e6 Np (G lP a1) Gt
lemma Ib:X 14646775 (B 4007) 10 [17452565520]:=e6 Nq (G lS a1) Gu
lemma Ic:X 14646775 (B 2023) 10 [1090785345,17452565520]:=e6 Nr (G lV a1) Gv
lemma Id:X 14646775 (B 3815) 10 [34905131040,1090785345,17452565520]:=e6 Ns (G lX a1) Gw
lemma Ie:X 14646775 (B 3943) 10 [4363141380,34905131040,1090785345,17452565520]:=e6 Nt (G lZ a1) Gx
lemma If:X 14646775 (B 4071) 10 [2181570690,4363141380,34905131040,1090785345,17452565520]:=e6 Nu (G C8 (G (a3 4071 (a2 W1)) (G (c5 (a4 (b3 l3)) C9) (G (a3 4071 (a2 Bl)) (G (a3 4071 (a2 W2)) (G (a3 4071 (a2 aA)) (G (a3 4071 (a2 q3)) (G (a3 4071 (a2 v6)) a1)))))))) Gy
lemma Ig:X 14646775 (B 4071) 10 [4363141380,34905131040,1090785345,17452565520]:=g0 2181570690 (a5 (b3 l3)) Ie If
lemma Ih:X 14646775 (B 4071) 10 [34905131040,1090785345,17452565520]:=g0 4363141380 (a4 (b6 l3)) Id Ig
lemma Ii:X 14646775 (B 4071) 10 [1090785345,17452565520]:=g0 34905131040 (a5 (b6 l3)) Ic Ih
lemma Ij:X 14646775 (B 4071) 10 [17452565520]:=g0 1090785345 (a4 (b7 l3)) Ib Ii
lemma Fc:X 14646775 (B 4071) 10 []:=g0 17452565520 (a5 (b7 l3)) Ia Ij
lemma D0:H 14646775 (B 4071) 10:=q5 Fc
lemma aB:H 59070221815 (B 4087) 10:=U (M':=14646775) (A':=(B 4071)) [(17,35),(16,34),(14,32),(13,31),(12,30)] (a4 (b4 l3)) D0
lemma W3:H 11274987 F 6:=U (M':=10226151) (A':=F) [(20,21),(18,19),(2,9),(5,11),(2,8),(2,3),(1,6),(0,7)] (a5 (b4 l3)) v6
lemma D1:H 12323823 F 8:=a8 Uz (G l8 (G l7 (G W3 (G v6 (G E1 a1))))) Xm
lemma W4:H 50478186543 F 8:=U (M':=12323823) (A':=F) [(9,11),(21,23),(11,35),(9,33),(8,32),(7,31),(6,30),(3,5)] (a4 (b3 m6)) D1
lemma z4:H 7866270 F 7:=U (M':=3933135) (A':=F) [(18,22),(6,10),(0,4)] (a5 (b3 m6)) l8
lemma D2:H 104025 F 5:=U (M':=79059) (A':=F) [(13,15),(7,9),(1,3)] (a4 (b6 m6)) g3
lemma aC:H 45067 F 3:=U (M':=455) (A':=F) [(2,15),(0,13),(1,12),(2,8),(2,3),(1,6),(0,7)] (a5 (b6 m6)) j3
lemma aD:H 1690 F 3:=U (M':=455) (A':=F) [(1,2),(2,10),(2,0),(1,9),(2,7),(0,8),(2,4),(1,6),(0,3)] (a4 (b7 m6)) j3
lemma aE:H 715 F 3:=U (M':=455) (A':=F) [(2,9),(2,8),(2,3),(1,6),(0,7)] (a5 (b7 m6)) j3
lemma W5:H 112347 F 6:=a8 Va (G g3 (G D2 (G aC (G aD (G aE a1))))) Xn
lemma aF:H 124830 F 6:=U (M':=112347) (A':=F) [(12,14),(6,8),(0,2)] (a4 (b4 m6)) W5
lemma W6:H 7987230 F 6:=U (M':=7720989) (A':=F) [(20,21),(18,19),(0,13),(4,16),(3,14),(2,15),(0,12),(0,1)] (a5 (b4 m6)) t1
lemma D3:H 91542 F 5:=U (M':=79059) (A':=F) [(12,14),(6,8),(0,2)] (a4 (b3 m7)) g3
lemma aG:H 116508 F 5:=U (M':=79059) (A':=F) [(13,15),(12,14),(7,9),(6,8),(1,3),(0,2)] (a5 (b3 m7)) g3
lemma aH:H 3727374 F 5:=U (M':=145635) (A':=F) [(11,7),(7,21),(7,17),(6,12),(12,20),(11,19),(7,15),(6,14),(3,5),(0,2)] (a4 (b6 m7)) e4
lemma aI:H 7989150 F 8:=a8 Vb (G z4 (G aF (G W6 (G D3 (G aG (G aH a1)))))) Xo
lemma aJ:H 28998108891 F 8:=U (M':=7989150) (A':=F) [(19,20),(22,13),(21,14),(20,34),(19,16),(13,15),(16,33),(15,31),(14,30),(13,18),(6,3),(4,7),(3,8),(2,0),(1,10),(0,9)] (a5 (b6 m7)) aI
lemma aK:H 44034330624 (B 4087) 6:=U (M':=145635) (A':=(B 4094)) [(7,6),(6,1),(1,0),(0,13),(0,17),(13,35),(11,33),(7,30),(6,23),(5,21),(1,18),(0,15)] (a4 (b7 m7)) q2
lemma D4:H 10918464 (B 4087) 6:=U (M':=145635) (A':=(B 4094)) [(5,1),(5,0),(1,13),(13,23),(0,7),(7,21),(5,18),(1,15),(0,9)] (a5 (b7 m7)) q2
lemma r9:H 44034333248 (B 4087) 8:=a8 Vc (G aK (G D4 (G (a3 4087 (a2 E6)) a1))) Xp
lemma aL:H 46170901227 (B 4031) 8:=U (M':=44034333248) (A':=(B 4087)) [(17,23),(23,31),(17,7),(7,5),(17,3),(7,1),(1,0),(11,33),(7,15),(3,21),(5,30),(3,6),(1,12),(0,18)] (a4 (b4 m7)) r9
lemma aM:H 32212256670 F 7:=U (M':=3933135) (A':=F) [(18,21),(18,20),(18,19),(21,34),(20,33),(19,32),(18,31),(6,10),(0,4)] (a5 (b4 m7)) l8
lemma W7:H 9853285 F 6:=U (M':=11799405) (A':=F) [(17,9),(9,21),(9,14),(8,23),(5,6),(3,12),(2,18)] (a4 (b3 m8)) l7
lemma aN:H 10385895 F 8:=a8 Vd (G W1 (G W7 (G E0 (G v6 (G q3 (G e4 (G D8 a1))))))) Xq
lemma aO:H 14110773 F 6:=U (M':=7720989) (A':=F) [(21,23),(15,17),(3,5)] (a5 (b3 m8)) t1
lemma aP:H 13847860 F 5:=U (M':=15978240) (A':=F) [(17,22),(11,20),(10,14),(5,21),(4,15),(2,9)] (a4 (b6 m8)) Au
lemma aQ:H 14114165 F 7:=a8 Ve (G W7 (G aO (G aP a1))) Xr
lemma aR:H 14646775 F 9:=a8 Vf (G aN (G aQ (G Bf (G Be (G g3 (G D3 (G A0 a1))))))) Xs
lemma aS:H 59070221815 F 9:=U (M':=14646775) (A':=F) [(17,35),(16,34),(14,32),(13,31),(12,30)] (a5 (b6 m8)) aR
lemma aT:H 46182170667 F 6:=U (M':=10226151) (A':=F) [(2,5),(5,0),(0,1),(1,20),(1,23),(20,35),(18,19),(2,33),(5,31),(0,30),(1,21),(5,8),(2,11),(2,3),(1,6),(0,7)] (a4 (b7 m8)) v6
lemma aU:H 37580966115 F 5:=U (M':=145635) (A':=F) [(17,35),(13,31),(12,30)] (a5 (b7 m8)) e4
lemma aV:H 11811160779 F 5:=U (M':=145635) (A':=F) [(11,33),(7,31),(6,30),(11,9),(9,17),(7,13),(6,12),(3,5)] (a4 (b4 m8)) e4
lemma aW:H 37590138915 F 5:=U (M':=79059) (A':=F) [(1,12),(0,16),(4,13),(16,35),(13,31),(12,30),(1,23),(0,19),(4,18),(4,6),(4,5),(1,10),(0,7)] (a5 (b4 m8)) g3
lemma aX:H 46182173419 F 8:=a8 Vg (G aT (G W3 (G E7 (G E6 (G aU (G aV (G Ay (G E2 (G aW (G E3 a1)))))))))) Xt
lemma aY:H 41886154791 F 7:=U (M':=3933135) (A':=F) [(9,8),(8,7),(7,6),(6,21),(21,35),(9,32),(8,31),(7,30),(6,23),(3,5)] (a4 (b3 m9)) l8
lemma Ik:X 67662254079 (B 4063) 11 []:=e6 Nv (G As (G (a3 4063 (a2 z7)) (G (a3 4063 (a2 E8)) (G lG (G lJ (G (a3 4063 (a2 Az)) (G lL a1))))))) Gz
lemma Il:X 67662254079 (B 4087) 11 [67645734912]:=e6 Nw (G aB (G (a3 4087 (a2 z7)) (G (a3 4087 (a2 E8)) (G (a3 4087 (a2 l8)) (G (a3 4087 (a2 W4)) (G (a3 4087 (a2 aJ)) a1)))))) Ha
lemma Im:X 67662254079 (B 4031) 11 [16515072,67645734912]:=e6 Nx (G aL a1) Hb
lemma In:X 67662254079 F 11 [1090785345,16515072,67645734912]:=e6 Ny (G aM (G D1 (G z7 (G aS (G W4 (G E8 (G z4 (G Az (G aX (G aY a1)))))))))) Hc
lemma Io:X 67662254079 F 11 [16515072,67645734912]:=g0 1090785345 (a5 (b3 m9)) Im In
lemma Ip:X 67662254079 F 11 [67645734912]:=g0 16515072 (a4 (b6 m9)) Il Io
lemma Iq:X 67662254079 F 11 []:=g0 67645734912 (a5 (b6 m9)) Ik Ip
lemma f7:H 67662254079 F 11:=q5 Iq
lemma aZ:H 44722028544 F 4:=U (M':=153957) (A':=F) [(11,14),(5,12),(2,6),(17,35),(14,33),(12,30),(11,29),(8,27),(6,24),(5,23),(2,21),(0,18)] (a4 (b7 m9)) D9
lemma D5:H 153354816 F 3:=U (M':=455) (A':=F) [(2,6),(6,0),(0,7),(8,27),(7,24),(6,1),(2,21),(1,18),(0,9)] (a5 (b7 m9)) j3
lemma W8:H 44722031168 (B 3559) 7:=a8 Vh (G (a3 3559 (a2 aZ)) (G (a3 3559 (a2 D5)) a1)) Xu
lemma bA:H 44722031168 (B 2023) 7:=U (M':=44722031168) (A':=(B 3559)) [(27,29),(21,23),(11,33),(9,35),(6,30)] (a4 (b4 m9)) W8
lemma W9:H 60144225792 (B 2023) 6:=U (M':=3408717) (A':=(B 3815)) [(2,0),(2,3),(0,20),(3,18),(20,35),(18,34),(2,8),(0,6),(8,33),(6,23),(3,22),(2,11),(0,10)] (a5 (b4 m9)) v5
lemma bB:H 52626197568 (B 2047) 5:=U (M':=9177315) (A':=(B 4094)) [(0,1),(1,19),(19,35),(18,7),(6,5),(0,23),(7,34),(6,11),(5,30),(1,22),(0,10)] (a4 (b3 k8)) E9
lemma bC:H 62174531136 (B 2023) 9:=a8 Vi (G bA (G W9 (G (c5 (a5 (b3 k8)) bB) a1))) Xv
lemma e9:H 68702703615 F 11:=U (M':=67662254079) (A':=F) [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24)] (a4 (b6 k8)) f7
lemma bD:H 61218459648 (B 4087) 7:=U (M':=7987230) (A':=(B 4094)) [(19,22),(22,21),(21,20),(22,1),(22,4),(21,3),(20,35),(19,34),(3,2),(2,13),(1,33),(13,30),(1,14),(4,23),(3,18),(2,17),(1,12)] (a5 (b6 k8)) z8
lemma bE:H 6657600 (B 4087) 6:=U (M':=79059) (A':=(B 4094)) [(4,1),(4,0),(1,13),(13,22),(0,7),(7,21),(4,18),(1,15),(0,9)] (a4 (b7 k8)) l6
lemma bF:H 26850100800 F 5:=U (M':=145635) (A':=F) [(7,6),(7,11),(11,13),(7,12),(6,17),(17,34),(13,33),(12,30),(11,22),(7,21),(6,5),(5,18),(1,10),(0,9)] (a5 (b7 k8)) e4
lemma bG:H 60144225792 F 5:=U (M':=145635) (A':=F) [(11,7),(11,6),(17,35),(13,34),(12,33),(11,5),(7,23),(6,22),(5,21),(1,10),(0,9)] (a4 (b4 k8)) e4
lemma bH:H 61218463296 (B 4071) 9:=a8 Vj (G (c5 (a5 (b4 k8)) r9) (G (c5 (a4 (b3 n0)) bD) (G (c5 (a5 (b3 n0)) bE) (G (a3 4071 (a2 bF)) (G (a3 4071 (a2 bG)) a1))))) Xw
lemma bI:H 11451072 (B 4087) 7:=U (M':=7987230) (A':=(B 4094)) [(3,23),(3,1),(1,18),(3,4),(18,2),(15,17),(15,13),(13,16),(12,14),(4,21),(3,19),(2,22),(1,20),(4,11),(3,9),(2,7),(1,6)] (a4 (b6 n0)) z8
lemma bJ:H 46182346752 (B 4087) 7:=U (M':=7987230) (A':=(B 4094)) [(19,21),(21,22),(19,20),(19,1),(22,35),(21,3),(20,33),(19,4),(3,2),(2,13),(13,31),(1,30),(13,16),(1,14),(4,23),(3,18),(2,17),(1,12)] (a5 (b6 n0)) z8
lemma bK:H 46182349504 (B 4071) 9:=a8 Vk (G (c5 (a5 (b4 k8)) r9) (G (c5 (a4 (b7 n0)) bI) (G (c5 (a5 (b7 n0)) bJ) (G (a3 4071 (a2 E7)) a1)))) Xx
lemma bL:H 63366479552 (B 4071) 10:=a8 Vl (G bH (G bK a1)) Xy
lemma bM:H 64356335296 (B 4071) 10:=a8 Vm (G bL a1) Xz
lemma bN:H 65431146300 F 8:=U (M':=49404185518) (A':=F) [(32,33),(31,34),(19,21),(23,29),(21,28),(20,27),(19,26),(1,10),(5,11),(1,7),(3,8),(2,9),(1,4)] (a4 (b4 n0)) E5
lemma bO:H 44023582761 F 5:=U (M':=145635) (A':=F) [(7,6),(6,13),(6,17),(13,35),(11,33),(7,30),(6,15),(1,5),(1,3)] (a5 (b4 n0)) e4
lemma bP:H 170601 F 5:=U (M':=145635) (A':=F) [(13,15),(7,9),(1,3)] (a4 (b3 n1)) e4
lemma bQ:H 44023585385 (B 4091) 7:=a8 Vn (G (a3 4091 (a2 bO)) (G (a3 4091 (a2 bP)) a1)) Ya
lemma bR:H 62159588928 (B 3071) 7:=U (M':=44023585385) (A':=(B 4091)) [(5,33),(5,15),(5,3),(3,9),(17,34),(15,29),(9,28),(11,30),(9,12),(9,0),(5,27),(3,24),(0,10)] (a5 (b3 n1)) bQ
lemma bS:H 57797509173 (B 3047) 7:=U (M':=62292233856) (A':=(B 3943)) [(32,11),(30,10),(21,23),(19,22),(23,29),(22,28),(21,26),(19,24),(11,5),(10,4),(9,2),(7,0),(5,33),(4,31),(2,35),(0,34)] (a4 (b6 n1)) F0
lemma bT:H 27262977600 F 5:=U (M':=145635) (A':=F) [(7,6),(7,11),(11,13),(7,12),(6,17),(17,34),(13,33),(12,30),(11,28),(7,27),(6,5),(5,24),(1,10),(0,9)] (a5 (b6 n1)) e4
lemma bU:H 469763868 F 5:=U (M':=145635) (A':=F) [(7,28),(6,27),(11,26),(11,10),(10,1),(7,0),(6,5),(7,9),(6,8),(5,4),(4,13),(1,12),(0,17),(1,3),(0,2)] (a4 (b7 n1)) e4
lemma bV:H 61069069824 F 5:=U (M':=145635) (A':=F) [(11,7),(11,6),(17,35),(13,34),(12,33),(11,5),(7,29),(6,28),(5,27),(1,10),(0,9)] (a5 (b7 n1)) e4
lemma bW:H 66521665405 (B 3047) 10:=a8 Vo (G (a3 3047 (a2 bN)) (G (c5 (a4 (b4 n1)) bR) (G bS (G (a3 3047 (a2 bT)) (G (a3 3047 (a2 bU)) (G (a3 3047 (a2 bV)) a1)))))) Yb
lemma bX:H 66537656189 (B 3047) 10:=a8 Vp (G bW a1) Yc
lemma bY:H 33294250015 (B 3047) 10:=a8 Vq (G Bc a1) Yd
lemma bZ:H 33806217247 (B 3047) 10:=U (M':=33294250015) (A':=(B 3047)) [(22,28),(21,27),(20,26),(19,25),(18,24)] (a5 (b4 n1)) bY
lemma cA:H 33814343711 (B 3047) 10:=a8 Vr (G bZ a1) Ye
lemma cB:H 503318430 (B 3047) 8:=U (M':=3933135) (A':=(B 4007)) [(18,21),(18,20),(18,19),(21,28),(20,27),(19,26),(18,25),(6,10),(0,4)] (a4 (b3 n2)) q4
lemma cC:H 1863687 (B 4094) 6:=U (M':=79059) (A':=(B 4094)) [(12,13),(13,16),(16,20),(13,7),(12,10),(10,19),(7,18),(6,14),(2,0),(0,4)] (a5 (b3 n2)) l6
lemma X0:H 6123543 (B 4094) 6:=a8 Vs (G cC a1) Yf
lemma cD:H 6923930 (B 3071) 6:=U (M':=6123543) (A':=(B 4094)) [(0,12),(0,21),(18,15),(15,4),(15,16),(0,10),(12,22),(12,9),(10,1),(9,13),(4,19),(4,2),(0,14),(2,7),(1,20),(0,3)] (a4 (b6 n2)) X0
lemma cE:H 7188507 (B 4091) 6:=U (M':=6123543) (A':=(B 4094)) [(20,21),(18,19),(2,15),(4,16),(2,14),(2,3),(1,12),(0,13)] (a5 (b6 n2)) X0
lemma X1:H 6657600 F 5:=U (M':=79059) (A':=F) [(4,1),(4,0),(1,13),(13,22),(0,7),(7,21),(4,18),(1,15),(0,9)] (a4 (b7 n2)) g3
lemma cF:H 7190235 (B 3067) 9:=a8 Vt (G (c5 (a5 (b7 n2)) cD) (G (c5 (a4 (b4 n2)) cE) (G (a3 3067 (a2 X1)) (G (a3 3067 (a2 D2)) (G (a3 3067 (a2 g3)) a1))))) Yg
lemma X2:H 61203287673 (B 3583) 8:=U (M':=44034333248) (A':=(B 4087)) [(17,23),(23,34),(17,10),(10,5),(17,4),(4,3),(10,0),(11,30),(10,12),(0,18),(5,33),(4,15),(3,21),(0,9)] (a5 (b4 n2)) r9
lemma X3:H 7866270 (B 3559) 8:=U (M':=3933135) (A':=(B 3815)) [(20,21),(19,18),(18,22),(1,10),(0,7),(3,8),(2,9),(1,6),(0,4)] (a4 (b3 n3)) x5
lemma cG:H 9850917 (B 2047) 6:=U (M':=145635) (A':=(B 4094)) [(5,17),(17,0),(0,23),(11,20),(5,18),(6,14),(5,1),(1,7),(1,2),(0,13)] (a5 (b3 n3)) q2
lemma X4:H 11717420 F 6:=U (M':=11799405) (A':=F) [(17,18),(0,6),(11,20),(6,15),(5,21),(2,9),(0,14)] (a4 (b6 n3)) l7
lemma cH:H 3461133 (B 3815) 6:=U (M':=3408717) (A':=(B 3815)) [(9,15),(8,14),(6,12)] (a5 (b6 n3)) v5
lemma X5:H 11983680 (B 4087) 7:=U (M':=12061614) (A':=(B 4094)) [(3,1),(1,5),(5,18),(18,2),(5,9),(5,7),(3,11),(2,8),(11,21),(9,19),(8,23),(7,17),(1,20),(5,15),(3,14),(2,12),(1,6)] (a4 (b7 n3)) Ax
lemma cI:H 11537196 (B 3839) 5:=U (M':=11537196) (A':=(B 4094)) [(11,21),(5,20),(3,8)] (a5 (b7 n3)) z6
lemma cJ:H 11714604 (B 3839) 5:=U (M':=9963942) (A':=(B 4094)) [(11,21),(11,19),(7,1),(11,17),(1,15),(7,14),(5,20),(1,8),(1,3)] (a4 (b4 n3)) z9
lemma cK:H 11717420 (B 3815) 7:=a8 Vu (G (c5 (a5 (b4 n3)) cI) (G (c5 (a4 (b3 n4)) cJ) a1)) Yh
lemma cL:H 9850917 (B 3815) 6:=U (M':=3408717) (A':=(B 3815)) [(21,23),(9,17),(8,14),(6,12),(3,5)] (a5 (b3 n4)) v5
lemma cM:H 10918464 (B 4007) 7:=U (M':=39738146853) (A':=(B 2015)) [(21,17),(21,15),(15,32),(21,30),(17,35),(17,2),(15,0),(12,5),(5,20),(2,18),(0,23),(5,11),(2,9),(0,6)] (a4 (b6 n4)) f1
lemma X6:H 3461952 (B 4087) 5:=U (M':=9963942) (A':=(B 4094)) [(21,1),(1,18),(18,2),(1,19),(2,23),(5,20),(1,15),(2,7),(1,11),(7,14),(1,8),(5,12),(2,9),(1,6)] (a5 (b6 n4)) z9
lemma cN:H 11980845 F 6:=U (M':=162279) (A':=F) [(8,6),(8,11),(6,0),(0,23),(11,21),(8,20),(7,18),(6,15),(5,14),(1,12),(2,17),(1,3),(0,13)] (a4 (b7 n4)) E0
lemma Ir:X 11983725 (B 2023) 9 []:=e6 Nz (G (c5 (a5 (b7 n4)) D4) (G (c5 (a4 (b4 n4)) cG) (G (a3 2023 (a2 X4)) (G (a3 2023 (a2 l7)) (G (c5 (a5 (b4 n4)) C9) a1))))) Hd
lemma Is:X 11983725 (B 3815) 9 [34905131040]:=e6 Oa (G cH (G v5 (G (c5 (a4 (b3 n5)) X5) (G cK (G cL a1))))) He
lemma It:X 11983725 (B 4007) 9 [4363141380,34905131040]:=e6 Ob (G cM a1) Hf
lemma Iu:X 11983725 (B 4071) 9 [1090785345,4363141380,34905131040]:=e6 Oc (G (c5 (a5 (b3 n5)) D4) (G (a3 4071 (a2 X4)) (G (a3 4071 (a2 Bd)) (G (a3 4071 (a2 x4)) (G (c5 (a4 (b6 n5)) X5) (G (c5 (a5 (b6 n5)) X6) (G (a3 4071 (a2 cN)) (G (a3 4071 (a2 l7)) (G (c5 (a4 (b3 l3)) C9) (G (a3 4071 (a2 W2)) a1)))))))))) Hg
lemma Iv:X 11983725 (B 4071) 9 [4363141380,34905131040]:=g0 1090785345 (a4 (b7 n5)) It Iu
lemma Iw:X 11983725 (B 4071) 9 [34905131040]:=g0 4363141380 (a5 (b7 n5)) Is Iv
lemma Ix:X 11983725 (B 4071) 9 []:=g0 34905131040 (a4 (b4 n5)) Ir Iw
lemma D6:H 11983725 (B 4071) 9:=q5 Ix
lemma X7:H 48330362925 (B 4071) 9:=U (M':=11983725) (A':=(B 4071)) [(9,11),(21,23),(15,17),(11,35),(9,33),(8,32),(6,30),(3,5)] (a5 (b4 n5)) D6
lemma cO:H 408946176 F 3:=U (M':=455) (A':=F) [(2,8),(2,0),(2,6),(0,7),(8,28),(7,27),(6,22),(2,21),(1,10),(0,9)] (a4 (b3 n6)) j3
lemma X8:H 153391104 F 3:=U (M':=455) (A':=F) [(2,0),(0,7),(0,1),(8,27),(7,24),(6,21),(2,18),(1,15),(0,12)] (a5 (b3 n6)) j3
lemma cP:H 426088000 (B 3559) 7:=a8 Vv (G (a3 3559 (a2 D5)) (G (a3 3559 (a2 cO)) (G (a3 3559 (a2 X8)) a1))) Yi
lemma cQ:H 419534400 (B 3583) 6:=U (M':=79059) (A':=(B 4094)) [(1,7),(1,4),(13,28),(10,12),(7,27),(4,24),(1,15),(0,9)] (a4 (b6 n6)) l6
lemma cR:H 116508 (B 3583) 6:=U (M':=79059) (A':=(B 4094)) [(4,15),(10,14),(10,12),(0,9),(6,8),(4,13),(0,7),(1,3),(0,2)] (a5 (b6 n6)) l6
lemma cS:H 218157069 (B 4091) 6:=U (M':=145635) (A':=(B 4094)) [(11,7),(6,27),(7,0),(6,5),(0,26),(5,1),(11,24),(7,15),(6,14),(5,3),(3,12),(1,17),(1,2),(0,13)] (a4 (b7 n6)) q2
lemma cT:H 104025 (B 3583) 6:=U (M':=79059) (A':=(B 4094)) [(4,15),(10,12),(0,9),(4,13),(1,3),(0,7)] (a5 (b7 n6)) l6
lemma cU:H 503318430 (B 3815) 8:=U (M':=3933135) (A':=(B 3815)) [(18,21),(18,20),(18,19),(21,28),(20,27),(19,26),(18,25),(6,10),(0,4)] (a4 (b4 n6)) x5
lemma X9:H 7456512 (B 4087) 5:=U (M':=9177315) (A':=(B 4094)) [(22,0),(0,5),(1,21),(0,20),(0,18),(1,19),(5,23),(0,16),(5,6),(1,7),(0,11),(7,15),(6,14),(5,10),(1,9),(0,8)] (a5 (b4 n6)) E9
lemma cV:H 7722816 (B 3815) 8:=a8 Vw (G (c5 (a4 (b3 n7)) X9) (G (c5 (a5 (b3 n7)) X6) a1)) Yj
lemma cW:H 3993615 (B 3815) 8:=U (M':=3933135) (A':=(B 3815)) [(9,15),(8,14),(7,13),(6,12)] (a4 (b6 n7)) x5
lemma Y0:H 8253471 (B 3815) 9:=a8 Vx (G cW a1) Yk
lemma cX:H 922972215 (B 3815) 9:=U (M':=8253471) (A':=(B 3815)) [(21,22),(22,29),(21,28),(20,26),(19,25),(18,24),(15,17),(3,5)] (a5 (b6 n7)) Y0
lemma cY:H 49392126894 (B 3839) 8:=U (M':=44034333248) (A':=(B 4087)) [(23,17),(17,32),(23,31),(17,5),(7,3),(3,2),(11,33),(8,21),(7,15),(3,1),(5,30),(3,6),(2,18),(1,12)] (a4 (b7 n7)) r9
lemma cZ:H 654471207 (B 3943) 8:=U (M':=3933135) (A':=(B 4007)) [(20,21),(18,19),(21,29),(20,26),(19,25),(18,24),(2,17),(3,14),(0,13),(1,12),(3,8),(3,5),(2,9),(1,6),(0,7)] (a5 (b7 n7)) q4
lemma dA:H 7866270 (B 3943) 8:=U (M':=3933135) (A':=(B 4007)) [(20,21),(19,18),(18,22),(1,10),(0,7),(3,8),(2,9),(1,6),(0,4)] (a4 (b4 n7)) q4
lemma dB:H 46182173376 (B 3943) 8:=a8 Vy (G Bb a1) Yl
lemma dC:H 562434048 F 3:=U (M':=455) (A':=F) [(2,0),(0,7),(0,1),(8,29),(7,24),(6,23),(2,18),(1,17),(0,12)] (a5 (b4 n7)) j3
lemma Y1:H 698784320 (B 4007) 7:=a8 Vz (G (a3 4007 (a2 X8)) (G (a3 4007 (a2 D5)) (G (a3 4007 (a2 dC)) a1))) Ym
lemma dD:H 44722196480 (B 4007) 7:=U (M':=698784320) (A':=(B 4007)) [(9,11),(27,29),(21,23),(15,17),(11,35),(9,33),(6,30)] (a4 (b3 n8)) Y1
lemma dE:H 654471207 (B 4007) 8:=U (M':=3933135) (A':=(B 4007)) [(21,29),(20,26),(19,25),(18,24),(9,17),(8,14),(7,13),(6,12),(3,5)] (a5 (b3 n8)) q4
lemma dF:H 3993615 (B 4007) 8:=U (M':=3933135) (A':=(B 4007)) [(9,15),(8,14),(7,13),(6,12)] (a4 (b6 n8)) q4
lemma dG:H 44711451200 (B 4079) 8:=U (M':=44034333248) (A':=(B 4087)) [(23,29),(21,27),(18,24)] (a5 (b6 n8)) r9
lemma dH:H 3993615 F 7:=U (M':=3933135) (A':=F) [(9,15),(8,14),(7,13),(6,12)] (a4 (b7 n8)) l8
lemma dI:H 8253471 (B 4071) 8:=a8 Wa (G (a3 4071 (a2 dH)) (G (a3 4071 (a2 W6)) (G (a3 4071 (a2 t1)) a1))) Yn
lemma dJ:H 7190235 (B 4091) 8:=a8 Wb (G Aw (G (a3 4091 (a2 X1)) (G (a3 4091 (a2 D2)) (G (a3 4091 (a2 g3)) a1)))) Yo
lemma dK:H 7190235 (B 4071) 8:=U (M':=7190235) (A':=(B 4091)) [(16,19),(15,18),(13,22),(12,21),(4,7),(3,6),(1,10),(0,9)] (a5 (b7 n8)) dJ
lemma dL:H 7722816 (B 4087) 7:=U (M':=10226151) (A':=(B 4094)) [(22,0),(0,1),(1,5),(0,21),(1,2),(1,18),(0,19),(5,23),(2,20),(1,16),(1,6),(0,7),(6,11),(7,15),(6,8),(5,14),(2,12),(1,10),(0,9)] (a4 (b4 n8)) Ba
lemma dM:H 6125015 F 7:=a8 Wc (G A0 (G g3 (G q3 (G D3 a1)))) Yp
lemma dN:H 7079643 F 6:=U (M':=112347) (A':=F) [(15,12),(12,16),(12,13),(16,22),(15,21),(13,19),(12,18),(0,4),(3,1),(4,9),(3,6),(1,10),(0,7)] (a5 (b4 n8)) W5
lemma dO:H 8255455 (B 4071) 10:=a8 Wd (G dI (G dK (G (c5 (a4 (b3 n9)) dL) (G (a3 4071 (a2 dM)) (G (a3 4071 (a2 l8)) (G (a3 4071 (a2 z4)) (G (a3 4071 (a2 dN)) (G (a3 4071 (a2 t1)) (G (c5 (a5 (b3 n9)) X9) (G (a3 4071 (a2 x4)) (G (a3 4071 (a2 q3)) a1))))))))))) Yq
lemma Y2:H 16256958 F 8:=U (M':=12323823) (A':=F) [(18,22),(6,10),(0,4)] (a4 (b6 n9)) D1
lemma dP:H 40812150822 (B 2023) 6:=U (M':=3408717) (A':=(B 3815)) [(2,3),(2,0),(3,20),(20,35),(20,21),(0,18),(18,32),(2,31),(3,23),(0,19),(3,8),(3,5),(2,9),(0,6),(0,1)] (a5 (b6 n9)) v5
lemma dQ:H 15732540 F 6:=U (M':=11799405) (A':=F) [(18,22),(6,10),(0,4)] (a4 (b7 n9)) l7
lemma dR:H 57996217782 (B 4071) 8:=U (M':=14380470) (A':=(B 4071)) [(17,35),(16,34),(14,32),(13,31)] (a5 (b7 n9)) C8
lemma dS:H 62292233914 (B 4071) 8:=U (M':=14380470) (A':=(B 4071)) [(17,13),(14,16),(13,20),(20,35),(19,22),(17,34),(16,33),(14,31),(13,21),(2,9),(5,11),(4,7),(2,8),(2,3),(1,10)] (a4 (b4 n9)) C8
lemma dT:H 57996214326 F 6:=U (M':=7720989) (A':=F) [(2,4),(4,3),(2,0),(3,20),(20,35),(20,21),(0,18),(18,34),(4,32),(2,31),(3,23),(0,19),(3,14),(4,16),(3,5),(2,15),(0,12),(0,1)] (a5 (b4 n9)) t1
lemma dU:H 7341852 F 5:=U (M':=145635) (A':=F) [(7,22),(6,21),(11,20),(11,10),(10,1),(7,0),(6,5),(7,9),(6,8),(5,4),(4,13),(1,12),(0,17),(1,3),(0,2)] (a4 (b3 o1)) e4
lemma dV:H 62292233856 F 6:=U (M':=7720989) (A':=F) [(0,3),(2,4),(4,20),(3,18),(20,35),(3,22),(18,34),(0,33),(2,31),(4,23),(3,19),(4,14),(3,12),(2,15),(0,16),(4,11),(3,10),(2,9),(0,7)] (a5 (b3 o1)) t1
lemma Iy:X 66588250046 (B 3559) 10 []:=e6 Od (G X3 a1) Hh
lemma Iz:X 66588250046 (B 2023) 10 [8726282760]:=e6 Oe (G (a3 2023 (a2 Y2)) (G dP (G W9 (G (a3 2023 (a2 dQ)) (G (a3 2023 (a2 E1)) a1))))) Hi
lemma Ja:X 66588250046 (B 4071) 10 [34905131040,8726282760]:=e6 Of (G dR (G (a3 4071 (a2 z4)) (G (a3 4071 (a2 z7)) (G (a3 4071 (a2 E5)) (G dS (G (a3 4071 (a2 dT)) (G (a3 4071 (a2 Y2)) (G (a3 4071 (a2 A0)) (G (a3 4071 (a2 dU)) (G (a3 4071 (a2 E4)) (G (a3 4071 (a2 At)) (G (a3 4071 (a2 dV)) (G (a3 4071 (a2 Av)) a1))))))))))))) Hj
lemma Jb:X 66588250046 (B 4071) 10 [8726282760]:=g0 34905131040 (a4 (b6 o1)) Iz Ja
lemma Jc:X 66588250046 (B 4071) 10 []:=g0 8726282760 (a5 (b6 o1)) Iy Jb
lemma dW:H 66588250046 (B 4071) 10:=q5 Jc
lemma dX:H 67612184510 (B 4071) 10:=U (M':=66588250046) (A':=(B 4071)) [(23,29),(22,28),(21,27),(20,26),(19,25)] (a4 (b7 o1)) dW
lemma dY:H 755161965 (B 4071) 9:=U (M':=11983725) (A':=(B 4071)) [(23,29),(21,27),(20,26),(18,24)] (a5 (b7 o1)) D6
lemma Rb:X 68719476735 (B 2015) 13 (B 2015):=b5 Lk (G (a3 2015 (a2 f7)) a1) On
lemma Rc:X 68719476735 (B 2023) 13 (B 2023):=b5 Ll (G bC a1) Oo
lemma Rd:X 68719476735 (B 2031) 13 (B 2031):=b5 Lm (G (a3 2031 (a2 e9)) a1) Op
lemma Re:X 68719476735 (B 2039) 13 (B 2039):=b5 Ln (G (a3 2039 (a2 f7)) a1) Oq
lemma Rf:X 68719476735 (B 2043) 13 (B 2043):=b5 Lo (G (c5 (a4 (b4 o1)) v4) a1) Os
lemma Rg:X 68719476735 (B 2045) 13 (B 2045):=b5 Lp (G (a3 2045 (a2 e9)) a1) Ot
lemma Rh:X 68719476735 (B 2046) 13 (B 2046):=b5 Lq (G (a3 2046 (a2 e9)) a1) Ou
lemma Ri:X 68719476735 (B 2047) 13 (B 2047):=b5 Lr (G (a3 2047 (a2 f7)) a1) Ov
lemma Rj:X 68719476735 (B 3039) 13 (B 3039):=b5 Ls (G (a3 3039 (a2 f7)) a1) Ow
lemma Rk:X 68719476735 (B 3047) 13 (B 3047):=b5 Lt (G (c5 (a5 (b4 o1)) bM) (G bX (G cA (G cB (G (c5 (a4 (b3 o3)) D0) a1))))) Ox
lemma Rl:X 68719476735 (B 3055) 13 (B 3055):=b5 Lu (G (a3 3055 (a2 e9)) a1) Oy
lemma Rm:X 68719476735 (B 3063) 13 (B 3063):=b5 Lv (G (a3 3063 (a2 f7)) a1) Oz
lemma Rn:X 68719476735 (B 3067) 13 (B 3067):=b5 Lw (G cF a1) Pa
lemma Ro:X 68719476735 (B 3069) 13 (B 3069):=b5 Lx (G (a3 3069 (a2 e9)) a1) Pb
lemma Rp:X 68719476735 (B 3070) 13 (B 3070):=b5 Ly (G (a3 3070 (a2 e9)) a1) Pc
lemma Rq:X 68719476735 (B 3071) 13 (B 3071):=b5 Lz (G (a3 3071 (a2 e9)) a1) Pd
lemma Rr:X 68719476735 (B 3551) 13 (B 3551):=b5 Ma (G (c5 (a5 (b3 o3)) X2) a1) Pe
lemma Rs:X 68719476735 (B 3559) 13 (B 3559):=b5 Mb (G X3 (G (c5 (a4 (b6 o3)) X7) (G cP (G W8 a1)))) Pf
lemma Rt:X 68719476735 (B 3567) 13 (B 3567):=b5 Mc (G (a3 3567 (a2 e9)) a1) Pg
lemma Ru:X 68719476735 (B 3575) 13 (B 3575):=b5 Md (G (c5 (a5 (b6 o3)) r9) a1) Ph
lemma Rv:X 68719476735 (B 3579) 13 (B 3579):=b5 Me (G (c5 (a4 (b7 o3)) cQ) (G (c5 (a5 (b7 o3)) cR) (G (c5 (a4 (b4 o3)) cS) (G (c5 (a5 (b4 o3)) cT) a1)))) Pi
lemma Rw:X 68719476735 (B 3581) 13 (B 3581):=b5 Mf (G (a3 3581 (a2 f7)) a1) Pj
lemma Rx:X 68719476735 (B 3582) 13 (B 3582):=b5 Mg (G (c5 (a4 (b3 o5)) X2) a1) Pk
lemma Ry:X 68719476735 (B 3583) 13 (B 3583):=b5 Mh (G (a3 3583 (a2 e9)) a1) Pl
lemma Rz:X 68719476735 (B 3807) 13 (B 3807):=b5 Mi (G (c5 (a5 (b3 o5)) As) a1) Pm
lemma Sa:X 68719476735 (B 3815) 13 (B 3815):=b5 Mj (G (c5 (a4 (b6 o5)) D6) (G cU (G cV (G Y0 (G cX a1))))) Pn
lemma Sb:X 68719476735 (B 3823) 13 (B 3823):=b5 Mk (G (a3 3823 (a2 e9)) a1) Po
lemma Sc:X 68719476735 (B 3831) 13 (B 3831):=b5 Ml (G (a3 3831 (a2 f7)) a1) Pp
lemma Sd:X 68719476735 (B 3835) 13 (B 3835):=b5 Mm (G (c5 (a5 (b6 o5)) v4) a1) Pq
lemma Se:X 68719476735 (B 3837) 13 (B 3837):=b5 Mn (G (c5 (a4 (b7 o5)) cY) a1) Pr
lemma Sf:X 68719476735 (B 3838) 13 (B 3838):=b5 Mo (G (a3 3838 (a2 e9)) a1) Ps
lemma Sg:X 68719476735 (B 3839) 13 (B 3839):=b5 Mp (G (a3 3839 (a2 e9)) a1) Pt
lemma Sh:X 68719476735 (B 3935) 13 (B 3935):=b5 Mq (G (a3 3935 (a2 f7)) a1) Pu
lemma Si:X 68719476735 (B 3943) 13 (B 3943):=b5 Mr (G cZ (G dA (G dB a1))) Pv
lemma Sj:X 68719476735 (B 3951) 13 (B 3951):=b5 Ms (G (a3 3951 (a2 e9)) a1) Pw
lemma Sk:X 68719476735 (B 3959) 13 (B 3959):=b5 Mt (G (a3 3959 (a2 f7)) a1) Px
lemma Sl:X 68719476735 (B 3963) 13 (B 3963):=b5 Mu (G (c5 (a5 (b7 o5)) v4) a1) Py
lemma Sm:X 68719476735 (B 3965) 13 (B 3965):=b5 Mv (G (a3 3965 (a2 e9)) a1) Pz
lemma Sn:X 68719476735 (B 3966) 13 (B 3966):=b5 Mw (G (a3 3966 (a2 e9)) a1) Qa
lemma So:X 68719476735 (B 3967) 13 (B 3967):=b5 Mx (G (a3 3967 (a2 f7)) a1) Qb
lemma Sp:X 68719476735 (B 3999) 13 (B 3999):=b5 My (G (a3 3999 (a2 f7)) a1) Qc
lemma Sq:X 68719476735 (B 4007) 13 (B 4007):=b5 Mz (G Y1 (G dD (G q4 (G dE (G dF a1))))) Qd
lemma Sr:X 68719476735 (B 4015) 13 (B 4015):=b5 Na (G (a3 4015 (a2 e9)) a1) Qe
lemma Ss:X 68719476735 (B 4023) 13 (B 4023):=b5 Nb (G (a3 4023 (a2 f7)) a1) Qf
lemma Su:X 68719476735 (B 4027) 13 (B 4027):=b5 Nc (G (c5 (a4 (b4 o5)) v4) a1) Qg
lemma Sv:X 68719476735 (B 4029) 13 (B 4029):=b5 Nd (G (a3 4029 (a2 f7)) a1) Qh
lemma Sw:X 68719476735 (B 4030) 13 (B 4030):=b5 Nf (G (a3 4030 (a2 e9)) a1) Qi
lemma Sx:X 68719476735 (B 4031) 13 (B 4031):=b5 Ng (G (a3 4031 (a2 e9)) a1) Qj
lemma Sy:X 68719476735 (B 4063) 13 (B 4063):=b5 Nh (G (a3 4063 (a2 e9)) a1) Qk
lemma Sz:X 68719476735 (B 4071) 13 (B 4071):=Bn (k:=10) Ni (G (c5 (a5 (b4 o5)) dG) (G dO (G dX (G D0 (G X7 (G dY a1)))))) Ez Ql
lemma Ta:X 68719476735 (B 4079) 13 (B 4079):=b5 Nj (G (a3 4079 (a2 e9)) a1) Qm
lemma Tb:X 68719476735 (B 4087) 13 (B 4087):=b5 Nk (G (a3 4087 (a2 f7)) a1) Qn
lemma Tc:X 68719476735 (B 4091) 13 (B 4091):=b5 Nl (G v4 a1) Qo
lemma Td:X 68719476735 (B 4093) 13 (B 4093):=b5 Nm (G (a3 4093 (a2 e9)) a1) Qp
lemma Te:X 68719476735 (B 4094) 13 (B 4094):=b5 Nn (G (a3 4094 (a2 f7)) a1) Qq
lemma Tf:X 68719476735 (B 4095) 13 (B 4095):=b5 No (G f7 a1) Qr
abbrev J2:List ℕ:=[2015,2023,2031,2039,2043,2045,2046,2047,3039,3047,3055,3063,3067,3069,3070,3071,3551,3559,3567,3575,3579,3581,3582,3583,3807,3815,3823,3831,3835,3837,3838,3839,3935,3943,3951,3959,3963,3965,3966,3967,3999,4007,4015,4023,4027,4029,4030,4031,4063,4071,4079,4087,4091,4093,4094,4095]
abbrev Ej:List E:=V 68719476735 14708399466 [] F
abbrev Dz:List (List E):=Ej.sublists.filter (fun l=>d5 68719476735 [] l&&Y 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:Dz.all (fun l=>J2.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cy:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Ch {m:ℕ} (h:X 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g1 (b2 68719476735) (d0 68719476735) 14708399466 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cy x (H5 F m x hx)
  simpa [Bool.and_eq_true,e3,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dv
  (every:∀ m ∈ J2,X 68719476735 (B m) 13 (B m)):y1 68719476735 13:=by
 apply a2
 apply q5
 have chk:Z 68719476735 14708399466 54011077269 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dc (B0 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Do l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ch (every m hm) zs hz hp
lemma Dq:y1 68719476735 13:=Dv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rb (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rc (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rd (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Re (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rf (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rg (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rh (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ri (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rj (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rk (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rs (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rt (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ru (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rw (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rx (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ry (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rz (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sa (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sb (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sc (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sd (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Se (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sf (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sg (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sh (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Si (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sj (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sk (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sl (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sm (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sn (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) So (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sp (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sq (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sr (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ss (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Su (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sw (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sx (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sy (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Sz (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ta (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Tb (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Tc (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Td (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Te (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Tf a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,C2 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(14708399466:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d7 d1 (D7 d1) (c1 l4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Eo i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c1 l4 i=0
      . exact Or.inl hx0
      . by_cases hx1:c1 l4 i=d1
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ds M0 (Nat.le_of_not_lt h))
 have hfin:c1 (w9 C.gates l4) C.output=e1:=by
  rw [← En,c1,Dx,List.map_map]
  congr 1;unfold l4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h9).length<=(if true then 1 else 0):=by
  rw [← By C]
  exact hnc
 have hb:=H3 (Dy C.gates hF A9.1 A9.2.1 true 12 l4 (D7 d1) hnc' M0 Oj hinv C.output hfin) hs
 rw [← A9.2.2] at hb
 exact Dq hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Tq (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (14708399466:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125011__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def C4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,8]⟩,⟨.or,[6,11]⟩,⟨.or,[1,12]⟩,⟨.or,[0,9]⟩,⟨.or,[3,4]⟩,⟨.and,[13,16]⟩,⟨.or,[15,17]⟩,⟨.or,[14,18]⟩,⟨.or,[2,10]⟩,⟨.or,[7,18]⟩,⟨.or,[14,20]⟩,⟨.and,[21,22]⟩,⟨.not,[23]⟩,⟨.and,[19,24]⟩],25⟩
theorem Tl:PEqualNP.MetaComplexity.FanInTwo C4:=by
 intro g hg
 simp only [C4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125011__k14_aux
open PEqualNP.Outside.V_meta_125011__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125011__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨C4, Tl, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Tq C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
