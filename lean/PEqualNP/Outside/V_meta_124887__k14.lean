import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124887__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Qb (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Ey (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Qb bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i5:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Ey bop uop s z s'/\i5 zs s'
variable {bop uop goal}
theorem k9 {zs:List α} {s:Finset α} (h:i5 bop uop goal zs s) :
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
theorem E9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:i5 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem A9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i5 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def t9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\t9 xs ys)
 | _,_=>False
lemma Bx (pfx:List ℕ) {xs ys:List ℕ} (h:t9 xs ys) :
  t9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Cy:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ t9 ys xs:=by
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
theorem v7 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem l5 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ee {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem u9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma B9 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma d4 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u3 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma x8 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g2 (x:ℕ):a7 x 0=x % 64:=by rw [x8];simp
lemma g1 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [x8,x8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m5 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma v6 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [g2] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g1] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g2,g2,g2,hmod]
    | succ l=>rw [g1,g1,g1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64<=x % 64:=by simpa [g2] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [g1] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64<=a % 64:=by simpa [g2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g2,g2,g2,hmod]
  | succ l=>rw [g1,g1,g1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def j4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j4 K rest
lemma r6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f6 L=f6 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f6]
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
  unfold f6
  have hm:(32+64*f6 L) % 64=32:=by omega
  have hd:(32+64*f6 L)/64=f6 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g2];exact h0
    | succ l=>rw [g1];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F5 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g1]
     have hdiv:((32+K - p.2)+64*j4 K rest)/64=j4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma u8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma C0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma B6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Da {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Db {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q2 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma y1 (M a b:ℕ):b4 M a b=b4 M b a:=by
 simp [b4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma g8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v5 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma F8 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d5 M' av (a&&&M')) (hb:d5 M' av (b&&&M'))
  (hz:z ∈ b4 M a b) :
  d5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b4 M' a' b'):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g3] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g3];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [g8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma F9 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d5 M' av (a&&&M')) (hz:z ∈ c9 M a) :
  d5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c9 M' a'):=by
 simp only [c9,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [v5 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c6 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i0 (M' w:ℕ):c6 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c6;simp
end MaskOps
section Encoding
def m2:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m2 l
theorem B4 (l:List Bool) (i:ℕ):(m2 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m2]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m2,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m2];cases b
   . simp
   . simp;omega
def e7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m2 (pairs.map fun pq=>w.testBit pq.1)
def e8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m2 (pairs.map fun pq=>w.testBit pq.2)
lemma G5 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e7,B4,G5]
lemma i1 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [e8,B4,G5]
lemma Ez (pairs:List (ℕ×ℕ)) (a b:ℕ):e7 pairs (a&&&b)=e7 pairs a&&&e7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i2,i2,i2]
 split_ifs <;> simp
lemma Gn (pairs:List (ℕ×ℕ)) (a b:ℕ):e7 pairs (a|||b)=e7 pairs a|||e7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i2,i2,i2]
 split_ifs <;> simp
lemma Ew (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a&&&b)=e8 pairs a&&&e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i1,i1,i1]
 split_ifs <;> simp
lemma Gg (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a|||b)=e8 pairs a|||e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i1,i1,i1]
 split_ifs <;> simp
lemma Fa {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e7 pairs (M^^^a)=(2^pairs.length - 1)^^^e7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i2,i2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ex {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  e8 pairs (M^^^a)=(2^pairs.length - 1)^^^e8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i1,i1]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma G8 (M target:ℕ) (cells:List ℕ) :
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
structure m3 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d1 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x2 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k4 (n:ℕ) (f:ℕ->Bool):d1 n f=f n:=by cases n <;> rfl
theorem Qa {α:Type} (n:ℕ) (f:ℕ->α):x2 n f=f n:=by cases n <;> rfl
def c4 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e6 (x y:Bool):c4 x y=(x||y):=by cases x <;> rfl
def q1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def q8 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fd (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q1 ls a b s=true:=by
 unfold q1;simp only [g5]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Eo (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):q8 ls a s=true:=by
 unfold q8;simp only [g5]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c7 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b3 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c7 d w) ih) ws
theorem q4 (d:Bool):b3 d []=0:=rfl
theorem g9 (d:Bool) (w:E) (ws:List E):b3 d (w::ws)=(c7 d w)|||b3 d ws:=rfl
theorem H2 (d:Bool) (l1 l2:List E):b3 d (l1++l2)=b3 d l1|||b3 d l2:=by
 induction l1 with
 | nil=>simp [q4]
 | cons x xs ih=>simp [g9,ih,Nat.or_assoc]
theorem x6 (d:Bool) (ws:List E) (r:ℕ) :
  (b3 d ws).testBit r=ws.any (fun w=>(c7 d w).testBit r):=by
 induction ws with
 | nil=>simp [q4]
 | cons w ws ih=>simp [g9,ih]
def t0 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b9 sA=>Nat.beq (Nat.lor b9 sA) m60)
  (fun w tl ih =>
   x2 (Nat.land w.hi w.s1) (fun wA =>
   x2 (b3 true tl) (fun suf =>
   fun b9 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d1 (Nat.lor b9 w.s0) (fun r1 =>
      d1 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c4
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60))
        (Nat.beq r1 b9))))
     true (Nat.beq (Nat.lor b9 sA) m60))))
  ws
def t4 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t0 m60 ws 0 0) true (Nat.beq (b3 false ws) m60)
def C7 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Go (z:ℕ) (ws:List E):C7 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (C7 z xs) true (Nat.beq z x.tt)=_
  rw [g5,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i7 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (C7 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem G6 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i7 cell z ws=true:=by
 unfold i7;simp only [g5,Go]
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
def w5 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem L3 (xs:List E):∀ acc k,w5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change w5 xs (x::acc) k=_;rw [ih];simp
def h8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem H6 (target:ℕ) (ws:List E):h8 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [h8];rfl
  | cons _ _=>simp [h8]
def j8 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q7 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d1 (Nat.land a.tt b.tt) fun ab =>
     d1 (Nat.lor a.tt b.tt) fun aob =>
      c4 (Nat.beq a.tt target)
      (c4 (Nat.beq b.tt target)
      (c4 (Nat.beq ab target)
      (c4 (Nat.beq aob target)
      (c4 (Nat.beq ab ngoal)
      (c4 (Nat.beq aob ngoal)
       (d1 (Nat.xor cell a.tt) fun na =>
       d1 (Nat.xor cell b.tt) fun nb =>
        c4 (Nat.beq (Nat.land na b.tt) target)
        (c4 (Nat.beq (Nat.lor na b.tt) target)
        (c4 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       c4 (Nat.beq a.tt target)
       (c4 (Nat.beq b.tt target)
       (c4 (Nat.beq c.tt target)
       (c4 (Nat.beq (Nat.land ab c.tt) target)
       (c4 (Nat.beq (Nat.lor aob c.tt) target)
       (c4 (Nat.beq (Nat.lor ab c.tt) target)
       (c4 (Nat.beq (Nat.land aob c.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def u5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K7 (ws:List E):u5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change u5 _+1=_+1;rw [ih]
def t8 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (t4 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b3 false c) m60))
  chkT
def R7 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d1 (Nat.xor zlo zhi) fun zs1 =>
  d1 (Nat.land zlo zs1) fun zs0 =>
  d1 (Nat.lor (Nat.lor pmCut (b3 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  w5 mid post fun m=>w5 pre m fun r =>
   c4
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (t8 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t8 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t8 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (t8 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def R8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d1 (Nat.lor x y) fun zc =>
 d1 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R7 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R8 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q1 ls a.tt b.tt tt)
def y3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d1 (c7 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def w3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d1 (c7 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (y3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j0 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def o4 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m3 :=
 if chkT then (if Nat.beq (b3 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if t4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Du (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  t8 m60 chkT chkS next ls pz c=(o4 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold t8 o4;simp only [g5]
 cases chkT <;> cases chkS <;> cases Nat.beq (b3 false c) m60 <;> cases t4 m60 c <;> simp
def i8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m3 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q1 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i7 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b3 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o4 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o4 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o4 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o4 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m3
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c7 d b
  let r:=j0 pre mid post
  i8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  i8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m9 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m3
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c7 d a
  m9 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i3 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (i8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j0 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u4 R8 R7 i8 j0
 simp only [k4,g5,L3,e6,Du]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i7 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B3,hd,Bool.and_assoc]
 . cases q1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i7 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B3,hd,Bool.and_assoc]
theorem Ed (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   y3 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m9 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d1 (c7 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k4,g5,g5,ih,K5,K5]
  simp only [m9,List.any_append]
  cases (i8 cell m60 guard d maxNext sz ls pz ws a b sa (c7 d b) pmCut (j0 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (i8 cell m60 guard d maxNext sz ls pz ws a b sa (c7 d b) pmCut (j0 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   w3 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i3 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d1 (c7 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w3 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (y3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k4,g5,ih,Ed]
  simp only [i3,List.any_append]
  cases (m9 cell m60 guard d maxNext sz ls pz ws a (c7 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def U (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (U l)) guard) guard &&
 Nat.beq (b3 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then t4 m60 l else true)
end FastEval
section Soundness
def w1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure c1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e7 pairs w.tt
 hhi:w.hi=e8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) :
  w1 w.c lanes.length (fun l=>c6 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q2 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,v6]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=C0 ha1 hb1
 refine ⟨h1,fun he=>(i0 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i2,i1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i2,i1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i2,i1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ft {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c1 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ez]
 . rw [ha.hhi,hb.hhi,Ew]
 . refine ⟨q2 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g3]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨u8 ha.hb.1,fun l hl=>?_⟩
   rw [m5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g3,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Kq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c1 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gn]
 . rw [ha.hhi,hb.hhi,Gg]
 . refine ⟨u8 ha.ha.1,fun l hl=>?_⟩
   rw [m5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q2 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g8]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Fu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c1 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c1 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fa (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Ex (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i2,i1]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v5 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v5 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Ca {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m5,v6]
 . exact Cl h1 h2 h3 h4
 . exact Cr h1 h2 h3 h4
lemma Er (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fh (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c9,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t1 (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ef (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma r9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:i5 (b4 M) (c9 M) target zs (ws.map E.tt).toFinset) :
  b3 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [x6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=E9 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Er M pairs[r].1 pairs[r].2) (Fh M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v3 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
lemma r7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:i5 (b4 M) (c9 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b3 false ws=2^pairs.length - 1:=by
 have hcard_le:=k9 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [x6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=A9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t1 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m4 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bp {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i5 (b4 M) (c9 M) target zs s->s.card=zs.length ->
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
  have htcard:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=A9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t1 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t1 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t1 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ef M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=A9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t1 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma x9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c1 M pairs lanes w)
  (R S:Finset ℕ) (b9 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b9.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b9 sA) (b3 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d4,d4]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,x6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v3 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v3 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c7 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c7 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c1 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b9 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b9.testBit r=false/\sA.testBit r=false) ->
   t0 (2^pairs.length - 1) ws b9 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b9 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d4];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b9 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (x2 (Nat.land w.hi w.s1) (fun wA=>x2 (b3 true rest) (fun suf =>
   fun b9 sA=>Bool.rec (d1 (Nat.lor b9 w.s0) (fun r1=>d1 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c4
     (Bool.rec false (t0 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t0 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t0 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t0 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b9))))
    true (Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1))))) b9 sA=true
  simp only [Qa,k4,g5]
  by_cases hdone:Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b9 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,m4 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b9.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,e3,x4 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d4,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d4,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d4,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,x4 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b9 w.s0) b9=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b9 w.s0=b9:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d4,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d4,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,x4 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=x9 rest hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d4,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d4,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d4,Nat.testBit_lor,e3,x4 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=x9 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=x9 rest hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=x9 rest hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma A6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:i5 (b4 M) (c9 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  t4 (2^pairs.length - 1) ws=true:=by
 unfold t4;rw [g5]
 by_cases h0:Nat.beq (b3 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=r7 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bp hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bw ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G2 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i5 (b4 M) (c9 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j8 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u9 hnd h
  simp [j8,e6,ha]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j8,e6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j8,e6,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j8,e6,Bool.or_eq_true,Nat.beq_eq,d4];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=u9 hnd hs'
    simp only [c9,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j8,e6,hx,hae]
lemma G3 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i5 (b4 M) (c9 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  q7 M target (M^^^target) ws=true:=by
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
 . have hr1:=G2 hnd h h1
   cases ws with
   | nil=>simp [j8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q7,j8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j8,e6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q7,k4,e6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j8] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e1,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [q7,e6,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [q7,k4,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4,u3]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [q7,k4,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4]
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
def d2 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Ce {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d2 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l3 hwf_w).2 l hl
  simp only [d2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c6 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d2 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Cc {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m3),
   (c ∈ i8 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor accCut (b3 d l1)) (j0 pre (l1.reverse++acc) post) post false \/
    c ∈ i8 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor accCut (b3 d l1)) (j0 pre (l1.reverse++acc) post) post true) ->
   c ∈ m9 cell m60 guard d maxNext sz ls pz ws a (c7 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m9,List.mem_append,List.reverse_nil,q4,d4,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c7 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,g9,d4,Nat.or_assoc] using hc
lemma Cd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m3),
   (c ∈ i8 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (j0 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ i8 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (j0 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i3 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i3,List.mem_append,List.reverse_nil,q4,d4,Nat.or_zero] at hc ⊢
  left;exact Cc l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c7 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,g9,d4,Nat.or_assoc] using hc
lemma G7 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d2 l1 l=d2 l2 l :=
 (hp.map _).sum_eq
def h6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*h6 tt rest
def h7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*h7 tt rest
lemma Cf (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w1 (h6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [h6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h6
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g1]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h6 tt rest)/64 =
       h6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cg (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w1 (h7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [h7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g1]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h7 tt rest)/64 =
       h7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c1 M pairs lanes w) (hlen:ws.length<=63) :
  U ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (U ws) l=d2 ws l/\d2 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [U,d2,x8],by simp [d2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l3 hwf_w
  have hadd:=F2 lanes.length w.c (U rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+U rest) l=a7 w.c l+d2 rest l /\
   a7 w.c l+d2 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def d6:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>d6 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,d6 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,d6 false k (insert z av))
def d9:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>d9 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,d9 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,d9 false u (insert z av0) av)
def I9:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g4 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,I9 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d8:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g4 bop uop false s z s'/\d8 nb zs s') \/
   (nb=true/\∃ s',g4 bop uop true s z s'/\d8 false zs s')
variable {bop uop goal}
theorem G9 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d6 bop uop goal nb k av) (hle:k<=n) :
  d6 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem A7 {k:ℕ} {av:Finset α} (h:d6 bop uop goal false k av) :
  d6 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x5 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d6 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  d6 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem A4 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:d9 bop uop used u av0 av1) (hsub:av2 ⊆ av1):d9 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem F1 {u:ℕ} {av0 av:Finset α} (h:d9 bop uop false u av0 av) :
  d9 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem F7 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:d9 bop uop (!nb) u av0 av) (hb:d6 bop uop goal nb m av) :
  d6 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   d9 bop uop used u av0 av->d6 bop uop goal nb' m av ->
   d6 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x5 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact A7 hsub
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
theorem F0 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:d9 bop uop used u av0 av) :
  d9 bop uop used (u+1) av0 av:=Or.inl h
theorem F3 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:d9 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  d9 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem F4 {u:ℕ} {av0 av:Finset α} (h:d9 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  d9 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Bj {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:d9 bop uop used u av0 s) (hs:g4 bop uop false s z s') :
  d9 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A4 (F3 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Bk {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:d9 bop uop false u av0 s) (hs:g4 bop uop true s z s') :
  d9 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A4 (F4 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem A5 {zs:List α} {s:Finset α} (h:d8 bop uop goal false zs s) :
  d8 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem g7 {nb:Bool} {zs:List α} {s:Finset α}
  (h:d8 bop uop goal nb zs s):i5 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Bi {zs:List α} {s:Finset α}
  (h:d8 bop uop goal false zs s):i5 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem G0 {nb:Bool} {k:ℕ} {av:Finset α} (h:d6 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,d8 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,A5 htr⟩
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
theorem Bo {nb:Bool} {zs:List α} {s:Finset α} (h:d8 bop uop goal nb zs s) :
  d6 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x5 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x5 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def v4 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,I9 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f7:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v4 bop uop false ls s z s'/\f7 nb z zs s') \/
   (nb=true/\∃ s',v4 bop uop true ls s z s'/\f7 false z zs s')
def j2:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g4 bop uop false s0 z sm/\j2 used zs sm s) \/
   (used=true/\∃ sm,g4 bop uop true s0 z sm/\j2 false zs sm s)
variable {bop uop goal}
theorem k8 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:f7 bop uop goal nb ls zs s):d8 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cj {u1 u2:Bool} {s0 s1 e1:Finset ℕ} {z1 z2:ℕ}
  (h1:g4 bop uop u1 s0 z1 s1) (h2:g4 bop uop u2 s1 z2 e1)
  (hnot:¬ v4 bop uop u2 z1 s1 z2 e1) :
  (∃ s' ⊆ s0,g4 bop uop u1 s' z1 e1) \/
  (z2 < z1/\∃ sm,g4 bop uop u2 s0 z2 sm/\g4 bop uop u1 sm z1 e1):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j1,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j1,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j1:=by
  have hm:z1 ∈ A2 ∪ j1:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j1.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j1
 have hr2_eq:j1=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Ck {u1 u2:Bool} {p:List ℕ} {s0 s1 e1:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j2 bop uop u1 p s0 s1) (h2:g4 bop uop u2 s1 z e1) :
  j2 bop uop (u1||u2) (p++[z]) s0 e1:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨e1,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,e1,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Bh {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j2 bop uop used p s0 s1) (h2:d8 bop uop goal nb q s1) :
  d8 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact A5 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:d8 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Bq {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j2 bop uop used p s0 s) :
  d9 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 e1:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   d9 bop uop u_pre u av0 s1->j2 bop uop u_rem p s1 e1 ->
   d9 bop uop (u_pre||u_rem) (u+p.length) av0 e1:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 e1 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 e1 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Bj hr hst
     have res:=ih (u+1) u_pre u_rem sm e1 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Bk hr hst
     have res:=ih (u+1) true false sm e1 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Bn {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j2 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j2 bop uop u_pre L s0 s_prev/\g4 bop uop u1 s_prev z1 s:=by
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
lemma Bz {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d8 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d8 bop uop goal true ys s')->¬ t9 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j2 bop uop used pfx s0 s ->
   d8 bop uop goal (!used) sfx s ->
   f7 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g4 bop uop u2 s z2 s_next ->
    d8 bop uop goal (!(used||u2)) sfx s_next ->
    v4 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    f7 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:v4 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Bn hreach
     rcases Cj hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:d9 bop uop u_pre prev_rev.reverse.length av0 s' :=
        A4 (Bq hs0 hr_prev) hs'sub
       have htr_short:d8 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact A5 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d6 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Bo htr_short
       have hinv_u:d9 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d6 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        F7 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=G0 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:d8 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:d8 bop uop goal true ys s0 :=
        Bh (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:t9 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Bx prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j2 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Ck hdisj2 hreach hst2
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
theorem Cm {k:ℕ} {av0:Finset ℕ} (h:d6 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,f7 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=G0 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d8 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d8 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d8 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Cy t (fun xs=>∃ s ⊆ av0,d8 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Bz hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Bl {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d8 (b4 M) (c9 M) target nb zs s ->
   (∀ w ∈ s,d5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c6 M' w=true)).card<=zs.length /\
    d6 (b4 M') (c9 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c6 M' target=false:=by
   cases h:c6 M' target
   . rfl
   . rcases (i0 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c6 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,d5 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card <=
      (rest.filter (fun w=>c6 M' w=true)).card +
      (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true))
      (rest.filter (fun w=>c6 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true)).card <=
       (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c6 M' a=true->c6 M' b=true->c6 M' z=true:=by
     intro hfa hfb
     rw [i0] at hfa hfb ⊢
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g3]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [g8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c6 M' a=true\/c6 M' b=true\/c6 M' z=true
    . have hz_in:d5 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i0 M' a).mp hfa with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g3,h0];left;simp
           . rw [g8,h0,Nat.zero_or];exact hb_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [g8,h1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i0 M' b).mp hfb with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g3,h0];left;simp
           . rw [g8,h0,Nat.or_zero];exact ha_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g3,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [g8,h1,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i0 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c6 M' a <;> cases hfb:c6 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c6 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c6 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c6 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases F8 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,d5 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c6 M' z=c6 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i0,i0,v5 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card <=
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c6 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c6 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c6 M' a=true
    . have hz_in:d5 M' av (z&&&M'):=by
       rcases (i0 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,A7 hb'⟩
    . rcases F9 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,A7 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d5 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma G4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:d8 (b4 M) (c9 M) target false zs (ws.map E.tt).toFinset) :
  b3 false ws=2^pairs.length - 1:=by
 have hm:=Bi h
 apply Nat.eq_of_testBit_eq;intro r
 rw [x6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t1 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m4 (hwf w hw)] at hwr;simp [hr] at hwr
def k3 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq a.tt target)
    (c4 (Nat.beq b.tt target)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       c4 (Nat.beq a.tt target)
       (c4 (Nat.beq b.tt target)
       (c4 (Nat.beq c.tt target)
       (c4 (Nat.beq (Nat.land ab c.tt) target)
       (c4 (Nat.beq (Nat.lor aob c.tt) target)
       (c4 (Nat.beq (Nat.lor ab c.tt) target)
       (c4 (Nat.beq (Nat.land aob c.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma F6 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:d8 (b4 M) (c9 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k3 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u9 hnd h
  simp [k3,ha]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k3,e6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq,d4];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Ci {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d8 (b4 M) (c9 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v9 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=F6 hnd h h1
   cases ws with
   | nil=>simp [k3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k3,v9] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v9,e6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k3] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨e1,⟨A2,j1,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j1={target} at htl2
        have hz2_nr2:z2 ∉ j1:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j1=∅:=by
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
        have hz2_zc:z2 ∈ b4 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact y1 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [v9,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4]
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
         have h3:=G3 hnd hsub ht0 ht1 (g7 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def R5 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d1 (Nat.xor m60 a.lo) fun zlo =>
  d1 (Nat.xor m60 a.hi) fun zhi =>
  d1 (Nat.land a.hi a.s1) fun zs0 =>
  d1 (Nat.lor (Nat.lor preCut0 (b3 false post)) zs0) fun baseZ0 =>
  w5 pre post fun r =>
   c4
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def R6 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d1 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R5 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def y4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d1 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R6 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (q8 ls a.tt tt)
def C6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (y4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m3 :=
 let tt:=Nat.xor cell a.tt
 if !q8 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i7 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b3 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m3
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q0 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Fg (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  y4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold y4 R6 R5 q3
 simp only [k4,g5,L3,e6]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases q8 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i7 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,B3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Ff (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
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
   (y4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [g5,ih,Fg]
  simp only [q0,List.any_append]
  cases (q3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Cz {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m3),
   c ∈ q3 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (b3 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q0 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,q4,d4,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q0,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,g9,c7,d4,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def C1 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (u5 ws) fun sz =>
  c4 (h8 target ws) (w3 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def C4 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (u5 ws) fun sz =>
  d1 (Nat.succ nk) fun maxNext =>
   c4 (h8 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c4 (w3 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (C6 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (w3 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (b3 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def t7 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>h8 target ws,fun _ _ ws=>h8 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j8 target ngoal ws,fun _ _ ws=>k3 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>q7 cell target ngoal ws,fun _ _ ws=>v9 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (C4 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          C1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def O (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (t7 cell target ngoal m60 guard k).2
  (t7 cell target ngoal m60 guard k).1
  nb ls pz ws
def i9 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=u5 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (b3 false st0.ws) m60 then
    (i3 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i3 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q0 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i3 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem I3 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  O cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (h8 target st0.ws||(i9 cell m60 guard (k+2) st0).any
    (fun s=>O cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold O i9
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change C1 cell target m60 guard (k+2) (t7 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C1
   simp only [k4,e6,H9,List.any_map,Function.comp_def]
 . unfold O i9
   simp only [hnb,↓reduceIte]
   change C4 cell target m60 guard (k+2)
    (t7 cell target ngoal m60 guard (k+2)).1
    (t7 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C4
   simp only [k4,e6,g5,H9,Ff]
   congr 1
   cases Nat.beq (u5 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (b3 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem A8 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!h8 target s.ws)=true)
  (h2:(L.flatMap (i9 cell m60 guard (k+2))).all
   (fun s=>!O cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!O cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [I3]
 have hng:h8 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(i9 cell m60 guard (k+2) s).any (fun c=>O cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (i9 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i4 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   d9 (b4 M_l) (c9 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d5 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d2 ws l=32+u+k
lemma v2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d6 (b4 p.1) (c9 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (hinv:i4 nb avM_fn lanes k pz ws)
  (htr:d8 (b4 M) (c9 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 lanes.length=f6 lanes.length:=by
 rw [r6 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d5 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bl hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=F7 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (G9 hb_all (by omega))
 have hfc:=Ce hnd hwf hl
 omega
lemma Br {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c1 M pairs lanes a) (hwf_b:c1 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b4 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i4 nb avM_fn lanes (k+1) pz ws)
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
  i4 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=l3 hwf_a
 have hbc_bl:=l3 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=u8 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q2 (q2 hwf_a.ha.1 hwf_b.ha.1) (u8 hwf_a.hb.1)
  . exact q2 (u8 hwf_a.ha.1) (q2 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m5,v6]
  . exact Db h1 h2 h3 h4
  . exact Dd h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m5]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (B6 h1 h2).1
 have hadd:=F2 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g0 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Ca hwf_a hwf_b isOr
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
    d9 (b4 M_l) (c9 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d5 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a7 a.c l+a7 b.c l+d2 r l:=by
   rw [G7 hperm l];simp only [d2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d2 (nw::r) l=a7 nw.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases F8 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,F0 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m5,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F3 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m5,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i0 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g3,h0];left;simp
         . rw [g8,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [g8,h1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i0 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g3,h0];left;simp
         . rw [g8,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g3,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [g8,h1,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Da hca1 hcb1).2 hone
      rw [m5] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::b::r) l=a7 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::a::r) l=a7 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g0 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bu {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c1 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c9 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i4 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i4 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=l3 hwf_a
 have hsub0:=g0 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    d9 (b4 M_l) (c9 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d5 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a7 a.c l+d2 r l:=by
   rw [G7 hperm l];simp only [d2,List.map_cons,List.sum_cons]
  have hsum_nwr:d2 (nw::r) l=a7 a.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases F9 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,F1 (F0 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F4 hr_av ha' hz',?_,by omega⟩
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
    have hz_in:d5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,v5 (hL_sub _ hmem)]
     rcases (i0 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,F1 hr_av,?_,by omega⟩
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
 . have hsa:=g0 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::r) l=a7 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Ds {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d6 (b4 p.1) (c9 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (hinv:i4 nb avM_fn lanes (k+3) pz ws)
  (hpor:f7 (b4 M) (c9 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ i9 M (2^pairs.length - 1) (f6 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c1 M pairs lanes w) /\
    i4 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    f7 (b4 M) (c9 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k8 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=u9 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (r6 lanes.length pz hinv.1).mp (v2 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f6 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (g7 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ o4 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold o4;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=A6 hp hnc hwfc (hfc ▸ g7 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=r7 hp hnc hwfc (hfc ▸ g7 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b3 d cws=m60) ->
      ∃ c ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c1 M pairs lanes w) /\
        i4 nb avM_fn lanes (k+2) c.pz c.ws /\
        f7 (b4 M) (c9 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c1 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c1 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c1 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:i7 M z ws=true :=
      G6 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q1 ls a.tt b.tt z=true:=Fd ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c1 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Ft hwf_a hwf_b
      . subst hz_eq;exact Kq hwf_a hwf_b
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
     have hli:=Br (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c1 M pairs lanes w) /\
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
     have hstep_inv':i4 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=v2 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [r6 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(r6 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l3 hwf_a;have hbc_bl:=l3 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a7 pz0 j:=by
       intro j hj
       have hrel:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a7 nw.c j<=1:=((l3 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g0 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g0 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g0 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g0 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:b3 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post)=b3 d r:=by
      simp [r,H2,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws a b (c7 d a) (c7 d b)
       (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (j0 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j0 (l0.reverse++[]) l1.reverse post=r:=by simp [j0,r,List.append_assoc]
      rw [hr_of]
      unfold i8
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c7 d nw|||b3 d r:=by
       rw [hbase_cut,d4,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c7 d nw|||b3 d r) m60=true:=by simpa [Nat.beq_eq,g9] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c7 d nw|||b3 d r) (c7 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [g9,g9] at hcut
         rw [d4,Nat.or_assoc,Nat.or_comm (b3 d r) (c7 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c7 d nw|||b3 d r) (c7 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [g9,g9] at hcut
         rw [d4,Nat.or_assoc,Nat.or_comm (b3 d r) (c7 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cd l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold i9;simp only [K7]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b3 false cws=m60 :=
       fun _ _ hwfc hfc=>G4 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=B9 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y1 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->b3 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact r7 hp hnc hwfc (hfc ▸ g7 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=B9 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y1 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=r7 hp hnd hwf (g7 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=B9 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>r9 hp hwfc (hfc ▸ g7 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y1 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>r9 hp hwfc (hfc ▸ g7 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (g7 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i7 M z ws=true :=
     G6 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:q8 ls a.tt z=true:=Eo ls a.tt z (by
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
    have hwf_a:c1 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c1 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:c1 M pairs lanes nw:=by
     subst hzeq
     exact Fu (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Bu (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c1 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=v2 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [r6 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(r6 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l3 hwf_a
       have hsa:=g0 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:b3 false cws=m60:=G4 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)=b3 false r:=by
     simp [r,H2]
    have hun:⟨z,cpz,cws⟩ ∈ q3 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b3 false l0)) r post:=by
     unfold q3
     have hpor':q8 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u3,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i7 M (Nat.xor M a.tt) ws=true:=by simpa [u3,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)) (Nat.land a.hi a.s1)=c7 false nw|||b3 false r:=by
      rw [hbase_cut0,d4,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c7 false nw|||b3 false r) m60=true:=by simpa [Nat.beq_eq,g9] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c7 false nw|||b3 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [g9,g9] at hcut0;simp only [c7] at hcut0
        change (nw.s0|||b3 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (b3 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Cz l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold i9;simp only [K7,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Ct {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d6 (b4 p.1) (c9 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c1 M pairs lanes w) ->
   i4 nb avM_fn lanes k pz ws ->
   f7 (b4 M) (c9 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   O M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=u9 hnd hpor
  cases nb <;> simp [O,t7,H6,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact F6 hnd (k8 hpor) hle
   . exact G2 hnd (g7 (k8 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Ci hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k8 hpor) hle
    . exact G3 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (g7 (k8 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=I3 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [H6,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Ds hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d3:ℕ:=36
def d0:ℕ:=68719476735
def e0:ℕ:=10195993049
lemma Ei:d0=2^d3 - 1:=by decide +kernel
lemma m8 (r:ℕ):d0.testBit r=decide (r < d3):=by
 rw [Ei,Nat.testBit_two_pow_sub_one]
def I4:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Pw (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m1:List (List Bool):=I4.map Pw
def G:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D6 (M:ℕ):Finset ℕ:=(G.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e7 pairs w.tt)&&Nat.beq w.hi (e8 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (h6 w.tt lanes)&&Nat.beq w.b (h7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def u7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e7 pairs w
 let hi:=e8 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=h6 w lanes
 let b:=h7 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i6 xs acc else i6 xs (x::acc)
lemma H5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u0 M pairs lanes w=true):c1 M pairs lanes w:=by
 unfold u0 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e3,d4,u3] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Cf w.tt lanes
 . rw [hb];exact Cg w.tt lanes
def f1 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c3 (E:List (List Bool)) (i:ℕ):ℕ:=m2 (E.map fun w=>w.getD i false)
theorem De (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j3 (E:List (List Bool)) (i r:ℕ) :
  (c3 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c3,B4,De]
theorem B8 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem B7 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dg {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f1 w g).getD i false=w.getD i false:=by
 simp only [f1,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Df {w:List Bool} {g:Gate} :
  (f1 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f1,List.getD_eq_getElem?_getD]
theorem H3 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f1 w g)).getD r []=if r < E.length then f1 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem C2 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c3 (E.map (fun w=>f1 w g)) i=c3 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,j3,H3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dg (by rw [hl _ (B8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [B7 (Nat.le_of_not_lt h)]
theorem Dt {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c3 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (B8 h)];exact hi)
 . rw [B7 (Nat.le_of_not_lt h)];rfl
theorem Eq {E:List (List Bool)} (hN:E.length=d3) (i r:ℕ) (hr:d3<=r) :
  (c3 E i).testBit r=false:=by
 rw [j3,B7 (by omega)];rfl
lemma I1 {x:ℕ} (hx:∀ r,d3<=r->x.testBit r=false):x&&&d0=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m8]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma I7 {x:ℕ} (hx:∀ r,d3<=r->x.testBit r=false):x|||d0=d0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m8]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def C3 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d3<=r->z.testBit r=false)) :
  c3 (E.map (fun w=>f1 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,H3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Df (w:=E.getD r []) (g:=g)
   rw [hl _ (B8 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w2 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f1 w g)) E
theorem Dz (gs:List Gate) :
  ∀ E,w2 gs E=E.map (fun w=>gs.foldl f1 w):=by
 induction gs with
 | nil=>intro E;simp [w2]
 | cons g gs ih=>intro E;show w2 gs (E.map (fun w=>f1 w g))=_;rw [ih,List.map_map];rfl
lemma Nm:m1.length=d3:=by decide +kernel
lemma K6:∀ w ∈ m1,w.length=12:=by decide +kernel
lemma B0:e0≠0/\e0≠d0/\e0&&&d0=e0:=by decide +kernel
lemma Ev:(List.range 12).all (fun i =>
  let x:=c3 m1 i
  Nat.beq x 0||Nat.beq x d0||(G.map (fun u=>Nat.land u d0)).contains x)=true:=by decide +kernel
lemma Eu:m2 (I4.map (fun p=>(10195993049:ℕ).testBit (6*p.1.val+p.2.val)))=e0:=by decide +kernel
def m7 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cq (i j w k:Nat) :
  (m7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m7]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m7,if_pos h] using h
   . simp only [m7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m7,if_pos h] using h.symm
   . simp only [m7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m7
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e2:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m7 i j (e2 xs w)
def B2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B2 xs)
theorem v0 (xs:List (Nat×Nat)) (w k:Nat) :
  (e2 xs w).testBit k=w.testBit (B2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cq i j _ k).trans (ih _)
theorem Co (xs:List (Nat×Nat)):Function.Injective (e2 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B2 xs).surjective k
 simpa only [v0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cn (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a&&&b)=e2 xs a&&&e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_land]
theorem Cu (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a|||b)=e2 xs a|||e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_lor]
theorem Cp (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a^^^b)=e2 xs a^^^e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_xor]
theorem Ch (xs:List (Nat×Nat)):e2 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v0]
def e5 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def t6:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::t6 xs (am/2) else t6 xs (am/2)
def B (am:ℕ):List ℕ:=t6 G am
theorem Ec {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e5 M A ⊆ e5 M A':=by
 intro x hx
 simp only [e5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem H1 (L:List ℕ):∀ (am a:ℕ),a ∈ t6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [t6] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [t6] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d7 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j7 M target (List.range d3)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i6 raw []).map (u7 pairs lanes)
def l4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j7 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u0 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j7 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cv (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l4 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u0 M (j7 M target (List.range d3)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem H0:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i6,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Cx:∀ (xs acc:List ℕ),acc.Nodup->(i6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i6,if_pos hc];exact ih acc h
  . rw [i6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Nn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(u7 pairs lanes w).tt=w:=rfl
theorem Dx (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (u7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Nn]
theorem H7 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   i6 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Dx _ _ _
theorem Dv {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u0 M pairs lanes (u7 pairs lanes y)=true:=by
 have e:u0 M pairs lanes (u7 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e7 pairs y) (e7 pairs y)&&Nat.beq (e8 pairs y) (e8 pairs y) &&
   Nat.beq (Nat.xor (e7 pairs y) (e8 pairs y)) (Nat.xor (e7 pairs y) (e8 pairs y)) &&
   Nat.beq (Nat.land (e7 pairs y) (Nat.xor (e7 pairs y) (e8 pairs y)))
    (Nat.land (e7 pairs y) (Nat.xor (e7 pairs y) (e8 pairs y))) &&
   Nat.beq (h6 y lanes) (h6 y lanes)&&Nat.beq (h7 y lanes) (h7 y lanes) &&
   Nat.beq (Nat.lor (h6 y lanes) (h7 y lanes))
    (Nat.lor (h6 y lanes) (h7 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem H4 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=u7 (j7 M target (List.range d3)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(H0 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  l4 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Cv,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [H7];exact Cx _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=H4 hw
   exact Dv (by rw [e3,e3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [H7]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (H0 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=H4 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ee ha hl
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def y2 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e2 xs M) M' &&
 Nat.beq (e2 xs (Nat.land e0 M)) (Nat.land e0 M') &&
 let L1:=(y2 M A).map (e2 xs)
 let x3:=y2 M' A'
 L1.all (fun x=>x3.contains x)&&x3.all (fun x=>L1.contains x)
theorem Bm {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ y2 M A<->x ∈ e5 M A:=by
 simp only [y2,e5,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e3]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bt {l inpw:List E}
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
def h5 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Bs (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h5).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Dc {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (av:Finset ℕ) (hinv:∀ i,d5 d0 av (c3 E i))
  (g:Gate) (hg:C3 g) :
  ∃ z,(d5 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b4 d0 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c9 d0 a)) /\
   c3 (E.map (fun w=>f1 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Eq hN
 have hmk:∀ r,d3<=r->d0.testBit r=false:=fun r hr=>by rw [m8];simp;omega
 have hmk':∀ r,r < d3->d0.testBit r=true:=fun r hr=>by rw [m8];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i,Or.inl (hinv i),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],hi i r⟩
  . refine ⟨c3 E i,Or.inl (hinv i),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],hi i r⟩
  . refine ⟨d0^^^c3 E i,?_,l9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^c3 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i&&&c3 E j,?_,l9 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i&&&c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i&&&c3 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,I1 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,I1 (hi i)];exact hinv i
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c3 E i|||c3 E j,?_,l9 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i|||c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i|||c3 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,I7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,I7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d0^^^c3 E i,?_,l9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^c3 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Ea (gs:List Gate) (hg:∀ g ∈ gs,C3 g)
  (ht0:e0≠0) (ht1:e0≠d0) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h5).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d3 ->
   (∀ i,d5 d0 av (c3 E i))->∀ o,c3 (w2 gs E) o=e0 ->
   d6 (b4 d0) (c9 d0) e0 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Dc hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f1 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f1,hl w0 hw0]
  have hN':(E.map (fun w=>f1 w g)).length=d3:=by simp [hN]
  have hnot_tail:(gs.filter h5).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h5).length =
     (if h5 g then 1 else 0)+(gs.filter h5).length:=by
    cases h:h5 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d5 d0 av (c3 (E.map (fun w=>f1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [C2 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d5 d0 (insert z av) (c3 (E.map (fun w=>f1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C2 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter h5).length=1+(gs.filter h5).length:=by
     have hng:h5 g=true:=by simp [h5,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter h5).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d5 d0 (insert z av) (c3 (E.map (fun w=>f1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C2 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Bv (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d6 (b4 m) (c9 m) g nb k s ->
  d6 (b4 (e2 xs m)) (c9 (e2 xs m))
   (e2 xs g) nb k (s.image (e2 xs)):=by
 let f:=e2 xs
 have fi:Function.Injective f:=Co xs
 have z0:f 0=0:=Ch xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cn xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cu xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cp xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def x7 (M:ℕ) (k:ℕ):Prop :=
 ¬ d6 (b4 M) (c9 M) (e0&&&M) true k (D6 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d6 (b4 M) (c9 M) (e0&&&M) true k (e5 M A)
theorem a4 {M k:ℕ} (h:H M G k):x7 M k:=h
theorem E8 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (x5 hb (Ec h))
theorem a9 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 E8 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a5 (am:ℕ) {M k:ℕ} (h:x7 M k):H M (B am) k :=
 E8 (H1 G am) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e5 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ f7 (b4 M) (c9 M) (e0&&&M) true 0 zs S
theorem r4 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Cm hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem h9 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=by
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
theorem G1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d7 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,u3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j7 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G8 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d6 (b4 p.1) (c9 p.1) (target&&&p.1) true (p.2 - 1) (e5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e0&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c1 M pairs lanes w:=fun w hw =>
  H5 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':f7 (b4 M) (c9 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=g7 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H8 hwf_l (by omega)
 have hsub_bi:=g0 lanes.length (j4 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i4 true (fun M'=>e5 M' A) lanes K (binit - U l) l:=by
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact v2 (avM_fn:=fun M'=>e5 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r9 hpairs hwf_l htr_u
    rw [hl,q4] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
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
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r9 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact r7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A6 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d7 M req l=true:=by
  simp only [d7,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d7 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Ct (avM_fn:=fun M'=>e5 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - U l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (U l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !O M target ngoal m60 guard true K 0 (binit - U l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def v8:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::v8 ws (m/2) else v8 ws (m/2)
theorem B5 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem By {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem f4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (V M target lanes A)).filter
   (fun l=>d7 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchkA:=B1 (A:=A) hchk
 apply G1 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (V M target lanes A):=By hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (V M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine r4 (f4 (req:=[]) hchk hL ?_)
 simpa [d7] using hRoots
theorem b8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if X m60 guard binit K inpw then
        !O M target ngoal m60 guard true K 0 (Nat.sub binit (U inpw)) inpw
       else true)=true) :
  Y M A K A:=by
 have hchkA:=B1 (A:=A) hchk
 apply G1 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Bt hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Dk (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e2 xs M=M')
  (hT:e2 xs (e0&&&M)=e0&&&M')
  (hA:(e5 M A).image (e2 xs)=e5 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Bv xs M (e0&&&M) true k (e5 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem T (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Dk xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bm]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cw {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d7 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ f7 (b4 M) (c9 M) target true 0 zs (l.map E.tt).toFinset) :
  Y M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,u3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j7 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G8 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d6 (b4 p.1) (c9 p.1) (target&&&p.1) true (p.2 - 1) (e5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e0&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c1 M pairs lanes w:=fun w hw=>H5 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':f7 (b4 M) (c9 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=g7 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H8 hwf_l (by omega)
 have hsub_bi:=g0 lanes.length (j4 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i4 true (fun M'=>e5 M' A) lanes K (binit - U l) l:=by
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact v2 (avM_fn:=fun M'=>e5 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r9 hpairs hwf_l htr_u
    rw [hl,q4] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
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
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r9 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact r7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A6 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d7 M req l=true:=by
  simp only [d7,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d7 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Be:List (ℕ×ℕ):=[]
abbrev kP:List E:=V 910 392 Be G
abbrev kX (k:ℕ) (s:J):Bool:=!O 910 392 518 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b9:List J:=((a6 910 [] kP).filter (X 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev x3:List (ℕ×ℕ):=[(13107250,4)]
abbrev kQ:List E:=V 13110450 8913040 x3 (B 4094)
abbrev kY (k:ℕ) (s:J):Bool:=!O 13110450 8913040 4197410 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j1:List J:=((a6 13110450 [] kQ).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(45760,4)]
abbrev kR:List E:=V 45771 32969 Bf G
abbrev kZ (k:ℕ) (s:J):Bool:=!O 45771 32969 12802 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lF:List J:=((a6 45771 [] kR).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Bg:List (ℕ×ℕ):=[(1690,4)]
abbrev kS:List E:=V 108186 32920 Bg G
abbrev lA (k:ℕ) (s:J):Bool:=!O 108186 32920 75266 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lG:List J:=((a6 108186 [] kS).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(47244823296,7),(13958697792,6),(39728601408,6)]
abbrev eB:List E:=V 48318569280 9663840576 Y8 (B 3807)
abbrev fV (k:ℕ) (s:J):Bool:=!O 48318569280 9663840576 38654728704 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev iA:List J:=((a6 48318569280 [] eB).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (U l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(4980755,4)]
abbrev eC:List E:=V 4981971 524497 Y9 (B 4094)
abbrev fW (k:ℕ) (s:J):Bool:=!O 4981971 524497 4457474 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iB:List J:=((a6 4981971 [] eC).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[]
abbrev eD:List E:=V 715 201 Z0 G
abbrev fX (k:ℕ) (s:J):Bool:=!O 715 201 514 0xff 0 s.nb k s.ls s.pz s.ws
abbrev iC:List J:=((a6 715 [] eD).filter (X 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(2883595,4)]
abbrev eE:List E:=V 2928651 2654217 Z1 (B 4094)
abbrev fY (k:ℕ) (s:J):Bool:=!O 2928651 2654217 274434 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iD:List J:=((a6 2928651 [] eE).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(167977,4)]
abbrev eF:List E:=V 10915881 10649609 Z2 (B 4094)
abbrev fZ (k:ℕ) (s:J):Bool:=!O 10915881 10649609 266272 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev iE:List J:=((a6 10915881 [] eF).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(37590282240,7),(11814088704,6),(44034330624,6)]
abbrev eG:List E:=V 46182346752 9674850304 Z3 (B 4063)
abbrev gA (k:ℕ) (s:J):Bool:=!O 46182346752 9674850304 36507496448 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev iF:List J:=((a6 46182346752 [] eG).filter (X 0x7ffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (U l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(688033792,4)]
abbrev eH:List E:=V 688036416 151158848 Z4 (B 3567)
abbrev gB (k:ℕ) (s:J):Bool:=!O 688036416 151158848 536877568 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iG:List J:=((a6 688036416 [] eH).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(174762,6),(145635,6),(45771,6),(170601,6)]
abbrev eI:List E:=V 178923 164041 Z5 G
abbrev gC (k:ℕ) (s:J):Bool:=!O 178923 164041 14882 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev iH:List J:=((a6 178923 [] eI).filter (X 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (U l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(715,4)]
abbrev eJ:List E:=V 2884299 2621641 Z6 G
abbrev gD (k:ℕ) (s:J):Bool:=!O 2884299 2621641 262658 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev iI:List J:=((a6 2884299 [] eJ).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(46171077312,9)]
abbrev Kn:List E:=V 46182349504 9674850496 R2 (B 2015)
abbrev Nj (k:ℕ) (s:J):Bool:=!O 46182349504 9674850496 36507499008 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Px:List J:=((a6 46182349504 [] Kn).filter (fun l=>d7 46182349504 [] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(11811205824,7),(46182346752,8),(44034165312,7),(45108169344,6)]
abbrev Ko:List E:=V 46182349504 9674850496 R3 (B 3551)
abbrev Nk (k:ℕ) (s:J):Bool:=!O 46182349504 9674850496 36507499008 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Py:List J:=((a6 46182349504 [34905131040] Ko).filter (fun l=>d7 46182349504 [34905131040] l&&X 0x7fffffffffffffff 8521760 9316450 9 l)).map (fun l=>⟨true,0,Nat.sub 9316450 (U l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(37590282240,7),(46171077312,8),(37590141120,6),(11814088704,6),(11814044352,6),(37581109440,6),(44034165312,6),(45097331328,6)]
abbrev Kp:List E:=V 46182349504 9674850496 R4 (B 4063)
abbrev Nl (k:ℕ) (s:J):Bool:=!O 46182349504 9674850496 36507499008 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Pz:List J:=((a6 46182349504 [8726282760,34905131040] Kp).filter (fun l=>d7 46182349504 [8726282760,34905131040] l&&X 0x7fffffffffffffff 142971416741920 156374987061346 9 l)).map (fun l=>⟨true,0,Nat.sub 156374987061346 (U l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(37449,4)]
abbrev eK:List E:=V 104025 32857 Z7 (B 4094)
abbrev gE (k:ℕ) (s:J):Bool:=!O 104025 32857 71168 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iJ:List J:=((a6 104025 [] eK).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(910,4)]
abbrev eL:List E:=V 975 457 Z8 G
abbrev gF (k:ℕ) (s:J):Bool:=!O 975 457 518 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev iK:List J:=((a6 975 [] eL).filter (X 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(6817434,7),(4981971,7),(6555225,6),(2884299,6),(1755,5),(7077915,5)]
abbrev eM:List E:=V 7079643 2621657 Z9 (B 4094)
abbrev gG (k:ℕ) (s:J):Bool:=!O 7079643 2621657 4457986 0x7ffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev iL:List J:=((a6 7079643 [] eM).filter (X 0x7ffffffff 34905131040 38177220705 8)).map (fun l=>⟨true,0,Nat.sub 38177220705 (U l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(10750569,7),(9177315,7),(2884299,6)]
abbrev eN:List E:=V 11274987 11010249 Aa (B 4031)
abbrev gH (k:ℕ) (s:J):Bool:=!O 11274987 11010249 264738 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev iM:List J:=((a6 11274987 [] eN).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(1835015,4)]
abbrev eO:List E:=V 1835463 1573313 Ab G
abbrev gI (k:ℕ) (s:J):Bool:=!O 1835463 1573313 262150 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev iN:List J:=((a6 1835463 [] eO).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(596377635,6),(698613801,5)]
abbrev eP:List E:=V 732692523 195559433 Ac G
abbrev gJ (k:ℕ) (s:J):Bool:=!O 732692523 195559433 537133090 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev iO:List J:=((a6 732692523 [] eP).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(1235,4)]
abbrev eQ:List E:=V 79059 209 Ad G
abbrev gK (k:ℕ) (s:J):Bool:=!O 79059 209 78850 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iP:List J:=((a6 79059 [] eQ).filter (X 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(954207744,5)]
abbrev eR:List E:=V 988286592 447217792 Ae G
abbrev gL (k:ℕ) (s:J):Bool:=!O 988286592 447217792 541068800 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev iQ:List J:=((a6 988286592 [] eR).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(732695232,7),(732692523,7),(596377635,6),(10750569,6),(2884299,6),(715655850,6),(704645802,5),(698616384,6),(9177315,6)]
abbrev eS:List E:=V 732695275 195559625 Af G
abbrev gM (k:ℕ) (s:J):Bool:=!O 732695275 195559625 537135650 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev iR:List J:=((a6 732695275 [] eS).filter (X 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l=>⟨true,0,Nat.sub 9722125057927265 (U l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(715,4)]
abbrev eT:List E:=V 184550091 184549577 Ag (B 4094)
abbrev gN (k:ℕ) (s:J):Bool:=!O 184550091 184549577 514 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev iS:List J:=((a6 184550091 [] eT).filter (X 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(596520960,7),(715825152,6),(698781696,6)]
abbrev eU:List E:=V 732868608 195723264 Ah (B 4079)
abbrev gO (k:ℕ) (s:J):Bool:=!O 732868608 195723264 537145344 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev iT:List J:=((a6 732868608 [] eU).filter (X 0xffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (U l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(5506389,6),(4981971,6),(1835463,5),(1430,4),(5767190,4)]
abbrev eV:List E:=V 6030807 1573329 Ai G
abbrev gP (k:ℕ) (s:J):Bool:=!O 6030807 1573329 4457478 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev iU:List J:=((a6 6030807 [] eV).filter (X 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (U l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(9318435,6)]
abbrev eW:List E:=V 11448363 11173897 Aj G
abbrev gQ (k:ℕ) (s:J):Bool:=!O 11448363 11173897 274466 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev iV:List J:=((a6 11448363 [] eW).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(178923,8),(184595147,7),(721599168,7),(721596459,7),(688036416,6),(587345955,6),(704817792,6)]
abbrev eX:List E:=V 721599211 184713417 Ak G
abbrev gR (k:ℕ) (s:J):Bool:=!O 721599211 184713417 536885794 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev iW:List J:=((a6 721599211 [] eX).filter (X 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (U l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(187478720,7),(732868608,7),(715827840,7),(732695232,7),(698784320,7),(596523200,7),(596520960,6),(688036416,6),(2929344,6),(9320640,6),(704817792,6),(698616384,6)]
abbrev Su:List E:=V 732871360 195723456 S0 G
abbrev Vx (k:ℕ) (s:J):Bool:=!O 732871360 195723456 537147904 0xfffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev Zb:List J:=((a6 732871360 [] Su).filter (X 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l=>⟨true,0,Nat.sub 2548578736785701869665 (U l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(596520995,8),(732692523,7),(721596459,7),(11448363,7),(732868608,7)]
abbrev Sv:List E:=V 732868651 195723273 S1 G
abbrev Vy (k:ℕ) (s:J):Bool:=!O 732868651 195723273 537145378 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Zc:List J:=((a6 732868651 [] Sv).filter (X 0xfffffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (U l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(11274987,9)]
abbrev Fi:List E:=V 732871403 195723465 J2 (B 4087)
abbrev Fv (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hc:List J:=((a6 732871403 [] Fi).filter (fun l=>d7 732871403 [] l&&X 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(2929355,9),(732695275,9),(174762,7),(9320640,7),(170601,6)]
abbrev Fj:List E:=V 732871403 195723465 J3 (B 4093)
abbrev Fw (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hd:List J:=((a6 732871403 [16515072] Fj).filter (fun l=>d7 732871403 [16515072] l&&X 0xffffffffffffffffffffffff 545392672 613300321 10 l)).map (fun l=>⟨true,0,Nat.sub 613300321 (U l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(184595147,8),(732868608,8),(732695275,9),(688036416,7),(704817792,7)]
abbrev Fk:List E:=V 732871403 195723465 J4 (B 3567)
abbrev Fx (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev He:List J:=((a6 732871403 [4032,16515072] Fk).filter (fun l=>d7 732871403 [4032,16515072] l&&X 0xffffffffffffffffffffffff 545392672 596514978 10 l)).map (fun l=>⟨true,0,Nat.sub 596514978 (U l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(2929355,9)]
abbrev Fl:List E:=V 732871403 195723465 J5 (B 3583)
abbrev Fy (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hf:List J:=((a6 732871403 [1056964608,4032,16515072] Fl).filter (fun l=>d7 732871403 [1056964608,4032,16515072] l&&X 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(11451115,10)]
abbrev Fm:List E:=V 732871403 195723465 J6 (B 4094)
abbrev Fz (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hg:List J:=((a6 732871403 [8726282760,4032,16515072] Fm).filter (fun l=>d7 732871403 [8726282760,4032,16515072] l&&X 0xffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(596520995,8),(721599211,9),(732871360,9),(732695275,9),(688036416,6),(704817792,6),(184595147,7),(732868651,9),(9320675,8),(596520960,6),(587345955,6),(9320640,6),(145635,6),(596377635,6),(187478720,7)]
abbrev J0:List E:=V 732871403 195723465 J7 G
abbrev q5 (k:ℕ) (s:J):Bool:=!O 732871403 195723465 537147938 0xffffffffffffffffffffffff 628794940589399504710666272 s.nb k s.ls s.pz s.ws
abbrev K8:List J:=((a6 732871403 [63,8726282760,4032,16515072] J0).filter (fun l=>d7 732871403 [63,8726282760,4032,16515072] l&&X 0xffffffffffffffffffffffff 628794940589399504710666272 688051495048664163190970466 10 l)).map (fun l=>⟨true,0,Nat.sub 688051495048664163190970466 (U l),l⟩)
abbrev q6:List J:=[475,443,251,507,463,431,239,495,479,447,255,511].map (fun m=>let l:=v8 J0 m;⟨true,0,Nat.sub 688051495048664163190970466 (U l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(886046720,4)]
abbrev Sw:List E:=V 56720621568 344981504 S2 (B 3807)
abbrev Vz (k:ℕ) (s:J):Bool:=!O 56720621568 344981504 56375640064 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Zd:List J:=((a6 56720621568 [] Sw).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(26850100800,6)]
abbrev Sx:List E:=V 28998108864 9666298048 S3 (B 3039)
abbrev Wa (k:ℕ) (s:J):Bool:=!O 28998108864 9666298048 19331810816 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ze:List J:=((a6 28998108864 [] Sx).filter (X 0xfffffffff 32 34 8)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(839065650,6),(839068800,6),(838864050,5)]
abbrev Sy:List E:=V 839068850 302121104 S4 (B 4079)
abbrev Wb (k:ℕ) (s:J):Bool:=!O 839068850 302121104 536947746 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zf:List J:=((a6 839068850 [] Sy).filter (X 0x7ffffffff 133152 141409 7)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(839068850,8),(852172800,7),(851971200,6),(851968050,6)]
abbrev Sz:List E:=V 852176050 311034000 S5 (B 4079)
abbrev Wc (k:ℕ) (s:J):Bool:=!O 852176050 311034000 541142050 0xffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zg:List J:=((a6 852176050 [] Sz).filter (X 0xffffffffffffff 8521760 9320609 9)).map (fun l=>⟨true,0,Nat.sub 9320609 (U l),l⟩)
abbrev S6:List (ℕ×ℕ):=[]
abbrev Ta:List E:=V 208050 131216 S6 (B 4094)
abbrev Wd (k:ℕ) (s:J):Bool:=!O 208050 131216 76834 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev Zh:List J:=((a6 208050 [] Ta).filter (X 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(174762,7),(108186,7),(208050,6)]
abbrev Tb:List E:=V 241338 163992 S7 (B 4093)
abbrev We (k:ℕ) (s:J):Bool:=!O 241338 163992 77346 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zi:List J:=((a6 241338 [] Tb).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(54539059200,6)]
abbrev Tc:List E:=V 54539062400 310902912 S8 (B 3679)
abbrev Wf (k:ℕ) (s:J):Bool:=!O 54539062400 310902912 54228159488 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zj:List J:=((a6 54539062400 [] Tc).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(1235,4)]
abbrev Td:List E:=V 79059 209 S9 (B 4094)
abbrev Wg (k:ℕ) (s:J):Bool:=!O 79059 209 78850 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Zk:List J:=((a6 79059 [] Td).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(54539062400,8),(20724842496,6),(54539059200,6),(38177341440,6),(37590141120,6),(20406076608,6)]
abbrev Te:List E:=V 55629843648 1401422016 T0 (B 3679)
abbrev Wh (k:ℕ) (s:J):Bool:=!O 55629843648 1401422016 54228421632 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Zl:List J:=((a6 55629843648 [] Te).filter (X 0xffffffffffffffff 34905131040 38177487073 9)).map (fun l=>⟨true,0,Nat.sub 38177487073 (U l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(200753,4)]
abbrev Tf:List E:=V 54761041971 1073872913 T1 (B 3710)
abbrev Wi (k:ℕ) (s:J):Bool:=!O 54761041971 1073872913 53687169058 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zm:List J:=((a6 54761041971 [] Tf).filter (X 0xffffffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(54761041971,7),(587345955,6),(839065650,6)]
abbrev Tg:List E:=V 55616679987 1392640017 T2 (B 3710)
abbrev Wj (k:ℕ) (s:J):Bool:=!O 55616679987 1392640017 54224039970 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zn:List J:=((a6 55616679987 [] Tg).filter (X 0x7fffffffffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (U l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(26843649600,6)]
abbrev Th:List E:=V 28991141568 9663709376 T3 (B 3039)
abbrev Wk (k:ℕ) (s:J):Bool:=!O 28991141568 9663709376 19327432192 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zo:List J:=((a6 28991141568 [] Th).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(55629843648,10),(55616683200,9),(38177484800,9),(37590284480,9),(54539264000,8)]
abbrev R9:List E:=V 55630052544 1401553088 T4 (B 3679)
abbrev g6 (k:ℕ) (s:J):Bool:=!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev W1:List J:=((a6 55630052544 [] R9).filter (X 0x7ffffffffffffffffffffffff 545392672 596256929 11)).map (fun l=>⟨true,0,Nat.sub 596256929 (U l),l⟩)
abbrev w4:List J:=[127].map (fun m=>let l:=v8 R9 m;⟨true,0,Nat.sub 596256929 (U l),l⟩)
abbrev f9:List J:=w4.flatMap (i9 55630052544 0x7ffffffffffffffffffffffff 545392672 10)
abbrev j5:List J:=((f9.drop 4).take 1).flatMap (i9 55630052544 0x7ffffffffffffffffffffffff 545392672 9)
abbrev T5:List (ℕ×ℕ):=[(436315776,6),(436209306,5)]
abbrev Ti:List E:=V 436315802 436240536 T5 (B 4079)
abbrev Wl (k:ℕ) (s:J):Bool:=!O 436315802 436240536 75266 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zp:List J:=((a6 436315802 [] Ti).filter (X 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (U l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(869010624,8),(596520960,7),(839068800,6),(852172800,7)]
abbrev Tj:List E:=V 869219520 327811264 T6 (B 3695)
abbrev Wm (k:ℕ) (s:J):Bool:=!O 869219520 327811264 541408256 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zq:List J:=((a6 869219520 [] Tj).filter (X 0xffffffffffffffff 8521760 9058465 9)).map (fun l=>⟨true,0,Nat.sub 9058465 (U l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(596377600,4)]
abbrev Tk:List E:=V 596520960 59375616 T7 (B 2031)
abbrev Wn (k:ℕ) (s:J):Bool:=!O 596520960 59375616 537145344 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Zr:List J:=((a6 596520960 [] Tk).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (U l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(4981971,8)]
abbrev Fn:List E:=V 869010675 327680209 J8 (B 3710)
abbrev Ga (k:ℕ) (s:J):Bool:=!O 869010675 327680209 541330466 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hh:List J:=((a6 869010675 [] Fn).filter (fun l=>d7 869010675 [] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev J9:List (ℕ×ℕ):=[(869010624,8),(323749075,8),(596377635,7),(851968050,7),(318768339,6)]
abbrev Fo:List E:=V 869010675 327680209 J9 (B 3695)
abbrev Gb (k:ℕ) (s:J):Bool:=!O 869010675 327680209 541330466 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hi:List J:=((a6 869010675 [63] Fo).filter (fun l=>d7 869010675 [63] l&&X 0x7fffffffffffffff 545392672 596256865 9 l)).map (fun l=>⟨true,0,Nat.sub 596256865 (U l),l⟩)
abbrev K0:List (ℕ×ℕ):=[(869010624,8),(4981971,7),(851971200,6),(9177315,6),(13110450,6),(838864050,6),(596377635,6),(851968050,6),(318768339,6)]
abbrev Fp:List E:=V 869010675 327680209 K0 (B 3711)
abbrev Gc (k:ℕ) (s:J):Bool:=!O 869010675 327680209 541330466 0x7fffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Hj:List J:=((a6 869010675 [1056964608,63] Fp).filter (fun l=>d7 869010675 [1056964608,63] l&&X 0x7fffffffffffffff 9150170671482912 10007999171934369 9 l)).map (fun l=>⟨true,0,Nat.sub 10007999171934369 (U l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(4981971,7),(9177315,7),(13110450,6)]
abbrev Tl:List E:=V 13372659 8913105 T8 (B 3709)
abbrev Wo (k:ℕ) (s:J):Bool:=!O 13372659 8913105 4459554 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zs:List J:=((a6 13372659 [] Tl).filter (X 0xfffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(869219520,10),(869010675,10),(596520995,9),(852172850,9),(839068850,8),(323749075,8)]
abbrev Tm:List E:=V 869219571 327811281 T9 (B 3695)
abbrev Wp (k:ℕ) (s:J):Bool:=!O 869219571 327811281 541408290 0xfffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Zt:List J:=((a6 869219571 [] Tm).filter (X 0xfffffffffffffffffffffffff 34905131040 38177220705 11)).map (fun l=>⟨true,0,Nat.sub 38177220705 (U l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(2929344,6),(6923904,5)]
abbrev Tn:List E:=V 7190208 2654400 U0 G
abbrev Wq (k:ℕ) (s:J):Bool:=!O 7190208 2654400 4535808 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zu:List J:=((a6 7190208 [] Tn).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(46171077312,8),(61203521088,7),(28991141568,7)]
abbrev To:List E:=V 63351013056 9663840448 U1 (B 4063)
abbrev Wr (k:ℕ) (s:J):Bool:=!O 63351013056 9663840448 53687172608 0x3fffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zv:List J:=((a6 63351013056 [] To).filter (X 0x3fffffffffffff 133152 137312 8)).map (fun l=>⟨true,0,Nat.sub 137312 (U l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(37590282240,7),(52613550129,6),(52626194481,6),(20406075411,6)]
abbrev Tp:List E:=V 54774411315 1082785809 U2 (B 4063)
abbrev Ws (k:ℕ) (s:J):Bool:=!O 54774411315 1082785809 53691625506 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zw:List J:=((a6 54774411315 [] Tp).filter (X 0xfffffffffffffff 8521760 9054369 8)).map (fun l=>⟨true,0,Nat.sub 9054369 (U l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(53435633664,6),(839065650,6),(587345955,6),(38168309760,6)]
abbrev Tq:List E:=V 55616679987 1392640017 U3 G
abbrev Wt (k:ℕ) (s:J):Bool:=!O 55616679987 1392640017 54224039970 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zx:List J:=((a6 55616679987 [] Tq).filter (X 0x7fffffffffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (U l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(52613550129,6)]
abbrev Tr:List E:=V 53435633713 1359085585 U4 (B 4063)
abbrev Wu (k:ℕ) (s:J):Bool:=!O 53435633713 1359085585 52076548128 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zy:List J:=((a6 53435633713 [] Tr).filter (X 0xfffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(54539264050,9),(54774411315,9),(20724842515,8),(55616679987,8),(38177484800,8),(596520995,8),(855846963,7),(9318435,6),(323747859,6),(851968050,6)]
abbrev Ts:List E:=V 55630049331 1401552913 U5 (B 3711)
abbrev Wv (k:ℕ) (s:J):Bool:=!O 55630049331 1401552913 54228496418 0x7ffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Zz:List J:=((a6 55630049331 [] Ts).filter (X 0x7ffffffffffffffffffffffff 585610922974906400 658812217445722209 10)).map (fun l=>⟨true,0,Nat.sub 658812217445722209 (U l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(4981971,7)]
abbrev Tt:List E:=V 5059795 524497 U6 (B 3711)
abbrev Ww (k:ℕ) (s:J):Bool:=!O 5059795 524497 4535298 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev aA:List J:=((a6 5059795 [] Tt).filter (X 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(5059795,8),(9320675,8),(4981971,7),(13312050,6),(13110450,6),(9177315,6),(208050,6),(13315200,6)]
abbrev Tu:List E:=V 13581555 9044177 U7 (B 3711)
abbrev Wx (k:ℕ) (s:J):Bool:=!O 13581555 9044177 4537378 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev aB:List J:=((a6 13581555 [] Tu).filter (X 0x7fffffffffffffff 142971416741920 156374987057249 9)).map (fun l=>⟨true,0,Nat.sub 156374987057249 (U l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(174762,7),(108186,7),(208050,6)]
abbrev Tv:List E:=V 241338 163992 U8 (B 3967)
abbrev Wy (k:ℕ) (s:J):Bool:=!O 241338 163992 77346 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev aC:List J:=((a6 241338 [] Tv).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(241338,9),(11184810,8),(6817434,7),(13312050,6),(6923904,6),(13315200,6),(13110450,6)]
abbrev Tw:List E:=V 15445690 11174040 U9 (B 3711)
abbrev Wz (k:ℕ) (s:J):Bool:=!O 15445690 11174040 4271650 0xffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev aD:List J:=((a6 15445690 [] Tw).filter (X 0xffffffffffffffff 2233928386592 2443359168608 9)).map (fun l=>⟨true,0,Nat.sub 2443359168608 (U l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(7079643,9),(5059795,8),(108186,7),(45771,6),(2929344,6)]
abbrev Tx:List E:=V 7190235 2654425 V0 (B 3711)
abbrev Xa (k:ℕ) (s:J):Bool:=!O 7190235 2654425 4535810 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev aE:List J:=((a6 7190235 [] Tx).filter (X 0xffffffffffffffff 545392672 596519008 9)).map (fun l=>⟨true,0,Nat.sub 596519008 (U l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(1835463,5),(910,4)]
abbrev Ty:List E:=V 3933135 3670473 V1 (B 3709)
abbrev Xb (k:ℕ) (s:J):Bool:=!O 3933135 3670473 262662 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev aF:List J:=((a6 3933135 [] Ty).filter (X 0xffffffff 2080 2274 7)).map (fun l=>⟨true,0,Nat.sub 2274 (U l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(1430,4)]
abbrev Tz:List E:=V 224694 131472 V2 (B 3710)
abbrev Xc (k:ℕ) (s:J):Bool:=!O 224694 131472 93222 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev aG:List J:=((a6 224694 [] Tz).filter (X 0xffffffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (U l),l⟩)
abbrev V3:List (ℕ×ℕ):=[]
abbrev Ua:List E:=V 13110450 8913040 V3 (B 1663)
abbrev Xd (k:ℕ) (s:J):Bool:=!O 13110450 8913040 4197410 0xfffff 0 s.nb k s.ls s.pz s.ws
abbrev aH:List J:=((a6 13110450 [] Ua).filter (X 0xfffff 0 0 8)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(11451072,7),(7190208,7)]
abbrev Ub:List E:=V 15711936 11174080 V4 G
abbrev Xe (k:ℕ) (s:J):Bool:=!O 15711936 11174080 4537856 0xffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev aI:List J:=((a6 15711936 [] Ub).filter (X 0xffffffffffffff 2080 2080 7)).map (fun l=>⟨true,0,Nat.sub 2080 (U l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(116508,6),(108186,6),(58240,4),(1430,4),(910,4)]
abbrev Uc:List E:=V 124830 33176 V5 G
abbrev Xf (k:ℕ) (s:J):Bool:=!O 124830 33176 91654 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev aJ:List J:=((a6 124830 [] Uc).filter (X 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (U l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(11448363,7),(13578291,7)]
abbrev Ud:List E:=V 15708219 11173913 V6 G
abbrev Xg (k:ℕ) (s:J):Bool:=!O 15708219 11173913 4534306 0xffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev aK:List J:=((a6 15708219 [] Ud).filter (X 0xffffffffffffff 2080 2080 7)).map (fun l=>⟨true,0,Nat.sub 2080 (U l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(436315776,6),(436209306,6)]
abbrev Ue:List E:=V 436315802 436240536 V7 (B 3695)
abbrev Xh (k:ℕ) (s:J):Bool:=!O 436315802 436240536 75266 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev aL:List J:=((a6 436315802 [] Ue).filter (X 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (U l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(2884288,4)]
abbrev Uf:List E:=V 11814044352 9666298048 V8 (B 3551)
abbrev Xi (k:ℕ) (s:J):Bool:=!O 11814044352 9666298048 2147746304 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev aM:List J:=((a6 11814044352 [] Uf).filter (X 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (U l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(9320675,9),(11184810,9),(11448363,7),(2884299,8),(2929344,7)]
abbrev Ug:List E:=V 11451115 11174089 V9 (B 3703)
abbrev Xj (k:ℕ) (s:J):Bool:=!O 11451115 11174089 277026 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev aN:List J:=((a6 11451115 [] Ug).filter (X 0x7fffffffffffffff 545392672 596260961 10)).map (fun l=>⟨true,0,Nat.sub 596260961 (U l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(13110450,9)]
abbrev Fq:List E:=V 15711995 11174105 K1 (B 1663)
abbrev Gd (k:ℕ) (s:J):Bool:=!O 15711995 11174105 4537890 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hk:List J:=((a6 15711995 [] Fq).filter (fun l=>d7 15711995 [] l&&X 0xfffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev K2:List (ℕ×ℕ):=[(7190235,10),(15711936,8),(15708219,8),(9320675,9),(212211,9),(241338,9),(108186,7)]
abbrev Fr:List E:=V 15711995 11174105 K2 (B 3707)
abbrev Ge (k:ℕ) (s:J):Bool:=!O 15711995 11174105 4537890 0xfffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Hl:List J:=((a6 15711995 [34905131040] Fr).filter (fun l=>d7 15711995 [34905131040] l&&X 0xfffffffffffffffffffffffff 2233928386592 2510987868385 11 l)).map (fun l=>⟨true,0,Nat.sub 2510987868385 (U l),l⟩)
abbrev K3:List (ℕ×ℕ):=[(11451115,11)]
abbrev Fs:List E:=V 15711995 11174105 K3 (B 3703)
abbrev Gf (k:ℕ) (s:J):Bool:=!O 15711995 11174105 4537890 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hm:List J:=((a6 15711995 [258048,34905131040] Fs).filter (fun l=>d7 15711995 [258048,34905131040] l&&X 0xfffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev K4:List (ℕ×ℕ):=[(7079643,9),(241338,9),(11451115,10),(13581555,10),(15708219,8),(15711936,8),(108186,7),(6817434,7)]
abbrev J1:List E:=V 15711995 11174105 K4 (B 3711)
abbrev m0 (k:ℕ) (s:J):Bool:=!O 15711995 11174105 4537890 0xfffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev K9:List J:=((a6 15711995 [16515072,258048,34905131040] J1).filter (fun l=>d7 15711995 [16515072,258048,34905131040] l&&X 0xfffffffffffffffffffffffff 142971416741920 160841752516770 11 l)).map (fun l=>⟨true,0,Nat.sub 160841752516770 (U l),l⟩)
abbrev p9:List J:=[254,253,255].map (fun m=>let l:=v8 J1 m;⟨true,0,Nat.sub 160841752516770 (U l),l⟩)
abbrev y0:List J:=(p9.drop 2).flatMap (i9 15711995 0xfffffffffffffffffffffffff 142971416741920 10)
abbrev W0:List (ℕ×ℕ):=[(15711995,12)]
abbrev Uh:List E:=V 16777215 12222937 W0 (B 3711)
abbrev Xk (k:ℕ) (s:J):Bool:=!O 16777215 12222937 4554278 0xffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev aO:List J:=((a6 16777215 [] Uh).filter (X 0xffffffffffffffffffffffffffffffffffff 32 31 11)).map (fun l=>⟨true,0,Nat.sub 31 (U l),l⟩)
abbrev L4:List (ℕ×ℕ):=[(46182349504,10)]
abbrev Ij:List E:=V 68719476735 10195993049 L4 (B 2015)
abbrev L6:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ik:List E:=V 68719476735 10195993049 L6 (B 2031)
abbrev L7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Il:List E:=V 68719476735 10195993049 L7 (B 2039)
abbrev L9:List (ℕ×ℕ):=[(732871403,11)]
abbrev Im:List E:=V 68719476735 10195993049 L9 (B 2043)
abbrev M0:List (ℕ×ℕ):=[(732871403,11)]
abbrev In:List E:=V 68719476735 10195993049 M0 (B 2045)
abbrev M1:List (ℕ×ℕ):=[(732871403,11)]
abbrev Io:List E:=V 68719476735 10195993049 M1 (B 2046)
abbrev M2:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Ip:List E:=V 68719476735 10195993049 M2 (B 2047)
abbrev M3:List (ℕ×ℕ):=[(28998108864,9)]
abbrev Iq:List E:=V 68719476735 10195993049 M3 (B 3039)
abbrev M4:List (ℕ×ℕ):=[(852176050,10)]
abbrev Ir:List E:=V 68719476735 10195993049 M4 (B 3055)
abbrev M5:List (ℕ×ℕ):=[(13315250,9)]
abbrev Is:List E:=V 68719476735 10195993049 M5 (B 3063)
abbrev M6:List (ℕ×ℕ):=[(13315250,9)]
abbrev It:List E:=V 68719476735 10195993049 M6 (B 3067)
abbrev M7:List (ℕ×ℕ):=[(241338,9)]
abbrev Iu:List E:=V 68719476735 10195993049 M7 (B 3069)
abbrev M8:List (ℕ×ℕ):=[(13315250,9)]
abbrev Iv:List E:=V 68719476735 10195993049 M8 (B 3070)
abbrev M9:List (ℕ×ℕ):=[(13315250,9)]
abbrev Iw:List E:=V 68719476735 10195993049 M9 (B 3071)
abbrev N0:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Ix:List E:=V 68719476735 10195993049 N0 (B 3551)
abbrev N1:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Iy:List E:=V 68719476735 10195993049 N1 (B 3567)
abbrev N2:List (ℕ×ℕ):=[(732871403,11)]
abbrev Iz:List E:=V 68719476735 10195993049 N2 (B 3575)
abbrev N3:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ja:List E:=V 68719476735 10195993049 N3 (B 3579)
abbrev N4:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jb:List E:=V 68719476735 10195993049 N4 (B 3581)
abbrev N5:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jc:List E:=V 68719476735 10195993049 N5 (B 3582)
abbrev N6:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jd:List E:=V 68719476735 10195993049 N6 (B 3583)
abbrev N7:List (ℕ×ℕ):=[(57811623232,12)]
abbrev Je:List E:=V 68719476735 10195993049 N7 (B 3679)
abbrev N8:List (ℕ×ℕ):=[(869219571,12)]
abbrev Jf:List E:=V 68719476735 10195993049 N8 (B 3695)
abbrev N9:List (ℕ×ℕ):=[(7604061,9),(55630049331,11),(14114165,10),(48330365760,10),(11274987,9),(15445690,10)]
abbrev Jg:List E:=V 68719476735 10195993049 N9 (B 3703)
abbrev O0:List (ℕ×ℕ):=[(212211,9),(48330365760,10),(57811619893,11),(241338,9),(11983725,10),(7722845,10)]
abbrev Jh:List E:=V 68719476735 10195993049 O0 (B 3707)
abbrev O1:List (ℕ×ℕ):=[(249660,9),(7079643,9),(11983725,10),(14114165,10),(16110060480,8)]
abbrev Ji:List E:=V 68719476735 10195993049 O1 (B 3709)
abbrev O2:List (ℕ×ℕ):=[(11451115,10),(852172850,9),(7079643,9),(224694,8)]
abbrev Jj:List E:=V 68719476735 10195993049 O2 (B 3710)
abbrev O3:List (ℕ×ℕ):=[(16777215,12)]
abbrev Jk:List E:=V 68719476735 10195993049 O3 (B 3711)
abbrev O4:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Jl:List E:=V 68719476735 10195993049 O4 (B 3807)
abbrev O5:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jm:List E:=V 68719476735 10195993049 O5 (B 3823)
abbrev O6:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jn:List E:=V 68719476735 10195993049 O6 (B 3831)
abbrev O7:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Jo:List E:=V 68719476735 10195993049 O7 (B 3835)
abbrev O8:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jp:List E:=V 68719476735 10195993049 O8 (B 3837)
abbrev O9:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jq:List E:=V 68719476735 10195993049 O9 (B 3838)
abbrev P0:List (ℕ×ℕ):=[(766958445,11)]
abbrev Jr:List E:=V 68719476735 10195993049 P0 (B 3839)
abbrev P1:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Js:List E:=V 68719476735 10195993049 P1 (B 3935)
abbrev P2:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jt:List E:=V 68719476735 10195993049 P2 (B 3951)
abbrev P3:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Ju:List E:=V 68719476735 10195993049 P3 (B 3959)
abbrev P4:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jv:List E:=V 68719476735 10195993049 P4 (B 3963)
abbrev P5:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jw:List E:=V 68719476735 10195993049 P5 (B 3965)
abbrev P6:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jx:List E:=V 68719476735 10195993049 P6 (B 3966)
abbrev P7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jy:List E:=V 68719476735 10195993049 P7 (B 3967)
abbrev P8:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Jz:List E:=V 68719476735 10195993049 P8 (B 3999)
abbrev P9:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ka:List E:=V 68719476735 10195993049 P9 (B 4015)
abbrev Q0:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Kb:List E:=V 68719476735 10195993049 Q0 (B 4023)
abbrev Q1:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kc:List E:=V 68719476735 10195993049 Q1 (B 4027)
abbrev Q2:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kd:List E:=V 68719476735 10195993049 Q2 (B 4029)
abbrev Q3:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ke:List E:=V 68719476735 10195993049 Q3 (B 4030)
abbrev Q4:List (ℕ×ℕ):=[(766958445,11)]
abbrev Kf:List E:=V 68719476735 10195993049 Q4 (B 4031)
abbrev Q5:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Kg:List E:=V 68719476735 10195993049 Q5 (B 4063)
abbrev Q6:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kh:List E:=V 68719476735 10195993049 Q6 (B 4079)
abbrev Q7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ki:List E:=V 68719476735 10195993049 Q7 (B 4087)
abbrev Q8:List (ℕ×ℕ):=[(766958445,11)]
abbrev Kj:List E:=V 68719476735 10195993049 Q8 (B 4091)
abbrev Q9:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Kk:List E:=V 68719476735 10195993049 Q9 (B 4093)
abbrev R0:List (ℕ×ℕ):=[(766958445,11)]
abbrev Kl:List E:=V 68719476735 10195993049 R0 (B 4094)
abbrev R1:List (ℕ×ℕ):=[(766958445,11)]
abbrev Km:List E:=V 68719476735 10195993049 R1 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kT:Z 910 392 518 0x1ff 0 0 3 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kU:Z 13110450 8913040 4197410 0xfffff 32 34 6 x3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kV:Z 45771 32969 12802 0xfffff 32 33 5 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kW:Z 108186 32920 75266 0xfffff 32 33 5 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:Z 48318569280 9663840576 38654728704 0xfffffffff 133152 141473 8 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:Z 4981971 524497 4457474 0xfffff 32 34 6 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:Z 715 201 514 0xff 0 0 3 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:Z 2928651 2654217 274434 0xfffff 32 33 5 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:Z 10915881 10649609 266272 0x3ffff 32 33 5 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:Z 46182346752 9674850304 36507496448 0x7ffffffff 133152 137312 7 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:Z 688036416 151158848 536877568 0xfffff 32 34 6 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:Z 178923 164041 14882 0xfffffffff 8521760 8788065 7 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:Z 2884299 2621641 262658 0x3ffff 32 33 5 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:Z 46182349504 9674850496 36507499008 0x7fffffffffffffff 32 32 9 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:Z 46182349504 9674850496 36507499008 0x7fffffffffffffff 8521760 9316450 9 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:Z 46182349504 9674850496 36507499008 0x7fffffffffffffff 142971416741920 156374987061346 9 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:Z 104025 32857 71168 0xfffff 32 33 5 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:Z 975 457 518 0x7fff 32 32 4 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:Z 7079643 2621657 4457986 0x7ffffffff 34905131040 38177220705 8 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:Z 11274987 11010249 264738 0x7ffffffff 133152 141409 8 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:Z 1835463 1573313 262150 0x3ffff 32 32 4 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:Z 732692523 195559433 537133090 0xffffffff 2080 2144 6 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:Z 79059 209 78850 0xfffff 32 32 4 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:Z 988286592 447217792 541068800 0x7ffffffff 32 32 5 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:Z 732695275 195559625 537135650 0xfffffffffffffff 9150170671482912 9722125057927265 8 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:Z 184550091 184549577 514 0x3fff 32 33 5 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:Z 732868608 195723264 537145344 0xffffffff 133152 137312 7 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:Z 6030807 1573329 4457478 0x7ffffffff 545392672 579475488 6 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:Z 11448363 11173897 274466 0x7ffffffff 32 32 6 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:Z 721599211 184713417 536885794 0x7fffffffffffffff 2233928386592 2373548644448 8 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:Z 732871360 195723456 537147904 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:Z 732868651 195723273 537145378 0xfffffffffffffff 545392672 562436192 8 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 33 10 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 545392672 613300321 10 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 545392672 596514978 10 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 33 10 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 32 32 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Z 732871403 195723465 537147938 0xffffffffffffffffffffffff 628794940589399504710666272 688051495048664163190970466 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:Z 56720621568 344981504 56375640064 0xfffff 32 33 5 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:Z 28998108864 9666298048 19331810816 0xfffffffff 32 34 8 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Z 839068850 302121104 536947746 0x7ffffffff 133152 141409 7 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Z 852176050 311034000 541142050 0xffffffffffffff 8521760 9320609 9 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Z 208050 131216 76834 0x3ffff 0 0 5 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Z 241338 163992 77346 0x7ffffffff 133152 141409 8 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Z 54539062400 310902912 54228159488 0x7ffffffff 32 33 7 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Z 79059 209 78850 0xfffff 32 33 5 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Z 55629843648 1401422016 54228421632 0xffffffffffffffff 34905131040 38177487073 9 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Z 54761041971 1073872913 53687169058 0xffffffff 32 34 6 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:Z 55616679987 1392640017 54224039970 0x7fffffffffffffff 133152 141473 8 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:Z 28991141568 9663709376 19327432192 0x7ffffffff 32 33 7 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:Z 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 596256929 11 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:Z 436315802 436240536 75266 0x7ffffffff 2080 2209 7 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Z 869219520 327811264 541408256 0xffffffffffffffff 8521760 9058465 9 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:Z 596520960 59375616 537145344 0xfffff 32 35 7 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Z 869010675 327680209 541330466 0x7fffffffffffffff 32 33 9 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Z 869010675 327680209 541330466 0x7fffffffffffffff 545392672 596256865 9 J9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Z 869010675 327680209 541330466 0x7fffffffffffffff 9150170671482912 10007999171934369 9 K0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:Z 13372659 8913105 4459554 0xfffffffff 133152 141409 8 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:Z 869219571 327811281 541408290 0xfffffffffffffffffffffffff 34905131040 38177220705 11 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Z 7190208 2654400 4535808 0x7ffffffff 2080 2144 6 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:Z 63351013056 9663840448 53687172608 0x3fffffffffffff 133152 137312 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Z 54774411315 1082785809 53691625506 0xfffffffffffffff 8521760 9054369 8 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Z 55616679987 1392640017 54224039970 0x7fffffffffffffff 8521760 8788065 7 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Z 53435633713 1359085585 52076548128 0xfffffffff 32 32 6 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Z 55630049331 1401552913 54228496418 0x7ffffffffffffffffffffffff 585610922974906400 658812217445722209 10 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:Z 5059795 524497 4535298 0x7ffffffff 32 32 7 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:Z 13581555 9044177 4537378 0x7fffffffffffffff 142971416741920 156374987057249 9 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:Z 241338 163992 77346 0x7ffffffff 133152 141409 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:Z 15445690 11174040 4271650 0xffffffffffffffff 2233928386592 2443359168608 9 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:Z 7190235 2654425 4535810 0xffffffffffffffff 545392672 596519008 9 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:Z 3933135 3670473 262662 0xffffffff 2080 2274 7 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:Z 224694 131472 93222 0xffffffff 32 35 7 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:Z 13110450 8913040 4197410 0xfffff 0 0 8 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:Z 15711936 11174080 4537856 0xffffffffffffff 2080 2080 7 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:Z 124830 33176 91654 0x7ffffffff 545392672 579479584 6 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:Z 15708219 11173913 4534306 0xffffffffffffff 2080 2080 7 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:Z 436315802 436240536 75266 0x7ffffffff 2080 2210 8 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:Z 11814044352 9666298048 2147746304 0x3ffff 32 35 7 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:Z 11451115 11174089 277026 0x7fffffffffffffff 545392672 596260961 10 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Z 15711995 11174105 4537890 0xfffffffffffffffffffffffff 32 34 11 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Z 15711995 11174105 4537890 0xfffffffffffffffffffffffff 2233928386592 2510987868385 11 K2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Z 15711995 11174105 4537890 0xfffffffffffffffffffffffff 32 32 11 K3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Z 15711995 11174105 4537890 0xfffffffffffffffffffffffff 142971416741920 160841752516770 11 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:Z 16777215 12222937 4554278 0xffffffffffffffffffffffffffffffffffff 32 31 11 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 L4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38194264228 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177745124 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630077732 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9849123 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:(((N [(8,9),(9,23),(8,22),(7,19),(2,3),(3,5),(2,4)] 13107250 910 G G&&N [(11,23),(11,5),(23,35),(5,33),(11,32),(11,7),(7,19),(5,1),(11,10),(10,17),(1,22),(1,4),(7,15),(5,14),(4,9),(1,8)] 47244823296 13110450 (B 3839) (B 4094))&&(N [(3,2),(2,1),(1,15),(1,8),(1,7),(3,13),(2,12),(1,6)] 45760 910 G G&&N [(3,1),(3,0),(1,13),(13,33),(0,7),(7,32),(3,30),(1,14),(0,8)] 13958697792 45771 G G))&&((N [(2,10),(2,8),(3,7),(2,4),(1,9)] 1690 910 G G&&N [(13,16),(13,15),(16,35),(15,32),(7,10),(13,30),(7,9),(10,17),(9,14),(1,4),(7,12),(1,3),(4,11),(3,8),(1,6)] 39728601408 108186 G G)&&(((B 3807)).all (fun a=>((B 3839)).contains a)&&N [(32,31),(31,35),(30,33),(13,11),(11,14),(9,12),(8,7),(7,17),(6,15)] 46171077312 48318569280 (B 2015) (B 3807))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((N [(2,1),(1,22),(3,19),(2,18),(3,8),(3,4),(2,0),(1,9),(0,7)] 4980755 910 G G&&N [(18,6),(0,33),(6,31),(18,30),(0,4),(4,22),(0,10),(10,15),(0,1),(6,19),(6,7),(4,13),(1,12),(0,9)] 11811205824 4981971 (B 3583) (B 4094))&&(N [(1,5),(1,4),(5,35),(19,23),(5,22),(5,7),(4,11),(1,10),(11,31),(10,30),(7,18),(5,17),(4,13),(1,12)] 37590282240 13110450 (B 4063) (B 4094)&&N [(6,9),(9,21),(7,19),(6,18),(0,3)] 2883595 715 G G))&&((N [(3,33),(1,31),(0,30)] 11814088704 2928651 (B 4063) (B 4094)&&N [(7,6),(6,9),(9,17),(7,15),(6,12),(1,5),(0,3)] 167977 715 G G)&&(N [(5,35),(3,33),(0,30)] 44034330624 10915881 (B 4063) (B 4094)&&N [(6,7),(0,1),(9,29),(7,27),(6,24),(3,17),(1,15),(0,12)] 688033792 715 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((N [(29,35),(27,33),(24,30),(17,23),(15,21),(12,18)] 44034165312 688036416 (B 3551) (B 3567)&&N [(12,0),(0,18),(12,15),(0,3),(0,21),(18,35),(15,33),(3,31),(12,23),(3,13),(0,19),(3,11),(1,9),(0,7)] 45108169344 2928651 (B 3583) (B 4094))&&(N [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] 174762 108186 G G&&N [(7,17),(7,10),(12,9),(10,1),(10,11),(9,6),(7,4),(6,3),(4,13),(4,5),(3,0),(1,16),(0,15)] 145635 108186 G G))&&((N [(7,17),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] 170601 45771 G G&&N [(5,35),(3,33),(1,31),(0,30)] 46171077312 178923 G G)&&(N [(13,12),(12,15),(7,9),(15,35),(13,31),(12,30),(7,1),(9,23),(7,0),(6,3),(3,19),(1,18),(0,11)] 37590141120 45771 G G&&N [(21,7),(19,6),(18,9),(9,1),(7,0),(6,3),(3,33),(1,31),(0,30)] 11814044352 2884299 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((N [(13,16),(13,15),(16,35),(15,31),(13,10),(7,9),(10,30),(9,17),(7,4),(1,3),(4,12),(3,11),(1,6)] 37581109440 108186 G G&&N [(1,3),(3,6),(1,9),(6,35),(0,33),(9,30),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] 44034165312 45771 G G)&&(N [(15,13),(15,4),(16,35),(15,3),(13,1),(1,10),(10,33),(4,31),(3,17),(1,11)] 45097331328 108186 G G&&((B 3551)).all (fun a=>((B 3583)).contains a)))&&((((B 3551)).all (fun a=>((B 4063)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))&&(((B 4063)).all (fun a=>a==8726282760||((B 3551)).contains a)&&((B 4063)).all (fun a=>a==34905131040||((B 2015)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((N [(6,21),(10,22),(6,18),(7,19),(6,9),(0,3)] 6817434 4981971 (B 4094) (B 4094)&&N [(7,15),(3,6),(1,12)] 37449 715 G G)&&(N [(16,22),(15,21),(12,18)] 6555225 104025 (B 4094) (B 4094)&&N [(2,10),(2,8),(3,7),(2,4),(1,9),(0,6)] 1755 975 G G))&&((N [(2,0),(0,3),(3,1),(1,22),(2,21),(0,19),(3,18),(2,8),(3,6),(2,4),(1,9),(0,7)] 7077915 975 G G&&N [(4,23),(4,22),(4,11),(1,18),(0,21),(3,19),(4,10),(4,5),(3,6),(1,9),(0,7)] 11274987 7079643 (B 4087) (B 4094))&&(N [(19,23),(19,7),(19,21),(7,22),(7,11),(7,10),(7,9),(1,4),(4,18),(4,5),(1,6),(1,3)] 10750569 4981971 (B 4031) (B 4094)&&N [(19,23),(19,7),(1,18),(1,11),(7,6),(6,0),(0,22),(0,5),(1,10),(0,4)] 9177315 4981971 (B 4031) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((N [(19,7),(15,23),(11,13),(1,18),(7,6),(6,0),(5,12),(0,21),(1,9),(0,3)] 2929355 11274987 (B 4093) (B 4031)&&N [(1,0),(1,3),(7,6),(6,9),(0,29),(3,25),(1,24),(9,23),(7,19),(6,18),(3,13),(3,5),(1,12),(0,15)] 596377635 45771 G G)&&(N [(8,7),(7,9),(9,20),(8,19),(7,18),(0,3)] 1835015 910 G G&&N [(2,8),(8,20),(2,0),(20,29),(0,27),(8,24),(2,23),(6,21),(2,1),(1,7),(2,5),(1,3),(0,19)] 698613801 1835463 G G))&&((N [(25,27),(19,21),(1,3),(5,11),(3,9),(1,7),(0,6)] 732695232 732692523 G G&&N [(7,6),(6,23),(7,21),(9,18),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] 10750569 45771 G G)&&(N [(9,10),(3,4)] 1235 715 G G&&N [(10,7),(7,6),(7,4),(6,1),(4,0),(1,29),(10,28),(0,27),(1,16),(10,13),(0,12),(7,23),(6,22),(4,21),(1,11),(0,9)] 954207744 79059 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((N [(5,3),(21,25),(5,1),(9,29),(7,23),(5,10),(3,28),(1,22)] 715655850 988286592 G G&&N [(12,6),(12,0),(6,29),(0,27),(12,25),(6,16),(6,11),(6,10),(0,4),(6,9),(4,13),(4,5),(0,7),(0,3)] 704645802 79059 G G)&&(N [(1,3),(3,6),(1,9),(6,29),(0,27),(9,24),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] 698616384 45771 G G&&N [(7,23),(6,19),(9,18),(9,1),(9,11),(7,0),(6,3),(3,13),(3,5),(1,12),(0,15)] 9177315 45771 G G))&&((N [(15,13),(17,23),(15,19),(13,22),(9,1),(5,11),(4,3),(3,7),(1,10)] 174762 13110450 (B 4093) (B 4094)&&N [(7,23),(6,10),(10,19),(6,18),(7,22),(7,1),(10,17),(7,0),(6,4),(4,13),(1,12),(0,11)] 9320640 4981971 (B 4093) (B 4094))&&(N [(1,0),(4,7),(0,29),(4,6),(1,10),(4,19),(1,18),(0,22),(10,25),(7,24),(6,23),(4,17),(1,13),(0,12)] 596520960 4981971 (B 4079) (B 4094)&&N [(1,0),(0,3),(3,29),(0,25),(3,24),(1,27),(3,7),(1,6),(0,9),(9,23),(7,21),(6,19),(3,17),(1,15),(0,13)] 715825152 184550091 (B 4079) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((N [(5,29),(3,27),(0,24)] 698781696 10915881 (B 4079) (B 4094)&&N [(15,21),(21,7),(21,6),(7,3),(7,0),(15,24),(1,12),(12,18),(9,29),(7,17),(6,23),(3,25),(1,13),(0,19)] 184595147 732868608 (B 3583) (B 4079))&&(N [(24,25),(12,13),(6,7)] 704817792 688036416 (B 3567) (B 3567)&&N [(3,21),(15,4),(4,22),(4,10),(10,13),(9,1),(3,19),(3,7),(4,12),(3,0),(1,18),(0,6)] 2929355 7079643 (B 3583) (B 4094)))&&((N [(5,35),(3,33),(1,31),(0,30)] 11451115 46182349504 (B 4094) (B 4063)&&N [(12,0),(0,15),(6,3),(3,9),(15,29),(12,11),(11,25),(9,24),(0,23),(6,19),(5,13),(3,18),(0,7)] 596520995 178923 G G)&&(N [(15,21),(15,27),(15,13),(21,12),(3,9),(9,7),(15,23),(13,5),(12,29),(9,18),(7,0),(5,24),(5,6),(3,19),(0,25)] 184595147 732692523 G G&&N [(13,15),(15,22),(13,20),(12,18),(1,10),(3,8),(3,7),(3,4),(1,9),(1,2),(0,6)] 5506389 45771 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((N [(13,15),(15,22),(13,19),(12,18),(1,10),(3,7),(3,4),(1,9),(0,6)] 4981971 45771 G G&&N [(9,10),(3,4)] 1430 910 G G)&&(N [(9,22),(8,20),(7,19),(3,4)] 5767190 910 G G&&N [(6,8),(8,7),(10,29),(7,27),(6,25),(8,24),(10,4),(8,0),(4,2),(2,1),(1,22),(10,17),(0,18),(8,15),(7,20),(6,19),(4,13),(2,12),(1,11),(0,9)] 721599168 6030807 G G))&&((N [(4,15),(3,23),(15,19),(3,16),(3,13),(1,18),(4,17),(3,12),(4,9),(4,5),(3,0),(1,10),(0,7)] 9318435 108186 G G&&N [(18,23),(23,29),(21,27),(19,25),(18,24),(5,12),(3,15),(1,13),(0,17)] 721596459 11448363 G G)&&(N [(1,0),(1,7),(0,29),(0,13),(9,12),(7,27),(6,15),(3,24),(1,17),(0,11)] 688036416 45771 G G&&N [(4,3),(1,29),(3,25),(4,10),(7,9),(10,24),(9,17),(7,12),(4,13),(4,5),(3,0),(1,16),(0,15)] 587345955 108186 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((N [(1,0),(1,7),(7,6),(0,9),(9,29),(0,13),(9,12),(7,15),(6,27),(3,25),(1,17),(0,11)] 704817792 45771 G G&&N [(21,27),(15,13),(21,19),(19,25),(3,1),(15,23),(13,29),(3,18),(1,24),(5,12),(3,9),(1,7),(0,6)] 187478720 732692523 G G)&&(N [(23,24),(21,27),(19,25),(18,29),(0,5),(5,17),(3,15),(1,13),(0,12)] 732868608 732692523 G G&&N [(25,19),(17,3),(19,27),(19,21),(3,15),(17,0),(15,24),(3,18),(3,5),(1,29),(0,23),(5,13),(3,11),(1,9),(0,7)] 715827840 732692523 G G))&&((N [(6,0),(0,20),(18,29),(20,27),(6,24),(18,2),(6,19),(6,7),(2,1),(1,22),(0,23),(0,10),(8,21),(7,17),(6,4),(4,15),(2,12),(1,11),(0,9)] 698784320 6030807 G G&&N [(2,8),(2,20),(8,0),(0,29),(20,25),(2,10),(0,22),(0,1),(10,24),(8,23),(6,19),(4,17),(2,13),(1,12),(0,11)] 596523200 6030807 G G)&&(N [(9,6),(6,3),(3,0),(0,15),(15,29),(12,13),(9,25),(7,24),(6,23),(3,19),(1,18),(0,17)] 596520960 45771 G G&&N [(0,1),(12,13),(6,7),(3,21),(1,19),(0,18)] 2929344 45771 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((N [(3,1),(1,15),(15,23),(12,13),(0,9),(9,19),(6,7),(3,18),(1,17),(0,11)] 9320640 45771 G G&&N [(3,9),(15,23),(11,12),(9,19),(5,13),(3,18),(0,7)] 9320675 178923 G G)&&(((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3567)).all (fun a=>((B 4079)).contains a)))&&((((B 3583)).all (fun a=>a==1056964608||((B 3567)).contains a)&&(G).all (fun a=>a==63||((B 4094)).contains a))&&((G).all (fun a=>a==8726282760||((B 3583)).contains a)&&(G).all (fun a=>a==4032||((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:((((G).all (fun a=>a==16515072||((B 4087)).contains a)&&N [(5,35),(3,33),(1,31),(0,30)] 46903769792 732871403 G G)&&(N [(9,29),(7,28),(6,26),(3,23),(1,22),(0,20)] 886046720 715 G G&&N [(33,26),(32,30),(30,20),(20,21),(21,18),(26,10),(20,9),(18,34),(21,28),(20,6),(18,22),(10,35),(9,29),(6,23)] 26850100800 56720621568 (B 3039) (B 3807)))&&((N [(1,4),(1,9),(4,29),(3,10),(10,28),(9,25),(7,17),(3,13),(4,15),(3,5),(1,16)] 839065650 108186 G G&&N [(1,4),(4,3),(3,7),(7,29),(1,9),(1,13),(10,16),(9,28),(7,15),(4,25),(3,17),(1,11)] 839068800 108186 G G)&&(N [(12,6),(12,0),(6,29),(0,28),(12,25),(6,16),(6,11),(0,13),(4,7),(0,5)] 838864050 79059 G G&&N [(1,4),(4,0),(4,7),(1,10),(4,6),(0,29),(4,19),(1,22),(0,18),(10,28),(7,25),(6,23),(4,17),(1,16),(0,13)] 852172800 4981971 (B 4079) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((N [(1,0),(0,3),(3,19),(1,18),(19,29),(19,21),(18,28),(0,25),(3,23),(1,22),(3,13),(1,12),(0,15),(3,11),(1,10),(0,7)] 851971200 2928651 (B 4079) (B 4094)&&N [(1,0),(7,9),(0,29),(3,28),(1,25),(9,23),(7,22),(6,19),(3,13),(0,15),(3,5),(1,12),(0,4)] 851968050 45771 G G)&&(N [(16,15),(16,11),(15,7),(13,10),(11,9),(10,5),(9,1),(7,4),(5,3),(4,23),(3,19),(1,22)] 108186 13110450 (B 4093) (B 4094)&&N [(13,16),(5,11),(4,7),(1,10)] 208050 208050 (B 4093) (B 4094)))&&((N [(15,23),(11,16),(9,22),(5,13),(4,7),(3,19)] 13315250 241338 (B 3071) (B 4093)&&N [(5,25),(25,35),(3,19),(19,33),(1,13),(13,32),(0,7),(7,30),(5,26),(3,20),(1,14),(0,8)] 49085340480 732871403 G G)&&(N [(25,26),(19,20),(13,14),(7,8),(1,2)] 766958445 732871403 G G&&N [(31,32),(25,26),(19,20)] 54539059200 56720621568 (B 3679) (B 3807))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((N [(13,1),(13,19),(19,15),(1,21),(19,12),(21,34),(19,0),(15,31),(13,30),(12,28),(3,25),(1,24),(0,22)] 20724842496 2928651 (B 3967) (B 4094)&&N [(13,12),(12,15),(1,0),(1,3),(3,7),(1,6),(0,9),(15,35),(13,31),(12,30),(9,29),(7,25),(6,24),(3,23),(1,19),(0,18)] 38177341440 45771 G G)&&(N [(13,1),(1,16),(1,4),(7,10),(16,34),(13,31),(10,30),(10,12),(7,0),(4,22),(1,19),(0,18)] 20406076608 79059 (B 3967) (B 4094)&&((B 3679)).all (fun a=>((B 3967)).contains a)))&&((((B 3679)).all (fun a=>((B 3967)).contains a)&&N [(3,17),(2,16),(1,12),(3,9),(2,8),(3,5),(2,4),(1,0),(0,7)] 200753 910 G G)&&(N [(31,1),(25,30),(25,0),(13,35),(13,5),(12,29),(5,16),(1,34),(1,4),(0,28),(5,11),(4,10),(1,7),(0,6)] 55616683200 55616679987 (B 3679) (B 3710)&&N [(31,29),(31,32),(29,8),(29,12),(12,30),(14,6),(12,15),(8,33),(8,9),(15,25),(14,24),(6,35),(12,11),(11,23),(9,19),(8,18),(6,13)] 38177484800 48318569280 (B 3679) (B 3807))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:(((N [(31,23),(31,32),(23,15),(15,33),(14,9),(15,19),(14,18),(9,35),(11,12),(9,13),(8,7),(7,30)] 37590284480 48318569280 (B 3679) (B 3807)&&N [(33,32),(33,26),(32,30),(30,20),(26,16),(26,12),(20,10),(12,9),(20,6),(16,34),(15,28),(12,22),(10,35),(9,29),(6,23)] 26843649600 56720621568 (B 3039) (B 3807))&&(N [(10,35),(16,34),(10,29),(29,9),(9,33),(10,6),(9,12),(6,30),(6,7),(16,13),(15,28),(13,31),(12,25),(10,23),(9,22),(7,19),(6,17)] 54539264000 28991141568 (B 3679) (B 3039)&&N [(31,32),(25,26),(19,20),(13,14),(7,8)] 57811623232 55630052544 (B 3679) (B 3679)))&&((N [(4,3),(4,0),(3,12),(12,28),(0,6),(6,27),(4,25),(3,13),(0,7)] 436315776 104025 (B 4079) (B 4094)&&N [(8,28),(7,27),(6,25),(8,2),(6,1),(8,10),(7,0),(6,9),(2,20),(0,19),(2,4),(1,18),(0,3)] 436209306 1835463 G G)&&(N [(9,29),(9,27),(15,7),(9,25),(3,24),(15,23),(13,22),(3,10),(10,16),(9,19),(7,28),(1,4),(4,18),(3,11),(1,6)] 869010624 436315802 (B 3711) (B 4079)&&((B 3695)).all (fun a=>((B 3711)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((((B 3695)).all (fun a=>((B 4079)).contains a)&&((B 3695)).all (fun a=>((B 4079)).contains a))&&(N [(6,7),(0,1),(9,29),(7,25),(6,24),(3,23),(1,19),(0,18)] 596377600 715 G G&&N [(22,10),(7,6),(22,12),(6,17),(10,13),(17,4),(13,1),(12,0),(10,18),(7,23),(6,19),(4,24),(1,29),(0,25)] 4981971 596520960 (B 3710) (B 2031)))&&((N [(28,15),(15,22),(15,27),(15,21),(22,10),(22,12),(21,7),(15,24),(15,6),(15,4),(10,1),(12,0),(10,13),(7,25),(6,19),(4,17),(1,29),(0,23)] 323749075 732868608 (B 3711) (B 4079)&&N [(25,27),(17,23),(15,19),(12,18),(5,11),(1,9),(0,6)] 596377635 688036416 (B 3695) (B 3567))&&(N [(24,28),(24,27),(24,25),(12,15),(17,23),(15,22),(12,19),(4,1),(5,11),(4,6),(1,9)] 851968050 688036416 (B 3695) (B 3567)&&N [(6,28),(9,10),(6,27),(3,7),(3,4),(0,25)] 318768339 184550091 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j6:(((N [(10,18),(4,19),(0,7)] 4981971 4981971 (B 3967) (B 4094)&&N [(9,3),(9,6),(6,12),(3,29),(15,28),(12,25),(3,10),(10,16),(9,23),(0,4),(6,22),(4,19),(3,11),(0,7)] 851971200 104025 (B 3967) (B 4094))&&(N [(4,1),(1,23),(4,22),(3,19),(1,16),(3,13),(1,11),(4,15),(3,10),(4,7),(3,5),(1,9)] 13110450 108186 G G&&N [(12,6),(12,0),(6,29),(0,28),(12,25),(6,16),(6,11),(0,13),(4,7),(0,5)] 838864050 79059 (B 3967) (B 4094)))&&((((B 3695)).all (fun a=>((B 3711)).contains a)&&((B 3695)).all (fun a=>((B 3967)).contains a))&&(((B 3711)).all (fun a=>((B 3967)).contains a)&&((B 3711)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((((B 3711)).all (fun a=>((B 3967)).contains a)&&((B 3711)).all (fun a=>((B 3967)).contains a))&&(((B 3711)).all (fun a=>a==1056964608||((B 3695)).contains a)&&((B 3711)).all (fun a=>a==63||((B 3710)).contains a)))&&((N [(23,19),(23,17),(19,15),(18,12),(17,7),(15,5),(12,1),(5,29),(1,0),(7,27),(0,24),(5,11),(1,9),(0,6)] 9177315 688036416 (B 3709) (B 3567)&&((B 3709)).all (fun a=>((B 3967)).contains a))&&(N [(1,7),(7,29),(19,6),(7,4),(6,10),(4,22),(1,25),(10,24),(7,17),(6,13),(4,12),(1,11),(0,23)] 596520995 13372659 (B 3695) (B 3709)&&N [(1,19),(7,0),(19,18),(19,6),(18,29),(7,4),(6,22),(0,10),(1,28),(10,25),(7,17),(6,16),(4,23),(1,11),(0,13)] 852172850 13372659 (B 3695) (B 3709))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((((B 3695)).all (fun a=>((B 3711)).contains a)&&((B 3695)).all (fun a=>((B 4079)).contains a))&&(N [(22,11),(6,20),(11,10),(10,5),(9,1),(7,0),(7,8),(6,3),(5,4),(4,23),(3,19),(1,18),(1,2),(0,21)] 7604061 11274987 (B 3711) (B 4031)&&N [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] 6923904 79059 G G))&&((N [(18,22),(18,21),(22,35),(21,34),(19,33),(18,30),(6,7),(7,17),(7,9),(7,12),(10,16),(9,13),(7,11),(6,15)] 61203521088 7190208 G G&&N [(18,19),(22,34),(21,33),(19,31),(18,30),(12,13),(6,7)] 28991141568 7190208 G G)&&(N [(10,29),(29,34),(29,28),(29,12),(28,6),(12,30),(12,15),(16,9),(10,33),(16,11),(15,25),(9,35),(12,23),(11,22),(10,19),(9,5),(6,1),(5,13),(4,7),(1,31)] 54539264050 63351013056 (B 3711) (B 4063)&&N [(13,16),(16,15),(16,10),(15,35),(13,34),(7,9),(10,30),(9,17),(7,12),(1,5),(1,0),(0,3)] 52613550129 108186 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((N [(13,16),(13,15),(7,10),(7,9),(16,35),(15,34),(13,30),(10,23),(9,22),(7,18),(1,5),(1,0),(0,3)] 52626194481 108186 G G&&N [(13,15),(7,9),(16,34),(15,31),(13,30),(10,22),(9,19),(7,18),(0,3)] 20406075411 108186 G G)&&(N [(19,30),(13,34),(12,22),(4,17),(1,35),(0,23)] 54774411315 54774411315 (B 3711) (B 4063)&&N [(34,13),(28,15),(15,33),(15,25),(15,12),(21,24),(19,30),(15,22),(15,4),(13,1),(12,0),(4,17),(1,35),(0,23)] 20724842515 46182346752 (B 3711) (B 4063)))&&((N [(13,16),(16,15),(4,3),(3,7),(16,10),(15,35),(13,34),(1,9),(10,30),(9,29),(7,28),(4,24),(3,17),(1,12)] 53435633664 108186 G G&&N [(13,16),(13,15),(4,3),(3,7),(16,35),(15,31),(13,10),(1,9),(10,30),(9,29),(7,25),(4,24),(3,17),(1,12)] 38168309760 108186 G G)&&(N [(13,1),(13,7),(7,12),(13,0),(13,6),(1,15),(1,3),(0,9),(15,35),(13,5),(12,11),(11,31),(9,30),(7,29),(6,25),(5,24),(3,23),(1,19),(0,18)] 38177484800 178923 G G&&N [(25,13),(25,1),(25,30),(24,0),(12,29),(13,35),(12,5),(5,16),(0,28),(1,34),(0,4)] 855846963 53435633713 (B 3711) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7:(((N [(21,3),(3,28),(15,18),(21,25),(18,0),(18,12),(0,24),(15,22),(12,19),(3,4),(4,23),(3,1),(1,5),(0,17)] 323747859 10915881 (B 3967) (B 4094)&&((B 3711)).all (fun a=>((B 3967)).contains a))&&(N [(3,4),(4,15),(15,23),(13,16),(1,22),(3,19),(4,17),(3,9),(4,7),(3,5),(1,10)] 13312050 108186 G G&&N [(11,16),(5,13),(4,7)] 208050 208050 (B 3967) (B 4094)))&&((N [(6,12),(0,7),(0,13),(13,1),(12,23),(0,10),(10,16),(7,4),(6,22),(4,19),(1,17),(0,11)] 13315200 79059 (B 3967) (B 4094)&&((B 3711)).all (fun a=>((B 3967)).contains a))&&(((B 3711)).all (fun a=>((B 3967)).contains a)&&N [(19,20),(13,14),(7,8),(1,2)] 14114165 13581555 (B 3711) (B 3711))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j9:(((N [(31,32),(19,33),(19,20),(15,23),(13,35),(13,14),(11,12),(9,18),(7,30),(7,8)] 48330365760 46182349504 (B 3711) (B 4063)&&N [(15,13),(17,7),(15,19),(13,1),(1,10),(10,9),(9,22),(7,4),(1,11),(4,3),(3,23),(1,5)] 174762 13110450 (B 3967) (B 4094))&&(N [(16,15),(16,11),(15,23),(13,5),(11,9),(9,22),(5,3),(4,7),(3,19)] 108186 13110450 (B 3967) (B 4094)&&N [(11,7),(7,5),(9,33),(9,3),(15,23),(5,35),(11,1),(11,12),(9,18),(7,30),(5,13),(3,19),(1,31)] 11184810 46182346752 (B 3711) (B 4063)))&&((N [(18,6),(18,21),(6,22),(6,10),(0,4),(6,9),(4,19),(0,7),(0,3)] 6817434 4981971 (B 3967) (B 4094)&&N [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] 6923904 79059 (B 3967) (B 4094))&&(((B 3711)).all (fun a=>((B 3967)).contains a)&&((B 3711)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:(((((B 3711)).all (fun a=>((B 3967)).contains a)&&N [(12,9),(11,13),(10,16),(9,6),(7,17),(6,15),(1,5),(0,3)] 212211 241338 (B 4091) (B 4093))&&(N [(31,32),(25,26),(19,20),(13,14),(1,2)] 57811619893 55630049331 (B 3711) (B 3711)&&N [(20,14),(8,5),(20,33),(15,23),(14,35),(5,2),(11,12),(9,18),(8,30),(5,13),(3,19),(2,31),(0,7)] 11983725 46182349504 (B 3711) (B 4063)))&&((N [(22,11),(11,10),(10,5),(9,1),(7,0),(6,3),(5,4),(4,23),(3,19),(1,18),(0,21)] 7079643 11274987 (B 3711) (B 4031)&&((B 3711)).all (fun a=>((B 3967)).contains a))&&(N [(19,20),(13,14),(7,8),(1,2)] 7722845 7190235 (B 3711) (B 3711)&&N [(13,14),(7,8),(1,2)] 249660 241338 (B 3839) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((N [(3,33),(2,32),(1,31),(0,30)] 16110060480 3933135 (B 3709) (B 3709)&&N [(3,33),(15,23),(5,35),(11,12),(9,18),(0,30),(5,13),(3,19),(1,31),(0,7)] 11451115 46182349504 (B 3711) (B 4063))&&(N [(28,25),(25,23),(29,12),(28,6),(25,30),(23,15),(15,9),(9,33),(12,11),(15,22),(9,19),(11,35),(12,16),(11,13),(9,5),(6,1),(5,14),(4,8),(1,32)] 852172850 48318569280 (B 3710) (B 3807)&&N [(8,23),(8,7),(8,21),(8,6),(6,10),(10,20),(8,19),(6,18),(7,22),(7,2),(10,17),(7,1),(8,15),(7,0),(6,4),(4,13),(2,12),(1,11),(0,9)] 11451072 6030807 G G))&&((N [(13,14),(7,8),(1,2)] 116508 108186 G G&&N [(3,15),(2,14),(1,13)] 58240 910 G G)&&(N [(3,4),(3,1),(4,15),(2,14),(15,23),(14,22),(2,16),(2,13),(1,19),(3,18),(4,17),(2,12),(3,9),(4,8),(3,5),(2,0),(1,10),(0,7)] 13578291 124830 G G&&N [(23,19),(19,18),(19,13),(23,6),(19,30),(18,12),(6,7),(12,5),(13,32),(12,14),(5,9),(9,1),(8,0),(7,33),(6,15),(5,11),(1,35),(0,17)] 9320675 48318569280 (B 3707) (B 3807))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((N [(19,17),(19,7),(17,23),(1,11),(7,5),(11,18),(1,13),(7,6),(6,0),(5,22),(0,12),(1,10),(0,4)] 9320675 13372659 (B 3703) (B 3709)&&N [(15,21),(21,28),(15,27),(3,25),(3,13),(15,19),(13,1),(3,16),(3,12),(1,18),(3,10),(1,9),(0,7)] 436315776 2928651 (B 3967) (B 4094))&&(N [(21,15),(15,28),(21,27),(3,25),(3,10),(15,9),(9,7),(10,18),(9,12),(7,0),(0,4),(4,23),(3,17),(0,5),(0,1)] 436209306 10915881 (B 3967) (B 4094)&&((B 3695)).all (fun a=>((B 3967)).contains a)))&&((((B 3695)).all (fun a=>((B 3967)).contains a)&&N [(23,28),(21,27),(19,25),(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] 11184810 436315802 (B 3703) (B 3695))&&(N [(7,6),(7,9),(9,1),(7,0),(6,3),(3,21),(1,19),(0,18)] 2884288 715 G G&&N [(0,30),(3,33),(1,31),(1,18),(0,21),(3,19),(3,6),(1,9),(0,7)] 2884299 11814044352 (B 3703) (B 3551))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k0:(((N [(21,18),(21,24),(19,27),(18,29),(13,6),(13,9),(9,11),(11,7),(9,12),(7,15),(6,17)] 2929344 688036416 (B 3703) (B 3567)&&((B 3707)).all (fun a=>((B 3711)).contains a))&&(((B 3707)).all (fun a=>((B 4091)).contains a)&&((B 3707)).all (fun a=>((B 3967)).contains a)))&&((((B 3707)).all (fun a=>((B 3967)).contains a)&&((B 3711)).all (fun a=>a==16515072||((B 3703)).contains a))&&(((B 3711)).all (fun a=>a==258048||((B 3707)).contains a)&&((B 3711)).all (fun a=>a==34905131040||((B 1663)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))&&(((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3067)).all (fun a=>((B 3071)).contains a)))&&((((B 3069)).all (fun a=>((B 4093)).contains a)&&((B 3070)).all (fun a=>((B 3071)).contains a))&&(((B 3703)).all (fun a=>((B 3711)).contains a)&&((B 3703)).all (fun a=>((B 3711)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3703)).all (fun a=>((B 3711)).contains a)&&((B 3703)).all (fun a=>((B 3711)).contains a))&&(((B 3703)).all (fun a=>((B 4087)).contains a)&&((B 3703)).all (fun a=>((B 3711)).contains a)))&&((((B 3707)).all (fun a=>((B 3711)).contains a)&&((B 3707)).all (fun a=>((B 3711)).contains a))&&(((B 3707)).all (fun a=>((B 3711)).contains a)&&((B 3707)).all (fun a=>((B 3711)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t5:((((B 3709)).all (fun a=>((B 3839)).contains a)&&(((B 3709)).all (fun a=>((B 3711)).contains a)&&((B 3709)).all (fun a=>((B 3711)).contains a)))&&(((B 3709)).all (fun a=>((B 3711)).contains a)&&(((B 3710)).all (fun a=>((B 3711)).contains a)&&((B 3710)).all (fun a=>((B 3711)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lB:b9.all (kX 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:j1.all (kY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lD:lF.all (kZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:lG.all (lA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:iA.all (fV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:iB.all (fW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:iC.all (fX 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:iD.all (fY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:iE.all (fZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gX:iF.all (gA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gY:iG.all (gB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gZ:iH.all (gC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hB:iI.all (gD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:Px.all (Nj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:Py.all (Nk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:Pz.all (Nl 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC:iJ.all (gE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:iK.all (gF 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hG:iL.all (gG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hH:iM.all (gH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI:iN.all (gI 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hJ:iO.all (gJ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hO:iP.all (gK 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hQ:iQ.all (gL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hU:iR.all (gM 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hV:iS.all (gN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hW:iT.all (gO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX:iU.all (gP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hY:iV.all (gQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hZ:iW.all (gR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Zb.all (Vx 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Zc.all (Vy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gp:Hc.all (Fv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gq:Hd.all (Fw 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gr:He.all (Fx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gs:Hf.all (Fy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:Hg.all (Fz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:K8=q6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(q6.take 7).all (q5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:((q6.drop 7).take 4).all (q5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:(q6.drop 11).all (q5 10)=true:=by decide +kernel
lemma Fb:q6.all (q5 10)=true:=v7 q6 (q5 10) 7 Ej (l5 q6 (q5 10) 7 4 Ek El)
lemma Gu:K8.all (q5 10)=true:=B5 Es Fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Zd.all (Vz 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Ze.all (Wa 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Zf.all (Wb 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Zg.all (Wc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Zh.all (Wd 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Zi.all (We 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Zj.all (Wf 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Zk.all (Wg 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Zl.all (Wh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Zm.all (Wi 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Zn.all (Wj 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Zo.all (Wk 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:W1=w4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:w4.all (fun s=>!h8 1401553088 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gh:(f9.take 3).all (g6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gi:((f9.drop 3).take 1).all (g6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:((f9.drop 4).take 1).all (fun s=>!h8 1401553088 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dl:(j5.take 8).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:((j5.drop 8).take 8).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:((j5.drop 16).take 8).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:((j5.drop 24).take 8).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dp:((j5.drop 32).take 8).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:(j5.drop 40).all (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Gj:((f9.drop 4).take 1).all (g6 10)=true:=A8 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 7 ((f9.drop 4).take 1) Eg (v7 j5 (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws) 8 Dl (l5 j5 (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws) 8 8 Dm (l5 j5 (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws) 16 8 Dn (l5 j5 (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws) 24 8 Do (l5 j5 (fun s=>!O 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 s.nb 9 s.ls s.pz s.ws) 32 8 Dp Dq)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gk:((f9.drop 5).take 1).all (g6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gl:((f9.drop 6).take 8).all (g6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gm:(f9.drop 14).all (g6 10)=true:=by decide +kernel
lemma Sr:f9.all (g6 10)=true:=v7 f9 (g6 10) 3 Gh (l5 f9 (g6 10) 3 1 Gi (l5 f9 (g6 10) 4 1 Gj (l5 f9 (g6 10) 5 1 Gk (l5 f9 (g6 10) 6 8 Gl Gm))))
lemma Ss:w4.all (g6 11)=true:=A8 55630052544 1401553088 54228499456 0x7ffffffffffffffffffffffff 545392672 8 w4 Xl Sr
lemma Ya:W1.all (g6 11)=true:=B5 Sp Ss
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Zp.all (Wl 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Zq.all (Wm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Zr.all (Wn 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:Hh.all (Ga 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:Hi.all (Gb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:Hj.all (Gc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Zs.all (Wo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Zt.all (Wp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Zu.all (Wq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Zv.all (Wr 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Zw.all (Ws 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Zx.all (Wt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Zy.all (Wu 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Zz.all (Wv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:aA.all (Ww 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:aB.all (Wx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:aC.all (Wy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:aD.all (Wz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:aE.all (Xa 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:aF.all (Xb 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:aG.all (Xc 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:aH.all (Xd 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yu:aI.all (Xe 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:aJ.all (Xf 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:aK.all (Xg 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:aL.all (Xh 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:aM.all (Xi 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:aN.all (Xj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:Hk.all (Gd 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:Hl.all (Ge 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hm.all (Gf 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:K9=p9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:(p9.take 2).all (m0 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:(p9.drop 2).all (fun s=>!h8 11174105 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:(y0.take 12).all (m0 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Di:(y0.drop 12).all (m0 10)=true:=by decide +kernel
lemma Dy:y0.all (m0 10)=true:=v7 y0 (m0 10) 12 Dh Di
lemma En:(p9.drop 2).all (m0 11)=true:=A8 15711995 11174105 4537890 0xfffffffffffffffffffffffff 142971416741920 8 (p9.drop 2) Eh Dy
lemma Fc:p9.all (m0 11)=true:=v7 p9 (m0 11) 2 Em En
lemma Hb:K9.all (m0 11)=true:=B5 Et Fc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:aO.all (Xk 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:(let inpw:=Ij;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:(let inpw:=Ik;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:(let inpw:=Il;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:(let inpw:=Im;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:(let inpw:=In;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:(let inpw:=Io;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:(let inpw:=Ip;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:(let inpw:=Iq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:(let inpw:=Ir;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:(let inpw:=Is;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(let inpw:=It;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(let inpw:=Iu;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(let inpw:=Iv;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:(let inpw:=Iw;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(let inpw:=Ix;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:(let inpw:=Iy;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:(let inpw:=Iz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:(let inpw:=Ja;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:(let inpw:=Jb;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:(let inpw:=Jc;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:(let inpw:=Jd;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:(let inpw:=Je;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:(let inpw:=Jf;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:(let inpw:=Jg;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38194264228 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 38194264228 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:(let inpw:=Jh;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177745124 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 38177745124 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:(let inpw:=Ji;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630077732 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 630077732 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:(let inpw:=Jj;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9849123 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9849123 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Jk;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Jl;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Jm;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Jn;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Jo;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jp;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Jr;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Js;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Jt;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Ju;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Jv;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Jw;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Jx;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jy;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Jz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Ka;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Kb;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Kc;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Kd;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Ke;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Kf;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Kg;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Kh;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Ki;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Kj;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Kk;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Kl;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Km;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 910 G 3:=a8 kT a1 lB
lemma s1:H 13107250 G 3:=T (M':=910) (A':=G) [(8,9),(9,23),(8,22),(7,19),(2,3),(3,5),(2,4)] (a2 (b7 o6)) s0
lemma e1:H 13110450 (B 4094) 6:=a8 kU (F (a5 4094 (a4 s1)) a1) lC
lemma lH:H 47244823296 (B 3839) 6:=T (M':=13110450) (A':=(B 4094)) [(11,23),(11,5),(23,35),(5,33),(11,32),(11,7),(7,19),(5,1),(11,10),(10,17),(1,22),(1,4),(7,15),(5,14),(4,9),(1,8)] (a3 (b7 o6)) e1
lemma lI:H 45760 G 3:=T (M':=910) (A':=G) [(3,2),(2,1),(1,15),(1,8),(1,7),(3,13),(2,12),(1,6)] (a2 (b5 o6)) s0
lemma e9:H 45771 G 5:=a8 kV (F lI a1) lD
lemma lJ:H 13958697792 G 5:=T (M':=45771) (A':=G) [(3,1),(3,0),(1,13),(13,33),(0,7),(7,32),(3,30),(1,14),(0,8)] (a3 (b5 o6)) e9
lemma lK:H 1690 G 3:=T (M':=910) (A':=G) [(2,10),(2,8),(3,7),(2,4),(1,9)] (a2 (b6 o6)) s0
lemma f3:H 108186 G 5:=a8 kW (F lK a1) lE
lemma lL:H 39728601408 G 5:=T (M':=108186) (A':=G) [(13,16),(13,15),(16,35),(15,32),(7,10),(13,30),(7,9),(10,17),(9,14),(1,4),(7,12),(1,3),(4,11),(3,8),(1,6)] (a3 (b6 o6)) f3
lemma w8:H 48318569280 (B 3807) 8:=a8 eY (F (a9 (a2 (b2 o6)) lH) (F (a5 3807 (a4 lJ)) (F (a5 3807 (a4 lL)) a1))) gS
lemma iX:H 46171077312 (B 2015) 8:=T (M':=48318569280) (A':=(B 3807)) [(32,31),(31,35),(30,33),(13,11),(11,14),(9,12),(8,7),(7,17),(6,15)] (a3 (b2 o6)) w8
lemma iY:H 4980755 G 3:=T (M':=910) (A':=G) [(2,1),(1,22),(3,19),(2,18),(3,8),(3,4),(2,0),(1,9),(0,7)] (a2 (b7 o7)) s0
lemma k6:H 4981971 (B 4094) 6:=a8 eZ (F (a5 4094 (a4 iY)) a1) gT
lemma iZ:H 11811205824 (B 3583) 6:=T (M':=4981971) (A':=(B 4094)) [(18,6),(0,33),(6,31),(18,30),(0,4),(4,22),(0,10),(10,15),(0,1),(6,19),(6,7),(4,13),(1,12),(0,9)] (a3 (b7 o7)) k6
lemma D7:H 37590282240 (B 4063) 6:=T (M':=13110450) (A':=(B 4094)) [(1,5),(1,4),(5,35),(19,23),(5,22),(5,7),(4,11),(1,10),(11,31),(10,30),(7,18),(5,17),(4,13),(1,12)] (a2 (b5 o7)) e1
lemma k7:H 715 G 3:=a8 fA a1 gU
lemma jA:H 2883595 G 3:=T (M':=715) (A':=G) [(6,9),(9,21),(7,19),(6,18),(0,3)] (a3 (b5 o7)) k7
lemma w9:H 2928651 (B 4094) 5:=a8 fB (F (a5 4094 (a4 jA)) a1) gV
lemma Al:H 11814088704 (B 4063) 5:=T (M':=2928651) (A':=(B 4094)) [(3,33),(1,31),(0,30)] (a2 (b6 o7)) w9
lemma jB:H 167977 G 3:=T (M':=715) (A':=G) [(7,6),(6,9),(9,17),(7,15),(6,12),(1,5),(0,3)] (a3 (b6 o7)) k7
lemma z4:H 10915881 (B 4094) 5:=a8 fC (F (a5 4094 (a4 jB)) a1) gW
lemma jC:H 44034330624 (B 4063) 5:=T (M':=10915881) (A':=(B 4094)) [(5,35),(3,33),(0,30)] (a2 (b2 o7)) z4
lemma D8:H 46182346752 (B 4063) 7:=a8 fD (F D7 (F Al (F jC a1))) gX
lemma jD:H 688033792 G 3:=T (M':=715) (A':=G) [(6,7),(0,1),(9,29),(7,27),(6,24),(3,17),(1,15),(0,12)] (a3 (b2 o7)) k7
lemma q9:H 688036416 (B 3567) 6:=a8 fE (F (a5 3567 (a4 jD)) a1) gY
lemma jE:H 44034165312 (B 3551) 6:=T (M':=688036416) (A':=(B 3567)) [(29,35),(27,33),(24,30),(17,23),(15,21),(12,18)] (a2 (b7 o9)) q9
lemma jF:H 45108169344 (B 3583) 5:=T (M':=2928651) (A':=(B 4094)) [(12,0),(0,18),(12,15),(0,3),(0,21),(18,35),(15,33),(3,31),(12,23),(3,13),(0,19),(3,11),(1,9),(0,7)] (a3 (b7 o9)) w9
lemma jG:H 174762 G 5:=T (M':=108186) (A':=G) [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] (a2 (b5 o9)) f3
lemma Am:H 145635 G 5:=T (M':=108186) (A':=G) [(7,17),(7,10),(12,9),(10,1),(10,11),(9,6),(7,4),(6,3),(4,13),(4,5),(3,0),(1,16),(0,15)] (a3 (b5 o9)) f3
lemma An:H 170601 G 5:=T (M':=45771) (A':=G) [(7,17),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] (a2 (b6 o9)) e9
lemma x0:H 178923 G 7:=a8 fF (F jG (F Am (F e9 (F An a1)))) gZ
lemma Ao:H 46171077312 G 7:=T (M':=178923) (A':=G) [(5,35),(3,33),(1,31),(0,30)] (a3 (b6 o9)) x0
lemma Ap:H 37590141120 G 5:=T (M':=45771) (A':=G) [(13,12),(12,15),(7,9),(15,35),(13,31),(12,30),(7,1),(9,23),(7,0),(6,3),(3,19),(1,18),(0,11)] (a2 (b2 o9)) e9
lemma z5:H 2884299 G 5:=a8 fG (F k7 a1) hB
lemma jH:H 11814044352 G 5:=T (M':=2884299) (A':=G) [(21,7),(19,6),(18,9),(9,1),(7,0),(6,3),(3,33),(1,31),(0,30)] (a3 (b2 o9)) z5
lemma jI:H 37581109440 G 5:=T (M':=108186) (A':=G) [(13,16),(13,15),(16,35),(15,31),(13,10),(7,9),(10,30),(9,17),(7,4),(1,3),(4,12),(3,11),(1,6)] (a2 (b7 p0)) f3
lemma jJ:H 44034165312 G 5:=T (M':=45771) (A':=G) [(1,3),(3,6),(1,9),(6,35),(0,33),(9,30),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] (a3 (b7 p0)) e9
lemma jK:H 45097331328 G 5:=T (M':=108186) (A':=G) [(15,13),(15,4),(16,35),(15,3),(13,1),(1,10),(10,33),(4,31),(3,17),(1,11)] (a2 (b5 p0)) f3
lemma Sg:Y 46182349504 (B 2015) 9 []:=f4 Sm (F iX a1) Pt
lemma Sh:Y 46182349504 (B 3551) 9 [34905131040]:=f4 Sn (F (a9 (a3 (b5 p0)) iZ) (F (a9 (a2 (b6 p0)) D8) (F jE (F (a9 (a3 (b6 p0)) jF) a1)))) Pu
lemma Si:Y 46182349504 (B 4063) 9 [8726282760,34905131040]:=f4 So (F D7 (F (a5 4063 (a4 Ao)) (F (a5 4063 (a4 Ap)) (F Al (F (a5 4063 (a4 jH)) (F (a5 4063 (a4 jI)) (F (a5 4063 (a4 jJ)) (F (a5 4063 (a4 jK)) a1)))))))) Pv
lemma Sj:Y 46182349504 (B 4063) 9 [34905131040]:=h9 8726282760 (a2 (b2 p0)) Sh Si
lemma Sk:Y 46182349504 (B 4063) 9 []:=h9 34905131040 (a3 (b2 p0)) Sg Sj
lemma x1:H 46182349504 (B 4063) 9:=r4 Sk
lemma jL:H 6817434 (B 4094) 6:=T (M':=4981971) (A':=(B 4094)) [(6,21),(10,22),(6,18),(7,19),(6,9),(0,3)] (a2 (b7 p3)) k6
lemma jM:H 37449 G 3:=T (M':=715) (A':=G) [(7,15),(3,6),(1,12)] (a3 (b7 p3)) k7
lemma D9:H 104025 (B 4094) 5:=a8 fH (F (a5 4094 (a4 jM)) a1) hC
lemma jN:H 6555225 (B 4094) 5:=T (M':=104025) (A':=(B 4094)) [(16,22),(15,21),(12,18)] (a2 (b5 p3)) D9
lemma Aq:H 975 G 4:=a8 fI (F s0 a1) hE
lemma jO:H 1755 G 4:=T (M':=975) (A':=G) [(2,10),(2,8),(3,7),(2,4),(1,9),(0,6)] (a3 (b5 p3)) Aq
lemma jP:H 7077915 G 4:=T (M':=975) (A':=G) [(2,0),(0,3),(3,1),(1,22),(2,21),(0,19),(3,18),(2,8),(3,6),(2,4),(1,9),(0,7)] (a2 (b6 p3)) Aq
lemma Ar:H 7079643 (B 4094) 8:=a8 fJ (F jL (F k6 (F jN (F (a5 4094 (a4 z5)) (F (a5 4094 (a4 jO)) (F (a5 4094 (a4 jP)) a1)))))) hG
lemma As:H 11274987 (B 4087) 8:=T (M':=7079643) (A':=(B 4094)) [(4,23),(4,22),(4,11),(1,18),(0,21),(3,19),(4,10),(4,5),(3,6),(1,9),(0,7)] (a3 (b6 p3)) Ar
lemma jQ:H 10750569 (B 4031) 6:=T (M':=4981971) (A':=(B 4094)) [(19,23),(19,7),(19,21),(7,22),(7,11),(7,10),(7,9),(1,4),(4,18),(4,5),(1,6),(1,3)] (a2 (b2 p3)) k6
lemma jR:H 9177315 (B 4031) 6:=T (M':=4981971) (A':=(B 4094)) [(19,23),(19,7),(1,18),(1,11),(7,6),(6,0),(0,22),(0,5),(1,10),(0,4)] (a3 (b2 p3)) k6
lemma E0:H 11274987 (B 4031) 8:=a8 fK (F jQ (F jR (F (a5 4031 (a4 z5)) a1))) hH
lemma jS:H 2929355 (B 4093) 8:=T (M':=11274987) (A':=(B 4031)) [(19,7),(15,23),(11,13),(1,18),(7,6),(6,0),(5,12),(0,21),(1,9),(0,3)] (a2 (b7 p4)) E0
lemma z6:H 596377635 G 5:=T (M':=45771) (A':=G) [(1,0),(1,3),(7,6),(6,9),(0,29),(3,25),(1,24),(9,23),(7,19),(6,18),(3,13),(3,5),(1,12),(0,15)] (a3 (b7 p4)) e9
lemma jT:H 1835015 G 3:=T (M':=910) (A':=G) [(8,7),(7,9),(9,20),(8,19),(7,18),(0,3)] (a2 (b5 p4)) s0
lemma z7:H 1835463 G 4:=a8 fL (F jT a1) hI
lemma jU:H 698613801 G 4:=T (M':=1835463) (A':=G) [(2,8),(8,20),(2,0),(20,29),(0,27),(8,24),(2,23),(6,21),(2,1),(1,7),(2,5),(1,3),(0,19)] (a3 (b5 p4)) z7
lemma r3:H 732692523 G 6:=a8 fM (F z6 (F jU a1)) hJ
lemma At:H 732695232 G 6:=T (M':=732692523) (A':=G) [(25,27),(19,21),(1,3),(5,11),(3,9),(1,7),(0,6)] (a2 (b6 p4)) r3
lemma jV:H 10750569 G 5:=T (M':=45771) (A':=G) [(7,6),(6,23),(7,21),(9,18),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] (a3 (b6 p4)) e9
lemma Au:H 1235 G 3:=T (M':=715) (A':=G) [(9,10),(3,4)] (a2 (b2 p4)) k7
lemma z8:H 79059 G 4:=a8 fN (F Au a1) hO
lemma jW:H 954207744 G 4:=T (M':=79059) (A':=G) [(10,7),(7,6),(7,4),(6,1),(4,0),(1,29),(10,28),(0,27),(1,16),(10,13),(0,12),(7,23),(6,22),(4,21),(1,11),(0,9)] (a3 (b2 p4)) z8
lemma jX:H 988286592 G 5:=a8 fO (F jW a1) hQ
lemma jY:H 715655850 G 5:=T (M':=988286592) (A':=G) [(5,3),(21,25),(5,1),(9,29),(7,23),(5,10),(3,28),(1,22)] (a2 (b7 p5)) jX
lemma jZ:H 704645802 G 4:=T (M':=79059) (A':=G) [(12,6),(12,0),(6,29),(0,27),(12,25),(6,16),(6,11),(6,10),(0,4),(6,9),(4,13),(4,5),(0,7),(0,3)] (a3 (b7 p5)) z8
lemma Av:H 698616384 G 5:=T (M':=45771) (A':=G) [(1,3),(3,6),(1,9),(6,29),(0,27),(9,24),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] (a2 (b5 p5)) e9
lemma E1:H 9177315 G 5:=T (M':=45771) (A':=G) [(7,23),(6,19),(9,18),(9,1),(9,11),(7,0),(6,3),(3,13),(3,5),(1,12),(0,15)] (a3 (b5 p5)) e9
lemma E2:H 732695275 G 8:=a8 fP (F At (F r3 (F z6 (F jV (F z5 (F jY (F jZ (F Av (F E1 a1))))))))) hU
lemma Aw:H 174762 (B 4093) 6:=T (M':=13110450) (A':=(B 4094)) [(15,13),(17,23),(15,19),(13,22),(9,1),(5,11),(4,3),(3,7),(1,10)] (a2 (b6 p5)) e1
lemma kA:H 9320640 (B 4093) 6:=T (M':=4981971) (A':=(B 4094)) [(7,23),(6,10),(10,19),(6,18),(7,22),(7,1),(10,17),(7,0),(6,4),(4,13),(1,12),(0,11)] (a3 (b6 p5)) k6
lemma Ax:H 596520960 (B 4079) 6:=T (M':=4981971) (A':=(B 4094)) [(1,0),(4,7),(0,29),(4,6),(1,10),(4,19),(1,18),(0,22),(10,25),(7,24),(6,23),(4,17),(1,13),(0,12)] (a2 (b2 p5)) k6
lemma Ay:H 184550091 (B 4094) 5:=a8 fQ (F (a5 4094 (a4 k7)) a1) hV
lemma kB:H 715825152 (B 4079) 5:=T (M':=184550091) (A':=(B 4094)) [(1,0),(0,3),(3,29),(0,25),(3,24),(1,27),(3,7),(1,6),(0,9),(9,23),(7,21),(6,19),(3,17),(1,15),(0,13)] (a3 (b2 p5)) Ay
lemma kC:H 698781696 (B 4079) 5:=T (M':=10915881) (A':=(B 4094)) [(5,29),(3,27),(0,24)] (a2 (b7 p6)) z4
lemma E3:H 732868608 (B 4079) 7:=a8 fR (F Ax (F kB (F kC a1))) hW
lemma kD:H 184595147 (B 3583) 7:=T (M':=732868608) (A':=(B 4079)) [(15,21),(21,7),(21,6),(7,3),(7,0),(15,24),(1,12),(12,18),(9,29),(7,17),(6,23),(3,25),(1,13),(0,19)] (a3 (b7 p6)) E3
lemma kE:H 704817792 (B 3567) 6:=T (M':=688036416) (A':=(B 3567)) [(24,25),(12,13),(6,7)] (a2 (b5 p6)) q9
lemma kF:H 2929355 (B 3583) 8:=T (M':=7079643) (A':=(B 4094)) [(3,21),(15,4),(4,22),(4,10),(10,13),(9,1),(3,19),(3,7),(4,12),(3,0),(1,18),(0,6)] (a3 (b5 p6)) Ar
lemma kG:H 11451115 (B 4094) 9:=T (M':=46182349504) (A':=(B 4063)) [(5,35),(3,33),(1,31),(0,30)] (a2 (b6 p6)) x1
lemma E4:H 596520995 G 7:=T (M':=178923) (A':=G) [(12,0),(0,15),(6,3),(3,9),(15,29),(12,11),(11,25),(9,24),(0,23),(6,19),(5,13),(3,18),(0,7)] (a3 (b6 p6)) x0
lemma Az:H 184595147 G 6:=T (M':=732692523) (A':=G) [(15,21),(15,27),(15,13),(21,12),(3,9),(9,7),(15,23),(13,5),(12,29),(9,18),(7,0),(5,24),(5,6),(3,19),(0,25)] (a2 (b2 p6)) r3
lemma kH:H 5506389 G 5:=T (M':=45771) (A':=G) [(13,15),(15,22),(13,20),(12,18),(1,10),(3,8),(3,7),(3,4),(1,9),(1,2),(0,6)] (a3 (b2 p6)) e9
lemma kI:H 4981971 G 5:=T (M':=45771) (A':=G) [(13,15),(15,22),(13,19),(12,18),(1,10),(3,7),(3,4),(1,9),(0,6)] (a2 (b7 p7)) e9
lemma E5:H 1430 G 3:=T (M':=910) (A':=G) [(9,10),(3,4)] (a3 (b7 p7)) s0
lemma kJ:H 5767190 G 3:=T (M':=910) (A':=G) [(9,22),(8,20),(7,19),(3,4)] (a2 (b5 p7)) s0
lemma z9:H 6030807 G 6:=a8 fS (F kH (F kI (F z7 (F E5 (F kJ a1))))) hX
lemma kK:H 721599168 G 6:=T (M':=6030807) (A':=G) [(6,8),(8,7),(10,29),(7,27),(6,25),(8,24),(10,4),(8,0),(4,2),(2,1),(1,22),(10,17),(0,18),(8,15),(7,20),(6,19),(4,13),(2,12),(1,11),(0,9)] (a3 (b5 p7)) z9
lemma Ba:H 9318435 G 5:=T (M':=108186) (A':=G) [(4,15),(3,23),(15,19),(3,16),(3,13),(1,18),(4,17),(3,12),(4,9),(4,5),(3,0),(1,10),(0,7)] (a2 (b6 p7)) f3
lemma A0:H 11448363 G 6:=a8 fT (F Ba a1) hY
lemma Bb:H 721596459 G 6:=T (M':=11448363) (A':=G) [(18,23),(23,29),(21,27),(19,25),(18,24),(5,12),(3,15),(1,13),(0,17)] (a3 (b6 p7)) A0
lemma E6:H 688036416 G 5:=T (M':=45771) (A':=G) [(1,0),(1,7),(0,29),(0,13),(9,12),(7,27),(6,15),(3,24),(1,17),(0,11)] (a2 (b2 p7)) e9
lemma A3:H 587345955 G 5:=T (M':=108186) (A':=G) [(4,3),(1,29),(3,25),(4,10),(7,9),(10,24),(9,17),(7,12),(4,13),(4,5),(3,0),(1,16),(0,15)] (a3 (b2 p7)) f3
lemma E7:H 704817792 G 5:=T (M':=45771) (A':=G) [(1,0),(1,7),(7,6),(0,9),(9,29),(0,13),(9,12),(7,15),(6,27),(3,25),(1,17),(0,11)] (a2 (b7 p8)) e9
lemma kL:H 721599211 G 8:=a8 fU (F x0 (F Az (F kK (F Bb (F E6 (F A3 (F E7 a1))))))) hZ
lemma Bc:H 187478720 G 6:=T (M':=732692523) (A':=G) [(21,27),(15,13),(21,19),(19,25),(3,1),(15,23),(13,29),(3,18),(1,24),(5,12),(3,9),(1,7),(0,6)] (a3 (b7 p8)) r3
lemma Bd:H 732868608 G 6:=T (M':=732692523) (A':=G) [(23,24),(21,27),(19,25),(18,29),(0,5),(5,17),(3,15),(1,13),(0,12)] (a2 (b5 p8)) r3
lemma kM:H 715827840 G 6:=T (M':=732692523) (A':=G) [(25,19),(17,3),(19,27),(19,21),(3,15),(17,0),(15,24),(3,18),(3,5),(1,29),(0,23),(5,13),(3,11),(1,9),(0,7)] (a3 (b5 p8)) r3
lemma kN:H 698784320 G 6:=T (M':=6030807) (A':=G) [(6,0),(0,20),(18,29),(20,27),(6,24),(18,2),(6,19),(6,7),(2,1),(1,22),(0,23),(0,10),(8,21),(7,17),(6,4),(4,15),(2,12),(1,11),(0,9)] (a2 (b6 p8)) z9
lemma kO:H 596523200 G 6:=T (M':=6030807) (A':=G) [(2,8),(2,20),(8,0),(0,29),(20,25),(2,10),(0,22),(0,1),(10,24),(8,23),(6,19),(4,17),(2,13),(1,12),(0,11)] (a3 (b6 p8)) z9
lemma W2:H 596520960 G 5:=T (M':=45771) (A':=G) [(9,6),(6,3),(3,0),(0,15),(15,29),(12,13),(9,25),(7,24),(6,23),(3,19),(1,18),(0,17)] (a2 (b2 p8)) e9
lemma C8:H 2929344 G 5:=T (M':=45771) (A':=G) [(0,1),(12,13),(6,7),(3,21),(1,19),(0,18)] (a3 (b2 p8)) e9
lemma W3:H 9320640 G 5:=T (M':=45771) (A':=G) [(3,1),(1,15),(15,23),(12,13),(0,9),(9,19),(6,7),(3,18),(1,17),(0,11)] (a2 (b7 n0)) e9
lemma aP:H 732871360 G 8:=a8 Ui (F Bc (F Bd (F kM (F At (F kN (F kO (F W2 (F E6 (F C8 (F W3 (F E7 (F Av a1)))))))))))) Xm
lemma aQ:H 732868651 G 8:=a8 Uj (F E4 (F r3 (F Bb (F A0 (F Bd a1))))) Xn
lemma W4:H 9320675 G 7:=T (M':=178923) (A':=G) [(3,9),(15,23),(11,12),(9,19),(5,13),(3,18),(0,7)] (a3 (b7 n0)) x0
lemma Hn:Y 732871403 (B 4087) 10 []:=f4 Mv (F As a1) Gp
lemma Ho:Y 732871403 (B 4093) 10 [16515072]:=f4 Mw (F jS (F (a5 4093 (a4 E2)) (F Aw (F kA (F (a5 4093 (a4 An)) a1))))) Gq
lemma Hp:Y 732871403 (B 3567) 10 [4032,16515072]:=f4 Mx (F (a9 (a2 (b5 n0)) kD) (F (a9 (a3 (b5 n0)) E3) (F (a5 3567 (a4 E2)) (F q9 (F kE a1))))) Gr
lemma Hq:Y 732871403 (B 3583) 10 [1056964608,4032,16515072]:=f4 My (F kF a1) Gs
lemma Hr:Y 732871403 (B 3583) 10 [4032,16515072]:=h9 1056964608 (a2 (b6 n0)) Hp Hq
lemma Hs:Y 732871403 (B 4094) 10 [8726282760,4032,16515072]:=f4 Mz (F kG a1) Gt
lemma Ht:Y 732871403 G 10 [63,8726282760,4032,16515072]:=f4 Na (F E4 (F kL (F aP (F E2 (F E6 (F E7 (F Az (F aQ (F W4 (F W2 (F A3 (F W3 (F Am (F z6 (F Bc a1))))))))))))))) Gu
lemma Hu:Y 732871403 G 10 [8726282760,4032,16515072]:=h9 63 (a3 (b6 n0)) Hs Ht
lemma Hv:Y 732871403 G 10 [4032,16515072]:=h9 8726282760 (a2 (b2 n0)) Hr Hu
lemma Hw:Y 732871403 G 10 [16515072]:=h9 4032 (a3 (b2 n0)) Ho Hv
lemma Fe:Y 732871403 G 10 []:=h9 16515072 (a2 (b7 n1)) Hn Hw
lemma e4:H 732871403 G 10:=r4 Fe
lemma u6:H 46903769792 G 10:=T (M':=732871403) (A':=G) [(5,35),(3,33),(1,31),(0,30)] (a3 (b7 n1)) e4
lemma aR:H 886046720 G 3:=T (M':=715) (A':=G) [(9,29),(7,28),(6,26),(3,23),(1,22),(0,20)] (a2 (b5 n1)) k7
lemma C9:H 56720621568 (B 3807) 5:=a8 Uk (F (a5 3807 (a4 aR)) a1) Xo
lemma aS:H 26850100800 (B 3039) 5:=T (M':=56720621568) (A':=(B 3807)) [(33,26),(32,30),(30,20),(20,21),(21,18),(26,10),(20,9),(18,34),(21,28),(20,6),(18,22),(10,35),(9,29),(6,23)] (a3 (b5 n1)) C9
lemma aT:H 28998108864 (B 3039) 8:=a8 Ul (F aS a1) Xp
lemma D0:H 839065650 G 5:=T (M':=108186) (A':=G) [(1,4),(1,9),(4,29),(3,10),(10,28),(9,25),(7,17),(3,13),(4,15),(3,5),(1,16)] (a2 (b6 n1)) f3
lemma W5:H 839068800 G 5:=T (M':=108186) (A':=G) [(1,4),(4,3),(3,7),(7,29),(1,9),(1,13),(10,16),(9,28),(7,15),(4,25),(3,17),(1,11)] (a3 (b6 n1)) f3
lemma aU:H 838864050 G 4:=T (M':=79059) (A':=G) [(12,6),(12,0),(6,29),(0,28),(12,25),(6,16),(6,11),(0,13),(4,7),(0,5)] (a2 (b2 n1)) z8
lemma W6:H 839068850 (B 4079) 7:=a8 Um (F (a5 4079 (a4 D0)) (F (a5 4079 (a4 W5)) (F (a5 4079 (a4 aU)) a1))) Xq
lemma W7:H 852172800 (B 4079) 6:=T (M':=4981971) (A':=(B 4094)) [(1,4),(4,0),(4,7),(1,10),(4,6),(0,29),(4,19),(1,22),(0,18),(10,28),(7,25),(6,23),(4,17),(1,16),(0,13)] (a3 (b2 n1)) k6
lemma aV:H 851971200 (B 4079) 5:=T (M':=2928651) (A':=(B 4094)) [(1,0),(0,3),(3,19),(1,18),(19,29),(19,21),(18,28),(0,25),(3,23),(1,22),(3,13),(1,12),(0,15),(3,11),(1,10),(0,7)] (a2 (b7 n2)) w9
lemma D1:H 851968050 G 5:=T (M':=45771) (A':=G) [(1,0),(7,9),(0,29),(3,28),(1,25),(9,23),(7,22),(6,19),(3,13),(0,15),(3,5),(1,12),(0,4)] (a3 (b7 n2)) e9
lemma aW:H 852176050 (B 4079) 9:=a8 Un (F W6 (F W7 (F aV (F (a5 4079 (a4 D1)) a1)))) Xr
lemma aX:H 108186 (B 4093) 6:=T (M':=13110450) (A':=(B 4094)) [(16,15),(16,11),(15,7),(13,10),(11,9),(10,5),(9,1),(7,4),(5,3),(4,23),(3,19),(1,22)] (a2 (b5 n2)) e1
lemma W8:H 208050 (B 4094) 5:=a8 Uo a1 Xs
lemma aY:H 208050 (B 4093) 5:=T (M':=208050) (A':=(B 4094)) [(13,16),(5,11),(4,7),(1,10)] (a3 (b5 n2)) W8
lemma D2:H 241338 (B 4093) 8:=a8 Up (F Aw (F aX (F aY a1))) Xt
lemma y5:H 13315250 (B 3071) 8:=T (M':=241338) (A':=(B 4093)) [(15,23),(11,16),(9,22),(5,13),(4,7),(3,19)] (a2 (b6 n2)) D2
lemma w6:H 49085340480 G 10:=T (M':=732871403) (A':=G) [(5,25),(25,35),(3,19),(19,33),(1,13),(13,32),(0,7),(7,30),(5,26),(3,20),(1,14),(0,8)] (a3 (b6 n2)) e4
lemma k5:H 766958445 G 10:=T (M':=732871403) (A':=G) [(25,26),(19,20),(13,14),(7,8),(1,2)] (a2 (b2 n2)) e4
lemma W9:H 54539059200 (B 3679) 5:=T (M':=56720621568) (A':=(B 3807)) [(31,32),(25,26),(19,20)] (a3 (b2 n2)) C9
lemma aZ:H 54539062400 (B 3679) 7:=a8 Uq (F W9 a1) Xu
lemma bA:H 20724842496 (B 3967) 5:=T (M':=2928651) (A':=(B 4094)) [(13,1),(13,19),(19,15),(1,21),(19,12),(21,34),(19,0),(15,31),(13,30),(12,28),(3,25),(1,24),(0,22)] (a2 (b7 n3)) w9
lemma bB:H 38177341440 G 5:=T (M':=45771) (A':=G) [(13,12),(12,15),(1,0),(1,3),(3,7),(1,6),(0,9),(15,35),(13,31),(12,30),(9,29),(7,25),(6,24),(3,23),(1,19),(0,18)] (a3 (b7 n3)) e9
lemma y6:H 79059 (B 4094) 5:=a8 Ur (F (a5 4094 (a4 Au)) a1) Xv
lemma bC:H 20406076608 (B 3967) 5:=T (M':=79059) (A':=(B 4094)) [(13,1),(1,16),(1,4),(7,10),(16,34),(13,31),(10,30),(10,12),(7,0),(4,22),(1,19),(0,18)] (a2 (b5 n3)) y6
lemma bD:H 55629843648 (B 3679) 9:=a8 Us (F aZ (F (a9 (a3 (b5 n3)) bA) (F W9 (F (a5 3679 (a4 bB)) (F (a5 3679 (a4 Ap)) (F (a9 (a2 (b6 n3)) bC) a1)))))) Xw
lemma bE:H 200753 G 3:=T (M':=910) (A':=G) [(3,17),(2,16),(1,12),(3,9),(2,8),(3,5),(2,4),(1,0),(0,7)] (a3 (b6 n3)) s0
lemma bF:H 54761041971 (B 3710) 6:=a8 Ut (F (a5 3710 (a4 bE)) a1) Xx
lemma bG:H 55616679987 (B 3710) 8:=a8 Uu (F bF (F (a5 3710 (a4 A3)) (F (a5 3710 (a4 D0)) a1))) Xy
lemma bH:H 55616683200 (B 3679) 8:=T (M':=55616679987) (A':=(B 3710)) [(31,1),(25,30),(25,0),(13,35),(13,5),(12,29),(5,16),(1,34),(1,4),(0,28),(5,11),(4,10),(1,7),(0,6)] (a2 (b2 n3)) bG
lemma bI:H 38177484800 (B 3679) 8:=T (M':=48318569280) (A':=(B 3807)) [(31,29),(31,32),(29,8),(29,12),(12,30),(14,6),(12,15),(8,33),(8,9),(15,25),(14,24),(6,35),(12,11),(11,23),(9,19),(8,18),(6,13)] (a3 (b2 n3)) w8
lemma bJ:H 37590284480 (B 3679) 8:=T (M':=48318569280) (A':=(B 3807)) [(31,23),(31,32),(23,15),(15,33),(14,9),(15,19),(14,18),(9,35),(11,12),(9,13),(8,7),(7,30)] (a2 (b7 l6)) w8
lemma bK:H 26843649600 (B 3039) 5:=T (M':=56720621568) (A':=(B 3807)) [(33,32),(33,26),(32,30),(30,20),(26,16),(26,12),(20,10),(12,9),(20,6),(16,34),(15,28),(12,22),(10,35),(9,29),(6,23)] (a3 (b7 l6)) C9
lemma bL:H 28991141568 (B 3039) 7:=a8 Uv (F bK a1) Xz
lemma bM:H 54539264000 (B 3679) 7:=T (M':=28991141568) (A':=(B 3039)) [(10,35),(16,34),(10,29),(29,9),(9,33),(10,6),(9,12),(6,30),(6,7),(16,13),(15,28),(13,31),(12,25),(10,23),(9,22),(7,19),(6,17)] (a2 (b5 l6)) bL
lemma bN:H 55630052544 (B 3679) 11:=a8 Uw (F bD (F bH (F bI (F bJ (F bM a1))))) Ya
lemma bO:H 57811623232 (B 3679) 11:=T (M':=55630052544) (A':=(B 3679)) [(31,32),(25,26),(19,20),(13,14),(7,8)] (a3 (b5 l6)) bN
lemma bP:H 436315776 (B 4079) 5:=T (M':=104025) (A':=(B 4094)) [(4,3),(4,0),(3,12),(12,28),(0,6),(6,27),(4,25),(3,13),(0,7)] (a2 (b6 l6)) D9
lemma bQ:H 436209306 G 4:=T (M':=1835463) (A':=G) [(8,28),(7,27),(6,25),(8,2),(6,1),(8,10),(7,0),(6,9),(2,20),(0,19),(2,4),(1,18),(0,3)] (a3 (b6 l6)) z7
lemma bR:H 436315802 (B 4079) 7:=a8 Ux (F bP (F (a5 4079 (a4 bQ)) a1)) Yb
lemma D3:H 869010624 (B 3711) 7:=T (M':=436315802) (A':=(B 4079)) [(9,29),(9,27),(15,7),(9,25),(3,24),(15,23),(13,22),(3,10),(10,16),(9,19),(7,28),(1,4),(4,18),(3,11),(1,6)] (a2 (b2 l6)) bR
lemma bS:H 869219520 (B 3695) 9:=a8 Uy (F (a9 (a3 (b2 l6)) D3) (F (a9 (a2 (b7 n4)) Ax) (F (a5 3695 (a4 W5)) (F (a9 (a3 (b7 n4)) W7) a1)))) Yc
lemma bT:H 596377600 G 3:=T (M':=715) (A':=G) [(6,7),(0,1),(9,29),(7,25),(6,24),(3,23),(1,19),(0,18)] (a2 (b5 n4)) k7
lemma bU:H 596520960 (B 2031) 7:=a8 Uz (F (a5 2031 (a4 bT)) a1) Yd
lemma bV:H 4981971 (B 3710) 7:=T (M':=596520960) (A':=(B 2031)) [(22,10),(7,6),(22,12),(6,17),(10,13),(17,4),(13,1),(12,0),(10,18),(7,23),(6,19),(4,24),(1,29),(0,25)] (a3 (b5 n4)) bU
lemma X0:H 323749075 (B 3711) 7:=T (M':=732868608) (A':=(B 4079)) [(28,15),(15,22),(15,27),(15,21),(22,10),(22,12),(21,7),(15,24),(15,6),(15,4),(10,1),(12,0),(10,13),(7,25),(6,19),(4,17),(1,29),(0,23)] (a2 (b6 n4)) E3
lemma bW:H 596377635 (B 3695) 6:=T (M':=688036416) (A':=(B 3567)) [(25,27),(17,23),(15,19),(12,18),(5,11),(1,9),(0,6)] (a3 (b6 n4)) q9
lemma bX:H 851968050 (B 3695) 6:=T (M':=688036416) (A':=(B 3567)) [(24,28),(24,27),(24,25),(12,15),(17,23),(15,22),(12,19),(4,1),(5,11),(4,6),(1,9)] (a2 (b2 n4)) q9
lemma X1:H 318768339 (B 3967) 5:=T (M':=184550091) (A':=(B 4094)) [(6,28),(9,10),(6,27),(3,7),(3,4),(0,25)] (a3 (b2 n4)) Ay
lemma y7:H 4981971 (B 3967) 6:=T (M':=4981971) (A':=(B 4094)) [(10,18),(4,19),(0,7)] (a2 (b7 j6)) k6
lemma bY:H 851971200 (B 3967) 5:=T (M':=104025) (A':=(B 4094)) [(9,3),(9,6),(6,12),(3,29),(15,28),(12,25),(3,10),(10,16),(9,23),(0,4),(6,22),(4,19),(3,11),(0,7)] (a3 (b7 j6)) D9
lemma y8:H 13110450 G 5:=T (M':=108186) (A':=G) [(4,1),(1,23),(4,22),(3,19),(1,16),(3,13),(1,11),(4,15),(3,10),(4,7),(3,5),(1,9)] (a2 (b5 j6)) f3
lemma bZ:H 838864050 (B 3967) 5:=T (M':=79059) (A':=(B 4094)) [(12,6),(12,0),(6,29),(0,28),(12,25),(6,16),(6,11),(0,13),(4,7),(0,5)] (a3 (b5 j6)) y6
lemma Hx:Y 869010675 (B 3710) 9 []:=f4 Nb (F bV a1) Gv
lemma Hy:Y 869010675 (B 3695) 9 [63]:=f4 Nc (F (a9 (a3 (b2 l6)) D3) (F (a9 (a2 (b6 j6)) X0) (F bW (F bX (F (a9 (a3 (b6 j6)) X1) a1))))) Gw
lemma Hz:Y 869010675 (B 3711) 9 [1056964608,63]:=f4 Nd (F D3 (F (a9 (a2 (b2 j6)) y7) (F (a9 (a3 (b2 j6)) bY) (F (a5 3711 (a4 E1)) (F (a5 3711 (a4 y8)) (F (a9 (a2 (b7 n5)) bZ) (F (a5 3711 (a4 z6)) (F (a5 3711 (a4 D1)) (F (a9 (a3 (b7 n5)) X1) a1))))))))) Gx
lemma Ia:Y 869010675 (B 3711) 9 [63]:=h9 1056964608 (a2 (b5 n5)) Hy Hz
lemma Ib:Y 869010675 (B 3711) 9 []:=h9 63 (a3 (b5 n5)) Hx Ia
lemma cA:H 869010675 (B 3711) 9:=r4 Ib
lemma cB:H 9177315 (B 3709) 6:=T (M':=688036416) (A':=(B 3567)) [(23,19),(23,17),(19,15),(18,12),(17,7),(15,5),(12,1),(5,29),(1,0),(7,27),(0,24),(5,11),(1,9),(0,6)] (a2 (b6 n5)) q9
lemma D4:H 13372659 (B 3709) 8:=a8 Va (F (a9 (a3 (b6 n5)) y7) (F cB (F (a5 3709 (a4 y8)) a1))) Ye
lemma cC:H 596520995 (B 3695) 8:=T (M':=13372659) (A':=(B 3709)) [(1,7),(7,29),(19,6),(7,4),(6,10),(4,22),(1,25),(10,24),(7,17),(6,13),(4,12),(1,11),(0,23)] (a2 (b2 n5)) D4
lemma cD:H 852172850 (B 3695) 8:=T (M':=13372659) (A':=(B 3709)) [(1,19),(7,0),(19,18),(19,6),(18,29),(7,4),(6,22),(0,10),(1,28),(10,25),(7,17),(6,16),(4,23),(1,11),(0,13)] (a3 (b2 n5)) D4
lemma cE:H 869219571 (B 3695) 11:=a8 Vb (F bS (F (a9 (a2 (b7 n6)) cA) (F cC (F cD (F (a9 (a3 (b7 n6)) W6) (F (a9 (a2 (b6 j6)) X0) a1)))))) Yf
lemma cF:H 7604061 (B 3711) 8:=T (M':=11274987) (A':=(B 4031)) [(22,11),(6,20),(11,10),(10,5),(9,1),(7,0),(7,8),(6,3),(5,4),(4,23),(3,19),(1,18),(1,2),(0,21)] (a2 (b5 n6)) E0
lemma cG:H 6923904 G 4:=T (M':=79059) (A':=G) [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] (a3 (b5 n6)) z8
lemma D5:H 7190208 G 6:=a8 Vc (F C8 (F cG a1)) Yg
lemma cH:H 61203521088 G 6:=T (M':=7190208) (A':=G) [(18,22),(18,21),(22,35),(21,34),(19,33),(18,30),(6,7),(7,17),(7,9),(7,12),(10,16),(9,13),(7,11),(6,15)] (a2 (b6 n6)) D5
lemma cI:H 28991141568 G 6:=T (M':=7190208) (A':=G) [(18,19),(22,34),(21,33),(19,31),(18,30),(12,13),(6,7)] (a3 (b6 n6)) D5
lemma cJ:H 63351013056 (B 4063) 8:=a8 Vd (F (a5 4063 (a4 Ao)) (F (a5 4063 (a4 cH)) (F (a5 4063 (a4 cI)) a1))) Yh
lemma cK:H 54539264050 (B 3711) 8:=T (M':=63351013056) (A':=(B 4063)) [(10,29),(29,34),(29,28),(29,12),(28,6),(12,30),(12,15),(16,9),(10,33),(16,11),(15,25),(9,35),(12,23),(11,22),(10,19),(9,5),(6,1),(5,13),(4,7),(1,31)] (a2 (b2 n6)) cJ
lemma X2:H 52613550129 G 5:=T (M':=108186) (A':=G) [(13,16),(16,15),(16,10),(15,35),(13,34),(7,9),(10,30),(9,17),(7,12),(1,5),(1,0),(0,3)] (a3 (b2 n6)) f3
lemma cL:H 52626194481 G 5:=T (M':=108186) (A':=G) [(13,16),(13,15),(7,10),(7,9),(16,35),(15,34),(13,30),(10,23),(9,22),(7,18),(1,5),(1,0),(0,3)] (a2 (b7 n7)) f3
lemma cM:H 20406075411 G 5:=T (M':=108186) (A':=G) [(13,15),(7,9),(16,34),(15,31),(13,30),(10,22),(9,19),(7,18),(0,3)] (a3 (b7 n7)) f3
lemma cN:H 54774411315 (B 4063) 8:=a8 Ve (F D7 (F (a5 4063 (a4 X2)) (F (a5 4063 (a4 cL)) (F (a5 4063 (a4 cM)) a1)))) Yi
lemma cO:H 54774411315 (B 3711) 8:=T (M':=54774411315) (A':=(B 4063)) [(19,30),(13,34),(12,22),(4,17),(1,35),(0,23)] (a2 (b5 n7)) cN
lemma cP:H 20724842515 (B 3711) 7:=T (M':=46182346752) (A':=(B 4063)) [(34,13),(28,15),(15,33),(15,25),(15,12),(21,24),(19,30),(15,22),(15,4),(13,1),(12,0),(4,17),(1,35),(0,23)] (a3 (b5 n7)) D8
lemma cQ:H 53435633664 G 5:=T (M':=108186) (A':=G) [(13,16),(16,15),(4,3),(3,7),(16,10),(15,35),(13,34),(1,9),(10,30),(9,29),(7,28),(4,24),(3,17),(1,12)] (a2 (b6 n7)) f3
lemma cR:H 38168309760 G 5:=T (M':=108186) (A':=G) [(13,16),(13,15),(4,3),(3,7),(16,35),(15,31),(13,10),(1,9),(10,30),(9,29),(7,25),(4,24),(3,17),(1,12)] (a3 (b6 n7)) f3
lemma cS:H 55616679987 G 7:=a8 Vf (F cQ (F D0 (F A3 (F cR a1)))) Yj
lemma cT:H 38177484800 G 7:=T (M':=178923) (A':=G) [(13,1),(13,7),(7,12),(13,0),(13,6),(1,15),(1,3),(0,9),(15,35),(13,5),(12,11),(11,31),(9,30),(7,29),(6,25),(5,24),(3,23),(1,19),(0,18)] (a2 (b2 n7)) x0
lemma cU:H 53435633713 (B 4063) 6:=a8 Vg (F (a5 4063 (a4 X2)) a1) Yk
lemma cV:H 855846963 (B 3711) 6:=T (M':=53435633713) (A':=(B 4063)) [(25,13),(25,1),(25,30),(24,0),(12,29),(13,35),(12,5),(5,16),(0,28),(1,34),(0,4)] (a3 (b2 n7)) cU
lemma cW:H 323747859 (B 3967) 5:=T (M':=10915881) (A':=(B 4094)) [(21,3),(3,28),(15,18),(21,25),(18,0),(18,12),(0,24),(15,22),(12,19),(3,4),(4,23),(3,1),(1,5),(0,17)] (a2 (b7 l7)) z4
lemma X3:H 55630049331 (B 3711) 10:=a8 Vh (F cK (F cO (F cP (F (a5 3711 (a4 cS)) (F (a5 3711 (a4 cT)) (F (a5 3711 (a4 E4)) (F cV (F (a5 3711 (a4 Ba)) (F (a9 (a3 (b7 l7)) cW) (F (a5 3711 (a4 D1)) a1)))))))))) Yl
lemma X4:H 5059795 (B 3711) 7:=a8 Vi (F (a9 (a2 (b2 j6)) y7) a1) Ym
lemma X5:H 13312050 G 5:=T (M':=108186) (A':=G) [(3,4),(4,15),(15,23),(13,16),(1,22),(3,19),(4,17),(3,9),(4,7),(3,5),(1,10)] (a2 (b5 l7)) f3
lemma X6:H 208050 (B 3967) 5:=T (M':=208050) (A':=(B 4094)) [(11,16),(5,13),(4,7)] (a3 (b5 l7)) W8
lemma X7:H 13315200 (B 3967) 5:=T (M':=79059) (A':=(B 4094)) [(6,12),(0,7),(0,13),(13,1),(12,23),(0,10),(10,16),(7,4),(6,22),(4,19),(1,17),(0,11)] (a2 (b6 l7)) y6
lemma X8:H 13581555 (B 3711) 9:=a8 Vj (F X4 (F (a5 3711 (a4 W4)) (F (a9 (a2 (b2 j6)) y7) (F (a5 3711 (a4 X5)) (F (a5 3711 (a4 y8)) (F (a5 3711 (a4 E1)) (F (a9 (a3 (b6 l7)) X6) (F (a9 (a2 (b2 l7)) X7) a1)))))))) Yn
lemma X9:H 14114165 (B 3711) 9:=T (M':=13581555) (A':=(B 3711)) [(19,20),(13,14),(7,8),(1,2)] (a3 (b2 l7)) X8
lemma Y0:H 48330365760 (B 3711) 9:=T (M':=46182349504) (A':=(B 4063)) [(31,32),(19,33),(19,20),(15,23),(13,35),(13,14),(11,12),(9,18),(7,30),(7,8)] (a2 (b7 j9)) x1
lemma cX:H 174762 (B 3967) 6:=T (M':=13110450) (A':=(B 4094)) [(15,13),(17,7),(15,19),(13,1),(1,10),(10,9),(9,22),(7,4),(1,11),(4,3),(3,23),(1,5)] (a3 (b7 j9)) e1
lemma y9:H 108186 (B 3967) 6:=T (M':=13110450) (A':=(B 4094)) [(16,15),(16,11),(15,23),(13,5),(11,9),(9,22),(5,3),(4,7),(3,19)] (a2 (b5 j9)) e1
lemma w7:H 241338 (B 3967) 8:=a8 Vk (F cX (F y9 (F X6 a1))) Yo
lemma cY:H 11184810 (B 3711) 7:=T (M':=46182346752) (A':=(B 4063)) [(11,7),(7,5),(9,33),(9,3),(15,23),(5,35),(11,1),(11,12),(9,18),(7,30),(5,13),(3,19),(1,31)] (a3 (b5 j9)) D8
lemma Y1:H 6817434 (B 3967) 6:=T (M':=4981971) (A':=(B 4094)) [(18,6),(18,21),(6,22),(6,10),(0,4),(6,9),(4,19),(0,7),(0,3)] (a2 (b6 j9)) k6
lemma cZ:H 6923904 (B 3967) 5:=T (M':=79059) (A':=(B 4094)) [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] (a3 (b6 j9)) y6
lemma dA:H 15445690 (B 3711) 9:=a8 Vl (F (a9 (a2 (b2 j9)) w7) (F cY (F (a9 (a3 (b2 j9)) Y1) (F (a5 3711 (a4 X5)) (F (a9 (a2 (b7 l8)) cZ) (F (a9 (a2 (b2 l7)) X7) (F (a5 3711 (a4 y8)) a1))))))) Yp
lemma Y2:H 212211 (B 4091) 8:=T (M':=241338) (A':=(B 4093)) [(12,9),(11,13),(10,16),(9,6),(7,17),(6,15),(1,5),(0,3)] (a3 (b7 l8)) D2
lemma dB:H 57811619893 (B 3711) 10:=T (M':=55630049331) (A':=(B 3711)) [(31,32),(25,26),(19,20),(13,14),(1,2)] (a2 (b5 l8)) X3
lemma Y3:H 11983725 (B 3711) 9:=T (M':=46182349504) (A':=(B 4063)) [(20,14),(8,5),(20,33),(15,23),(14,35),(5,2),(11,12),(9,18),(8,30),(5,13),(3,19),(2,31),(0,7)] (a3 (b5 l8)) x1
lemma z3:H 7079643 (B 3711) 8:=T (M':=11274987) (A':=(B 4031)) [(22,11),(11,10),(10,5),(9,1),(7,0),(6,3),(5,4),(4,23),(3,19),(1,18),(0,21)] (a2 (b6 l8)) E0
lemma Y4:H 7190235 (B 3711) 9:=a8 Vm (F z3 (F X4 (F (a9 (a3 (b6 l8)) y9) (F (a5 3711 (a4 e9)) (F (a5 3711 (a4 C8)) a1))))) Yq
lemma dC:H 7722845 (B 3711) 9:=T (M':=7190235) (A':=(B 3711)) [(19,20),(13,14),(7,8),(1,2)] (a2 (b2 l8)) Y4
lemma dD:H 249660 (B 3839) 8:=T (M':=241338) (A':=(B 3967)) [(13,14),(7,8),(1,2)] (a3 (b2 l8)) w7
lemma dE:H 3933135 (B 3709) 7:=a8 Vn (F (a5 3709 (a4 z7)) (F (a5 3709 (a4 s0)) a1)) Yr
lemma dF:H 16110060480 (B 3709) 7:=T (M':=3933135) (A':=(B 3709)) [(3,33),(2,32),(1,31),(0,30)] (a2 (b7 n8)) dE
lemma Y5:H 11451115 (B 3711) 9:=T (M':=46182349504) (A':=(B 4063)) [(3,33),(15,23),(5,35),(11,12),(9,18),(0,30),(5,13),(3,19),(1,31),(0,7)] (a3 (b7 n8)) x1
lemma dG:H 852172850 (B 3710) 8:=T (M':=48318569280) (A':=(B 3807)) [(28,25),(25,23),(29,12),(28,6),(25,30),(23,15),(15,9),(9,33),(12,11),(15,22),(9,19),(11,35),(12,16),(11,13),(9,5),(6,1),(5,14),(4,8),(1,32)] (a2 (b5 n8)) w8
lemma dH:H 224694 (B 3710) 7:=a8 Vo (F (a5 3710 (a4 E5)) a1) Ys
lemma dI:H 13110450 (B 1663) 8:=a8 Vp a1 Yt
lemma dJ:H 11451072 G 6:=T (M':=6030807) (A':=G) [(8,23),(8,7),(8,21),(8,6),(6,10),(10,20),(8,19),(6,18),(7,22),(7,2),(10,17),(7,1),(8,15),(7,0),(6,4),(4,13),(2,12),(1,11),(0,9)] (a3 (b5 n8)) z9
lemma Y6:H 15711936 G 7:=a8 Vq (F dJ (F D5 a1)) Yu
lemma dK:H 116508 G 5:=T (M':=108186) (A':=G) [(13,14),(7,8),(1,2)] (a2 (b6 n8)) f3
lemma dL:H 58240 G 3:=T (M':=910) (A':=G) [(3,15),(2,14),(1,13)] (a3 (b6 n8)) s0
lemma dM:H 124830 G 6:=a8 Vr (F dK (F f3 (F dL (F E5 (F s0 a1))))) Yv
lemma dN:H 13578291 G 6:=T (M':=124830) (A':=G) [(3,4),(3,1),(4,15),(2,14),(15,23),(14,22),(2,16),(2,13),(1,19),(3,18),(4,17),(2,12),(3,9),(4,8),(3,5),(2,0),(1,10),(0,7)] (a2 (b2 n8)) dM
lemma Y7:H 15708219 G 7:=a8 Vs (F A0 (F dN a1)) Yw
lemma dO:H 9320675 (B 3707) 8:=T (M':=48318569280) (A':=(B 3807)) [(23,19),(19,18),(19,13),(23,6),(19,30),(18,12),(6,7),(12,5),(13,32),(12,14),(5,9),(9,1),(8,0),(7,33),(6,15),(5,11),(1,35),(0,17)] (a3 (b2 n8)) w8
lemma dP:H 9320675 (B 3703) 8:=T (M':=13372659) (A':=(B 3709)) [(19,17),(19,7),(17,23),(1,11),(7,5),(11,18),(1,13),(7,6),(6,0),(5,22),(0,12),(1,10),(0,4)] (a2 (b7 n9)) D4
lemma dQ:H 436315776 (B 3967) 5:=T (M':=2928651) (A':=(B 4094)) [(15,21),(21,28),(15,27),(3,25),(3,13),(15,19),(13,1),(3,16),(3,12),(1,18),(3,10),(1,9),(0,7)] (a3 (b7 n9)) w9
lemma dR:H 436209306 (B 3967) 5:=T (M':=10915881) (A':=(B 4094)) [(21,15),(15,28),(21,27),(3,25),(3,10),(15,9),(9,7),(10,18),(9,12),(7,0),(0,4),(4,23),(3,17),(0,5),(0,1)] (a2 (b5 n9)) z4
lemma dS:H 436315802 (B 3695) 8:=a8 Vt (F (a9 (a3 (b5 n9)) dQ) (F (a9 (a2 (b6 n9)) dR) a1)) Yx
lemma dT:H 11184810 (B 3703) 8:=T (M':=436315802) (A':=(B 3695)) [(23,28),(21,27),(19,25),(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] (a3 (b6 n9)) dS
lemma dU:H 2884288 G 3:=T (M':=715) (A':=G) [(7,6),(7,9),(9,1),(7,0),(6,3),(3,21),(1,19),(0,18)] (a2 (b2 n9)) k7
lemma dV:H 11814044352 (B 3551) 7:=a8 Vu (F (a5 3551 (a4 dU)) a1) Yy
lemma dW:H 2884299 (B 3703) 7:=T (M':=11814044352) (A':=(B 3551)) [(0,30),(3,33),(1,31),(1,18),(0,21),(3,19),(3,6),(1,9),(0,7)] (a3 (b2 n9)) dV
lemma dX:H 2929344 (B 3703) 6:=T (M':=688036416) (A':=(B 3567)) [(21,18),(21,24),(19,27),(18,29),(13,6),(13,9),(9,11),(11,7),(9,12),(7,15),(6,17)] (a2 (b7 k0)) q9
lemma dY:H 11451115 (B 3703) 10:=a8 Vv (F dP (F dT (F (a5 3703 (a4 A0)) (F dW (F dX a1))))) Yz
lemma Ic:Y 15711995 (B 1663) 11 []:=f4 Nf (F dI a1) Gy
lemma Id:Y 15711995 (B 3707) 11 [34905131040]:=f4 Ng (F (a9 (a3 (b7 k0)) Y4) (F (a5 3707 (a4 Y6)) (F (a5 3707 (a4 Y7)) (F dO (F (a9 (a2 (b5 k0)) Y2) (F (a9 (a3 (b5 k0)) w7) (F (a9 (a2 (b6 k0)) y9) a1))))))) Gz
lemma Ie:Y 15711995 (B 3703) 11 [258048,34905131040]:=f4 Nh (F dY a1) Ha
lemma If:Y 15711995 (B 3711) 11 [16515072,258048,34905131040]:=f4 Ni (F z3 (F (a9 (a2 (b2 j9)) w7) (F Y5 (F X8 (F (a5 3711 (a4 Y7)) (F (a5 3711 (a4 Y6)) (F (a9 (a3 (b6 l8)) y9) (F (a9 (a3 (b2 j9)) Y1) a1)))))))) Hb
lemma Ig:Y 15711995 (B 3711) 11 [258048,34905131040]:=h9 16515072 (a3 (b6 k0)) Ie If
lemma Ih:Y 15711995 (B 3711) 11 [34905131040]:=h9 258048 (a2 (b2 k0)) Id Ig
lemma Ii:Y 15711995 (B 3711) 11 []:=h9 34905131040 (a3 (b2 k0)) Ic Ih
lemma dZ:H 15711995 (B 3711) 11:=r4 Ii
lemma eA:H 16777215 (B 3711) 11:=a8 Vw (F dZ a1) Za
lemma Qc:Y 68719476735 (B 2015) 13 (B 2015):=b8 Kr (F (a9 (a2 (b7 o1)) x1) a1) No
lemma Qd:Y 68719476735 (B 2031) 13 (B 2031):=b8 Ks (F (a5 2031 (a4 e4)) a1) Np
lemma Qe:Y 68719476735 (B 2039) 13 (B 2039):=b8 Kt (F (a5 2039 (a4 e4)) a1) Nq
lemma Qf:Y 68719476735 (B 2043) 13 (B 2043):=b8 Ku (F (a5 2043 (a4 e4)) a1) Nr
lemma Qg:Y 68719476735 (B 2045) 13 (B 2045):=b8 Kv (F (a5 2045 (a4 e4)) a1) Ns
lemma Qh:Y 68719476735 (B 2046) 13 (B 2046):=b8 Kw (F (a5 2046 (a4 e4)) a1) Nt
lemma Qi:Y 68719476735 (B 2047) 13 (B 2047):=b8 Kx (F (a5 2047 (a4 u6)) a1) Nu
lemma Qj:Y 68719476735 (B 3039) 13 (B 3039):=b8 Ky (F aT a1) Nv
lemma Qk:Y 68719476735 (B 3055) 13 (B 3055):=b8 Kz (F (a9 (a3 (b7 o1)) aW) a1) Nw
lemma Ql:Y 68719476735 (B 3063) 13 (B 3063):=b8 La (F (a9 (a2 (b5 o1)) y5) a1) Nx
lemma Qm:Y 68719476735 (B 3067) 13 (B 3067):=b8 Lb (F (a9 (a3 (b5 o1)) y5) a1) Ny
lemma Qn:Y 68719476735 (B 3069) 13 (B 3069):=b8 Lc (F (a9 (a2 (b6 o1)) D2) a1) Nz
lemma Qo:Y 68719476735 (B 3070) 13 (B 3070):=b8 Ld (F (a9 (a3 (b6 o1)) y5) a1) Oa
lemma Qp:Y 68719476735 (B 3071) 13 (B 3071):=b8 Le (F y5 a1) Ob
lemma Qq:Y 68719476735 (B 3551) 13 (B 3551):=b8 Lf (F (a5 3551 (a4 u6)) a1) Oc
lemma Qr:Y 68719476735 (B 3567) 13 (B 3567):=b8 Lg (F (a5 3567 (a4 w6)) a1) Od
lemma Qs:Y 68719476735 (B 3575) 13 (B 3575):=b8 Lh (F (a5 3575 (a4 e4)) a1) Oe
lemma Qt:Y 68719476735 (B 3579) 13 (B 3579):=b8 Li (F (a5 3579 (a4 e4)) a1) Of
lemma Qu:Y 68719476735 (B 3581) 13 (B 3581):=b8 Lj (F (a5 3581 (a4 k5)) a1) Og
lemma Qv:Y 68719476735 (B 3582) 13 (B 3582):=b8 Lk (F (a5 3582 (a4 e4)) a1) Oh
lemma Qw:Y 68719476735 (B 3583) 13 (B 3583):=b8 Ll (F (a5 3583 (a4 e4)) a1) Oi
lemma Qx:Y 68719476735 (B 3679) 13 (B 3679):=b8 Lm (F bO a1) Oj
lemma Qy:Y 68719476735 (B 3695) 13 (B 3695):=b8 Ln (F cE a1) Ok
lemma Qz:Y 68719476735 (B 3703) 13 (B 3703):=b8 Lo (F (a9 (a2 (b2 o1)) cF) (F (a9 (a3 (b2 o1)) X3) (F (a9 (a2 (b7 o3)) X9) (F (a9 (a3 (b7 o3)) Y0) (F (a9 (a2 (b5 o3)) As) (F (a9 (a3 (b5 o3)) dA) a1)))))) Ol
lemma Ra:Y 68719476735 (B 3707) 13 (B 3707):=b8 Lp (F (a9 (a2 (b5 k0)) Y2) (F (a9 (a2 (b6 o3)) Y0) (F (a9 (a3 (b6 o3)) dB) (F (a9 (a3 (b5 k0)) w7) (F (a9 (a2 (b2 o3)) Y3) (F (a9 (a3 (b2 o3)) dC) a1)))))) Om
lemma Rb:Y 68719476735 (B 3709) 13 (B 3709):=b8 Lq (F (a9 (b7 t5) dD) (F (a9 (a2 (b5 t5)) z3) (F (a9 (a3 (b5 t5)) Y3) (F (a9 (b6 t5) X9) (F dF a1))))) On
lemma Rc:Y 68719476735 (B 3710) 13 (B 3710):=b8 Lr (F (a9 (a2 (b2 t5)) Y5) (F dG (F (a9 (a3 (b2 t5)) z3) (F dH a1)))) Oo
lemma Rd:Y 68719476735 (B 3711) 13 (B 3711):=b8 Ls (F eA a1) Op
lemma Re:Y 68719476735 (B 3807) 13 (B 3807):=b8 Lt (F (a5 3807 (a4 w6)) a1) Oq
lemma Rf:Y 68719476735 (B 3823) 13 (B 3823):=b8 Lu (F (a5 3823 (a4 k5)) a1) Os
lemma Rg:Y 68719476735 (B 3831) 13 (B 3831):=b8 Lv (F (a5 3831 (a4 k5)) a1) Ot
lemma Rh:Y 68719476735 (B 3835) 13 (B 3835):=b8 Lw (F (a5 3835 (a4 w6)) a1) Ou
lemma Ri:Y 68719476735 (B 3837) 13 (B 3837):=b8 Lx (F (a5 3837 (a4 k5)) a1) Ov
lemma Rj:Y 68719476735 (B 3838) 13 (B 3838):=b8 Ly (F (a5 3838 (a4 k5)) a1) Ow
lemma Rk:Y 68719476735 (B 3839) 13 (B 3839):=b8 Lz (F (a5 3839 (a4 k5)) a1) Ox
lemma Rl:Y 68719476735 (B 3935) 13 (B 3935):=b8 Ma (F (a5 3935 (a4 u6)) a1) Oy
lemma Rm:Y 68719476735 (B 3951) 13 (B 3951):=b8 Mb (F (a5 3951 (a4 e4)) a1) Oz
lemma Rn:Y 68719476735 (B 3959) 13 (B 3959):=b8 Mc (F (a5 3959 (a4 u6)) a1) Pa
lemma Ro:Y 68719476735 (B 3963) 13 (B 3963):=b8 Md (F (a5 3963 (a4 e4)) a1) Pb
lemma Rp:Y 68719476735 (B 3965) 13 (B 3965):=b8 Me (F (a5 3965 (a4 e4)) a1) Pc
lemma Rq:Y 68719476735 (B 3966) 13 (B 3966):=b8 Mf (F (a5 3966 (a4 e4)) a1) Pd
lemma Rr:Y 68719476735 (B 3967) 13 (B 3967):=b8 Mg (F (a5 3967 (a4 e4)) a1) Pe
lemma Rs:Y 68719476735 (B 3999) 13 (B 3999):=b8 Mh (F (a5 3999 (a4 u6)) a1) Pf
lemma Rt:Y 68719476735 (B 4015) 13 (B 4015):=b8 Mi (F (a5 4015 (a4 e4)) a1) Pg
lemma Ru:Y 68719476735 (B 4023) 13 (B 4023):=b8 Mj (F (a5 4023 (a4 w6)) a1) Ph
lemma Rv:Y 68719476735 (B 4027) 13 (B 4027):=b8 Mk (F (a5 4027 (a4 e4)) a1) Pi
lemma Rw:Y 68719476735 (B 4029) 13 (B 4029):=b8 Ml (F (a5 4029 (a4 e4)) a1) Pj
lemma Rx:Y 68719476735 (B 4030) 13 (B 4030):=b8 Mm (F (a5 4030 (a4 e4)) a1) Pk
lemma Ry:Y 68719476735 (B 4031) 13 (B 4031):=b8 Mn (F (a5 4031 (a4 k5)) a1) Pl
lemma Rz:Y 68719476735 (B 4063) 13 (B 4063):=b8 Mo (F (a5 4063 (a4 w6)) a1) Pm
lemma Sa:Y 68719476735 (B 4079) 13 (B 4079):=b8 Mp (F (a5 4079 (a4 e4)) a1) Pn
lemma Sb:Y 68719476735 (B 4087) 13 (B 4087):=b8 Mq (F (a5 4087 (a4 e4)) a1) Po
lemma Sc:Y 68719476735 (B 4091) 13 (B 4091):=b8 Mr (F (a5 4091 (a4 k5)) a1) Pp
lemma Sd:Y 68719476735 (B 4093) 13 (B 4093):=b8 Ms (F (a5 4093 (a4 u6)) a1) Pq
lemma Se:Y 68719476735 (B 4094) 13 (B 4094):=b8 Mt (F (a5 4094 (a4 k5)) a1) Pr
lemma Sf:Y 68719476735 (B 4095) 13 (B 4095):=b8 Mu (F k5 a1) Ps
abbrev I6:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3679,3695,3703,3707,3709,3710,3711,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Ep:List E:=V 68719476735 10195993049 [] G
abbrev Eb:List (List E):=Ep.sublists.filter (fun l=>d7 68719476735 [] l&&X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dj:Eb.all (fun l=>I6.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cs:G.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Cb {m:ℕ} (h:Y 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬f7 (b4 68719476735) (c9 68719476735) 10195993049 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cs x (H1 G m x hx)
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
theorem Dw
  (every:∀ m ∈ I6,Y 68719476735 (B m) 13 (B m)):x7 68719476735 13:=by
 apply a4
 apply r4
 have chk:Z 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cw (B1 (A:=G) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dj l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Cb (every m hm) zs hz hp
lemma Dr:x7 68719476735 13:=Dw (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qc (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qd (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qe (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qf (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qg (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qh (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qi (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qj (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qk (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ql (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qm (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qn (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qo (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qp (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qq (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qr (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qs (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qt (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qu (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qv (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qw (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qx (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qy (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Qz (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ra (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rb (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rc (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rd (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Re (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rf (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rg (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rh (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ri (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rj (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rk (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rl (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rm (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rn (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ro (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rp (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rq (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rr (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rs (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rt (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ru (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rv (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rw (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rx (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ry (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rz (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sa (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sb (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sc (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sd (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Se (F (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sf a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,C3 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(10195993049:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d5 d0 (D6 d0) (c3 m1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ev i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c3 m1 i=0
      . exact Or.inl hx0
      . by_cases hx1:c3 m1 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Dt K6 (Nat.le_of_not_lt h))
 have hfin:c3 (w2 C.gates m1) C.output=e0:=by
  rw [← Eu,c3,Dz,List.map_map]
  congr 1;unfold m1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h5).length<=(if true then 1 else 0):=by
  rw [← Bs C]
  exact hnc
 have hb:=G9 (Ea C.gates hF B0.1 B0.2.1 true 12 m1 (D6 d0) hnc' K6 Nm hinv C.output hfin) hs
 rw [← B0.2.2] at hb
 exact Dr hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Sq (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (10195993049:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124887__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def C5:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,11]⟩,⟨.or,[3,9]⟩,⟨.or,[2,13]⟩,⟨.or,[1,6]⟩,⟨.or,[12,15]⟩,⟨.and,[14,16]⟩,⟨.or,[10,17]⟩,⟨.or,[11,18]⟩,⟨.or,[13,16]⟩,⟨.or,[0,12]⟩,⟨.and,[18,21]⟩,⟨.not,[19]⟩,⟨.and,[20,23]⟩,⟨.or,[22,24]⟩],25⟩
theorem Sl:PEqualNP.MetaComplexity.FanInTwo C5:=by
 intro g hg
 simp only [C5,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124887__k14_aux
open PEqualNP.Outside.V_meta_124887__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124887__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨C5, Sl, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Sq C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
