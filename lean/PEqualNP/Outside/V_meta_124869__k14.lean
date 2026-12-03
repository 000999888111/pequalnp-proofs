import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124869__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Ru (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Ft (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ru bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i8:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Ft bop uop s z s'/\i8 zs s'
variable {bop uop goal}
theorem l3 {zs:List α} {s:Finset α} (h:i8 bop uop goal zs s) :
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
theorem D6 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:i8 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem z4 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i8 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def t8:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\t8 xs ys)
 | _,_=>False
lemma As (pfx:List ℕ) {xs ys:List ℕ} (h:t8 xs ys) :
  t8 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Cy:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ t8 ys xs:=by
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
theorem l6 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem d1 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ey {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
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
lemma A6 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u0 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem h6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma x4 (x l:ℕ):a4 x l=(x/64^l) % 64:=by
 unfold a4
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g8 (x:ℕ):a4 x 0=x % 64:=by rw [x4];simp
lemma g7 (x l:ℕ):a4 x (l+1)=a4 (x/64) l:=by
 rw [x4,x4,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m4 (x y l:ℕ):a4 (x&&&y) l=a4 x l&&&a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma v6 (x y l:ℕ):a4 (x|||y) l=a4 x l|||a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma D9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 x l+a4 y l < 64) ->
  x+y < 64^L/\∀ l < L,a4 (x+y) l=a4 x l+a4 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [g8] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (x/64) l+a4 (y/64) l < 64:=fun l hl=>by
   simpa [g7] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g8,g8,g8,hmod]
    | succ l=>rw [g7,g7,g7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 y l<=a4 x l) ->
  x - y < 64^L/\∀ l < L,a4 (x - y) l=a4 x l - a4 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [g8] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (y/64) l<=a4 (x/64) l:=fun l hl=>by
   simpa [g7] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a4 b l<=a4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [g8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g8,g8,g8,hmod]
  | succ l=>rw [g7,g7,g7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def j7 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j7 K rest
lemma r6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=a4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f8]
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
  unfold f8
  have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g8];exact h0
    | succ l=>rw [g7];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma E2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j7 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a4 (j7 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j7
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g8];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g7]
     have hdiv:((32+K - p.2)+64*j7 K rest)/64=j7 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma u8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma A7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma A3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Dd {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Bo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cq {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma De {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dp {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def a9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma x7 (M a b:ℕ):a9 M a b=a9 M b a:=by
 simp [a9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v5 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma E5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d8 M' av (a&&&M')) (hb:d8 M' av (b&&&M'))
  (hz:z ∈ a9 M a b) :
  d8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ a9 M' a' b'):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma E6 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d8 M' av (a&&&M')) (hz:z ∈ d0 M a) :
  d8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d0 M' a'):=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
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
def c7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i3 (M' w:ℕ):c7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c7;simp
end MaskOps
section Encoding
def m0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m0 l
theorem z9 (l:List Bool) (i:ℕ):(m0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m0];cases b
   . simp
   . simp;omega
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m0 (pairs.map fun pq=>w.testBit pq.1)
def f3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m0 (pairs.map fun pq=>w.testBit pq.2)
lemma F2 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f1,z9,F2]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f3,z9,F2]
lemma Fu (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i5,i5,i5]
 split_ifs <;> simp
lemma Hh (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i5,i5,i5]
 split_ifs <;> simp
lemma Fr (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a&&&b)=f3 pairs a&&&f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Hg (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a|||b)=f3 pairs a|||f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Fv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i5,i5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Fs {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f3 pairs (M^^^a)=(2^pairs.length - 1)^^^f3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma F5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j8 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j8,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure m2 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def w8 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k6 (n:ℕ) (f:ℕ->Bool):d3 n f=f n:=by cases n <;> rfl
theorem Rt {α:Type} (n:ℕ) (f:ℕ->α):w8 n f=f n:=by cases n <;> rfl
def c6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e9 (x y:Bool):c6 x y=(x||y):=by cases x <;> rfl
def p9 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Ga (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):p9 ls a b s=true:=by
 unfold p9;simp only [h6]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Fi (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r3 ls a s=true:=by
 unfold r3;simp only [h6]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c8 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c8 d w) ih) ws
theorem q6 (d:Bool):a8 d []=0:=rfl
theorem h9 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(c8 d w)|||a8 d ws:=rfl
theorem F9 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [q6]
 | cons x xs ih=>simp [h9,ih,Nat.or_assoc]
theorem x2 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(c8 d w).testBit r):=by
 induction ws with
 | nil=>simp [q6]
 | cons w ws ih=>simp [h9,ih]
def r9 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b6 sA=>Nat.beq (Nat.lor b6 sA) m60)
  (fun w tl ih =>
   w8 (Nat.land w.hi w.s1) (fun wA =>
   w8 (a8 true tl) (fun suf =>
   fun b6 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d3 (Nat.lor b6 w.s0) (fun r1 =>
      d3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c6
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) m60))
        (Nat.beq r1 b6))))
     true (Nat.beq (Nat.lor b6 sA) m60))))
  ws
def t1 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (r9 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def B4 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Hi (z:ℕ) (ws:List E):B4 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B4 z xs) true (Nat.beq z x.tt)=_
  rw [h6,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def j0 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (B4 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem F3 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  j0 cell z ws=true:=by
 unfold j0;simp only [h6,Hi]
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
def w4 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K1 (xs:List E):∀ acc k,w4 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change w4 xs (x::acc) k=_;rw [ih];simp
def f7 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem G3 (target:ℕ) (ws:List E):f7 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [f7];rfl
  | cons _ _=>simp [f7]
def k0 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q9 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d3 (Nat.land a.tt b.tt) fun ab =>
     d3 (Nat.lor a.tt b.tt) fun aob =>
      c6 (Nat.beq a.tt target)
      (c6 (Nat.beq b.tt target)
      (c6 (Nat.beq ab target)
      (c6 (Nat.beq aob target)
      (c6 (Nat.beq ab ngoal)
      (c6 (Nat.beq aob ngoal)
       (d3 (Nat.xor cell a.tt) fun na =>
       d3 (Nat.xor cell b.tt) fun nb =>
        c6 (Nat.beq (Nat.land na b.tt) target)
        (c6 (Nat.beq (Nat.lor na b.tt) target)
        (c6 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d3 (Nat.land a.tt b.tt) fun ab =>
      d3 (Nat.lor a.tt b.tt) fun aob =>
       c6 (Nat.beq a.tt target)
       (c6 (Nat.beq b.tt target)
       (c6 (Nat.beq c.tt target)
       (c6 (Nat.beq (Nat.land ab c.tt) target)
       (c6 (Nat.beq (Nat.lor aob c.tt) target)
       (c6 (Nat.beq (Nat.lor ab c.tt) target)
       (c6 (Nat.beq (Nat.land aob c.tt) target)
       (c6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def u4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem J7 (ws:List E):u4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change u4 _+1=_+1;rw [ih]
def t7 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (t1 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def R1 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d3 (Nat.xor zlo zhi) fun zs1 =>
  d3 (Nat.land zlo zs1) fun zs0 =>
  d3 (Nat.lor (Nat.lor pmCut (a8 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  w4 mid post fun m=>w4 pre m fun r =>
   c6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (t7 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c6
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t7 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c6
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t7 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (t7 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def R2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d3 (Nat.lor x y) fun zc =>
 d3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R1 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (j0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R2 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (p9 ls a.tt b.tt tt)
def x9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d3 (c8 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (u3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (u3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def w3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d3 (c8 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (x9 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j2 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def o6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m2 :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if t1 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Ek (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  t7 m60 chkT chkS next ls pz c=(o6 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold t7 o6;simp only [h6]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases t1 m60 c <;> simp
def j1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m2 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !p9 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j0 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o6 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m2
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c8 d b
  let r:=j2 pre mid post
  j1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m2
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c8 d a
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i6 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma z8 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j2 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u3 R2 R1 j1 j2
 simp only [k6,h6,K1,e9,Ek]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases p9 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j0 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          z8,hd,Bool.and_assoc]
 . cases p9 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j0 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          z8,hd,Bool.and_assoc]
theorem Ex (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   x9 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m8 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d3 (c8 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (x9 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k6,h6,h6,ih,J5,J5]
  simp only [m8,List.any_append]
  cases (j1 cell m60 guard d maxNext sz ls pz ws a b sa (c8 d b) pmCut (j2 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j1 cell m60 guard d maxNext sz ls pz ws a b sa (c8 d b) pmCut (j2 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   w3 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i6 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d3 (c8 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w3 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (x9 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k6,h6,ih,Ex]
  simp only [i6,List.any_append]
  cases (m8 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def T (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (T l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then t1 m60 l else true)
end FastEval
section Soundness
def v9 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a4 x l<=1/\(a4 x l=1->P l)
structure b8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f1 pairs w.tt
 hhi:w.hi=f3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:v9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:v9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) :
  v9 w.c lanes.length (fun l=>c7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,v6]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=A7 ha1 hb1
 refine ⟨h1,fun he=>(i3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fu]
 . rw [ha.hhi,hb.hhi,Fr]
 . refine ⟨q4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=A7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨u8 ha.hb.1,fun l hl=>?_⟩
   rw [m4]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=A3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Lv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hh]
 . rw [ha.hhi,hb.hhi,Hg]
 . refine ⟨u8 ha.ha.1,fun l hl=>?_⟩
   rw [m4]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=A3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=A7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h8]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m5 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b8 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b8 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fv (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Fs (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i5,i4]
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
lemma Av {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a4 (a.c&&&b.c) l<=a4 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m4,v6]
 . exact Bo h1 h2 h3 h4
 . exact Cq h1 h2 h3 h4
lemma Fl (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ge (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t0 (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ez (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma r8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i8 (a9 M) (d0 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [x2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=D6 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Fl M pairs[r].1 pairs[r].2) (Ge M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v3 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
lemma r7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i8 (a9 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=l3 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [x2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=z4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Ak {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i8 (a9 M) (d0 M) target zs s->s.card=zs.length ->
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
  have htcard:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=z4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ez M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=z4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t0 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma x5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b8 M pairs lanes w)
  (R S:Finset ℕ) (b6 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b6.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b6.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b6 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d7,d7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,x2,Nat.testBit_two_pow_sub_one]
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
   have h3:rest.any (fun w=>(c8 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c8 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Ar {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b6 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b6.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b6.testBit r=false/\sA.testBit r=false) ->
   r9 (2^pairs.length - 1) ws b6 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b6 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d7];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b6 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (w8 (Nat.land w.hi w.s1) (fun wA=>w8 (a8 true rest) (fun suf =>
   fun b6 sA=>Bool.rec (d3 (Nat.lor b6 w.s0) (fun r1=>d3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c6
     (Bool.rec false (r9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (r9 (2^pairs.length - 1) rest b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (r9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (r9 (2^pairs.length - 1) rest b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b6))))
    true (Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1))))) b6 sA=true
  simp only [Rt,k6,h6]
  by_cases hdone:Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b6 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,m3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b6.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,e7,x0 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b6 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b6.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d7,Nat.testBit_lor,e7,x0 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b6 w.s0) b6=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b6 w.s0=b6:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b6.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d7,Nat.testBit_lor,e7,x0 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=x5 rest hwf_r (R.erase w.tt) (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b6 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d7,Nat.testBit_lor,e7,x0 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=x5 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b6 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b6 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e9,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=x5 rest hwf_r R (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=x5 rest hwf_r (R.erase w.tt) S (Nat.lor b6 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b6 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma y9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i8 (a9 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  t1 (2^pairs.length - 1) ws=true:=by
 unfold t1;rw [h6]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=r7 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Ak hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Ar ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma E9 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i8 (a9 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k0 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u9 hnd h
  simp [k0,e9,ha]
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
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k0,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=u9 hnd hs'
    simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k0,e9,hx,hae]
lemma F0 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i8 (a9 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  q9 M target (M^^^target) ws=true:=by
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
 . have hr1:=E9 hnd h h1
   cases ws with
   | nil=>simp [k0] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q9,k0] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q9,k6,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k0] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e4,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [q9,e9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [q9,k6,e9,Bool.or_eq_true,Nat.beq_eq,e7,d7,u0]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [q9,k6,e9,Bool.or_eq_true,Nat.beq_eq,e7,d7]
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
def d4 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a4 w.c l).sum
lemma Az {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d4 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d4]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l4 hwf_w).2 l hl
  simp only [d4,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d4 at iht;omega
  . have hc0:a4 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Ax {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m2),
   (c ∈ j1 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (a8 d l1)) (j2 pre (l1.reverse++acc) post) post false \/
    c ∈ j1 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (a8 d l1)) (j2 pre (l1.reverse++acc) post) post true) ->
   c ∈ m8 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m8,List.mem_append,List.reverse_nil,q6,d7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h9,d7,Nat.or_assoc] using hc
lemma Ay {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m2),
   (c ∈ j1 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (j2 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j1 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (j2 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i6 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i6,List.mem_append,List.reverse_nil,q6,d7,Nat.or_zero] at hc ⊢
  left;exact Ax l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h9,d7,Nat.or_assoc] using hc
lemma F4 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d4 l1 l=d4 l2 l :=
 (hp.map _).sum_eq
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i1 tt rest
def i2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i2 tt rest
lemma Bi (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v9 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [g7]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Bj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v9 (i2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i2
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i2 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [g7]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i2 tt rest)/64 =
       i2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w) (hlen:ws.length<=63) :
  T ws < 64^lanes.length /\
  ∀ l < lanes.length,a4 (T ws) l=d4 ws l/\d4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [T,d4,x4],by simp [d4]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l4 hwf_w
  have hadd:=D9 lanes.length w.c (T rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a4 (w.c+T rest) l=a4 w.c l+d4 rest l /\
   a4 w.c l+d4 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def d9:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>d9 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,d9 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,d9 false k (insert z av))
def e1:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e1 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e1 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e1 false u (insert z av0) av)
def H3:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def h5 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,H3 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e0:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',h5 bop uop false s z s'/\e0 nb zs s') \/
   (nb=true/\∃ s',h5 bop uop true s z s'/\e0 false zs s')
variable {bop uop goal}
theorem F6 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d9 bop uop goal nb k av) (hle:k<=n) :
  d9 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem z3 {k:ℕ} {av:Finset α} (h:d9 bop uop goal false k av) :
  d9 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x1 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d9 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  d9 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem y7 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e1 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e1 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem D8 {u:ℕ} {av0 av:Finset α} (h:e1 bop uop false u av0 av) :
  e1 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem E4 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e1 bop uop (!nb) u av0 av) (hb:d9 bop uop goal nb m av) :
  d9 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e1 bop uop used u av0 av->d9 bop uop goal nb' m av ->
   d9 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x1 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact z3 hsub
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
theorem D7 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e1 bop uop used u av0 av) :
  e1 bop uop used (u+1) av0 av:=Or.inl h
theorem E0 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e1 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e1 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem E1 {u:ℕ} {av0 av:Finset α} (h:e1 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e1 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Ae {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e1 bop uop used u av0 s) (hs:h5 bop uop false s z s') :
  e1 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact y7 (E0 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Af {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e1 bop uop false u av0 s) (hs:h5 bop uop true s z s') :
  e1 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact y7 (E1 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem y8 {zs:List α} {s:Finset α} (h:e0 bop uop goal false zs s) :
  e0 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h7 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e0 bop uop goal nb zs s):i8 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Ad {zs:List α} {s:Finset α}
  (h:e0 bop uop goal false zs s):i8 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem E7 {nb:Bool} {k:ℕ} {av:Finset α} (h:d9 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e0 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,y8 htr⟩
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
theorem Aj {nb:Bool} {zs:List α} {s:Finset α} (h:e0 bop uop goal nb zs s) :
  d9 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x1 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x1 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def v4 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,H3 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g5:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v4 bop uop false ls s z s'/\g5 nb z zs s') \/
   (nb=true/\∃ s',v4 bop uop true ls s z s'/\g5 false z zs s')
def j5:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,h5 bop uop false s0 z sm/\j5 used zs sm s) \/
   (used=true/\∃ sm,h5 bop uop true s0 z sm/\j5 false zs sm s)
variable {bop uop goal}
theorem k9 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g5 bop uop goal nb ls zs s):e0 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Bm {u1 u2:Bool} {s0 s1 e4:Finset ℕ} {z1 z2:ℕ}
  (h1:h5 bop uop u1 s0 z1 s1) (h2:h5 bop uop u2 s1 z2 e4)
  (hnot:¬ v4 bop uop u2 z1 s1 z2 e4) :
  (∃ s' ⊆ s0,h5 bop uop u1 s' z1 e4) \/
  (z2 < z1/\∃ sm,h5 bop uop u2 s0 z2 sm/\h5 bop uop u1 sm z1 e4):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j3,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j3,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j3:=by
  have hm:z1 ∈ A2 ∪ j3:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j3.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j3
 have hr2_eq:j3=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Bn {u1 u2:Bool} {p:List ℕ} {s0 s1 e4:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j5 bop uop u1 p s0 s1) (h2:h5 bop uop u2 s1 z e4) :
  j5 bop uop (u1||u2) (p++[z]) s0 e4:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨e4,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,e4,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Ac {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j5 bop uop used p s0 s1) (h2:e0 bop uop goal nb q s1) :
  e0 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact y8 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:e0 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Al {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j5 bop uop used p s0 s) :
  e1 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 e4:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e1 bop uop u_pre u av0 s1->j5 bop uop u_rem p s1 e4 ->
   e1 bop uop (u_pre||u_rem) (u+p.length) av0 e4:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 e4 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 e4 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Ae hr hst
     have res:=ih (u+1) u_pre u_rem sm e4 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Af hr hst
     have res:=ih (u+1) true false sm e4 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Ai {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j5 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j5 bop uop u_pre L s0 s_prev/\h5 bop uop u1 s_prev z1 s:=by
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
lemma Au {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e0 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e0 bop uop goal true ys s')->¬ t8 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j5 bop uop used pfx s0 s ->
   e0 bop uop goal (!used) sfx s ->
   g5 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    h5 bop uop u2 s z2 s_next ->
    e0 bop uop goal (!(used||u2)) sfx s_next ->
    v4 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g5 bop uop goal (!(used||u2)) z2 sfx s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Ai hreach
     rcases Bm hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e1 bop uop u_pre prev_rev.reverse.length av0 s' :=
        y7 (Al hs0 hr_prev) hs'sub
       have htr_short:e0 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact y8 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d9 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Aj htr_short
       have hinv_u:e1 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d9 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        E4 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=E7 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:e0 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:e0 bop uop goal true ys s0 :=
        Ac (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:t8 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact As prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j5 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Bn hdisj2 hreach hst2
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
theorem Bp {k:ℕ} {av0:Finset ℕ} (h:d9 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g5 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=E7 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e0 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e0 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e0 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Cy t (fun xs=>∃ s ⊆ av0,e0 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Au hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Ag {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e0 (a9 M) (d0 M) target nb zs s ->
   (∀ w ∈ s,d8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c7 M' w=true)).card<=zs.length /\
    d9 (a9 M') (d0 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c7 M' target=false:=by
   cases h:c7 M' target
   . rfl
   . rcases (i3 M' target).mp h with h0 | h1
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
    have hinv_rest:∀ w ∈ rest,d8 M' av (w&&&M'):=fun w hw =>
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
     rw [i3] at hfa hfb ⊢
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c7 M' a=true\/c7 M' b=true\/c7 M' z=true
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i3 M' a).mp hfa with h0 | h1
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h0];left;simp
           . rw [h8,h0,Nat.zero_or];exact hb_inv
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h8,h1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i3 M' b).mp hfb with h0 | h1
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h0];left;simp
           . rw [h8,h0,Nat.or_zero];exact ha_inv
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h8,h1,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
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
      rcases E5 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,d8 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c7 M' z=c7 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i3,i3,v5 hsub]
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
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases (i3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,z3 hb'⟩
    . rcases E6 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,z3 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma F1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:e0 (a9 M) (d0 M) target false zs (ws.map E.tt).toFinset) :
  a8 false ws=2^pairs.length - 1:=by
 have hm:=Ad h
 apply Nat.eq_of_testBit_eq;intro r
 rw [x2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=D6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t0 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m3 (hwf w hw)] at hwr;simp [hr] at hwr
def k4 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq a.tt target)
    (c6 (Nat.beq b.tt target)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d3 (Nat.land a.tt b.tt) fun ab =>
      d3 (Nat.lor a.tt b.tt) fun aob =>
       c6 (Nat.beq a.tt target)
       (c6 (Nat.beq b.tt target)
       (c6 (Nat.beq c.tt target)
       (c6 (Nat.beq (Nat.land ab c.tt) target)
       (c6 (Nat.beq (Nat.lor aob c.tt) target)
       (c6 (Nat.beq (Nat.lor ab c.tt) target)
       (c6 (Nat.beq (Nat.land aob c.tt) target)
       (c6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma E3 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e0 (a9 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k4 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u9 hnd h
  simp [k4,ha]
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
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k4,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Bl {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e0 (a9 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v8 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=E3 hnd h h1
   cases ws with
   | nil=>simp [k4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k4,v8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v8,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k4] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨e4,⟨A2,j3,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j3={target} at htl2
        have hz2_nr2:z2 ∉ j3:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j3=∅:=by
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
        have hz2_zc:z2 ∈ a9 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact x7 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [v8,e9,Bool.or_eq_true,Nat.beq_eq,e7,d7]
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
         have h3:=F0 hnd hsub ht0 ht1 (h7 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def Q9 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d3 (Nat.xor m60 a.lo) fun zlo =>
  d3 (Nat.xor m60 a.hi) fun zhi =>
  d3 (Nat.land a.hi a.s1) fun zs0 =>
  d3 (Nat.lor (Nat.lor preCut0 (a8 false post)) zs0) fun baseZ0 =>
  w4 pre post fun r =>
   c6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def R0 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q9 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (j0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def y0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R0 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (r3 ls a.tt tt)
def B3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (y0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m2 :=
 let tt:=Nat.xor cell a.tt
 if !r3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j0 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def p8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m2
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  p8 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Gd (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  y0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold y0 R0 Q9 q5
 simp only [k6,h6,K1,e9]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r3 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j0 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,z8,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Gc (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   B3 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (p8 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (B3 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (y0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [h6,ih,Gd]
  simp only [p8,List.any_append]
  cases (q5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Dc {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m2),
   c ∈ q5 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ p8 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,q6,d7,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,p8,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h9,c8,d7,Nat.or_assoc] using hc
structure N where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def A8 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d3 (u4 ws) fun sz =>
  c6 (f7 target ws) (w3 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def B1 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d3 (u4 ws) fun sz =>
  d3 (Nat.succ nk) fun maxNext =>
   c6 (f7 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c6 (w3 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (B3 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (w3 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a8 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def t5 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>f7 target ws,fun _ _ ws=>f7 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k0 target ngoal ws,fun _ _ ws=>k4 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>q9 cell target ngoal ws,fun _ _ ws=>v8 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (B1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          A8 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def J (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (t5 cell target ngoal m60 guard k).2
  (t5 cell target ngoal m60 guard k).1
  nb ls pz ws
def f9 (cell m60 guard:ℕ) (nk:ℕ) (st0:N):List N :=
 let sz:=u4 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a8 false st0.ws) m60 then
    (i6 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i6 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (p8 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i6 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem G8 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:N) :
  J cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (f7 target st0.ws||(f9 cell m60 guard (k+2) st0).any
    (fun s=>J cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold J f9
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change A8 cell target m60 guard (k+2) (t5 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold A8
   simp only [k6,e9,G6,List.any_map,Function.comp_def]
 . unfold J f9
   simp only [hnb,↓reduceIte]
   change B1 cell target m60 guard (k+2)
    (t5 cell target ngoal m60 guard (k+2)).1
    (t5 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B1
   simp only [k6,e9,h6,G6,Gc]
   congr 1
   cases Nat.beq (u4 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a8 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem q3 (cell target ngoal m60 guard k:ℕ) (L:List N)
  (h1:L.all (fun s=>!f7 target s.ws)=true)
  (h2:(L.flatMap (f9 cell m60 guard (k+2))).all
   (fun s=>!J cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!J cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [G8]
 have hng:f7 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(f9 cell m60 guard (k+2) s).any (fun c=>J cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (f9 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i7 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a4 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e1 (a9 M_l) (d0 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d8 M_l av (w.tt&&&M_l)) /\
   a4 pz l+lb_l+d4 ws l=32+u+k
lemma v2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (a9 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:i7 nb avM_fn lanes k pz ws)
  (htr:e0 (a9 M) (d0 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 lanes.length=f8 lanes.length:=by
 rw [r6 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Ag hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=E4 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (F6 hb_all (by omega))
 have hfc:=Az hnd hwf hl
 omega
lemma Am {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b8 M pairs lanes a) (hwf_b:b8 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ a9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i7 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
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
  i7 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62 /\
   a4 pz0 l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l):=by
 have hac_bl:=l4 hwf_a
 have hbc_bl:=l4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=u8 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q4 (q4 hwf_a.ha.1 hwf_b.ha.1) (u8 hwf_a.hb.1)
  . exact q4 (u8 hwf_a.ha.1) (q4 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a4 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m4,v6]
  . exact De h1 h2 h3 h4
  . exact Dp h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a4 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m4]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (A3 h1 h2).1
 have hadd:=D9 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g6 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Av hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a4 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a4 ((pz+(a.c&&&b.c)) - nw.c) l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a4 (a.c&&&b.c) l<=a4 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e1 (a9 M_l) (d0 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d8 M_l av' (w.tt&&&M_l)) /\
    a4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a4 a.c l+a4 b.c l+d4 r l:=by
   rw [F4 hperm l];simp only [d4,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d4 (nw::r) l=a4 nw.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a4 a.c l=0/\a4 b.c l=0
  . rcases E5 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,D7 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m4,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E0 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m4,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a4 a.c l=1\/a4 b.c l=1:=by omega
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h0];left;simp
         . rw [h8,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h8,h1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h0];left;simp
         . rw [h8,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h8,h1,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Dd hca1 hcb1).2 hone
      rw [m4] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::b::r) l=a4 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::a::r) l=a4 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::b::r) l=a4 a.c l+a4 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ap {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b8 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d0 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i7 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i7 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62/\a4 pz0 l=a4 pz l - a4 a.c l):=by
 have hac_bl:=l4 hwf_a
 have hsub0:=g6 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e1 (a9 M_l) (d0 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d8 M_l av' (w.tt&&&M_l)) /\
    a4 (pz - a.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a4 a.c l+d4 r l:=by
   rw [F4 hperm l];simp only [d4,List.map_cons,List.sum_cons]
  have hsum_nwr:d4 (nw::r) l=a4 a.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a4 a.c l=0
  . rcases E6 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,D8 (D7 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E1 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a4 a.c l=1:=by omega
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,v5 (hL_sub _ hmem)]
     rcases (i3 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,D8 hr_av,?_,by omega⟩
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
 . have hsa:=g6 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::r) l=a4 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Ei {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (a9 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:i7 nb avM_fn lanes (k+3) pz ws)
  (hpor:g5 (a9 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ f9 M (2^pairs.length - 1) (f8 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
    i7 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g5 (a9 M) (d0 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k9 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=u9 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a4 pz l :=
   (r6 lanes.length pz hinv.1).mp (v2 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f8 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l3 (h7 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ o6 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold o6;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=y9 hp hnc hwfc (hfc ▸ h7 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=r7 hp hnc hwfc (hfc ▸ h7 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ a9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ i6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
        i7 nb avM_fn lanes (k+2) c.pz c.ws /\
        g5 (a9 M) (d0 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:b8 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b8 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:j0 M z ws=true :=
      F3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:p9 ls a.tt b.tt z=true:=Ga ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b8 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Gr hwf_a hwf_b
      . subst hz_eq;exact Lv hwf_a hwf_b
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
     have hli:=Am (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b8 M pairs lanes w) /\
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
     have hstep_inv':i7 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=v2 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [r6 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(r6 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l4 hwf_a;have hbc_bl:=l4 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a4 pz0 j:=by
       intro j hj
       have hrel:a4 pz0 j+a4 nw.c j=a4 pz j+a4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a4 nw.c j<=1:=((l4 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g6 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g6 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,F9,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (c8 d a) (c8 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (j2 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j2 (l0.reverse++[]) l1.reverse post=r:=by simp [j2,r,List.append_assoc]
      rw [hr_of]
      unfold j1
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':p9 ls a.tt b.tt z=true:=hpor_b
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c8 d nw|||a8 d r:=by
       rw [hbase_cut,d7,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c8 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,h9] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||a8 d r) (c8 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h9,h9] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (a8 d r) (c8 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||a8 d r) (c8 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h9,h9] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (a8 d r) (c8 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i6 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ay l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold f9;simp only [J7]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60 :=
       fun _ _ hwfc hfc=>F1 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x7 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact r7 hp hnc hwfc (hfc ▸ h7 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x7 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=r7 hp hnd hwf (h7 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>r8 hp hwfc (hfc ▸ h7 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x7 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>r8 hp hwfc (hfc ▸ h7 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l3 (h7 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:j0 M z ws=true :=
     F3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:r3 ls a.tt z=true:=Fi ls a.tt z (by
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
    have hwf_a:b8 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b8 M pairs lanes nw:=by
     subst hzeq
     exact Gs (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Ap (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,b8 M pairs lanes w:=by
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
     . have hac_bl:=l4 hwf_a
       have hsa:=g6 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a8 false cws=m60:=F1 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)=a8 false r:=by
     simp [r,F9]
    have hun:⟨z,cpz,cws⟩ ∈ q5 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 false l0)) r post:=by
     unfold q5
     have hpor':r3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u0,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':j0 M (Nat.xor M a.tt) ws=true:=by simpa [u0,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)) (Nat.land a.hi a.s1)=c8 false nw|||a8 false r:=by
      rw [hbase_cut0,d7,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c8 false nw|||a8 false r) m60=true:=by simpa [Nat.beq_eq,h9] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c8 false nw|||a8 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h9,h9] at hcut0;simp only [c8] at hcut0
        change (nw.s0|||a8 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a8 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ p8 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ p8 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dc l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold f9;simp only [J7,↓reduceIte]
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
   1<=p.2/\¬ d9 (a9 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
   i7 nb avM_fn lanes k pz ws ->
   g5 (a9 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   J M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=u9 hnd hpor
  cases nb <;> simp [J,t5,G3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact E3 hnd (k9 hpor) hle
   . exact E9 hnd (h7 (k9 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Bl hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k9 hpor) hle
    . exact F0 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h7 (k9 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=G8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [G3,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Ei hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d6:ℕ:=36
def d2:ℕ:=68719476735
def e3:ℕ:=8539834856
lemma Fc:d2=2^d6 - 1:=by decide +kernel
lemma m7 (r:ℕ):d2.testBit r=decide (r < d6):=by
 rw [Fc,Nat.testBit_two_pow_sub_one]
def G9:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Rl (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l9:List (List Bool):=G9.map Rl
def G:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C1 (M:ℕ):Finset ℕ:=(G.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def t9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f1 pairs w.tt)&&Nat.beq w.hi (f3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i1 w.tt lanes)&&Nat.beq w.b (i2 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def u7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f1 pairs w
 let hi:=f3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i1 w lanes
 let b:=i2 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i9 xs acc else i9 xs (x::acc)
lemma G2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:t9 M pairs lanes w=true):b8 M pairs lanes w:=by
 unfold t9 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7,d7,u0] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Bi w.tt lanes
 . rw [hb];exact Bj w.tt lanes
def f4 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c4 (E:List (List Bool)) (i:ℕ):ℕ:=m0 (E.map fun w=>w.getD i false)
theorem Dq (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j6 (E:List (List Bool)) (i r:ℕ) :
  (c4 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c4,z9,Dq]
theorem A5 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem A4 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ds {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f4 w g).getD i false=w.getD i false:=by
 simp only [f4,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dr {w:List Bool} {g:Gate} :
  (f4 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f4,List.getD_eq_getElem?_getD]
theorem G0 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f4 w g)).getD r []=if r < E.length then f4 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem A9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c4 (E.map (fun w=>f4 w g)) i=c4 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j6,j6,G0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Ds (by rw [hl _ (A5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [A4 (Nat.le_of_not_lt h)]
theorem Ej {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c4 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j6,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (A5 h)];exact hi)
 . rw [A4 (Nat.le_of_not_lt h)];rfl
theorem Fk {E:List (List Bool)} (hN:E.length=d6) (i r:ℕ) (hr:d6<=r) :
  (c4 E i).testBit r=false:=by
 rw [j6,A4 (by omega)];rfl
lemma G7 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x&&&d2=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m7]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma H1 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x|||d2=d2:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m7]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def B0 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l8 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d6<=r->z.testBit r=false)) :
  c4 (E.map (fun w=>f4 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j6,G0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dr (w:=E.getD r []) (g:=g)
   rw [hl _ (A5 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w2 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f4 w g)) E
theorem Et (gs:List Gate) :
  ∀ E,w2 gs E=E.map (fun w=>gs.foldl f4 w):=by
 induction gs with
 | nil=>intro E;simp [w2]
 | cons g gs ih=>intro E;show w2 gs (E.map (fun w=>f4 w g))=_;rw [ih,List.map_map];rfl
lemma Oy:l9.length=d6:=by decide +kernel
lemma J6:∀ w ∈ l9,w.length=12:=by decide +kernel
lemma z5:e3≠0/\e3≠d2/\e3&&&d2=e3:=by decide +kernel
lemma Fq:(List.range 12).all (fun i =>
  let x:=c4 l9 i
  Nat.beq x 0||Nat.beq x d2||(G.map (fun u=>Nat.land u d2)).contains x)=true:=by decide +kernel
lemma Fp:m0 (G9.map (fun p=>(8539834856:ℕ).testBit (6*p.1.val+p.2.val)))=e3:=by decide +kernel
def m6 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cp (i j w k:Nat) :
  (m6 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m6]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m6,if_pos h] using h
   . simp only [m6,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m6,if_pos h] using h.symm
   . simp only [m6,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m6
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m6 i j (e5 xs w)
def z7:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (z7 xs)
theorem v0 (xs:List (Nat×Nat)) (w k:Nat) :
  (e5 xs w).testBit k=w.testBit (z7 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cp i j _ k).trans (ih _)
theorem Cn (xs:List (Nat×Nat)):Function.Injective (e5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(z7 xs).surjective k
 simpa only [v0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cm (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a&&&b)=e5 xs a&&&e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_land]
theorem Cu (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a|||b)=e5 xs a|||e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_lor]
theorem Co (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a^^^b)=e5 xs a^^^e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v0,Nat.testBit_xor]
theorem Bk (xs:List (Nat×Nat)):e5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v0]
def e8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def t4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::t4 xs (am/2) else t4 xs (am/2)
def B (am:ℕ):List ℕ:=t4 G am
theorem Ew {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e8 M A ⊆ e8 M A':=by
 intro x hx
 simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem F8 (L:List ℕ):∀ (am a:ℕ),a ∈ t4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [t4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [t4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d5 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def U (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j8 M target (List.range d6)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i9 raw []).map (u7 pairs lanes)
def l5 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j8 M target (List.range d6)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (j7 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (t9 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j8 M target (List.range d6)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (j7 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cv (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l5 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (t9 M (j8 M target (List.range d6)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem F7:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i9,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Cx:∀ (xs acc:List ℕ),acc.Nodup->(i9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i9,if_pos hc];exact ih acc h
  . rw [i9,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Oz (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(u7 pairs lanes w).tt=w:=rfl
theorem Eq (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (u7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Oz]
theorem G4 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (U M target lanes A).map E.tt =
   i9 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Eq _ _ _
theorem El {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  t9 M pairs lanes (u7 pairs lanes y)=true:=by
 have e:t9 M pairs lanes (u7 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f1 pairs y) (f1 pairs y)&&Nat.beq (f3 pairs y) (f3 pairs y) &&
   Nat.beq (Nat.xor (f1 pairs y) (f3 pairs y)) (Nat.xor (f1 pairs y) (f3 pairs y)) &&
   Nat.beq (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f3 pairs y)))
    (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f3 pairs y))) &&
   Nat.beq (i1 y lanes) (i1 y lanes)&&Nat.beq (i2 y lanes) (i2 y lanes) &&
   Nat.beq (Nat.lor (i1 y lanes) (i2 y lanes))
    (Nat.lor (i1 y lanes) (i2 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem G1 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ U M target lanes A) :
  ∃ x ∈ A,w=u7 (j8 M target (List.range d6)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [U,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(F7 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem z6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  l5 M target ngoal m60 guard binit K lanes (U M target lanes A) A=true:=by
 rw [Cv,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [G4];exact Cx _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=G1 hw
   exact El (by rw [e7,e7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((U M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [G4]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (F7 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=G1 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ey ha hl
theorem a3 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a2 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a3 (a3 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a2 (a3 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a3 (a2 h)
theorem c1 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a2 (a2 h)
def x8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def X (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e5 xs M) M' &&
 Nat.beq (e5 xs (Nat.land e3 M)) (Nat.land e3 M') &&
 let L1:=(x8 M A).map (e5 xs)
 let w9:=x8 M' A'
 L1.all (fun x=>w9.contains x)&&w9.all (fun x=>L1.contains x)
theorem Ah {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ x8 M A<->x ∈ e8 M A:=by
 simp only [x8,e8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e7]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Ao {l inpw:List E}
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
def i0 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem An (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter i0).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Df {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (av:Finset ℕ) (hinv:∀ i,d8 d2 av (c4 E i))
  (g:Gate) (hg:B0 g) :
  ∃ z,(d8 d2 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ a9 d2 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d0 d2 a)) /\
   c4 (E.map (fun w=>f4 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Fk hN
 have hmk:∀ r,d6<=r->d2.testBit r=false:=fun r hr=>by rw [m7];simp;omega
 have hmk':∀ r,r < d6->d2.testBit r=true:=fun r hr=>by rw [m7];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c4 E i,Or.inl (hinv i),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j6,GateOp.eval],hi i r⟩
  . refine ⟨c4 E i,Or.inl (hinv i),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j6,GateOp.eval],hi i r⟩
  . refine ⟨d2^^^c4 E i,?_,l8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^c4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^c4 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j6,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c4 E i&&&c4 E j,?_,l8 hl hN _ _ ?_⟩
    . by_cases hz0:c4 E i&&&c4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c4 E i&&&c4 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,G7 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,G7 (hi i)];exact hinv i
            . by_cases he:c4 E i=c4 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j6,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c4 E i|||c4 E j,?_,l8 hl hN _ _ ?_⟩
    . by_cases hz0:c4 E i|||c4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c4 E i|||c4 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,H1 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,H1 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c4 E i=c4 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j6,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d2^^^c4 E i,?_,l8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^c4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^c4 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j6,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Eu (gs:List Gate) (hg:∀ g ∈ gs,B0 g)
  (ht0:e3≠0) (ht1:e3≠d2) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter i0).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d6 ->
   (∀ i,d8 d2 av (c4 E i))->∀ o,c4 (w2 gs E) o=e3 ->
   d9 (a9 d2) (d0 d2) e3 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Df hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f4 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f4,hl w0 hw0]
  have hN':(E.map (fun w=>f4 w g)).length=d6:=by simp [hN]
  have hnot_tail:(gs.filter i0).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter i0).length =
     (if i0 g then 1 else 0)+(gs.filter i0).length:=by
    cases h:i0 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d8 d2 av (c4 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [A9 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d8 d2 (insert z av) (c4 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [A9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter i0).length=1+(gs.filter i0).length:=by
     have hng:i0 g=true:=by simp [i0,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter i0).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d8 d2 (insert z av) (c4 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [A9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Aq (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d9 (a9 m) (d0 m) g nb k s ->
  d9 (a9 (e5 xs m)) (d0 (e5 xs m))
   (e5 xs g) nb k (s.image (e5 xs)):=by
 let f:=e5 xs
 have fi:Function.Injective f:=Cn xs
 have z0:f 0=0:=Bk xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cm xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cu xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Co xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def x3 (M:ℕ) (k:ℕ):Prop :=
 ¬ d9 (a9 M) (d0 M) (e3&&&M) true k (C1 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d9 (a9 M) (d0 M) (e3&&&M) true k (e8 M A)
theorem a5 {M k:ℕ} (h:H M G k):x3 M k:=h
theorem D5 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (x1 hb (Ew h))
theorem c9 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 D5 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a6 (am:ℕ) {M k:ℕ} (h:x3 M k):H M (B am) k :=
 D5 (F8 G am) h
def O (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g5 (a9 M) (d0 M) (e3&&&M) true 0 zs S
theorem q2 {M K:ℕ} {A:List ℕ} (h:O M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Bp hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem f6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:O M A' K req) (h2:O M A K (w::req)):O M A K req:=by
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
   simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem E8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j8 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F5 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (a9 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw =>
  G2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g5 (a9 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k9 hpor'
 have htr_u:=h7 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l3 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G5 hwf_l (by omega)
 have hsub_bi:=g6 lanes.length (j7 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i7 true (fun M'=>e8 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e8 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact v2 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r8 hpairs hwf_l htr_u
    rw [hl,q6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r8 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact r7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact y9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Ct (avM_fn:=fun M'=>e8 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - T l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (T l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !J M target ngoal m60 guard true K 0 (binit - T l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def v7:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::v7 ws (m/2) else v7 ws (m/2)
theorem A0 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a7 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a7 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem At {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a7 M req I:=by
 induction hsub with
 | slnil=>simp [a7]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a7,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a7 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a7]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a7 M req (U M target lanes A)).filter
   (fun l=>d5 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 have hchkA:=z6 (A:=A) hchk
 apply E8 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((U M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (U M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a7 M req (U M target lanes A):=At hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a7 M [] (U M target lanes A)).filter
   (V m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine q2 (e6 (req:=[]) hchk hL ?_)
 simpa [d5] using hRoots
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=U M target lanes A
       if V m60 guard binit K inpw then
        !J M target ngoal m60 guard true K 0 (Nat.sub binit (T inpw)) inpw
       else true)=true) :
  O M A K A:=by
 have hchkA:=z6 (A:=A) hchk
 apply E8 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((U M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ U M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ U M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=U M target lanes A:=Ao hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Eg (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e5 xs M=M')
  (hT:e5 xs (e3&&&M)=e3&&&M')
  (hA:(e8 M A).image (e5 xs)=e8 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Aq xs M (e3&&&M) true k (e8 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem Y (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:X xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold X at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Eg xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Ah]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cw {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g5 (a9 M) (d0 M) target true 0 zs (l.map E.tt).toFinset) :
  O M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j8 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F5 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (a9 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw=>G2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g5 (a9 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k9 hpor'
 have htr_u:=h7 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l3 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G5 hwf_l (by omega)
 have hsub_bi:=g6 lanes.length (j7 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i7 true (fun M'=>e8 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e8 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact v2 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r8 hpairs hwf_l htr_u
    rw [hl,q6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r8 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact r7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact y9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Aa:List (ℕ×ℕ):=[]
abbrev iW:List E:=U 715 200 Aa G
abbrev jC (k:ℕ) (s:N):Bool:=!J 715 200 515 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b6:List N:=((a7 715 [] iW).filter (V 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev w9:List (ℕ×ℕ):=[(104000,4)]
abbrev iX:List E:=U 104025 98376 w9 (B 4093)
abbrev jD (k:ℕ) (s:N):Bool:=!J 104025 98376 5649 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j3:List N:=((a7 104025 [] iX).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(44023414825,4)]
abbrev iY:List E:=U 44023417449 1073743976 Ab (B 4094)
abbrev jE (k:ℕ) (s:N):Bool:=!J 44023417449 1073743976 42949673473 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jI:List N:=((a7 44023417449 [] iY).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(436209306,7),(104025,7),(184595136,7),(184550091,7),(108186,7),(318846144,7)]
abbrev bU:List E:=U 453097179 419528904 V0 (B 4093)
abbrev dU (k:ℕ) (s:N):Bool:=!J 453097179 419528904 33568275 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev fU:List N:=((a7 453097179 [] bU).filter (V 0xffffffffffffffff 34905131040 37086701730 9)).map (fun l=>⟨true,0,Nat.sub 37086701730 (T l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(715,4)]
abbrev bV:List E:=U 184550091 150995144 V1 G
abbrev dV (k:ℕ) (s:N):Bool:=!J 184550091 150995144 33554947 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fV:List N:=((a7 184550091 [] bV).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(37449,4)]
abbrev bW:List E:=U 170601 165992 V2 G
abbrev dW (k:ℕ) (s:N):Bool:=!J 170601 165992 4609 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev fW:List N:=((a7 170601 [] bW).filter (V 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(318846144,6),(184595136,6),(419534400,5),(436209280,4),(108160,4)]
abbrev bX:List E:=U 453097152 419528896 V3 G
abbrev dX (k:ℕ) (s:N):Bool:=!J 453097152 419528896 33568256 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fX:List N:=((a7 453097152 [] bX).filter (V 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (T l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(104000,4)]
abbrev bY:List E:=U 104025 98376 V4 G
abbrev dY (k:ℕ) (s:N):Bool:=!J 104025 98376 5649 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fY:List N:=((a7 104025 [] bY).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(104025,6)]
abbrev bZ:List E:=U 237177 231528 V5 G
abbrev dZ (k:ℕ) (s:N):Bool:=!J 237177 231528 5649 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fZ:List N:=((a7 237177 [] bZ).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(108186,6),(104025,6),(79040,4),(715,4),(45760,4)]
abbrev cA:List E:=U 112347 98504 V6 G
abbrev eA (k:ℕ) (s:N):Bool:=!J 112347 98504 13843 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev gA:List N:=((a7 112347 [] cA).filter (V 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (T l),l⟩)
abbrev V7:List (ℕ×ℕ):=[]
abbrev cB:List E:=U 2665 2152 V7 G
abbrev eB (k:ℕ) (s:N):Bool:=!J 2665 2152 513 0xff 0 s.nb k s.ls s.pz s.ws
abbrev gB:List N:=((a7 2665 [] cB).filter (V 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(2665,4)]
abbrev cC:List E:=U 10750569 2152 V8 G
abbrev eC (k:ℕ) (s:N):Bool:=!J 10750569 2152 10748417 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gC:List N:=((a7 10750569 [] cC).filter (V 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(44023417449,6),(52613352561,5)]
abbrev cD:List E:=U 61203287673 1073743976 V9 G
abbrev eD (k:ℕ) (s:N):Bool:=!J 61203287673 1073743976 60129543697 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gD:List N:=((a7 61203287673 [] cD).filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(453097152,7),(419534425,7),(112347,7),(318846163,7),(184550091,6),(436209306,6),(104025,6),(108186,6),(184595136,6)]
abbrev cE:List E:=U 453097179 419528904 W0 G
abbrev eE (k:ℕ) (s:N):Bool:=!J 453097179 419528904 33568275 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev gE:List N:=((a7 453097179 [] cE).filter (V 0xffffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l=>⟨true,0,Nat.sub 9722056338184289 (T l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(2665,4)]
abbrev cF:List E:=U 687868521 687868008 W1 (B 4094)
abbrev eF (k:ℕ) (s:N):Bool:=!J 687868521 687868008 513 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev gF:List N:=((a7 687868521 [] cF).filter (V 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(2665,4)]
abbrev cG:List E:=U 170601 165992 W2 (B 4093)
abbrev eG (k:ℕ) (s:N):Bool:=!J 170601 165992 4609 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev gG:List N:=((a7 170601 [] cG).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(184550091,7),(687868521,6),(704645802,6)]
abbrev cH:List E:=U 721423083 687868136 W3 (B 4093)
abbrev eH (k:ℕ) (s:N):Bool:=!J 721423083 687868136 33554947 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev gH:List N:=((a7 721423083 [] cH).filter (V 0xffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (T l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(37077649536,4)]
abbrev cI:List E:=U 38168168640 3774875840 W4 (B 3759)
abbrev eI (k:ℕ) (s:N):Bool:=!J 38168168640 3774875840 34393292800 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev gI:List N:=((a7 38168168640 [] cI).filter (V 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(184550080,4)]
abbrev cJ:List E:=U 11995710144 3372220608 W5 (B 3759)
abbrev eJ (k:ℕ) (s:N):Bool:=!J 11995710144 3372220608 8623489536 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev gJ:List N:=((a7 11995710144 [] cJ).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(38168168640,6),(11995710144,6)]
abbrev cK:List E:=U 46892321472 3909093568 W6 (B 3759)
abbrev eK (k:ℕ) (s:N):Bool:=!J 46892321472 3909093568 42983227904 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gK:List N:=((a7 46892321472 [] cK).filter (V 0xffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(184550080,4)]
abbrev cL:List E:=U 184550091 150995144 W7 (B 3759)
abbrev eL (k:ℕ) (s:N):Bool:=!J 184550091 150995144 33554947 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gL:List N:=((a7 184550091 [] cL).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(184550091,6),(704645802,5)]
abbrev cM:List E:=U 721423083 687868136 W8 G
abbrev eM (k:ℕ) (s:N):Bool:=!J 721423083 687868136 33554947 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gM:List N:=((a7 721423083 [] cM).filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(170560,4)]
abbrev cN:List E:=U 44023585344 1073907776 W9 (B 3771)
abbrev eN (k:ℕ) (s:N):Bool:=!J 44023585344 1073907776 42949677568 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gN:List N:=((a7 44023585344 [] cN).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Q2:List (ℕ×ℕ):=[(44711283305,8),(46892321472,8),(38168166435,7),(11995709451,7),(184550091,7)]
abbrev Lo:List E:=U 46892321515 3909093608 Q2 (B 3759)
abbrev Oq (k:ℕ) (s:N):Bool:=!J 46892321515 3909093608 42983227907 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Rm:List N:=((a7 46892321515 [] Lo).filter (fun l=>d5 46892321515 [] l&&V 0xfffffffffffffff 545392672 579479649 9 l)).map (fun l=>⟨true,0,Nat.sub 579479649 (T l),l⟩)
abbrev Q3:List (ℕ×ℕ):=[(44023417449,7),(184550091,7),(38168168675,7),(46892321472,7),(687868521,6)]
abbrev Lp:List E:=U 46892321515 3909093608 Q3 (B 3773)
abbrev Os (k:ℕ) (s:N):Bool:=!J 46892321515 3909093608 42983227907 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Rn:List N:=((a7 46892321515 [1056964608] Lp).filter (fun l=>d5 46892321515 [1056964608] l&&V 0xfffffffffffffff 545392672 596256930 9 l)).map (fun l=>⟨true,0,Nat.sub 596256930 (T l),l⟩)
abbrev Q4:List (ℕ×ℕ):=[(44023417449,8)]
abbrev Lq:List E:=U 46892321515 3909093608 Q4 (B 3774)
abbrev Ot (k:ℕ) (s:N):Bool:=!J 46892321515 3909093608 42983227907 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ro:List N:=((a7 46892321515 [4032,1056964608] Lq).filter (fun l=>d5 46892321515 [4032,1056964608] l&&V 0xfffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Q5:List (ℕ×ℕ):=[(44023417449,7),(46892321472,7),(38168166435,6),(11995709451,6),(44711283305,8),(44711280681,6),(38168168675,7),(11995710155,7),(687868521,6),(184550091,6)]
abbrev Lr:List E:=U 46892321515 3909093608 Q5 (B 3775)
abbrev Ou (k:ℕ) (s:N):Bool:=!J 46892321515 3909093608 42983227907 0xfffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Rp:List N:=((a7 46892321515 [63,4032,1056964608] Lr).filter (fun l=>d5 46892321515 [63,4032,1056964608] l&&V 0xfffffffffffffff 585610922974906400 640507480204261538 9 l)).map (fun l=>⟨true,0,Nat.sub 640507480204261538 (T l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(45097159338,7),(44023417449,7),(715,4),(37580963875,4),(11811160075,4)]
abbrev cO:List E:=U 46170901227 3221227752 X0 (B 4094)
abbrev eO (k:ℕ) (s:N):Bool:=!J 46170901227 3221227752 42949673475 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev gO:List N:=((a7 46170901227 [] cO).filter (V 0x7ffffffff 545392672 596523040 7)).map (fun l=>⟨true,0,Nat.sub 596523040 (T l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(38168168675,7),(46892321472,7),(721423083,7),(44711283305,7),(11995710155,7),(46170901227,7),(45097159338,6),(38168166435,6),(11995709451,6),(45801802368,6),(44023417449,6),(184550091,6)]
abbrev cP:List E:=U 46892321515 3909093608 X1 G
abbrev eP (k:ℕ) (s:N):Bool:=!J 46892321515 3909093608 42983227907 0xfffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev gP:List N:=((a7 46892321515 [] cP).filter (V 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l=>⟨true,0,Nat.sub 2548578736785701869665 (T l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(715,4)]
abbrev cQ:List E:=U 2795 2280 X2 G
abbrev eQ (k:ℕ) (s:N):Bool:=!J 2795 2280 515 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev gQ:List N:=((a7 2795 [] cQ).filter (V 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(104000,4),(45760,4)]
abbrev cR:List E:=U 112320 98496 X3 G
abbrev eR (k:ℕ) (s:N):Bool:=!J 112320 98496 13824 0xffff 2080 s.nb k s.ls s.pz s.ws
abbrev gR:List N:=((a7 112320 [] cR).filter (V 0xffff 2080 2080 4)).map (fun l=>⟨true,0,Nat.sub 2080 (T l),l⟩)
abbrev Q6:List (ℕ×ℕ):=[(46892497600,10)]
abbrev Ls:List E:=U 64340868800 4177758400 Q6 (B 4079)
abbrev Ov (k:ℕ) (s:N):Bool:=!J 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rq:List N:=((a7 64340868800 [] Ls).filter (fun l=>d5 64340868800 [] l&&V 0xffffffffffffffffffffffff 32 31 9 l)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(29444124672,8),(38168309760,7)]
abbrev Lt:List E:=U 64340868800 4177758400 Q7 (B 4063)
abbrev Ow (k:ℕ) (s:N):Bool:=!J 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Rr:List N:=((a7 64340868800 [1056964608] Lt).filter (fun l=>d5 64340868800 [1056964608] l&&V 0xffffffffffffffffffffffff 2080 2209 9 l)).map (fun l=>⟨true,0,Nat.sub 2209 (T l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(46892497600,9),(55616683200,9),(453097152,7),(29444124672,7),(55616474304,7),(237120,5),(241280,5),(112320,5),(44711451200,7)]
abbrev Lu:List E:=U 64340868800 4177758400 Q8 G
abbrev Ox (k:ℕ) (s:N):Bool:=!J 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Rs:List N:=((a7 64340868800 [67645734912,1056964608] Lu).filter (fun l=>d5 64340868800 [67645734912,1056964608] l&&V 0xffffffffffffffffffffffff 9150170671482912 9730992017909792 9 l)).map (fun l=>⟨true,0,Nat.sub 9730992017909792 (T l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(318768339,5)]
abbrev cS:List E:=U 855641331 822085856 X4 G
abbrev eS (k:ℕ) (s:N):Bool:=!J 855641331 822085856 33555475 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gS:List N:=((a7 855641331 [] cS).filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(855850176,7),(318846163,7),(855641331,6)]
abbrev cT:List E:=U 855850227 822282464 X5 G
abbrev eT (k:ℕ) (s:N):Bool:=!J 855850227 822282464 33567763 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev gT:List N:=((a7 855850227 [] cT).filter (V 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨true,0,Nat.sub 137248 (T l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(419534425,7),(237177,7)]
abbrev Uv:List E:=U 956538489 956532840 R3 G
abbrev Wp (k:ℕ) (s:N):Bool:=!J 956538489 956532840 5649 0x7fffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yj:List N:=((a7 956538489 [] Uv).filter (V 0x7fffffffffffff 2080 2080 7)).map (fun l=>⟨true,0,Nat.sub 2080 (T l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(453097179,9),(855850227,8),(956538489,8),(721599168,7),(973082298,7),(855850176,7),(241338,7),(721423083,7),(855641331,6)]
abbrev Uw:List E:=U 990101243 956532968 R4 G
abbrev Wq (k:ℕ) (s:N):Bool:=!J 990101243 956532968 33568275 0xffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Yk:List N:=((a7 990101243 [] Uw).filter (V 0xffffffffffffffffffffffff 9150170671482912 10003531315157088 9)).map (fun l=>⟨true,0,Nat.sub 10003531315157088 (T l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(61203521145,9),(62277267130,9),(54761041971,7),(46171077312,7),(46170901227,7),(112347,7),(54761045184,7),(28991139867,7)]
abbrev Ux:List E:=U 63351013115 3221457128 R5 G
abbrev Wr (k:ℕ) (s:N):Bool:=!J 63351013115 3221457128 60129555987 0xfffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Yl:List N:=((a7 63351013115 [] Ux).filter (V 0xfffffffffffffffffffffffff 142971416741920 151907130288160 9)).map (fun l=>⟨true,0,Nat.sub 151907130288160 (T l),l⟩)
abbrev H7:List (ℕ×ℕ):=[(61203521145,10),(453097179,9),(29444124699,9),(44711283305,8),(53435636800,8)]
abbrev Gf:List E:=U 64340868859 4177758440 H7 (B 4031)
abbrev Gt (k:ℕ) (s:N):Bool:=!J 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hy:List N:=((a7 64340868859 [] Gf).filter (fun l=>d5 64340868859 [] l&&V 0x3ffffffffffffffffffffffffffffffffffffff 545392672 596519073 11 l)).map (fun l=>⟨true,0,Nat.sub 596519073 (T l),l⟩)
abbrev H8:List (ℕ×ℕ):=[(46892497643,10),(45097331328,7),(184595136,7),(11995754496,7),(44023585344,7)]
abbrev Gg:List E:=U 64340868859 4177758440 H8 (B 3579)
abbrev Gu (k:ℕ) (s:N):Bool:=!J 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hz:List N:=((a7 64340868859 [1090785345] Gg).filter (fun l=>d5 64340868859 [1090785345] l&&V 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613566753 11 l)).map (fun l=>⟨true,0,Nat.sub 613566753 (T l),l⟩)
abbrev H9:List (ℕ×ℕ):=[(63250108090,9),(62277267130,9),(62159822457,10),(11995709451,7),(184550091,7),(11995755200,8)]
abbrev Gh:List E:=U 64340868859 4177758440 H9 (B 3583)
abbrev Gv (k:ℕ) (s:N):Bool:=!J 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Ia:List N:=((a7 64340868859 [258048,1090785345] Gh).filter (fun l=>d5 64340868859 [258048,1090785345] l&&V 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 38194518178 11 l)).map (fun l=>⟨true,0,Nat.sub 38194518178 (T l),l⟩)
abbrev I1:List (ℕ×ℕ):=[(46892497600,10),(63250108090,9),(990101243,10),(61203521145,9),(38168166435,7)]
abbrev Gi:List E:=U 64340868859 4177758440 I1 (B 2047)
abbrev Gw (k:ℕ) (s:N):Bool:=!J 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ib:List N:=((a7 64340868859 [8726282760,1090785345] Gi).filter (fun l=>d5 64340868859 [8726282760,1090785345] l&&V 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613030049 11 l)).map (fun l=>⟨true,0,Nat.sub 613030049 (T l),l⟩)
abbrev I3:List (ℕ×ℕ):=[(29444126427,10),(55616679987,9),(63250108090,9),(453097179,9),(55616683200,9),(62277267130,9),(62159822457,10),(29444124699,9),(63351013115,10),(46892497600,9),(46892321515,9),(61203521145,9)]
abbrev H4:List E:=U 64340868859 4177758440 I3 G
abbrev q7 (k:ℕ) (s:N):Bool:=!J 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev J8:List N:=((a7 64340868859 [34905131040,8726282760,1090785345] H4).filter (fun l=>d5 64340868859 [34905131040,8726282760,1090785345] l&&V 0x3ffffffffffffffffffffffffffffffffffffff 2398662340505216616480 2548578455243096467617 11 l)).map (fun l=>⟨true,0,Nat.sub 2548578455243096467617 (T l),l⟩)
abbrev q8:List N:=[958,766,1022,957,765,1021,955,763,1019,951,759,1015,943,751,1007,959,767,1023].map (fun m=>let l:=v7 H4 m;⟨true,0,Nat.sub 2548578455243096467617 (T l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(2665,4)]
abbrev Uy:List E:=U 44034165353 1073743976 R6 (B 4023)
abbrev Ws (k:ℕ) (s:N):Bool:=!J 44034165353 1073743976 42960421377 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ym:List N:=((a7 44034165353 [] Uy).filter (V 0x7ffffffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(184550080,4)]
abbrev Uz:List E:=U 187433664 150995136 R7 (B 3767)
abbrev Wt (k:ℕ) (s:N):Bool:=!J 187433664 150995136 36438528 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yn:List N:=((a7 187433664 [] Uz).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(187433664,6)]
abbrev Va:List E:=U 187433675 150995144 R8 (B 3767)
abbrev Wu (k:ℕ) (s:N):Bool:=!J 187433675 150995144 36438531 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yo:List N:=((a7 187433675 [] Va).filter (V 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(187433664,6),(38177341440,6)]
abbrev Vb:List E:=U 46903593664 3909093568 R9 (B 3767)
abbrev Wv (k:ℕ) (s:N):Bool:=!J 46903593664 3909093568 42994500096 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yp:List N:=((a7 46903593664 [] Vb).filter (V 0xffffffffffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (T l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(721423083,7),(187433675,7),(715655808,5),(10750569,5)]
abbrev Vc:List E:=U 732695275 687868136 S0 G
abbrev Ww (k:ℕ) (s:N):Bool:=!J 732695275 687868136 44827139 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yq:List N:=((a7 732695275 [] Vc).filter (V 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨true,0,Nat.sub 9054240 (T l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(453097152,7),(187478720,7),(323826880,7)]
abbrev Vd:List E:=U 460175040 419528896 S1 G
abbrev Wx (k:ℕ) (s:N):Bool:=!J 460175040 419528896 40646144 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yr:List N:=((a7 460175040 [] Vd).filter (V 0x7fffffffffffffff 133152 133152 7)).map (fun l=>⟨true,0,Nat.sub 133152 (T l),l⟩)
abbrev I4:List (ℕ×ℕ):=[(45108169386,8),(45812812416,8),(11998593035,7),(187433675,7),(38177341475,7)]
abbrev Gj:List E:=U 46903593707 3909093608 I4 (B 3959)
abbrev Gx (k:ℕ) (s:N):Bool:=!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ic:List N:=((a7 46903593707 [] Gj).filter (fun l=>d5 46903593707 [] l&&V 0xfffffffffffffffffffffffff 545392672 596523170 10 l)).map (fun l=>⟨true,0,Nat.sub 596523170 (T l),l⟩)
abbrev I6:List (ℕ×ℕ):=[(44034165353,8),(732695275,9),(38177341475,8),(45812812416,8)]
abbrev Gk:List E:=U 46903593707 3909093608 I6 (B 2039)
abbrev Gy (k:ℕ) (s:N):Bool:=!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Id:List N:=((a7 46903593707 [2181570690] Gk).filter (fun l=>d5 46903593707 [2181570690] l&&V 0xfffffffffffffffffffffffff 8521760 9054306 10 l)).map (fun l=>⟨true,0,Nat.sub 9054306 (T l),l⟩)
abbrev I7:List (ℕ×ℕ):=[(187433675,8),(44034165353,8),(46903593664,9),(38177341475,8)]
abbrev Gl:List E:=U 46903593707 3909093608 I7 (B 4023)
abbrev Gz (k:ℕ) (s:N):Bool:=!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ie:List N:=((a7 46903593707 [34905131040,2181570690] Gl).filter (fun l=>d5 46903593707 [34905131040,2181570690] l&&V 0xfffffffffffffffffffffffff 8521760 9050274 10 l)).map (fun l=>⟨true,0,Nat.sub 9050274 (T l),l⟩)
abbrev I8:List (ℕ×ℕ):=[(45812812416,7),(11998593035,7),(45108169386,7),(187433675,7),(44034165353,7),(732695275,8),(46903593664,8),(46903590955,8),(38177341475,7)]
abbrev H5:List E:=U 46903593707 3909093608 I8 (B 4087)
abbrev c3 (k:ℕ) (s:N):Bool:=!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev J9:List N:=((a7 46903593707 [1090785345,34905131040,2181570690] H5).filter (fun l=>d5 46903593707 [1090785345,34905131040,2181570690] l&&V 0xfffffffffffffffffffffffff 9150170671482912 10003531332204771 10 l)).map (fun l=>⟨true,0,Nat.sub 10003531332204771 (T l),l⟩)
abbrev j9:List N:=[191,255].map (fun m=>let l:=v7 H5 m;⟨true,0,Nat.sub 10003531332204771 (T l),l⟩)
abbrev x6:List N:=(j9.take 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 9)
abbrev b4:List N:=(j9.drop 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 9)
abbrev g3:List N:=((b4.drop 9).take 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 8)
abbrev j4:List N:=((b4.drop 11).take 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 8)
abbrev g4:List N:=((b4.drop 12).take 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 8)
abbrev g2:List N:=((b4.drop 38).take 1).flatMap (f9 46903593707 0xfffffffffffffffffffffffff 9150170671482912 8)
abbrev S2:List (ℕ×ℕ):=[]
abbrev Ve:List E:=U 170601 165992 S2 (B 1727)
abbrev Wy (k:ℕ) (s:N):Bool:=!J 170601 165992 4609 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev Ys:List N:=((a7 170601 [] Ve).filter (V 0x3ffff 0 0 8)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(104000,4)]
abbrev Vf:List E:=U 104025 98376 S3 (B 3773)
abbrev Wz (k:ℕ) (s:N):Bool:=!J 104025 98376 5649 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yt:List N:=((a7 104025 [] Vf).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(203840,4)]
abbrev Vg:List E:=U 203889 198752 S4 (B 4093)
abbrev Xa (k:ℕ) (s:N):Bool:=!J 203889 198752 5137 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yu:List N:=((a7 203889 [] Vg).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(2665,4)]
abbrev Vh:List E:=U 10750569 2152 S5 (B 4094)
abbrev Xb (k:ℕ) (s:N):Bool:=!J 10750569 2152 10748417 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yv:List N:=((a7 10750569 [] Vh).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(52613553216,7),(203889,6),(52613352561,6)]
abbrev Vi:List E:=U 52613553265 1073940576 S6 (B 3773)
abbrev Xc (k:ℕ) (s:N):Bool:=!J 52613553265 1073940576 51539612689 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yw:List N:=((a7 52613553265 [] Vi).filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (T l),l⟩)
abbrev I9:List (ℕ×ℕ):=[(170601,9)]
abbrev Gm:List E:=U 61203521145 1073973352 I9 (B 1727)
abbrev Ha (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev If:List N:=((a7 61203521145 [] Gm).filter (fun l=>d5 61203521145 [] l&&V 0xffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev J0:List (ℕ×ℕ):=[(26843648025,8),(52613550129,8),(44023585344,7),(44023417449,7)]
abbrev Gn:List E:=U 61203521145 1073973352 J0 (B 3743)
abbrev Hb (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ig:List N:=((a7 61203521145 [34905131040] Gn).filter (fun l=>d5 61203521145 [34905131040] l&&V 0xffffffffffffffff 8521760 9320610 10 l)).map (fun l=>⟨true,0,Nat.sub 9320610 (T l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(104025,7),(44023585344,8),(26843648025,7),(52613553216,8)]
abbrev Go:List E:=U 61203521145 1073973352 J1 (B 3771)
abbrev Hc (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ih:List N:=((a7 61203521145 [67645734912,34905131040] Go).filter (fun l=>d5 61203521145 [67645734912,34905131040] l&&V 0xffffffffffffffff 8521760 9058467 10 l)).map (fun l=>⟨true,0,Nat.sub 9058467 (T l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(104025,8),(52613553265,9),(44023417449,7),(44023585344,7)]
abbrev Gp:List E:=U 61203521145 1073973352 J2 (B 3773)
abbrev Hd (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ii:List N:=((a7 61203521145 [258048,67645734912,34905131040] Gp).filter (fun l=>d5 61203521145 [258048,67645734912,34905131040] l&&V 0xffffffffffffffff 8521760 9320546 10 l)).map (fun l=>⟨true,0,Nat.sub 9320546 (T l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(26843648025,7),(104025,7),(44023417449,8),(52613550129,7)]
abbrev Gq:List E:=U 61203521145 1073973352 J3 (B 3774)
abbrev He (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ij:List N:=((a7 61203521145 [4032,258048,67645734912,34905131040] Gq).filter (fun l=>d5 61203521145 [4032,258048,67645734912,34905131040] l&&V 0xffffffffffffffff 8521760 9316579 10 l)).map (fun l=>⟨true,0,Nat.sub 9316579 (T l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(26843648025,7),(104025,7),(52613553216,7),(44023585344,7),(44023417449,7),(52613550129,7)]
abbrev H6:List E:=U 61203521145 1073973352 J4 (B 3775)
abbrev o4 (k:ℕ) (s:N):Bool:=!J 61203521145 1073973352 60129547793 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev K0:List N:=((a7 61203521145 [63,4032,258048,67645734912,34905131040] H6).filter (fun l=>d5 61203521145 [63,4032,258048,67645734912,34905131040] l&&V 0xffffffffffffffff 34905131040 38177487075 10 l)).map (fun l=>⟨true,0,Nat.sub 38177487075 (T l),l⟩)
abbrev w1:List N:=[127].map (fun m=>let l:=v7 H6 m;⟨true,0,Nat.sub 38177487075 (T l),l⟩)
abbrev t6:List N:=w1.flatMap (f9 61203521145 0xffffffffffffffff 34905131040 9)
abbrev S7:List (ℕ×ℕ):=[(53435433009,6)]
abbrev Vj:List E:=U 53435436145 1895827552 S7 (B 3759)
abbrev Xd (k:ℕ) (s:N):Bool:=!J 53435436145 1895827552 51539608593 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yx:List N:=((a7 53435436145 [] Vj).filter (V 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(318768320,4)]
abbrev Vk:List E:=U 318768339 285212864 S8 (B 3759)
abbrev Xe (k:ℕ) (s:N):Bool:=!J 318768339 285212864 33555475 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yy:List N:=((a7 318768339 [] Vk).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(55616474304,8),(53435436145,8),(38168166435,7),(20719861779,6),(318768339,6),(20719862976,6)]
abbrev Vl:List E:=U 55616474355 4043311328 S9 (B 3759)
abbrev Xf (k:ℕ) (s:N):Bool:=!J 55616474355 4043311328 51573163027 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Yz:List N:=((a7 55616474355 [] Vl).filter (V 0x7fffffffffffffff 34905131040 38177482849 9)).map (fun l=>⟨true,0,Nat.sub 38177482849 (T l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(419432025,6),(419534400,6)]
abbrev Vm:List E:=U 419534425 419528776 T0 (B 3759)
abbrev Xg (k:ℕ) (s:N):Bool:=!J 419534425 419528776 5649 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Za:List N:=((a7 419534425 [] Vm).filter (V 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (T l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(419534425,9)]
abbrev Vn:List E:=U 426088025 419528776 T1 (B 3759)
abbrev Xh (k:ℕ) (s:N):Bool:=!J 426088025 419528776 6559249 0xffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zb:List N:=((a7 426088025 [] Vn).filter (V 0xffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(53435436145,8),(44711283305,8),(27262976025,6),(419432025,6)]
abbrev Vo:List E:=U 62159588985 2030045288 T2 (B 3759)
abbrev Xi (k:ℕ) (s:N):Bool:=!J 62159588985 2030045288 60129543697 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zc:List N:=((a7 62159588985 [] Vo).filter (V 0x7fffffffffffffff 8521760 9320545 9)).map (fun l=>⟨true,0,Nat.sub 9320545 (T l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(419534425,9)]
abbrev Vp:List E:=U 453097179 419528904 T3 (B 3759)
abbrev Xj (k:ℕ) (s:N):Bool:=!J 453097179 419528904 33568275 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zd:List N:=((a7 453097179 [] Vp).filter (V 0xffffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(104025,7)]
abbrev Vq:List E:=U 6657625 98376 T4 (B 3775)
abbrev Xk (k:ℕ) (s:N):Bool:=!J 6657625 98376 6559249 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ze:List N:=((a7 6657625 [] Vq).filter (V 0xffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(323826880,8),(187478720,8),(187433675,8),(6657625,7)]
abbrev Vr:List E:=U 460175067 419528904 T5 (B 3767)
abbrev Xl (k:ℕ) (s:N):Bool:=!J 460175067 419528904 40646163 0xffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Zf:List N:=((a7 460175067 [] Vr).filter (V 0xffffffffffffffffffffffff 8521760 9316514 10)).map (fun l=>⟨true,0,Nat.sub 9316514 (T l),l⟩)
abbrev K2:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Jk:List E:=U 68719476735 8539834856 K2 (B 2015)
abbrev K3:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Jl:List E:=U 68719476735 8539834856 K3 (B 2031)
abbrev K4:List (ℕ×ℕ):=[(50176125824,11)]
abbrev Jm:List E:=U 68719476735 8539834856 K4 (B 2039)
abbrev K5:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jn:List E:=U 68719476735 8539834856 K5 (B 2043)
abbrev K6:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Jo:List E:=U 68719476735 8539834856 K6 (B 2045)
abbrev K7:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jp:List E:=U 68719476735 8539834856 K7 (B 2046)
abbrev K8:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Jq:List E:=U 68719476735 8539834856 K8 (B 2047)
abbrev K9:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jr:List E:=U 68719476735 8539834856 K9 (B 3039)
abbrev L3:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Js:List E:=U 68719476735 8539834856 L3 (B 3055)
abbrev L4:List (ℕ×ℕ):=[(58902408576,11)]
abbrev Jt:List E:=U 68719476735 8539834856 L4 (B 3063)
abbrev L6:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Ju:List E:=U 68719476735 8539834856 L6 (B 3067)
abbrev L7:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jv:List E:=U 68719476735 8539834856 L7 (B 3069)
abbrev L8:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jw:List E:=U 68719476735 8539834856 L8 (B 3070)
abbrev L9:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Jx:List E:=U 68719476735 8539834856 L9 (B 3071)
abbrev M0:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jy:List E:=U 68719476735 8539834856 M0 (B 3551)
abbrev M1:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Jz:List E:=U 68719476735 8539834856 M1 (B 3567)
abbrev M2:List (ℕ×ℕ):=[(50176125824,11)]
abbrev Ka:List E:=U 68719476735 8539834856 M2 (B 3575)
abbrev M3:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Kb:List E:=U 68719476735 8539834856 M3 (B 3579)
abbrev M4:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Kc:List E:=U 68719476735 8539834856 M4 (B 3581)
abbrev M5:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kd:List E:=U 68719476735 8539834856 M5 (B 3582)
abbrev M6:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Ke:List E:=U 68719476735 8539834856 M6 (B 3583)
abbrev M7:List (ℕ×ℕ):=[(61203521145,11)]
abbrev Kf:List E:=U 68719476735 8539834856 M7 (B 3743)
abbrev M8:List (ℕ×ℕ):=[(58888031670,10),(50164067200,10),(27269632025,10),(62159588985,10),(503441310,10)]
abbrev Kg:List E:=U 68719476735 8539834856 M8 (B 3759)
abbrev M9:List (ℕ×ℕ):=[(61203521145,11),(50176125824,11),(55630052544,11),(50175937454,11),(460175067,11),(29451202587,11)]
abbrev Kh:List E:=U 68719476735 8539834856 M9 (B 3767)
abbrev N0:List (ℕ×ℕ):=[(61203521145,11)]
abbrev Ki:List E:=U 68719476735 8539834856 N0 (B 3771)
abbrev N1:List (ℕ×ℕ):=[(61203521145,11)]
abbrev Kj:List E:=U 68719476735 8539834856 N1 (B 3773)
abbrev N2:List (ℕ×ℕ):=[(64424759100,11)]
abbrev Kk:List E:=U 68719476735 8539834856 N2 (B 3774)
abbrev N3:List (ℕ×ℕ):=[(61203521145,11)]
abbrev Kl:List E:=U 68719476735 8539834856 N3 (B 3775)
abbrev N4:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Km:List E:=U 68719476735 8539834856 N4 (B 3807)
abbrev N5:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kn:List E:=U 68719476735 8539834856 N5 (B 3823)
abbrev N6:List (ℕ×ℕ):=[(50176125824,11)]
abbrev Ko:List E:=U 68719476735 8539834856 N6 (B 3831)
abbrev N7:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kp:List E:=U 68719476735 8539834856 N7 (B 3835)
abbrev N8:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kq:List E:=U 68719476735 8539834856 N8 (B 3837)
abbrev N9:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kr:List E:=U 68719476735 8539834856 N9 (B 3838)
abbrev O0:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Ks:List E:=U 68719476735 8539834856 O0 (B 3839)
abbrev O1:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Kt:List E:=U 68719476735 8539834856 O1 (B 3935)
abbrev O2:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Ku:List E:=U 68719476735 8539834856 O2 (B 3951)
abbrev O3:List (ℕ×ℕ):=[(50176125824,11)]
abbrev Kv:List E:=U 68719476735 8539834856 O3 (B 3959)
abbrev O4:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Kw:List E:=U 68719476735 8539834856 O4 (B 3963)
abbrev O5:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Kx:List E:=U 68719476735 8539834856 O5 (B 3965)
abbrev O6:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Ky:List E:=U 68719476735 8539834856 O6 (B 3966)
abbrev O7:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Kz:List E:=U 68719476735 8539834856 O7 (B 3967)
abbrev O8:List (ℕ×ℕ):=[(64340868859,12)]
abbrev La:List E:=U 68719476735 8539834856 O8 (B 3999)
abbrev O9:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Lb:List E:=U 68719476735 8539834856 O9 (B 4015)
abbrev P0:List (ℕ×ℕ):=[(46903769792,11)]
abbrev Lc:List E:=U 68719476735 8539834856 P0 (B 4023)
abbrev P1:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Ld:List E:=U 68719476735 8539834856 P1 (B 4027)
abbrev P2:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Le:List E:=U 68719476735 8539834856 P2 (B 4029)
abbrev P3:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Lf:List E:=U 68719476735 8539834856 P3 (B 4030)
abbrev P4:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Lg:List E:=U 68719476735 8539834856 P4 (B 4031)
abbrev P5:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Lh:List E:=U 68719476735 8539834856 P5 (B 4063)
abbrev P6:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Li:List E:=U 68719476735 8539834856 P6 (B 4079)
abbrev P7:List (ℕ×ℕ):=[(50176125824,11)]
abbrev Lj:List E:=U 68719476735 8539834856 P7 (B 4087)
abbrev P8:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Lk:List E:=U 68719476735 8539834856 P8 (B 4091)
abbrev P9:List (ℕ×ℕ):=[(64340868859,12)]
abbrev Ll:List E:=U 68719476735 8539834856 P9 (B 4093)
abbrev Q0:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Lm:List E:=U 68719476735 8539834856 Q0 (B 4094)
abbrev Q1:List (ℕ×ℕ):=[(67612438462,12)]
abbrev Ln:List E:=U 68719476735 8539834856 Q1 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:Z 715 200 515 0x1ff 0 0 3 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:Z 104025 98376 5649 0xfffff 32 34 6 w9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:Z 44023417449 1073743976 42949673473 0xfffff 32 34 6 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:Z 453097179 419528904 33568275 0xffffffffffffffff 34905131040 37086701730 9 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:Z 184550091 150995144 33554947 0xfffff 32 33 5 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:Z 170601 165992 4609 0x3ffff 32 32 4 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:Z 453097152 419528896 33568256 0x7ffffffff 545392672 579475488 6 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:Z 104025 98376 5649 0xfffff 32 33 5 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:Z 237177 231528 5649 0x7ffffffff 32 32 6 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:Z 112347 98504 13843 0x7ffffffff 545392672 579479584 6 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:Z 2665 2152 513 0xff 0 0 3 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:Z 10750569 2152 10748417 0xfffff 32 32 4 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:Z 61203287673 1073743976 60129543697 0x7ffffffff 2080 2144 6 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:Z 453097179 419528904 33568275 0xffffffffffffffff 9150170671482912 9722056338184289 8 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:Z 687868521 687868008 513 0x3fff 32 33 5 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:Z 170601 165992 4609 0x3ffff 32 33 5 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:Z 721423083 687868136 33554947 0xffffffff 133152 137312 7 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:Z 38168168640 3774875840 34393292800 0x3fff 32 33 5 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:Z 11995710144 3372220608 8623489536 0x3ffff 32 33 5 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:Z 46892321472 3909093568 42983227904 0xffffffff 2080 2145 7 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:Z 184550091 150995144 33554947 0xfffff 32 34 6 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:Z 721423083 687868136 33554947 0xffffffff 2080 2144 6 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:Z 44023585344 1073907776 42949677568 0xfffff 32 35 7 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Z 46892321515 3909093608 42983227907 0xfffffffffffffff 545392672 579479649 9 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Z 46892321515 3909093608 42983227907 0xfffffffffffffff 545392672 596256930 9 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Z 46892321515 3909093608 42983227907 0xfffffffffffffff 32 33 9 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Z 46892321515 3909093608 42983227907 0xfffffffffffffff 585610922974906400 640507480204261538 9 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dO:Z 46170901227 3221227752 42949673475 0x7ffffffff 545392672 596523040 7 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:Z 46892321515 3909093608 42983227907 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:Z 2795 2280 515 0x7fff 32 32 4 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:Z 112320 98496 13824 0xffff 2080 2080 4 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Z 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 32 31 9 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Z 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 2080 2209 9 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Z 64340868800 4177758400 60163110400 0xffffffffffffffffffffffff 9150170671482912 9730992017909792 9 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:Z 855641331 822085856 33555475 0x7ffffffff 32 32 5 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:Z 855850227 822282464 33567763 0x7fffffffffffffff 133152 137248 7 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:Z 956538489 956532840 5649 0x7fffffffffffff 2080 2080 7 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:Z 990101243 956532968 33568275 0xffffffffffffffffffffffff 9150170671482912 10003531315157088 9 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:Z 63351013115 3221457128 60129555987 0xfffffffffffffffffffffffff 142971416741920 151907130288160 9 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Z 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 596519073 11 H7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:Z 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613566753 11 H8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:Z 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 38194518178 11 H9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Z 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613030049 11 I1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Z 64340868859 4177758440 60163110419 0x3ffffffffffffffffffffffffffffffffffffff 2398662340505216616480 2548578455243096467617 11 I3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:Z 44034165353 1073743976 42960421377 0x7ffffffff 32 35 7 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:Z 187433664 150995136 36438528 0xfffff 32 33 5 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:Z 187433675 150995144 36438531 0x7ffffffff 32 33 7 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:Z 46903593664 3909093568 42994500096 0xffffffffffffffff 2080 2210 8 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:Z 732695275 687868136 44827139 0xffffffffffffffff 8521760 9054240 7 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:Z 460175040 419528896 40646144 0x7fffffffffffffff 133152 133152 7 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Z 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 545392672 596523170 10 I4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Z 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 8521760 9054306 10 I6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:Z 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 8521760 9050274 10 I7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:Z 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 10003531332204771 10 I8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:Z 170601 165992 4609 0x3ffff 0 0 8 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:Z 104025 98376 5649 0xfffff 32 35 7 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:Z 203889 198752 5137 0xfffff 32 33 5 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:Z 10750569 2152 10748417 0xfffff 32 33 5 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:Z 52613553265 1073940576 51539612689 0xfffffffff 133152 141473 8 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 32 33 10 I9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 9320610 10 J0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 9058467 10 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 9320546 10 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 8521760 9316579 10 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:Z 61203521145 1073973352 60129547793 0xffffffffffffffff 34905131040 38177487075 10 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:Z 53435436145 1895827552 51539608593 0x7ffffffff 32 33 7 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:Z 318768339 285212864 33555475 0xfffff 32 33 5 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:Z 55616474355 4043311328 51573163027 0x7fffffffffffffff 34905131040 38177482849 9 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:Z 419534425 419528776 5649 0x7ffffffff 2080 2210 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:Z 426088025 419528776 6559249 0xffffffffffffff 32 32 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:Z 62159588985 2030045288 60129543697 0x7fffffffffffffff 8521760 9320545 9 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:Z 453097179 419528904 33568275 0xffffffffffffffff 32 32 9 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:Z 6657625 98376 6559249 0xffffffff 32 31 6 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:Z 460175067 419528904 40646163 0xffffffffffffffffffffffff 8521760 9316514 10 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 37086701730 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((X [(9,1),(9,0),(7,16),(6,3),(3,15),(1,12),(0,10)] 104000 715 G G&&X [(16,28),(15,27),(12,25),(6,7),(0,1)] 436209306 104025 (B 4093) (B 4093))&&(X [(1,0),(0,35),(1,33),(3,30),(1,7),(3,6),(1,5),(0,9)] 44023414825 715 G G&&X [(27,25),(27,6),(25,9),(24,11),(11,30),(6,33),(9,35),(11,15),(9,0),(0,3),(6,5),(5,13),(3,12),(0,7)] 184595136 44023417449 (B 4093) (B 4094)))&&((X [(27,25),(27,6),(25,9),(24,11),(11,7),(9,0),(7,3),(6,5),(5,1),(3,30),(1,33),(0,35)] 184550091 44023417449 (B 4093) (B 4094)&&X [(12,13),(6,7),(0,1)] 108186 104025 (B 4093) (B 4093))&&(X [(28,6),(25,9),(24,11),(11,30),(9,33),(6,35),(11,16),(9,13),(0,3),(6,5),(5,12),(3,10),(0,7)] 318846144 44023417449 (B 4093) (B 4094)&&X [(25,1),(25,13),(1,35),(13,34),(25,33),(7,30),(13,27),(13,17),(7,24),(9,12),(7,11),(1,28),(3,16),(1,5),(0,10)] 61203521145 453097179 (B 4031) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((X [(27,28),(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] 318846144 184550091 G G&&X [(3,15),(1,13),(0,12)] 184595136 184550091 G G)&&(X [(7,15),(3,6),(1,12)] 37449 715 G G&&X [(5,11),(17,28),(15,3),(11,27),(9,12),(9,0),(5,24),(3,16),(0,10)] 419534400 170601 G G))&&((X [(7,6),(9,1),(9,0),(7,3),(6,28),(3,27),(1,25),(0,10)] 436209280 715 G G&&X [(7,6),(9,1),(9,0),(7,3),(6,16),(3,15),(1,13),(0,10)] 108160 715 G G)&&(X [(5,17),(5,11),(17,28),(11,27),(9,12),(5,24),(3,16),(0,10)] 419534425 237177 G G&&X [(12,13),(6,7),(0,1)] 108186 104025 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((X [(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] 79040 715 G G&&X [(3,15),(1,13),(0,12)] 45760 715 G G)&&(X [(0,1),(1,35),(0,33),(3,30),(3,24),(0,25),(3,11),(1,27),(1,6),(3,7),(1,5),(0,9)] 44023417449 184550091 G G&&X [(9,35),(21,34),(3,30),(9,23),(9,10),(5,6),(3,18),(3,4)] 52613352561 10750569 G G))&&((X [(28,25),(28,16),(28,5),(25,35),(24,11),(16,3),(11,33),(11,13),(9,12),(5,30),(5,7),(3,1),(1,34),(0,10)] 318846163 61203287673 G G&&X [(16,28),(15,27),(12,25),(6,7),(0,1)] 436209306 104025 G G)&&(X [(10,34),(9,33),(7,31),(6,30)] 29444124699 453097179 G G&&X [(24,27),(5,11),(3,6),(0,9)] 687868521 687868521 (B 4093) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((X [(17,29),(15,27),(12,25),(6,7),(0,1)] 704645802 170601 (B 4093) (B 4093)&&X [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] 44711283305 721423083 (B 4031) (B 4093))&&(X [(25,1),(1,7),(7,5),(5,35),(25,34),(5,27),(1,9),(11,24),(9,30),(7,28),(5,17),(3,16),(1,12),(0,10)] 53435636800 721423083 (B 4031) (B 4093)&&X [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] 44711283305 721423083 (B 3775) (B 4093)))&&((X [(3,6),(3,0),(9,35),(0,5),(6,31),(5,29),(3,25),(0,7)] 37077649536 2665 G G&&X [(6,9),(9,11),(11,27),(9,0),(0,3),(6,5),(5,25),(3,24),(0,7)] 184550080 2665 G G)&&(X [(9,7),(7,6),(6,27),(27,35),(9,31),(7,30),(6,29),(3,5)] 38168166435 184550091 (B 3759) (B 3759)&&X [(9,33),(7,31),(6,30)] 11995709451 184550091 (B 3759) (B 3759))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((X [(9,35),(5,6),(3,30)] 44023417449 44023417449 (B 3775) (B 4094)&&X [(17,29),(15,27),(12,25),(6,7),(0,1)] 704645802 170601 G G)&&(X [(9,3),(3,27),(27,35),(9,31),(6,29),(5,7),(3,30),(0,25)] 38168168675 721423083 G G&&X [(1,3),(0,5),(11,24),(9,25),(7,27),(6,29),(5,35),(3,33),(1,31),(0,30)] 46892321472 721423083 G G))&&((X [(11,5),(9,0),(6,3),(5,17),(3,15),(0,12)] 170560 2665 G G&&X [(5,17),(3,15),(0,12)] 44023417449 44023585344 (B 3774) (B 3771))&&(X [(9,7),(7,6),(6,27),(27,35),(9,31),(7,30),(6,29),(3,5)] 38168166435 184550091 G G&&X [(9,33),(7,31),(6,30)] 11995709451 184550091 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k5:(((X [(12,6),(6,17),(0,5),(6,11),(17,35),(5,33),(12,30),(11,29),(0,27),(6,24),(5,15),(0,9)] 44711280681 170601 (B 3775) (B 4093)&&X [(10,28),(28,33),(10,12),(16,31),(12,30),(12,3),(12,1),(10,0),(3,15),(6,27),(3,7),(1,13),(0,25)] 11995710155 453097152 G G)&&(X [(11,27),(5,24),(3,6)] 687868521 687868521 (B 3775) (B 4094)&&((B 3759)).all (fun a=>((B 3775)).contains a)))&&((((B 3773)).all (fun a=>((B 3775)).contains a)&&((B 3773)).all (fun a=>((B 4093)).contains a))&&(((B 3773)).all (fun a=>((B 4093)).contains a)&&((B 3775)).all (fun a=>a==63||((B 3774)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 3775)).all (fun a=>a==4032||((B 3773)).contains a)&&((B 3775)).all (fun a=>a==1056964608||((B 3759)).contains a))&&(X [(27,30),(3,31),(0,25),(9,35),(7,5),(6,29),(5,17),(3,15),(1,13),(0,12)] 46892497600 46892321515 (B 4079) (B 3775)&&X [(30,31),(6,7),(0,1)] 45097159338 44023417449 (B 4094) (B 4094)))&&((X [(9,35),(7,31),(6,30),(3,5)] 37580963875 715 G G&&X [(9,33),(7,31),(6,30)] 11811160075 715 G G)&&(X [(34,1),(1,0),(3,5),(7,6),(7,9),(6,11),(5,31),(3,30),(1,33),(0,35),(11,28),(9,27),(7,25),(6,24),(5,16),(3,15),(1,13),(0,12)] 29444124672 46170901227 (B 4063) (B 4094)&&X [(31,3),(6,11),(5,30),(3,33),(0,35),(11,29),(9,25),(6,24),(5,17),(3,13),(0,12)] 38168309760 44023417449 (B 4063) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((X [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] 44711283305 721423083 G G&&X [(12,13),(12,16),(16,15),(13,35),(15,33),(12,31),(16,30),(16,11),(15,5),(13,3),(12,1),(11,24),(1,0),(0,25),(3,28),(5,27),(5,6),(3,7),(1,10),(0,9)] 46170901227 453097152 G G)&&(X [(0,3),(3,35),(1,33),(0,31),(0,24),(1,25),(3,27),(0,11),(0,6),(3,7),(1,9),(0,5)] 45097159338 184550091 G G&&X [(1,6),(0,35),(0,24),(9,25),(7,27),(6,33),(3,31),(1,29),(0,11)] 45801802368 184550091 G G))&&((X [(5,17),(3,15),(1,13),(0,12)] 46892497600 46892321515 G G&&X [(33,34),(27,28),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] 55616683200 46892321515 G G)&&(X [(10,34),(9,33),(7,31),(6,30)] 29444124672 453097152 G G&&X [(0,1),(3,5),(1,7),(7,35),(0,9),(11,24),(0,25),(9,34),(7,27),(6,29),(5,31),(3,30),(1,28),(0,10)] 55616474304 721423083 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((X [(11,7),(11,5),(9,1),(9,0),(7,17),(6,3),(5,16),(3,15),(1,12),(0,10)] 237120 2795 G G&&X [(11,7),(7,6),(11,5),(9,1),(9,0),(7,3),(6,17),(5,16),(3,15),(1,13),(0,10)] 241280 2795 G G)&&(X [(1,7),(1,5),(25,35),(1,27),(1,3),(11,24),(9,0),(7,33),(5,30),(3,17),(1,15),(0,12)] 44711451200 721423083 G G&&(G).all (fun a=>a==67645734912||((B 4063)).contains a)))&&(((G).all (fun a=>a==1056964608||((B 4079)).contains a)&&X [(5,13),(5,3),(5,17),(25,35),(17,28),(3,1),(3,16),(13,34),(11,24),(10,0),(0,12),(7,30),(5,27),(3,15),(1,33),(0,9)] 46892497643 64340868800 G G)&&(X [(30,31),(5,3),(3,0),(0,6),(6,17),(5,15),(3,13),(0,7)] 45097331328 44023417449 (B 4091) (B 4094)&&X [(27,25),(27,5),(25,35),(24,11),(11,3),(5,33),(3,9),(11,15),(9,0),(0,30),(5,13),(3,12),(0,7)] 184595136 44023417449 (B 3583) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((X [(31,0),(31,30),(30,6),(6,5),(0,35),(6,11),(5,3),(3,33),(0,9),(11,27),(9,25),(6,24),(5,15),(3,13),(0,12)] 11995754496 44023417449 (B 3583) (B 4094)&&X [(5,17),(3,15),(0,12)] 44023585344 44023417449 (B 4091) (B 4094))&&(X [(25,13),(13,7),(25,27),(1,3),(27,15),(25,9),(7,35),(3,34),(15,33),(13,31),(9,29),(7,24),(1,0),(9,12),(7,6),(6,11),(0,28),(3,16),(1,10),(0,5)] 63250108090 453097179 G G&&X [(25,1),(25,13),(1,35),(13,34),(25,33),(7,31),(13,27),(13,9),(9,17),(7,24),(1,0),(9,12),(7,6),(6,11),(0,28),(3,16),(1,10),(0,5)] 62277267130 453097179 G G))&&((X [(27,28),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] 855850176 721423083 G G&&X [(6,11),(11,28),(9,25),(6,24),(11,10),(10,0),(9,7),(7,3),(6,5),(5,4),(4,18),(3,1),(1,21),(0,23)] 318768339 10750569 G G)&&(X [(5,17),(3,15),(1,13),(0,12)] 721599168 721423083 G G&&X [(17,29),(16,28),(15,27),(12,25),(6,7),(0,1)] 973082298 237177 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((X [(12,13),(6,7),(0,1)] 241338 237177 G G&&X [(1,13),(1,7),(25,35),(17,27),(13,34),(11,24),(9,12),(7,33),(5,28),(3,16),(1,30),(0,10)] 62159822457 990101243 G G)&&(X [(31,0),(31,30),(30,6),(6,5),(0,35),(6,11),(11,27),(0,25),(6,24),(5,1),(1,33),(0,9)] 11995709451 44023417449 (B 3583) (B 4094)&&X [(27,25),(27,5),(25,35),(24,11),(11,7),(7,30),(5,1),(1,33),(0,9)] 184550091 44023417449 (B 3583) (B 4094)))&&((X [(27,5),(5,35),(5,11),(1,33),(11,25),(9,0),(7,30),(5,24),(3,15),(1,13),(0,12)] 11995755200 46170901227 (B 3583) (B 4094)&&X [(5,30),(3,31),(1,33),(0,35),(11,24),(9,25),(7,27),(6,29),(5,17),(3,15),(1,13),(0,12)] 46892497600 46892321515 (B 2047) (B 3775))&&(X [(25,1),(25,13),(1,35),(13,34),(25,33),(7,30),(13,27),(13,17),(7,24),(9,12),(7,11),(1,28),(3,16),(1,5),(0,10)] 61203521145 453097179 G G&&X [(31,30),(30,6),(6,5),(0,35),(6,11),(11,29),(0,25),(6,24),(5,3),(3,1),(1,33),(0,9)] 38168166435 44023417449 (B 2047) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((X [(9,7),(7,6),(6,15),(15,35),(10,34),(9,31),(7,30),(6,17),(3,5)] 54761041971 112347 G G&&X [(12,13),(12,16),(13,15),(15,35),(16,33),(12,31),(13,30),(16,6),(16,17),(15,7),(13,10),(12,9),(10,24),(10,11),(9,25),(7,28),(6,27)] 46171077312 453097152 G G)&&(X [(12,13),(13,16),(12,15),(16,35),(15,34),(13,31),(12,30),(15,6),(16,7),(15,17),(13,10),(12,9),(9,24),(10,25),(9,11),(7,28),(6,27)] 54761045184 453097152 G G&&X [(10,34),(9,33),(7,31),(6,30)] 28991139867 112347 G G))&&((X [(28,5),(5,35),(5,11),(17,27),(13,33),(11,25),(9,12),(7,30),(5,24),(3,16),(1,34),(0,10)] 29444126427 63351013115 G G&&X [(9,10),(10,7),(9,6),(7,27),(27,35),(6,15),(15,34),(10,31),(9,30),(7,29),(6,17),(3,5)] 55616679987 453097179 G G)&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3579)).all (fun a=>((B 4091)).contains a))&&(((B 3583)).all (fun a=>a==258048||((B 3579)).contains a)&&(G).all (fun a=>a==34905131040||((B 2047)).contains a)))&&(((G).all (fun a=>a==8726282760||((B 3583)).contains a)&&(G).all (fun a=>a==1090785345||((B 4031)).contains a))&&(X [(30,32),(24,26),(12,14),(6,8),(0,2)] 67612438462 64340868859 G G&&X [(30,31),(18,19),(6,7),(0,1)] 45108169386 44034165353 (B 3959) (B 4023))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((X [(30,31),(5,3),(5,0),(3,18),(18,29),(0,6),(6,27),(5,25),(3,19),(0,7)] 45812812416 44034165353 (B 3959) (B 4023)&&X [(31,27),(31,30),(30,6),(27,5),(5,35),(5,11),(0,4),(6,34),(5,10),(11,25),(10,24),(0,21),(6,19),(5,18),(4,1),(1,33),(0,9)] 11998593035 61203287673 G G)&&(X [(27,25),(27,24),(27,21),(27,5),(25,35),(24,11),(21,4),(11,34),(11,19),(10,18),(5,30),(5,7),(4,1),(1,33),(0,9)] 187433675 61203287673 G G&&X [(31,30),(30,6),(29,5),(0,35),(0,11),(0,4),(6,34),(4,10),(11,25),(10,24),(0,23),(6,19),(5,3),(4,18),(3,1),(1,33),(0,9)] 38177341475 61203287673 G G))&&((X [(0,1),(1,35),(0,33),(3,30),(18,19),(19,23),(18,21),(3,24),(0,25),(3,11),(1,27),(1,6),(3,7),(1,5),(0,9)] 44034165353 187433675 (B 2039) (B 3767)&&X [(25,27),(25,24),(27,35),(25,9),(24,6),(6,19),(19,31),(19,21),(9,30),(7,29),(6,23)] 38177341440 187433664 (B 3767) (B 3767))&&(X [(3,1),(5,0),(19,21),(18,23),(11,24),(9,25),(7,27),(6,29),(5,30),(3,31),(1,33),(0,35)] 732695275 46903593664 (B 2039) (B 3767)&&X [(31,3),(9,11),(6,29),(6,21),(18,23),(11,25),(9,24),(6,19),(5,30),(3,1),(1,33),(0,35)] 38177341475 44034165353 (B 2039) (B 4023))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((X [(3,6),(0,35),(1,18),(19,21),(18,33),(0,24),(9,25),(7,27),(6,31),(3,29),(1,23),(0,11)] 45812812416 187433675 (B 2039) (B 3767)&&X [] 187433675 187433675 (B 4023) (B 3767))&&(X [] 46903593664 46903593664 (B 4023) (B 3767)&&X [(9,7),(9,6),(7,27),(27,35),(6,21),(21,31),(9,30),(7,29),(6,23),(3,5)] 38177341475 187433675 (B 4023) (B 3767)))&&((X [(31,3),(29,6),(6,30),(6,0),(0,10),(3,34),(3,4),(10,27),(9,35),(0,5),(6,25),(5,23),(4,21),(3,19),(0,7)] 45812812416 61203287673 G G&&X [(31,3),(3,23),(23,10),(10,34),(10,21),(9,35),(4,5),(5,19),(5,6),(4,7),(3,30),(0,1)] 45108169386 61203287673 G G)&&(X [(23,10),(10,34),(10,21),(9,35),(5,6),(4,18),(3,30)] 44034165353 61203287673 G G&&X [(11,9),(9,18),(9,21),(18,29),(11,5),(9,0),(0,3),(6,27),(5,25),(3,19),(0,7)] 715655808 10750569 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((X [(1,3),(0,5),(19,21),(18,23),(11,24),(9,25),(7,27),(6,29),(5,35),(3,33),(1,31),(0,30)] 46903593664 732695275 G G&&X [(27,25),(27,24),(27,21),(27,5),(25,35),(24,11),(21,4),(11,34),(5,3),(4,33),(3,9),(11,19),(10,18),(9,0),(0,30),(5,15),(4,13),(3,12),(0,7)] 187478720 61203287673 G G)&&(X [(28,25),(28,24),(28,22),(28,5),(25,35),(24,11),(22,4),(11,34),(5,10),(5,3),(4,33),(3,9),(11,19),(10,0),(9,18),(0,30),(5,16),(4,13),(3,12),(0,7)] 323826880 61203287673 G G&&X [(10,7),(9,6),(7,28),(28,35),(6,22),(22,33),(10,31),(9,30),(7,29),(6,23),(10,5),(9,3),(7,1),(6,0),(5,16),(3,15),(1,13),(0,12)] 46903590955 460175040 G G))&&((((B 4087)).all (fun a=>a==1090785345||((B 4023)).contains a)&&((B 4087)).all (fun a=>a==34905131040||((B 2039)).contains a))&&(((B 4087)).all (fun a=>a==2181570690||((B 3959)).contains a)&&X [(30,32),(24,26),(18,20),(5,3),(3,0),(0,6),(6,17),(5,15),(3,14),(1,13),(0,8)] 50176125824 46903593707 (B 4087) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((X [(33,34),(30,32),(27,28),(24,26),(21,22),(18,20),(5,3),(5,0),(3,1),(1,9),(9,17),(0,6),(6,16),(5,14),(3,13),(1,10),(0,8)] 58902408576 46903593707 (B 4087) (B 4087)&&X [(10,34),(9,33),(6,30)] 26843648025 104025 (B 3743) (B 3773))&&(X [(9,6),(6,15),(15,35),(10,34),(9,30),(6,17),(3,5)] 52613550129 104025 (B 3743) (B 3773)&&X [(3,30),(9,35),(6,5),(5,17),(3,15),(0,12)] 44023585344 44023417449 (B 3775) (B 4094)))&&((X [(9,12),(3,16),(0,10)] 104025 104025 (B 3775) (B 4093)&&X [(12,9),(0,34),(9,33),(6,30),(3,16),(0,10)] 26843648025 104025 (B 3775) (B 4093))&&(X [(33,34),(15,16),(9,10)] 52613553216 44023585344 (B 3771) (B 3771)&&X [(33,34),(9,3),(9,6),(6,30),(3,0),(0,35),(9,17),(6,5),(5,16),(3,12),(0,10)] 52613553216 44023417449 (B 3775) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((X [(11,6),(6,9),(11,5),(9,17),(6,3),(5,16),(3,12),(0,10)] 203840 2665 G G&&X [(9,35),(21,34),(3,30),(9,23),(9,10),(5,6),(3,18),(3,4)] 52613352561 10750569 (B 3775) (B 4094))&&(((B 3773)).all (fun a=>((B 3775)).contains a)&&((B 3773)).all (fun a=>((B 4093)).contains a)))&&((((B 3773)).all (fun a=>((B 3775)).contains a)&&X [(12,6),(6,15),(15,35),(12,9),(0,34),(9,30),(6,17),(3,16),(3,5),(0,10)] 52613550129 104025 (B 3775) (B 4093))&&(((B 3743)).all (fun a=>((B 3775)).contains a)&&((B 3743)).all (fun a=>((B 3775)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((((B 3771)).all (fun a=>((B 3775)).contains a)&&((B 3771)).all (fun a=>((B 3775)).contains a))&&(((B 3773)).all (fun a=>((B 3775)).contains a)&&((B 3774)).all (fun a=>((B 3775)).contains a)))&&((((B 3774)).all (fun a=>((B 3775)).contains a)&&((B 3774)).all (fun a=>((B 3775)).contains a))&&(((B 3775)).all (fun a=>a==63||((B 3774)).contains a)&&((B 3775)).all (fun a=>a==4032||((B 3773)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((((B 3775)).all (fun a=>a==258048||((B 3771)).contains a)&&((B 3775)).all (fun a=>a==67645734912||((B 3743)).contains a))&&(((B 3775)).all (fun a=>a==34905131040||((B 1727)).contains a)&&X [(33,34),(27,28),(9,10)] 55616474304 46892321472 (B 3759) (B 3759)))&&((X [(12,6),(6,17),(0,5),(6,11),(17,35),(5,34),(12,30),(11,29),(0,28),(6,24),(5,16),(0,10)] 53435433009 203889 (B 3775) (B 4093)&&((B 3759)).all (fun a=>((B 3775)).contains a))&&(X [(6,11),(11,28),(9,25),(0,3),(6,5),(5,24),(3,10),(0,7)] 318768320 2665 G G&&X [(10,34),(7,31),(6,30)] 20719861779 318768339 (B 3759) (B 3759))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7:(((X [(33,34),(27,28),(9,10)] 20719862976 11995710144 (B 3759) (B 3759)&&X [(30,32),(24,26),(6,8),(0,2)] 58888031670 55616474355 (B 3759) (B 3759))&&(X [(30,32),(24,26),(5,3),(3,0),(0,6),(6,17),(5,15),(3,14),(1,13),(0,8)] 50164067200 46892321515 (B 3775) (B 3775)&&X [(5,17),(17,28),(5,27),(11,24),(11,9),(9,12),(5,3),(3,16),(0,10)] 419432025 203889 (B 3775) (B 4093)))&&((X [(5,11),(17,28),(15,3),(11,27),(9,12),(9,0),(5,24),(3,16),(0,10)] 419534400 170601 (B 3775) (B 4093)&&((B 3759)).all (fun a=>((B 3775)).contains a))&&(((B 3759)).all (fun a=>((B 3775)).contains a)&&X [(10,34),(9,33),(6,30)] 27269632025 426088025 (B 3759) (B 3759))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((X [(12,6),(6,5),(0,17),(6,11),(17,34),(5,33),(12,30),(11,28),(0,27),(6,24),(5,3),(3,16),(0,10)] 27262976025 203889 (B 3775) (B 4093)&&((B 3759)).all (fun a=>((B 3775)).contains a))&&(X [(24,26),(12,14),(6,8),(0,2)] 503441310 453097179 (B 3759) (B 3759)&&X [(33,34),(27,28),(21,22),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] 55630052544 46903593707 (B 4087) (B 4087)))&&((X [(30,32),(24,26),(18,20),(6,8),(0,2)] 50175937454 46903593707 (B 4087) (B 4087)&&X [(27,28),(21,22),(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] 323826880 187433675 (B 3767) (B 3767))&&(X [(3,15),(1,13),(0,12)] 187478720 187433675 (B 3767) (B 3767)&&((B 3767)).all (fun a=>((B 3775)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((X [(10,34),(9,33),(7,31),(6,30)] 29451202587 460175067 (B 3767) (B 3767)&&X [(30,32),(12,14),(6,8),(0,2)] 64424759100 61203521145 (B 3775) (B 3775))&&(X [(5,17),(3,15),(1,13),(0,12)] 46903769792 46903593707 (B 4087) (B 4087)&&((B 2039)).all (fun a=>((B 4087)).contains a)))&&((((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3575)).all (fun a=>((B 4087)).contains a))&&(((B 3743)).all (fun a=>((B 3775)).contains a)&&((B 3759)).all (fun a=>((B 3775)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3767)).all (fun a=>((B 3775)).contains a)&&((B 3767)).all (fun a=>((B 4087)).contains a))&&(((B 3767)).all (fun a=>((B 4087)).contains a)&&((B 3767)).all (fun a=>((B 4087)).contains a)))&&((((B 3771)).all (fun a=>((B 3775)).contains a)&&((B 3773)).all (fun a=>((B 3775)).contains a))&&(((B 3774)).all (fun a=>((B 3775)).contains a)&&((B 3831)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H2:(((B 3959)).all (fun a=>((B 4087)).contains a)&&((B 4023)).all (fun a=>((B 4087)).contains a))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:b6.all (jC 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:j3.all (jD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:jI.all (jE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:fU.all (dU 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:fV.all (dV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:fW.all (dW 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:fX.all (dX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:fY.all (dY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:fZ.all (dZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:gA.all (eA 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:gB.all (eB 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:gC.all (eC 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:gD.all (eD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:gE.all (eE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:gF.all (eF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:gG.all (eG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:gH.all (eH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:gI.all (eI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:gJ.all (eJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:gK.all (eK 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:gL.all (eL 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:gM.all (eM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:gN.all (eN 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:Rm.all (Oq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:Rn.all (Os 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:Ro.all (Ot 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:Rp.all (Ou 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:gO.all (eO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:gP.all (eP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:gQ.all (eQ 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:gR.all (eR 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:Rq.all (Ov 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:Rr.all (Ow 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:Rs.all (Ox 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:gS.all (eS 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:gT.all (eT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Yj.all (Wp 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Yk.all (Wq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Yl.all (Wr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:Hy.all (Gt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:Hz.all (Gu 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:Ia.all (Gv 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:Ib.all (Gw 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:J8=q8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fd:(q8.take 16).all (q7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:((q8.drop 16).take 1).all (q7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ff:(q8.drop 17).all (q7 11)=true:=by decide +kernel
lemma Fx:q8.all (q7 11)=true:=l6 q8 (q7 11) 16 Fd (d1 q8 (q7 11) 16 1 Fe Ff)
lemma Hn:J8.all (q7 11)=true:=A0 Fm Fx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Ym.all (Ws 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Yn.all (Wt 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Yo.all (Wu 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Yp.all (Wv 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Yq.all (Ww 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Yr.all (Wx 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:Ic.all (Gx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:Id.all (Gy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:Ie.all (Gz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:J9=j9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fa:(j9.take 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:(x6.take 34).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:(x6.drop 34).all (c3 9)=true:=by decide +kernel
lemma Er:x6.all (c3 9)=true:=l6 x6 (c3 9) 34 Dt Du
lemma Fg:(j9.take 1).all (c3 10)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 7 (j9.take 1) Fa Er
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fb:(j9.drop 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:(b4.take 4).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:((b4.drop 4).take 1).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:((b4.drop 5).take 4).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cz:((b4.drop 9).take 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bq:(g3.take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Br:((g3.drop 5).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bs:((g3.drop 10).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bt:((g3.drop 15).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bu:((g3.drop 20).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bv:((g3.drop 25).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bw:((g3.drop 30).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bx:(g3.drop 35).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Dy:((b4.drop 9).take 1).all (c3 9)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 6 ((b4.drop 9).take 1) Cz (l6 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 Bq (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 5 Br (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 10 5 Bs (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 15 5 Bt (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 20 5 Bu (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 25 5 Bv (d1 g3 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 30 5 Bw Bx)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:((b4.drop 10).take 1).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:((b4.drop 11).take 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma By:(j4.take 8).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bz:((j4.drop 8).take 8).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ca:((j4.drop 16).take 8).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cb:((j4.drop 24).take 8).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cc:((j4.drop 32).take 8).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cd:(j4.drop 40).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ea:((b4.drop 11).take 1).all (c3 9)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 6 ((b4.drop 11).take 1) Da (l6 j4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 8 By (d1 j4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 8 8 Bz (d1 j4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 16 8 Ca (d1 j4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 24 8 Cb (d1 j4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 32 8 Cc Cd)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:((b4.drop 12).take 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ce:(g4.take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cf:((g4.drop 5).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cg:((g4.drop 10).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ch:((g4.drop 15).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ci:((g4.drop 20).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cj:((g4.drop 25).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ck:((g4.drop 30).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cl:(g4.drop 35).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Eb:((b4.drop 12).take 1).all (c3 9)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 6 ((b4.drop 12).take 1) Db (l6 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 Ce (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 5 Cf (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 10 5 Cg (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 15 5 Ch (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 20 5 Ci (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 25 5 Cj (d1 g4 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 30 5 Ck Cl)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((b4.drop 13).take 1).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((b4.drop 14).take 1).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((b4.drop 15).take 10).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dg:((b4.drop 25).take 5).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:((b4.drop 30).take 8).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cs:((b4.drop 38).take 1).all (fun s=>!f7 3909093608 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ba:(g2.take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bb:((g2.drop 5).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bc:((g2.drop 10).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bd:((g2.drop 15).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Be:((g2.drop 20).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bf:((g2.drop 25).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bg:((g2.drop 30).take 5).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bh:(g2.drop 35).all (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Di:((b4.drop 38).take 1).all (c3 9)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 6 ((b4.drop 38).take 1) Cs (l6 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 Ba (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 5 5 Bb (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 10 5 Bc (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 15 5 Bd (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 20 5 Be (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 25 5 Bf (d1 g2 (fun s=>!J 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 s.nb 8 s.ls s.pz s.ws) 30 5 Bg Bh)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dj:((b4.drop 39).take 1).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dk:((b4.drop 40).take 9).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dl:((b4.drop 49).take 4).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:((b4.drop 53).take 3).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:((b4.drop 56).take 2).all (c3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:(b4.drop 58).all (c3 9)=true:=by decide +kernel
lemma Es:b4.all (c3 9)=true:=l6 b4 (c3 9) 4 Dv (d1 b4 (c3 9) 4 1 Dw (d1 b4 (c3 9) 5 4 Dx (d1 b4 (c3 9) 9 1 Dy (d1 b4 (c3 9) 10 1 Dz (d1 b4 (c3 9) 11 1 Ea (d1 b4 (c3 9) 12 1 Eb (d1 b4 (c3 9) 13 1 Ec (d1 b4 (c3 9) 14 1 Ed (d1 b4 (c3 9) 15 10 Ee (d1 b4 (c3 9) 25 5 Dg (d1 b4 (c3 9) 30 8 Dh (d1 b4 (c3 9) 38 1 Di (d1 b4 (c3 9) 39 1 Dj (d1 b4 (c3 9) 40 9 Dk (d1 b4 (c3 9) 49 4 Dl (d1 b4 (c3 9) 53 3 Dm (d1 b4 (c3 9) 56 2 Dn Do)))))))))))))))))
lemma Fh:(j9.drop 1).all (c3 10)=true:=q3 46903593707 3909093608 42994500099 0xfffffffffffffffffffffffff 9150170671482912 7 (j9.drop 1) Fb Es
lemma Fy:j9.all (c3 10)=true:=l6 j9 (c3 10) 1 Fg Fh
lemma Hr:J9.all (c3 10)=true:=A0 Fn Fy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Ys.all (Wy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Yt.all (Wz 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Yu.all (Xa 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Yv.all (Xb 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Yw.all (Xc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:If.all (Ha 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Ig.all (Hb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:Ih.all (Hc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:Ii.all (Hd 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:Ij.all (He 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:K0=w1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:w1.all (fun s=>!f7 1073973352 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:(t6.take 21).all (o4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:((t6.drop 21).take 20).all (o4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:(t6.drop 41).all (o4 9)=true:=by decide +kernel
lemma Fw:t6.all (o4 9)=true:=l6 t6 (o4 9) 21 En (d1 t6 (o4 9) 21 20 Eo Ep)
lemma Fz:w1.all (o4 10)=true:=q3 61203521145 1073973352 60129547793 0xffffffffffffffff 34905131040 7 w1 Hf Fw
lemma Hx:K0.all (o4 10)=true:=A0 Fo Fz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Yx.all (Xd 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Yy.all (Xe 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Yz.all (Xf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Za.all (Xg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Zb.all (Xh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Zc.all (Xi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Zd.all (Xj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Ze.all (Xk 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Zf.all (Xl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Jk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Jl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Jm;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Jn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jo;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Jp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Jq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Jr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Js;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Jt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Ju;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Jv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Jw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Jx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Jy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Jz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Ka;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Kb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Kc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Kd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Ke;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Kg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 596523235 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Kh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 37086701730 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 37086701730 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Ki;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Kj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Kk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Kl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Km;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Kn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Ko;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Kp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Kq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Kr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Ks;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Kt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Ku;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=Kv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Kw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Kx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Ky;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Kz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=La;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Lb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Lc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Ld;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:(let inpw:=Le;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:(let inpw:=Lf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(let inpw:=Lg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:(let inpw:=Lh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:(let inpw:=Li;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:(let inpw:=Lj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:(let inpw:=Lk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(let inpw:=Ll;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:(let inpw:=Lm;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:(let inpw:=Ln;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !J 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 715 G 3:=b3 iZ a1 jF
lemma s1:H 104000 G 3:=Y (M':=715) (A':=G) [(9,1),(9,0),(7,16),(6,3),(3,15),(1,12),(0,10)] (a3 (b9 o7)) s0
lemma e4:H 104025 (B 4093) 6:=b3 jA (F (a6 4093 (a5 s1)) a1) jG
lemma jJ:H 436209306 (B 4093) 6:=Y (M':=104025) (A':=(B 4093)) [(16,28),(15,27),(12,25),(6,7),(0,1)] (a2 (b9 o7)) e4
lemma jK:H 44023414825 G 3:=Y (M':=715) (A':=G) [(1,0),(0,35),(1,33),(3,30),(1,7),(3,6),(1,5),(0,9)] (a3 (b7 o7)) s0
lemma g1:H 44023417449 (B 4094) 6:=b3 jB (F (a6 4094 (a5 jK)) a1) jH
lemma jL:H 184595136 (B 4093) 6:=Y (M':=44023417449) (A':=(B 4094)) [(27,25),(27,6),(25,9),(24,11),(11,30),(6,33),(9,35),(11,15),(9,0),(0,3),(6,5),(5,13),(3,12),(0,7)] (a2 (b7 o7)) g1
lemma D4:H 184550091 (B 4093) 6:=Y (M':=44023417449) (A':=(B 4094)) [(27,25),(27,6),(25,9),(24,11),(11,7),(9,0),(7,3),(6,5),(5,1),(3,30),(1,33),(0,35)] (a3 (b5 o7)) g1
lemma jM:H 108186 (B 4093) 6:=Y (M':=104025) (A':=(B 4093)) [(12,13),(6,7),(0,1)] (a2 (b5 o7)) e4
lemma jN:H 318846144 (B 4093) 6:=Y (M':=44023417449) (A':=(B 4094)) [(28,6),(25,9),(24,11),(11,30),(9,33),(6,35),(11,16),(9,13),(0,3),(6,5),(5,12),(3,10),(0,7)] (a3 (c1 o7)) g1
lemma gU:H 453097179 (B 4093) 9:=b3 cU (F jJ (F e4 (F jL (F D4 (F jM (F jN a1)))))) eU
lemma gV:H 61203521145 (B 4031) 9:=Y (M':=453097179) (A':=(B 4093)) [(25,1),(25,13),(1,35),(13,34),(25,33),(7,30),(13,27),(13,17),(7,24),(9,12),(7,11),(1,28),(3,16),(1,5),(0,10)] (a2 (c1 o7)) gU
lemma k3:H 184550091 G 5:=b3 cV (F s0 a1) eV
lemma gW:H 318846144 G 5:=Y (M':=184550091) (A':=G) [(27,28),(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] (a3 (b9 o8)) k3
lemma X6:H 184595136 G 5:=Y (M':=184550091) (A':=G) [(3,15),(1,13),(0,12)] (a2 (b9 o8)) k3
lemma gX:H 37449 G 3:=Y (M':=715) (A':=G) [(7,15),(3,6),(1,12)] (a3 (b7 o8)) s0
lemma X7:H 170601 G 4:=b3 cW (F gX a1) eW
lemma gY:H 419534400 G 4:=Y (M':=170601) (A':=G) [(5,11),(17,28),(15,3),(11,27),(9,12),(9,0),(5,24),(3,16),(0,10)] (a2 (b7 o8)) X7
lemma gZ:H 436209280 G 3:=Y (M':=715) (A':=G) [(7,6),(9,1),(9,0),(7,3),(6,28),(3,27),(1,25),(0,10)] (a3 (b5 o8)) s0
lemma hB:H 108160 G 3:=Y (M':=715) (A':=G) [(7,6),(9,1),(9,0),(7,3),(6,16),(3,15),(1,13),(0,10)] (a2 (b5 o8)) s0
lemma q0:H 453097152 G 6:=b3 cX (F gW (F X6 (F gY (F gZ (F hB a1))))) eX
lemma w6:H 104025 G 5:=b3 cY (F s1 a1) eY
lemma y4:H 237177 G 6:=b3 cZ (F w6 a1) eZ
lemma X8:H 419534425 G 6:=Y (M':=237177) (A':=G) [(5,17),(5,11),(17,28),(11,27),(9,12),(5,24),(3,16),(0,10)] (a3 (c1 o8)) y4
lemma X9:H 108186 G 5:=Y (M':=104025) (A':=G) [(12,13),(6,7),(0,1)] (a2 (c1 o8)) w6
lemma hC:H 79040 G 3:=Y (M':=715) (A':=G) [(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] (a3 (b9 o9)) s0
lemma Y0:H 45760 G 3:=Y (M':=715) (A':=G) [(3,15),(1,13),(0,12)] (a2 (b9 o9)) s0
lemma y5:H 112347 G 6:=b3 dA (F X9 (F w6 (F hC (F s0 (F Y0 a1))))) fA
lemma Y1:H 44023417449 G 5:=Y (M':=184550091) (A':=G) [(0,1),(1,35),(0,33),(3,30),(3,24),(0,25),(3,11),(1,27),(1,6),(3,7),(1,5),(0,9)] (a3 (b7 o9)) k3
lemma k7:H 2665 G 3:=b3 dB a1 fB
lemma y6:H 10750569 G 4:=b3 dC (F k7 a1) fC
lemma hE:H 52613352561 G 4:=Y (M':=10750569) (A':=G) [(9,35),(21,34),(3,30),(9,23),(9,10),(5,6),(3,18),(3,4)] (a2 (b7 o9)) y6
lemma m1:H 61203287673 G 6:=b3 dD (F Y1 (F hE a1)) fD
lemma Y2:H 318846163 G 6:=Y (M':=61203287673) (A':=G) [(28,25),(28,16),(28,5),(25,35),(24,11),(16,3),(11,33),(11,13),(9,12),(5,30),(5,7),(3,1),(1,34),(0,10)] (a3 (b5 o9)) m1
lemma hG:H 436209306 G 5:=Y (M':=104025) (A':=G) [(16,28),(15,27),(12,25),(6,7),(0,1)] (a2 (b5 o9)) w6
lemma q1:H 453097179 G 8:=b3 dE (F q0 (F X8 (F y5 (F Y2 (F k3 (F hG (F w6 (F X9 (F X6 a1))))))))) fE
lemma Y3:H 29444124699 G 8:=Y (M':=453097179) (A':=G) [(10,34),(9,33),(7,31),(6,30)] (a3 (c1 o9)) q1
lemma Y4:H 687868521 (B 4094) 5:=b3 dF (F (a6 4094 (a5 k7)) a1) fF
lemma Y5:H 687868521 (B 4093) 5:=Y (M':=687868521) (A':=(B 4094)) [(24,27),(5,11),(3,6),(0,9)] (a2 (c1 o9)) Y4
lemma C2:H 170601 (B 4093) 5:=b3 dG (F (a6 4093 (a5 k7)) a1) fG
lemma hH:H 704645802 (B 4093) 5:=Y (M':=170601) (A':=(B 4093)) [(17,29),(15,27),(12,25),(6,7),(0,1)] (a3 (b9 p0)) C2
lemma C3:H 721423083 (B 4093) 7:=b3 dH (F D4 (F Y5 (F hH a1))) fH
lemma hI:H 44711283305 (B 4031) 7:=Y (M':=721423083) (A':=(B 4093)) [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] (a2 (b9 p0)) C3
lemma hJ:H 53435636800 (B 4031) 7:=Y (M':=721423083) (A':=(B 4093)) [(25,1),(1,7),(7,5),(5,35),(25,34),(5,27),(1,9),(11,24),(9,30),(7,28),(5,17),(3,16),(1,12),(0,10)] (a3 (b7 p0)) C3
lemma C4:H 44711283305 (B 3775) 7:=Y (M':=721423083) (A':=(B 4093)) [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] (a2 (b7 p0)) C3
lemma hO:H 37077649536 G 3:=Y (M':=2665) (A':=G) [(3,6),(3,0),(9,35),(0,5),(6,31),(5,29),(3,25),(0,7)] (a3 (b5 p0)) k7
lemma hQ:H 38168168640 (B 3759) 5:=b3 dI (F (a6 3759 (a5 hO)) a1) fI
lemma C5:H 184550080 G 3:=Y (M':=2665) (A':=G) [(6,9),(9,11),(11,27),(9,0),(0,3),(6,5),(5,25),(3,24),(0,7)] (a2 (b5 p0)) k7
lemma Y6:H 11995710144 (B 3759) 5:=b3 dJ (F (a6 3759 (a5 C5)) a1) fJ
lemma Y7:H 46892321472 (B 3759) 7:=b3 dK (F hQ (F Y6 a1)) fK
lemma C6:H 184550091 (B 3759) 6:=b3 dL (F (a6 3759 (a5 C5)) a1) fL
lemma Y8:H 38168166435 (B 3759) 6:=Y (M':=184550091) (A':=(B 3759)) [(9,7),(7,6),(6,27),(27,35),(9,31),(7,30),(6,29),(3,5)] (a3 (c1 p0)) C6
lemma hU:H 11995709451 (B 3759) 6:=Y (M':=184550091) (A':=(B 3759)) [(9,33),(7,31),(6,30)] (a2 (c1 p0)) C6
lemma w7:H 44023417449 (B 3775) 6:=Y (M':=44023417449) (A':=(B 4094)) [(9,35),(5,6),(3,30)] (a3 (b9 p3)) g1
lemma hV:H 704645802 G 4:=Y (M':=170601) (A':=G) [(17,29),(15,27),(12,25),(6,7),(0,1)] (a2 (b9 p3)) X7
lemma k8:H 721423083 G 6:=b3 dM (F k3 (F hV a1)) fM
lemma C7:H 38168168675 G 6:=Y (M':=721423083) (A':=G) [(9,3),(3,27),(27,35),(9,31),(6,29),(5,7),(3,30),(0,25)] (a3 (b7 p3)) k8
lemma C8:H 46892321472 G 6:=Y (M':=721423083) (A':=G) [(1,3),(0,5),(11,24),(9,25),(7,27),(6,29),(5,35),(3,33),(1,31),(0,30)] (a2 (b7 p3)) k8
lemma hW:H 170560 G 3:=Y (M':=2665) (A':=G) [(11,5),(9,0),(6,3),(5,17),(3,15),(0,12)] (a3 (b5 p3)) k7
lemma C9:H 44023585344 (B 3771) 7:=b3 dN (F (a6 3771 (a5 hW)) a1) fN
lemma Y9:H 44023417449 (B 3774) 7:=Y (M':=44023585344) (A':=(B 3771)) [(5,17),(3,15),(0,12)] (a2 (b5 p3)) C9
lemma Z0:H 38168166435 G 5:=Y (M':=184550091) (A':=G) [(9,7),(7,6),(6,27),(27,35),(9,31),(7,30),(6,29),(3,5)] (a3 (c1 p3)) k3
lemma Z1:H 11995709451 G 5:=Y (M':=184550091) (A':=G) [(9,33),(7,31),(6,30)] (a2 (c1 p3)) k3
lemma hX:H 44711280681 (B 3775) 5:=Y (M':=170601) (A':=(B 4093)) [(12,6),(6,17),(0,5),(6,11),(17,35),(5,33),(12,30),(11,29),(0,27),(6,24),(5,15),(0,9)] (a3 (b9 k5)) C2
lemma Z2:H 11995710155 G 6:=Y (M':=453097152) (A':=G) [(10,28),(28,33),(10,12),(16,31),(12,30),(12,3),(12,1),(10,0),(3,15),(6,27),(3,7),(1,13),(0,25)] (a2 (b9 k5)) q0
lemma hY:H 687868521 (B 3775) 5:=Y (M':=687868521) (A':=(B 4094)) [(11,27),(5,24),(3,6)] (a3 (b7 k5)) Y4
lemma Ua:O 46892321515 (B 3759) 9 []:=e6 Un (F (c9 (a2 (b7 k5)) C4) (F Y7 (F Y8 (F hU (F C6 a1))))) Re
lemma Ub:O 46892321515 (B 3773) 9 [1056964608]:=e6 Uo (F (c9 (a3 (b5 k5)) w7) (F (c9 (a2 (b5 k5)) D4) (F (a6 3773 (a5 C7)) (F (a6 3773 (a5 C8)) (F (c9 (a3 (c1 k5)) Y5) a1))))) Rf
lemma Uc:O 46892321515 (B 3774) 9 [4032,1056964608]:=e6 Up (F Y9 a1) Rg
lemma Ud:O 46892321515 (B 3775) 9 [63,4032,1056964608]:=e6 Uq (F w7 (F (a6 3775 (a5 C8)) (F (a6 3775 (a5 Z0)) (F (a6 3775 (a5 Z1)) (F C4 (F hX (F (a6 3775 (a5 C7)) (F (a6 3775 (a5 Z2)) (F hY (F (a6 3775 (a5 k3)) a1)))))))))) Rh
lemma Ue:O 46892321515 (B 3775) 9 [4032,1056964608]:=f6 63 (a2 (c1 k5)) Uc Ud
lemma Uf:O 46892321515 (B 3775) 9 [1056964608]:=f6 4032 (a3 (b9 p4)) Ub Ue
lemma Ug:O 46892321515 (B 3775) 9 []:=f6 1056964608 (a2 (b9 p4)) Ua Uf
lemma D0:H 46892321515 (B 3775) 9:=q2 Ug
lemma hZ:H 46892497600 (B 4079) 9:=Y (M':=46892321515) (A':=(B 3775)) [(27,30),(3,31),(0,25),(9,35),(7,5),(6,29),(5,17),(3,15),(1,13),(0,12)] (a3 (b7 p4)) D0
lemma iA:H 45097159338 (B 4094) 6:=Y (M':=44023417449) (A':=(B 4094)) [(30,31),(6,7),(0,1)] (a2 (b7 p4)) g1
lemma iB:H 37580963875 G 3:=Y (M':=715) (A':=G) [(9,35),(7,31),(6,30),(3,5)] (a3 (b5 p4)) s0
lemma iC:H 11811160075 G 3:=Y (M':=715) (A':=G) [(9,33),(7,31),(6,30)] (a2 (b5 p4)) s0
lemma Z3:H 46170901227 (B 4094) 7:=b3 dO (F iA (F g1 (F (a6 4094 (a5 s0)) (F (a6 4094 (a5 iB)) (F (a6 4094 (a5 iC)) a1))))) fO
lemma iD:H 29444124672 (B 4063) 7:=Y (M':=46170901227) (A':=(B 4094)) [(34,1),(1,0),(3,5),(7,6),(7,9),(6,11),(5,31),(3,30),(1,33),(0,35),(11,28),(9,27),(7,25),(6,24),(5,16),(3,15),(1,13),(0,12)] (a3 (c1 p4)) Z3
lemma iE:H 38168309760 (B 4063) 6:=Y (M':=44023417449) (A':=(B 4094)) [(31,3),(6,11),(5,30),(3,33),(0,35),(11,29),(9,25),(6,24),(5,17),(3,13),(0,12)] (a2 (c1 p4)) g1
lemma iF:H 44711283305 G 6:=Y (M':=721423083) (A':=G) [(1,7),(25,35),(11,24),(7,33),(5,27),(1,30),(0,9)] (a3 (b9 p5)) k8
lemma Z4:H 46170901227 G 6:=Y (M':=453097152) (A':=G) [(12,13),(12,16),(16,15),(13,35),(15,33),(12,31),(16,30),(16,11),(15,5),(13,3),(12,1),(11,24),(1,0),(0,25),(3,28),(5,27),(5,6),(3,7),(1,10),(0,9)] (a2 (b9 p5)) q0
lemma iG:H 45097159338 G 5:=Y (M':=184550091) (A':=G) [(0,3),(3,35),(1,33),(0,31),(0,24),(1,25),(3,27),(0,11),(0,6),(3,7),(1,9),(0,5)] (a3 (b7 p5)) k3
lemma iH:H 45801802368 G 5:=Y (M':=184550091) (A':=G) [(1,6),(0,35),(0,24),(9,25),(7,27),(6,33),(3,31),(1,29),(0,11)] (a2 (b7 p5)) k3
lemma D1:H 46892321515 G 8:=b3 dP (F C7 (F C8 (F k8 (F iF (F Z2 (F Z4 (F iG (F Z0 (F Z1 (F iH (F Y1 (F k3 a1)))))))))))) fP
lemma Z5:H 46892497600 G 8:=Y (M':=46892321515) (A':=G) [(5,17),(3,15),(1,13),(0,12)] (a3 (b5 p5)) D1
lemma Z6:H 55616683200 G 8:=Y (M':=46892321515) (A':=G) [(33,34),(27,28),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] (a2 (b5 p5)) D1
lemma iI:H 29444124672 G 6:=Y (M':=453097152) (A':=G) [(10,34),(9,33),(7,31),(6,30)] (a3 (c1 p5)) q0
lemma iJ:H 55616474304 G 6:=Y (M':=721423083) (A':=G) [(0,1),(3,5),(1,7),(7,35),(0,9),(11,24),(0,25),(9,34),(7,27),(6,29),(5,31),(3,30),(1,28),(0,10)] (a2 (c1 p5)) k8
lemma Z7:H 2795 G 4:=b3 dQ (F s0 a1) fQ
lemma iK:H 237120 G 4:=Y (M':=2795) (A':=G) [(11,7),(11,5),(9,1),(9,0),(7,17),(6,3),(5,16),(3,15),(1,12),(0,10)] (a3 (b9 p6)) Z7
lemma iL:H 241280 G 4:=Y (M':=2795) (A':=G) [(11,7),(7,6),(11,5),(9,1),(9,0),(7,3),(6,17),(5,16),(3,15),(1,13),(0,10)] (a2 (b9 p6)) Z7
lemma iM:H 112320 G 4:=b3 dR (F s1 (F Y0 a1)) fR
lemma iN:H 44711451200 G 6:=Y (M':=721423083) (A':=G) [(1,7),(1,5),(25,35),(1,27),(1,3),(11,24),(9,0),(7,33),(5,30),(3,17),(1,15),(0,12)] (a3 (b7 p6)) k8
lemma Uh:O 64340868800 (B 4079) 9 []:=e6 Ur (F hZ a1) Ri
lemma Ui:O 64340868800 (B 4063) 9 [1056964608]:=e6 Us (F iD (F iE a1)) Rj
lemma Uj:O 64340868800 G 9 [67645734912,1056964608]:=e6 Ut (F Z5 (F Z6 (F q0 (F iI (F iJ (F iK (F iL (F iM (F iN a1))))))))) Rk
lemma Uk:O 64340868800 G 9 [1056964608]:=f6 67645734912 (a2 (b7 p6)) Ui Uj
lemma Ul:O 64340868800 G 9 []:=f6 1056964608 (a3 (b5 p6)) Uh Uk
lemma iO:H 64340868800 G 9:=q2 Ul
lemma iP:H 46892497643 G 9:=Y (M':=64340868800) (A':=G) [(5,13),(5,3),(5,17),(25,35),(17,28),(3,1),(3,16),(13,34),(11,24),(10,0),(0,12),(7,30),(5,27),(3,15),(1,33),(0,9)] (a2 (b5 p6)) iO
lemma iQ:H 45097331328 (B 4091) 6:=Y (M':=44023417449) (A':=(B 4094)) [(30,31),(5,3),(3,0),(0,6),(6,17),(5,15),(3,13),(0,7)] (a3 (c1 p6)) g1
lemma iR:H 184595136 (B 3583) 6:=Y (M':=44023417449) (A':=(B 4094)) [(27,25),(27,5),(25,35),(24,11),(11,3),(5,33),(3,9),(11,15),(9,0),(0,30),(5,13),(3,12),(0,7)] (a2 (c1 p6)) g1
lemma iS:H 11995754496 (B 3583) 6:=Y (M':=44023417449) (A':=(B 4094)) [(31,0),(31,30),(30,6),(6,5),(0,35),(6,11),(5,3),(3,33),(0,9),(11,27),(9,25),(6,24),(5,15),(3,13),(0,12)] (a3 (b9 p7)) g1
lemma iT:H 44023585344 (B 4091) 6:=Y (M':=44023417449) (A':=(B 4094)) [(5,17),(3,15),(0,12)] (a2 (b9 p7)) g1
lemma D2:H 63250108090 G 8:=Y (M':=453097179) (A':=G) [(25,13),(13,7),(25,27),(1,3),(27,15),(25,9),(7,35),(3,34),(15,33),(13,31),(9,29),(7,24),(1,0),(9,12),(7,6),(6,11),(0,28),(3,16),(1,10),(0,5)] (a3 (b7 p7)) q1
lemma D3:H 62277267130 G 8:=Y (M':=453097179) (A':=G) [(25,1),(25,13),(1,35),(13,34),(25,33),(7,31),(13,27),(13,9),(9,17),(7,24),(1,0),(9,12),(7,6),(6,11),(0,28),(3,16),(1,10),(0,5)] (a2 (b7 p7)) q1
lemma Z8:H 855850176 G 6:=Y (M':=721423083) (A':=G) [(27,28),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] (a3 (b5 p7)) k8
lemma iU:H 318768339 G 4:=Y (M':=10750569) (A':=G) [(6,11),(11,28),(9,25),(6,24),(11,10),(10,0),(9,7),(7,3),(6,5),(5,4),(4,18),(3,1),(1,21),(0,23)] (a2 (b5 p7)) y6
lemma Z9:H 855641331 G 5:=b3 dS (F iU a1) fS
lemma iV:H 855850227 G 7:=b3 dT (F Z8 (F Y2 (F Z9 a1))) fT
lemma Zg:H 956538489 G 7:=b3 Vs (F X8 (F y4 a1)) Xm
lemma Zh:H 721599168 G 6:=Y (M':=721423083) (A':=G) [(5,17),(3,15),(1,13),(0,12)] (a3 (c1 p7)) k8
lemma Zi:H 973082298 G 6:=Y (M':=237177) (A':=G) [(17,29),(16,28),(15,27),(12,25),(6,7),(0,1)] (a2 (c1 p7)) y4
lemma Zj:H 241338 G 6:=Y (M':=237177) (A':=G) [(12,13),(6,7),(0,1)] (a3 (b9 m9)) y4
lemma T6:H 990101243 G 9:=b3 Vt (F q1 (F iV (F Zg (F Zh (F Zi (F Z8 (F Zj (F k8 (F Z9 a1))))))))) Xn
lemma T7:H 62159822457 G 9:=Y (M':=990101243) (A':=G) [(1,13),(1,7),(25,35),(17,27),(13,34),(11,24),(9,12),(7,33),(5,28),(3,16),(1,30),(0,10)] (a2 (b9 m9)) T6
lemma Zk:H 11995709451 (B 3583) 6:=Y (M':=44023417449) (A':=(B 4094)) [(31,0),(31,30),(30,6),(6,5),(0,35),(6,11),(11,27),(0,25),(6,24),(5,1),(1,33),(0,9)] (a3 (b7 m9)) g1
lemma Zl:H 184550091 (B 3583) 6:=Y (M':=44023417449) (A':=(B 4094)) [(27,25),(27,5),(25,35),(24,11),(11,7),(7,30),(5,1),(1,33),(0,9)] (a2 (b7 m9)) g1
lemma Zm:H 11995755200 (B 3583) 7:=Y (M':=46170901227) (A':=(B 4094)) [(27,5),(5,35),(5,11),(1,33),(11,25),(9,0),(7,30),(5,24),(3,15),(1,13),(0,12)] (a3 (b5 m9)) Z3
lemma Zn:H 46892497600 (B 2047) 9:=Y (M':=46892321515) (A':=(B 3775)) [(5,30),(3,31),(1,33),(0,35),(11,24),(9,25),(7,27),(6,29),(5,17),(3,15),(1,13),(0,12)] (a2 (b5 m9)) D0
lemma B5:H 61203521145 G 8:=Y (M':=453097179) (A':=G) [(25,1),(25,13),(1,35),(13,34),(25,33),(7,30),(13,27),(13,17),(7,24),(9,12),(7,11),(1,28),(3,16),(1,5),(0,10)] (a3 (c1 m9)) q1
lemma Zo:H 38168166435 (B 2047) 6:=Y (M':=44023417449) (A':=(B 4094)) [(31,30),(30,6),(6,5),(0,35),(6,11),(11,29),(0,25),(6,24),(5,3),(3,1),(1,33),(0,9)] (a2 (c1 m9)) g1
lemma Zp:H 54761041971 G 6:=Y (M':=112347) (A':=G) [(9,7),(7,6),(6,15),(15,35),(10,34),(9,31),(7,30),(6,17),(3,5)] (a3 (b9 n0)) y5
lemma Zq:H 46171077312 G 6:=Y (M':=453097152) (A':=G) [(12,13),(12,16),(13,15),(15,35),(16,33),(12,31),(13,30),(16,6),(16,17),(15,7),(13,10),(12,9),(10,24),(10,11),(9,25),(7,28),(6,27)] (a2 (b9 n0)) q0
lemma Zr:H 54761045184 G 6:=Y (M':=453097152) (A':=G) [(12,13),(13,16),(12,15),(16,35),(15,34),(13,31),(12,30),(15,6),(16,7),(15,17),(13,10),(12,9),(9,24),(10,25),(9,11),(7,28),(6,27)] (a3 (b7 n0)) q0
lemma Zs:H 28991139867 G 6:=Y (M':=112347) (A':=G) [(10,34),(9,33),(7,31),(6,30)] (a2 (b7 n0)) y5
lemma T8:H 63351013115 G 9:=b3 Vu (F B5 (F D3 (F Zp (F Zq (F Z4 (F y5 (F Zr (F Zs a1)))))))) Xo
lemma Zt:H 29444126427 G 9:=Y (M':=63351013115) (A':=G) [(28,5),(5,35),(5,11),(17,27),(13,33),(11,25),(9,12),(7,30),(5,24),(3,16),(1,34),(0,10)] (a3 (b5 n0)) T8
lemma Zu:H 55616679987 G 8:=Y (M':=453097179) (A':=G) [(9,10),(10,7),(9,6),(7,27),(27,35),(6,15),(15,34),(10,31),(9,30),(7,29),(6,17),(3,5)] (a2 (b5 n0)) q1
lemma Ik:O 64340868859 (B 4031) 11 []:=e6 Ob (F gV (F (a6 4031 (a5 q1)) (F (a6 4031 (a5 Y3)) (F hI (F hJ a1))))) Hj
lemma Il:O 64340868859 (B 3579) 11 [1090785345]:=e6 Oc (F (a6 3579 (a5 iP)) (F (c9 (a3 (c1 n0)) iQ) (F (c9 (a2 (c1 n0)) iR) (F (c9 (a3 (b9 n1)) iS) (F (c9 (a2 (b9 n1)) iT) a1))))) Hk
lemma Im:O 64340868859 (B 3583) 11 [258048,1090785345]:=e6 Od (F (a6 3583 (a5 D2)) (F (a6 3583 (a5 D3)) (F (a6 3583 (a5 T7)) (F Zk (F Zl (F Zm a1)))))) Hl
lemma In:O 64340868859 (B 3583) 11 [1090785345]:=f6 258048 (a3 (b7 n1)) Il Im
lemma Io:O 64340868859 (B 2047) 11 [8726282760,1090785345]:=e6 Oe (F Zn (F (a6 2047 (a5 D2)) (F (a6 2047 (a5 T6)) (F (a6 2047 (a5 B5)) (F Zo a1))))) Hm
lemma Ip:O 64340868859 G 11 [34905131040,8726282760,1090785345]:=e6 Of (F Zt (F Zu (F D2 (F q1 (F Z6 (F D3 (F T7 (F Y3 (F T8 (F Z5 (F D1 (F B5 a1)))))))))))) Hn
lemma Iq:O 64340868859 G 11 [8726282760,1090785345]:=f6 34905131040 (a2 (b7 n1)) Io Ip
lemma Ir:O 64340868859 G 11 [1090785345]:=f6 8726282760 (a3 (b5 n1)) In Iq
lemma Is:O 64340868859 G 11 []:=f6 1090785345 (a2 (b5 n1)) Ik Ir
lemma e2:H 64340868859 G 11:=q2 Is
lemma g0:H 67612438462 G 11:=Y (M':=64340868859) (A':=G) [(30,32),(24,26),(12,14),(6,8),(0,2)] (a3 (c1 n1)) e2
lemma y1:H 44034165353 (B 4023) 7:=b3 Vv (F (a6 4023 (a5 k7)) a1) Xp
lemma Zv:H 45108169386 (B 3959) 7:=Y (M':=44034165353) (A':=(B 4023)) [(30,31),(18,19),(6,7),(0,1)] (a2 (c1 n1)) y1
lemma Zw:H 45812812416 (B 3959) 7:=Y (M':=44034165353) (A':=(B 4023)) [(30,31),(5,3),(5,0),(3,18),(18,29),(0,6),(6,27),(5,25),(3,19),(0,7)] (a3 (b9 n2)) y1
lemma T9:H 11998593035 G 6:=Y (M':=61203287673) (A':=G) [(31,27),(31,30),(30,6),(27,5),(5,35),(5,11),(0,4),(6,34),(5,10),(11,25),(10,24),(0,21),(6,19),(5,18),(4,1),(1,33),(0,9)] (a2 (b9 n2)) m1
lemma B6:H 187433675 G 6:=Y (M':=61203287673) (A':=G) [(27,25),(27,24),(27,21),(27,5),(25,35),(24,11),(21,4),(11,34),(11,19),(10,18),(5,30),(5,7),(4,1),(1,33),(0,9)] (a3 (b7 n2)) m1
lemma U0:H 38177341475 G 6:=Y (M':=61203287673) (A':=G) [(31,30),(30,6),(29,5),(0,35),(0,11),(0,4),(6,34),(4,10),(11,25),(10,24),(0,23),(6,19),(5,3),(4,18),(3,1),(1,33),(0,9)] (a2 (b7 n2)) m1
lemma B7:H 187433664 (B 3767) 5:=b3 Vw (F (a6 3767 (a5 C5)) a1) Xq
lemma r4:H 187433675 (B 3767) 7:=b3 Vx (F B7 a1) Xr
lemma Zx:H 44034165353 (B 2039) 7:=Y (M':=187433675) (A':=(B 3767)) [(0,1),(1,35),(0,33),(3,30),(18,19),(19,23),(18,21),(3,24),(0,25),(3,11),(1,27),(1,6),(3,7),(1,5),(0,9)] (a3 (b5 n2)) r4
lemma Zy:H 38177341440 (B 3767) 5:=Y (M':=187433664) (A':=(B 3767)) [(25,27),(25,24),(27,35),(25,9),(24,6),(6,19),(19,31),(19,21),(9,30),(7,29),(6,23)] (a2 (b5 n2)) B7
lemma U1:H 46903593664 (B 3767) 8:=b3 Vy (F B7 (F Zy a1)) Xs
lemma Zz:H 732695275 (B 2039) 8:=Y (M':=46903593664) (A':=(B 3767)) [(3,1),(5,0),(19,21),(18,23),(11,24),(9,25),(7,27),(6,29),(5,30),(3,31),(1,33),(0,35)] (a3 (c1 n2)) U1
lemma aA:H 38177341475 (B 2039) 7:=Y (M':=44034165353) (A':=(B 4023)) [(31,3),(9,11),(6,29),(6,21),(18,23),(11,25),(9,24),(6,19),(5,30),(3,1),(1,33),(0,35)] (a2 (c1 n2)) y1
lemma aB:H 45812812416 (B 2039) 7:=Y (M':=187433675) (A':=(B 3767)) [(3,6),(0,35),(1,18),(19,21),(18,33),(0,24),(9,25),(7,27),(6,31),(3,29),(1,23),(0,11)] (a3 (b9 n3)) r4
lemma aC:H 187433675 (B 4023) 7:=Y (M':=187433675) (A':=(B 3767)) [] (a2 (b9 n3)) r4
lemma aD:H 46903593664 (B 4023) 8:=Y (M':=46903593664) (A':=(B 3767)) [] (a3 (b7 n3)) U1
lemma aE:H 38177341475 (B 4023) 7:=Y (M':=187433675) (A':=(B 3767)) [(9,7),(9,6),(7,27),(27,35),(6,21),(21,31),(9,30),(7,29),(6,23),(3,5)] (a2 (b7 n3)) r4
lemma aF:H 45812812416 G 6:=Y (M':=61203287673) (A':=G) [(31,3),(29,6),(6,30),(6,0),(0,10),(3,34),(3,4),(10,27),(9,35),(0,5),(6,25),(5,23),(4,21),(3,19),(0,7)] (a3 (b5 n3)) m1
lemma aG:H 45108169386 G 6:=Y (M':=61203287673) (A':=G) [(31,3),(3,23),(23,10),(10,34),(10,21),(9,35),(4,5),(5,19),(5,6),(4,7),(3,30),(0,1)] (a2 (b5 n3)) m1
lemma aH:H 44034165353 G 6:=Y (M':=61203287673) (A':=G) [(23,10),(10,34),(10,21),(9,35),(5,6),(4,18),(3,30)] (a3 (c1 n3)) m1
lemma aI:H 715655808 G 4:=Y (M':=10750569) (A':=G) [(11,9),(9,18),(9,21),(18,29),(11,5),(9,0),(0,3),(6,27),(5,25),(3,19),(0,7)] (a2 (c1 n3)) y6
lemma U2:H 732695275 G 7:=b3 Vz (F k8 (F B6 (F aI (F y6 a1)))) Xt
lemma aJ:H 46903593664 G 7:=Y (M':=732695275) (A':=G) [(1,3),(0,5),(19,21),(18,23),(11,24),(9,25),(7,27),(6,29),(5,35),(3,33),(1,31),(0,30)] (a3 (b9 n4)) U2
lemma aK:H 187478720 G 6:=Y (M':=61203287673) (A':=G) [(27,25),(27,24),(27,21),(27,5),(25,35),(24,11),(21,4),(11,34),(5,3),(4,33),(3,9),(11,19),(10,18),(9,0),(0,30),(5,15),(4,13),(3,12),(0,7)] (a2 (b9 n4)) m1
lemma aL:H 323826880 G 6:=Y (M':=61203287673) (A':=G) [(28,25),(28,24),(28,22),(28,5),(25,35),(24,11),(22,4),(11,34),(5,10),(5,3),(4,33),(3,9),(11,19),(10,0),(9,18),(0,30),(5,16),(4,13),(3,12),(0,7)] (a3 (b7 n4)) m1
lemma aM:H 460175040 G 7:=b3 Wa (F q0 (F aK (F aL a1))) Xu
lemma aN:H 46903590955 G 7:=Y (M':=460175040) (A':=G) [(10,7),(9,6),(7,28),(28,35),(6,22),(22,33),(10,31),(9,30),(7,29),(6,23),(10,5),(9,3),(7,1),(6,0),(5,16),(3,15),(1,13),(0,12)] (a2 (b7 n4)) aM
lemma It:O 46903593707 (B 3959) 10 []:=e6 Og (F Zv (F Zw (F (a6 3959 (a5 T9)) (F (a6 3959 (a5 B6)) (F (a6 3959 (a5 U0)) a1))))) Ho
lemma Iu:O 46903593707 (B 2039) 10 [2181570690]:=e6 Oh (F Zx (F Zz (F aA (F aB a1)))) Hp
lemma Iv:O 46903593707 (B 4023) 10 [34905131040,2181570690]:=e6 Oi (F aC (F y1 (F aD (F aE a1)))) Hq
lemma Iw:O 46903593707 (B 4087) 10 [1090785345,34905131040,2181570690]:=e6 Oj (F (a6 4087 (a5 aF)) (F (a6 4087 (a5 T9)) (F (a6 4087 (a5 aG)) (F (a6 4087 (a5 B6)) (F (a6 4087 (a5 aH)) (F (a6 4087 (a5 U2)) (F (a6 4087 (a5 aJ)) (F (a6 4087 (a5 aN)) (F (a6 4087 (a5 U0)) a1))))))))) Hr
lemma Ix:O 46903593707 (B 4087) 10 [34905131040,2181570690]:=f6 1090785345 (a3 (b5 n4)) Iv Iw
lemma Iy:O 46903593707 (B 4087) 10 [2181570690]:=f6 34905131040 (a2 (b5 n4)) Iu Ix
lemma Iz:O 46903593707 (B 4087) 10 []:=f6 2181570690 (a3 (c1 n4)) It Iy
lemma w5:H 46903593707 (B 4087) 10:=q2 Iz
lemma u5:H 50176125824 (B 4087) 10:=Y (M':=46903593707) (A':=(B 4087)) [(30,32),(24,26),(18,20),(5,3),(3,0),(0,6),(6,17),(5,15),(3,14),(1,13),(0,8)] (a2 (c1 n4)) w5
lemma aO:H 58902408576 (B 4087) 10:=Y (M':=46903593707) (A':=(B 4087)) [(33,34),(30,32),(27,28),(24,26),(21,22),(18,20),(5,3),(5,0),(3,1),(1,9),(9,17),(0,6),(6,16),(5,14),(3,13),(1,10),(0,8)] (a3 (b9 n5)) w5
lemma aP:H 170601 (B 1727) 8:=b3 Wb a1 Xv
lemma B8:H 104025 (B 3773) 7:=b3 Wc (F (a6 3773 (a5 s1)) a1) Xw
lemma aQ:H 26843648025 (B 3743) 7:=Y (M':=104025) (A':=(B 3773)) [(10,34),(9,33),(6,30)] (a2 (b9 n5)) B8
lemma aR:H 52613550129 (B 3743) 7:=Y (M':=104025) (A':=(B 3773)) [(9,6),(6,15),(15,35),(10,34),(9,30),(6,17),(3,5)] (a3 (b7 n5)) B8
lemma B9:H 44023585344 (B 3775) 6:=Y (M':=44023417449) (A':=(B 4094)) [(3,30),(9,35),(6,5),(5,17),(3,15),(0,12)] (a2 (b7 n5)) g1
lemma y2:H 104025 (B 3775) 6:=Y (M':=104025) (A':=(B 4093)) [(9,12),(3,16),(0,10)] (a3 (b5 n5)) e4
lemma C0:H 26843648025 (B 3775) 6:=Y (M':=104025) (A':=(B 4093)) [(12,9),(0,34),(9,33),(6,30),(3,16),(0,10)] (a2 (b5 n5)) e4
lemma aS:H 52613553216 (B 3771) 7:=Y (M':=44023585344) (A':=(B 3771)) [(33,34),(15,16),(9,10)] (a3 (c1 n5)) C9
lemma U3:H 52613553216 (B 3775) 6:=Y (M':=44023417449) (A':=(B 4094)) [(33,34),(9,3),(9,6),(6,30),(3,0),(0,35),(9,17),(6,5),(5,16),(3,12),(0,10)] (a2 (c1 n5)) g1
lemma aT:H 203840 G 3:=Y (M':=2665) (A':=G) [(11,6),(6,9),(11,5),(9,17),(6,3),(5,16),(3,12),(0,10)] (a3 (b9 n6)) k7
lemma y3:H 203889 (B 4093) 5:=b3 Wd (F (a6 4093 (a5 aT)) a1) Xx
lemma aU:H 10750569 (B 4094) 5:=b3 We (F (a6 4094 (a5 k7)) a1) Xy
lemma aV:H 52613352561 (B 3775) 5:=Y (M':=10750569) (A':=(B 4094)) [(9,35),(21,34),(3,30),(9,23),(9,10),(5,6),(3,18),(3,4)] (a2 (b9 n6)) aU
lemma aW:H 52613553265 (B 3773) 8:=b3 Wf (F (c9 (a3 (b7 n6)) U3) (F (c9 (a2 (b7 n6)) y3) (F (c9 (a3 (b5 n6)) aV) a1))) Xz
lemma U4:H 52613550129 (B 3775) 6:=Y (M':=104025) (A':=(B 4093)) [(12,6),(6,15),(15,35),(12,9),(0,34),(9,30),(6,17),(3,16),(3,5),(0,10)] (a2 (b5 n6)) e4
lemma Ja:O 61203521145 (B 1727) 10 []:=e6 Ok (F aP a1) Hs
lemma Jb:O 61203521145 (B 3743) 10 [34905131040]:=e6 Ol (F aQ (F aR (F (c9 (a3 (c1 n6)) B9) (F (c9 (a2 (c1 n6)) w7) a1)))) Ht
lemma Jc:O 61203521145 (B 3771) 10 [67645734912,34905131040]:=e6 Om (F (c9 (a3 (b9 n7)) y2) (F C9 (F (c9 (a2 (b9 n7)) C0) (F aS a1)))) Hu
lemma Jd:O 61203521145 (B 3773) 10 [258048,67645734912,34905131040]:=e6 On (F B8 (F aW (F (c9 (a3 (b5 k5)) w7) (F (c9 (a3 (b7 n7)) B9) a1)))) Hv
lemma Je:O 61203521145 (B 3774) 10 [4032,258048,67645734912,34905131040]:=e6 Oo (F (c9 (a2 (b7 n7)) C0) (F (c9 (a3 (b5 n7)) y2) (F Y9 (F (c9 (a2 (b5 n7)) U4) a1)))) Hw
lemma Jf:O 61203521145 (B 3775) 10 [63,4032,258048,67645734912,34905131040]:=e6 Op (F C0 (F y2 (F U3 (F B9 (F w7 (F U4 a1)))))) Hx
lemma Jg:O 61203521145 (B 3775) 10 [4032,258048,67645734912,34905131040]:=f6 63 (a3 (c1 n7)) Je Jf
lemma Jh:O 61203521145 (B 3775) 10 [258048,67645734912,34905131040]:=f6 4032 (a2 (c1 n7)) Jd Jg
lemma Ji:O 61203521145 (B 3775) 10 [67645734912,34905131040]:=f6 258048 (a3 (b9 n8)) Jc Jh
lemma Jj:O 61203521145 (B 3775) 10 [34905131040]:=f6 67645734912 (a2 (b9 n8)) Jb Ji
lemma Gb:O 61203521145 (B 3775) 10 []:=f6 34905131040 (a3 (b7 n8)) Ja Jj
lemma u6:H 61203521145 (B 3775) 10:=q2 Gb
lemma aX:H 55616474304 (B 3759) 7:=Y (M':=46892321472) (A':=(B 3759)) [(33,34),(27,28),(9,10)] (a2 (b7 n8)) Y7
lemma aY:H 53435433009 (B 3775) 5:=Y (M':=203889) (A':=(B 4093)) [(12,6),(6,17),(0,5),(6,11),(17,35),(5,34),(12,30),(11,29),(0,28),(6,24),(5,16),(0,10)] (a3 (b5 n8)) y3
lemma U5:H 53435436145 (B 3759) 7:=b3 Wg (F (c9 (a2 (b5 n8)) aY) a1) Ya
lemma aZ:H 318768320 G 3:=Y (M':=2665) (A':=G) [(6,11),(11,28),(9,25),(0,3),(6,5),(5,24),(3,10),(0,7)] (a3 (c1 n8)) k7
lemma U6:H 318768339 (B 3759) 5:=b3 Wh (F (a6 3759 (a5 aZ)) a1) Yb
lemma bA:H 20719861779 (B 3759) 5:=Y (M':=318768339) (A':=(B 3759)) [(10,34),(7,31),(6,30)] (a2 (c1 n8)) U6
lemma bB:H 20719862976 (B 3759) 5:=Y (M':=11995710144) (A':=(B 3759)) [(33,34),(27,28),(9,10)] (a3 (b9 l7)) Y6
lemma bC:H 55616474355 (B 3759) 9:=b3 Wi (F aX (F U5 (F Y8 (F bA (F U6 (F bB a1)))))) Yc
lemma bD:H 58888031670 (B 3759) 9:=Y (M':=55616474355) (A':=(B 3759)) [(30,32),(24,26),(6,8),(0,2)] (a2 (b9 l7)) bC
lemma bE:H 50164067200 (B 3775) 9:=Y (M':=46892321515) (A':=(B 3775)) [(30,32),(24,26),(5,3),(3,0),(0,6),(6,17),(5,15),(3,14),(1,13),(0,8)] (a3 (b7 l7)) D0
lemma U7:H 419432025 (B 3775) 5:=Y (M':=203889) (A':=(B 4093)) [(5,17),(17,28),(5,27),(11,24),(11,9),(9,12),(5,3),(3,16),(0,10)] (a2 (b7 l7)) y3
lemma bF:H 419534400 (B 3775) 5:=Y (M':=170601) (A':=(B 4093)) [(5,11),(17,28),(15,3),(11,27),(9,12),(9,0),(5,24),(3,16),(0,10)] (a3 (b5 l7)) C2
lemma U8:H 419534425 (B 3759) 8:=b3 Wj (F (c9 (a2 (b5 l7)) U7) (F (c9 (a3 (c1 l7)) bF) a1)) Yd
lemma bG:H 426088025 (B 3759) 9:=b3 Wk (F U8 a1) Ye
lemma bH:H 27269632025 (B 3759) 9:=Y (M':=426088025) (A':=(B 3759)) [(10,34),(9,33),(6,30)] (a2 (c1 l7)) bG
lemma bI:H 27262976025 (B 3775) 5:=Y (M':=203889) (A':=(B 4093)) [(12,6),(6,5),(0,17),(6,11),(17,34),(5,33),(12,30),(11,28),(0,27),(6,24),(5,3),(3,16),(0,10)] (a3 (b9 n9)) y3
lemma bJ:H 62159588985 (B 3759) 9:=b3 Wl (F U5 (F (c9 (a2 (b7 k5)) C4) (F (c9 (a2 (b9 n9)) bI) (F (c9 (a2 (b5 l7)) U7) a1)))) Yf
lemma bK:H 453097179 (B 3759) 9:=b3 Wm (F U8 a1) Yg
lemma bL:H 503441310 (B 3759) 9:=Y (M':=453097179) (A':=(B 3759)) [(24,26),(12,14),(6,8),(0,2)] (a3 (b7 n9)) bK
lemma bM:H 55630052544 (B 4087) 10:=Y (M':=46903593707) (A':=(B 4087)) [(33,34),(27,28),(21,22),(5,3),(3,1),(1,0),(0,9),(9,17),(5,16),(3,13),(1,12),(0,10)] (a2 (b7 n9)) w5
lemma bN:H 50175937454 (B 4087) 10:=Y (M':=46903593707) (A':=(B 4087)) [(30,32),(24,26),(18,20),(6,8),(0,2)] (a3 (b5 n9)) w5
lemma bO:H 323826880 (B 3767) 7:=Y (M':=187433675) (A':=(B 3767)) [(27,28),(21,22),(3,1),(1,0),(0,9),(9,16),(3,13),(1,12),(0,10)] (a2 (b5 n9)) r4
lemma bP:H 187478720 (B 3767) 7:=Y (M':=187433675) (A':=(B 3767)) [(3,15),(1,13),(0,12)] (a3 (c1 n9)) r4
lemma bQ:H 6657625 (B 3775) 6:=b3 Wn (F y2 a1) Yh
lemma U9:H 460175067 (B 3767) 10:=b3 Wo (F bO (F bP (F r4 (F (c9 (a2 (c1 n9)) bQ) a1)))) Yi
lemma bR:H 29451202587 (B 3767) 10:=Y (M':=460175067) (A':=(B 3767)) [(10,34),(9,33),(7,31),(6,30)] (a3 (b9 o1)) U9
lemma bS:H 64424759100 (B 3775) 10:=Y (M':=61203521145) (A':=(B 3775)) [(30,32),(12,14),(6,8),(0,2)] (a2 (b9 o1)) u6
lemma bT:H 46903769792 (B 4087) 10:=Y (M':=46903593707) (A':=(B 4087)) [(5,17),(3,15),(1,13),(0,12)] (a3 (b7 o1)) w5
lemma Rv:O 68719476735 (B 2015) 13 (B 2015):=b2 Lw (F (a6 2015 (a5 g0)) a1) Pa
lemma Rw:O 68719476735 (B 2031) 13 (B 2031):=b2 Lx (F (a6 2031 (a5 g0)) a1) Pb
lemma Rx:O 68719476735 (B 2039) 13 (B 2039):=b2 Ly (F (c9 (a2 (b7 o1)) u5) a1) Pc
lemma Ry:O 68719476735 (B 2043) 13 (B 2043):=b2 Lz (F (a6 2043 (a5 e2)) a1) Pd
lemma Rz:O 68719476735 (B 2045) 13 (B 2045):=b2 Ma (F (a6 2045 (a5 g0)) a1) Pe
lemma Sa:O 68719476735 (B 2046) 13 (B 2046):=b2 Mb (F (a6 2046 (a5 e2)) a1) Pf
lemma Sb:O 68719476735 (B 2047) 13 (B 2047):=b2 Mc (F (a6 2047 (a5 g0)) a1) Pg
lemma Sc:O 68719476735 (B 3039) 13 (B 3039):=b2 Md (F (a6 3039 (a5 e2)) a1) Ph
lemma Sd:O 68719476735 (B 3055) 13 (B 3055):=b2 Me (F (a6 3055 (a5 e2)) a1) Pi
lemma Se:O 68719476735 (B 3063) 13 (B 3063):=b2 Mf (F (c9 (a3 (b5 o1)) aO) a1) Pj
lemma Sf:O 68719476735 (B 3067) 13 (B 3067):=b2 Mg (F (a6 3067 (a5 g0)) a1) Pk
lemma Sg:O 68719476735 (B 3069) 13 (B 3069):=b2 Mh (F (a6 3069 (a5 e2)) a1) Pl
lemma Sh:O 68719476735 (B 3070) 13 (B 3070):=b2 Mi (F (a6 3070 (a5 e2)) a1) Pm
lemma Si:O 68719476735 (B 3071) 13 (B 3071):=b2 Mj (F (a6 3071 (a5 g0)) a1) Pn
lemma Sj:O 68719476735 (B 3551) 13 (B 3551):=b2 Mk (F (a6 3551 (a5 e2)) a1) Po
lemma Sk:O 68719476735 (B 3567) 13 (B 3567):=b2 Ml (F (a6 3567 (a5 e2)) a1) Pp
lemma Sl:O 68719476735 (B 3575) 13 (B 3575):=b2 Mm (F (c9 (a2 (b5 o1)) u5) a1) Pq
lemma Sm:O 68719476735 (B 3579) 13 (B 3579):=b2 Mn (F (a6 3579 (a5 e2)) a1) Pr
lemma Sn:O 68719476735 (B 3581) 13 (B 3581):=b2 Mo (F (a6 3581 (a5 e2)) a1) Ps
lemma So:O 68719476735 (B 3582) 13 (B 3582):=b2 Mp (F (a6 3582 (a5 g0)) a1) Pt
lemma Sp:O 68719476735 (B 3583) 13 (B 3583):=b2 Mq (F (a6 3583 (a5 e2)) a1) Pu
lemma Sq:O 68719476735 (B 3743) 13 (B 3743):=b2 Mr (F (c9 (a3 (c1 o1)) u6) a1) Pv
lemma Sr:O 68719476735 (B 3759) 13 (B 3759):=b2 Ms (F bD (F (c9 (a2 (c1 o1)) bE) (F bH (F bJ (F bL a1))))) Pw
lemma Ss:O 68719476735 (B 3767) 13 (B 3767):=b2 Mt (F (c9 (a3 (b9 o3)) u6) (F (c9 (a2 (b9 o3)) u5) (F (c9 (a3 (b7 o3)) bM) (F (c9 (a2 (b7 o3)) bN) (F U9 (F bR a1)))))) Px
lemma Su:O 68719476735 (B 3771) 13 (B 3771):=b2 Mu (F (c9 (a3 (b5 o3)) u6) a1) Py
lemma Sv:O 68719476735 (B 3773) 13 (B 3773):=b2 Mv (F (c9 (a2 (b5 o3)) u6) a1) Pz
lemma Sw:O 68719476735 (B 3774) 13 (B 3774):=b2 Mw (F (c9 (a3 (c1 o3)) bS) a1) Qa
lemma Sx:O 68719476735 (B 3775) 13 (B 3775):=b2 Mx (F u6 a1) Qb
lemma Sy:O 68719476735 (B 3807) 13 (B 3807):=b2 My (F (a6 3807 (a5 g0)) a1) Qc
lemma Sz:O 68719476735 (B 3823) 13 (B 3823):=b2 Mz (F (a6 3823 (a5 g0)) a1) Qd
lemma Ta:O 68719476735 (B 3831) 13 (B 3831):=b2 Na (F (c9 (a2 (c1 o3)) u5) a1) Qe
lemma Tb:O 68719476735 (B 3835) 13 (B 3835):=b2 Nb (F (a6 3835 (a5 g0)) a1) Qf
lemma Tc:O 68719476735 (B 3837) 13 (B 3837):=b2 Nc (F (a6 3837 (a5 g0)) a1) Qg
lemma Td:O 68719476735 (B 3838) 13 (B 3838):=b2 Nd (F (a6 3838 (a5 g0)) a1) Qh
lemma Te:O 68719476735 (B 3839) 13 (B 3839):=b2 Nf (F (a6 3839 (a5 g0)) a1) Qi
lemma Tf:O 68719476735 (B 3935) 13 (B 3935):=b2 Ng (F (a6 3935 (a5 e2)) a1) Qj
lemma Tg:O 68719476735 (B 3951) 13 (B 3951):=b2 Nh (F (a6 3951 (a5 e2)) a1) Qk
lemma Th:O 68719476735 (B 3959) 13 (B 3959):=b2 Ni (F (c9 (a3 H2) u5) a1) Ql
lemma Ti:O 68719476735 (B 3963) 13 (B 3963):=b2 Nj (F (a6 3963 (a5 e2)) a1) Qm
lemma Tj:O 68719476735 (B 3965) 13 (B 3965):=b2 Nk (F (a6 3965 (a5 e2)) a1) Qn
lemma Tk:O 68719476735 (B 3966) 13 (B 3966):=b2 Nl (F (a6 3966 (a5 e2)) a1) Qo
lemma Tl:O 68719476735 (B 3967) 13 (B 3967):=b2 Nm (F (a6 3967 (a5 g0)) a1) Qp
lemma Tm:O 68719476735 (B 3999) 13 (B 3999):=b2 Nn (F (a6 3999 (a5 e2)) a1) Qq
lemma Tn:O 68719476735 (B 4015) 13 (B 4015):=b2 No (F (a6 4015 (a5 e2)) a1) Qr
lemma To:O 68719476735 (B 4023) 13 (B 4023):=b2 Np (F (c9 (a2 H2) bT) a1) Qs
lemma Tp:O 68719476735 (B 4027) 13 (B 4027):=b2 Nq (F (a6 4027 (a5 e2)) a1) Qt
lemma Tq:O 68719476735 (B 4029) 13 (B 4029):=b2 Nr (F (a6 4029 (a5 e2)) a1) Qu
lemma Tr:O 68719476735 (B 4030) 13 (B 4030):=b2 Ns (F (a6 4030 (a5 e2)) a1) Qv
lemma Ts:O 68719476735 (B 4031) 13 (B 4031):=b2 Nt (F (a6 4031 (a5 e2)) a1) Qw
lemma Tt:O 68719476735 (B 4063) 13 (B 4063):=b2 Nu (F (a6 4063 (a5 e2)) a1) Qx
lemma Tu:O 68719476735 (B 4079) 13 (B 4079):=b2 Nv (F (a6 4079 (a5 e2)) a1) Qy
lemma Tv:O 68719476735 (B 4087) 13 (B 4087):=b2 Nw (F u5 a1) Qz
lemma Tw:O 68719476735 (B 4091) 13 (B 4091):=b2 Nx (F (a6 4091 (a5 e2)) a1) Ra
lemma Tx:O 68719476735 (B 4093) 13 (B 4093):=b2 Ny (F (a6 4093 (a5 e2)) a1) Rb
lemma Ty:O 68719476735 (B 4094) 13 (B 4094):=b2 Nz (F (a6 4094 (a5 g0)) a1) Rc
lemma Tz:O 68719476735 (B 4095) 13 (B 4095):=b2 Oa (F g0 a1) Rd
abbrev H0:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3743,3759,3767,3771,3773,3774,3775,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Fj:List E:=U 68719476735 8539834856 [] G
abbrev Ev:List (List E):=Fj.sublists.filter (fun l=>d5 68719476735 [] l&&V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:Ev.all (fun l=>H0.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cr:G.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Aw {m:ℕ} (h:O 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g5 (a9 68719476735) (d0 68719476735) 8539834856 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cr x (F8 G m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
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
theorem Em
  (every:∀ m ∈ H0,O 68719476735 (B m) 13 (B m)):x3 68719476735 13:=by
 apply a5
 apply q2
 have chk:Z 68719476735 8539834856 60179641879 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cw (z6 (A:=G) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Ef l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Aw (every m hm) zs hz hp
lemma Eh:x3 68719476735 13:=Em (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Rv (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Rw (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Rx (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ry (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Rz (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sa (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sb (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sc (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sd (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Se (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sf (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sg (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sh (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Si (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sj (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sk (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sl (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sm (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sn (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) So (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sp (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sq (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sr (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ss (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Su (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sv (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sw (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sx (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sy (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Sz (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ta (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tb (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tc (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Td (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Te (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tf (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tg (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Th (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ti (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tj (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tk (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tl (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tm (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tn (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) To (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tp (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tq (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tr (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ts (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tt (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tu (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tv (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tw (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tx (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ty (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Tz a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,B0 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8539834856:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d8 d2 (C1 d2) (c4 l9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Fq i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c4 l9 i=0
      . exact Or.inl hx0
      . by_cases hx1:c4 l9 i=d2
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ej J6 (Nat.le_of_not_lt h))
 have hfin:c4 (w2 C.gates l9) C.output=e3:=by
  rw [← Fp,c4,Et,List.map_map]
  congr 1;unfold l9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter i0).length<=(if true then 1 else 0):=by
  rw [← An C]
  exact hnc
 have hb:=F6 (Eu C.gates hF z5.1 z5.2.1 true 12 l9 (C1 d2) hnc' J6 Oy hinv C.output hfin) hs
 rw [← z5.2.2] at hb
 exact Eh hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Uu (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (8539834856:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124869__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def B2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[5,11]⟩,⟨.or,[4,9]⟩,⟨.or,[10,12]⟩,⟨.or,[11,13]⟩,⟨.or,[1,5]⟩,⟨.or,[7,16]⟩,⟨.and,[2,10]⟩,⟨.or,[13,14]⟩,⟨.and,[17,19]⟩,⟨.or,[15,16]⟩,⟨.or,[3,20]⟩,⟨.or,[18,21]⟩,⟨.not,[22]⟩,⟨.and,[23,24]⟩],25⟩
theorem Um:PEqualNP.MetaComplexity.FanInTwo B2:=by
 intro g hg
 simp only [B2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124869__k14_aux
open PEqualNP.Outside.V_meta_124869__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124869__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨B2, Um, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Uu C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
