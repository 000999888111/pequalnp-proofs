import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124795__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Ru (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def El (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ru bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i1:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',El bop uop s z s'/\i1 zs s'
variable {bop uop goal}
theorem k0 {zs:List α} {s:Finset α} (h:i1 bop uop goal zs s) :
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
theorem D1 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal zs s):∃ w ∈ s,D w:=by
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
  {zs:List α} {s:Finset α} (h:i1 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k0 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def r6:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\r6 xs ys)
 | _,_=>False
lemma Bp (pfx:List ℕ) {xs ys:List ℕ} (h:r6 xs ys) :
  r6 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Cq:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ r6 ys xs:=by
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
theorem x3 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem A7 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Y {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Dr {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem u0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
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
lemma e6 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d6 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma r9 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g4 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma x1 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g1 (x:ℕ):a7 x 0=x % 64:=by rw [x1];simp
lemma g0 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [x1,x1,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m0 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma u8 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma D4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [g1] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g0] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g1,g1,g1,hmod]
    | succ l=>rw [g0,g0,g0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma f9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64<=x % 64:=by simpa [g1] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [g0] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64<=a % 64:=by simpa [g1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g1,g1,g1,hmod]
  | succ l=>rw [g0,g0,g0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def j0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j0 K rest
lemma q1:∀ (L x:ℕ),x < 64^L ->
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
    | zero=>rw [g1];exact h0
    | succ l=>rw [g0];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma D7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j0
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g0]
     have hdiv:((32+K - p.2)+64*j0 K rest)/64=j0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma t9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma A8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma A3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Cs {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cd {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cj {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ct {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cv {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma p6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c8 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma x4 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma g6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma u7 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma E0 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d8 M' av (a&&&M')) (hb:d8 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g2] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g2];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [g6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma E1 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d8 M' av (a&&&M')) (hz:z ∈ c8 M a) :
  d8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c8 M' a'):=by
 simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [u7 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma h6 (M' w:ℕ):c4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c4;simp
end MaskOps
section Encoding
def l5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l5 l
theorem z9 (l:List Bool) (i:ℕ):(l5 l).testBit i=l.getD i false:=by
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
def e9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l5 (pairs.map fun pq=>w.testBit pq.1)
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l5 (pairs.map fun pq=>w.testBit pq.2)
lemma E8 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma h8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e9,z9,E8]
lemma h7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f1,z9,E8]
lemma Em (pairs:List (ℕ×ℕ)) (a b:ℕ):e9 pairs (a&&&b)=e9 pairs a&&&e9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,h8,h8,h8]
 split_ifs <;> simp
lemma Gu (pairs:List (ℕ×ℕ)) (a b:ℕ):e9 pairs (a|||b)=e9 pairs a|||e9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,h8,h8,h8]
 split_ifs <;> simp
lemma Ej (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,h7,h7,h7]
 split_ifs <;> simp
lemma Gr (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,h7,h7,h7]
 split_ifs <;> simp
lemma En {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e9 pairs (M^^^a)=(2^pairs.length - 1)^^^e9 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h8,h8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ek {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h7,h7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma F1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j2 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j2,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure l7 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d0 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def w4 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem j6 (n:ℕ) (f:ℕ->Bool):d0 n f=f n:=by cases n <;> rfl
theorem Rt {α:Type} (n:ℕ) (f:ℕ->α):w4 n f=f n:=by cases n <;> rfl
def b9 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e8 (x y:Bool):b9 x y=(x||y):=by cases x <;> rfl
def p4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def q0 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Eq (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):p4 ls a b s=true:=by
 unfold p4;simp only [g4]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Eb (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):q0 ls a s=true:=by
 unfold q0;simp only [g4]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c6 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c6 d w) ih) ws
theorem p8 (d:Bool):a9 d []=0:=rfl
theorem g7 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(c6 d w)|||a9 d ws:=rfl
theorem F5 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [p8]
 | cons x xs ih=>simp [g7,ih,Nat.or_assoc]
theorem w9 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(c6 d w).testBit r):=by
 induction ws with
 | nil=>simp [p8]
 | cons w ws ih=>simp [g7,ih]
def q4 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b4 sA=>Nat.beq (Nat.lor b4 sA) m60)
  (fun w tl ih =>
   w4 (Nat.land w.hi w.s1) (fun wA =>
   w4 (a9 true tl) (fun suf =>
   fun b4 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d0 (Nat.lor b4 w.s0) (fun r1 =>
      d0 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (b9
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b4 s1) (Nat.beq (Nat.lor (Nat.lor b4 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b4 s1) (Nat.beq (Nat.lor (Nat.lor b4 s1) suf) m60))
        (Nat.beq r1 b4))))
     true (Nat.beq (Nat.lor b4 sA) m60))))
  ws
def q7 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (q4 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def B5 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gv (z:ℕ) (ws:List E):B5 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B5 z xs) true (Nat.beq z x.tt)=_
  rw [g4,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i3 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (B5 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem E9 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i3 cell z ws=true:=by
 unfold i3;simp only [g4,Gv]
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
def v6 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K4 (xs:List E):∀ acc k,v6 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change v6 xs (x::acc) k=_;rw [ih];simp
def i5 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem F9 (target:ℕ) (ws:List E):i5 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [i5];rfl
  | cons _ _=>simp [i5]
def j3 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b9 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b9 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def p9 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b9 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d0 (Nat.land a.tt b.tt) fun ab =>
     d0 (Nat.lor a.tt b.tt) fun aob =>
      b9 (Nat.beq a.tt target)
      (b9 (Nat.beq b.tt target)
      (b9 (Nat.beq ab target)
      (b9 (Nat.beq aob target)
      (b9 (Nat.beq ab ngoal)
      (b9 (Nat.beq aob ngoal)
       (d0 (Nat.xor cell a.tt) fun na =>
       d0 (Nat.xor cell b.tt) fun nb =>
        b9 (Nat.beq (Nat.land na b.tt) target)
        (b9 (Nat.beq (Nat.lor na b.tt) target)
        (b9 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d0 (Nat.land a.tt b.tt) fun ab =>
      d0 (Nat.lor a.tt b.tt) fun aob =>
       b9 (Nat.beq a.tt target)
       (b9 (Nat.beq b.tt target)
       (b9 (Nat.beq c.tt target)
       (b9 (Nat.beq (Nat.land ab c.tt) target)
       (b9 (Nat.beq (Nat.lor aob c.tt) target)
       (b9 (Nat.beq (Nat.lor ab c.tt) target)
       (b9 (Nat.beq (Nat.land aob c.tt) target)
       (b9 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b9 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b9 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def t4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K1 (ws:List E):t4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change t4 _+1=_+1;rw [ih]
def r4 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (q7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def Q8 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d0 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d0 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d0 (Nat.xor zlo zhi) fun zs1 =>
  d0 (Nat.land zlo zs1) fun zs0 =>
  d0 (Nat.lor (Nat.lor pmCut (a9 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  v6 mid post fun m=>v6 pre m fun r =>
   b9
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (r4 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (b9
    (Bool.rec (motive:=fun _=>Bool) false
     (d0 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (r4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (b9
    (Bool.rec (motive:=fun _=>Bool) false
     (d0 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (r4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d0 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (r4 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def Q9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d0 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d0 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d0 (Nat.lor x y) fun zc =>
 d0 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q8 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d0 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q9 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (p4 ls a.tt b.tt tt)
def x6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d0 (c6 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (t0 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (t0 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def v4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d0 (c6 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (x6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def i6 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def n5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List l7 :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dh (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  r4 m60 chkT chkS next ls pz c=(n5 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold r4 n5;simp only [g4]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases q7 m60 c <;> simp
def i4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List l7 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !p4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i3 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then n5 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then n5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then n5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then n5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List l7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c6 d b
  let r:=i6 pre mid post
  i4 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  i4 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m4 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def h9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c6 d a
  m4 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  h9 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma z8 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  t0 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (i4 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (i6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold t0 Q9 Q8 i4 i6
 simp only [j6,g4,K4,e8,Dh]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases p4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i3 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          z8,hd,Bool.and_assoc]
 . cases p4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i3 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          z8,hd,Bool.and_assoc]
theorem Dq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   x6 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m4 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d0 (c6 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (x6 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (t0 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (t0 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [j6,g4,g4,ih,J9,J9]
  simp only [m4,List.any_append]
  cases (i4 cell m60 guard d maxNext sz ls pz ws a b sa (c6 d b) pmCut (i6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (i4 cell m60 guard d maxNext sz ls pz ws a b sa (c6 d b) pmCut (i6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   v4 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (h9 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d0 (c6 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (v4 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (x6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [j6,g4,ih,Dq]
  simp only [h9,List.any_append]
  cases (m4 cell m60 guard d maxNext sz ls pz ws a (c6 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def N (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def U (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (N l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then q7 m60 l else true)
end FastEval
section Soundness
def v2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure b5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e9 pairs w.tt
 hhi:w.hi=f1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:v2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:v2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) :
  v2 w.c lanes.length (fun l=>c4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ p6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,u8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=A8 ha1 hb1
 refine ⟨h1,fun he=>(h6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma l9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,h8,h7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,h8,h7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma u5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,h8,h7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ft {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b5 M pairs lanes a) (hb:b5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b5 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Em]
 . rw [ha.hhi,hb.hhi,Ej]
 . refine ⟨p6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [u8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=A8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g2]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨t9 ha.hb.1,fun l hl=>?_⟩
   rw [m0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=A3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g2,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Mh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b5 M pairs lanes a) (hb:b5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b5 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gu]
 . rw [ha.hhi,hb.hhi,Gr]
 . refine ⟨t9 ha.ha.1,fun l hl=>?_⟩
   rw [m0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=A3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨p6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [u8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=A8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m1 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Fu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,En (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Ek (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h8,h7]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [u7 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [u7 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Bs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b5 M pairs lanes a) (hb:b5 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m0,u8]
 . exact Cd h1 h2 h3 h4
 . exact Cj h1 h2 h3 h4
lemma Ee (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ew (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma q6 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ds (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma q3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:i1 (b2 M) (c8 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [w9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=D1 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ee M pairs[r].1 pairs[r].2) (Ew M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [u5 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [u5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma q2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:i1 (b2 M) (c8 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=k0 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [w9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=z4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (q6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [l9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [l9 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bh {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i1 (b2 M) (c8 M) target zs s->s.card=zs.length ->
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
  have htcard:=k0 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
       ⟨hpr.2.1,hpr.2.2.2⟩ (q6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases q6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases q6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ds M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
     ⟨hpr.2.1,hpr.2.2.2⟩ (q6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma x2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b5 M pairs lanes w)
  (R S:Finset ℕ) (b4 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b4.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b4.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b4 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d6,d6]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,w9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [u5 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [u5 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c6 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c6 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [u5 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b5 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b4 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b4.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b4.testBit r=false/\sA.testBit r=false) ->
   q4 (2^pairs.length - 1) ws b4 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b4 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b4 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S b4 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (w4 (Nat.land w.hi w.s1) (fun wA=>w4 (a9 true rest) (fun suf =>
   fun b4 sA=>Bool.rec (d0 (Nat.lor b4 w.s0) (fun r1=>d0 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (b9
     (Bool.rec false (q4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (q4 (2^pairs.length - 1) rest b4 s1) (Nat.beq (Nat.lor (Nat.lor b4 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (q4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (q4 (2^pairs.length - 1) rest b4 s1) (Nat.beq (Nat.lor (Nat.lor b4 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b4))))
    true (Nat.beq (Nat.lor b4 sA) (2^pairs.length - 1))))) b4 sA=true
  simp only [Rt,j6,g4]
  by_cases hdone:Nat.beq (Nat.lor b4 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b4 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d6,Nat.testBit_lor,l9 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b4.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d6,Nat.testBit_lor,e6,w7 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b4 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d6,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b4.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d6,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d6,Nat.testBit_lor,e6,w7 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b4 w.s0) b4=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b4 w.s0=b4:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b4.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d6,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d6,Nat.testBit_lor,e6,w7 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=x2 rest hwf_r (R.erase w.tt) (S.erase w.tt) b4 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b4 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b4 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d6,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d6,Nat.testBit_lor,e6,w7 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=x2 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b4 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b4 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e8,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=x2 rest hwf_r R (S.erase w.tt) b4 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b4 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=x2 rest hwf_r (R.erase w.tt) S (Nat.lor b4 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b4 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma y9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:i1 (b2 M) (c8 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  q7 (2^pairs.length - 1) ws=true:=by
 unfold q7;rw [g4]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k0 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=q2 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bh hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bo ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma E4 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i1 (b2 M) (c8 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j3 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u0 hnd h
  simp [j3,e8,ha]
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
     . rcases hz.1 with he | he <;> simp [j3,e8,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j3,e8,Bool.or_eq_true,Nat.beq_eq,e6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j3,e8,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=u0 hnd hs'
    simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j3,e8,hx,hae]
lemma E5 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i1 (b2 M) (c8 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  p9 M target (M^^^target) ws=true:=by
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
 . have hr1:=E4 hnd h h1
   cases ws with
   | nil=>simp [j3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [p9,j3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j3,e8,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [p9,j6,e8,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j3] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k0 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨d7,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp [p9,e8,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [p9,j6,e8,Bool.or_eq_true,Nat.beq_eq,e6,d6,r9]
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
         simp only [p9,j6,e8,Bool.or_eq_true,Nat.beq_eq,e6,d6]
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
def d1 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Bw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d1 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d1]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k3 hwf_w).2 l hl
  simp only [d1,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d1 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Bu {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:l7),
   (c ∈ i4 cell m60 guard d maxNext sz ls pz ws a b (c6 d a) (c6 d b)
      (Nat.lor accCut (a9 d l1)) (i6 pre (l1.reverse++acc) post) post false \/
    c ∈ i4 cell m60 guard d maxNext sz ls pz ws a b (c6 d a) (c6 d b)
      (Nat.lor accCut (a9 d l1)) (i6 pre (l1.reverse++acc) post) post true) ->
   c ∈ m4 cell m60 guard d maxNext sz ls pz ws a (c6 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m4,List.mem_append,List.reverse_nil,p8,d6,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c6 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,g7,d6,Nat.or_assoc] using hc
lemma Bv {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:l7),
   (c ∈ i4 cell m60 guard d maxNext sz ls pz ws a b (c6 d a) (c6 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (i6 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ i4 cell m60 guard d maxNext sz ls pz ws a b (c6 d a) (c6 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (i6 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ h9 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,h9,List.mem_append,List.reverse_nil,p8,d6,Nat.or_zero] at hc ⊢
  left;exact Bu l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,h9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c6 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,g7,d6,Nat.or_assoc] using hc
lemma F0 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d1 l1 l=d1 l2 l :=
 (hp.map _).sum_eq
def g9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*g9 tt rest
def h5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*h5 tt rest
lemma Bx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v2 (g9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [g9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold g9
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*g9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [g0]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*g9 tt rest)/64 =
       g9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma By (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v2 (h5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [h5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h5
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h5 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [g0]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h5 tt rest)/64 =
       h5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w) (hlen:ws.length<=63) :
  N ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (N ws) l=d1 ws l/\d1 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [N,d1,x1],by simp [d1]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k3 hwf_w
  have hadd:=D4 lanes.length w.c (N rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+N rest) l=a7 w.c l+d1 rest l /\
   a7 w.c l+d1 rest l<=rest.length+1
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
def G8:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g3 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,G8 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e0:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g3 bop uop false s z s'/\e0 nb zs s') \/
   (nb=true/\∃ s',g3 bop uop true s z s'/\e0 false zs s')
variable {bop uop goal}
theorem F2 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d9 bop uop goal nb k av) (hle:k<=n) :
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
theorem w8 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d9 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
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
theorem D3 {u:ℕ} {av0 av:Finset α} (h:e1 bop uop false u av0 av) :
  e1 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem D9 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e1 bop uop (!nb) u av0 av) (hb:d9 bop uop goal nb m av) :
  d9 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e1 bop uop used u av0 av->d9 bop uop goal nb' m av ->
   d9 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=w8 hb hr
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
theorem D2 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e1 bop uop used u av0 av) :
  e1 bop uop used (u+1) av0 av:=Or.inl h
theorem D5 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e1 bop uop used u av0 av)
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
theorem D6 {u:ℕ} {av0 av:Finset α} (h:e1 bop uop false u av0 av)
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
theorem Bb {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e1 bop uop used u av0 s) (hs:g3 bop uop false s z s') :
  e1 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact y7 (D5 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Bc {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e1 bop uop false u av0 s) (hs:g3 bop uop true s z s') :
  e1 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact y7 (D6 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem y8 {zs:List α} {s:Finset α} (h:e0 bop uop goal false zs s) :
  e0 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem g5 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e0 bop uop goal nb zs s):i1 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Ba {zs:List α} {s:Finset α}
  (h:e0 bop uop goal false zs s):i1 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem E2 {nb:Bool} {k:ℕ} {av:Finset α} (h:d9 bop uop goal nb k av) :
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
theorem Bg {nb:Bool} {zs:List α} {s:Finset α} (h:e0 bop uop goal nb zs s) :
  d9 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,w8 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,w8 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def u6 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,G8 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f8:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',u6 bop uop false ls s z s'/\f8 nb z zs s') \/
   (nb=true/\∃ s',u6 bop uop true ls s z s'/\f8 false z zs s')
def i8:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g3 bop uop false s0 z sm/\i8 used zs sm s) \/
   (used=true/\∃ sm,g3 bop uop true s0 z sm/\i8 false zs sm s)
variable {bop uop goal}
theorem j9 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:f8 bop uop goal nb ls zs s):e0 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cb {u1 u2:Bool} {s0 s1 d7:Finset ℕ} {z1 z2:ℕ}
  (h1:g3 bop uop u1 s0 z1 s1) (h2:g3 bop uop u2 s1 z2 d7)
  (hnot:¬ u6 bop uop u2 z1 s1 z2 d7) :
  (∃ s' ⊆ s0,g3 bop uop u1 s' z1 d7) \/
  (z2 < z1/\∃ sm,g3 bop uop u2 s0 z2 sm/\g3 bop uop u1 sm z1 d7):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,i7,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,i7,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ i7:=by
  have hm:z1 ∈ A2 ∪ i7:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=i7.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 i7
 have hr2_eq:i7=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Cc {u1 u2:Bool} {p:List ℕ} {s0 s1 d7:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:i8 bop uop u1 p s0 s1) (h2:g3 bop uop u2 s1 z d7) :
  i8 bop uop (u1||u2) (p++[z]) s0 d7:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨d7,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,d7,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Az {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:i8 bop uop used p s0 s1) (h2:e0 bop uop goal nb q s1) :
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
lemma Bi {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:i8 bop uop used p s0 s) :
  e1 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 d7:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e1 bop uop u_pre u av0 s1->i8 bop uop u_rem p s1 d7 ->
   e1 bop uop (u_pre||u_rem) (u+p.length) av0 d7:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 d7 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 d7 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Bb hr hst
     have res:=ih (u+1) u_pre u_rem sm d7 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Bc hr hst
     have res:=ih (u+1) true false sm d7 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Bf {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:i8 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   i8 bop uop u_pre L s0 s_prev/\g3 bop uop u1 s_prev z1 s:=by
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
lemma Br {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e0 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e0 bop uop goal true ys s')->¬ r6 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   i8 bop uop used pfx s0 s ->
   e0 bop uop goal (!used) sfx s ->
   f8 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g3 bop uop u2 s z2 s_next ->
    e0 bop uop goal (!(used||u2)) sfx s_next ->
    u6 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    f8 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:u6 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Bf hreach
     rcases Cb hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e1 bop uop u_pre prev_rev.reverse.length av0 s' :=
        y7 (Bi hs0 hr_prev) hs'sub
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
        simpa [Nat.add_comm] using Bg htr_short
       have hinv_u:e1 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d9 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        D9 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=E2 hb_all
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
        Az (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:r6 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Bp prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':i8 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Cc hdisj2 hreach hst2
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
theorem Ce {k:ℕ} {av0:Finset ℕ} (h:d9 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,f8 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=E2 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e0 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e0 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e0 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Cq t (fun xs=>∃ s ⊆ av0,e0 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Br hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Bd {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e0 (b2 M) (c8 M) target nb zs s ->
   (∀ w ∈ s,d8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c4 M' w=true)).card<=zs.length /\
    d9 (b2 M') (c8 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c4 M' target=false:=by
   cases h:c4 M' target
   . rfl
   . rcases (h6 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c4 M' w=true)=∅:=by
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
    have hcard_s:(s.filter (fun w=>c4 M' w=true)).card <=
      (rest.filter (fun w=>c4 M' w=true)).card +
      (if c4 M' a=true then 1 else 0)+(if c4 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c4 M' w=true))
      (rest.filter (fun w=>c4 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c4 M' w=true)).card <=
       (if c4 M' a=true then 1 else 0)+(if c4 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c4 M' w=true)).card =
      (rest.filter (fun w=>c4 M' w=true)).card+(if c4 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c4 M' a=true->c4 M' b=true->c4 M' z=true:=by
     intro hfa hfb
     rw [h6] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g2]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [g6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c4 M' a=true\/c4 M' b=true\/c4 M' z=true
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (h6 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g2,h0];left;simp
           . rw [g6,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [g6,h1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (h6 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g2,h0];left;simp
           . rw [g6,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g2,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [g6,h1,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (h6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c4 M' a <;> cases hfb:c4 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c4 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c4 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c4 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases E0 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:c4 M' z=c4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,h6,h6,u7 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c4 M' w=true)).card <=
      (rest.filter (fun w=>c4 M' w=true)).card+(if c4 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c4 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c4 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c4 M' w=true)).card =
      (rest.filter (fun w=>c4 M' w=true)).card+(if c4 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c4 M' a=true
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases (h6 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,z3 hb'⟩
    . rcases E1 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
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
lemma E7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:e0 (b2 M) (c8 M) target false zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 have hm:=Ba h
 apply Nat.eq_of_testBit_eq;intro r
 rw [w9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=D1 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (q6 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [l9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [l9 (hwf w hw)] at hwr;simp [hr] at hwr
def j5 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b9 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b9 (Nat.beq a.tt target)
    (b9 (Nat.beq b.tt target)
    (b9 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d0 (Nat.land a.tt b.tt) fun ab =>
      d0 (Nat.lor a.tt b.tt) fun aob =>
       b9 (Nat.beq a.tt target)
       (b9 (Nat.beq b.tt target)
       (b9 (Nat.beq c.tt target)
       (b9 (Nat.beq (Nat.land ab c.tt) target)
       (b9 (Nat.beq (Nat.lor aob c.tt) target)
       (b9 (Nat.beq (Nat.lor ab c.tt) target)
       (b9 (Nat.beq (Nat.land aob c.tt) target)
       (b9 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b9 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b9 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma D8 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e0 (b2 M) (c8 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j5 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u0 hnd h
  simp [j5,ha]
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
     . rcases hz.1 with he | he <;> simp [j5,e8,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j5,e8,Bool.or_eq_true,Nat.beq_eq,e6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j5,e8,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Ca {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e0 (b2 M) (c8 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v0 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=D8 hnd h h1
   cases ws with
   | nil=>simp [j5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [j5,v0] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j5,e8,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v0,e8,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [j5] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨d7,⟨A2,i7,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 i7={target} at htl2
        have hz2_nr2:z2 ∉ i7:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:i7=∅:=by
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
         . exact x4 M u v ▸ hz2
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
          simp only [v0,e8,Bool.or_eq_true,Nat.beq_eq,e6,d6]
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
         have h3:=E5 hnd hsub ht0 ht1 (g5 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def Q6 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d0 (Nat.xor m60 a.lo) fun zlo =>
  d0 (Nat.xor m60 a.hi) fun zhi =>
  d0 (Nat.land a.hi a.s1) fun zs0 =>
  d0 (Nat.lor (Nat.lor preCut0 (a9 false post)) zs0) fun baseZ0 =>
  v6 pre post fun r =>
   b9
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d0 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def Q7 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d0 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q6 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d0 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q7 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (q0 ls a.tt tt)
def B4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (x7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def p7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List l7 :=
 let tt:=Nat.xor cell a.tt
 if !q0 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i3 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a9 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def p3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  p7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  p3 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Ev (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  x7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (p7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold x7 Q7 Q6 p7
 simp only [j6,g4,K4,e8]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases q0 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i3 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,z8,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Eu (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   B4 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (p3 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (B4 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (x7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [g4,ih,Ev]
  simp only [p3,List.any_append]
  cases (p7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Cr {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:l7),
   c ∈ p7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a9 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ p3 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,p8,d6,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,p3,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,g7,c6,d6,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def A9 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d0 (t4 ws) fun sz =>
  b9 (i5 target ws) (v4 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def B2 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d0 (t4 ws) fun sz =>
  d0 (Nat.succ nk) fun maxNext =>
   b9 (i5 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (b9 (v4 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (B4 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (v4 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a9 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def r3 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>i5 target ws,fun _ _ ws=>i5 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j3 target ngoal ws,fun _ _ ws=>j5 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>p9 cell target ngoal ws,fun _ _ ws=>v0 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (B2 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          A9 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def T (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (r3 cell target ngoal m60 guard k).2
  (r3 cell target ngoal m60 guard k).1
  nb ls pz ws
def j4 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=t4 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a9 false st0.ws) m60 then
    (h9 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (h9 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (p3 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (h9 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem G4 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  T cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (i5 target st0.ws||(j4 cell m60 guard (k+2) st0).any
    (fun s=>T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold T j4
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change A9 cell target m60 guard (k+2) (r3 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold A9
   simp only [j6,e8,G2,List.any_map,Function.comp_def]
 . unfold T j4
   simp only [hnb,↓reduceIte]
   change B2 cell target m60 guard (k+2)
    (r3 cell target ngoal m60 guard (k+2)).1
    (r3 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B2
   simp only [j6,e8,g4,G2,Eu]
   congr 1
   cases Nat.beq (t4 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a9 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem E6 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!i5 target s.ws)=true)
  (h2:(L.flatMap (j4 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [G4]
 have hng:i5 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(j4 cell m60 guard (k+2) s).any (fun c=>T cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (j4 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i0 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e1 (b2 M_l) (c8 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d8 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d1 ws l=32+u+k
lemma u4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (b2 p.1) (c8 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (hinv:i0 nb avM_fn lanes k pz ws)
  (htr:e0 (b2 M) (c8 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 lanes.length=f6 lanes.length:=by
 rw [q1 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bd hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=D9 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (F2 hb_all (by omega))
 have hfc:=Bw hnd hwf hl
 omega
lemma Bj {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b5 M pairs lanes a) (hwf_b:b5 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i0 nb avM_fn lanes (k+1) pz ws)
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
  i0 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k3 hwf_a
 have hbc_bl:=k3 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=t9 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact p6 (p6 hwf_a.ha.1 hwf_b.ha.1) (t9 hwf_a.hb.1)
  . exact p6 (t9 hwf_a.ha.1) (p6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m0,u8]
  . exact Ct h1 h2 h3 h4
  . exact Cv h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m0]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (A3 h1 h2).1
 have hadd:=D4 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=f9 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Bs hwf_a hwf_b isOr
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
    e1 (b2 M_l) (c8 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d8 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d1 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d1 ws l=a7 a.c l+a7 b.c l+d1 r l:=by
   rw [F0 hperm l];simp only [d1,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d1 (nw::r) l=a7 nw.c l+d1 r l:=by
   simp only [d1,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases E0 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,D2 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m0,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,D5 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m0,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (h6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g2,h0];left;simp
         . rw [g6,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [g6,h1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (h6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g2,h0];left;simp
         . rw [g6,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g2,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [g6,h1,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Cs hca1 hcb1).2 hone
      rw [m0] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=f9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d1 (nw::b::r) l=a7 b.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=f9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d1 (nw::a::r) l=a7 a.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=f9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=f9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d1 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bm {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b5 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c8 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i0 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i0 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k3 hwf_a
 have hsub0:=f9 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e1 (b2 M_l) (c8 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d8 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d1 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d1 ws l=a7 a.c l+d1 r l:=by
   rw [F0 hperm l];simp only [d1,List.map_cons,List.sum_cons]
  have hsum_nwr:d1 (nw::r) l=a7 a.c l+d1 r l:=by
   simp only [d1,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases E1 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,D3 (D2 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,D6 hr_av ha' hz',?_,by omega⟩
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
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,u7 (hL_sub _ hmem)]
     rcases (h6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,D3 hr_av,?_,by omega⟩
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
 . have hsa:=f9 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d1 (nw::a::r) l=a7 a.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Df {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (b2 p.1) (c8 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (hinv:i0 nb avM_fn lanes (k+3) pz ws)
  (hpor:f8 (b2 M) (c8 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ j4 M (2^pairs.length - 1) (f6 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b5 M pairs lanes w) /\
    i0 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    f8 (b2 M) (c8 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=j9 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=u0 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (q1 lanes.length pz hinv.1).mp (u4 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f6 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=j9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k0 (g5 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ n5 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold n5;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=y9 hp hnc hwfc (hfc ▸ g5 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=q2 hp hnc hwfc (hfc ▸ g5 htl_tr) hle' (hT rfl)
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
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a9 d cws=m60) ->
      ∃ c ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b5 M pairs lanes w) /\
        i0 nb avM_fn lanes (k+2) c.pz c.ws /\
        f8 (b2 M) (c8 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:b5 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b5 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b5 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:i3 M z ws=true :=
      E9 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:p4 ls a.tt b.tt z=true:=Eq ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b5 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Ft hwf_a hwf_b
      . subst hz_eq;exact Mh hwf_a hwf_b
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
     have hli:=Bj (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b5 M pairs lanes w) /\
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
     have hstep_inv':i0 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=u4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [q1 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(q1 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=k3 hwf_a;have hbc_bl:=k3 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a7 pz0 j:=by
       intro j hj
       have hrel:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a7 nw.c j<=1:=((k3 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=f9 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=f9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=f9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=f9 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,F5,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws a b (c6 d a) (c6 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (i6 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:i6 (l0.reverse++[]) l1.reverse post=r:=by simp [i6,r,List.append_assoc]
      rw [hr_of]
      unfold i4
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':p4 ls a.tt b.tt z=true:=hpor_b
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
        c6 d nw|||a9 d r:=by
       rw [hbase_cut,d6,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c6 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,g7] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c6 d nw|||a9 d r) (c6 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [g7,g7] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c6 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c6 d nw|||a9 d r) (c6 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [g7,g7] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c6 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Bv l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold j4;simp only [K1]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60 :=
       fun _ _ hwfc hfc=>E7 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x4 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact q2 hp hnc hwfc (hfc ▸ g5 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x4 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=q2 hp hnd hwf (g5 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=A6 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>q3 hp hwfc (hfc ▸ g5 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (x4 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>q3 hp hwfc (hfc ▸ g5 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=j9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k0 (g5 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i3 M z ws=true :=
     E9 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:q0 ls a.tt z=true:=Eb ls a.tt z (by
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
    have hwf_a:b5 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b5 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b5 M pairs lanes nw:=by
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
    have hli:=Bm (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,b5 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=u4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [q1 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(q1 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k3 hwf_a
       have hsa:=f9 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a9 false cws=m60:=E7 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)=a9 false r:=by
     simp [r,F5]
    have hun:⟨z,cpz,cws⟩ ∈ p7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 false l0)) r post:=by
     unfold p7
     have hpor':q0 ls a.tt (Nat.xor M a.tt)=true:=by simpa [r9,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i3 M (Nat.xor M a.tt) ws=true:=by simpa [r9,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)) (Nat.land a.hi a.s1)=c6 false nw|||a9 false r:=by
      rw [hbase_cut0,d6,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c6 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,g7] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c6 false nw|||a9 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [g7,g7] at hcut0;simp only [c6] at hcut0
        change (nw.s0|||a9 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a9 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ p3 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ p3 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Cr l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold j4;simp only [K1,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Cl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (b2 p.1) (c8 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b5 M pairs lanes w) ->
   i0 nb avM_fn lanes k pz ws ->
   f8 (b2 M) (c8 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   T M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=u0 hnd hpor
  cases nb <;> simp [T,r3,F9,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact D8 hnd (j9 hpor) hle
   . exact E4 hnd (g5 (j9 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Ca hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j9 hpor) hle
    . exact E5 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (g5 (j9 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=G4 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [F9,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Df hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d4:ℕ:=36
def c9:ℕ:=68719476735
def e2:ℕ:=6087156280
lemma Du:c9=2^d4 - 1:=by decide +kernel
lemma m3 (r:ℕ):c9.testBit r=decide (r < d4):=by
 rw [Du,Nat.testBit_two_pow_sub_one]
def G5:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Rs (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l3:List (List Bool):=G5.map Rs
def G:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C3 (M:ℕ):Finset ℕ:=(G.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def r8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e9 pairs w.tt)&&Nat.beq w.hi (f1 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (g9 w.tt lanes)&&Nat.beq w.b (h5 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def t7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e9 pairs w
 let hi:=f1 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=g9 w lanes
 let b:=h5 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i2:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i2 xs acc else i2 xs (x::acc)
lemma F8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:r8 M pairs lanes w=true):b5 M pairs lanes w:=by
 unfold r8 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e6,d6,r9] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Bx w.tt lanes
 . rw [hb];exact By w.tt lanes
def f4 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def b8 (E:List (List Bool)) (i:ℕ):ℕ:=l5 (E.map fun w=>w.getD i false)
theorem Cw (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem i9 (E:List (List Bool)) (i r:ℕ) :
  (b8 E i).testBit r=(E.getD r []).getD i false:=by
 rw [b8,z9,Cw]
theorem A5 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem A4 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Cy {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f4 w g).getD i false=w.getD i false:=by
 simp only [f4,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Cx {w:List Bool} {g:Gate} :
  (f4 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f4,List.getD_eq_getElem?_getD]
theorem F6 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f4 w g)).getD r []=if r < E.length then f4 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem B0 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):b8 (E.map (fun w=>f4 w g)) i=b8 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,i9,F6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Cy (by rw [hl _ (A5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [A4 (Nat.le_of_not_lt h)]
theorem Dg {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):b8 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (A5 h)];exact hi)
 . rw [A4 (Nat.le_of_not_lt h)];rfl
theorem Ed {E:List (List Bool)} (hN:E.length=d4) (i r:ℕ) (hr:d4<=r) :
  (b8 E i).testBit r=false:=by
 rw [i9,A4 (by omega)];rfl
lemma G3 {x:ℕ} (hx:∀ r,d4<=r->x.testBit r=false):x&&&c9=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m3]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma G7 {x:ℕ} (hx:∀ r,d4<=r->x.testBit r=false):x|||c9=c9:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m3]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def B1 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem k7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d4<=r->z.testBit r=false)) :
  b8 (E.map (fun w=>f4 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,F6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Cx (w:=E.getD r []) (g:=g)
   rw [hl _ (A5 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def v3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f4 w g)) E
theorem Dm (gs:List Gate) :
  ∀ E,v3 gs E=E.map (fun w=>gs.foldl f4 w):=by
 induction gs with
 | nil=>intro E;simp [v3]
 | cons g gs ih=>intro E;show v3 gs (E.map (fun w=>f4 w g))=_;rw [ih,List.map_map];rfl
lemma Pm:l3.length=d4:=by decide +kernel
lemma K0:∀ w ∈ l3,w.length=12:=by decide +kernel
lemma z5:e2≠0/\e2≠c9/\e2&&&c9=e2:=by decide +kernel
lemma Ei:(List.range 12).all (fun i =>
  let x:=b8 l3 i
  Nat.beq x 0||Nat.beq x c9||(G.map (fun u=>Nat.land u c9)).contains x)=true:=by decide +kernel
lemma Eh:l5 (G5.map (fun p=>(6087156280:ℕ).testBit (6*p.1.val+p.2.val)))=e2:=by decide +kernel
def m2 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ci (i j w k:Nat) :
  (m2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m2]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m2,if_pos h] using h
   . simp only [m2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m2,if_pos h] using h.symm
   . simp only [m2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m2
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m2 i j (e5 xs w)
def z7:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (z7 xs)
theorem u3 (xs:List (Nat×Nat)) (w k:Nat) :
  (e5 xs w).testBit k=w.testBit (z7 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ci i j _ k).trans (ih _)
theorem Cg (xs:List (Nat×Nat)):Function.Injective (e5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(z7 xs).surjective k
 simpa only [u3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cf (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a&&&b)=e5 xs a&&&e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u3,Nat.testBit_land]
theorem Cm (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a|||b)=e5 xs a|||e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u3,Nat.testBit_lor]
theorem Ch (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a^^^b)=e5 xs a^^^e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u3,Nat.testBit_xor]
theorem Bz (xs:List (Nat×Nat)):e5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [u3]
def e7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def q9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::q9 xs (am/2) else q9 xs (am/2)
def B (am:ℕ):List ℕ:=q9 G am
theorem Dp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e7 M A ⊆ e7 M A':=by
 intro x hx
 simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem F4 (L:List ℕ):∀ (am a:ℕ),a ∈ q9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [q9] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [q9] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d3 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def O (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j2 M target (List.range d4)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i2 raw []).map (t7 pairs lanes)
def k4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j2 M target (List.range d4)
 Nat.beq (Nat.land M c9) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (r8 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j2 M target (List.range d4)
 Nat.beq (Nat.land M c9) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cn (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k4 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (r8 M (j2 M target (List.range d4)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem F3:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i2 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i2]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i2,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i2,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Cp:∀ (xs acc:List ℕ),acc.Nodup->(i2 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i2];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i2,if_pos hc];exact ih acc h
  . rw [i2,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Pn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(t7 pairs lanes w).tt=w:=rfl
theorem Dk (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (t7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Pn]
theorem G0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (O M target lanes A).map E.tt =
   i2 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Dk _ _ _
theorem Di {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  r8 M pairs lanes (t7 pairs lanes y)=true:=by
 have e:r8 M pairs lanes (t7 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e9 pairs y) (e9 pairs y)&&Nat.beq (f1 pairs y) (f1 pairs y) &&
   Nat.beq (Nat.xor (e9 pairs y) (f1 pairs y)) (Nat.xor (e9 pairs y) (f1 pairs y)) &&
   Nat.beq (Nat.land (e9 pairs y) (Nat.xor (e9 pairs y) (f1 pairs y)))
    (Nat.land (e9 pairs y) (Nat.xor (e9 pairs y) (f1 pairs y))) &&
   Nat.beq (g9 y lanes) (g9 y lanes)&&Nat.beq (h5 y lanes) (h5 y lanes) &&
   Nat.beq (Nat.lor (g9 y lanes) (h5 y lanes))
    (Nat.lor (g9 y lanes) (h5 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem F7 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ O M target lanes A) :
  ∃ x ∈ A,w=t7 (j2 M target (List.range d4)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [O,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(F3 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem z6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  k4 M target ngoal m60 guard binit K lanes (O M target lanes A) A=true:=by
 rw [Cn,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [G0];exact Cp _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=F7 hw
   exact Di (by rw [e6,e6,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((O M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [G0]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (F3 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=F7 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Dr ha hl
theorem a5 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a6 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem c1 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a5 (a5 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a6 (a5 h)
theorem c3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a5 (a6 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a6 (a6 h)
def x5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def Z (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e5 xs M) M' &&
 Nat.beq (e5 xs (Nat.land e2 M)) (Nat.land e2 M') &&
 let L1:=(x5 M A).map (e5 xs)
 let w5:=x5 M' A'
 L1.all (fun x=>w5.contains x)&&w5.all (fun x=>L1.contains x)
theorem Be {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ x5 M A<->x ∈ e7 M A:=by
 simp only [x5,e7,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e6]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bl {l inpw:List E}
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
def g8 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Bk (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter g8).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Cu {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (av:Finset ℕ) (hinv:∀ i,d8 c9 av (b8 E i))
  (g:Gate) (hg:B1 g) :
  ∃ z,(d8 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 c9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c8 c9 a)) /\
   b8 (E.map (fun w=>f4 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ed hN
 have hmk:∀ r,d4<=r->c9.testBit r=false:=fun r hr=>by rw [m3];simp;omega
 have hmk':∀ r,r < d4->c9.testBit r=true:=fun r hr=>by rw [m3];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c9,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b8 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],hi i r⟩
  . refine ⟨b8 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],hi i r⟩
  . refine ⟨c9^^^b8 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:c9^^^b8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:c9^^^b8 E i=c9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,i9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b8 E i&&&b8 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:b8 E i&&&b8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b8 E i&&&b8 E j=c9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,G3 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,G3 (hi i)];exact hinv i
            . by_cases he:b8 E i=b8 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨b8 E i|||b8 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:b8 E i|||b8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b8 E i|||b8 E j=c9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,G7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,G7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:b8 E i=b8 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨c9^^^b8 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:c9^^^b8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:c9^^^b8 E i=c9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,i9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Dn (gs:List Gate) (hg:∀ g ∈ gs,B1 g)
  (ht0:e2≠0) (ht1:e2≠c9) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter g8).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d4 ->
   (∀ i,d8 c9 av (b8 E i))->∀ o,b8 (v3 gs E) o=e2 ->
   d9 (b2 c9) (c8 c9) e2 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Cu hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f4 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f4,hl w0 hw0]
  have hN':(E.map (fun w=>f4 w g)).length=d4:=by simp [hN]
  have hnot_tail:(gs.filter g8).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter g8).length =
     (if g8 g then 1 else 0)+(gs.filter g8).length:=by
    cases h:g8 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d8 c9 av (b8 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [B0 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d8 c9 (insert z av) (b8 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter g8).length=1+(gs.filter g8).length:=by
     have hng:g8 g=true:=by simp [g8,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter g8).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d8 c9 (insert z av) (b8 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Bn (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d9 (b2 m) (c8 m) g nb k s ->
  d9 (b2 (e5 xs m)) (c8 (e5 xs m))
   (e5 xs g) nb k (s.image (e5 xs)):=by
 let f:=e5 xs
 have fi:Function.Injective f:=Cg xs
 have z0:f 0=0:=Bz xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cf xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cm xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ch xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def x0 (M:ℕ) (k:ℕ):Prop :=
 ¬ d9 (b2 M) (c8 M) (e2&&&M) true k (C3 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d9 (b2 M) (c8 M) (e2&&&M) true k (e7 M A)
theorem a3 {M k:ℕ} (h:H M G k):x0 M k:=h
theorem D0 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (w8 hb (Dp h))
theorem d2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 D0 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a4 (am:ℕ) {M k:ℕ} (h:x0 M k):H M (B am) k :=
 D0 (F4 G am) h
def V (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e7 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ f8 (b2 M) (c8 M) (e2&&&M) true 0 zs S
theorem l8 {M K:ℕ} {A:List ℕ} (h:V M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ce hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem f3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:V M A' K req) (h2:V M A K (w::req)):V M A K req:=by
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
   simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem E3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  V M A K req:=by
 unfold k4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,r9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j2 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F1 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (b2 p.1) (c8 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b5 M pairs lanes w:=fun w hw =>
  F8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':f8 (b2 M) (c8 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j9 hpor'
 have htr_u:=g5 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k0 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=D7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G1 hwf_l (by omega)
 have hsub_bi:=f9 lanes.length (j0 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i0 true (fun M'=>e7 M' A) lanes K (binit - N l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact u4 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q3 hpairs hwf_l htr_u
    rw [hl,p8] at h1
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q3 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact q2 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact y9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d3 M req l=true:=by
  simp only [d3,List.all_eq_true,e6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Cl (avM_fn:=fun M'=>e7 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - N l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (N l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard true K 0 (binit - N l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def u9:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::u9 ws (m/2) else u9 ws (m/2)
theorem A0 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a2 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a2 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Bq {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a2 M req I:=by
 induction hsub with
 | slnil=>simp [a2]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a2,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a2 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a2]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a2 M req (O M target lanes A)).filter
   (fun l=>d3 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  V M A K req:=by
 have hchkA:=z6 (A:=A) hchk
 apply E3 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((O M target lanes A).map E.tt).Nodup:=by
  unfold k4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (O M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d3,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a2 M req (O M target lanes A):=Bq hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a2 M [] (O M target lanes A)).filter
   (U m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine l8 (e4 (req:=[]) hchk hL ?_)
 simpa [d3] using hRoots
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=O M target lanes A
       if U m60 guard binit K inpw then
        !T M target ngoal m60 guard true K 0 (Nat.sub binit (N inpw)) inpw
       else true)=true) :
  V M A K A:=by
 have hchkA:=z6 (A:=A) hchk
 apply E3 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((O M target lanes A).map E.tt).Nodup:=by
  unfold k4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ O M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k4 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d3,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ O M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=O M target lanes A:=Bl hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Dd (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e5 xs M=M')
  (hT:e5 xs (e2&&&M)=e2&&&M')
  (hA:(e7 M A).image (e5 xs)=e7 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Bn xs M (e2&&&M) true k (e7 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem a1 (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:Z xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold Z at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e6,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Dd xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Be]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Co {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ f8 (b2 M) (c8 M) target true 0 zs (l.map E.tt).toFinset) :
  V M A K req:=by
 unfold k4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,r9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j2 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F1 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d9 (b2 p.1) (c8 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b5 M pairs lanes w:=fun w hw=>F8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':f8 (b2 M) (c8 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j9 hpor'
 have htr_u:=g5 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k0 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=D7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G1 hwf_l (by omega)
 have hsub_bi:=f9 lanes.length (j0 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i0 true (fun M'=>e7 M' A) lanes K (binit - N l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact u4 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q3 hpairs hwf_l htr_u
    rw [hl,p8] at h1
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q3 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact q2 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact y9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d3 M req l=true:=by
  simp only [d3,List.all_eq_true,e6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Au:List (ℕ×ℕ):=[]
abbrev nW:List E:=O 7341824 5243392 Au G
abbrev oE (k:ℕ) (s:J):Bool:=!T 7341824 5243392 2098432 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b4:List J:=((a2 7341824 [] nW).filter (U 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev w5:List (ℕ×ℕ):=[(13958644544,4)]
abbrev nX:List E:=O 13962052416 5369758208 w5 (B 4093)
abbrev oF (k:ℕ) (s:J):Bool:=!T 13962052416 5369758208 8592294208 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev i7:List J:=((a2 13962052416 [] nX).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev Av:List (ℕ×ℕ):=[]
abbrev nY:List E:=O 26850100800 1077936640 Av (B 4093)
abbrev oG (k:ℕ) (s:J):Bool:=!T 26850100800 1077936640 25772164160 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev oM:List J:=((a2 26850100800 [] nY).filter (U 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(23628177408,7),(5857302,7),(23622410262,6)]
abbrev nZ:List E:=O 23628177430 4300218384 Aw (B 4075)
abbrev oH (k:ℕ) (s:J):Bool:=!T 23628177430 4300218384 19327959046 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev oN:List J:=((a2 23628177430 [] nZ).filter (U 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (N l),l⟩)
abbrev X9:List (ℕ×ℕ):=[(3727360,4)]
abbrev gM:List E:=O 3727374 1089544 X9 G
abbrev iV (k:ℕ) (s:J):Bool:=!T 3727374 1089544 2637830 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev kT:List J:=((a2 3727374 [] gM).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(3728256,6),(6923904,6),(5857280,4),(7341824,4),(7454720,4)]
abbrev gN:List E:=O 7989120 5284352 Y0 G
abbrev iW (k:ℕ) (s:J):Bool:=!T 7989120 5284352 2704768 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev kU:List J:=((a2 7989120 [] gN).filter (U 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (N l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(26843648025,6),(11811205131,6)]
abbrev gO:List E:=O 28991139867 1073782808 Y1 G
abbrev iX (k:ℕ) (s:J):Bool:=!T 28991139867 1073782808 27917357059 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev kV:List J:=((a2 28991139867 [] gO).filter (U 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (N l),l⟩)
abbrev Y2:List (ℕ×ℕ):=[(31138631709,7),(28991139867,7)]
abbrev gP:List E:=O 33286123551 5368750104 Y2 G
abbrev iY (k:ℕ) (s:J):Bool:=!T 33286123551 5368750104 27917373447 0x3fffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev kW:List J:=((a2 33286123551 [] gP).filter (U 0x3fffffffffffff 2080 2080 7)).map (fun l=>⟨true,0,Nat.sub 2080 (N l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[]
abbrev gQ:List E:=O 106522 40984 Y3 G
abbrev iZ (k:ℕ) (s:J):Bool:=!T 106522 40984 65538 0xff 0 s.nb k s.ls s.pz s.ws
abbrev kX:List J:=((a2 106522 [] gQ).filter (U 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(204850,4)]
abbrev gR:List E:=O 208050 139312 Y4 G
abbrev jA (k:ℕ) (s:J):Bool:=!T 208050 139312 68738 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev kY:List J:=((a2 208050 [] gR).filter (U 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(54761041971,7),(26843648025,6),(11811205131,6),(53687296050,5),(44023414825,4)]
abbrev gS:List E:=O 63351009339 1073913912 Y5 G
abbrev jB (k:ℕ) (s:J):Bool:=!T 63351009339 1073913912 62277095427 0xffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev kZ:List J:=((a2 63351009339 [] gS).filter (U 0xffffffffffffff 545392672 596252768 7)).map (fun l=>⟨true,0,Nat.sub 596252768 (N l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(33286123551,8),(66572247102,8)]
abbrev gT:List E:=O 67645993023 5368881208 Y6 G
abbrev jC (k:ℕ) (s:J):Bool:=!T 67645993023 5368881208 62277111815 0xffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev lA:List J:=((a2 67645993023 [] gT).filter (U 0xffffffffffffffffffff 2080 2080 8)).map (fun l=>⟨true,0,Nat.sub 2080 (N l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(7341824,4)]
abbrev gU:List E:=O 7341852 5243416 Y7 G
abbrev jD (k:ℕ) (s:J):Bool:=!T 7341852 5243416 2098436 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lB:List J:=((a2 7341852 [] gU).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(7341852,6),(6555225,5)]
abbrev gV:List E:=O 7604061 5243416 Y8 G
abbrev jE (k:ℕ) (s:J):Bool:=!T 7604061 5243416 2360645 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev lC:List J:=((a2 7604061 [] gV).filter (U 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (N l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(7516221440,4),(22548578325,4)]
abbrev gW:List E:=O 24696156183 5368717328 Y9 G
abbrev jF (k:ℕ) (s:J):Bool:=!T 24696156183 5368717328 19327438855 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev lD:List J:=((a2 24696156183 [] gW).filter (U 0xffffffff 2080 2145 5)).map (fun l=>⟨true,0,Nat.sub 2145 (N l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(24702091287,7),(22554169365,7),(7518056448,6),(5857302,6),(24696156183,6),(23628177408,6),(18258067473,4),(4792338,4)]
abbrev gX:List E:=O 24702185495 5373960208 Z0 G
abbrev jG (k:ℕ) (s:J):Bool:=!T 24702185495 5373960208 19328225287 0xfffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev lE:List J:=((a2 24702185495 [] gX).filter (U 0xfffffffffffffff 142971416741920 160840662263905 8)).map (fun l=>⟨true,0,Nat.sub 160840662263905 (N l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(6922240,4)]
abbrev gY:List E:=O 6922266 4235288 Z1 (B 4075)
abbrev jH (k:ℕ) (s:J):Bool:=!T 6922266 4235288 2686978 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lF:List J:=((a2 6922266 [] gY).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(38664142884,4)]
abbrev gZ:List E:=O 40812150822 4304404512 Z2 (B 1919)
abbrev jI (k:ℕ) (s:J):Bool:=!T 40812150822 4304404512 36507746310 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lG:List J:=((a2 40812150822 [] gZ).filter (U 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[]
abbrev hB:List E:=O 23622410262 4294975504 Z3 (B 3051)
abbrev jJ (k:ℕ) (s:J):Bool:=!T 23622410262 4294975504 19327434758 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev lH:List J:=((a2 23622410262 [] hB).filter (U 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(7454748,6),(6922266,6),(3727374,6),(5857302,6)]
abbrev hC:List E:=O 7987230 5283864 Z4 G
abbrev jK (k:ℕ) (s:J):Bool:=!T 7987230 5283864 2703366 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev lI:List J:=((a2 7987230 [] hC).filter (U 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (N l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(14683648,4)]
abbrev hE:List E:=O 14683704 12583480 Z5 G
abbrev jL (k:ℕ) (s:J):Bool:=!T 14683704 12583480 2100224 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev lJ:List J:=((a2 14683704 [] hE).filter (U 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(6922266,6),(13312050,5)]
abbrev hG:List E:=O 15441978 12755000 Z6 G
abbrev jM (k:ℕ) (s:J):Bool:=!T 15441978 12755000 2686978 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev lK:List J:=((a2 15441978 [] hG).filter (U 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (N l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(3727374,6)]
abbrev hH:List E:=O 12247086 9609256 Z7 G
abbrev jN (k:ℕ) (s:J):Bool:=!T 12247086 9609256 2637830 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev lL:List J:=((a2 12247086 [] hH).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(7987230,8),(15441978,7),(14377014,7),(15974460,7),(12247086,7)]
abbrev hI:List E:=O 16506942 13803576 Z8 G
abbrev jO (k:ℕ) (s:J):Bool:=!T 16506942 13803576 2703366 0x3fffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev lM:List J:=((a2 16506942 [] hI).filter (U 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (N l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(6922266,7)]
abbrev hJ:List E:=O 6923930 4235800 Z9 (B 4075)
abbrev jP (k:ℕ) (s:J):Bool:=!T 6923930 4235800 2688130 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev lN:List J:=((a2 6923930 [] hJ).filter (U 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(22554083349,6),(39738146853,6),(55848206388,5),(52613349425,4),(52626194432,4)]
abbrev hO:List E:=O 56922210357 5382340656 Aa G
abbrev jQ (k:ℕ) (s:J):Bool:=!T 56922210357 5382340656 51539869701 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev lO:List J:=((a2 56922210357 [] hO).filter (U 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (N l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(30072225820,8),(55848419380,7),(15974460,7),(47256354860,7),(55834787892,6),(47256174636,6),(47256354816,6)]
abbrev hQ:List E:=O 64440483900 4308762680 Ab G
abbrev jR (k:ℕ) (s:J):Bool:=!T 64440483900 4308762680 60131721220 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev lP:List J:=((a2 64440483900 [] hQ).filter (U 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (N l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(15036112910,7),(12247086,7),(47256354860,7),(49404182574,7),(40812306432,6),(40802344998,6),(3727374,6),(15032442894,6),(47256354816,6)]
abbrev hU:List E:=O 49404370990 4304576552 Ac G
abbrev jS (k:ℕ) (s:J):Bool:=!T 49404370990 4304576552 45099794438 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev lQ:List J:=((a2 49404370990 [] hU).filter (U 0xffffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l=>⟨true,0,Nat.sub 9722056338184289 (N l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(14913080,7),(15179328,7),(6656025,5),(10750569,5)]
abbrev hV:List E:=O 15179385 12747320 Ad G
abbrev jT (k:ℕ) (s:J):Bool:=!T 15179385 12747320 2432065 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev lR:List J:=((a2 15179385 [] hV).filter (U 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨true,0,Nat.sub 9054240 (N l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(28998217755,9),(63351009339,8),(62292467770,8),(15441978,7),(61218459648,7),(44034162729,6),(37581107235,6),(37590282240,6)]
abbrev Uf:List E:=O 63366475835 1086496824 R1 G
abbrev Xy (k:ℕ) (s:J):Bool:=!T 63366475835 1086496824 62279979011 0x7ffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev bS:List J:=((a2 63366475835 [] Uf).filter (U 0x7ffffffffffffffffffffffff 142971416741920 156374970013792 9)).map (fun l=>⟨true,0,Nat.sub 156374970013792 (N l),l⟩)
abbrev H1:List (ℕ×ℕ):=[(31146233856,9),(67645993023,9),(28998217755,9),(7454748,7),(13962051597,7)]
abbrev Ex:List E:=O 67662508095 5382512696 H1 (B 3583)
abbrev Fv (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hu:List J:=((a2 67662508095 [] Ex).filter (fun l=>d3 67662508095 [] l&&U 0x7fffffffffffffffffffffffffffffffffff 545392672 613558434 11 l)).map (fun l=>⟨true,0,Nat.sub 613558434 (N l),l⟩)
abbrev H2:List (ℕ×ℕ):=[(40812150822,8)]
abbrev Ey:List E:=O 67662508095 5382512696 H2 (B 1919)
abbrev Fw (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hv:List J:=((a2 67662508095 [8726282760] Ey).filter (fun l=>d3 67662508095 [8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev H3:List (ℕ×ℕ):=[(23622410262,8)]
abbrev Ez:List E:=O 67662508095 5382512696 H3 (B 3966)
abbrev Fx (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hw:List J:=((a2 67662508095 [34905131040,8726282760] Ez).filter (fun l=>d3 67662508095 [34905131040,8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev H4:List (ℕ×ℕ):=[(24702185472,9)]
abbrev Fa:List E:=O 67662508095 5382512696 H4 (B 3967)
abbrev Fy (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hx:List J:=((a2 67662508095 [63,34905131040,8726282760] Fa).filter (fun l=>d3 67662508095 [63,34905131040,8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev H5:List (ℕ×ℕ):=[(61218459648,9),(52613550129,7),(16506942,9),(44034162729,7),(11811205131,7)]
abbrev Fb:List E:=O 67662508095 5382512696 H5 (B 4031)
abbrev Fz (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hy:List J:=((a2 67662508095 [2181570690,8726282760] Fb).filter (fun l=>d3 67662508095 [2181570690,8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 545392672 613558562 11 l)).map (fun l=>⟨true,0,Nat.sub 613558562 (N l),l⟩)
abbrev H6:List (ℕ×ℕ):=[(57982279734,9),(64440483840,8),(47256174636,7),(7987230,8)]
abbrev Fc:List E:=O 67662508095 5382512696 H6 (B 3839)
abbrev Ga (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Hz:List J:=((a2 67662508095 [1090785345,2181570690,8726282760] Fc).filter (fun l=>d3 67662508095 [1090785345,2181570690,8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 8521760 9324770 11 l)).map (fun l=>⟨true,0,Nat.sub 9324770 (N l),l⟩)
abbrev H7:List (ℕ×ℕ):=[(64440483900,9),(56922427445,9),(63366475835,10),(16506942,9),(48330178605,8),(48330362880,8),(67645993023,9),(7987230,8),(31146115101,8),(41886314496,8)]
abbrev G9:List E:=O 67662508095 5382512696 H7 G
abbrev k8 (k:ℕ) (s:J):Bool:=!T 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev K2:List J:=((a2 67662508095 [4363141380,1090785345,2181570690,8726282760] G9).filter (fun l=>d3 67662508095 [4363141380,1090785345,2181570690,8726282760] l&&U 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 640511878284056738 11 l)).map (fun l=>⟨true,0,Nat.sub 640511878284056738 (N l),l⟩)
abbrev k9:List J:=[766,510,1022,765,509,1021,763,507,1019,759,503,1015,767,511,1023].map (fun m=>let l:=u9 G9 m;⟨true,0,Nat.sub 640511878284056738 (N l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(30072225792,7),(7454748,6),(30064885788,6)]
abbrev Ug:List E:=O 30072225820 4300242968 R2 (B 3051)
abbrev Xz (k:ℕ) (s:J):Bool:=!T 30072225820 4300242968 25771982852 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev bT:List J:=((a2 30072225820 [] Ug).filter (U 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (N l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(106522,4)]
abbrev Uh:List E:=O 6922266 4235288 R3 (B 3051)
abbrev Ya (k:ℕ) (s:J):Bool:=!T 6922266 4235288 2686978 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev bU:List J:=((a2 6922266 [] Uh).filter (U 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(30072225820,9),(6922266,8),(23622410262,8),(23628177408,7)]
abbrev Ui:List E:=O 32220241950 4300251160 R4 (B 3051)
abbrev Yb (k:ℕ) (s:J):Bool:=!T 32220241950 4300251160 27919990790 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev bV:List J:=((a2 32220241950 [] Ui).filter (U 0x7fffffffffffffff 8521760 9316513 10)).map (fun l=>⟨true,0,Nat.sub 9316513 (N l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(9663713289,4)]
abbrev Uj:List E:=O 11811205131 1073782792 R5 (B 4011)
abbrev Yc (k:ℕ) (s:J):Bool:=!T 11811205131 1073782792 10737422339 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev bW:List J:=((a2 11811205131 [] Uj).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(204850,4)]
abbrev Uk:List E:=O 208050 139312 R6 (B 4075)
abbrev Yd (k:ℕ) (s:J):Bool:=!T 208050 139312 68738 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev bX:List J:=((a2 208050 [] Uk).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(6923904,7),(14913024,6),(13315200,6)]
abbrev Ul:List E:=O 15445632 12755456 R7 (B 3051)
abbrev Ye (k:ℕ) (s:J):Bool:=!T 15445632 12755456 2690176 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev bY:List J:=((a2 15445632 [] Ul).filter (U 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (N l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(12249984,9),(47256354816,8),(40812306432,8),(15032443776,7)]
abbrev Um:List E:=O 49404373888 4304577024 R8 (B 3819)
abbrev Yf (k:ℕ) (s:J):Bool:=!T 49404373888 4304577024 45099796864 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev bZ:List J:=((a2 49404373888 [] Um).filter (U 0x7fffffffffffffff 8521760 9316513 10)).map (fun l=>⟨true,0,Nat.sub 9316513 (N l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(10652160,4)]
abbrev Un:List E:=O 11184768 8561152 R9 (B 4075)
abbrev Yg (k:ℕ) (s:J):Bool:=!T 11184768 8561152 2623616 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cA:List J:=((a2 11184768 [] Un).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(11184768,6)]
abbrev Uo:List E:=O 11184810 8561192 S0 (B 4075)
abbrev Yh (k:ℕ) (s:J):Bool:=!T 11184810 8561192 2623618 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cB:List J:=((a2 11184810 [] Uo).filter (U 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(14909440,4)]
abbrev Up:List E:=O 14909496 12746808 S1 (B 4075)
abbrev Yi (k:ℕ) (s:J):Bool:=!T 14909496 12746808 2162688 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev cC:List J:=((a2 14909496 [] Up).filter (U 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(204850,4)]
abbrev Uq:List E:=O 13312050 12722224 S2 (B 4075)
abbrev Yj (k:ℕ) (s:J):Bool:=!T 13312050 12722224 589826 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev cD:List J:=((a2 13312050 [] Uq).filter (U 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(6922266,7),(14909496,6),(13312050,6)]
abbrev Ur:List E:=O 15441978 12755000 S3 (B 4075)
abbrev Yk (k:ℕ) (s:J):Bool:=!T 15441978 12755000 2686978 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cE:List J:=((a2 15441978 [] Ur).filter (U 0xffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (N l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(14909440,4)]
abbrev Us:List E:=O 14913024 12747264 S4 (B 2027)
abbrev Yl (k:ℕ) (s:J):Bool:=!T 14913024 12747264 2165760 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cF:List J:=((a2 14913024 [] Us).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(14913024,7)]
abbrev Ut:List E:=O 14913080 12747320 S5 (B 2027)
abbrev Ym (k:ℕ) (s:J):Bool:=!T 14913080 12747320 2165760 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cG:List J:=((a2 14913080 [] Ut).filter (U 0xffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(14913024,7)]
abbrev Uu:List E:=O 15445632 12755456 S6 (B 2027)
abbrev Yn (k:ℕ) (s:J):Bool:=!T 15445632 12755456 2690176 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cH:List J:=((a2 15445632 [] Uu).filter (U 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(6922266,8)]
abbrev Uv:List E:=O 6923930 4235800 S7 (B 3051)
abbrev Yo (k:ℕ) (s:J):Bool:=!T 6923930 4235800 2688130 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cI:List J:=((a2 6923930 [] Uv).filter (U 0xfffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(106522,4)]
abbrev Uw:List E:=O 108186 41496 S8 (B 4075)
abbrev Yp (k:ℕ) (s:J):Bool:=!T 108186 41496 66690 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cJ:List J:=((a2 108186 [] Uw).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev H8:List (ℕ×ℕ):=[(11184810,8),(15441978,8),(14913080,8),(15445632,8),(13312050,6),(13315200,6),(208050,6)]
abbrev Fd:List E:=O 15445690 12755512 H8 (B 2027)
abbrev Gb (k:ℕ) (s:J):Bool:=!T 15445690 12755512 2690178 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Ia:List J:=((a2 15445690 [] Fd).filter (fun l=>d3 15445690 [] l&&U 0x7fffffffffffffff 2233928386592 2443358640225 9 l)).map (fun l=>⟨true,0,Nat.sub 2443358640225 (N l),l⟩)
abbrev H9:List (ℕ×ℕ):=[(6923930,9)]
abbrev Fe:List E:=O 15445690 12755512 H9 (B 3051)
abbrev Gc (k:ℕ) (s:J):Bool:=!T 15445690 12755512 2690178 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ib:List J:=((a2 15445690 [34905131040] Fe).filter (fun l=>d3 15445690 [34905131040] l&&U 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev I1:List (ℕ×ℕ):=[(11184810,8),(6922266,7),(11184768,6),(108186,6),(6923904,6),(208050,6),(13315200,6),(13312050,6),(14913024,6)]
abbrev Ff:List E:=O 15445690 12755512 I1 (B 4075)
abbrev Gd (k:ℕ) (s:J):Bool:=!T 15445690 12755512 2690178 0x7fffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Ic:List J:=((a2 15445690 [17452565520,34905131040] Ff).filter (fun l=>d3 15445690 [17452565520,34905131040] l&&U 0x7fffffffffffffff 9150170671482912 10007999171934369 9 l)).map (fun l=>⟨true,0,Nat.sub 10007999171934369 (N l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(3727374,6)]
abbrev Ux:List E:=O 3993615 1089544 S9 (B 4075)
abbrev Yq (k:ℕ) (s:J):Bool:=!T 3993615 1089544 2904071 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cK:List J:=((a2 3993615 [] Ux).filter (U 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(28991141568,7),(26843648025,6),(108186,6),(20401172499,6),(11811205131,6),(27917393946,6)]
abbrev Uy:List E:=O 28991141595 1073783320 T0 (B 4075)
abbrev Yr (k:ℕ) (s:J):Bool:=!T 28991141595 1073783320 27917358275 0xfffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev cL:List J:=((a2 28991141595 [] Uy).filter (U 0xfffffffffffffff 34905131040 37086701729 8)).map (fun l=>⟨true,0,Nat.sub 37086701729 (N l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(28991141595,9),(208050,6),(44023585344,6),(37581107235,6),(53687296050,6)]
abbrev Uz:List E:=O 63351013115 1073914424 T1 (B 4075)
abbrev Ys (k:ℕ) (s:J):Bool:=!T 63351013115 1073914424 62277098691 0xffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev cM:List J:=((a2 63351013115 [] Uz).filter (U 0xffffffffffffffffffffffff 545392672 596523232 9)).map (fun l=>⟨true,0,Nat.sub 596523232 (N l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(10117158,6),(10119552,6)]
abbrev Va:List E:=O 10119590 9576480 T2 (B 3947)
abbrev Yt (k:ℕ) (s:J):Bool:=!T 10119590 9576480 543110 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cN:List J:=((a2 10119590 [] Va).filter (U 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (N l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(10119590,8),(11184810,8),(3728256,6),(3727374,6),(11184768,6)]
abbrev Vb:List E:=O 12250030 9609768 T3 (B 3947)
abbrev Yu (k:ℕ) (s:J):Bool:=!T 12250030 9609768 2640262 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev cO:List J:=((a2 12250030 [] Vb).filter (U 0xffffffffffffffff 545392672 596523105 9)).map (fun l=>⟨true,0,Nat.sub 596523105 (N l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(7454720,4)]
abbrev Vc:List E:=O 30072225792 4300242944 T4 (B 3563)
abbrev Yv (k:ℕ) (s:J):Bool:=!T 30072225792 4300242944 25771982848 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cP:List J:=((a2 30072225792 [] Vc).filter (U 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev I3:List (ℕ×ℕ):=[(13962104832,8)]
abbrev Fg:List E:=O 16110120975 5369798664 I3 (B 3563)
abbrev Ge (k:ℕ) (s:J):Bool:=!T 16110120975 5369798664 10740322311 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Id:List J:=((a2 16110120975 [] Fg).filter (fun l=>d3 16110120975 [] l&&U 0xfffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev I4:List (ℕ×ℕ):=[(7518056448,8)]
abbrev Fh:List E:=O 16110120975 5369798664 I4 (B 3947)
abbrev Gf (k:ℕ) (s:J):Bool:=!T 16110120975 5369798664 10740322311 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ie:List J:=((a2 16110120975 [8726282760] Fh).filter (fun l=>d3 16110120975 [8726282760] l&&U 0xfffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev I6:List (ℕ×ℕ):=[(13962104832,7),(16106188815,7),(3993615,7),(7518056448,7),(15032442894,6),(11811205131,6),(3727374,6)]
abbrev Fi:List E:=O 16110120975 5369798664 I6 (B 4075)
abbrev Gg (k:ℕ) (s:J):Bool:=!T 16110120975 5369798664 10740322311 0xfffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev If:List J:=((a2 16110120975 [2181570690,8726282760] Fi).filter (fun l=>d3 16110120975 [2181570690,8726282760] l&&U 0xfffffffffffffff 2233928386592 2443358906530 9 l)).map (fun l=>⟨true,0,Nat.sub 2443358906530 (N l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(40812306432,7),(10117158,6),(40802344998,6)]
abbrev Vd:List E:=O 40812306470 4304543776 T5 (B 3947)
abbrev Yw (k:ℕ) (s:J):Bool:=!T 40812306470 4304543776 36507762694 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cQ:List J:=((a2 40812306470 [] Vd).filter (U 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (N l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(47256354816,7),(60144451584,6)]
abbrev Ve:List E:=O 64440483840 4308762624 T6 (B 2027)
abbrev Yx (k:ℕ) (s:J):Bool:=!T 64440483840 4308762624 60131721216 0xfffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cR:List J:=((a2 64440483840 [] Ve).filter (U 0xfffffffff 2080 2209 8)).map (fun l=>⟨true,0,Nat.sub 2209 (N l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(10117158,6),(13312050,6)]
abbrev Vf:List E:=O 14377014 13770800 T7 (B 2027)
abbrev Yy (k:ℕ) (s:J):Bool:=!T 14377014 13770800 606214 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cS:List J:=((a2 14377014 [] Vf).filter (U 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (N l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(30064885788,6),(15032442894,6),(27917393946,6)]
abbrev Vg:List E:=O 32212377630 4295008280 T8 (B 3563)
abbrev Yz (k:ℕ) (s:J):Bool:=!T 32212377630 4295008280 27917369350 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cT:List J:=((a2 32212377630 [] Vg).filter (U 0x7ffffffff 133152 137313 7)).map (fun l=>⟨true,0,Nat.sub 137313 (N l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(13312050,6)]
abbrev Vh:List E:=O 13315250 12722224 T9 (B 4075)
abbrev Za (k:ℕ) (s:J):Bool:=!T 13315250 12722224 593026 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cU:List J:=((a2 13315250 [] Vh).filter (U 0xfffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(57996435456,9),(14377014,9),(57982279734,8),(53700403250,7),(55848419380,7),(40812306432,7)]
abbrev R0:List E:=O 57996435510 4308738096 U0 (B 2027)
abbrev t1 (k:ℕ) (s:J):Bool:=!T 57996435510 4308738096 53687697414 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev W0:List J:=((a2 57996435510 [] R0).filter (U 0xffffffffffffffff 34905131040 38177482849 10)).map (fun l=>⟨true,0,Nat.sub 38177482849 (N l),l⟩)
abbrev v5:List J:=[63].map (fun m=>let l:=u9 R0 m;⟨true,0,Nat.sub 38177482849 (N l),l⟩)
abbrev x8:List J:=v5.flatMap (j4 57996435510 0xffffffffffffffff 34905131040 9)
abbrev U1:List (ℕ×ℕ):=[(11184810,8),(11717376,6),(3727374,6),(10117158,6)]
abbrev Vi:List E:=O 12250030 9609768 U1 (B 4075)
abbrev Zb (k:ℕ) (s:J):Bool:=!T 12250030 9609768 2640262 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev cV:List J:=((a2 12250030 [] Vi).filter (U 0xffffffffffffffff 8521760 9054368 8)).map (fun l=>⟨true,0,Nat.sub 9054368 (N l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(37581107235,6)]
abbrev Vj:List E:=O 37581109475 1073881120 U2 (B 4075)
abbrev Zc (k:ℕ) (s:J):Bool:=!T 37581109475 1073881120 36507228355 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cW:List J:=((a2 37581109475 [] Vj).filter (U 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(11184768,6)]
abbrev Vk:List E:=O 45108341376 8561152 U3 (B 4075)
abbrev Zd (k:ℕ) (s:J):Bool:=!T 45108341376 8561152 45099780224 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cX:List J:=((a2 45108341376 [] Vk).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(3727374,6)]
abbrev Vl:List E:=O 3728270 1090056 U4 (B 4075)
abbrev Ze (k:ℕ) (s:J):Bool:=!T 3728270 1090056 2638214 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cY:List J:=((a2 3728270 [] Vl).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(12250030,9),(15036113792,7),(11184810,8),(47256354816,7),(40812306432,7),(40802347430,7),(45108341376,7),(15032443790,7)]
abbrev Vm:List E:=O 49404373934 4304577064 U5 (B 4075)
abbrev Zf (k:ℕ) (s:J):Bool:=!T 49404373934 4304577064 45099796870 0x7ffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev cZ:List J:=((a2 49404373934 [] Vm).filter (U 0x7ffffffffffffffffffffffff 142971416741920 156374987057377 10)).map (fun l=>⟨true,0,Nat.sub 156374987057377 (N l),l⟩)
abbrev I8:List (ℕ×ℕ):=[(64440483840,9)]
abbrev Fj:List E:=O 64440483900 4308762680 I8 (B 2027)
abbrev Gh (k:ℕ) (s:J):Bool:=!T 64440483900 4308762680 60131721220 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ig:List J:=((a2 64440483900 [] Fj).filter (fun l=>d3 64440483900 [] l&&U 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev I9:List (ℕ×ℕ):=[(30072225820,9)]
abbrev Fk:List E:=O 64440483900 4308762680 I9 (B 3051)
abbrev Gi (k:ℕ) (s:J):Bool:=!T 64440483900 4308762680 60131721220 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ih:List J:=((a2 64440483900 [34905131040] Fk).filter (fun l=>d3 64440483900 [34905131040] l&&U 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev J0:List (ℕ×ℕ):=[(30072225792,7),(47256354816,7),(30064885788,6),(7454748,6),(60144451584,6),(55834787892,6),(14909496,6)]
abbrev Fl:List E:=O 64440483900 4308762680 J0 (B 4075)
abbrev Gj (k:ℕ) (s:J):Bool:=!T 64440483900 4308762680 60131721220 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Ii:List J:=((a2 64440483900 [17452565520,34905131040] Fl).filter (fun l=>d3 64440483900 [17452565520,34905131040] l&&U 0x7fffffffffffffff 2233928386592 2443359172770 9 l)).map (fun l=>⟨true,0,Nat.sub 2443359172770 (N l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(32220241950,11)]
abbrev Fm:List E:=O 66588503998 4308771384 J1 (B 3051)
abbrev Gk (k:ℕ) (s:J):Bool:=!T 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ij:List J:=((a2 66588503998 [] Fm).filter (fun l=>d3 66588503998 [] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(49404373888,11)]
abbrev Fn:List E:=O 66588503998 4308771384 J2 (B 3819)
abbrev Gl (k:ℕ) (s:J):Bool:=!T 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ik:List J:=((a2 66588503998 [17452565520] Fn).filter (fun l=>d3 66588503998 [17452565520] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(15445690,10),(66572251070,10),(12250030,10),(32220243840,10),(40812306470,9)]
abbrev Fo:List E:=O 66588503998 4308771384 J3 (B 3947)
abbrev Gm (k:ℕ) (s:J):Bool:=!T 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Il:List J:=((a2 66588503998 [4363141380,17452565520] Fo).filter (fun l=>d3 66588503998 [4363141380,17452565520] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 545392672 596256930 12 l)).map (fun l=>⟨true,0,Nat.sub 596256930 (N l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(57996435510,11)]
abbrev Fp:List E:=O 66588503998 4308771384 J4 (B 2027)
abbrev Gn (k:ℕ) (s:J):Bool:=!T 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Im:List J:=((a2 66588503998 [2181570690,4363141380,17452565520] Fp).filter (fun l=>d3 66588503998 [2181570690,4363141380,17452565520] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(49404373934,11),(64440483900,10),(15445690,10),(32220243840,10),(66572251070,10),(23628177430,9)]
abbrev H0:List E:=O 66588503998 4308771384 J5 (B 4075)
abbrev j1 (k:ℕ) (s:J):Bool:=!T 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev K3:List J:=((a2 66588503998 [34905131040,2181570690,4363141380,17452565520] H0).filter (fun l=>d3 66588503998 [34905131040,2181570690,4363141380,17452565520] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 38160443553 12 l)).map (fun l=>⟨true,0,Nat.sub 38160443553 (N l),l⟩)
abbrev p0:List J:=[447,511].map (fun m=>let l:=u9 H0 m;⟨true,0,Nat.sub 38160443553 (N l),l⟩)
abbrev q5:List J:=(p0.drop 1).flatMap (j4 66588503998 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 11)
abbrev U6:List (ℕ×ℕ):=[(66588503998,13)]
abbrev Vn:List E:=O 67628691390 5013414456 U6 (B 4075)
abbrev Zg (k:ℕ) (s:J):Bool:=!T 67628691390 5013414456 62615276934 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dA:List J:=((a2 67628691390 [] Vn).filter (U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 31 12)).map (fun l=>⟨true,0,Nat.sub 31 (N l),l⟩)
abbrev U7:List (ℕ×ℕ):=[]
abbrev Vo:List E:=O 44034165312 1082130944 U7 (B 2045)
abbrev Zh (k:ℕ) (s:J):Bool:=!T 44034165312 1082130944 42952034368 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev dB:List J:=((a2 44034165312 [] Vo).filter (U 0x3ffff 0 0 6)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev U8:List (ℕ×ℕ):=[]
abbrev Vp:List E:=O 45108169344 8389120 U8 (B 2045)
abbrev Zi (k:ℕ) (s:J):Bool:=!T 45108169344 8389120 45099780224 0x3fff 0 s.nb k s.ls s.pz s.ws
abbrev dC:List J:=((a2 45108169344 [] Vp).filter (U 0x3fff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(44034165312,7),(45108169344,6)]
abbrev Vq:List E:=O 46182173376 1082130944 U9 (B 2045)
abbrev Zj (k:ℕ) (s:J):Bool:=!T 46182173376 1082130944 45100042432 0x7ffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dD:List J:=((a2 46182173376 [] Vq).filter (U 0x7ffffff 2080 2209 8)).map (fun l=>⟨true,0,Nat.sub 2209 (N l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(30072112896,7),(13962052416,7),(26850100800,6)]
abbrev Vr:List E:=O 31146116928 5373952512 V0 (B 4093)
abbrev Zk (k:ℕ) (s:J):Bool:=!T 31146116928 5373952512 25772164416 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dE:List J:=((a2 31146116928 [] Vr).filter (U 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (N l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(30072112896,7)]
abbrev Vs:List E:=O 32220120960 4300210688 V1 (B 3965)
abbrev Zl (k:ℕ) (s:J):Bool:=!T 32220120960 4300210688 27919910272 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dF:List J:=((a2 32220120960 [] Vs).filter (U 0xffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (N l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(13962052416,7)]
abbrev Vt:List E:=O 16110060480 5369758208 V2 (B 4093)
abbrev Zm (k:ℕ) (s:J):Bool:=!T 16110060480 5369758208 10740302272 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dG:List J:=((a2 16110060480 [] Vt).filter (U 0xffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (N l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(7518056896,7),(16110060480,7),(15032443776,6),(11811205824,6),(3728256,6)]
abbrev Vu:List E:=O 16110121920 5369799168 V3 (B 3965)
abbrev Zn (k:ℕ) (s:J):Bool:=!T 16110121920 5369799168 10740322752 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev dH:List J:=((a2 16110121920 [] Vu).filter (U 0xfffffffffffffff 545392672 596523170 9)).map (fun l=>⟨true,0,Nat.sub 596523170 (N l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(11184768,6),(10918464,5)]
abbrev Vv:List E:=O 11451072 8561152 V4 (B 4075)
abbrev Zo (k:ℕ) (s:J):Bool:=!T 11451072 8561152 2889920 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dI:List J:=((a2 11451072 [] Vv).filter (U 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (N l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(11184810,8),(11451072,7),(10918464,5)]
abbrev Vw:List E:=O 11451115 8561192 V5 (B 4075)
abbrev Zp (k:ℕ) (s:J):Bool:=!T 11451115 8561192 2889923 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dJ:List J:=((a2 11451115 [] Vw).filter (U 0x7fffffffffffffff 133152 145504 8)).map (fun l=>⟨true,0,Nat.sub 145504 (N l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(208050,6)]
abbrev Vx:List E:=O 212211 139312 V6 (B 4075)
abbrev Zq (k:ℕ) (s:J):Bool:=!T 212211 139312 72899 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dK:List J:=((a2 212211 [] Vx).filter (U 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(6922266,7)]
abbrev Vy:List E:=O 7188507 4235288 V7 (B 4075)
abbrev Zr (k:ℕ) (s:J):Bool:=!T 7188507 4235288 2953219 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dL:List J:=((a2 7188507 [] Vy).filter (U 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(15445690,10),(11451115,9),(13581504,7),(7188507,8),(212211,7),(15179328,7)]
abbrev Vz:List E:=O 15711995 12755512 V8 (B 4075)
abbrev Zs (k:ℕ) (s:J):Bool:=!T 15711995 12755512 2956483 0x7ffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev dM:List J:=((a2 15711995 [] Vz).filter (U 0x7ffffffffffffffffffffffff 34905131040 38177224800 10)).map (fun l=>⟨true,0,Nat.sub 38177224800 (N l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(6922266,8)]
abbrev Fq:List E:=O 7989150 5284376 J6 (B 3051)
abbrev Go (k:ℕ) (s:J):Bool:=!T 7989150 5284376 2704774 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev In:List J:=((a2 7989150 [] Fq).filter (fun l=>d3 7989150 [] l&&U 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(5857302,8)]
abbrev Fr:List E:=O 7989150 5284376 J7 (B 3947)
abbrev Gp (k:ℕ) (s:J):Bool:=!T 7989150 5284376 2704774 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Io:List J:=((a2 7989150 [17452565520] Fr).filter (fun l=>d3 7989150 [17452565520] l&&U 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(7454748,6),(3728256,6),(108186,6),(5857302,7),(6922266,7),(3727374,6),(7989120,7),(6923904,6)]
abbrev Fs:List E:=O 7989150 5284376 J8 (B 4075)
abbrev Gq (k:ℕ) (s:J):Bool:=!T 7989150 5284376 2704774 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Ip:List J:=((a2 7989150 [2181570690,17452565520] Fs).filter (fun l=>d3 7989150 [2181570690,17452565520] l&&U 0x7fffffffffffffff 142971416741920 156306250545379 9 l)).map (fun l=>⟨true,0,Nat.sub 156306250545379 (N l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(3271569408,4)]
abbrev Wa:List E:=O 20719939603 1107304464 V9 (B 4011)
abbrev Zt (k:ℕ) (s:J):Bool:=!T 20719939603 1107304464 19612635139 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dN:List J:=((a2 20719939603 [] Wa).filter (U 0xffffffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev K5:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kd:List E:=O 68719476735 6087156280 K5 (B 2015)
abbrev K6:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Ke:List E:=O 68719476735 6087156280 K6 (B 2027)
abbrev K7:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kf:List E:=O 68719476735 6087156280 K7 (B 2031)
abbrev K8:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kg:List E:=O 68719476735 6087156280 K8 (B 2039)
abbrev K9:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Kh:List E:=O 68719476735 6087156280 K9 (B 2043)
abbrev L3:List (ℕ×ℕ):=[(46182173376,9)]
abbrev Ki:List E:=O 68719476735 6087156280 L3 (B 2045)
abbrev L4:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kj:List E:=O 68719476735 6087156280 L4 (B 2046)
abbrev L6:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kk:List E:=O 68719476735 6087156280 L6 (B 2047)
abbrev L8:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kl:List E:=O 68719476735 6087156280 L8 (B 3039)
abbrev L9:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Km:List E:=O 68719476735 6087156280 L9 (B 3051)
abbrev M0:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kn:List E:=O 68719476735 6087156280 M0 (B 3055)
abbrev M1:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Ko:List E:=O 68719476735 6087156280 M1 (B 3063)
abbrev M2:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Kp:List E:=O 68719476735 6087156280 M2 (B 3067)
abbrev M3:List (ℕ×ℕ):=[(31146116928,9)]
abbrev Kq:List E:=O 68719476735 6087156280 M3 (B 3069)
abbrev M4:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Kr:List E:=O 68719476735 6087156280 M4 (B 3070)
abbrev M5:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Ks:List E:=O 68719476735 6087156280 M5 (B 3071)
abbrev M6:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kt:List E:=O 68719476735 6087156280 M6 (B 3551)
abbrev M7:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Ku:List E:=O 68719476735 6087156280 M7 (B 3563)
abbrev M8:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kv:List E:=O 68719476735 6087156280 M8 (B 3567)
abbrev M9:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kw:List E:=O 68719476735 6087156280 M9 (B 3575)
abbrev N0:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Kx:List E:=O 68719476735 6087156280 N0 (B 3579)
abbrev N1:List (ℕ×ℕ):=[(31146116928,9)]
abbrev Ky:List E:=O 68719476735 6087156280 N1 (B 3581)
abbrev N2:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Kz:List E:=O 68719476735 6087156280 N2 (B 3582)
abbrev N3:List (ℕ×ℕ):=[(68719214655,12)]
abbrev La:List E:=O 68719476735 6087156280 N3 (B 3583)
abbrev N4:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lb:List E:=O 68719476735 6087156280 N4 (B 3807)
abbrev N5:List (ℕ×ℕ):=[(67628437438,13)]
abbrev Lc:List E:=O 68719476735 6087156280 N5 (B 3819)
abbrev N6:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Ld:List E:=O 68719476735 6087156280 N6 (B 3823)
abbrev N7:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Le:List E:=O 68719476735 6087156280 N7 (B 3831)
abbrev N8:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Lf:List E:=O 68719476735 6087156280 N8 (B 3835)
abbrev N9:List (ℕ×ℕ):=[(31146116928,9)]
abbrev Lg:List E:=O 68719476735 6087156280 N9 (B 3837)
abbrev O0:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lh:List E:=O 68719476735 6087156280 O0 (B 3838)
abbrev O1:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Li:List E:=O 68719476735 6087156280 O1 (B 3839)
abbrev O2:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lj:List E:=O 68719476735 6087156280 O2 (B 3935)
abbrev O3:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Lk:List E:=O 68719476735 6087156280 O3 (B 3947)
abbrev O4:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Ll:List E:=O 68719476735 6087156280 O4 (B 3951)
abbrev O5:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lm:List E:=O 68719476735 6087156280 O5 (B 3959)
abbrev O6:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Ln:List E:=O 68719476735 6087156280 O6 (B 3963)
abbrev O7:List (ℕ×ℕ):=[(16110121920,10)]
abbrev Lo:List E:=O 68719476735 6087156280 O7 (B 3965)
abbrev O8:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lp:List E:=O 68719476735 6087156280 O8 (B 3966)
abbrev O9:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lq:List E:=O 68719476735 6087156280 O9 (B 3967)
abbrev P0:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lr:List E:=O 68719476735 6087156280 P0 (B 3999)
abbrev P1:List (ℕ×ℕ):=[(20401173715,9),(31632654336,9),(15711995,11),(42540466215,10),(20724920320,8)]
abbrev Ls:List E:=O 68719476735 6087156280 P1 (B 4011)
abbrev P2:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lt:List E:=O 68719476735 6087156280 P2 (B 4015)
abbrev P3:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lu:List E:=O 68719476735 6087156280 P3 (B 4023)
abbrev P4:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Lv:List E:=O 68719476735 6087156280 P4 (B 4027)
abbrev P5:List (ℕ×ℕ):=[(31146116928,9)]
abbrev Lw:List E:=O 68719476735 6087156280 P5 (B 4029)
abbrev P6:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lx:List E:=O 68719476735 6087156280 P6 (B 4030)
abbrev P7:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Ly:List E:=O 68719476735 6087156280 P7 (B 4031)
abbrev P8:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Lz:List E:=O 68719476735 6087156280 P8 (B 4063)
abbrev P9:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Ma:List E:=O 68719476735 6087156280 P9 (B 4075)
abbrev Q0:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Mb:List E:=O 68719476735 6087156280 Q0 (B 4079)
abbrev Q1:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Mc:List E:=O 68719476735 6087156280 Q1 (B 4087)
abbrev Q2:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Md:List E:=O 68719476735 6087156280 Q2 (B 4091)
abbrev Q3:List (ℕ×ℕ):=[(31146116928,9)]
abbrev Me:List E:=O 68719476735 6087156280 Q3 (B 4093)
abbrev Q4:List (ℕ×ℕ):=[(68719214655,12)]
abbrev Mf:List E:=O 68719476735 6087156280 Q4 (B 4094)
abbrev Q5:List (ℕ×ℕ):=[(67662508095,12)]
abbrev Mg:List E:=O 68719476735 6087156280 Q5 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:X 7341824 5243392 2098432 0x1ff 0 0 3 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:X 13962052416 5369758208 8592294208 0xfffff 32 34 6 w5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:X 26850100800 1077936640 25772164160 0x3ffff 0 0 5 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:X 23628177430 4300218384 19327959046 0x7ffffffff 133152 141409 8 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hW:X 3727374 1089544 2637830 0xfffff 32 33 5 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX:X 7989120 5284352 2704768 0x7ffffffff 545392672 579479584 6 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hY:X 28991139867 1073782808 27917357059 0x7ffffffff 2080 2080 6 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hZ:X 33286123551 5368750104 27917373447 0x3fffffffffffff 2080 2080 7 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:X 106522 40984 65538 0xff 0 0 3 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iB:X 208050 139312 68738 0xfffff 32 32 4 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iC:X 63351009339 1073913912 62277095427 0xffffffffffffff 545392672 596252768 7 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:X 67645993023 5368881208 62277111815 0xffffffffffffffffffff 2080 2080 8 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:X 7341852 5243416 2098436 0xfffff 32 33 5 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iF:X 7604061 5243416 2360645 0x7ffffffff 2080 2144 6 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iG:X 24696156183 5368717328 19327438855 0xffffffff 2080 2145 5 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:X 24702185495 5373960208 19328225287 0xfffffffffffffff 142971416741920 160840662263905 8 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iI:X 6922266 4235288 2686978 0xfffff 32 34 6 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:X 40812150822 4304404512 36507746310 0xfffff 32 35 7 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:X 23622410262 4294975504 19327434758 0x3ffff 0 0 7 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:X 7987230 5283864 2703366 0xfffffffff 8521760 8788065 7 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:X 14683704 12583480 2100224 0x3ffff 32 32 4 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:X 15441978 12755000 2686978 0xffffffff 2080 2144 6 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:X 12247086 9609256 2637830 0x7ffffffff 32 32 6 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:X 16506942 13803576 2703366 0x3fffffffffffff 545392672 562436192 8 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:X 6923930 4235800 2688130 0xfffffffff 32 32 7 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:X 56922210357 5382340656 51539869701 0x7ffffffff 545392672 579475488 6 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:X 64440483900 4308762680 60131721220 0x7fffffffffffffff 2233928386592 2373548644448 8 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:X 49404370990 4304576552 45099794438 0xffffffffffffffff 9150170671482912 9722056338184289 8 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:X 15179385 12747320 2432065 0xffffffffffffffff 8521760 9054240 7 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:X 63366475835 1086496824 62279979011 0x7ffffffffffffffffffffffff 142971416741920 156374970013792 9 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 545392672 613558434 11 H1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 35 11 H2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 35 11 H3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 32 34 11 H4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 545392672 613558562 11 H5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 8521760 9324770 11 H6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:X 67662508095 5382512696 62279995399 0x7fffffffffffffffffffffffffffffffffff 585610922974906400 640511878284056738 11 H7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:X 30072225820 4300242968 25771982852 0xfffffffff 133152 141473 8 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:X 6922266 4235288 2686978 0xfffff 32 35 7 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:X 32220241950 4300251160 27919990790 0x7fffffffffffffff 8521760 9316513 10 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:X 11811205131 1073782792 10737422339 0xfffff 32 34 6 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:X 208050 139312 68738 0xfffff 32 33 5 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:X 15445632 12755456 2690176 0xfffffffff 133152 141473 8 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:X 49404373888 4304577024 45099796864 0x7fffffffffffffff 8521760 9316513 10 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:X 11184768 8561152 2623616 0xfffff 32 33 5 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:X 11184810 8561192 2623618 0x7ffffffff 32 33 7 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:X 14909496 12746808 2162688 0x3fff 32 33 5 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:X 13312050 12722224 589826 0x3ffff 32 33 5 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:X 15441978 12755000 2686978 0xffffffff 133152 137312 7 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:X 14913024 12747264 2165760 0xfffff 32 34 6 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:X 14913080 12747320 2165760 0xffffffff 32 32 7 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:X 15445632 12755456 2690176 0xfffffffff 32 32 7 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:X 6923930 4235800 2688130 0xfffffffff 32 32 8 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:X 108186 41496 66690 0xfffff 32 33 5 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:X 15445690 12755512 2690178 0x7fffffffffffffff 2233928386592 2443358640225 9 H8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:X 15445690 12755512 2690178 0x7fffffffffffffff 32 32 9 H9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:X 15445690 12755512 2690178 0x7fffffffffffffff 9150170671482912 10007999171934369 9 I1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:X 3993615 1089544 2904071 0xffffffff 32 32 6 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:X 28991141595 1073783320 27917358275 0xfffffffffffffff 34905131040 37086701729 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:X 63351013115 1073914424 62277098691 0xffffffffffffffffffffffff 545392672 596523232 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:X 10119590 9576480 543110 0x7ffffffff 2080 2145 7 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:X 12250030 9609768 2640262 0xffffffffffffffff 545392672 596523105 9 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:X 30072225792 4300242944 25771982848 0xfffff 32 35 7 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:X 16110120975 5369798664 10740322311 0xfffffffffffffff 32 33 9 I3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:X 16110120975 5369798664 10740322311 0xfffffffffffffff 32 33 9 I4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:X 16110120975 5369798664 10740322311 0xfffffffffffffff 2233928386592 2443358906530 9 I6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:X 40812306470 4304543776 36507762694 0xfffffffff 133152 141473 8 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:X 64440483840 4308762624 60131721216 0xfffffffff 2080 2209 8 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:X 14377014 13770800 606214 0x7ffffffff 2080 2210 8 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:X 32212377630 4295008280 27917369350 0x7ffffffff 133152 137313 7 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:X 13315250 12722224 593026 0xfffffffff 32 32 6 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:X 57996435510 4308738096 53687697414 0xffffffffffffffff 34905131040 38177482849 10 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:X 12250030 9609768 2640262 0xffffffffffffffff 8521760 9054368 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:X 37581109475 1073881120 36507228355 0xffffffff 32 32 6 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:X 45108341376 8561152 45099780224 0x7ffffffff 32 32 6 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:X 3728270 1090056 2638214 0x7ffffffff 32 32 6 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:X 49404373934 4304577064 45099796870 0x7ffffffffffffffffffffffff 142971416741920 156374987057377 10 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:X 64440483900 4308762680 60131721220 0x7fffffffffffffff 32 32 9 I8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:X 64440483900 4308762680 60131721220 0x7fffffffffffffff 32 32 9 I9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:X 64440483900 4308762680 60131721220 0x7fffffffffffffff 2233928386592 2443359172770 9 J0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:X 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:X 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:X 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 545392672 596256930 12 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:X 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 32 33 12 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:X 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 38160443553 12 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:X 67628691390 5013414456 62615276934 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 31 12 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:X 44034165312 1082130944 42952034368 0x3ffff 0 0 6 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:X 45108169344 8389120 45099780224 0x3fff 0 0 5 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:X 46182173376 1082130944 45100042432 0x7ffffff 2080 2209 8 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:X 31146116928 5373952512 25772164416 0x7ffffffff 133152 141409 8 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:X 32220120960 4300210688 27919910272 0xffffffff 32 31 6 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:X 16110060480 5369758208 10740302272 0xffffffff 32 31 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:X 16110121920 5369799168 10740322752 0xfffffffffffffff 545392672 596523170 9 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:X 11451072 8561152 2889920 0x7ffffffff 2080 2144 6 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:X 11451115 8561192 2889923 0x7fffffffffffffff 133152 145504 8 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:X 212211 139312 72899 0xffffffff 32 32 6 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:X 7188507 4235288 2953219 0x7ffffffff 32 32 7 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:X 15711995 12755512 2956483 0x7ffffffffffffffffffffffff 34905131040 38177224800 10 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:X 7989150 5284376 2704774 0x7fffffffffffffff 32 33 9 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:X 7989150 5284376 2704774 0x7fffffffffffffff 32 33 9 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:X 7989150 5284376 2704774 0x7fffffffffffffff 142971416741920 156306250545379 9 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:X 20719939603 1107304464 19612635139 0xffffffff 32 35 7 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 L9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630073636 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((Z [(21,22),(22,33),(21,32),(20,30),(6,10),(6,8)] 13958644544 7341824 G G&&Z [(18,34),(21,31),(21,30),(21,22),(20,32),(18,33),(18,19),(6,9),(9,16),(8,14),(6,13)] 23628177408 13962052416 (B 4075) (B 4093))&&(Z [(22,19),(22,32),(16,30),(19,33),(16,13),(16,8),(14,6),(13,9),(9,4),(8,2),(6,1),(4,20),(2,18),(1,21)] 5857302 13962052416 (B 4075) (B 4093)&&Z [(32,30),(30,33),(30,31),(16,10),(14,6),(13,9),(10,4),(9,2),(6,1),(4,22),(2,18),(1,21)] 23622410262 26850100800 (B 4075) (B 4093)))&&((Z [(16,33),(22,32),(4,14),(14,30),(4,2),(16,31),(2,13),(14,19),(13,21),(4,18),(2,15),(1,12)] 31146233856 23628177430 (B 3583) (B 4075)&&Z [(19,10),(19,9),(19,8),(10,22),(9,21),(8,20),(10,15),(9,14),(8,13)] 3727360 7341824 G G)&&(Z [(3,9),(2,8),(1,7)] 3728256 3727374 G G&&Z [(20,22),(14,16),(2,3),(3,10),(2,9),(1,7)] 6923904 3727374 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((Z [(19,21),(8,9),(10,16),(9,14),(8,13)] 5857280 7341824 G G&&Z [(10,16),(9,15),(8,14)] 7454720 7341824 G G)&&(Z [(19,22),(19,20),(22,34),(21,33),(20,32),(19,30),(7,10),(10,12),(12,8),(10,4),(9,3),(8,2),(7,0),(4,13),(3,15),(2,16),(0,14)] 31138631709 7989120 G G&&Z [(19,21),(19,20),(21,34),(20,33),(19,30),(1,16),(12,2),(2,13),(3,15),(2,4),(1,0),(0,14)] 26843648025 3727374 G G))&&((Z [(19,20),(21,33),(20,31),(19,30),(12,14),(0,2)] 11811205131 3727374 G G&&Z [(33,35),(15,17),(3,5)] 54761041971 28991139867 G G)&&(Z [(15,17),(3,5)] 204850 106522 G G&&Z [(11,35),(10,34),(7,31)] 53687296050 208050 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((Z [(10,35),(8,33),(9,30),(10,5),(9,3),(8,0),(5,22),(3,20),(0,21)] 44023414825 7341824 G G&&Z [(30,32),(12,14),(0,2)] 66572247102 63351009339 G G)&&(Z [(13,1),(13,7),(1,22),(7,21),(13,18),(1,9),(7,16),(9,4),(7,6),(6,10),(4,17),(3,5),(1,0),(0,11)] 6555225 208050 G G&&Z [(22,18),(22,20),(22,3),(21,34),(20,4),(3,0),(18,2),(2,32),(4,31),(0,30),(3,19),(4,9),(3,1),(2,10),(1,6),(0,8)] 24702091287 7604061 G G))&&((Z [(21,34),(3,10),(3,18),(3,0),(3,6),(10,32),(9,30),(0,16),(6,14),(4,20),(3,12),(0,8)] 22554169365 7604061 G G&&Z [(15,14),(14,32),(13,3),(2,1),(15,31),(14,21),(13,20),(1,19),(3,30),(2,18),(1,12)] 7518056448 3727374 G G)&&(Z [(15,22),(15,21),(15,16),(14,19),(13,20),(3,4),(1,2)] 5857302 3727374 G G&&Z [(22,32),(21,31),(20,30),(10,14),(9,13),(8,12)] 7516221440 7341824 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((Z [(21,22),(22,34),(21,32),(20,30),(4,2),(4,9),(2,10),(0,8)] 22548578325 7341824 G G&&Z [(3,2),(2,13),(1,34),(13,15),(1,14),(1,19),(15,32),(14,21),(13,20),(3,31),(2,22),(1,16)] 23628177408 3727374 G G)&&(Z [(21,34),(9,30),(10,18),(9,4),(4,20),(0,8)] 18258067473 7341824 G G&&Z [(19,16),(19,10),(16,21),(10,9),(10,13),(9,4),(4,20),(1,8)] 4792338 7341824 G G))&&((Z [(14,33),(2,21),(16,34),(14,32),(14,15),(13,30),(12,31),(4,22),(2,20),(2,3),(1,18),(0,19)] 28998217755 24702185495 G G&&Z [(19,8),(10,21),(9,22),(8,20),(10,16),(9,15),(8,13)] 6922240 7341824 G G)&&(Z [(4,22),(4,20),(16,1),(4,13),(13,19),(13,14),(4,3),(3,15),(1,21),(1,2)] 7454748 6922266 (B 3583) (B 4075)&&Z [(20,30),(8,2),(6,0),(3,9),(2,33),(0,21)] 13962051597 13962052416 (B 3583) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((Z [(4,15),(4,3),(16,35),(15,32),(3,23),(3,13),(4,20),(3,5),(1,2)] 38664142884 106522 G G&&Z [(31,34),(4,13),(2,14),(1,16)] 23622410262 23622410262 (B 3966) (B 3051))&&(Z [(22,32),(16,31),(14,19),(4,30),(2,18),(1,12)] 24702185472 23628177430 (B 3967) (B 4075)&&Z [(19,35),(31,33),(19,13),(19,22),(22,4),(1,34),(4,30),(19,23),(13,16),(4,20),(16,2),(2,32),(1,21),(13,18),(1,14),(4,17),(2,15),(1,12)] 61218459648 23628177430 (B 4031) (B 4075)))&&((Z [(33,35),(21,34),(21,9),(21,17),(16,12),(17,30),(16,18),(12,6),(9,5),(6,4),(6,0),(5,32),(4,20),(0,8)] 52613550129 13962052416 (B 4031) (B 4093)&&Z [(10,16),(9,15),(8,14)] 7454748 7341852 G G)&&(Z [(19,8),(10,21),(9,22),(8,20),(10,16),(9,15),(8,13),(3,4),(1,2)] 6922266 7341852 G G&&Z [(22,20),(20,23),(10,8),(8,11)] 14683648 7341824 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((Z [(5,23),(19,11),(11,3),(3,21),(11,17),(3,16),(9,13),(5,4),(4,22),(3,1),(1,10)] 13312050 14683704 G G&&Z [(15,22),(17,23),(15,21),(15,16),(14,19),(13,20),(3,4),(1,2)] 14377014 12247086 G G)&&(Z [(13,20),(17,23),(16,21),(15,22),(13,19),(13,14),(3,4),(1,2)] 15974460 15441978 G G&&Z [(33,21),(21,35),(21,9),(21,30),(21,18),(18,23),(18,6),(9,5),(6,3),(6,0),(5,32),(3,20),(0,8)] 44034162729 13962052416 (B 4031) (B 4093)))&&((Z [(31,21),(21,15),(15,32),(13,20),(12,8),(9,3),(8,1),(3,30),(1,18),(0,6)] 11811205131 13962052416 (B 4031) (B 4093)&&Z [(31,1),(19,35),(19,17),(19,5),(17,22),(1,34),(1,16),(13,4),(5,20),(4,32),(1,14),(1,2)] 57982279734 23628177430 (B 3839) (B 4075))&&(Z [(1,19),(7,13),(7,3),(3,9),(3,15),(19,35),(3,4),(1,10),(15,22),(1,16),(13,34),(10,33),(9,32),(7,23),(4,20),(3,17),(1,14)] 64440483840 6923930 (B 3839) (B 4075)&&Z [(1,13),(13,3),(3,35),(13,15),(19,33),(1,32),(15,23),(13,20),(4,5),(3,22),(1,16),(1,2)] 47256174636 6922266 (B 3839) (B 4075))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:(((Z [(1,19),(1,13),(19,34),(15,20),(13,33),(3,22),(2,16),(1,32)] 30072225820 7987230 G G&&Z [(14,2),(20,17),(17,5),(2,35),(20,23),(14,34),(17,13),(5,32),(14,19),(13,22),(5,15),(1,3),(3,16),(2,21),(1,4)] 55848419380 12247086 G G)&&(Z [(22,3),(21,34),(20,4),(3,2),(2,32),(4,30),(3,18),(4,9),(3,0),(2,10),(0,8)] 22554083349 7341852 G G&&Z [(21,22),(20,3),(22,35),(21,32),(20,4),(3,2),(2,30),(4,23),(3,18),(4,9),(4,5),(3,0),(2,10),(0,8)] 39738146853 7341852 G G))&&((Z [(11,10),(10,9),(9,35),(9,3),(11,34),(10,32),(9,20),(5,23),(4,22),(3,2),(2,21)] 55848206388 14683704 G G&&Z [(10,35),(8,34),(9,30),(10,5),(9,4),(8,0),(5,22),(4,20),(0,21)] 52613349425 7341824 G G)&&(Z [(10,8),(10,9),(9,22),(22,20),(8,35),(20,34),(8,21),(10,30),(9,23),(8,18)] 52626194432 7341824 G G&&Z [(18,33),(33,0),(18,30),(30,21),(18,20),(18,17),(21,2),(20,32),(18,15),(17,23),(15,5),(0,35),(5,22),(0,14),(0,4),(2,34),(0,3)] 47256354860 56922210357 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:(((Z [(19,20),(21,35),(20,34),(19,32),(3,17),(1,16),(3,15),(1,13),(3,5),(2,14),(1,4)] 55834787892 3727374 G G&&Z [(10,8),(8,4),(4,35),(10,33),(9,32),(8,23),(4,22),(4,5),(3,20),(2,21)] 47256174636 7341852 G G)&&(Z [(10,8),(8,4),(4,35),(4,22),(3,20),(2,21),(10,33),(9,32),(8,23),(4,17),(3,15),(2,14)] 47256354816 7341852 G G&&Z [(16,22),(22,33),(16,32),(14,21),(10,31),(9,3),(8,2),(3,13),(2,19),(1,7)] 15036112910 7989120 G G))&&((Z [(10,8),(10,9),(9,6),(8,4),(4,35),(6,0),(0,33),(10,32),(9,31),(8,23),(6,19),(4,22),(4,5),(3,20),(2,21),(0,18),(0,1)] 49404182574 7604061 G G&&Z [(10,9),(10,8),(9,4),(4,35),(8,32),(8,3),(8,2),(4,22),(3,21),(2,20),(10,31),(9,23),(8,19),(4,17),(3,14),(2,13)] 40812306432 7341852 G G)&&(Z [(21,35),(20,32),(19,31),(15,17),(3,5)] 40802344998 3727374 G G&&Z [(21,33),(20,32),(19,31)] 15032442894 3727374 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((Z [(2,34),(20,30),(30,32),(20,17),(2,5),(2,22),(20,23),(14,18),(18,35),(17,13),(5,1),(5,16),(14,19),(13,12),(12,31),(5,15),(3,4),(2,21),(1,0),(0,33)] 56922427445 49404370990 G G&&Z [(16,21),(11,10),(11,1),(10,19),(1,13),(4,23),(3,17),(1,9)] 14913080 15441978 G G)&&(Z [(22,20),(20,23),(4,2),(2,0),(0,10),(10,8),(8,17),(4,16),(3,15),(2,12),(0,11)] 15179328 7604061 G G&&Z [(13,1),(1,7),(7,22),(7,4),(13,21),(7,10),(1,18),(10,15),(7,12),(4,17),(3,5),(1,0),(0,11)] 6656025 208050 G G))&&((Z [(13,7),(7,23),(1,21),(13,18),(1,16),(7,9),(9,4),(7,6),(6,10),(4,17),(4,3),(3,5),(1,0),(0,11)] 10750569 208050 G G&&Z [(0,18),(0,12),(6,10),(18,35),(16,21),(6,9),(12,34),(0,33),(10,31),(9,19),(6,13),(4,23),(3,17),(0,11),(0,1)] 62292467770 15179385 G G)&&(Z [(33,31),(33,34),(31,35),(15,13),(16,12),(12,3),(16,1),(15,4),(13,23),(12,0),(4,22),(3,21),(1,18),(0,17)] 61218459648 28991139867 G G&&Z [(21,20),(21,3),(21,1),(20,35),(19,33),(3,2),(2,30),(1,23),(3,18),(2,15),(3,13),(2,5),(1,0),(0,14)] 44034162729 3727374 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((Z [(19,20),(21,35),(20,31),(19,30),(15,17),(12,14),(3,5),(0,2)] 37581107235 3727374 G G&&Z [(19,20),(19,3),(21,35),(20,31),(19,1),(3,2),(2,15),(15,30),(1,23),(1,14),(3,18),(2,17),(1,12)] 37590282240 3727374 G G)&&(Z [(21,22),(21,3),(22,35),(21,1),(20,4),(19,33),(3,2),(2,32),(4,30),(1,23),(3,18),(4,15),(4,5),(3,13),(2,16),(1,0),(0,14)] 48330178605 7987230 G G&&Z [(21,22),(20,3),(22,35),(21,1),(20,4),(19,33),(3,2),(2,15),(1,32),(15,13),(1,16),(13,30),(1,14),(4,23),(3,18),(2,17),(1,12)] 48330362880 7987230 G G))&&((Z [(21,19),(21,22),(21,20),(22,3),(21,1),(20,4),(19,34),(3,2),(2,33),(4,32),(1,30),(3,18),(4,15),(3,13),(2,16),(1,0),(0,14)] 31146115101 7987230 G G&&Z [(21,22),(20,3),(22,35),(21,32),(20,4),(19,1),(3,2),(2,15),(1,31),(15,30),(1,16),(1,14),(4,23),(3,18),(2,17),(1,12)] 41886314496 7987230 G G)&&(((B 3967)).all (fun a=>a==63||((B 3966)).contains a)&&((B 3967)).all (fun a=>a==34905131040||((B 1919)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m5:((((G).all (fun a=>a==4363141380||((B 3839)).contains a)&&(G).all (fun a=>a==1090785345||((B 4031)).contains a))&&((G).all (fun a=>a==2181570690||((B 3967)).contains a)&&(G).all (fun a=>a==8726282760||((B 3583)).contains a)))&&((Z [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 68719214655 67662508095 G G&&Z [(18,34),(18,30),(21,33),(20,32),(18,22),(6,9),(6,8),(9,16),(8,15),(6,14)] 30072225792 13962052416 (B 4075) (B 4093))&&(Z [(19,21),(19,20),(21,34),(20,33),(19,32),(1,16),(1,13),(3,15),(2,14),(1,4)] 30064885788 3727374 G G&&((B 3051)).all (fun a=>((B 4075)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m6:(((((B 3051)).all (fun a=>((B 4075)).contains a)&&Z [(21,9),(9,33),(21,30),(9,15),(15,22),(10,12),(9,3),(3,20),(0,8)] 9663713289 7341824 G G)&&(Z [(22,21),(22,19),(22,30),(21,33),(19,31),(12,16),(0,3),(0,1),(3,10),(1,9),(0,7)] 6923904 11811205131 (B 3051) (B 4011)&&Z [(22,20),(20,23),(4,2),(2,10),(10,8),(8,17),(4,16),(3,15),(2,11)] 14913024 7341852 G G))&&((Z [(5,23),(4,22),(1,19)] 13315200 208050 (B 4075) (B 4075)&&((B 3051)).all (fun a=>((B 4075)).contains a))&&(Z [(20,22),(14,16),(8,10)] 12249984 15445632 (B 3819) (B 3051)&&Z [(21,22),(22,35),(21,1),(19,33),(3,15),(1,32),(15,13),(1,16),(13,23),(4,20),(3,17),(1,14)] 47256354816 6922266 (B 3819) (B 3051))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k5:(((Z [(21,22),(22,35),(21,32),(19,1),(3,15),(1,31),(15,23),(1,16),(4,20),(3,17),(1,14)] 40812306432 6922266 (B 3819) (B 3051)&&Z [(30,32),(12,14),(0,1),(3,9),(1,8),(0,7)] 15032443776 11811205131 (B 3819) (B 4011))&&(Z [(13,1),(1,15),(15,23),(15,3),(13,21),(3,16),(1,4),(4,17),(3,11),(1,9)] 10652160 106522 G G&&Z [(15,13),(16,3),(16,1),(15,4),(13,23),(4,22),(3,21),(1,17)] 14909440 106522 G G))&&((((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 2027)).all (fun a=>((B 4075)).contains a))&&(((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 2027)).all (fun a=>((B 4075)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 4075)).all (fun a=>a==17452565520||((B 3051)).contains a))&&(((B 4075)).all (fun a=>a==34905131040||((B 2027)).contains a)&&Z [(18,21),(18,20),(21,34),(20,33),(19,31),(18,30),(12,16),(12,14),(0,3),(0,2),(3,10),(2,9),(1,7),(0,6)] 28991141568 3993615 (B 4075) (B 4075)))&&((Z [(31,33),(16,10),(13,9),(12,6),(10,4),(9,1),(6,0),(4,22),(1,21),(0,18)] 20401172499 26850100800 (B 4075) (B 4093)&&Z [(10,7),(7,34),(7,17),(11,33),(10,31),(7,15),(3,5)] 27917393946 208050 (B 4075) (B 4075))&&(Z [(19,21),(19,20),(21,35),(20,33),(19,30),(13,17),(13,12),(12,14),(1,3),(1,2),(3,11),(2,9),(1,6)] 44023585344 3727374 G G&&Z [(11,35),(10,34),(7,31)] 53687296050 208050 (B 4075) (B 4075))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k6:(((Z [(30,32),(12,14),(6,8),(0,2)] 66572251070 63351013115 (B 4075) (B 4075)&&Z [(3,1),(4,15),(1,23),(15,20),(1,16),(3,19),(4,17),(1,14),(4,9),(4,5),(3,2),(2,10),(1,7)] 10117158 108186 (B 4075) (B 4075))&&(Z [(5,4),(5,1),(4,23),(4,16),(1,20),(1,10),(5,19),(4,14),(1,8)] 10119552 208050 (B 4075) (B 4075)&&((B 3947)).all (fun a=>((B 4075)).contains a)))&&((((B 3947)).all (fun a=>((B 4075)).contains a)&&((B 3947)).all (fun a=>((B 4075)).contains a))&&(((B 3947)).all (fun a=>((B 4075)).contains a)&&Z [(30,22),(22,18),(21,33),(20,32),(18,34),(12,16)] 13962104832 30072225792 (B 3563) (B 3563))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((Z [(31,21),(30,22),(22,19),(21,18),(20,32),(19,33),(18,34),(13,12),(13,15),(12,16)] 7518056448 30072225792 (B 3947) (B 3563)&&Z [(9,15),(8,14),(6,12)] 13962104832 13962052416 (B 4075) (B 4093))&&(Z [(21,22),(19,20),(22,33),(21,32),(20,31),(19,30),(12,16),(12,14),(3,2),(1,0),(3,9),(2,10),(1,7),(0,8)] 16106188815 7989120 G G&&Z [(31,33),(19,21),(8,9),(9,14),(8,13),(6,12)] 7518056448 13962052416 (B 4075) (B 4093)))&&((((B 4075)).all (fun a=>a==2181570690||((B 3947)).contains a)&&((B 4075)).all (fun a=>a==8726282760||((B 3563)).contains a))&&(Z [(18,34),(18,30),(21,33),(20,32),(19,31),(18,22),(12,16),(0,3),(0,2),(0,1),(3,10),(2,9),(1,8),(0,7)] 32220243840 16110120975 (B 4075) (B 4075)&&Z [(21,22),(22,35),(21,32),(19,1),(3,15),(1,31),(15,23),(1,16),(4,20),(3,17),(1,14)] 40812306432 6922266 (B 4075) (B 4075))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((((B 3947)).all (fun a=>((B 4075)).contains a)&&Z [(21,22),(22,35),(21,1),(19,33),(3,15),(1,32),(15,13),(1,16),(13,23),(4,20),(3,17),(1,14)] 47256354816 6922266 (B 4075) (B 4075))&&(Z [(11,10),(10,7),(7,5),(5,4),(4,1),(1,13),(13,35),(11,34),(10,33),(7,23),(5,22),(4,21),(1,15)] 60144451584 208050 (B 4075) (B 4075)&&((B 2027)).all (fun a=>((B 4075)).contains a)))&&((((B 2027)).all (fun a=>((B 4075)).contains a)&&Z [(31,33),(19,21),(13,15)] 57996435456 64440483840 (B 2027) (B 2027))&&(((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 3563)).all (fun a=>((B 4075)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((Z [(33,35),(15,17),(3,5)] 57982279734 32212377630 (B 2027) (B 3563)&&Z [(11,35),(10,34),(7,31)] 53700403250 13315250 (B 4075) (B 4075))&&(((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 2027)).all (fun a=>((B 4075)).contains a)))&&((Z [(22,23),(4,3),(3,2),(2,10),(10,17),(4,15),(3,14),(2,11)] 11717376 7341852 G G&&Z [(16,22),(22,33),(16,32),(14,21),(10,31),(9,13),(8,19)] 15036113792 7989120 G G)&&(Z [(30,32),(12,14),(6,8),(0,2)] 40802347430 37581109475 (B 4075) (B 4075)&&Z [(21,33),(20,32),(19,31)] 15032443790 3728270 (B 4075) (B 4075))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((((B 4075)).all (fun a=>a==17452565520||((B 3051)).contains a)&&((B 4075)).all (fun a=>a==34905131040||((B 2027)).contains a))&&(((B 3947)).all (fun a=>((B 4075)).contains a)&&((B 3947)).all (fun a=>((B 4075)).contains a)))&&((((B 3947)).all (fun a=>((B 4075)).contains a)&&((B 4075)).all (fun a=>a==34905131040||((B 2027)).contains a))&&(((B 4075)).all (fun a=>a==2181570690||((B 3947)).contains a)&&((B 4075)).all (fun a=>a==4363141380||((B 3819)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((((B 4075)).all (fun a=>a==17452565520||((B 3051)).contains a)&&Z [(18,34),(18,30),(21,33),(20,32),(18,22),(6,10)] 30072112896 13962052416 (B 4093) (B 4093))&&(Z [(17,29),(16,28),(15,27),(14,26),(13,25)] 67628437438 66588503998 (B 4075) (B 4075)&&((B 3965)).all (fun a=>((B 4093)).contains a)))&&((Z [(30,18),(30,20),(20,8),(30,32),(20,14),(14,13),(20,22),(8,10),(18,34),(14,21),(13,9),(10,33),(10,12),(9,6),(8,19),(6,31)] 7518056896 32220120960 (B 3965) (B 3965)&&Z [(21,33),(20,32),(19,31),(3,9),(2,8),(1,7)] 15032443776 3727374 G G)&&(Z [(19,20),(21,33),(20,31),(19,30),(12,14),(1,2),(3,9),(2,7),(1,6)] 11811205824 3727374 G G&&((B 3965)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((Z [(34,33),(33,16),(21,9),(21,12),(9,10),(12,4),(16,35),(13,23),(12,11),(11,1),(10,31),(9,0),(0,19),(0,7),(4,30),(1,18),(0,6)] 20401173715 46182173376 (B 4011) (B 2045)&&Z [(10,28),(9,27),(8,26),(6,24)] 31632654336 31146116928 (B 4075) (B 4093))&&(Z [(13,1),(1,7),(7,23),(7,5),(13,21),(5,11),(11,16),(1,18),(7,15),(1,10),(5,12),(4,9),(1,6)] 10918464 208050 G G&&Z [(5,23),(4,22),(1,19),(0,18)] 13581504 212211 (B 4075) (B 4075)))&&((Z [(19,2),(20,22),(19,21),(13,1),(14,16),(13,15),(4,32),(2,34),(1,33)] 5857302 30072225792 (B 3947) (B 3563)&&((B 4075)).all (fun a=>a==2181570690||((B 3947)).contains a))&&(((B 4075)).all (fun a=>a==17452565520||((B 3051)).contains a)&&Z [(21,22),(20,15),(19,16),(19,13),(20,14),(22,35),(21,32),(20,4),(19,1),(1,2),(16,31),(15,30),(14,29),(13,26),(2,25),(4,24),(3,23),(1,18),(4,9),(4,5),(3,0),(2,10),(1,7),(0,8)] 42540466215 7989150 (B 4075) (B 4075))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((Z [(21,9),(9,22),(22,31),(21,30),(9,25),(9,20),(10,24),(9,13),(8,12)] 3271569408 7341824 G G&&Z [(4,22),(1,19),(0,18)] 20724920320 20719939603 (B 4011) (B 4011))&&(((B 2027)).all (fun a=>((B 4075)).contains a)&&((B 3051)).all (fun a=>((B 4075)).contains a)))&&((((B 3069)).all (fun a=>((B 4093)).contains a)&&((B 3563)).all (fun a=>((B 4075)).contains a))&&(((B 3581)).all (fun a=>((B 4093)).contains a)&&((B 3819)).all (fun a=>((B 4075)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:((((B 3837)).all (fun a=>((B 4093)).contains a)&&(((B 3947)).all (fun a=>((B 4075)).contains a)&&((B 4011)).all (fun a=>((B 4075)).contains a)))&&(((B 4011)).all (fun a=>((B 4075)).contains a)&&(((B 4011)).all (fun a=>((B 4075)).contains a)&&((B 4029)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:b4.all (oE 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:i7.all (oF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oK:oM.all (oG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oL:oN.all (oH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jU:kT.all (iV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jV:kU.all (iW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jW:kV.all (iX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jX:kW.all (iY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jY:kX.all (iZ 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jZ:kY.all (jA 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:kZ.all (jB 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kB:lA.all (jC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kC:lB.all (jD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kD:lC.all (jE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kE:lD.all (jF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kF:lE.all (jG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kG:lF.all (jH 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kH:lG.all (jI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kI:lH.all (jJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kJ:lI.all (jK 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kK:lJ.all (jL 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kL:lK.all (jM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kM:lL.all (jN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kN:lM.all (jO 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kO:lN.all (jP 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kP:lO.all (jQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kQ:lP.all (jR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kR:lQ.all (jS 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kS:lR.all (jT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zv:bS.all (Xy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:Hu.all (Fv 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:Hv.all (Fw 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:Hw.all (Fx 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:Hx.all (Fy 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hy.all (Fz 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:Hz.all (Ga 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:K2=k9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:(k9.take 6).all (k8 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:((k9.drop 6).take 7).all (k8 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:((k9.drop 13).take 1).all (k8 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:(k9.drop 14).all (k8 11)=true:=by decide +kernel
lemma Eo:k9.all (k8 11)=true:=x3 k9 (k8 11) 6 Dv (A7 k9 (k8 11) 6 7 Dw (A7 k9 (k8 11) 13 1 Dx Dy))
lemma Hc:K2.all (k8 11)=true:=A0 Ef Eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zw:bT.all (Xz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:bU.all (Ya 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:bV.all (Yb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:bW.all (Yc 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:bX.all (Yd 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:bY.all (Ye 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:bZ.all (Yf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aD:cA.all (Yg 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:cB.all (Yh 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aF:cC.all (Yi 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:cD.all (Yj 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:cE.all (Yk 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:cF.all (Yl 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:cG.all (Ym 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aK:cH.all (Yn 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aL:cI.all (Yo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:cJ.all (Yp 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hd:Ia.all (Gb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:Ib.all (Gc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:Ic.all (Gd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aN:cK.all (Yq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aO:cL.all (Yr 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aP:cM.all (Ys 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aQ:cN.all (Yt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aR:cO.all (Yu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aS:cP.all (Yv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hg:Id.all (Ge 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:Ie.all (Gf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:If.all (Gg 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aT:cQ.all (Yw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aU:cR.all (Yx 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aV:cS.all (Yy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aW:cT.all (Yz 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aX:cU.all (Za 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:W0=v5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:v5.all (fun s=>!i5 4308738096 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gs:(x8.take 3).all (t1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:(x8.drop 3).all (t1 9)=true:=by decide +kernel
lemma Ud:x8.all (t1 9)=true:=x3 x8 (t1 9) 3 Gs Gt
lemma Ue:v5.all (t1 10)=true:=E6 57996435510 4308738096 53687697414 0xffffffffffffffff 34905131040 7 v5 Zu Ud
lemma aY:W0.all (t1 10)=true:=A0 Ub Ue
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aZ:cV.all (Zb 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bA:cW.all (Zc 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:cX.all (Zd 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:cY.all (Ze 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:cZ.all (Zf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:Ig.all (Gh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:Ih.all (Gi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:Ii.all (Gj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:Ij.all (Gk 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:Ik.all (Gl 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:Il.all (Gm 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:Im.all (Gn 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:K3=p0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:(p0.take 1).all (j1 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:(p0.drop 1).all (fun s=>!i5 4308771384 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cz:(q5.take 5).all (j1 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:((q5.drop 5).take 10).all (j1 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:(q5.drop 15).all (j1 11)=true:=by decide +kernel
lemma Dl:q5.all (j1 11)=true:=x3 q5 (j1 11) 5 Cz (A7 q5 (j1 11) 5 10 Da Db)
lemma Ea:(p0.drop 1).all (j1 12)=true:=E6 66588503998 4308771384 62279732614 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 9 (p0.drop 1) Dt Dl
lemma Ep:p0.all (j1 12)=true:=x3 p0 (j1 12) 1 Dz Ea
lemma Hq:K3.all (j1 12)=true:=A0 Eg Ep
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bE:dA.all (Zg 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:dB.all (Zh 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bG:dC.all (Zi 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:dD.all (Zj 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:dE.all (Zk 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:dF.all (Zl 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:dG.all (Zm 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:dH.all (Zn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:dI.all (Zo 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:dJ.all (Zp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:dK.all (Zq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:dL.all (Zr 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:dM.all (Zs 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:In.all (Go 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:Io.all (Gp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Ip.all (Gq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR:dN.all (Zt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Kd;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Ke;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Kf;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Kg;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Kh;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Ki;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Kj;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kk;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Kl;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Km;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Kn;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Ko;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Kp;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Kq;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Kr;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Ks;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Kt;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Ku;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Kv;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Kw;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Kx;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Ky;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Kz;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=La;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Lb;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Lc;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Ld;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Le;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Lf;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Lg;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Lh;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Li;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:(let inpw:=Lj;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:(let inpw:=Lk;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(let inpw:=Ll;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:(let inpw:=Lm;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:(let inpw:=Ln;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:(let inpw:=Lo;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:(let inpw:=Lp;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(let inpw:=Lq;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:(let inpw:=Lr;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:(let inpw:=Ls;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630073636 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 630073636 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:(let inpw:=Lt;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:(let inpw:=Lu;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:(let inpw:=Lv;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:(let inpw:=Lw;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:(let inpw:=Lx;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:(let inpw:=Ly;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:(let inpw:=Lz;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:(let inpw:=Ma;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:(let inpw:=Mb;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:(let inpw:=Mc;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:(let inpw:=Md;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:(let inpw:=Me;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:(let inpw:=Mf;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:(let inpw:=Mg;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 7341824 G 3:=a8 oA Y oI
lemma s1:H 13958644544 G 3:=a1 (M':=7341824) (A':=G) [(21,22),(22,33),(21,32),(20,30),(6,10),(6,8)] (a5 (c1 n6)) s0
lemma d7:H 13962052416 (B 4093) 6:=a8 oB (F (a4 4093 (a3 s1)) Y) oJ
lemma Ax:H 23628177408 (B 4075) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(18,34),(21,31),(21,30),(21,22),(20,32),(18,33),(18,19),(6,9),(9,16),(8,14),(6,13)] (a6 (c1 n6)) d7
lemma Ay:H 5857302 (B 4075) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(22,19),(22,32),(16,30),(19,33),(16,13),(16,8),(14,6),(13,9),(9,4),(8,2),(6,1),(4,20),(2,18),(1,21)] (a5 (b6 n6)) d7
lemma C9:H 26850100800 (B 4093) 5:=a8 oC Y oK
lemma oO:H 23622410262 (B 4075) 5:=a1 (M':=26850100800) (A':=(B 4093)) [(32,30),(30,33),(30,31),(16,10),(14,6),(13,9),(10,4),(9,2),(6,1),(4,22),(2,18),(1,21)] (a6 (b6 n6)) C9
lemma w6:H 23628177430 (B 4075) 8:=a8 oD (F Ax (F Ay (F oO Y))) oL
lemma oP:H 31146233856 (B 3583) 8:=a1 (M':=23628177430) (A':=(B 4075)) [(16,33),(22,32),(4,14),(14,30),(4,2),(16,31),(2,13),(14,19),(13,21),(4,18),(2,15),(1,12)] (a5 (c3 n6)) w6
lemma oQ:H 3727360 G 3:=a1 (M':=7341824) (A':=G) [(19,10),(19,9),(19,8),(10,22),(9,21),(8,20),(10,15),(9,14),(8,13)] (a6 (c3 n6)) s0
lemma e3:H 3727374 G 5:=a8 hW (F oQ Y) jU
lemma y1:H 3728256 G 5:=a1 (M':=3727374) (A':=G) [(3,9),(2,8),(1,7)] (a5 (b7 n6)) e3
lemma C4:H 6923904 G 5:=a1 (M':=3727374) (A':=G) [(20,22),(14,16),(2,3),(3,10),(2,9),(1,7)] (a6 (b7 n6)) e3
lemma lS:H 5857280 G 3:=a1 (M':=7341824) (A':=G) [(19,21),(8,9),(10,16),(9,14),(8,13)] (a5 (c1 n7)) s0
lemma Ae:H 7454720 G 3:=a1 (M':=7341824) (A':=G) [(10,16),(9,15),(8,14)] (a6 (c1 n7)) s0
lemma w2:H 7989120 G 6:=a8 hX (F y1 (F C4 (F lS (F s0 (F Ae Y))))) jV
lemma lT:H 31138631709 G 6:=a1 (M':=7989120) (A':=G) [(19,22),(19,20),(22,34),(21,33),(20,32),(19,30),(7,10),(10,12),(12,8),(10,4),(9,3),(8,2),(7,0),(4,13),(3,15),(2,16),(0,14)] (a5 (b6 n7)) w2
lemma C5:H 26843648025 G 5:=a1 (M':=3727374) (A':=G) [(19,21),(19,20),(21,34),(20,33),(19,30),(1,16),(12,2),(2,13),(3,15),(2,4),(1,0),(0,14)] (a6 (b6 n7)) e3
lemma y2:H 11811205131 G 5:=a1 (M':=3727374) (A':=G) [(19,20),(21,33),(20,31),(19,30),(12,14),(0,2)] (a5 (c3 n7)) e3
lemma C6:H 28991139867 G 6:=a8 hY (F C5 (F y2 Y)) jW
lemma lU:H 33286123551 G 7:=a8 hZ (F lT (F C6 Y)) jX
lemma lV:H 54761041971 G 6:=a1 (M':=28991139867) (A':=G) [(33,35),(15,17),(3,5)] (a6 (c3 n7)) C6
lemma t8:H 106522 G 3:=a8 iA Y jY
lemma C7:H 204850 G 3:=a1 (M':=106522) (A':=G) [(15,17),(3,5)] (a5 (b7 n7)) t8
lemma w3:H 208050 G 4:=a8 iB (F C7 Y) jZ
lemma lW:H 53687296050 G 4:=a1 (M':=208050) (A':=G) [(11,35),(10,34),(7,31)] (a6 (b7 n7)) w3
lemma lX:H 44023414825 G 3:=a1 (M':=7341824) (A':=G) [(10,35),(8,33),(9,30),(10,5),(9,3),(8,0),(5,22),(3,20),(0,21)] (a5 (c1 n8)) s0
lemma Af:H 63351009339 G 7:=a8 iC (F lV (F C5 (F y2 (F lW (F lX Y))))) kA
lemma lY:H 66572247102 G 7:=a1 (M':=63351009339) (A':=G) [(30,32),(12,14),(0,2)] (a6 (c1 n8)) Af
lemma Ag:H 67645993023 G 8:=a8 iD (F lU (F lY Y)) kB
lemma j8:H 7341852 G 5:=a8 iE (F s0 Y) kC
lemma lZ:H 6555225 G 4:=a1 (M':=208050) (A':=G) [(13,1),(13,7),(1,22),(7,21),(13,18),(1,9),(7,16),(9,4),(7,6),(6,10),(4,17),(3,5),(1,0),(0,11)] (a5 (b6 n8)) w3
lemma y3:H 7604061 G 6:=a8 iF (F j8 (F lZ Y)) kD
lemma mA:H 24702091287 G 6:=a1 (M':=7604061) (A':=G) [(22,18),(22,20),(22,3),(21,34),(20,4),(3,0),(18,2),(2,32),(4,31),(0,30),(3,19),(4,9),(3,1),(2,10),(1,6),(0,8)] (a6 (b6 n8)) y3
lemma mB:H 22554169365 G 6:=a1 (M':=7604061) (A':=G) [(21,34),(3,10),(3,18),(3,0),(3,6),(10,32),(9,30),(0,16),(6,14),(4,20),(3,12),(0,8)] (a5 (c3 n8)) y3
lemma mC:H 7518056448 G 5:=a1 (M':=3727374) (A':=G) [(15,14),(14,32),(13,3),(2,1),(15,31),(14,21),(13,20),(1,19),(3,30),(2,18),(1,12)] (a6 (c3 n8)) e3
lemma Ah:H 5857302 G 5:=a1 (M':=3727374) (A':=G) [(15,22),(15,21),(15,16),(14,19),(13,20),(3,4),(1,2)] (a5 (b7 n8)) e3
lemma mD:H 7516221440 G 3:=a1 (M':=7341824) (A':=G) [(22,32),(21,31),(20,30),(10,14),(9,13),(8,12)] (a6 (b7 n8)) s0
lemma mE:H 22548578325 G 3:=a1 (M':=7341824) (A':=G) [(21,22),(22,34),(21,32),(20,30),(4,2),(4,9),(2,10),(0,8)] (a5 (c1 n9)) s0
lemma mF:H 24696156183 G 5:=a8 iG (F mD (F mE Y)) kE
lemma mG:H 23628177408 G 5:=a1 (M':=3727374) (A':=G) [(3,2),(2,13),(1,34),(13,15),(1,14),(1,19),(15,32),(14,21),(13,20),(3,31),(2,22),(1,16)] (a6 (c1 n9)) e3
lemma mH:H 18258067473 G 3:=a1 (M':=7341824) (A':=G) [(21,34),(9,30),(10,18),(9,4),(4,20),(0,8)] (a5 (b6 n9)) s0
lemma mI:H 4792338 G 3:=a1 (M':=7341824) (A':=G) [(19,16),(19,10),(16,21),(10,9),(10,13),(9,4),(4,20),(1,8)] (a6 (b6 n9)) s0
lemma mJ:H 24702185495 G 8:=a8 iH (F mA (F mB (F mC (F Ah (F mF (F mG (F mH (F mI Y)))))))) kF
lemma Ai:H 28998217755 G 8:=a1 (M':=24702185495) (A':=G) [(14,33),(2,21),(16,34),(14,32),(14,15),(13,30),(12,31),(4,22),(2,20),(2,3),(1,18),(0,19)] (a5 (c3 n9)) mJ
lemma mK:H 6922240 G 3:=a1 (M':=7341824) (A':=G) [(19,8),(10,21),(9,22),(8,20),(10,16),(9,15),(8,13)] (a6 (c3 n9)) s0
lemma l6:H 6922266 (B 4075) 6:=a8 iI (F (a4 4075 (a3 mK)) Y) kG
lemma mL:H 7454748 (B 3583) 6:=a1 (M':=6922266) (A':=(B 4075)) [(4,22),(4,20),(16,1),(4,13),(13,19),(13,14),(4,3),(3,15),(1,21),(1,2)] (a5 (b7 n9)) l6
lemma mM:H 13962051597 (B 3583) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(20,30),(8,2),(6,0),(3,9),(2,33),(0,21)] (a6 (b7 n9)) d7
lemma mN:H 38664142884 G 3:=a1 (M':=106522) (A':=G) [(4,15),(4,3),(16,35),(15,32),(3,23),(3,13),(4,20),(3,5),(1,2)] (a5 (c1 o1)) t8
lemma mO:H 40812150822 (B 1919) 7:=a8 iJ (F (a4 1919 (a3 mN)) Y) kH
lemma Aj:H 23622410262 (B 3051) 7:=a8 iK Y kI
lemma mP:H 23622410262 (B 3966) 7:=a1 (M':=23622410262) (A':=(B 3051)) [(31,34),(4,13),(2,14),(1,16)] (a6 (c1 o1)) Aj
lemma mQ:H 24702185472 (B 3967) 8:=a1 (M':=23628177430) (A':=(B 4075)) [(22,32),(16,31),(14,19),(4,30),(2,18),(1,12)] (a5 (b6 o1)) w6
lemma mR:H 61218459648 (B 4031) 8:=a1 (M':=23628177430) (A':=(B 4075)) [(19,35),(31,33),(19,13),(19,22),(22,4),(1,34),(4,30),(19,23),(13,16),(4,20),(16,2),(2,32),(1,21),(13,18),(1,14),(4,17),(2,15),(1,12)] (a6 (b6 o1)) w6
lemma mS:H 52613550129 (B 4031) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(33,35),(21,34),(21,9),(21,17),(16,12),(17,30),(16,18),(12,6),(9,5),(6,4),(6,0),(5,32),(4,20),(0,8)] (a5 (c3 o1)) d7
lemma y4:H 7454748 G 5:=a1 (M':=7341852) (A':=G) [(10,16),(9,15),(8,14)] (a6 (c3 o1)) j8
lemma Ak:H 6922266 G 5:=a1 (M':=7341852) (A':=G) [(19,8),(10,21),(9,22),(8,20),(10,16),(9,15),(8,13),(3,4),(1,2)] (a5 (b7 o1)) j8
lemma p5:H 7987230 G 7:=a8 iL (F y4 (F Ak (F e3 (F Ah Y)))) kJ
lemma mT:H 14683648 G 3:=a1 (M':=7341824) (A':=G) [(22,20),(20,23),(10,8),(8,11)] (a6 (b7 o1)) s0
lemma Al:H 14683704 G 4:=a8 iM (F mT Y) kK
lemma mU:H 13312050 G 4:=a1 (M':=14683704) (A':=G) [(5,23),(19,11),(11,3),(3,21),(11,17),(3,16),(9,13),(5,4),(4,22),(3,1),(1,10)] (a5 (c1 o3)) Al
lemma y5:H 15441978 G 6:=a8 iN (F Ak (F mU Y)) kL
lemma y6:H 12247086 G 6:=a8 iO (F e3 Y) kM
lemma mV:H 14377014 G 6:=a1 (M':=12247086) (A':=G) [(15,22),(17,23),(15,21),(15,16),(14,19),(13,20),(3,4),(1,2)] (a6 (c1 o3)) y6
lemma Am:H 15974460 G 6:=a1 (M':=15441978) (A':=G) [(13,20),(17,23),(16,21),(15,22),(13,19),(13,14),(3,4),(1,2)] (a5 (b6 o3)) y5
lemma An:H 16506942 G 8:=a8 iP (F p5 (F y5 (F mV (F Am (F y6 Y))))) kN
lemma mW:H 44034162729 (B 4031) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(33,21),(21,35),(21,9),(21,30),(21,18),(18,23),(18,6),(9,5),(6,3),(6,0),(5,32),(3,20),(0,8)] (a6 (b6 o3)) d7
lemma mX:H 11811205131 (B 4031) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(31,21),(21,15),(15,32),(13,20),(12,8),(9,3),(8,1),(3,30),(1,18),(0,6)] (a5 (c3 o3)) d7
lemma mY:H 57982279734 (B 3839) 8:=a1 (M':=23628177430) (A':=(B 4075)) [(31,1),(19,35),(19,17),(19,5),(17,22),(1,34),(1,16),(13,4),(5,20),(4,32),(1,14),(1,2)] (a6 (c3 o3)) w6
lemma mZ:H 6923930 (B 4075) 7:=a8 iQ (F l6 Y) kO
lemma nA:H 64440483840 (B 3839) 7:=a1 (M':=6923930) (A':=(B 4075)) [(1,19),(7,13),(7,3),(3,9),(3,15),(19,35),(3,4),(1,10),(15,22),(1,16),(13,34),(10,33),(9,32),(7,23),(4,20),(3,17),(1,14)] (a5 (b7 o3)) mZ
lemma nB:H 47256174636 (B 3839) 6:=a1 (M':=6922266) (A':=(B 4075)) [(1,13),(13,3),(3,35),(13,15),(19,33),(1,32),(15,23),(13,20),(4,5),(3,22),(1,16),(1,2)] (a6 (b7 o3)) l6
lemma nC:H 30072225820 G 7:=a1 (M':=7987230) (A':=G) [(1,19),(1,13),(19,34),(15,20),(13,33),(3,22),(2,16),(1,32)] (a5 (c1 o4)) p5
lemma Ao:H 55848419380 G 6:=a1 (M':=12247086) (A':=G) [(14,2),(20,17),(17,5),(2,35),(20,23),(14,34),(17,13),(5,32),(14,19),(13,22),(5,15),(1,3),(3,16),(2,21),(1,4)] (a6 (c1 o4)) y6
lemma nD:H 22554083349 G 5:=a1 (M':=7341852) (A':=G) [(22,3),(21,34),(20,4),(3,2),(2,32),(4,30),(3,18),(4,9),(3,0),(2,10),(0,8)] (a5 (b6 o4)) j8
lemma nE:H 39738146853 G 5:=a1 (M':=7341852) (A':=G) [(21,22),(20,3),(22,35),(21,32),(20,4),(3,2),(2,30),(4,23),(3,18),(4,9),(4,5),(3,0),(2,10),(0,8)] (a6 (b6 o4)) j8
lemma nF:H 55848206388 G 4:=a1 (M':=14683704) (A':=G) [(11,10),(10,9),(9,35),(9,3),(11,34),(10,32),(9,20),(5,23),(4,22),(3,2),(2,21)] (a5 (c3 o4)) Al
lemma nG:H 52613349425 G 3:=a1 (M':=7341824) (A':=G) [(10,35),(8,34),(9,30),(10,5),(9,4),(8,0),(5,22),(4,20),(0,21)] (a6 (c3 o4)) s0
lemma nH:H 52626194432 G 3:=a1 (M':=7341824) (A':=G) [(10,8),(10,9),(9,22),(22,20),(8,35),(20,34),(8,21),(10,30),(9,23),(8,18)] (a5 (b7 o4)) s0
lemma nI:H 56922210357 G 6:=a8 iR (F nD (F nE (F nF (F nG (F nH Y))))) kP
lemma Ap:H 47256354860 G 6:=a1 (M':=56922210357) (A':=G) [(18,33),(33,0),(18,30),(30,21),(18,20),(18,17),(21,2),(20,32),(18,15),(17,23),(15,5),(0,35),(5,22),(0,14),(0,4),(2,34),(0,3)] (a6 (b7 o4)) nI
lemma Aq:H 55834787892 G 5:=a1 (M':=3727374) (A':=G) [(19,20),(21,35),(20,34),(19,32),(3,17),(1,16),(3,15),(1,13),(3,5),(2,14),(1,4)] (a5 (c1 o6)) e3
lemma nJ:H 47256174636 G 5:=a1 (M':=7341852) (A':=G) [(10,8),(8,4),(4,35),(10,33),(9,32),(8,23),(4,22),(4,5),(3,20),(2,21)] (a6 (c1 o6)) j8
lemma Ar:H 47256354816 G 5:=a1 (M':=7341852) (A':=G) [(10,8),(8,4),(4,35),(4,22),(3,20),(2,21),(10,33),(9,32),(8,23),(4,17),(3,15),(2,14)] (a5 (b6 o6)) j8
lemma nK:H 64440483900 G 8:=a8 iS (F nC (F Ao (F Am (F Ap (F Aq (F nJ (F Ar Y))))))) kQ
lemma nL:H 15036112910 G 6:=a1 (M':=7989120) (A':=G) [(16,22),(22,33),(16,32),(14,21),(10,31),(9,3),(8,2),(3,13),(2,19),(1,7)] (a6 (b6 o6)) w2
lemma nM:H 49404182574 G 6:=a1 (M':=7604061) (A':=G) [(10,8),(10,9),(9,6),(8,4),(4,35),(6,0),(0,33),(10,32),(9,31),(8,23),(6,19),(4,22),(4,5),(3,20),(2,21),(0,18),(0,1)] (a5 (c3 o6)) y3
lemma nN:H 40812306432 G 5:=a1 (M':=7341852) (A':=G) [(10,9),(10,8),(9,4),(4,35),(8,32),(8,3),(8,2),(4,22),(3,21),(2,20),(10,31),(9,23),(8,19),(4,17),(3,14),(2,13)] (a6 (c3 o6)) j8
lemma As:H 40802344998 G 5:=a1 (M':=3727374) (A':=G) [(21,35),(20,32),(19,31),(15,17),(3,5)] (a5 (b7 o6)) e3
lemma C8:H 15032442894 G 5:=a1 (M':=3727374) (A':=G) [(21,33),(20,32),(19,31)] (a6 (b7 o6)) e3
lemma nO:H 49404370990 G 8:=a8 iT (F nL (F y6 (F Ap (F nM (F nN (F As (F e3 (F C8 (F Ar Y))))))))) kR
lemma nP:H 56922427445 G 8:=a1 (M':=49404370990) (A':=G) [(2,34),(20,30),(30,32),(20,17),(2,5),(2,22),(20,23),(14,18),(18,35),(17,13),(5,1),(5,16),(14,19),(13,12),(12,31),(5,15),(3,4),(2,21),(1,0),(0,33)] (a5 (c1 o8)) nO
lemma nQ:H 14913080 G 6:=a1 (M':=15441978) (A':=G) [(16,21),(11,10),(11,1),(10,19),(1,13),(4,23),(3,17),(1,9)] (a6 (c1 o8)) y5
lemma At:H 15179328 G 6:=a1 (M':=7604061) (A':=G) [(22,20),(20,23),(4,2),(2,0),(0,10),(10,8),(8,17),(4,16),(3,15),(2,12),(0,11)] (a5 (b6 o8)) y3
lemma nR:H 6656025 G 4:=a1 (M':=208050) (A':=G) [(13,1),(1,7),(7,22),(7,4),(13,21),(7,10),(1,18),(10,15),(7,12),(4,17),(3,5),(1,0),(0,11)] (a6 (b6 o8)) w3
lemma nS:H 10750569 G 4:=a1 (M':=208050) (A':=G) [(13,7),(7,23),(1,21),(13,18),(1,16),(7,9),(9,4),(7,6),(6,10),(4,17),(4,3),(3,5),(1,0),(0,11)] (a5 (c3 o8)) w3
lemma nT:H 15179385 G 7:=a8 iU (F nQ (F At (F nR (F nS Y)))) kS
lemma nU:H 62292467770 G 7:=a1 (M':=15179385) (A':=G) [(0,18),(0,12),(6,10),(18,35),(16,21),(6,9),(12,34),(0,33),(10,31),(9,19),(6,13),(4,23),(3,17),(0,11),(0,1)] (a6 (c3 o8)) nT
lemma nV:H 61218459648 G 6:=a1 (M':=28991139867) (A':=G) [(33,31),(33,34),(31,35),(15,13),(16,12),(12,3),(16,1),(15,4),(13,23),(12,0),(4,22),(3,21),(1,18),(0,17)] (a5 (b7 o8)) C6
lemma dO:H 44034162729 G 5:=a1 (M':=3727374) (A':=G) [(21,20),(21,3),(21,1),(20,35),(19,33),(3,2),(2,30),(1,23),(3,18),(2,15),(3,13),(2,5),(1,0),(0,14)] (a6 (b7 o8)) e3
lemma B6:H 37581107235 G 5:=a1 (M':=3727374) (A':=G) [(19,20),(21,35),(20,31),(19,30),(15,17),(12,14),(3,5),(0,2)] (a5 (c1 o9)) e3
lemma dP:H 37590282240 G 5:=a1 (M':=3727374) (A':=G) [(19,20),(19,3),(21,35),(20,31),(19,1),(3,2),(2,15),(15,30),(1,23),(1,14),(3,18),(2,17),(1,12)] (a6 (c1 o9)) e3
lemma dQ:H 63366475835 G 9:=a8 Wb (F Ai (F Af (F nU (F y5 (F nV (F dO (F B6 (F dP Y)))))))) Zv
lemma dR:H 48330178605 G 7:=a1 (M':=7987230) (A':=G) [(21,22),(21,3),(22,35),(21,1),(20,4),(19,33),(3,2),(2,32),(4,30),(1,23),(3,18),(4,15),(4,5),(3,13),(2,16),(1,0),(0,14)] (a5 (b6 o9)) p5
lemma dS:H 48330362880 G 7:=a1 (M':=7987230) (A':=G) [(21,22),(20,3),(22,35),(21,1),(20,4),(19,33),(3,2),(2,15),(1,32),(15,13),(1,16),(13,30),(1,14),(4,23),(3,18),(2,17),(1,12)] (a6 (b6 o9)) p5
lemma dT:H 31146115101 G 7:=a1 (M':=7987230) (A':=G) [(21,19),(21,22),(21,20),(22,3),(21,1),(20,4),(19,34),(3,2),(2,33),(4,32),(1,30),(3,18),(4,15),(3,13),(2,16),(1,0),(0,14)] (a5 (c3 o9)) p5
lemma dU:H 41886314496 G 7:=a1 (M':=7987230) (A':=G) [(21,22),(20,3),(22,35),(21,32),(20,4),(19,1),(3,2),(2,15),(1,31),(15,30),(1,16),(1,14),(4,23),(3,18),(2,17),(1,12)] (a6 (c3 o9)) p5
lemma Iq:V 67662508095 (B 3583) 11 []:=e4 On (F oP (F (a4 3583 (a3 Ag)) (F (a4 3583 (a3 Ai)) (F mL (F mM Y))))) Gw
lemma Ir:V 67662508095 (B 1919) 11 [8726282760]:=e4 Oo (F mO Y) Gx
lemma Is:V 67662508095 (B 3966) 11 [34905131040,8726282760]:=e4 Op (F mP Y) Gy
lemma It:V 67662508095 (B 3967) 11 [63,34905131040,8726282760]:=e4 Oq (F mQ Y) Gz
lemma Iu:V 67662508095 (B 3967) 11 [34905131040,8726282760]:=f3 63 (a5 (b7 o9)) Is It
lemma Iv:V 67662508095 (B 3967) 11 [8726282760]:=f3 34905131040 (a6 (b7 o9)) Ir Iu
lemma Iw:V 67662508095 (B 4031) 11 [2181570690,8726282760]:=e4 Os (F mR (F mS (F (a4 4031 (a3 An)) (F mW (F mX Y))))) Ha
lemma Ix:V 67662508095 (B 3839) 11 [1090785345,2181570690,8726282760]:=e4 Ot (F mY (F nA (F nB (F (a4 3839 (a3 p5)) Y)))) Hb
lemma Iy:V 67662508095 G 11 [4363141380,1090785345,2181570690,8726282760]:=e4 Ou (F nK (F nP (F dQ (F An (F dR (F dS (F Ag (F p5 (F dT (F dU Y)))))))))) Hc
lemma Iz:V 67662508095 G 11 [1090785345,2181570690,8726282760]:=f3 4363141380 (a5 (c1 m5)) Ix Iy
lemma Er:V 67662508095 G 11 [2181570690,8726282760]:=f3 1090785345 (a6 (c1 m5)) Iw Iz
lemma Es:V 67662508095 G 11 [8726282760]:=f3 2181570690 (a5 (b6 m5)) Iv Er
lemma Et:V 67662508095 G 11 []:=f3 8726282760 (a6 (b6 m5)) Iq Es
lemma j7:H 67662508095 G 11:=l8 Et
lemma d5:H 68719214655 G 11:=a1 (M':=67662508095) (A':=G) [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] (a5 (c3 m5)) j7
lemma W1:H 30072225792 (B 4075) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(18,34),(18,30),(21,33),(20,32),(18,22),(6,9),(6,8),(9,16),(8,15),(6,14)] (a6 (c3 m5)) d7
lemma B7:H 30064885788 G 5:=a1 (M':=3727374) (A':=G) [(19,21),(19,20),(21,34),(20,33),(19,32),(1,16),(1,13),(3,15),(2,14),(1,4)] (a5 (b7 m5)) e3
lemma W2:H 30072225820 (B 3051) 8:=a8 Wc (F (d2 (a6 (b7 m5)) W1) (F (a4 3051 (a3 y4)) (F (a4 3051 (a3 B7)) Y))) Zw
lemma v7:H 6922266 (B 3051) 7:=a8 Wd (F (a4 3051 (a3 t8)) Y) Zx
lemma dV:H 32220241950 (B 3051) 10:=a8 We (F W2 (F v7 (F Aj (F (d2 (a5 (c1 m6)) Ax) Y)))) Zy
lemma dW:H 9663713289 G 3:=a1 (M':=7341824) (A':=G) [(21,9),(9,33),(21,30),(9,15),(15,22),(10,12),(9,3),(3,20),(0,8)] (a6 (c1 m6)) s0
lemma W3:H 11811205131 (B 4011) 6:=a8 Wf (F (a4 4011 (a3 dW)) Y) Zz
lemma dX:H 6923904 (B 3051) 6:=a1 (M':=11811205131) (A':=(B 4011)) [(22,21),(22,19),(22,30),(21,33),(19,31),(12,16),(0,3),(0,1),(3,10),(1,9),(0,7)] (a5 (b6 m6)) W3
lemma W4:H 14913024 G 5:=a1 (M':=7341852) (A':=G) [(22,20),(20,23),(4,2),(2,10),(10,8),(8,17),(4,16),(3,15),(2,11)] (a6 (b6 m6)) j8
lemma l4:H 208050 (B 4075) 5:=a8 Wg (F (a4 4075 (a3 C7)) Y) aA
lemma B8:H 13315200 (B 4075) 5:=a1 (M':=208050) (A':=(B 4075)) [(5,23),(4,22),(1,19)] (a5 (c3 m6)) l4
lemma dY:H 15445632 (B 3051) 8:=a8 Wh (F dX (F (a4 3051 (a3 W4)) (F (d2 (a6 (c3 m6)) B8) Y))) aB
lemma dZ:H 12249984 (B 3819) 8:=a1 (M':=15445632) (A':=(B 3051)) [(20,22),(14,16),(8,10)] (a5 (b7 m6)) dY
lemma eA:H 47256354816 (B 3819) 7:=a1 (M':=6922266) (A':=(B 3051)) [(21,22),(22,35),(21,1),(19,33),(3,15),(1,32),(15,13),(1,16),(13,23),(4,20),(3,17),(1,14)] (a6 (b7 m6)) v7
lemma eB:H 40812306432 (B 3819) 7:=a1 (M':=6922266) (A':=(B 3051)) [(21,22),(22,35),(21,32),(19,1),(3,15),(1,31),(15,23),(1,16),(4,20),(3,17),(1,14)] (a5 (c1 k5)) v7
lemma eC:H 15032443776 (B 3819) 6:=a1 (M':=11811205131) (A':=(B 4011)) [(30,32),(12,14),(0,1),(3,9),(1,8),(0,7)] (a6 (c1 k5)) W3
lemma eD:H 49404373888 (B 3819) 10:=a8 Wi (F dZ (F eA (F eB (F eC Y)))) aC
lemma eE:H 10652160 G 3:=a1 (M':=106522) (A':=G) [(13,1),(1,15),(15,23),(15,3),(13,21),(3,16),(1,4),(4,17),(3,11),(1,9)] (a5 (b6 k5)) t8
lemma v8:H 11184768 (B 4075) 5:=a8 Wj (F (a4 4075 (a3 eE)) Y) aD
lemma t5:H 11184810 (B 4075) 7:=a8 Wk (F v8 Y) aE
lemma W5:H 14909440 G 3:=a1 (M':=106522) (A':=G) [(15,13),(16,3),(16,1),(15,4),(13,23),(4,22),(3,21),(1,17)] (a6 (b6 k5)) t8
lemma W6:H 14909496 (B 4075) 5:=a8 Wl (F (a4 4075 (a3 W5)) Y) aF
lemma v9:H 13312050 (B 4075) 5:=a8 Wm (F (a4 4075 (a3 C7)) Y) aG
lemma eF:H 15441978 (B 4075) 7:=a8 Wn (F l6 (F W6 (F v9 Y))) aH
lemma W7:H 14913024 (B 2027) 6:=a8 Wo (F (a4 2027 (a3 W5)) Y) aI
lemma eG:H 14913080 (B 2027) 7:=a8 Wp (F W7 Y) aJ
lemma eH:H 15445632 (B 2027) 7:=a8 Wq (F W7 Y) aK
lemma eI:H 6923930 (B 3051) 8:=a8 Wr (F v7 Y) aL
lemma x9:H 108186 (B 4075) 5:=a8 Ws (F (a4 4075 (a3 t8)) Y) aM
lemma Ja:V 15445690 (B 2027) 9 []:=e4 Ov (F (d2 (a5 (c3 k5)) t5) (F (d2 (a6 (c3 k5)) eF) (F eG (F eH (F (d2 (a5 (b7 k5)) v9) (F (d2 (a6 (b7 k5)) B8) (F (d2 (a5 (c1 m7)) l4) Y))))))) Hd
lemma Jb:V 15445690 (B 3051) 9 [34905131040]:=e4 Ow (F eI Y) He
lemma Jc:V 15445690 (B 4075) 9 [17452565520,34905131040]:=e4 Ox (F t5 (F l6 (F v8 (F x9 (F (a4 4075 (a3 C4)) (F l4 (F B8 (F v9 (F (a4 4075 (a3 W4)) Y))))))))) Hf
lemma Jd:V 15445690 (B 4075) 9 [34905131040]:=f3 17452565520 (a6 (c1 m7)) Jb Jc
lemma Je:V 15445690 (B 4075) 9 []:=f3 34905131040 (a5 (b6 m7)) Ja Jd
lemma B9:H 15445690 (B 4075) 9:=l8 Je
lemma W8:H 3993615 (B 4075) 6:=a8 Wt (F (a4 4075 (a3 e3)) Y) aN
lemma eJ:H 28991141568 (B 4075) 6:=a1 (M':=3993615) (A':=(B 4075)) [(18,21),(18,20),(21,34),(20,33),(19,31),(18,30),(12,16),(12,14),(0,3),(0,2),(3,10),(2,9),(1,7),(0,6)] (a6 (b6 m7)) W8
lemma eK:H 20401172499 (B 4075) 5:=a1 (M':=26850100800) (A':=(B 4093)) [(31,33),(16,10),(13,9),(12,6),(10,4),(9,1),(6,0),(4,22),(1,21),(0,18)] (a5 (c3 m7)) C9
lemma W9:H 27917393946 (B 4075) 5:=a1 (M':=208050) (A':=(B 4075)) [(10,7),(7,34),(7,17),(11,33),(10,31),(7,15),(3,5)] (a6 (c3 m7)) l4
lemma eL:H 28991141595 (B 4075) 8:=a8 Wu (F eJ (F (a4 4075 (a3 C5)) (F x9 (F eK (F (a4 4075 (a3 y2)) (F W9 Y)))))) aO
lemma eM:H 44023585344 G 5:=a1 (M':=3727374) (A':=G) [(19,21),(19,20),(21,35),(20,33),(19,30),(13,17),(13,12),(12,14),(1,3),(1,2),(3,11),(2,9),(1,6)] (a5 (b7 m7)) e3
lemma eN:H 53687296050 (B 4075) 5:=a1 (M':=208050) (A':=(B 4075)) [(11,35),(10,34),(7,31)] (a6 (b7 m7)) l4
lemma eO:H 63351013115 (B 4075) 9:=a8 Wv (F eL (F l4 (F (a4 4075 (a3 eM)) (F (a4 4075 (a3 B6)) (F eN Y))))) aP
lemma X0:H 66572251070 (B 4075) 9:=a1 (M':=63351013115) (A':=(B 4075)) [(30,32),(12,14),(6,8),(0,2)] (a5 (c1 k6)) eO
lemma y0:H 10117158 (B 4075) 5:=a1 (M':=108186) (A':=(B 4075)) [(3,1),(4,15),(1,23),(15,20),(1,16),(3,19),(4,17),(1,14),(4,9),(4,5),(3,2),(2,10),(1,7)] (a6 (c1 k6)) x9
lemma eP:H 10119552 (B 4075) 5:=a1 (M':=208050) (A':=(B 4075)) [(5,4),(5,1),(4,23),(4,16),(1,20),(1,10),(5,19),(4,14),(1,8)] (a5 (b6 k6)) l4
lemma eQ:H 10119590 (B 3947) 7:=a8 Ww (F (d2 (a6 (b6 k6)) y0) (F (d2 (a5 (c3 k6)) eP) Y)) aQ
lemma eR:H 12250030 (B 3947) 9:=a8 Wx (F eQ (F (d2 (a6 (c3 k6)) t5) (F (a4 3947 (a3 y1)) (F (a4 3947 (a3 e3)) (F (d2 (a5 (b7 k6)) v8) Y))))) aR
lemma C0:H 30072225792 (B 3563) 7:=a8 Wy (F (a4 3563 (a3 Ae)) Y) aS
lemma eS:H 13962104832 (B 3563) 7:=a1 (M':=30072225792) (A':=(B 3563)) [(30,22),(22,18),(21,33),(20,32),(18,34),(12,16)] (a6 (b7 k6)) C0
lemma eT:H 7518056448 (B 3947) 7:=a1 (M':=30072225792) (A':=(B 3563)) [(31,21),(30,22),(22,19),(21,18),(20,32),(19,33),(18,34),(13,12),(13,15),(12,16)] (a5 (c1 m8)) C0
lemma eU:H 13962104832 (B 4075) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(9,15),(8,14),(6,12)] (a6 (c1 m8)) d7
lemma eV:H 16106188815 G 6:=a1 (M':=7989120) (A':=G) [(21,22),(19,20),(22,33),(21,32),(20,31),(19,30),(12,16),(12,14),(3,2),(1,0),(3,9),(2,10),(1,7),(0,8)] (a5 (b6 m8)) w2
lemma eW:H 7518056448 (B 4075) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(31,33),(19,21),(8,9),(9,14),(8,13),(6,12)] (a6 (b6 m8)) d7
lemma Jf:V 16110120975 (B 3563) 9 []:=e4 Oy (F eS Y) Hg
lemma Jg:V 16110120975 (B 3947) 9 [8726282760]:=e4 Oz (F eT Y) Hh
lemma Jh:V 16110120975 (B 4075) 9 [2181570690,8726282760]:=e4 Pa (F eU (F (a4 4075 (a3 eV)) (F W8 (F eW (F (a4 4075 (a3 C8)) (F (a4 4075 (a3 y2)) (F (a4 4075 (a3 e3)) Y))))))) Hi
lemma Ji:V 16110120975 (B 4075) 9 [8726282760]:=f3 2181570690 (a5 (c3 m8)) Jg Jh
lemma Jj:V 16110120975 (B 4075) 9 []:=f3 8726282760 (a6 (c3 m8)) Jf Ji
lemma eX:H 16110120975 (B 4075) 9:=l8 Jj
lemma X1:H 32220243840 (B 4075) 9:=a1 (M':=16110120975) (A':=(B 4075)) [(18,34),(18,30),(21,33),(20,32),(19,31),(18,22),(12,16),(0,3),(0,2),(0,1),(3,10),(2,9),(1,8),(0,7)] (a5 (b7 m8)) eX
lemma C1:H 40812306432 (B 4075) 6:=a1 (M':=6922266) (A':=(B 4075)) [(21,22),(22,35),(21,32),(19,1),(3,15),(1,31),(15,23),(1,16),(4,20),(3,17),(1,14)] (a6 (b7 m8)) l6
lemma eY:H 40812306470 (B 3947) 8:=a8 Wz (F (d2 (a5 (c1 m9)) C1) (F (d2 (a6 (b6 k6)) y0) (F (a4 3947 (a3 As)) Y))) aT
lemma C2:H 47256354816 (B 4075) 6:=a1 (M':=6922266) (A':=(B 4075)) [(21,22),(22,35),(21,1),(19,33),(3,15),(1,32),(15,13),(1,16),(13,23),(4,20),(3,17),(1,14)] (a6 (c1 m9)) l6
lemma X2:H 60144451584 (B 4075) 5:=a1 (M':=208050) (A':=(B 4075)) [(11,10),(10,7),(7,5),(5,4),(4,1),(1,13),(13,35),(11,34),(10,33),(7,23),(5,22),(4,21),(1,15)] (a5 (b6 m9)) l4
lemma X3:H 64440483840 (B 2027) 8:=a8 Xa (F (d2 (a6 (b6 m9)) C2) (F (d2 (a5 (c3 m9)) X2) Y)) aU
lemma eZ:H 57996435456 (B 2027) 8:=a1 (M':=64440483840) (A':=(B 2027)) [(31,33),(19,21),(13,15)] (a6 (c3 m9)) X3
lemma fA:H 14377014 (B 2027) 8:=a8 Xb (F (d2 (a5 (b7 m9)) y0) (F (d2 (a5 (b7 k5)) v9) Y)) aV
lemma fB:H 32212377630 (B 3563) 7:=a8 Xc (F (a4 3563 (a3 B7)) (F (a4 3563 (a3 C8)) (F (d2 (a6 (b7 m9)) W9) Y))) aW
lemma fC:H 57982279734 (B 2027) 7:=a1 (M':=32212377630) (A':=(B 3563)) [(33,35),(15,17),(3,5)] (a5 (c1 n0)) fB
lemma fD:H 13315250 (B 4075) 6:=a8 Xd (F v9 Y) aX
lemma fE:H 53700403250 (B 4075) 6:=a1 (M':=13315250) (A':=(B 4075)) [(11,35),(10,34),(7,31)] (a6 (c1 n0)) fD
lemma fF:H 57996435510 (B 2027) 10:=a8 Xe (F eZ (F fA (F fC (F (d2 (a5 (b6 n0)) fE) (F (a4 2027 (a3 Ao)) (F (d2 (a6 (b6 n0)) C1) Y)))))) aY
lemma fG:H 11717376 G 5:=a1 (M':=7341852) (A':=G) [(22,23),(4,3),(3,2),(2,10),(10,17),(4,15),(3,14),(2,11)] (a5 (c3 n0)) j8
lemma fH:H 12250030 (B 4075) 8:=a8 Xf (F t5 (F (a4 4075 (a3 fG)) (F (a4 4075 (a3 e3)) (F y0 Y)))) aZ
lemma fI:H 15036113792 G 6:=a1 (M':=7989120) (A':=G) [(16,22),(22,33),(16,32),(14,21),(10,31),(9,13),(8,19)] (a6 (c3 n0)) w2
lemma fJ:H 37581109475 (B 4075) 6:=a8 Xg (F (a4 4075 (a3 B6)) Y) bA
lemma fK:H 40802347430 (B 4075) 6:=a1 (M':=37581109475) (A':=(B 4075)) [(30,32),(12,14),(6,8),(0,2)] (a5 (b7 n0)) fJ
lemma fL:H 45108341376 (B 4075) 6:=a8 Xh (F v8 Y) bB
lemma fM:H 3728270 (B 4075) 6:=a8 Xi (F (a4 4075 (a3 e3)) Y) bC
lemma fN:H 15032443790 (B 4075) 6:=a1 (M':=3728270) (A':=(B 4075)) [(21,33),(20,32),(19,31)] (a6 (b7 n0)) fM
lemma fO:H 49404373934 (B 4075) 10:=a8 Xj (F fH (F (a4 4075 (a3 fI)) (F t5 (F C2 (F C1 (F fK (F fL (F fN Y)))))))) bD
lemma Jk:V 64440483900 (B 2027) 9 []:=e4 Pb (F X3 Y) Hj
lemma Jl:V 64440483900 (B 3051) 9 [34905131040]:=e4 Pc (F W2 Y) Hk
lemma Jm:V 64440483900 (B 4075) 9 [17452565520,34905131040]:=e4 Pd (F W1 (F C2 (F (a4 4075 (a3 B7)) (F (a4 4075 (a3 y4)) (F X2 (F (a4 4075 (a3 Aq)) (F W6 Y))))))) Hl
lemma Jn:V 64440483900 (B 4075) 9 [34905131040]:=f3 17452565520 (a5 (c1 n1)) Jl Jm
lemma Jo:V 64440483900 (B 4075) 9 []:=f3 34905131040 (a6 (c1 n1)) Jk Jn
lemma fP:H 64440483900 (B 4075) 9:=l8 Jo
lemma Jp:V 66588503998 (B 3051) 12 []:=e4 Pe (F dV Y) Hm
lemma Jq:V 66588503998 (B 3819) 12 [17452565520]:=e4 Pf (F eD Y) Hn
lemma Jr:V 66588503998 (B 3947) 12 [4363141380,17452565520]:=e4 Pg (F (d2 (a5 (b6 n1)) B9) (F (d2 (a6 (b6 n1)) X0) (F eR (F (d2 (a5 (c3 n1)) X1) (F eY Y))))) Ho
lemma Js:V 66588503998 (B 2027) 12 [2181570690,4363141380,17452565520]:=e4 Ph (F fF Y) Hp
lemma Jt:V 66588503998 (B 4075) 12 [34905131040,2181570690,4363141380,17452565520]:=e4 Pi (F fO (F fP (F B9 (F X1 (F X0 (F w6 Y)))))) Hq
lemma Ju:V 66588503998 (B 4075) 12 [2181570690,4363141380,17452565520]:=f3 34905131040 (a6 (c3 n1)) Js Jt
lemma Jv:V 66588503998 (B 4075) 12 [4363141380,17452565520]:=f3 2181570690 (a5 (b7 n1)) Jr Ju
lemma Jw:V 66588503998 (B 4075) 12 [17452565520]:=f3 4363141380 (a6 (b7 n1)) Jq Jv
lemma Jx:V 66588503998 (B 4075) 12 []:=f3 17452565520 (a5 (c1 n2)) Jp Jw
lemma X4:H 66588503998 (B 4075) 12:=l8 Jx
lemma w1:H 67628691390 (B 4075) 12:=a8 Xk (F X4 Y) bE
lemma fQ:H 44034165312 (B 2045) 6:=a8 Xl Y bF
lemma fR:H 45108169344 (B 2045) 5:=a8 Xm Y bG
lemma X5:H 46182173376 (B 2045) 8:=a8 Xn (F fQ (F fR Y)) bH
lemma X6:H 30072112896 (B 4093) 6:=a1 (M':=13962052416) (A':=(B 4093)) [(18,34),(18,30),(21,33),(20,32),(18,22),(6,10)] (a6 (c1 n2)) d7
lemma t6:H 31146116928 (B 4093) 8:=a8 Xo (F X6 (F d7 (F C9 Y))) bI
lemma fS:H 67628437438 (B 4075) 12:=a1 (M':=66588503998) (A':=(B 4075)) [(17,29),(16,28),(15,27),(14,26),(13,25)] (a5 (b6 n2)) X4
lemma fT:H 32220120960 (B 3965) 6:=a8 Xp (F (d2 (a6 (b6 n2)) X6) Y) bJ
lemma fU:H 7518056896 (B 3965) 6:=a1 (M':=32220120960) (A':=(B 3965)) [(30,18),(30,20),(20,8),(30,32),(20,14),(14,13),(20,22),(8,10),(18,34),(14,21),(13,9),(10,33),(10,12),(9,6),(8,19),(6,31)] (a5 (c3 n2)) fT
lemma fV:H 16110060480 (B 4093) 6:=a8 Xq (F d7 Y) bK
lemma fW:H 15032443776 G 5:=a1 (M':=3727374) (A':=G) [(21,33),(20,32),(19,31),(3,9),(2,8),(1,7)] (a6 (c3 n2)) e3
lemma fX:H 11811205824 G 5:=a1 (M':=3727374) (A':=G) [(19,20),(21,33),(20,31),(19,30),(12,14),(1,2),(3,9),(2,7),(1,6)] (a5 (b7 n2)) e3
lemma fY:H 16110121920 (B 3965) 9:=a8 Xr (F fU (F (d2 (a6 (b7 n2)) fV) (F (a4 3965 (a3 fW)) (F (a4 3965 (a3 fX)) (F (a4 3965 (a3 y1)) Y))))) bL
lemma fZ:H 20401173715 (B 4011) 8:=a1 (M':=46182173376) (A':=(B 2045)) [(34,33),(33,16),(21,9),(21,12),(9,10),(12,4),(16,35),(13,23),(12,11),(11,1),(10,31),(9,0),(0,19),(0,7),(4,30),(1,18),(0,6)] (a5 (c1 n3)) X5
lemma gA:H 31632654336 (B 4075) 8:=a1 (M':=31146116928) (A':=(B 4093)) [(10,28),(9,27),(8,26),(6,24)] (a6 (c1 n3)) t6
lemma X7:H 10918464 G 4:=a1 (M':=208050) (A':=G) [(13,1),(1,7),(7,23),(7,5),(13,21),(5,11),(11,16),(1,18),(7,15),(1,10),(5,12),(4,9),(1,6)] (a5 (b6 n3)) w3
lemma gB:H 11451072 (B 4075) 6:=a8 Xs (F v8 (F (a4 4075 (a3 X7)) Y)) bM
lemma gC:H 11451115 (B 4075) 8:=a8 Xt (F t5 (F gB (F (a4 4075 (a3 X7)) Y))) bN
lemma X8:H 212211 (B 4075) 6:=a8 Xu (F l4 Y) bO
lemma gD:H 13581504 (B 4075) 6:=a1 (M':=212211) (A':=(B 4075)) [(5,23),(4,22),(1,19),(0,18)] (a6 (b6 n3)) X8
lemma gE:H 7188507 (B 4075) 7:=a8 Xv (F l6 Y) bP
lemma gF:H 15711995 (B 4075) 10:=a8 Xw (F B9 (F gC (F gD (F gE (F X8 (F (a4 4075 (a3 At)) Y)))))) bQ
lemma gG:H 5857302 (B 3947) 7:=a1 (M':=30072225792) (A':=(B 3563)) [(19,2),(20,22),(19,21),(13,1),(14,16),(13,15),(4,32),(2,34),(1,33)] (a5 (c3 n3)) C0
lemma Jy:V 7989150 (B 3051) 9 []:=e4 Pj (F v7 Y) Hr
lemma Jz:V 7989150 (B 3947) 9 [17452565520]:=e4 Pk (F gG Y) Hs
lemma Ka:V 7989150 (B 4075) 9 [2181570690,17452565520]:=e4 Pl (F (a4 4075 (a3 y4)) (F (a4 4075 (a3 y1)) (F x9 (F Ay (F l6 (F (a4 4075 (a3 e3)) (F (a4 4075 (a3 w2)) (F (a4 4075 (a3 C4)) Y)))))))) Ht
lemma Kb:V 7989150 (B 4075) 9 [17452565520]:=f3 2181570690 (a6 (c3 n3)) Jz Ka
lemma Kc:V 7989150 (B 4075) 9 []:=f3 17452565520 (a5 (b7 n3)) Jy Kb
lemma gH:H 7989150 (B 4075) 9:=l8 Kc
lemma gI:H 42540466215 (B 4075) 9:=a1 (M':=7989150) (A':=(B 4075)) [(21,22),(20,15),(19,16),(19,13),(20,14),(22,35),(21,32),(20,4),(19,1),(1,2),(16,31),(15,30),(14,29),(13,26),(2,25),(4,24),(3,23),(1,18),(4,9),(4,5),(3,0),(2,10),(1,7),(0,8)] (a6 (b7 n3)) gH
lemma gJ:H 3271569408 G 3:=a1 (M':=7341824) (A':=G) [(21,9),(9,22),(22,31),(21,30),(9,25),(9,20),(10,24),(9,13),(8,12)] (a5 (c1 n4)) s0
lemma gK:H 20719939603 (B 4011) 7:=a8 Xx (F (a4 4011 (a3 gJ)) Y) bR
lemma gL:H 20724920320 (B 4011) 7:=a1 (M':=20719939603) (A':=(B 4011)) [(4,22),(1,19),(0,18)] (a6 (c1 n4)) gK
lemma Rv:V 68719476735 (B 2015) 13 (B 2015):=b3 Mi (F (a4 2015 (a3 d5)) Y) Po
lemma Rw:V 68719476735 (B 2027) 13 (B 2027):=b3 Mj (F (d2 (a5 (b6 n4)) w1) Y) Pp
lemma Rx:V 68719476735 (B 2031) 13 (B 2031):=b3 Mk (F (a4 2031 (a3 d5)) Y) Pq
lemma Ry:V 68719476735 (B 2039) 13 (B 2039):=b3 Ml (F (a4 2039 (a3 d5)) Y) Pr
lemma Rz:V 68719476735 (B 2043) 13 (B 2043):=b3 Mm (F (a4 2043 (a3 j7)) Y) Ps
lemma Sa:V 68719476735 (B 2045) 13 (B 2045):=b3 Mn (F X5 Y) Pt
lemma Sb:V 68719476735 (B 2046) 13 (B 2046):=b3 Mo (F (a4 2046 (a3 d5)) Y) Pu
lemma Sc:V 68719476735 (B 2047) 13 (B 2047):=b3 Mp (F (a4 2047 (a3 d5)) Y) Pv
lemma Sd:V 68719476735 (B 3039) 13 (B 3039):=b3 Mq (F (a4 3039 (a3 d5)) Y) Pw
lemma Se:V 68719476735 (B 3051) 13 (B 3051):=b3 Mr (F (d2 (a6 (b6 n4)) w1) Y) Px
lemma Sf:V 68719476735 (B 3055) 13 (B 3055):=b3 Ms (F (a4 3055 (a3 d5)) Y) Py
lemma Sg:V 68719476735 (B 3063) 13 (B 3063):=b3 Mt (F (a4 3063 (a3 d5)) Y) Pz
lemma Sh:V 68719476735 (B 3067) 13 (B 3067):=b3 Mu (F (a4 3067 (a3 j7)) Y) Qa
lemma Si:V 68719476735 (B 3069) 13 (B 3069):=b3 Mv (F (d2 (a5 (c3 n4)) t6) Y) Qb
lemma Sj:V 68719476735 (B 3070) 13 (B 3070):=b3 Mw (F (a4 3070 (a3 j7)) Y) Qc
lemma Sk:V 68719476735 (B 3071) 13 (B 3071):=b3 Mx (F (a4 3071 (a3 d5)) Y) Qd
lemma Sl:V 68719476735 (B 3551) 13 (B 3551):=b3 My (F (a4 3551 (a3 d5)) Y) Qe
lemma Sm:V 68719476735 (B 3563) 13 (B 3563):=b3 Mz (F (d2 (a6 (c3 n4)) w1) Y) Qf
lemma Sn:V 68719476735 (B 3567) 13 (B 3567):=b3 Na (F (a4 3567 (a3 d5)) Y) Qg
lemma So:V 68719476735 (B 3575) 13 (B 3575):=b3 Nb (F (a4 3575 (a3 d5)) Y) Qh
lemma Sp:V 68719476735 (B 3579) 13 (B 3579):=b3 Nc (F (a4 3579 (a3 j7)) Y) Qi
lemma Sq:V 68719476735 (B 3581) 13 (B 3581):=b3 Nd (F (d2 (a5 (b7 n4)) t6) Y) Qj
lemma Sr:V 68719476735 (B 3582) 13 (B 3582):=b3 Nf (F (a4 3582 (a3 d5)) Y) Qk
lemma Ss:V 68719476735 (B 3583) 13 (B 3583):=b3 Ng (F (a4 3583 (a3 d5)) Y) Ql
lemma Su:V 68719476735 (B 3807) 13 (B 3807):=b3 Nh (F (a4 3807 (a3 d5)) Y) Qm
lemma Sv:V 68719476735 (B 3819) 13 (B 3819):=b3 Ni (F (d2 (a6 (b7 n4)) fS) Y) Qn
lemma Sw:V 68719476735 (B 3823) 13 (B 3823):=b3 Nj (F (a4 3823 (a3 d5)) Y) Qo
lemma Sx:V 68719476735 (B 3831) 13 (B 3831):=b3 Nk (F (a4 3831 (a3 d5)) Y) Qp
lemma Sy:V 68719476735 (B 3835) 13 (B 3835):=b3 Nl (F (a4 3835 (a3 j7)) Y) Qq
lemma Sz:V 68719476735 (B 3837) 13 (B 3837):=b3 Nm (F (d2 (c1 q8) t6) Y) Qr
lemma Ta:V 68719476735 (B 3838) 13 (B 3838):=b3 Nn (F (a4 3838 (a3 d5)) Y) Qs
lemma Tb:V 68719476735 (B 3839) 13 (B 3839):=b3 No (F (a4 3839 (a3 d5)) Y) Qt
lemma Tc:V 68719476735 (B 3935) 13 (B 3935):=b3 Np (F (a4 3935 (a3 d5)) Y) Qu
lemma Td:V 68719476735 (B 3947) 13 (B 3947):=b3 Nq (F (d2 (a5 (b6 q8)) w1) Y) Qv
lemma Te:V 68719476735 (B 3951) 13 (B 3951):=b3 Nr (F (a4 3951 (a3 d5)) Y) Qw
lemma Tf:V 68719476735 (B 3959) 13 (B 3959):=b3 Ns (F (a4 3959 (a3 d5)) Y) Qx
lemma Tg:V 68719476735 (B 3963) 13 (B 3963):=b3 Nt (F (a4 3963 (a3 j7)) Y) Qy
lemma Th:V 68719476735 (B 3965) 13 (B 3965):=b3 Nu (F fY Y) Qz
lemma Ti:V 68719476735 (B 3966) 13 (B 3966):=b3 Nv (F (a4 3966 (a3 d5)) Y) Ra
lemma Tj:V 68719476735 (B 3967) 13 (B 3967):=b3 Nw (F (a4 3967 (a3 d5)) Y) Rb
lemma Tk:V 68719476735 (B 3999) 13 (B 3999):=b3 Nx (F (a4 3999 (a3 d5)) Y) Rc
lemma Tl:V 68719476735 (B 4011) 13 (B 4011):=b3 Ny (F fZ (F (d2 (a6 (b6 q8)) gA) (F (d2 (c3 q8) gF) (F (d2 (a5 (b7 q8)) gI) (F gL Y))))) Rd
lemma Tm:V 68719476735 (B 4015) 13 (B 4015):=b3 Nz (F (a4 4015 (a3 d5)) Y) Re
lemma Tn:V 68719476735 (B 4023) 13 (B 4023):=b3 Oa (F (a4 4023 (a3 d5)) Y) Rf
lemma To:V 68719476735 (B 4027) 13 (B 4027):=b3 Ob (F (a4 4027 (a3 j7)) Y) Rg
lemma Tp:V 68719476735 (B 4029) 13 (B 4029):=b3 Oc (F (d2 (a6 (b7 q8)) t6) Y) Rh
lemma Tq:V 68719476735 (B 4030) 13 (B 4030):=b3 Od (F (a4 4030 (a3 d5)) Y) Ri
lemma Tr:V 68719476735 (B 4031) 13 (B 4031):=b3 Oe (F (a4 4031 (a3 d5)) Y) Rj
lemma Ts:V 68719476735 (B 4063) 13 (B 4063):=b3 Of (F (a4 4063 (a3 d5)) Y) Rk
lemma Tt:V 68719476735 (B 4075) 13 (B 4075):=b3 Og (F w1 Y) Rl
lemma Tu:V 68719476735 (B 4079) 13 (B 4079):=b3 Oh (F (a4 4079 (a3 d5)) Y) Rm
lemma Tv:V 68719476735 (B 4087) 13 (B 4087):=b3 Oi (F (a4 4087 (a3 d5)) Y) Rn
lemma Tw:V 68719476735 (B 4091) 13 (B 4091):=b3 Oj (F (a4 4091 (a3 j7)) Y) Ro
lemma Tx:V 68719476735 (B 4093) 13 (B 4093):=b3 Ok (F t6 Y) Rp
lemma Ty:V 68719476735 (B 4094) 13 (B 4094):=b3 Ol (F (a4 4094 (a3 d5)) Y) Rq
lemma Tz:V 68719476735 (B 4095) 13 (B 4095):=b3 Om (F j7 Y) Rr
abbrev G6:List ℕ:=[2015,2027,2031,2039,2043,2045,2046,2047,3039,3051,3055,3063,3067,3069,3070,3071,3551,3563,3567,3575,3579,3581,3582,3583,3807,3819,3823,3831,3835,3837,3838,3839,3935,3947,3951,3959,3963,3965,3966,3967,3999,4011,4015,4023,4027,4029,4030,4031,4063,4075,4079,4087,4091,4093,4094,4095]
abbrev Ec:List E:=O 68719476735 6087156280 [] G
abbrev Do:List (List E):=Ec.sublists.filter (fun l=>d3 68719476735 [] l&&U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dc:Do.all (fun l=>G6.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ck:G.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Bt {m:ℕ} (h:V 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬f8 (b2 68719476735) (c8 68719476735) 6087156280 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Ck x (F4 G m x hx)
  simpa [Bool.and_eq_true,e6,and_assoc] using hp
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
theorem Dj
  (every:∀ m ∈ G6,V 68719476735 (B m) 13 (B m)):x0 68719476735 13:=by
 apply a3
 apply l8
 have chk:X 68719476735 6087156280 62632320455 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Co (z6 (A:=G) chk) Y
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dc l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Bt (every m hm) zs hz hp
lemma De:x0 68719476735 13:=Dj (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rv (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rw (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rx (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ry (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rz (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sa (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sb (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sc (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sd (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Se (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sf (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sg (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sh (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Si (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sj (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sk (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sl (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sm (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sn (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) So (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sp (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sq (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sr (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ss (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Su (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sv (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sw (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sx (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sy (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Sz (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ta (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tb (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tc (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Td (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Te (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tf (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tg (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Th (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ti (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tj (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tk (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tl (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tm (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tn (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) To (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tp (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tq (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tr (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ts (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tt (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tu (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tv (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tw (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tx (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ty (F (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Tz Y))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,B1 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6087156280:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d8 c9 (C3 c9) (b8 l3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ei i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:b8 l3 i=0
      . exact Or.inl hx0
      . by_cases hx1:b8 l3 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Dg K0 (Nat.le_of_not_lt h))
 have hfin:b8 (v3 C.gates l3) C.output=e2:=by
  rw [← Eh,b8,Dm,List.map_map]
  congr 1;unfold l3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter g8).length<=(if true then 1 else 0):=by
  rw [← Bk C]
  exact hnc
 have hb:=F2 (Dn C.gates hF z5.1 z5.2.1 true 12 l3 (C3 c9) hnc' K0 Pm hinv C.output hfin) hs
 rw [← z5.2.2] at hb
 exact De hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Uc (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6087156280:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124795__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def B3:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,8]⟩,⟨.and,[3,8]⟩,⟨.or,[5,10]⟩,⟨.or,[2,9]⟩,⟨.or,[3,12]⟩,⟨.or,[0,16]⟩,⟨.or,[4,15]⟩,⟨.or,[11,14]⟩,⟨.or,[14,16]⟩,⟨.not,[20]⟩,⟨.and,[18,21]⟩,⟨.or,[13,22]⟩,⟨.and,[17,19]⟩,⟨.or,[23,24]⟩],25⟩
theorem Ua:PEqualNP.MetaComplexity.FanInTwo B3:=by
 intro g hg
 simp only [B3,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124795__k14_aux
open PEqualNP.Outside.V_meta_124795__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124795__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6087156280 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6087156280 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨B3, Ua, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Uc C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
