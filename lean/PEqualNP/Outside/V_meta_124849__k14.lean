import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124849__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Pv (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Fl (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Pv bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def j0:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Fl bop uop s z s'/\j0 zs s'
variable {bop uop goal}
theorem k9 {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) :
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
theorem E0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem A4 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) (hc:s.card=zs.length+1) :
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
def t1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\t1 xs ys)
 | _,_=>False
lemma Bk (pfx:List ℕ) {xs ys:List ℕ} (h:t1 xs ys) :
  t1 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Cl:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ t1 ys xs:=by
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
theorem m6 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem i2 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Y {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ep {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem u6 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma B3 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e5 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma t5 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g9 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y0 (x l:ℕ):a5 x l=(x/64^l) % 64:=by
 unfold a5
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g5 (x:ℕ):a5 x 0=x % 64:=by rw [y0];simp
lemma g4 (x l:ℕ):a5 x (l+1)=a5 (x/64) l:=by
 rw [y0,y0,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m1 (x y l:ℕ):a5 (x&&&y) l=a5 x l&&&a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma v3 (x y l:ℕ):a5 (x|||y) l=a5 x l|||a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma E3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 x l+a5 y l < 64) ->
  x+y < 64^L/\∀ l < L,a5 (x+y) l=a5 x l+a5 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [g5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (x/64) l+a5 (y/64) l < 64:=fun l hl=>by
   simpa [g4] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g5,g5,g5,hmod]
    | succ l=>rw [g4,g4,g4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 y l<=a5 x l) ->
  x - y < 64^L/\∀ l < L,a5 (x - y) l=a5 x l - a5 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [g5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (y/64) l<=a5 (x/64) l:=fun l hl=>by
   simpa [g4] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a5 b l<=a5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [g5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g5,g5,g5,hmod]
  | succ l=>rw [g4,g4,g4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g0 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma q5:∀ (L x:ℕ),x < 64^L ->
  (x&&&g0 L=g0 L<->∀ l < L,32<=a5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g0]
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
  unfold g0
  have hm:(32+64*g0 L) % 64=32:=by omega
  have hd:(32+64*g0 L)/64=g0 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g5];exact h0
    | succ l=>rw [g4];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma E6 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a5 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold k0
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g4]
     have hdiv:((32+K - p.2)+64*k0 K rest)/64=k0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma B4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma B0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Cp {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma By {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ce {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cq {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma p7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c6 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma y3 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v2 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma E9 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d9 M' av (a&&&M')) (hb:d9 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g6];simpa [Nat.and_self] using hb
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
lemma F0 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d9 M' av (a&&&M')) (hz:z ∈ c6 M a) :
  d9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c6 M' a'):=by
 simp only [c6,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [v2 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def b8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i5 (M' w:ℕ):b8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold b8;simp
end MaskOps
section Encoding
def l8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l8 l
theorem A9 (l:List Bool) (i:ℕ):(l8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l8];cases b
   . simp
   . simp;omega
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.1)
def f6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.2)
lemma F6 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f1,A9,F6]
lemma i6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f6,A9,F6]
lemma Fm (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i7,i7,i7]
 split_ifs <;> simp
lemma Hj (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i7,i7,i7]
 split_ifs <;> simp
lemma Fj (pairs:List (ℕ×ℕ)) (a b:ℕ):f6 pairs (a&&&b)=f6 pairs a&&&f6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i6,i6,i6]
 split_ifs <;> simp
lemma Hi (pairs:List (ℕ×ℕ)) (a b:ℕ):f6 pairs (a|||b)=f6 pairs a|||f6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i6,i6,i6]
 split_ifs <;> simp
lemma Fn {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Fk {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f6 pairs (M^^^a)=(2^pairs.length - 1)^^^f6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def k3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma F9 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [k3,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
def d1 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def w9 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k6 (n:ℕ) (f:ℕ->Bool):d1 n f=f n:=by cases n <;> rfl
theorem Pu {α:Type} (n:ℕ) (f:ℕ->α):w9 n f=f n:=by cases n <;> rfl
def b7 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e9 (x y:Bool):b7 x y=(x||y):=by cases x <;> rfl
def p5 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def q2 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Ft (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):p5 ls a b s=true:=by
 unfold p5;simp only [g9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ey (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):q2 ls a s=true:=by
 unfold q2;simp only [g9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c1 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c1 d w) ih) ws
theorem p9 (d:Bool):a9 d []=0:=rfl
theorem h8 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(c1 d w)|||a9 d ws:=rfl
theorem G3 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [p9]
 | cons x xs ih=>simp [h8,ih,Nat.or_assoc]
theorem x4 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(c1 d w).testBit r):=by
 induction ws with
 | nil=>simp [p9]
 | cons w ws ih=>simp [h8,ih]
def q8 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b3 sA=>Nat.beq (Nat.lor b3 sA) m60)
  (fun w tl ih =>
   w9 (Nat.land w.hi w.s1) (fun wA =>
   w9 (a9 true tl) (fun suf =>
   fun b3 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d1 (Nat.lor b3 w.s0) (fun r1 =>
      d1 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (b7
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b3 s1) (Nat.beq (Nat.lor (Nat.lor b3 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b3 s1) (Nat.beq (Nat.lor (Nat.lor b3 s1) suf) m60))
        (Nat.beq r1 b3))))
     true (Nat.beq (Nat.lor b3 sA) m60))))
  ws
def r4 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (q8 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def C1 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Hk (z:ℕ) (ws:List E):C1 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (C1 z xs) true (Nat.beq z x.tt)=_
  rw [g9,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def j2 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (C1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem F7 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  j2 cell z ws=true:=by
 unfold j2;simp only [g9,Hk]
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
def w3 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K6 (xs:List E):∀ acc k,w3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change w3 xs (x::acc) k=_;rw [ih];simp
def g8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem G7 (target:ℕ) (ws:List E):g8 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g8];rfl
  | cons _ _=>simp [g8]
def k4 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b7 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b7 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q1 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b7 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d1 (Nat.land a.tt b.tt) fun ab =>
     d1 (Nat.lor a.tt b.tt) fun aob =>
      b7 (Nat.beq a.tt target)
      (b7 (Nat.beq b.tt target)
      (b7 (Nat.beq ab target)
      (b7 (Nat.beq aob target)
      (b7 (Nat.beq ab ngoal)
      (b7 (Nat.beq aob ngoal)
       (d1 (Nat.xor cell a.tt) fun na =>
       d1 (Nat.xor cell b.tt) fun nb =>
        b7 (Nat.beq (Nat.land na b.tt) target)
        (b7 (Nat.beq (Nat.lor na b.tt) target)
        (b7 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       b7 (Nat.beq a.tt target)
       (b7 (Nat.beq b.tt target)
       (b7 (Nat.beq c.tt target)
       (b7 (Nat.beq (Nat.land ab c.tt) target)
       (b7 (Nat.beq (Nat.lor aob c.tt) target)
       (b7 (Nat.beq (Nat.lor ab c.tt) target)
       (b7 (Nat.beq (Nat.land aob c.tt) target)
       (b7 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b7 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b7 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def t7 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K4 (ws:List E):t7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change t7 _+1=_+1;rw [ih]
def t0 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (r4 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def Q7 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d1 (Nat.xor zlo zhi) fun zs1 =>
  d1 (Nat.land zlo zs1) fun zs0 =>
  d1 (Nat.lor (Nat.lor pmCut (a9 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  w3 mid post fun m=>w3 pre m fun r =>
   b7
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (t0 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (t0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (t0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def Q8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d1 (Nat.lor x y) fun zc =>
 d1 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q7 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q8 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (p5 ls a.tt b.tt tt)
def y5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d1 (c1 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (t6 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (t6 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def v9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d1 (c1 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (y5 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j5 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def n6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List l9 :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if r4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dp (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  t0 m60 chkT chkS next ls pz c=(n6 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold t0 n6;simp only [g9]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases r4 m60 c <;> simp
def j3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List l9 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !p5 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j2 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then n6 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then n6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then n6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then n6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List l9
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c1 d b
  let r:=j5 pre mid post
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m5 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c1 d a
  m5 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma A8 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  t6 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold t6 Q8 Q7 j3 j5
 simp only [k6,g9,K6,e9,Dp]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases p5 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A8,hd,Bool.and_assoc]
 . cases p5 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A8,hd,Bool.and_assoc]
theorem Eo (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   y5 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m5 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d1 (c1 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (y5 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (t6 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (t6 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k6,g9,g9,ih,K2,K2]
  simp only [m5,List.any_append]
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (c1 d b) pmCut (j5 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (c1 d b) pmCut (j5 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   v9 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i8 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d1 (c1 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (v9 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (y5 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k6,g9,ih,Eo]
  simp only [i8,List.any_append]
  cases (m5 cell m60 guard d maxNext sz ls pz ws a (c1 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def N (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def U (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (N l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then r4 m60 l else true)
end FastEval
section Soundness
def v5 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a5 x l<=1/\(a5 x l=1->P l)
structure b5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f1 pairs w.tt
 hhi:w.hi=f6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:v5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:v5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) :
  v5 w.c lanes.length (fun l=>b8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ p7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,v3]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=B4 ha1 hb1
 refine ⟨h1,fun he=>(i5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma u9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [g6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fm]
 . rw [ha.hhi,hb.hhi,Fj]
 . refine ⟨p7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [v3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩
   rw [m1]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Ky {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [h7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hj]
 . rw [ha.hhi,hb.hhi,Hi]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩
   rw [m1]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨p7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [v3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m2 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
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
 . rw [ha.hlo,Fn (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Fk (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v2 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v2 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Bn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b5 M pairs lanes a) (hb:b5 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a5 (a.c&&&b.c) l<=a5 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m1,v3]
 . exact By h1 h2 h3 h4
 . exact Ce h1 h2 h3 h4
lemma Fd (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Gh (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c6 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c6,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma q9 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Eq (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma q7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:j0 (b2 M) (c6 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [x4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=E0 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Fd M pairs[r].1 pairs[r].2) (Gh M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [u9 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [u9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma q6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:j0 (b2 M) (c6 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=k9 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [x4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=A4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (q9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m0 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bc {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),j0 (b2 M) (c6 M) target zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=A4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (q9 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases q9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases q9 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Eq M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=A4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (q9 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b5 M pairs lanes w)
  (R S:Finset ℕ) (b3 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b3.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b3.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b3 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d7,d7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,x4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [u9 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [u9 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c1 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c1 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [u9 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b5 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b3 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b3.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b3.testBit r=false/\sA.testBit r=false) ->
   q8 (2^pairs.length - 1) ws b3 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b3 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b3 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S b3 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (w9 (Nat.land w.hi w.s1) (fun wA=>w9 (a9 true rest) (fun suf =>
   fun b3 sA=>Bool.rec (d1 (Nat.lor b3 w.s0) (fun r1=>d1 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (b7
     (Bool.rec false (q8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (q8 (2^pairs.length - 1) rest b3 s1) (Nat.beq (Nat.lor (Nat.lor b3 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (q8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (q8 (2^pairs.length - 1) rest b3 s1) (Nat.beq (Nat.lor (Nat.lor b3 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b3))))
    true (Nat.beq (Nat.lor b3 sA) (2^pairs.length - 1))))) b3 sA=true
  simp only [Pu,k6,g9]
  by_cases hdone:Nat.beq (Nat.lor b3 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b3 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,m0 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b3.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,e5,x2 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b3 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d7,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b3.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d7,Nat.testBit_lor,e5,x2 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b3 w.s0) b3=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b3 w.s0=b3:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b3.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d7,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d7,Nat.testBit_lor,e5,x2 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y1 rest hwf_r (R.erase w.tt) (S.erase w.tt) b3 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b3 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b3 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d7,Nat.testBit_lor,m0 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d7,Nat.testBit_lor,e5,x2 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e9,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y1 rest hwf_r R (S.erase w.tt) b3 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b3 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y1 rest hwf_r (R.erase w.tt) S (Nat.lor b3 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b3 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma A0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:j0 (b2 M) (c6 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  r4 (2^pairs.length - 1) ws=true:=by
 unfold r4;rw [g9]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=q6 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bc hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bj ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma F3 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:j0 (b2 M) (c6 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k4 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u6 hnd h
  simp [k4,e9,ha]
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
     . rcases hz.1 with he | he <;> simp [k4,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=u6 hnd hs'
    simp only [c6,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k4,e9,hx,hae]
lemma F4 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:j0 (b2 M) (c6 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  q1 M target (M^^^target) ws=true:=by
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
 . have hr1:=F3 hnd h h1
   cases ws with
   | nil=>simp [k4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q1,k4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q1,k6,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k4] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e6,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp [q1,e9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [q1,k6,e9,Bool.or_eq_true,Nat.beq_eq,e5,d7,t5]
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
         simp only [q1,k6,e9,Bool.or_eq_true,Nat.beq_eq,e5,d7]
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
def d3 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a5 w.c l).sum
lemma Br {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d3 ws l<=((ws.map E.tt).toFinset.filter (fun t=>b8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l3 hwf_w).2 l hl
  simp only [d3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>b8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:b8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d3 at iht;omega
  . have hc0:a5 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Bp {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:l9),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (c1 d a) (c1 d b)
      (Nat.lor accCut (a9 d l1)) (j5 pre (l1.reverse++acc) post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (c1 d a) (c1 d b)
      (Nat.lor accCut (a9 d l1)) (j5 pre (l1.reverse++acc) post) post true) ->
   c ∈ m5 cell m60 guard d maxNext sz ls pz ws a (c1 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m5,List.mem_append,List.reverse_nil,p9,d7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h8,d7,Nat.or_assoc] using hc
lemma Bq {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:l9),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (c1 d a) (c1 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j5 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (c1 d a) (c1 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j5 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i8,List.mem_append,List.reverse_nil,p9,d7,Nat.or_zero] at hc ⊢
  left;exact Bp l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c1 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h8,d7,Nat.or_assoc] using hc
lemma F8 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d3 l1 l=d3 l2 l :=
 (hp.map _).sum_eq
def i0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i0 tt rest
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i1 tt rest
lemma Bs (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v5 (i0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i0
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [g4]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest)/64 =
       i0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Bt (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  v5 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [g4]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w) (hlen:ws.length<=63) :
  N ws < 64^lanes.length /\
  ∀ l < lanes.length,a5 (N ws) l=d3 ws l/\d3 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [N,d3,y0],by simp [d3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l3 hwf_w
  have hadd:=E3 lanes.length w.c (N rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a5 (w.c+N rest) l=a5 w.c l+d3 rest l /\
   a5 w.c l+d3 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e0:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>e0 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e0 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,e0 false k (insert z av))
def e2:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e2 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e2 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e2 false u (insert z av0) av)
def I8:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g7 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,I8 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e1:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g7 bop uop false s z s'/\e1 nb zs s') \/
   (nb=true/\∃ s',g7 bop uop true s z s'/\e1 false zs s')
variable {bop uop goal}
theorem G0 {nb:Bool} {k n:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) (hle:k<=n) :
  e0 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem A3 {k:ℕ} {av:Finset α} (h:e0 bop uop goal false k av) :
  e0 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x3 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:e0 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  e0 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem z8 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e2 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e2 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem E2 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av) :
  e2 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem E8 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e2 bop uop (!nb) u av0 av) (hb:e0 bop uop goal nb m av) :
  e0 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e2 bop uop used u av0 av->e0 bop uop goal nb' m av ->
   e0 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x3 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact A3 hsub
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
theorem E1 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av) :
  e2 bop uop used (u+1) av0 av:=Or.inl h
theorem E4 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e2 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem E5 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e2 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Aw {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop used u av0 s) (hs:g7 bop uop false s z s') :
  e2 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact z8 (E4 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Ax {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop false u av0 s) (hs:g7 bop uop true s z s') :
  e2 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact z8 (E5 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem z9 {zs:List α} {s:Finset α} (h:e1 bop uop goal false zs s) :
  e1 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h6 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e1 bop uop goal nb zs s):j0 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Av {zs:List α} {s:Finset α}
  (h:e1 bop uop goal false zs s):j0 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem F1 {nb:Bool} {k:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e1 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,z9 htr⟩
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
theorem Bb {nb:Bool} {zs:List α} {s:Finset α} (h:e1 bop uop goal nb zs s) :
  e0 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x3 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x3 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def v0 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,I8 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g1:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v0 bop uop false ls s z s'/\g1 nb z zs s') \/
   (nb=true/\∃ s',v0 bop uop true ls s z s'/\g1 false z zs s')
def j8:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g7 bop uop false s0 z sm/\j8 used zs sm s) \/
   (used=true/\∃ sm,g7 bop uop true s0 z sm/\j8 false zs sm s)
variable {bop uop goal}
theorem k8 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g1 bop uop goal nb ls zs s):e1 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Bw {u1 u2:Bool} {s0 s1 e6:Finset ℕ} {z1 z2:ℕ}
  (h1:g7 bop uop u1 s0 z1 s1) (h2:g7 bop uop u2 s1 z2 e6)
  (hnot:¬ v0 bop uop u2 z1 s1 z2 e6) :
  (∃ s' ⊆ s0,g7 bop uop u1 s' z1 e6) \/
  (z2 < z1/\∃ sm,g7 bop uop u2 s0 z2 sm/\g7 bop uop u1 sm z1 e6):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j7,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j7,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j7:=by
  have hm:z1 ∈ A2 ∪ j7:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j7.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j7
 have hr2_eq:j7=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Bx {u1 u2:Bool} {p:List ℕ} {s0 s1 e6:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j8 bop uop u1 p s0 s1) (h2:g7 bop uop u2 s1 z e6) :
  j8 bop uop (u1||u2) (p++[z]) s0 e6:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨e6,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,e6,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Au {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j8 bop uop used p s0 s1) (h2:e1 bop uop goal nb q s1) :
  e1 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact z9 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:e1 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Bd {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j8 bop uop used p s0 s) :
  e2 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 e6:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e2 bop uop u_pre u av0 s1->j8 bop uop u_rem p s1 e6 ->
   e2 bop uop (u_pre||u_rem) (u+p.length) av0 e6:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 e6 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 e6 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Aw hr hst
     have res:=ih (u+1) u_pre u_rem sm e6 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Ax hr hst
     have res:=ih (u+1) true false sm e6 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Ba {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j8 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j8 bop uop u_pre L s0 s_prev/\g7 bop uop u1 s_prev z1 s:=by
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
lemma Bm {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e1 bop uop goal true ys s')->¬ t1 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j8 bop uop used pfx s0 s ->
   e1 bop uop goal (!used) sfx s ->
   g1 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g7 bop uop u2 s z2 s_next ->
    e1 bop uop goal (!(used||u2)) sfx s_next ->
    v0 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g1 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:v0 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Ba hreach
     rcases Bw hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e2 bop uop u_pre prev_rev.reverse.length av0 s' :=
        z8 (Bd hs0 hr_prev) hs'sub
       have htr_short:e1 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact z9 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:e0 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Bb htr_short
       have hinv_u:e2 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:e0 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        E8 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=F1 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:e1 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:e1 bop uop goal true ys s0 :=
        Au (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:t1 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Bk prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j8 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Bx hdisj2 hreach hst2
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
theorem Bz {k:ℕ} {av0:Finset ℕ} (h:e0 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g1 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=F1 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Cl t (fun xs=>∃ s ⊆ av0,e1 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Bm hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Ay {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e1 (b2 M) (c6 M) target nb zs s ->
   (∀ w ∈ s,d9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>b8 M' w=true)).card<=zs.length /\
    e0 (b2 M') (c6 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:b8 M' target=false:=by
   cases h:b8 M' target
   . rfl
   . rcases (i5 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>b8 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,d9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>b8 M' w=true)).card <=
      (rest.filter (fun w=>b8 M' w=true)).card +
      (if b8 M' a=true then 1 else 0)+(if b8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>b8 M' w=true))
      (rest.filter (fun w=>b8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>b8 M' w=true)).card <=
       (if b8 M' a=true then 1 else 0)+(if b8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>b8 M' w=true)).card =
      (rest.filter (fun w=>b8 M' w=true)).card+(if b8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:b8 M' a=true->b8 M' b=true->b8 M' z=true:=by
     intro hfa hfb
     rw [i5] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:b8 M' a=true\/b8 M' b=true\/b8 M' z=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i5 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h0];left;simp
           . rw [h7,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h7,h1,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h0];left;simp
           . rw [h7,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h7,h1,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:b8 M' a <;> cases hfb:b8 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':b8 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':b8 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':b8 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases E9 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,d9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:b8 M' z=b8 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i5,i5,v2 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>b8 M' w=true)).card <=
      (rest.filter (fun w=>b8 M' w=true)).card+(if b8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if b8 M' a=true then {a} else ∅)
      (rest.filter (fun w=>b8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>b8 M' w=true)).card =
      (rest.filter (fun w=>b8 M' w=true)).card+(if b8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:b8 M' a=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases (i5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,A3 hb'⟩
    . rcases F0 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,A3 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma F5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (h:e1 (b2 M) (c6 M) target false zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 have hm:=Av h
 apply Nat.eq_of_testBit_eq;intro r
 rw [x4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (q9 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m0 (hwf w hw)] at hwr;simp [hr] at hwr
def k5 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b7 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v4 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b7 (Nat.beq a.tt target)
    (b7 (Nat.beq b.tt target)
    (b7 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       b7 (Nat.beq a.tt target)
       (b7 (Nat.beq b.tt target)
       (b7 (Nat.beq c.tt target)
       (b7 (Nat.beq (Nat.land ab c.tt) target)
       (b7 (Nat.beq (Nat.lor aob c.tt) target)
       (b7 (Nat.beq (Nat.lor ab c.tt) target)
       (b7 (Nat.beq (Nat.land aob c.tt) target)
       (b7 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b7 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b7 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma E7 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e1 (b2 M) (c6 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k5 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=u6 hnd h
  simp [k5,ha]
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
     . rcases hz.1 with he | he <;> simp [k5,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k5,e9,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k5,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Bv {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e1 (b2 M) (c6 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v4 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=E7 hnd h h1
   cases ws with
   | nil=>simp [k5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k5,v4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k5,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v4,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k5] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨e6,⟨A2,j7,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j7={target} at htl2
        have hz2_nr2:z2 ∉ j7:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j7=∅:=by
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
         . exact y3 M u v ▸ hz2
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
          simp only [v4,e9,Bool.or_eq_true,Nat.beq_eq,e5,d7]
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
         have h3:=F4 hnd hsub ht0 ht1 (h6 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def Q5 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d1 (Nat.xor m60 a.lo) fun zlo =>
  d1 (Nat.xor m60 a.hi) fun zhi =>
  d1 (Nat.land a.hi a.s1) fun zs0 =>
  d1 (Nat.lor (Nat.lor preCut0 (a9 false post)) zs0) fun baseZ0 =>
  w3 pre post fun r =>
   b7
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
def Q6 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d1 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q5 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def y6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d1 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q6 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (q2 ls a.tt tt)
def C0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (y6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def p8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List l9 :=
 let tt:=Nat.xor cell a.tt
 if !q2 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j2 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a9 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def p4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  p8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  p4 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Gg (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  y6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (p8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold y6 Q6 Q5 p8
 simp only [k6,g9,K6,e9]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases q2 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j2 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,A8,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Gf (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   C0 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (p4 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (C0 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (y6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [g9,ih,Gg]
  simp only [p4,List.any_append]
  cases (p8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Co {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:l9),
   c ∈ p8 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a9 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ p4 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,p9,d7,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,p4,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h8,c1,d7,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def B5 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (t7 ws) fun sz =>
  b7 (g8 target ws) (v9 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def B8 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (t7 ws) fun sz =>
  d1 (Nat.succ nk) fun maxNext =>
   b7 (g8 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (b7 (v9 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (C0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (v9 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a9 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def r6 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g8 target ws,fun _ _ ws=>g8 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k4 target ngoal ws,fun _ _ ws=>k5 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>q1 cell target ngoal ws,fun _ _ ws=>v4 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (B8 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          B5 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def T (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (r6 cell target ngoal m60 guard k).2
  (r6 cell target ngoal m60 guard k).1
  nb ls pz ws
def i4 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=t7 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a9 false st0.ws) m60 then
    (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i8 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (p4 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem H2 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  T cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g8 target st0.ws||(i4 cell m60 guard (k+2) st0).any
    (fun s=>T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold T i4
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change B5 cell target m60 guard (k+2) (r6 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B5
   simp only [k6,e9,H0,List.any_map,Function.comp_def]
 . unfold T i4
   simp only [hnb,↓reduceIte]
   change B8 cell target m60 guard (k+2)
    (r6 cell target ngoal m60 guard (k+2)).1
    (r6 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B8
   simp only [k6,e9,g9,H0,Gf]
   congr 1
   cases Nat.beq (t7 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a9 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem x1 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g8 target s.ws)=true)
  (h2:(L.flatMap (i4 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [H2]
 have hng:g8 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(i4 cell m60 guard (k+2) s).any (fun c=>T cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (i4 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i9 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a5 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e2 (b2 M_l) (c6 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d9 M_l av (w.tt&&&M_l)) /\
   a5 pz l+lb_l+d3 ws l=32+u+k
lemma u8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b2 p.1) (c6 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes k pz ws)
  (htr:e1 (b2 M) (c6 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g0 lanes.length=g0 lanes.length:=by
 rw [q5 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Ay hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=E8 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (G0 hb_all (by omega))
 have hfc:=Br hnd hwf hl
 omega
lemma Be {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b5 M pairs lanes a) (hwf_b:b5 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i9 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a5 pz l)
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
  i9 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62 /\
   a5 pz0 l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l):=by
 have hac_bl:=l3 hwf_a
 have hbc_bl:=l3 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=u5 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact p7 (p7 hwf_a.ha.1 hwf_b.ha.1) (u5 hwf_a.hb.1)
  . exact p7 (u5 hwf_a.ha.1) (p7 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a5 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m1,v3]
  . exact Cq h1 h2 h3 h4
  . exact Cy h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m1]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (B0 h1 h2).1
 have hadd:=E3 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g2 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Bn hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a5 ((pz+(a.c&&&b.c)) - nw.c) l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a5 (a.c&&&b.c) l<=a5 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e2 (b2 M_l) (c6 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d9 M_l av' (w.tt&&&M_l)) /\
    a5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a5 a.c l+a5 b.c l+d3 r l:=by
   rw [F8 hperm l];simp only [d3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d3 (nw::r) l=a5 nw.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a5 a.c l=0/\a5 b.c l=0
  . rcases E9 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,E1 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [m1,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E4 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [m1,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a5 a.c l=1\/a5 b.c l=1:=by omega
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h0];left;simp
         . rw [h7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h7,h1,Nat.or_comm,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h0];left;simp
         . rw [h7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h7,h1,m2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Cp hca1 hcb1).2 hone
      rw [m1] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::b::r) l=a5 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::a::r) l=a5 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g2 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::b::r) l=a5 a.c l+a5 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bh {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b5 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c6 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i9 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a5 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i9 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62/\a5 pz0 l=a5 pz l - a5 a.c l):=by
 have hac_bl:=l3 hwf_a
 have hsub0:=g2 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e2 (b2 M_l) (c6 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d9 M_l av' (w.tt&&&M_l)) /\
    a5 (pz - a.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a5 a.c l+d3 r l:=by
   rw [F8 hperm l];simp only [d3,List.map_cons,List.sum_cons]
  have hsum_nwr:d3 (nw::r) l=a5 a.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a5 a.c l=0
  . rcases F0 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,E2 (E1 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E5 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a5 a.c l=1:=by omega
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,v2 (hL_sub _ hmem)]
     rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,E2 hr_av,?_,by omega⟩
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
 . have hsa:=g2 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::r) l=a5 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Dn {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b2 p.1) (c6 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b5 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes (k+3) pz ws)
  (hpor:g1 (b2 M) (c6 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ i4 M (2^pairs.length - 1) (g0 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b5 M pairs lanes w) /\
    i9 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g1 (b2 M) (c6 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k8 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=u6 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a5 pz l :=
   (q5 lanes.length pz hinv.1).mp (u8 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g0 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ n6 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold n6;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=A0 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=q6 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hT rfl)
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
      ∃ c ∈ i8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b5 M pairs lanes w) /\
        i9 nb avM_fn lanes (k+2) c.pz c.ws /\
        g1 (b2 M) (c6 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hfr:j2 M z ws=true :=
      F7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:p5 ls a.tt b.tt z=true:=Ft ls a.tt b.tt z hpor_ab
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
      . subst hz_eq;exact Gs hwf_a hwf_b
      . subst hz_eq;exact Ky hwf_a hwf_b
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
     have hli:=Be (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
     have hstep_inv':i9 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=u8 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [q5 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(q5 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l3 hwf_a;have hbc_bl:=l3 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a5 pz0 j:=by
       intro j hj
       have hrel:a5 pz0 j+a5 nw.c j=a5 pz j+a5 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a5 nw.c j<=1:=((l3 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g2 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g2 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g2 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g2 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,G3,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j3 M m60 gd d (k+3) ws.length ls pz ws a b (c1 d a) (c1 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (j5 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j5 (l0.reverse++[]) l1.reverse post=r:=by simp [j5,r,List.append_assoc]
      rw [hr_of]
      unfold j3
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':p5 ls a.tt b.tt z=true:=hpor_b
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
        c1 d nw|||a9 d r:=by
       rw [hbase_cut,d7,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c1 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c1 d nw|||a9 d r) (c1 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (a9 d r) (c1 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c1 d nw|||a9 d r) (c1 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (a9 d r) (c1 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Bq l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold i4;simp only [K4]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b5 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60 :=
       fun _ _ hwfc hfc=>F5 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=B3 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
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
         exact q6 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=B3 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=q6 hp hnd hwf (h6 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=B3 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>q7 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>q7 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:j2 M z ws=true :=
     F7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:q2 ls a.tt z=true:=Ey ls a.tt z (by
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
     exact Gt (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Bh (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hcpz_gd:cpz&&&gd=gd:=u8 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [q5 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(q5 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l3 hwf_a
       have hsa:=g2 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a9 false cws=m60:=F5 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)=a9 false r:=by
     simp [r,G3]
    have hun:⟨z,cpz,cws⟩ ∈ p8 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 false l0)) r post:=by
     unfold p8
     have hpor':q2 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t5,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':j2 M (Nat.xor M a.tt) ws=true:=by simpa [t5,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)) (Nat.land a.hi a.s1)=c1 false nw|||a9 false r:=by
      rw [hbase_cut0,d7,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c1 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c1 false nw|||a9 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h8,h8] at hcut0;simp only [c1] at hcut0
        change (nw.s0|||a9 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a9 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ p4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ p4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Co l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold i4;simp only [K4,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Cg {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b2 p.1) (c6 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b5 M pairs lanes w) ->
   i9 nb avM_fn lanes k pz ws ->
   g1 (b2 M) (c6 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   T M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=u6 hnd hpor
  cases nb <;> simp [T,r6,G7,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact E7 hnd (k8 hpor) hle
   . exact F3 hnd (h6 (k8 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Bv hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k8 hpor) hle
    . exact F4 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h6 (k8 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=H2 M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [G7,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Dn hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d6:ℕ:=36
def d0:ℕ:=68719476735
def e3:ℕ:=7957492831
lemma Et:d0=2^d6 - 1:=by decide +kernel
lemma m4 (r:ℕ):d0.testBit r=decide (r < d6):=by
 rw [Et,Nat.testBit_two_pow_sub_one]
def H9:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Pq (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l7:List (List Bool):=H9.map Pq
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C9 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def t4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f1 pairs w.tt)&&Nat.beq w.hi (f6 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i0 w.tt lanes)&&Nat.beq w.b (i1 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def t9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f1 pairs w
 let hi:=f6 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i0 w lanes
 let b:=i1 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def j1:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j1 xs acc else j1 xs (x::acc)
lemma G6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:t4 M pairs lanes w=true):b5 M pairs lanes w:=by
 unfold t4 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e5,d7,t5] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Bs w.tt lanes
 . rw [hb];exact Bt w.tt lanes
def f8 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def b6 (E:List (List Bool)) (i:ℕ):ℕ:=l8 (E.map fun w=>w.getD i false)
theorem Cz (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j9 (E:List (List Bool)) (i r:ℕ) :
  (b6 E i).testBit r=(E.getD r []).getD i false:=by
 rw [b6,A9,Cz]
theorem B2 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem B1 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Db {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f8 w g).getD i false=w.getD i false:=by
 simp only [f8,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Da {w:List Bool} {g:Gate} :
  (f8 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f8,List.getD_eq_getElem?_getD]
theorem G4 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f8 w g)).getD r []=if r < E.length then f8 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem B6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):b6 (E.map (fun w=>f8 w g)) i=b6 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,j9,G4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Db (by rw [hl _ (B2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [B1 (Nat.le_of_not_lt h)]
theorem Do {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):b6 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (B2 h)];exact hi)
 . rw [B1 (Nat.le_of_not_lt h)];rfl
theorem Fc {E:List (List Bool)} (hN:E.length=d6) (i r:ℕ) (hr:d6<=r) :
  (b6 E i).testBit r=false:=by
 rw [j9,B1 (by omega)];rfl
lemma H1 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x&&&d0=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m4]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma I4 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x|||d0=d0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m4]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def B7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d6<=r->z.testBit r=false)) :
  b6 (E.map (fun w=>f8 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,G4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Da (w:=E.getD r []) (g:=g)
   rw [hl _ (B2 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def v8 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f8 w g)) E
theorem Ek (gs:List Gate) :
  ∀ E,v8 gs E=E.map (fun w=>gs.foldl f8 w):=by
 induction gs with
 | nil=>intro E;simp [v8]
 | cons g gs ih=>intro E;show v8 gs (E.map (fun w=>f8 w g))=_;rw [ih,List.map_map];rfl
lemma Nl:l7.length=d6:=by decide +kernel
lemma K3:∀ w ∈ l7,w.length=12:=by decide +kernel
lemma A5:e3≠0/\e3≠d0/\e3&&&d0=e3:=by decide +kernel
lemma Fi:(List.range 12).all (fun i =>
  let x:=b6 l7 i
  Nat.beq x 0||Nat.beq x d0||(F.map (fun u=>Nat.land u d0)).contains x)=true:=by decide +kernel
lemma Fh:l8 (H9.map (fun p=>(7957492831:ℕ).testBit (6*p.1.val+p.2.val)))=e3:=by decide +kernel
def m3 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cd (i j w k:Nat) :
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
def e4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m3 i j (e4 xs w)
def A7:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (A7 xs)
theorem u7 (xs:List (Nat×Nat)) (w k:Nat) :
  (e4 xs w).testBit k=w.testBit (A7 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cd i j _ k).trans (ih _)
theorem Cb (xs:List (Nat×Nat)):Function.Injective (e4 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(A7 xs).surjective k
 simpa only [u7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ca (xs:List (Nat×Nat)) (a b:Nat) :
  e4 xs (a&&&b)=e4 xs a&&&e4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u7,Nat.testBit_land]
theorem Ch (xs:List (Nat×Nat)) (a b:Nat) :
  e4 xs (a|||b)=e4 xs a|||e4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u7,Nat.testBit_lor]
theorem Cc (xs:List (Nat×Nat)) (a b:Nat) :
  e4 xs (a^^^b)=e4 xs a^^^e4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [u7,Nat.testBit_xor]
theorem Bu (xs:List (Nat×Nat)):e4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [u7]
def e7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def r5:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::r5 xs (am/2) else r5 xs (am/2)
def B (am:ℕ):List ℕ:=r5 F am
theorem En {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e7 M A ⊆ e7 M A':=by
 intro x hx
 simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem G2 (L:List ℕ):∀ (am a:ℕ),a ∈ r5 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [r5] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [r5] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d8 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def O (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k3 M target (List.range d6)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j1 raw []).map (t9 pairs lanes)
def l4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k3 M target (List.range d6)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g0 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (t4 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k3 M target (List.range d6)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g0 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Ci (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l4 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (t4 M (k3 M target (List.range d6)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem G1:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j1 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j1]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j1,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j1,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Ck:∀ (xs acc:List ℕ),acc.Nodup->(j1 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j1];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j1,if_pos hc];exact ih acc h
  . rw [j1,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem No (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(t9 pairs lanes w).tt=w:=rfl
theorem Ej (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (t9 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,No]
theorem G8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (O M target lanes A).map E.tt =
   j1 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Ej _ _ _
theorem Dq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  t4 M pairs lanes (t9 pairs lanes y)=true:=by
 have e:t4 M pairs lanes (t9 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f1 pairs y) (f1 pairs y)&&Nat.beq (f6 pairs y) (f6 pairs y) &&
   Nat.beq (Nat.xor (f1 pairs y) (f6 pairs y)) (Nat.xor (f1 pairs y) (f6 pairs y)) &&
   Nat.beq (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f6 pairs y)))
    (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f6 pairs y))) &&
   Nat.beq (i0 y lanes) (i0 y lanes)&&Nat.beq (i1 y lanes) (i1 y lanes) &&
   Nat.beq (Nat.lor (i0 y lanes) (i1 y lanes))
    (Nat.lor (i0 y lanes) (i1 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem G5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ O M target lanes A) :
  ∃ x ∈ A,w=t9 (k3 M target (List.range d6)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [O,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(G1 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem A6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  l4 M target ngoal m60 guard binit K lanes (O M target lanes A) A=true:=by
 rw [Ci,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [G8];exact Ck _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=G5 hw
   exact Dq (by rw [e5,e5,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((O M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [G8]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (G1 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=G5 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ep ha hl
theorem a6 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a7 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem c8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a6 (a6 h)
theorem c4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a7 (a6 h)
theorem c5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a6 (a7 h)
theorem b9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a7 (a7 h)
def y4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def Z (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e4 xs M) M' &&
 Nat.beq (e4 xs (Nat.land e3 M)) (Nat.land e3 M') &&
 let L1:=(y4 M A).map (e4 xs)
 let x0:=y4 M' A'
 L1.all (fun x=>x0.contains x)&&x0.all (fun x=>L1.contains x)
theorem Az {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ y4 M A<->x ∈ e7 M A:=by
 simp only [y4,e7,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e5]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bg {l inpw:List E}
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
theorem Bf (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h9).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Cr {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (av:Finset ℕ) (hinv:∀ i,d9 d0 av (b6 E i))
  (g:Gate) (hg:B7 g) :
  ∃ z,(d9 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 d0 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c6 d0 a)) /\
   b6 (E.map (fun w=>f8 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Fc hN
 have hmk:∀ r,d6<=r->d0.testBit r=false:=fun r hr=>by rw [m4];simp;omega
 have hmk':∀ r,r < d6->d0.testBit r=true:=fun r hr=>by rw [m4];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b6 E i,Or.inl (hinv i),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨b6 E i,Or.inl (hinv i),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d0^^^b6 E i,?_,l6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^b6 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^b6 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b6 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b6 E i&&&b6 E j,?_,l6 hl hN _ _ ?_⟩
    . by_cases hz0:b6 E i&&&b6 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b6 E i&&&b6 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,H1 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,H1 (hi i)];exact hinv i
            . by_cases he:b6 E i=b6 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨b6 E i|||b6 E j,?_,l6 hl hN _ _ ?_⟩
    . by_cases hz0:b6 E i|||b6 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b6 E i|||b6 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,I4 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,I4 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:b6 E i=b6 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d0^^^b6 E i,?_,l6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^b6 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^b6 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b6 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem El (gs:List Gate) (hg:∀ g ∈ gs,B7 g)
  (ht0:e3≠0) (ht1:e3≠d0) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h9).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d6 ->
   (∀ i,d9 d0 av (b6 E i))->∀ o,b6 (v8 gs E) o=e3 ->
   e0 (b2 d0) (c6 d0) e3 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Cr hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f8 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f8,hl w0 hw0]
  have hN':(E.map (fun w=>f8 w g)).length=d6:=by simp [hN]
  have hnot_tail:(gs.filter h9).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h9).length =
     (if h9 g then 1 else 0)+(gs.filter h9).length:=by
    cases h:h9 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d9 d0 av (b6 (E.map (fun w=>f8 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [B6 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d9 d0 (insert z av) (b6 (E.map (fun w=>f8 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B6 hl g hi]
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
    have hinv':∀ i,d9 d0 (insert z av) (b6 (E.map (fun w=>f8 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Bi (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  e0 (b2 m) (c6 m) g nb k s ->
  e0 (b2 (e4 xs m)) (c6 (e4 xs m))
   (e4 xs g) nb k (s.image (e4 xs)):=by
 let f:=e4 xs
 have fi:Function.Injective f:=Cb xs
 have z0:f 0=0:=Bu xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ca xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ch xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cc xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def x6 (M:ℕ) (k:ℕ):Prop :=
 ¬ e0 (b2 M) (c6 M) (e3&&&M) true k (C9 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e0 (b2 M) (c6 M) (e3&&&M) true k (e7 M A)
theorem a2 {M k:ℕ} (h:H M F k):x6 M k:=h
theorem D9 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (x3 hb (En h))
theorem e8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 D9 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a3 (am:ℕ) {M k:ℕ} (h:x6 M k):H M (B am) k :=
 D9 (G2 F am) h
def V (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e7 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g1 (b2 M) (c6 M) (e3&&&M) true 0 zs S
theorem q4 {M K:ℕ} {A:List ℕ} (h:V M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Bz hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem g3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
theorem F2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d8 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  V M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F9 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b2 p.1) (c6 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,b5 M pairs lanes w:=fun w hw =>
  G6 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':g1 (b2 M) (c6 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E6 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G9 hwf_l (by omega)
 have hsub_bi:=g2 lanes.length (k0 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>e7 M' A) lanes K (binit - N l) l:=by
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
  exact u8 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q7 hpairs hwf_l htr_u
    rw [hl,p9] at h1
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
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact q6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d8 M req l=true:=by
  simp only [d8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d8 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Cg (avM_fn:=fun M'=>e7 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - N l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (N l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard true K 0 (binit - N l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def r8:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::r8 ws (m/2) else r8 ws (m/2)
theorem y2 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Bl {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a4 M req I:=by
 induction hsub with
 | slnil=>simp [a4]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a4,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a4 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a4]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem f5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (O M target lanes A)).filter
   (fun l=>d8 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  V M A K req:=by
 have hchkA:=A6 (A:=A) hchk
 apply F2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((O M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (O M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (O M target lanes A):=Bl hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (O M target lanes A)).filter
   (U m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine q4 (f5 (req:=[]) hchk hL ?_)
 simpa [d8] using hRoots
theorem b4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=O M target lanes A
       if U m60 guard binit K inpw then
        !T M target ngoal m60 guard true K 0 (Nat.sub binit (N inpw)) inpw
       else true)=true) :
  V M A K A:=by
 have hchkA:=A6 (A:=A) hchk
 apply F2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((O M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ O M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ O M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=O M target lanes A:=Bg hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem De (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e4 xs M=M')
  (hT:e4 xs (e3&&&M)=e3&&&M')
  (hA:(e7 M A).image (e4 xs)=e7 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Bi xs M (e3&&&M) true k (e7 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem a1 (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:Z xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold Z at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e5,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply De xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Az]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cj {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d8 M req l&&U m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g1 (b2 M) (c6 M) target true 0 zs (l.map E.tt).toFinset) :
  V M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F9 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b2 p.1) (c6 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,b5 M pairs lanes w:=fun w hw=>G6 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':g1 (b2 M) (c6 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E6 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G9 hwf_l (by omega)
 have hsub_bi:=g2 lanes.length (k0 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>e7 M' A) lanes K (binit - N l) l:=by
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
  exact u8 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q7 hpairs hwf_l htr_u
    rw [hl,p9] at h1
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
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact q6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d8 M req l=true:=by
  simp only [d8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d8 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Ao:List (ℕ×ℕ):=[]
abbrev iY:List E:=O 318768320 301990976 Ao F
abbrev jI (k:ℕ) (s:J):Bool:=!T 318768320 301990976 16777344 0xff 0 s.nb k s.ls s.pz s.ws
abbrev b3:List J:=((a4 318768320 [] iY).filter (U 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev x0:List (ℕ×ℕ):=[(18538824768,4)]
abbrev iZ:List E:=O 53435436096 1342178368 x0 (B 2045)
abbrev jJ (k:ℕ) (s:J):Bool:=!T 53435436096 1342178368 52093257728 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j7:List J:=((a4 53435436096 [] iZ).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(53435436096,6)]
abbrev jA:List E:=O 55616474304 3523216448 Ap (B 2045)
abbrev jK (k:ℕ) (s:J):Bool:=!T 55616474304 3523216448 52093257856 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev jS:List J:=((a4 55616474304 [] jA).filter (U 0xfffffffff 32 34 8)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(20719861760,4)]
abbrev jB:List E:=O 20719862976 3523216448 Aq F
abbrev jL (k:ℕ) (s:J):Bool:=!T 20719862976 3523216448 17196646528 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jT:List J:=((a4 20719862976 [] jB).filter (U 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(50331843,4)]
abbrev jC:List E:=O 587204835 33554499 Ar F
abbrev jM (k:ℕ) (s:J):Bool:=!T 587204835 33554499 553650336 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jU:List J:=((a4 587204835 [] jC).filter (U 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(20719862976,6),(53435436096,5),(38168168640,5),(54525955200,5)]
abbrev bK:List E:=O 55616474304 3523216448 W3 F
abbrev dO (k:ℕ) (s:J):Bool:=!T 55616474304 3523216448 52093257856 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fS:List J:=((a4 55616474304 [] bK).filter (U 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨true,0,Nat.sub 8788064 (N l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(55616474304,7),(38168168640,5),(53435433009,5),(587204835,5),(53687094450,5),(53435436096,5),(54525955200,5)]
abbrev bL:List E:=O 55616474355 3523216467 W4 (B 2047)
abbrev dP (k:ℕ) (s:J):Bool:=!T 55616474355 3523216467 52093257888 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev fT:List J:=((a4 55616474355 [] bL).filter (U 0x7fffffffffffffff 2233928386592 2443359172833 8)).map (fun l=>⟨true,0,Nat.sub 2443359172833 (N l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(150995529,4)]
abbrev bM:List E:=O 687868521 134217801 W5 (B 1535)
abbrev dQ (k:ℕ) (s:J):Bool:=!T 687868521 134217801 553650720 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fU:List J:=((a4 687868521 [] bM).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(53687299200,6)]
abbrev bN:List E:=O 57982283136 6442525696 W6 (B 2043)
abbrev dR (k:ℕ) (s:J):Bool:=!T 57982283136 6442525696 51539757440 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fV:List J:=((a4 57982283136 [] bN).filter (U 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(587204835,5)]
abbrev bO:List E:=O 654313959 33554503 W7 (B 2047)
abbrev dS (k:ℕ) (s:J):Bool:=!T 654313959 33554503 620759456 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fW:List J:=((a4 654313959 [] bO).filter (U 0x7ffffffff 32 33 6)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev W8:List (ℕ×ℕ):=[]
abbrev bP:List E:=O 184550080 167772224 W8 F
abbrev dT (k:ℕ) (s:J):Bool:=!T 184550080 167772224 16777856 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev fX:List J:=((a4 184550080 [] bP).filter (U 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (N l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(184550080,4)]
abbrev bQ:List E:=O 187433664 168558656 W9 F
abbrev dU (k:ℕ) (s:J):Bool:=!T 187433664 168558656 18875008 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fY:List J:=((a4 187433664 [] bQ).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(184550080,4)]
abbrev bR:List E:=O 184550091 167772235 X0 F
abbrev dV (k:ℕ) (s:J):Bool:=!T 184550091 167772235 16777856 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev fZ:List J:=((a4 184550091 [] bR).filter (U 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(187433664,6),(425985600,5)]
abbrev bS:List E:=O 460064448 441189440 X1 F
abbrev dW (k:ℕ) (s:J):Bool:=!T 460064448 441189440 18875008 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gA:List J:=((a4 460064448 [] bS).filter (U 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (N l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(187433664,6),(119275968,5)]
abbrev bT:List E:=O 255591360 168558656 X2 F
abbrev dX (k:ℕ) (s:J):Bool:=!T 255591360 168558656 87032704 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gB:List J:=((a4 255591360 [] bT).filter (U 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (N l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(187433675,7),(732695232,7),(698613801,5),(587204835,5)]
abbrev bU:List E:=O 732695275 168558667 X3 F
abbrev dY (k:ℕ) (s:J):Bool:=!T 732695275 168558667 564136608 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev gC:List J:=((a4 732695275 [] bU).filter (U 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨true,0,Nat.sub 9054240 (N l),l⟩)
abbrev Q2:List (ℕ×ℕ):=[(687868521,7)]
abbrev Kv:List E:=O 800852975 168558671 Q2 (B 1535)
abbrev Ni (k:ℕ) (s:J):Bool:=!T 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Pr:List J:=((a4 800852975 [] Kv).filter (fun l=>d8 800852975 [] l&&U 0x7ffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev Q3:List (ℕ×ℕ):=[(732695232,8)]
abbrev Kw:List E:=O 800852975 168558671 Q3 (B 2039)
abbrev Nj (k:ℕ) (s:J):Bool:=!T 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ps:List J:=((a4 800852975 [8726282760] Kw).filter (fun l=>d8 800852975 [8726282760] l&&U 0x7ffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Q4:List (ℕ×ℕ):=[(654313959,7),(754977645,7),(732695275,8),(732695232,7),(766771245,7),(687868521,5),(698613801,5)]
abbrev Kx:List E:=O 800852975 168558671 Q4 (B 2047)
abbrev Nk (k:ℕ) (s:J):Bool:=!T 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Pt:List J:=((a4 800852975 [16515072,8726282760] Kx).filter (fun l=>d8 800852975 [16515072,8726282760] l&&U 0x7ffffffffffffffffffffffff 2233928386592 2513135343778 9 l)).map (fun l=>⟨true,0,Nat.sub 2513135343778 (N l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(30064885760,4)]
abbrev bV:List E:=O 30064887552 4295066624 X4 F
abbrev dZ (k:ℕ) (s:J):Bool:=!T 30064887552 4295066624 25769820928 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gD:List J:=((a4 30064887552 [] bV).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(30534534912,6),(14176748352,6),(27262977600,6),(22900901184,6)]
abbrev bW:List E:=O 31625054016 5771363392 X5 F
abbrev eA (k:ℕ) (s:J):Bool:=!T 31625054016 5771363392 25853690624 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev gE:List J:=((a4 31625054016 [] bW).filter (U 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (N l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(30064887552,6)]
abbrev bX:List E:=O 31138633536 5368812608 X6 F
abbrev eB (k:ℕ) (s:J):Bool:=!T 31138633536 5368812608 25769820928 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gF:List J:=((a4 31138633536 [] bX).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev X7:List (ℕ×ℕ):=[(31625054016,8),(22900901205,7),(14176748365,7),(30534534940,7),(27262977625,7)]
abbrev bY:List E:=O 31625054045 5771363421 X7 F
abbrev eC (k:ℕ) (s:J):Bool:=!T 31625054045 5771363421 25853690624 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev gG:List J:=((a4 31625054045 [] bY).filter (U 0xfffffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (N l),l⟩)
abbrev X8:List (ℕ×ℕ):=[(30064887552,6)]
abbrev bZ:List E:=O 64424759040 4295066624 X8 F
abbrev eD (k:ℕ) (s:J):Bool:=!T 64424759040 4295066624 60129692416 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gH:List J:=((a4 64424759040 [] bZ).filter (U 0xffffffff 32 31 5)).map (fun l=>⟨true,0,Nat.sub 31 (N l),l⟩)
abbrev X9:List (ℕ×ℕ):=[(30064887580,7),(47244820524,5),(64424759040,6),(55834578228,5)]
abbrev cA:List E:=O 64424759100 4295066652 X9 F
abbrev eE (k:ℕ) (s:J):Bool:=!T 64424759100 4295066652 60129692448 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev gI:List J:=((a4 64424759100 [] cA).filter (U 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨true,0,Nat.sub 9050272 (N l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(587204835,5)]
abbrev cB:List E:=O 654313959 33554503 Y0 F
abbrev eF (k:ℕ) (s:J):Bool:=!T 654313959 33554503 620759456 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gJ:List J:=((a4 654313959 [] cB).filter (U 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(184550091,5),(587204835,5)]
abbrev cC:List E:=O 721423083 167772235 Y1 F
abbrev eG (k:ℕ) (s:J):Bool:=!T 721423083 167772235 553650848 0xfffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gK:List J:=((a4 721423083 [] cC).filter (U 0xfffffffff 2080 2080 5)).map (fun l=>⟨true,0,Nat.sub 2080 (N l),l⟩)
abbrev Y2:List (ℕ×ℕ):=[(31625054045,9),(62159588985,8),(57797512565,8),(65431146300,8),(49073359725,8),(64424513340,6),(57797509173,6),(754977645,6),(62159588928,7),(62159585337,6)]
abbrev cD:List E:=O 66521665405 5771363421 Y2 F
abbrev eH (k:ℕ) (s:J):Bool:=!T 66521665405 5771363421 60750301984 0xfffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev gL:List J:=((a4 66521665405 [] cD).filter (U 0xfffffffffffffffffffffffff 585610922974906400 640230471993006176 9)).map (fun l=>⟨true,0,Nat.sub 640230471993006176 (N l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[(587348160,6),(698781696,6)]
abbrev cE:List E:=O 732871360 168603712 Y3 (B 2043)
abbrev eI (k:ℕ) (s:J):Bool:=!T 732871360 168603712 564267648 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev gM:List J:=((a4 732871360 [] cE).filter (U 0xffffffffffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (N l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(53687299200,6)]
abbrev cF:List E:=O 62277267072 2147591168 Y4 (B 2043)
abbrev eJ (k:ℕ) (s:J):Bool:=!T 62277267072 2147591168 60129675904 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gN:List J:=((a4 62277267072 [] cF).filter (U 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(57982283190,8),(64424759100,8),(62277267072,7),(47244820524,5),(62277029562,7),(55834787892,5)]
abbrev cG:List E:=O 66572251070 6442558494 Y5 (B 2047)
abbrev eK (k:ℕ) (s:J):Bool:=!T 66572251070 6442558494 60129692576 0xfffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev gO:List J:=((a4 66572251070 [] cG).filter (U 0xfffffffffffffffffffffffff 34905131040 39234709601 9)).map (fun l=>⟨true,0,Nat.sub 39234709601 (N l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(66537652285,10),(66588250046,10),(800852975,10),(66521665405,10),(67612184510,10),(51254397935,10),(55616474355,9),(55629843648,9)]
abbrev cH:List E:=O 68719218687 7957382239 Y6 (B 2047)
abbrev eL (k:ℕ) (s:J):Bool:=!T 68719218687 7957382239 60761836448 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev gP:List J:=((a4 68719218687 [] cH).filter (U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 156373896276130 12)).map (fun l=>⟨true,0,Nat.sub 156373896276130 (N l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(14176747520,4)]
abbrev cI:List E:=O 14176748352 5502926912 Y7 (B 2031)
abbrev eM (k:ℕ) (s:J):Bool:=!T 14176748352 5502926912 8673821440 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gQ:List J:=((a4 14176748352 [] cI).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(50344128,4)]
abbrev cJ:List E:=O 117469632 33566784 Y8 (B 4030)
abbrev eN (k:ℕ) (s:J):Bool:=!T 117469632 33566784 83902848 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev gR:List J:=((a4 117469632 [] cJ).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(30064887552,7),(15032443776,6),(23622411648,6)]
abbrev cK:List E:=O 32212379520 6442558464 Y9 (B 3835)
abbrev eO (k:ℕ) (s:J):Bool:=!T 32212379520 6442558464 25769821056 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev gS:List J:=((a4 32212379520 [] cK).filter (U 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (N l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(31632654336,8),(29451091968,7),(16361717760,7),(25087967232,7),(32723435520,7)]
abbrev cL:List E:=O 33814216704 7957381120 Z0 F
abbrev eP (k:ℕ) (s:J):Bool:=!T 33814216704 7957381120 25856835584 0x3fffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev gT:List J:=((a4 33814216704 [] cL).filter (U 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (N l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(32723435520,7),(32220120960,7),(30541873152,6),(23628088704,6),(15270937472,6),(27924104832,5)]
abbrev Sf:List E:=O 32723437440 6883378176 R0 (B 4087)
abbrev Uv (k:ℕ) (s:J):Bool:=!T 32723437440 6883378176 25840059264 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Xk:List J:=((a4 32723437440 [] Sf).filter (U 0xffffffffffffffff 34905131040 38160443489 8)).map (fun l=>⟨true,0,Nat.sub 38160443489 (N l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(15032443776,5)]
abbrev Sg:List E:=O 16106189760 7516237888 R1 F
abbrev Uw (k:ℕ) (s:J):Bool:=!T 16106189760 7516237888 8589951872 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xl:List J:=((a4 16106189760 [] Sg).filter (U 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(25082032128,7),(24696157632,7),(23991420288,6),(20719862976,6),(22900985856,6),(7633662400,6),(117469632,5),(22900901184,6),(23622411648,6)]
abbrev Sh:List E:=O 25082033600 7818261568 R2 F
abbrev Ux (k:ℕ) (s:J):Bool:=!T 25082033600 7818261568 17263772032 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Xm:List J:=((a4 25082033600 [] Sh).filter (U 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l=>⟨true,0,Nat.sub 9722125057927265 (N l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(33814216704,9),(16361718720,9),(32723437440,9),(29451093696,9),(25087968704,9),(31632654336,8),(24702092736,7),(16361717760,7),(460064448,7),(29451091968,7),(25087967232,7),(32220120960,7),(255591360,7),(30541873152,6),(27269529600,6),(22906404864,6)]
abbrev Q9:List E:=O 33814218688 7957382208 R3 (B 4087)
abbrev w1 (k:ℕ) (s:J):Bool:=!T 33814218688 7957382208 25856836480 0x7ffffffffffffffffffffffff 40242876197721568301482641440 s.nb k s.ls s.pz s.ws
abbrev U4:List J:=((a4 33814218688 [] Q9).filter (U 0x7ffffffffffffffffffffffff 40242876197721568301482641440 45273230925112083327626909793 10)).map (fun l=>⟨true,0,Nat.sub 45273230925112083327626909793 (N l),l⟩)
abbrev w2:List J:=[247,239,223,191,127,255].map (fun m=>let l:=r8 Q9 m;⟨true,0,Nat.sub 45273230925112083327626909793 (N l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(255652800,8),(7633662400,6),(14180155392,6),(14176800768,6),(14176748352,6),(7635468736,6)]
abbrev Si:List E:=O 16361780160 7684796480 R4 (B 3839)
abbrev Uy (k:ℕ) (s:J):Bool:=!T 16361780160 7684796480 8676983680 0x7ffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Xn:List J:=((a4 16361780160 [] Si).filter (U 0x7ffffffffffffffffffffffff 34905131040 38177487073 9)).map (fun l=>⟨true,0,Nat.sub 38177487073 (N l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(255652800,8)]
abbrev Sj:List E:=O 528349120 441300032 R5 (B 3839)
abbrev Uz (k:ℕ) (s:J):Bool:=!T 528349120 441300032 87049088 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xo:List J:=((a4 528349120 [] Sj).filter (U 0xffffffffffffffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(30064887552,7)]
abbrev Sk:List E:=O 32212379520 6442558464 R6 (B 3839)
abbrev Va (k:ℕ) (s:J):Bool:=!T 32212379520 6442558464 25769821056 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xp:List J:=((a4 32212379520 [] Sk).filter (U 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(30064887552,7)]
abbrev Sl:List E:=O 31138633536 5368812608 R7 (B 3839)
abbrev Vb (k:ℕ) (s:J):Bool:=!T 31138633536 5368812608 25769820928 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xq:List J:=((a4 31138633536 [] Sl).filter (U 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(20719861760,4)]
abbrev Sm:List E:=O 20719862976 3523216448 R8 (B 3069)
abbrev Vc (k:ℕ) (s:J):Bool:=!T 20719862976 3523216448 17196646528 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev Xr:List J:=((a4 20719862976 [] Sm).filter (U 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(15270937472,7),(255591360,7),(14176748352,6),(11995710144,6),(15267267456,5)]
abbrev Sn:List E:=O 16361718720 7684751424 R9 (B 4093)
abbrev Vd (k:ℕ) (s:J):Bool:=!T 16361718720 7684751424 8676967296 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Xs:List J:=((a4 16361718720 [] Sn).filter (U 0xffffffffffffffff 545392672 596256865 8)).map (fun l=>⟨true,0,Nat.sub 596256865 (N l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(318768320,4)]
abbrev So:List E:=O 318846144 302068800 S0 (B 4030)
abbrev Ve (k:ℕ) (s:J):Bool:=!T 318846144 302068800 16777344 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev Xt:List J:=((a4 318846144 [] So).filter (U 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(255591360,7),(318846144,6)]
abbrev Sp:List E:=O 528349120 441300032 S1 (B 4093)
abbrev Vf (k:ℕ) (s:J):Bool:=!T 528349120 441300032 87049088 0xffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Xu:List J:=((a4 528349120 [] Sp).filter (U 0xffffffffffffffffffffffff 2080 2209 8)).map (fun l=>⟨true,0,Nat.sub 2209 (N l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(3271557312,4)]
abbrev Sq:List E:=O 7633633728 7549747264 S2 (B 4030)
abbrev Vg (k:ℕ) (s:J):Bool:=!T 7633633728 7549747264 83886464 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Xv:List J:=((a4 7633633728 [] Sq).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(15036112896,6),(23628177408,5)]
abbrev Sr:List E:=O 32220241920 6447276032 S3 (B 3963)
abbrev Vh (k:ℕ) (s:J):Bool:=!T 32220241920 6447276032 25772965888 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Xw:List J:=((a4 32220241920 [] Sr).filter (U 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (N l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(50331843,4)]
abbrev Ss:List E:=O 117440967 33554503 S4 (B 4094)
abbrev Vi (k:ℕ) (s:J):Bool:=!T 117440967 33554503 83886464 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Xx:List J:=((a4 117440967 [] Ss).filter (U 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(117440967,6)]
abbrev Su:List E:=O 117469639 33566791 S5 (B 4094)
abbrev Vj (k:ℕ) (s:J):Bool:=!T 117469639 33566791 83902848 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xy:List J:=((a4 117469639 [] Su).filter (U 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(419432000,4)]
abbrev Sv:List E:=O 27262977600 1476396096 S6 (B 3069)
abbrev Vk (k:ℕ) (s:J):Bool:=!T 27262977600 1476396096 25786581504 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Xz:List J:=((a4 27262977600 [] Sv).filter (U 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(32220241920,8),(27924211328,8),(23622411648,7),(15036112896,6),(15032443776,6)]
abbrev Sw:List E:=O 32220243840 6447277056 S7 (B 3963)
abbrev Vl (k:ℕ) (s:J):Bool:=!T 32220243840 6447277056 25772966784 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ya:List J:=((a4 32220243840 [] Sw).filter (U 0xffffffffffffffff 545392672 596519009 9)).map (fun l=>⟨true,0,Nat.sub 596519009 (N l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(22900985856,6),(14176800768,6),(27263078400,5),(30534533120,4),(30064885760,4)]
abbrev Sx:List E:=O 31625170944 5771464704 S8 F
abbrev Vm (k:ℕ) (s:J):Bool:=!T 31625170944 5771464704 25853706240 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yb:List J:=((a4 31625170944 [] Sx).filter (U 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (N l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(31625054016,8),(27263080000,7),(31625170944,7),(31138633536,7),(22900985856,6),(14176800768,6),(30064887552,6)]
abbrev Sy:List E:=O 31625172800 5771465792 S9 F
abbrev Vn (k:ℕ) (s:J):Bool:=!T 31625172800 5771465792 25853707008 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Yc:List J:=((a4 31625172800 [] Sy).filter (U 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (N l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(117469639,8),(23622411670,7),(22900901205,7),(22900985877,7),(23991420310,7)]
abbrev Gi:List E:=O 25082033623 7818261591 J1 (B 4094)
abbrev Gy (k:ℕ) (s:J):Bool:=!T 25082033623 7818261591 17263772032 0xfffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hw:List J:=((a4 25082033623 [] Gi).filter (fun l=>d8 25082033623 [] l&&U 0xfffffffffffffffffffff 545392672 579479713 9 l)).map (fun l=>⟨true,0,Nat.sub 579479713 (N l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(25082033600,9)]
abbrev Gj:List E:=O 25082033623 7818261591 J2 F
abbrev Gz (k:ℕ) (s:J):Bool:=!T 25082033623 7818261591 17263772032 0xfffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hx:List J:=((a4 25082033623 [63] Gj).filter (fun l=>d8 25082033623 [63] l&&U 0xfffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(27924211328,8),(23622411648,6),(15036112896,6),(30064887552,6)]
abbrev Sz:List E:=O 32220243840 6447277056 T0 (B 2043)
abbrev Vo (k:ℕ) (s:J):Bool:=!T 32220243840 6447277056 25772966784 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yd:List J:=((a4 32220243840 [] Sz).filter (U 0xffffffffffffffff 8521760 9054368 8)).map (fun l=>⟨true,0,Nat.sub 9054368 (N l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(27924211328,8)]
abbrev Ta:List E:=O 28998219456 3226317888 T1 (B 4091)
abbrev Vp (k:ℕ) (s:J):Bool:=!T 28998219456 3226317888 25771901568 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ye:List J:=((a4 28998219456 [] Ta).filter (U 0x7fffffffffffff 32 31 7)).map (fun l=>⟨true,0,Nat.sub 31 (N l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(117469632,6),(7633633728,6)]
abbrev Tb:List E:=O 7633662400 7549759552 T2 (B 4030)
abbrev Vq (k:ℕ) (s:J):Bool:=!T 7633662400 7549759552 83902848 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yf:List J:=((a4 7633662400 [] Tb).filter (U 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (N l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(32220243840,9),(24696157632,7),(28998219456,8),(31138633536,7),(16106189760,7),(13962104832,6)]
abbrev Tc:List E:=O 33294251968 7521285184 T3 (B 4091)
abbrev Vr (k:ℕ) (s:J):Bool:=!T 33294251968 7521285184 25772966784 0xffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Yg:List J:=((a4 33294251968 [] Tc).filter (U 0xffffffffffffffffffffffff 34905131040 38160439456 9)).map (fun l=>⟨true,0,Nat.sub 38160439456 (N l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(16361717760,7),(11995755200,7),(14176800768,6),(14176748352,6)]
abbrev Td:List E:=O 16361780160 7684796480 T4 F
abbrev Vs (k:ℕ) (s:J):Bool:=!T 16361780160 7684796480 8676983680 0x7ffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yh:List J:=((a4 16361780160 [] Td).filter (U 0x7ffffffffffffffffffffffff 8521760 9054305 8)).map (fun l=>⟨true,0,Nat.sub 9054305 (N l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(31146233856,7),(31138633536,7),(23622411648,6),(23628088704,6)]
abbrev Te:List E:=O 33294251968 7521285184 T5 F
abbrev Vt (k:ℕ) (s:J):Bool:=!T 33294251968 7521285184 25772966784 0xffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yi:List J:=((a4 33294251968 [] Te).filter (U 0xffffffffffffffffffffffff 8521760 9054305 8)).map (fun l=>⟨true,0,Nat.sub 9054305 (N l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(23991420288,6),(15267324800,6),(28360312448,6),(32220241920,7),(30534534912,6)]
abbrev Tf:List E:=O 32723560320 6883484672 T6 F
abbrev Vu (k:ℕ) (s:J):Bool:=!T 32723560320 6883484672 25840075648 0x7ffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yj:List J:=((a4 32723560320 [] Tf).filter (U 0x7ffffffffffffffffffffffff 545392672 579217570 8)).map (fun l=>⟨true,0,Nat.sub 579217570 (N l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(32212379520,9)]
abbrev Gk:List E:=O 33814345664 7957492800 J3 (B 3835)
abbrev Ha (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hy:List J:=((a4 33814345664 [] Gk).filter (fun l=>d8 33814345664 [] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (N l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(33814218688,11)]
abbrev Gl:List E:=O 33814345664 7957492800 J4 (B 3831)
abbrev Hb (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hz:List J:=((a4 33814345664 [258048] Gl).filter (fun l=>d8 33814345664 [258048] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(31625054016,8),(16361780160,10),(528349120,9),(25082033600,9),(31632654336,8),(32212379520,8),(32723435520,8)]
abbrev Gm:List E:=O 33814345664 7957492800 J5 (B 3839)
abbrev Hc (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Ia:List J:=((a4 33814345664 [16515072,258048] Gm).filter (fun l=>d8 33814345664 [16515072,258048] l&&U 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2443358906467 11 l)).map (fun l=>⟨true,0,Nat.sub 2443358906467 (N l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(20719862976,8)]
abbrev Gn:List E:=O 33814345664 7957492800 J6 (B 3069)
abbrev Hd (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ib:List J:=((a4 33814345664 [4363141380] Gn).filter (fun l=>d8 33814345664 [4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(20719862976,8)]
abbrev Go:List E:=O 33814345664 7957492800 J7 (B 4029)
abbrev He (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ic:List J:=((a4 33814345664 [17452565520,4363141380] Go).filter (fun l=>d8 33814345664 [17452565520,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (N l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(29451093696,9),(32220243840,9),(528349120,9),(32723437440,9),(16361718720,9),(25082033600,9),(31625054016,8)]
abbrev J0:List E:=O 33814345664 7957492800 J8 (B 4093)
abbrev v6 (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev K5:List J:=((a4 33814345664 [1090785345,17452565520,4363141380] J0).filter (fun l=>d8 33814345664 [1090785345,17452565520,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2442268387490 11 l)).map (fun l=>⟨true,0,Nat.sub 2442268387490 (N l),l⟩)
abbrev v7:List J:=[479,383,511].map (fun m=>let l:=r8 J0 m;⟨true,0,Nat.sub 2442268387490 (N l),l⟩)
abbrev H5:List (ℕ×ℕ):=[(32220243840,10)]
abbrev Ez:List E:=O 33814345664 7957492800 H5 (B 3963)
abbrev Ff (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Fu:List J:=((a4 33814345664 [4032,4363141380] Ez).filter (fun l=>d8 33814345664 [4032,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev H6:List (ℕ×ℕ):=[(31632773120,9),(29451204288,10),(31625172800,9),(33294251968,10),(27924211328,8),(25082033600,9),(16361780160,9)]
abbrev H3:List E:=O 33814345664 7957492800 H6 (B 4091)
abbrev i3 (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev I5:List J:=((a4 33814345664 [2181570690,4032,4363141380] H3).filter (fun l=>d8 33814345664 [2181570690,4032,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2373565425762 11 l)).map (fun l=>⟨true,0,Nat.sub 2373565425762 (N l),l⟩)
abbrev j4:List J:=[495,383,255,511].map (fun m=>let l:=r8 H3 m;⟨true,0,Nat.sub 2373565425762 (N l),l⟩)
abbrev x7:List J:=(j4.drop 3).flatMap (i4 33814345664 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 10)
abbrev H7:List (ℕ×ℕ):=[(33814218688,11)]
abbrev Fa:List E:=O 33814345664 7957492800 H7 (B 4087)
abbrev Fg (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Fv:List J:=((a4 33814345664 [258048,4032,4363141380] Fa).filter (fun l=>d8 33814345664 [258048,4032,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨true,0,Nat.sub 32 (N l),l⟩)
abbrev H8:List (ℕ×ℕ):=[(33814216704,9),(29451093696,9),(31632654336,8),(25087968704,9),(16361780160,9),(33294251968,9),(32723560320,9),(31625054016,8),(25082033600,9)]
abbrev H4:List E:=O 33814345664 7957492800 H8 F
abbrev d2 (k:ℕ) (s:J):Bool:=!T 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev I6:List J:=((a4 33814345664 [16515072,258048,4032,4363141380] H4).filter (fun l=>d8 33814345664 [16515072,258048,4032,4363141380] l&&U 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 9726454384965794 11 l)).map (fun l=>⟨true,0,Nat.sub 9726454384965794 (N l),l⟩)
abbrev d4:List J:=[983,951,759,503,1015,975,943,751,495,1007,991,959,767,511,1023].map (fun m=>let l:=r8 H4 m;⟨true,0,Nat.sub 9726454384965794 (N l),l⟩)
abbrev x8:List J:=((d4.drop 1).take 1).flatMap (i4 33814345664 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 10)
abbrev x9:List J:=((d4.drop 11).take 1).flatMap (i4 33814345664 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 10)
abbrev x5:List J:=(d4.drop 14).flatMap (i4 33814345664 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 10)
abbrev T7:List (ℕ×ℕ):=[(318768320,4)]
abbrev Tg:List E:=O 318768339 301990995 T7 (B 4030)
abbrev Vv (k:ℕ) (s:J):Bool:=!T 318768339 301990995 16777344 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev Yk:List J:=((a4 318768339 [] Tg).filter (U 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(50331843,4)]
abbrev Th:List E:=O 184550091 167772235 T8 (B 4030)
abbrev Vw (k:ℕ) (s:J):Bool:=!T 184550091 167772235 16777856 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev Yl:List J:=((a4 184550091 [] Th).filter (U 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(187432971,6),(184550091,6)]
abbrev Ti:List E:=O 187433675 168558667 T9 (B 4030)
abbrev Vx (k:ℕ) (s:J):Bool:=!T 187433675 168558667 18875008 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Ym:List J:=((a4 187433675 [] Ti).filter (U 0xffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (N l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(187433675,8),(119275975,8),(221511693,6),(218104653,6)]
abbrev Tj:List E:=O 255591375 168558671 U0 (B 4030)
abbrev Vy (k:ℕ) (s:J):Bool:=!T 255591375 168558671 87032704 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yn:List J:=((a4 255591375 [] Tj).filter (U 0x7fffffffffffffff 8521760 9320545 9)).map (fun l=>⟨true,0,Nat.sub 9320545 (N l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(119275975,8),(187433675,7),(221511693,6),(218104653,6)]
abbrev Tk:List E:=O 255591375 168558671 U1 (B 4094)
abbrev Vz (k:ℕ) (s:J):Bool:=!T 255591375 168558671 87032704 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yo:List J:=((a4 255591375 [] Tk).filter (U 0x7fffffffffffffff 8521760 9054304 8)).map (fun l=>⟨true,0,Nat.sub 9054304 (N l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(30064772892,6),(30064885788,5)]
abbrev Tl:List E:=O 30064887580 4295066652 U2 (B 4094)
abbrev Wa (k:ℕ) (s:J):Bool:=!T 30064887580 4295066652 25769820928 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yp:List J:=((a4 30064887580 [] Tl).filter (U 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (N l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(14176748365,8),(30534534940,8),(27917289114,6),(117440967,6)]
abbrev Tm:List E:=O 33806092255 7952401503 U3 (B 4094)
abbrev Wb (k:ℕ) (s:J):Bool:=!T 33806092255 7952401503 25853690752 0x7ffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yq:List J:=((a4 33806092255 [] Tm).filter (U 0x7ffffffffffffffffffffff 8521760 9320545 9)).map (fun l=>⟨true,0,Nat.sub 9320545 (N l),l⟩)
abbrev J9:List (ℕ×ℕ):=[(32220120990,10)]
abbrev Gp:List E:=O 33814218719 7957382239 J9 (B 3070)
abbrev Hf (k:ℕ) (s:J):Bool:=!T 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Id:List J:=((a4 33814218719 [] Gp).filter (fun l=>d8 33814218719 [] l&&U 0xffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev K0:List (ℕ×ℕ):=[(255591375,10)]
abbrev Gq:List E:=O 33814218719 7957382239 K0 (B 4030)
abbrev Hg (k:ℕ) (s:J):Bool:=!T 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ie:List J:=((a4 33814218719 [17452565520] Gq).filter (fun l=>d8 33814218719 [17452565520] l&&U 0xffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (N l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(32220120990,9),(255591375,9),(33806092255,10),(14180155405,8),(30534534940,8),(30541873180,8),(119275975,8),(14176748365,8),(27924104858,8)]
abbrev Gr:List E:=O 33814218719 7957382239 K1 (B 4094)
abbrev Hh (k:ℕ) (s:J):Bool:=!T 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev If:List J:=((a4 33814218719 [1090785345,17452565520] Gr).filter (fun l=>d8 33814218719 [1090785345,17452565520] l&&U 0xffffffffffffffffffffffffffffffffffff 9150170671482912 10007999171926178 11 l)).map (fun l=>⟨true,0,Nat.sub 10007999171926178 (N l),l⟩)
abbrev K7:List (ℕ×ℕ):=[(55616474304,9)]
abbrev Iy:List E:=O 68719476735 7957492831 K7 (B 2015)
abbrev K8:List (ℕ×ℕ):=[(55616474304,9)]
abbrev Iz:List E:=O 68719476735 7957492831 K8 (B 2031)
abbrev K9:List (ℕ×ℕ):=[(55629843648,9),(66588250046,10),(66537652285,10),(800852975,10)]
abbrev Ja:List E:=O 68719476735 7957492831 K9 (B 2039)
abbrev L4:List (ℕ×ℕ):=[(55616683200,9),(732871360,9),(62277267072,8),(62174760960,9)]
abbrev Jb:List E:=O 68719476735 7957492831 L4 (B 2043)
abbrev L5:List (ℕ×ℕ):=[(55616474304,9)]
abbrev Jc:List E:=O 68719476735 7957492831 L5 (B 2045)
abbrev L6:List (ℕ×ℕ):=[(55616474355,9),(66537652285,10),(66588250046,10),(800852975,10)]
abbrev Jd:List E:=O 68719476735 7957492831 L6 (B 2046)
abbrev L8:List (ℕ×ℕ):=[(68719218687,13)]
abbrev Je:List E:=O 68719476735 7957492831 L8 (B 2047)
abbrev M0:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jf:List E:=O 68719476735 7957492831 M0 (B 3039)
abbrev M1:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jg:List E:=O 68719476735 7957492831 M1 (B 3055)
abbrev M2:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jh:List E:=O 68719476735 7957492831 M2 (B 3063)
abbrev M3:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ji:List E:=O 68719476735 7957492831 M3 (B 3067)
abbrev M4:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jj:List E:=O 68719476735 7957492831 M4 (B 3069)
abbrev M5:List (ℕ×ℕ):=[(33814218719,12)]
abbrev Jk:List E:=O 68719476735 7957492831 M5 (B 3070)
abbrev M6:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jl:List E:=O 68719476735 7957492831 M6 (B 3071)
abbrev M7:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jm:List E:=O 68719476735 7957492831 M7 (B 3551)
abbrev M8:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jn:List E:=O 68719476735 7957492831 M8 (B 3567)
abbrev M9:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jo:List E:=O 68719476735 7957492831 M9 (B 3575)
abbrev N0:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jp:List E:=O 68719476735 7957492831 N0 (B 3579)
abbrev N1:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jq:List E:=O 68719476735 7957492831 N1 (B 3581)
abbrev N2:List (ℕ×ℕ):=[(33814218719,12)]
abbrev Jr:List E:=O 68719476735 7957492831 N2 (B 3582)
abbrev N3:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Js:List E:=O 68719476735 7957492831 N3 (B 3583)
abbrev N4:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jt:List E:=O 68719476735 7957492831 N4 (B 3807)
abbrev N5:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ju:List E:=O 68719476735 7957492831 N5 (B 3823)
abbrev N6:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jv:List E:=O 68719476735 7957492831 N6 (B 3831)
abbrev N7:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jw:List E:=O 68719476735 7957492831 N7 (B 3835)
abbrev N8:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jx:List E:=O 68719476735 7957492831 N8 (B 3837)
abbrev N9:List (ℕ×ℕ):=[(33814218719,12)]
abbrev Jy:List E:=O 68719476735 7957492831 N9 (B 3838)
abbrev O0:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Jz:List E:=O 68719476735 7957492831 O0 (B 3839)
abbrev O1:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ka:List E:=O 68719476735 7957492831 O1 (B 3935)
abbrev O2:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kb:List E:=O 68719476735 7957492831 O2 (B 3951)
abbrev O3:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kc:List E:=O 68719476735 7957492831 O3 (B 3959)
abbrev O4:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kd:List E:=O 68719476735 7957492831 O4 (B 3963)
abbrev O5:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ke:List E:=O 68719476735 7957492831 O5 (B 3965)
abbrev O6:List (ℕ×ℕ):=[(33814218719,12)]
abbrev Kf:List E:=O 68719476735 7957492831 O6 (B 3966)
abbrev O7:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kg:List E:=O 68719476735 7957492831 O7 (B 3967)
abbrev O8:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kh:List E:=O 68719476735 7957492831 O8 (B 3999)
abbrev O9:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ki:List E:=O 68719476735 7957492831 O9 (B 4015)
abbrev P0:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kj:List E:=O 68719476735 7957492831 P0 (B 4023)
abbrev P1:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kk:List E:=O 68719476735 7957492831 P1 (B 4027)
abbrev P2:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kl:List E:=O 68719476735 7957492831 P2 (B 4029)
abbrev P3:List (ℕ×ℕ):=[(255591375,10)]
abbrev Km:List E:=O 68719476735 7957492831 P3 (B 4030)
abbrev P4:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kn:List E:=O 68719476735 7957492831 P4 (B 4031)
abbrev P5:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ko:List E:=O 68719476735 7957492831 P5 (B 4063)
abbrev P6:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kp:List E:=O 68719476735 7957492831 P6 (B 4079)
abbrev P7:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kq:List E:=O 68719476735 7957492831 P7 (B 4087)
abbrev P8:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Kr:List E:=O 68719476735 7957492831 P8 (B 4091)
abbrev P9:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ks:List E:=O 68719476735 7957492831 P9 (B 4093)
abbrev Q0:List (ℕ×ℕ):=[(33814218719,12)]
abbrev Kt:List E:=O 68719476735 7957492831 Q0 (B 4094)
abbrev Q1:List (ℕ×ℕ):=[(33814345664,12)]
abbrev Ku:List E:=O 68719476735 7957492831 Q1 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:X 318768320 301990976 16777344 0xff 0 0 3 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:X 53435436096 1342178368 52093257728 0xfffff 32 33 5 x0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:X 55616474304 3523216448 52093257856 0xfffffffff 32 34 8 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:X 20719862976 3523216448 17196646528 0x3ffff 32 33 5 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:X 587204835 33554499 553650336 0xfffff 32 32 4 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:X 55616474304 3523216448 52093257856 0xfffffffff 8521760 8788064 6 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:X 55616474355 3523216467 52093257888 0x7fffffffffffffff 2233928386592 2443359172833 8 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:X 687868521 134217801 553650720 0xfffff 32 34 6 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:X 57982283136 6442525696 51539757440 0x7ffffffff 32 33 7 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:X 654313959 33554503 620759456 0x7ffffffff 32 33 6 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:X 184550080 167772224 16777856 0x1ff 0 0 3 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:X 187433664 168558656 18875008 0xfffff 32 33 5 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:X 184550091 167772235 16777856 0x3ffff 32 32 4 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:X 460064448 441189440 18875008 0xffffffff 2080 2144 6 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:X 255591360 168558656 87032704 0x7ffffffff 2080 2144 6 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:X 732695275 168558667 564136608 0xffffffffffffffff 8521760 9054240 7 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rz:X 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 32 34 9 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:X 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 32 33 9 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:X 800852975 168558671 632294304 0x7ffffffffffffffffffffffff 2233928386592 2513135343778 9 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:X 30064887552 4295066624 25769820928 0xfffff 32 33 5 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:X 31625054016 5771363392 25853690624 0xfffffffff 8521760 8788065 7 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:X 31138633536 5368812608 25769820928 0x7ffffffff 32 32 6 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:X 31625054045 5771363421 25853690624 0xfffffffffffffff 545392672 562436192 8 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:X 64424759040 4295066624 60129692416 0xffffffff 32 31 5 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:X 64424759100 4295066652 60129692448 0x7fffffffffffffff 8521760 9050272 7 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:X 654313959 33554503 620759456 0x7ffffffff 32 32 5 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:X 721423083 167772235 553650848 0xfffffffff 2080 2080 5 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:X 66521665405 5771363421 60750301984 0xfffffffffffffffffffffffff 585610922974906400 640230471993006176 9 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:X 732871360 168603712 564267648 0xffffffffffffffff 2080 2210 8 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:X 62277267072 2147591168 60129675904 0x7ffffffff 32 33 7 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:X 66572251070 6442558494 60129692576 0xfffffffffffffffffffffffff 34905131040 39234709601 9 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:X 68719218687 7957382239 60761836448 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 156373896276130 12 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:X 14176748352 5502926912 8673821440 0xfffff 32 34 6 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:X 117469632 33566784 83902848 0xfffff 32 33 5 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:X 32212379520 6442558464 25769821056 0xfffffffff 133152 141473 8 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:X 33814216704 7957381120 25856835584 0x3fffffffffffff 545392672 562436192 8 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:X 32723437440 6883378176 25840059264 0xffffffffffffffff 34905131040 38160443489 8 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:X 16106189760 7516237888 8589951872 0x7ffffffff 32 32 5 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:X 25082033600 7818261568 17263772032 0xfffffffffffffff 9150170671482912 9722125057927265 8 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:X 33814218688 7957382208 25856836480 0x7ffffffffffffffffffffffff 40242876197721568301482641440 45273230925112083327626909793 10 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:X 16361780160 7684796480 8676983680 0x7ffffffffffffffffffffffff 34905131040 38177487073 9 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:X 528349120 441300032 87049088 0xffffffffffffffffffffffff 32 32 8 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:X 32212379520 6442558464 25769821056 0xfffffffff 32 32 7 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:X 31138633536 5368812608 25769820928 0x7ffffffff 32 32 7 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tv:X 20719862976 3523216448 17196646528 0x3ffff 32 35 7 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tw:X 16361718720 7684751424 8676967296 0xffffffffffffffff 545392672 596256865 8 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:X 318846144 302068800 16777344 0x3fff 32 33 5 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ty:X 528349120 441300032 87049088 0xffffffffffffffffffffffff 2080 2209 8 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:X 7633633728 7549747264 83886464 0xfffff 32 33 5 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ua:X 32220241920 6447276032 25772965888 0x7ffffffff 2080 2209 7 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:X 117440967 33554503 83886464 0xfffff 32 33 5 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:X 117469639 33566791 83902848 0x7ffffffff 32 33 7 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:X 27262977600 1476396096 25786581504 0xfffff 32 34 6 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:X 32220243840 6447277056 25772966784 0xffffffffffffffff 545392672 596519009 9 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:X 31625170944 5771464704 25853706240 0x7ffffffff 545392672 579475488 6 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:X 31625172800 5771465792 25853707008 0x7fffffffffffffff 2233928386592 2373548644448 8 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:X 25082033623 7818261591 17263772032 0xfffffffffffffffffffff 545392672 579479713 9 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:X 25082033623 7818261591 17263772032 0xfffffffffffffffffffff 32 32 9 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:X 32220243840 6447277056 25772966784 0xffffffffffffffff 8521760 9054368 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:X 28998219456 3226317888 25771901568 0x7fffffffffffff 32 31 7 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:X 7633662400 7549759552 83902848 0x7ffffffff 2080 2080 6 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:X 33294251968 7521285184 25772966784 0xffffffffffffffffffffffff 34905131040 38160439456 9 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:X 16361780160 7684796480 8676983680 0x7ffffffffffffffffffffffff 8521760 9054305 8 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:X 33294251968 7521285184 25772966784 0xffffffffffffffffffffffff 8521760 9054305 8 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:X 32723560320 6883484672 25840075648 0x7ffffffffffffffffffffffff 545392672 579217570 8 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 34 11 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2443358906467 11 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 35 11 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 35 11 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2442268387490 11 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 33 11 H5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2373565425762 11 H6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 H7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:X 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 9726454384965794 11 H8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:X 318768339 301990995 16777344 0x3fff 32 33 5 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:X 184550091 167772235 16777856 0x3ffff 32 33 5 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:X 187433675 168558667 18875008 0xffffffff 2080 2145 7 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:X 255591375 168558671 87032704 0x7fffffffffffffff 8521760 9320545 9 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:X 255591375 168558671 87032704 0x7fffffffffffffff 8521760 9054304 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:X 30064887580 4295066652 25769820928 0x7ffffffff 2080 2209 7 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:X 33806092255 7952401503 25853690752 0x7ffffffffffffffffffffff 8521760 9320545 9 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:X 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 32 33 11 J9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:X 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 32 33 11 K0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:X 33814218719 7957382239 25856836480 0xffffffffffffffffffffffffffffffffffff 9150170671482912 10007999171926178 11 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320676 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9591076 13 L4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320676 13 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 L8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((Z [(24,6),(6,25),(25,34),(24,7),(6,28),(7,30),(6,10)] 18538824768 318768320 F F&&Z [(11,35),(6,31),(10,30),(7,34),(11,29),(10,25),(7,24),(6,28)] 55616474304 55616474304 (B 2015) (B 2045))&&(Z [(30,31),(11,29),(10,28),(7,24),(6,25)] 55616474304 55616474304 (B 2031) (B 2045)&&Z [(24,28),(28,25),(28,6),(25,10),(24,7),(10,34),(7,31),(6,30)] 20719861760 318768320 F F))&&((Z [(7,24),(1,28),(0,10)] 50331843 318768320 F F&&Z [(11,6),(6,25),(25,35),(11,5),(6,1),(7,34),(6,0),(5,30),(1,28),(0,10)] 53435436096 587204835 F F)&&(Z [(5,35),(1,31),(0,30)] 38168168640 587204835 F F&&Z [(11,7),(11,6),(11,5),(7,35),(11,29),(0,25),(7,24),(6,34),(5,31),(1,28),(0,10)] 54525955200 587204835 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((Z [(11,7),(7,6),(6,25),(25,35),(11,34),(7,30),(6,28),(1,4)] 53435433009 587204835 F F&&Z [(7,6),(11,35),(6,34),(7,31),(11,29),(6,25),(7,24),(6,10),(1,0),(0,4)] 53687094450 587204835 F F)&&(Z [(5,23),(4,22),(1,19),(0,18)] 55629843648 55616474355 (B 2047) (B 2047)&&Z [(27,25),(25,9),(9,7),(7,3),(9,24),(7,0),(3,28),(0,10)] 150995529 318768320 F F))&&((Z [(30,31),(17,11),(16,10),(13,6),(11,29),(10,28),(6,24),(6,7)] 53687299200 53435436096 (B 2043) (B 2045)&&Z [(27,25),(25,24),(29,35),(27,32),(25,31),(24,34),(14,13),(13,16),(17,23),(16,21),(14,19),(13,18),(9,8),(8,6),(6,10)] 732695232 57982283136 (B 2039) (B 2043))&&(Z [(25,27),(7,9),(1,3)] 754977645 654313959 (B 2047) (B 2047)&&Z [(0,6),(6,28),(3,9),(0,27),(0,1),(9,7),(7,22),(6,25),(3,21),(1,18),(0,10)] 425985600 184550091 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((Z [(18,25),(3,0),(7,21),(6,27),(3,10),(1,22),(0,28)] 187433675 460064448 F F&&Z [(26,29),(5,1),(1,0),(0,20),(0,11),(5,19),(1,18),(0,8)] 119275968 587204835 F F)&&(Z [(26,29),(20,23),(8,11)] 732695232 255591360 F F&&Z [(25,27),(11,23),(7,21),(6,18),(1,3)] 698613801 587204835 F F))&&((Z [(25,27),(7,8),(11,23),(8,21),(7,20),(6,18),(1,3)] 766771245 654313959 (B 2047) (B 2047)&&Z [(25,27),(7,9),(1,3)] 687868521 587204835 F F)&&(((B 2047)).all (fun a=>a==16515072||((B 2039)).contains a)&&((B 2047)).all (fun a=>a==8726282760||((B 1535)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((Z [(24,27),(24,25),(29,35),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] 66588250046 800852975 (B 2047) (B 2047)&&Z [(9,34),(7,33),(6,32),(9,27),(7,25),(6,24),(9,16),(7,15),(6,14)] 30064885760 184550080 F F)&&(Z [(16,28),(15,27),(14,26)] 30534534912 30064887552 F F&&Z [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(16,27),(15,26),(14,24),(8,9),(6,10)] 14176748352 30064887552 F F))&&((Z [(7,6),(6,25),(25,34),(9,33),(7,30),(6,28),(7,19),(9,21),(7,10),(6,18)] 27262977600 187433664 F F&&Z [(24,27),(24,25),(27,34),(25,32),(24,7),(7,30),(6,28),(9,26),(9,18),(9,10),(7,21),(7,8),(6,19)] 22900901184 187433664 F F)&&(Z [(24,6),(6,18),(18,27),(27,34),(24,9),(9,32),(24,21),(6,30),(21,26),(6,8),(18,4),(9,25),(9,2),(8,7),(7,0),(6,19),(4,28),(2,10),(0,22)] 22900901205 460064448 F F&&Z [(27,34),(27,10),(10,16),(27,32),(16,8),(10,14),(16,26),(10,24),(14,3),(10,2),(10,0),(8,33),(8,9),(2,15),(3,30),(2,6),(0,12)] 14176748365 31138633536 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:(((Z [(14,28),(28,16),(16,10),(10,34),(16,27),(10,26),(14,4),(4,3),(10,15),(8,33),(3,2),(4,12),(3,6),(2,30)] 30534534940 31138633536 F F&&Z [(21,27),(9,18),(27,6),(6,34),(18,33),(21,30),(18,4),(18,3),(3,19),(9,7),(7,0),(6,25),(4,22),(3,10),(0,28)] 27262977625 460064448 F F)&&(Z [(11,7),(7,6),(6,25),(25,35),(11,34),(9,33),(7,30),(6,28),(11,23),(7,19),(9,21),(7,10),(6,18),(1,4)] 62159588985 732695275 F F&&Z [(29,27),(24,25),(29,11),(27,35),(25,34),(24,7),(11,32),(7,30),(6,28),(9,26),(11,23),(9,18),(9,10),(7,21),(7,8),(6,19),(0,4),(0,3),(0,2),(0,1)] 57797512565 732695275 F F))&&((Z [(14,34),(4,3),(10,15),(8,33),(3,2),(4,12),(3,6),(2,30)] 30064887580 31138633536 F F&&Z [(11,35),(7,33),(6,32),(11,29),(7,25),(6,24),(11,17),(7,15),(6,14),(1,3),(0,2)] 47244820524 587204835 F F)&&(Z [(11,35),(7,34),(6,32),(11,29),(7,25),(6,24),(7,10),(6,8),(1,4),(0,2)] 55834578228 587204835 F F&&Z [(17,29),(16,28),(15,27),(14,26)] 65431146300 64424759100 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((Z [(30,14),(30,15),(30,16),(17,35),(16,32),(15,33),(14,34),(17,29),(16,27),(15,26),(14,24),(8,9),(6,10),(2,3),(0,4)] 49073359725 64424759100 F F&&Z [(24,26),(24,25),(29,35),(26,34),(25,33),(24,32),(6,8),(8,7),(7,10),(6,9),(0,2),(2,1),(1,4),(0,3)] 64424513340 654313959 F F)&&(Z [(29,27),(24,25),(29,11),(24,6),(27,35),(6,9),(25,34),(24,7),(11,32),(9,30),(7,28),(6,26),(0,4),(0,3),(0,2),(0,1)] 57797509173 721423083 F F&&Z [(25,27),(7,9),(1,3)] 754977645 654313959 F F))&&((Z [(8,7),(8,6),(7,26),(6,25),(26,35),(25,34),(9,33),(8,30),(7,29),(6,28),(8,20),(7,19),(9,21),(8,11),(7,10),(6,18)] 62159588928 255591360 F F&&Z [(11,9),(9,7),(7,6),(6,27),(27,25),(25,35),(11,34),(9,33),(7,30),(6,28),(3,1),(1,4)] 62159585337 721423083 F F)&&(Z [(11,23),(10,22),(9,21),(8,20),(6,18)] 66537652285 66521665405 F F&&Z [(5,17),(4,16),(1,13),(0,12)] 55616683200 55616474355 (B 2047) (B 2047))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:(((Z [(25,17),(25,13),(25,12),(25,28),(17,11),(13,10),(12,6),(11,35),(10,7),(7,34),(6,30)] 587348160 53435436096 (B 2043) (B 2045)&&Z [(27,23),(27,21),(27,18),(27,28),(23,35),(21,34),(18,30),(11,17),(10,15),(6,12)] 698781696 53435436096 (B 2043) (B 2045))&&(Z [(11,9),(11,6),(9,25),(25,35),(7,19),(19,34),(6,13),(13,33),(11,30),(9,28),(7,22),(6,16)] 62174760960 732871360 (B 2043) (B 2043)&&Z [(24,27),(24,25),(29,35),(27,34),(25,32),(24,31),(16,14),(16,13),(17,23),(16,18),(14,21),(13,19),(6,10),(6,9),(6,8),(0,4),(0,3),(0,2)] 57982283190 732695275 F F))&&((Z [(24,26),(24,25),(29,35),(26,34),(25,33),(24,31),(5,0),(5,2),(2,1),(1,6),(0,8),(8,17),(6,16),(5,15),(2,13),(1,10),(0,9)] 62277267072 654313959 (B 2047) (B 2047)&&Z [(24,26),(24,25),(29,35),(26,34),(25,33),(24,31),(6,8),(8,10),(6,9),(0,2),(2,4),(0,3)] 62277029562 654313959 (B 2047) (B 2047))&&(Z [(11,35),(7,34),(6,32),(11,29),(7,25),(6,24),(11,17),(7,16),(6,14),(1,4),(0,2)] 55834787892 587204835 F F&&Z [(17,29),(16,28),(15,27),(14,26),(13,25)] 67612184510 66572251070 (B 2047) (B 2047))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((Z [(30,14),(30,15),(14,13),(30,16),(17,35),(16,32),(15,33),(14,31),(13,34),(17,29),(16,27),(15,26),(14,25),(13,24),(8,9),(6,10),(2,3),(0,4)] 51254397935 66572251070 (B 2047) (B 2047)&&Z [(24,25),(27,6),(6,9),(25,33),(24,7),(9,32),(7,30),(6,26)] 14176747520 184550080 F F)&&(Z [(33,9),(9,27),(27,34),(27,16),(9,15),(16,30),(15,6),(14,24),(6,32),(9,8),(8,26),(6,10)] 30064887552 14176748352 (B 3839) (B 2031)&&Z [(13,28),(10,12),(7,24)] 50344128 318768320 F F))&&((Z [(7,13),(13,33),(25,32),(7,31),(13,6),(7,24),(13,12),(12,15),(6,8),(8,26),(7,14),(6,9)] 15032443776 117469632 (B 4091) (B 4030)&&Z [(24,27),(24,25),(27,34),(25,32),(24,31),(16,14),(16,13),(16,18),(14,21),(13,19),(6,10),(6,9),(6,8)] 23622411648 187433664 F F)&&(((B 3835)).all (fun a=>((B 3839)).contains a)&&((B 3835)).all (fun a=>((B 4091)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((Z [(10,22),(9,21),(8,20),(6,18)] 31632654336 31625054016 F F&&Z [(7,10),(25,28),(19,22),(10,34),(9,33),(7,31),(6,30)] 29451091968 460064448 F F)&&(Z [(14,15),(31,12),(14,16),(16,32),(15,33),(14,30),(12,34),(8,6),(6,10),(16,27),(15,26),(14,25),(12,24),(10,21),(9,20),(8,19),(6,18)] 16361717760 31138633536 F F&&Z [(24,27),(24,28),(24,25),(28,6),(27,34),(24,9),(25,10),(24,7),(6,32),(6,21),(18,22),(18,19),(10,31),(9,30),(7,26),(6,20)] 25087967232 460064448 F F))&&((Z [(30,31),(16,28),(15,27),(14,26),(12,25),(10,22),(9,21),(8,20),(6,19)] 32723435520 31138633536 F F&&Z [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10)] 32220120960 255591360 F F)&&(Z [(16,28),(15,27),(14,26),(10,22),(9,21),(8,20)] 30541873152 30064887552 F F&&Z [(24,27),(24,25),(27,34),(25,32),(24,31),(18,22),(18,21),(18,20),(6,10),(6,9),(6,8)] 23628088704 187433664 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((Z [(24,6),(6,0),(0,33),(6,25),(25,1),(24,32),(7,26),(1,8),(1,2),(8,31),(0,29),(8,11),(7,5),(6,27),(5,21),(2,20),(1,19),(0,9)] 15270937472 654313959 F F&&Z [(7,6),(6,34),(11,33),(7,31),(11,1),(6,5),(5,0),(11,22),(1,25),(0,29),(7,24),(6,21),(5,19),(1,10),(0,9)] 27924104832 587204835 F F)&&(Z [(30,28),(28,24),(27,32),(26,33),(25,31),(24,34),(20,21),(18,22),(8,9),(6,10)] 16361718720 32723437440 (B 4087) (B 4087)&&Z [(24,27),(28,25),(28,6),(27,34),(25,9),(25,10),(24,7),(7,32),(9,31),(6,30),(10,26),(10,18),(9,21),(7,22),(6,19),(10,16),(9,14),(7,13),(6,12)] 25082032128 460064448 F F))&&((Z [(24,28),(28,34),(27,32),(25,31),(24,30),(16,12),(16,18),(14,21),(13,19),(12,22),(8,9),(6,10)] 24696157632 460064448 F F&&Z [(24,27),(25,18),(27,34),(18,21),(25,19),(24,32),(21,31),(19,28),(18,26),(6,10),(6,9),(6,8)] 23991420288 187433664 F F)&&(Z [(24,27),(24,25),(27,34),(25,32),(24,7),(7,30),(6,28),(9,26),(9,18),(7,21),(6,19),(9,16),(7,14),(6,12)] 22900985856 187433664 F F&&Z [(7,33),(25,32),(1,31),(1,6),(6,24),(7,0),(1,15),(1,11),(0,29),(7,5),(6,14),(5,13),(1,9),(0,8)] 15032443776 587204835 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((Z [(30,12),(26,8),(6,32),(8,14),(6,25),(14,7),(12,31),(12,13),(8,24),(8,9),(7,33),(6,15)] 7633662400 16106189760 F F&&Z [(26,29),(5,1),(1,0),(0,14),(0,11),(5,13),(1,12),(0,8)] 117469632 587204835 F F)&&(Z [(8,33),(6,31),(8,32),(8,27),(10,30),(7,34),(13,12),(12,16),(16,22),(14,21),(13,19),(12,18),(10,25),(8,26),(8,9),(7,24),(6,28)] 29451093696 25082033600 F F&&Z [(16,22),(14,20),(13,19),(12,18)] 25087968704 25082033600 F F))&&((Z [(24,28),(28,34),(27,32),(25,31),(24,30),(20,21),(18,22),(8,9),(6,10)] 24702092736 460064448 F F&&Z [(9,6),(7,25),(25,34),(6,19),(19,33),(9,30),(7,28),(6,22)] 27269529600 187433664 F F)&&(Z [(24,27),(24,25),(24,6),(27,34),(25,32),(24,7),(7,18),(6,30),(6,21),(18,28),(18,19),(9,26),(7,22),(6,20)] 22906404864 187433664 F F&&Z [(26,29),(20,23),(3,1),(1,0),(0,15),(0,11),(5,14),(3,13),(1,12),(0,8)] 255652800 732695275 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((Z [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(8,10),(16,27),(15,26),(14,24),(10,21),(9,20),(8,18)] 14180155392 30064887552 F F&&Z [(24,27),(27,25),(27,6),(25,33),(24,7),(7,32),(6,30),(9,26),(9,18),(7,21),(6,19),(9,15),(7,14),(6,12)] 14176800768 187433664 F F)&&(Z [(30,12),(26,8),(6,32),(8,7),(12,31),(8,13),(6,25),(14,24),(13,20),(12,19),(8,18),(8,9),(7,33),(6,15)] 7635468736 16106189760 F F&&Z [(30,31),(16,28),(15,27),(14,26),(12,25),(10,22),(9,21),(8,20),(6,19)] 32723435520 31138633536 (B 3839) (B 3839)))&&((Z [(28,30),(25,31),(24,34),(6,10)] 20719862976 20719862976 (B 4029) (B 3069)&&Z [(24,6),(6,0),(0,33),(6,25),(25,1),(24,32),(7,26),(1,8),(1,2),(8,31),(0,29),(8,11),(7,5),(6,27),(5,21),(2,20),(1,19),(0,9)] 15270937472 654313959 (B 4093) (B 2047))&&(Z [(21,33),(19,31),(18,30)] 11995710144 187433664 F F&&Z [(7,25),(25,33),(7,24),(25,0),(24,32),(1,31),(1,11),(0,29),(7,5),(6,27),(5,26),(1,9),(0,8)] 15267267456 587204835 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:(((Z [(24,26),(27,25),(26,34),(27,22),(26,16),(25,15),(24,14),(22,18),(20,21),(18,13),(16,30),(15,32),(14,33),(13,31),(8,9),(6,10)] 32220243840 16361718720 (B 4093) (B 4093)&&Z [(13,28),(10,12),(7,24)] 318846144 318846144 (B 4093) (B 4030))&&(Z [(24,34),(24,30),(27,32),(26,33),(25,31),(24,28),(20,21),(18,22),(8,9),(6,10)] 32723437440 16361718720 (B 4093) (B 4093)&&Z [(28,31),(10,30),(7,24)] 3271557312 318768320 F F))&&((Z [(7,25),(25,33),(25,21),(25,20),(7,19),(21,8),(20,26),(19,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,13)] 15036112896 7633633728 (B 4091) (B 4030)&&Z [(24,0),(0,34),(6,32),(24,31),(0,27),(0,9),(6,3),(3,25),(0,7),(0,1),(9,22),(7,20),(6,19),(3,16),(1,14),(0,13)] 23628177408 184550091 F F)&&(((B 3963)).all (fun a=>((B 4091)).contains a)&&Z [(7,8),(7,6),(8,34),(6,33),(7,31),(8,13),(8,14),(8,12),(6,1),(14,22),(13,0),(12,21),(1,25),(0,26),(8,19),(7,24),(6,16),(2,15),(1,10),(0,9)] 27924211328 117469639 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((Z [(25,27),(7,9)] 419432000 318768320 F F&&Z [(32,27),(24,28),(24,31),(28,16),(27,14),(24,13),(16,6),(14,9),(13,10),(10,30),(9,8),(8,33),(6,34),(6,7)] 23622411648 27262977600 (B 3963) (B 3069))&&(((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 3963)).all (fun a=>((B 4091)).contains a)))&&((Z [(21,27),(9,18),(27,6),(6,34),(18,33),(21,30),(18,16),(18,15),(16,22),(15,10),(9,28),(10,19),(9,7),(7,12),(6,25)] 27263080000 460064448 F F&&Z [(9,7),(7,6),(6,27),(27,25),(25,34),(9,33),(7,30),(6,28),(3,16),(1,15),(0,12)] 27263078400 184550091 F F)&&(Z [(9,7),(9,6),(7,27),(27,25),(6,24),(25,34),(24,33),(9,32),(7,28),(6,26)] 30534533120 184550080 F F&&Z [(10,22),(9,21),(8,20),(6,18)] 31632773120 31625172800 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((Z [(24,18),(18,34),(6,32),(24,31),(24,16),(6,14),(14,13),(13,8),(18,4),(16,25),(14,7),(13,19),(8,27),(8,2),(8,9),(7,21),(6,1),(4,28),(2,10),(1,22)] 23622411670 460064448 F F&&Z [(6,18),(24,27),(27,34),(24,9),(18,32),(24,21),(6,30),(21,26),(18,16),(18,14),(16,25),(14,7),(7,19),(7,12),(9,4),(7,2),(6,0),(4,28),(2,10),(0,22)] 22900985877 460064448 F F)&&(Z [(24,6),(6,18),(18,25),(25,34),(25,19),(24,32),(6,31),(7,26),(19,8),(18,4),(8,27),(8,2),(8,9),(7,21),(6,1),(4,28),(2,10),(1,22)] 23991420310 460064448 F F&&(F).all (fun a=>a==63||((B 4094)).contains a)))&&((Z [(8,33),(6,31),(8,32),(8,27),(10,30),(7,34),(8,13),(8,14),(16,1),(1,2),(14,22),(13,0),(12,4),(10,25),(0,26),(8,21),(7,24),(6,28),(4,19),(2,18),(1,15),(0,9)] 29451204288 25082033623 F F&&Z [(7,8),(7,6),(8,34),(6,33),(7,31),(8,13),(8,14),(8,12),(6,1),(14,22),(13,0),(12,21),(1,25),(0,26),(8,19),(7,24),(6,16),(2,15),(1,10),(0,9)] 27924211328 117469639 (B 2043) (B 4094))&&(Z [(7,25),(25,33),(25,21),(25,20),(7,19),(21,8),(20,26),(19,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,13)] 15036112896 7633633728 (B 2043) (B 4030)&&Z [] 32220243840 32220243840 (B 4091) (B 2043))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((Z [(13,31),(7,33),(25,15),(7,9),(15,6),(7,24),(13,12),(12,30),(9,8),(8,26),(7,14),(6,32)] 16106189760 7633662400 (B 4091) (B 4030)&&Z [(7,25),(25,33),(25,31),(25,21),(25,20),(7,18),(21,8),(20,26),(18,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,12)] 13962104832 7633633728 (B 4091) (B 4030))&&(Z [(7,19),(7,25),(19,33),(25,18),(18,31),(7,30),(19,15),(18,13),(15,10),(13,22),(10,28),(10,12),(7,21),(6,27)] 11995755200 460064448 F F&&Z [(10,22),(9,21),(8,20),(6,18)] 31146233856 31138633536 F F))&&((Z [(24,6),(6,33),(6,9),(24,32),(3,25),(3,7),(0,31),(9,29),(0,11),(7,5),(6,26),(5,15),(3,14),(1,13),(0,8)] 15267324800 721423083 F F&&Z [(33,9),(9,34),(9,15),(28,30),(15,6),(9,31),(12,7),(9,13),(15,27),(7,25),(13,22),(12,21),(6,32),(9,8),(8,19),(7,14),(6,10)] 28360312448 16106189760 F F)&&(Z [(30,31),(10,9),(9,8),(8,6),(6,12),(12,22),(10,21),(9,20),(8,19),(6,13)] 32220241920 31138633536 F F&&((B 3831)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((((B 3839)).all (fun a=>a==16515072||((B 3831)).contains a)&&((B 3839)).all (fun a=>a==258048||((B 3835)).contains a))&&(((B 4093)).all (fun a=>a==1090785345||((B 4029)).contains a)&&((B 4093)).all (fun a=>a==17452565520||((B 3069)).contains a)))&&((((B 4091)).all (fun a=>a==2181570690||((B 3963)).contains a)&&(F).all (fun a=>a==16515072||((B 4087)).contains a))&&((F).all (fun a=>a==258048||((B 4091)).contains a)&&(F).all (fun a=>a==4032||((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:((((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&Z [(27,25),(25,28),(7,10),(10,21),(7,19),(6,18),(3,1),(1,4)] 187432971 318768339 (B 4030) (B 4030))&&(Z [(14,20),(13,19),(12,18)] 119275975 117469639 (B 4094) (B 4094)&&Z [(25,27),(7,8),(8,21),(7,20),(6,18),(1,3)] 221511693 117440967 (B 4094) (B 4094)))&&((Z [(25,27),(7,9),(1,3)] 218104653 117440967 (B 4094) (B 4094)&&((B 4030)).all (fun a=>((B 4094)).contains a))&&(((B 4030)).all (fun a=>((B 4094)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((Z [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] 32220120990 255591375 (B 3070) (B 4030)&&Z [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] 32220120990 255591375 (B 4094) (B 4094))&&(Z [(7,8),(8,6),(6,34),(7,33),(8,32),(7,25),(6,26),(8,24),(7,10),(6,9),(2,0),(1,4),(0,3)] 30064772892 117440967 (B 4094) (B 4094)&&Z [(9,34),(7,33),(6,32),(9,27),(7,25),(6,24),(9,16),(7,15),(6,14),(3,1),(1,4),(0,2)] 30064885788 184550091 F F))&&((Z [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(16,27),(15,26),(14,24),(8,9),(6,10),(2,3),(0,4)] 14176748365 30064887580 (B 4094) (B 4094)&&Z [(16,28),(15,27),(14,26)] 30534534940 30064887580 (B 4094) (B 4094))&&(Z [(7,6),(6,34),(8,33),(7,31),(8,25),(6,26),(8,10),(7,24),(6,9),(1,2),(2,4),(1,0),(0,3)] 27917289114 117440967 (B 4094) (B 4094)&&Z [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(8,10),(16,27),(15,26),(14,24),(10,21),(9,20),(8,18),(2,3),(0,4)] 14180155405 30064887580 (B 4094) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((Z [(16,28),(15,27),(14,26),(10,22),(9,21),(8,20)] 30541873180 30064887580 (B 4094) (B 4094)&&Z [(7,6),(6,34),(8,33),(7,31),(13,14),(14,22),(13,21),(12,19),(8,25),(6,26),(8,10),(7,24),(6,9),(1,2),(2,4),(1,0),(0,3)] 27924104858 117469639 (B 4094) (B 4094))&&(((B 4094)).all (fun a=>a==1090785345||((B 4030)).contains a)&&((B 4094)).all (fun a=>a==17452565520||((B 3070)).contains a)))&&((((B 2039)).all (fun a=>((B 2047)).contains a)&&((B 2039)).all (fun a=>((B 2047)).contains a))&&(((B 2039)).all (fun a=>((B 2047)).contains a)&&((B 2043)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:((((B 2046)).all (fun a=>((B 2047)).contains a)&&(((B 2046)).all (fun a=>((B 2047)).contains a)&&((B 2046)).all (fun a=>((B 2047)).contains a)))&&((((B 3070)).all (fun a=>((B 4094)).contains a)&&((B 3582)).all (fun a=>((B 4094)).contains a))&&(((B 3838)).all (fun a=>((B 4094)).contains a)&&((B 3966)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:b3.all (jI 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jO:j7.all (jJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:jS.all (jK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jQ:jT.all (jL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jR:jU.all (jM 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:fS.all (dO 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:fT.all (dP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:fU.all (dQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:fV.all (dR 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:fW.all (dS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:fX.all (dT 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:fY.all (dU 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:fZ.all (dV 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:gA.all (dW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:gB.all (dX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:gC.all (dY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:Pr.all (Ni 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:Ps.all (Nj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:Pt.all (Nk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:gD.all (dZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:gE.all (eA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:gF.all (eB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:gG.all (eC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:gH.all (eD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:gI.all (eE 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:gJ.all (eF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:gK.all (eG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:gL.all (eH 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:gM.all (eI 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:gN.all (eJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:gO.all (eK 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:gP.all (eL 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:gQ.all (eM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:gR.all (eN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:gS.all (eO 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:gT.all (eP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:Xk.all (Uv 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:Xl.all (Uw 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:Xm.all (Ux 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:U4=w2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:(w2.take 5).all (w1 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:(w2.drop 5).all (w1 10)=true:=by decide +kernel
lemma Se:w2.all (w1 10)=true:=m6 w2 (w1 10) 5 Nm Nn
lemma Wf:U4.all (w1 10)=true:=y2 Sc Se
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:Xn.all (Uy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:Xo.all (Uz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:Xp.all (Va 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:Xq.all (Vb 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:Xr.all (Vc 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:Xs.all (Vd 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:Xt.all (Ve 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:Xu.all (Vf 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:Xv.all (Vg 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:Xw.all (Vh 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:Xx.all (Vi 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:Xy.all (Vj 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:Xz.all (Vk 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:Ya.all (Vl 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Yb.all (Vm 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Yc.all (Vn 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:Hw.all (Gy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:Hx.all (Gz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Yd.all (Vo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Ye.all (Vp 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Yf.all (Vq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Yg.all (Vr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:Yh.all (Vs 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Yi.all (Vt 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Yj.all (Vu 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:Hy.all (Ha 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:Hz.all (Hb 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:Ia.all (Hc 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:Ib.all (Hd 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:Ic.all (He 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:K5=v7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:(v7.take 2).all (v6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(v7.drop 2).all (v6 11)=true:=by decide +kernel
lemma Fs:v7.all (v6 11)=true:=m6 v7 (v6 11) 2 Eu Ev
lemma Hs:K5.all (v6 11)=true:=y2 Fe Fs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:Fu.all (Ff 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:I5=j4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:(j4.take 1).all (i3 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:((j4.drop 1).take 1).all (i3 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:((j4.drop 2).take 1).all (i3 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:(j4.drop 3).all (fun s=>!g8 7957492800 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cs:(x7.take 13).all (i3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ct:(x7.drop 13).all (i3 10)=true:=by decide +kernel
lemma Dk:x7.all (i3 10)=true:=m6 x7 (i3 10) 13 Cs Ct
lemma Dy:(j4.drop 3).all (i3 11)=true:=x1 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 8 (j4.drop 3) Ds Dk
lemma Ew:j4.all (i3 11)=true:=m6 j4 (i3 11) 1 Dv (i2 j4 (i3 11) 1 1 Dw (i2 j4 (i3 11) 2 1 Dx Dy))
lemma Fp:I5.all (i3 11)=true:=y2 Er Ew
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fq:Fv.all (Fg 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:I6=d4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:(d4.take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:((d4.drop 1).take 1).all (fun s=>!g8 7957492800 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cu:(x8.take 17).all (d2 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:(x8.drop 17).all (d2 10)=true:=by decide +kernel
lemma Dl:x8.all (d2 10)=true:=m6 x8 (d2 10) 17 Cu Cv
lemma Ea:((d4.drop 1).take 1).all (d2 11)=true:=x1 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 8 ((d4.drop 1).take 1) Dt Dl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:((d4.drop 2).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((d4.drop 3).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((d4.drop 5).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((d4.drop 6).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:((d4.drop 7).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:((d4.drop 8).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:((d4.drop 9).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:((d4.drop 11).take 1).all (fun s=>!g8 7957492800 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cw:(x9.take 22).all (d2 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cx:(x9.drop 22).all (d2 10)=true:=by decide +kernel
lemma Dm:x9.all (d2 10)=true:=m6 x9 (d2 10) 22 Cw Cx
lemma Ei:((d4.drop 11).take 1).all (d2 11)=true:=x1 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 8 ((d4.drop 11).take 1) Du Dm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dg:((d4.drop 12).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:((d4.drop 13).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Df:(d4.drop 14).all (fun s=>!g8 7957492800 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cm:(x5.take 26).all (d2 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cn:(x5.drop 26).all (d2 10)=true:=by decide +kernel
lemma Dc:x5.all (d2 10)=true:=m6 x5 (d2 10) 26 Cm Cn
lemma Di:(d4.drop 14).all (d2 11)=true:=x1 33814345664 7957492800 25856852864 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 8 (d4.drop 14) Df Dc
lemma Ex:d4.all (d2 11)=true:=m6 d4 (d2 11) 1 Dz (i2 d4 (d2 11) 1 1 Ea (i2 d4 (d2 11) 2 1 Eb (i2 d4 (d2 11) 3 2 Ec (i2 d4 (d2 11) 5 1 Ed (i2 d4 (d2 11) 6 1 Ee (i2 d4 (d2 11) 7 1 Ef (i2 d4 (d2 11) 8 1 Eg (i2 d4 (d2 11) 9 2 Eh (i2 d4 (d2 11) 11 1 Ei (i2 d4 (d2 11) 12 1 Dg (i2 d4 (d2 11) 13 1 Dh Di)))))))))))
lemma Fr:I6.all (d2 11)=true:=y2 Es Ex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Yk.all (Vv 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Yl.all (Vw 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Ym.all (Vx 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Yn.all (Vy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Yo.all (Vz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Yp.all (Wa 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Yq.all (Wb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Id.all (Hf 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:Ie.all (Hg 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:If.all (Hh 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:(let inpw:=Iy;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:(let inpw:=Iz;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:(let inpw:=Ja;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320676 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9320676 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:(let inpw:=Jb;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9591076 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9591076 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:(let inpw:=Jc;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:(let inpw:=Jd;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320676 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9320676 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:(let inpw:=Je;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:(let inpw:=Jf;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:(let inpw:=Jg;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(let inpw:=Jh;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(let inpw:=Ji;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(let inpw:=Jj;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:(let inpw:=Jk;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(let inpw:=Jl;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:(let inpw:=Jm;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:(let inpw:=Jn;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:(let inpw:=Jo;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:(let inpw:=Jp;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:(let inpw:=Jq;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:(let inpw:=Jr;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:(let inpw:=Js;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:(let inpw:=Jt;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:(let inpw:=Ju;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:(let inpw:=Jv;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:(let inpw:=Jw;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:(let inpw:=Jx;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Jy;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Jz;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Ka;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Kb;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Kc;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Kd;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Ke;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Kf;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Kg;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Kh;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Ki;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Kj;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Kk;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Kl;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Km;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Kn;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Ko;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Kp;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Kq;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Kr;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Ks;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Kt;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Ku;if U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 318768320 F 3:=a8 jD Y jN
lemma s1:H 18538824768 F 3:=a1 (M':=318768320) (A':=F) [(24,6),(6,25),(25,34),(24,7),(6,28),(7,30),(6,10)] (a6 (c8 n7)) s0
lemma e6:H 53435436096 (B 2045) 5:=a8 jE (G (a3 2045 (a2 s1)) Y) jO
lemma D7:H 55616474304 (B 2045) 8:=a8 jF (G e6 Y) jP
lemma jV:H 55616474304 (B 2015) 8:=a1 (M':=55616474304) (A':=(B 2045)) [(11,35),(6,31),(10,30),(7,34),(11,29),(10,25),(7,24),(6,28)] (a7 (c8 n7)) D7
lemma jW:H 55616474304 (B 2031) 8:=a1 (M':=55616474304) (A':=(B 2045)) [(30,31),(11,29),(10,28),(7,24),(6,25)] (a6 (c4 n7)) D7
lemma As:H 20719861760 F 3:=a1 (M':=318768320) (A':=F) [(24,28),(28,25),(28,6),(25,10),(24,7),(10,34),(7,31),(6,30)] (a7 (c4 n7)) s0
lemma At:H 20719862976 F 5:=a8 jG (G As Y) jQ
lemma D8:H 50331843 F 3:=a1 (M':=318768320) (A':=F) [(7,24),(1,28),(0,10)] (a6 (c5 n7)) s0
lemma f4:H 587204835 F 4:=a8 jH (G D8 Y) jR
lemma Z1:H 53435436096 F 4:=a1 (M':=587204835) (A':=F) [(11,6),(6,25),(25,35),(11,5),(6,1),(7,34),(6,0),(5,30),(1,28),(0,10)] (a7 (c5 n7)) f4
lemma Z2:H 38168168640 F 4:=a1 (M':=587204835) (A':=F) [(5,35),(1,31),(0,30)] (a6 (b9 n7)) f4
lemma Z3:H 54525955200 F 4:=a1 (M':=587204835) (A':=F) [(11,7),(11,6),(11,5),(7,35),(11,29),(0,25),(7,24),(6,34),(5,31),(1,28),(0,10)] (a7 (b9 n7)) f4
lemma gU:H 55616474304 F 6:=a8 cM (G At (G Z1 (G Z2 (G Z3 Y)))) eQ
lemma gV:H 53435433009 F 4:=a1 (M':=587204835) (A':=F) [(11,7),(7,6),(6,25),(25,35),(11,34),(7,30),(6,28),(1,4)] (a6 (c8 n8)) f4
lemma gW:H 53687094450 F 4:=a1 (M':=587204835) (A':=F) [(7,6),(11,35),(6,34),(7,31),(11,29),(6,25),(7,24),(6,10),(1,0),(0,4)] (a7 (c8 n8)) f4
lemma z3:H 55616474355 (B 2047) 8:=a8 cN (G (a3 2047 (a2 gU)) (G (a3 2047 (a2 Z2)) (G (a3 2047 (a2 gV)) (G (a3 2047 (a2 f4)) (G (a3 2047 (a2 gW)) (G (a3 2047 (a2 Z1)) (G (a3 2047 (a2 Z3)) Y))))))) eR
lemma Z4:H 55629843648 (B 2047) 8:=a1 (M':=55616474355) (A':=(B 2047)) [(5,23),(4,22),(1,19),(0,18)] (a6 (c4 n8)) z3
lemma gX:H 150995529 F 3:=a1 (M':=318768320) (A':=F) [(27,25),(25,9),(9,7),(7,3),(9,24),(7,0),(3,28),(0,10)] (a7 (c4 n8)) s0
lemma gY:H 687868521 (B 1535) 6:=a8 cO (G (a3 1535 (a2 gX)) Y) eS
lemma Z5:H 53687299200 (B 2043) 5:=a1 (M':=53435436096) (A':=(B 2045)) [(30,31),(17,11),(16,10),(13,6),(11,29),(10,28),(6,24),(6,7)] (a6 (c5 n8)) e6
lemma gZ:H 57982283136 (B 2043) 7:=a8 cP (G Z5 Y) eT
lemma hB:H 732695232 (B 2039) 7:=a1 (M':=57982283136) (A':=(B 2043)) [(27,25),(25,24),(29,35),(27,32),(25,31),(24,34),(14,13),(13,16),(17,23),(16,21),(14,19),(13,18),(9,8),(8,6),(6,10)] (a7 (c5 n8)) gZ
lemma u0:H 654313959 (B 2047) 6:=a8 cQ (G (a3 2047 (a2 f4)) Y) eU
lemma hC:H 754977645 (B 2047) 6:=a1 (M':=654313959) (A':=(B 2047)) [(25,27),(7,9),(1,3)] (a6 (b9 n8)) u0
lemma w6:H 184550080 F 3:=a8 cR Y eV
lemma j6:H 187433664 F 5:=a8 cS (G w6 Y) eW
lemma w7:H 184550091 F 4:=a8 cT (G w6 Y) eX
lemma hE:H 425985600 F 4:=a1 (M':=184550091) (A':=F) [(0,6),(6,28),(3,9),(0,27),(0,1),(9,7),(7,22),(6,25),(3,21),(1,18),(0,10)] (a7 (b9 n8)) w7
lemma h5:H 460064448 F 6:=a8 cU (G j6 (G hE Y)) eY
lemma Z6:H 187433675 F 6:=a1 (M':=460064448) (A':=F) [(18,25),(3,0),(7,21),(6,27),(3,10),(1,22),(0,28)] (a6 (c8 n9)) h5
lemma hG:H 119275968 F 4:=a1 (M':=587204835) (A':=F) [(26,29),(5,1),(1,0),(0,20),(0,11),(5,19),(1,18),(0,8)] (a7 (c8 n9)) f4
lemma u3:H 255591360 F 6:=a8 cV (G j6 (G hG Y)) eZ
lemma Z7:H 732695232 F 6:=a1 (M':=255591360) (A':=F) [(26,29),(20,23),(8,11)] (a6 (c4 n9)) u3
lemma Z8:H 698613801 F 4:=a1 (M':=587204835) (A':=F) [(25,27),(11,23),(7,21),(6,18),(1,3)] (a7 (c4 n9)) f4
lemma w8:H 732695275 F 7:=a8 cW (G Z6 (G Z7 (G Z8 (G f4 Y)))) fA
lemma hH:H 766771245 (B 2047) 6:=a1 (M':=654313959) (A':=(B 2047)) [(25,27),(7,8),(11,23),(8,21),(7,20),(6,18),(1,3)] (a6 (c5 n9)) u0
lemma hI:H 687868521 F 4:=a1 (M':=587204835) (A':=F) [(25,27),(7,9),(1,3)] (a7 (c5 n9)) f4
lemma Rt:V 800852975 (B 1535) 9 []:=f5 Rz (G gY Y) Pn
lemma Ru:V 800852975 (B 2039) 9 [8726282760]:=f5 Sa (G hB Y) Po
lemma Rv:V 800852975 (B 2047) 9 [16515072,8726282760]:=f5 Sb (G u0 (G hC (G (a3 2047 (a2 w8)) (G (a3 2047 (a2 Z7)) (G hH (G (a3 2047 (a2 hI)) (G (a3 2047 (a2 Z8)) Y))))))) Pp
lemma Rw:V 800852975 (B 2047) 9 [8726282760]:=g3 16515072 (a6 (b9 n9)) Ru Rv
lemma Rx:V 800852975 (B 2047) 9 []:=g3 8726282760 (a7 (b9 n9)) Rt Rw
lemma z4:H 800852975 (B 2047) 9:=q4 Rx
lemma D0:H 66588250046 (B 2047) 9:=a1 (M':=800852975) (A':=(B 2047)) [(24,27),(24,25),(29,35),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] (a6 (c8 o1)) z4
lemma Z9:H 30064885760 F 3:=a1 (M':=184550080) (A':=F) [(9,34),(7,33),(6,32),(9,27),(7,25),(6,24),(9,16),(7,15),(6,14)] (a7 (c8 o1)) w6
lemma p6:H 30064887552 F 5:=a8 cX (G Z9 Y) fB
lemma Aa:H 30534534912 F 5:=a1 (M':=30064887552) (A':=F) [(16,28),(15,27),(14,26)] (a6 (c4 o1)) p6
lemma z5:H 14176748352 F 5:=a1 (M':=30064887552) (A':=F) [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(16,27),(15,26),(14,24),(8,9),(6,10)] (a7 (c4 o1)) p6
lemma hJ:H 27262977600 F 5:=a1 (M':=187433664) (A':=F) [(7,6),(6,25),(25,34),(9,33),(7,30),(6,28),(7,19),(9,21),(7,10),(6,18)] (a6 (c5 o1)) j6
lemma Ab:H 22900901184 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(24,25),(27,34),(25,32),(24,7),(7,30),(6,28),(9,26),(9,18),(9,10),(7,21),(7,8),(6,19)] (a7 (c5 o1)) j6
lemma u4:H 31625054016 F 7:=a8 cY (G Aa (G z5 (G hJ (G Ab Y)))) fC
lemma Ac:H 22900901205 F 6:=a1 (M':=460064448) (A':=F) [(24,6),(6,18),(18,27),(27,34),(24,9),(9,32),(24,21),(6,30),(21,26),(6,8),(18,4),(9,25),(9,2),(8,7),(7,0),(6,19),(4,28),(2,10),(0,22)] (a6 (b9 o1)) h5
lemma k7:H 31138633536 F 6:=a8 cZ (G p6 Y) fD
lemma hO:H 14176748365 F 6:=a1 (M':=31138633536) (A':=F) [(27,34),(27,10),(10,16),(27,32),(16,8),(10,14),(16,26),(10,24),(14,3),(10,2),(10,0),(8,33),(8,9),(2,15),(3,30),(2,6),(0,12)] (a7 (b9 o1)) k7
lemma hQ:H 30534534940 F 6:=a1 (M':=31138633536) (A':=F) [(14,28),(28,16),(16,10),(10,34),(16,27),(10,26),(14,4),(4,3),(10,15),(8,33),(3,2),(4,12),(3,6),(2,30)] (a6 (c8 o4)) k7
lemma hU:H 27262977625 F 6:=a1 (M':=460064448) (A':=F) [(21,27),(9,18),(27,6),(6,34),(18,33),(21,30),(18,4),(18,3),(3,19),(9,7),(7,0),(6,25),(4,22),(3,10),(0,28)] (a7 (c8 o4)) h5
lemma hV:H 31625054045 F 8:=a8 dA (G u4 (G Ac (G hO (G hQ (G hU Y))))) fE
lemma hW:H 62159588985 F 7:=a1 (M':=732695275) (A':=F) [(11,7),(7,6),(6,25),(25,35),(11,34),(9,33),(7,30),(6,28),(11,23),(7,19),(9,21),(7,10),(6,18),(1,4)] (a6 (c4 o4)) w8
lemma hX:H 57797512565 F 7:=a1 (M':=732695275) (A':=F) [(29,27),(24,25),(29,11),(27,35),(25,34),(24,7),(11,32),(7,30),(6,28),(9,26),(11,23),(9,18),(9,10),(7,21),(7,8),(6,19),(0,4),(0,3),(0,2),(0,1)] (a7 (c4 o4)) w8
lemma hY:H 30064887580 F 6:=a1 (M':=31138633536) (A':=F) [(14,34),(4,3),(10,15),(8,33),(3,2),(4,12),(3,6),(2,30)] (a6 (c5 o4)) k7
lemma Ad:H 47244820524 F 4:=a1 (M':=587204835) (A':=F) [(11,35),(7,33),(6,32),(11,29),(7,25),(6,24),(11,17),(7,15),(6,14),(1,3),(0,2)] (a7 (c5 o4)) f4
lemma hZ:H 64424759040 F 5:=a8 dB (G p6 Y) fF
lemma iA:H 55834578228 F 4:=a1 (M':=587204835) (A':=F) [(11,35),(7,34),(6,32),(11,29),(7,25),(6,24),(7,10),(6,8),(1,4),(0,2)] (a6 (b9 o4)) f4
lemma D1:H 64424759100 F 7:=a8 dC (G hY (G Ad (G hZ (G iA Y)))) fG
lemma iB:H 65431146300 F 7:=a1 (M':=64424759100) (A':=F) [(17,29),(16,28),(15,27),(14,26)] (a7 (b9 o4)) D1
lemma iC:H 49073359725 F 7:=a1 (M':=64424759100) (A':=F) [(30,14),(30,15),(30,16),(17,35),(16,32),(15,33),(14,34),(17,29),(16,27),(15,26),(14,24),(8,9),(6,10),(2,3),(0,4)] (a6 (c8 o5)) D1
lemma D2:H 654313959 F 5:=a8 dD (G f4 Y) fH
lemma iD:H 64424513340 F 5:=a1 (M':=654313959) (A':=F) [(24,26),(24,25),(29,35),(26,34),(25,33),(24,32),(6,8),(8,7),(7,10),(6,9),(0,2),(2,1),(1,4),(0,3)] (a7 (c8 o5)) D2
lemma D3:H 721423083 F 5:=a8 dE (G w7 (G f4 Y)) fI
lemma iE:H 57797509173 F 5:=a1 (M':=721423083) (A':=F) [(29,27),(24,25),(29,11),(24,6),(27,35),(6,9),(25,34),(24,7),(11,32),(9,30),(7,28),(6,26),(0,4),(0,3),(0,2),(0,1)] (a6 (c4 o5)) D3
lemma iF:H 754977645 F 5:=a1 (M':=654313959) (A':=F) [(25,27),(7,9),(1,3)] (a7 (c4 o5)) D2
lemma iG:H 62159588928 F 6:=a1 (M':=255591360) (A':=F) [(8,7),(8,6),(7,26),(6,25),(26,35),(25,34),(9,33),(8,30),(7,29),(6,28),(8,20),(7,19),(9,21),(8,11),(7,10),(6,18)] (a6 (c5 o5)) u3
lemma iH:H 62159585337 F 5:=a1 (M':=721423083) (A':=F) [(11,9),(9,7),(7,6),(6,27),(27,25),(25,35),(11,34),(9,33),(7,30),(6,28),(3,1),(1,4)] (a7 (c5 o5)) D3
lemma Ae:H 66521665405 F 9:=a8 dF (G hV (G hW (G hX (G iB (G iC (G iD (G iE (G iF (G iG (G iH Y)))))))))) fJ
lemma D4:H 66537652285 F 9:=a1 (M':=66521665405) (A':=F) [(11,23),(10,22),(9,21),(8,20),(6,18)] (a6 (b9 o5)) Ae
lemma iI:H 55616683200 (B 2047) 8:=a1 (M':=55616474355) (A':=(B 2047)) [(5,17),(4,16),(1,13),(0,12)] (a7 (b9 o5)) z3
lemma iJ:H 587348160 (B 2043) 5:=a1 (M':=53435436096) (A':=(B 2045)) [(25,17),(25,13),(25,12),(25,28),(17,11),(13,10),(12,6),(11,35),(10,7),(7,34),(6,30)] (a6 (c8 o6)) e6
lemma iK:H 698781696 (B 2043) 5:=a1 (M':=53435436096) (A':=(B 2045)) [(27,23),(27,21),(27,18),(27,28),(23,35),(21,34),(18,30),(11,17),(10,15),(6,12)] (a7 (c8 o6)) e6
lemma Af:H 732871360 (B 2043) 8:=a8 dG (G iJ (G iK Y)) fK
lemma iL:H 62277267072 (B 2043) 7:=a8 dH (G Z5 Y) fL
lemma iM:H 62174760960 (B 2043) 8:=a1 (M':=732871360) (A':=(B 2043)) [(11,9),(11,6),(9,25),(25,35),(7,19),(19,34),(6,13),(13,33),(11,30),(9,28),(7,22),(6,16)] (a6 (c4 o6)) Af
lemma iN:H 57982283190 F 7:=a1 (M':=732695275) (A':=F) [(24,27),(24,25),(29,35),(27,34),(25,32),(24,31),(16,14),(16,13),(17,23),(16,18),(14,21),(13,19),(6,10),(6,9),(6,8),(0,4),(0,3),(0,2)] (a7 (c4 o6)) w8
lemma iO:H 62277267072 (B 2047) 6:=a1 (M':=654313959) (A':=(B 2047)) [(24,26),(24,25),(29,35),(26,34),(25,33),(24,31),(5,0),(5,2),(2,1),(1,6),(0,8),(8,17),(6,16),(5,15),(2,13),(1,10),(0,9)] (a6 (c5 o6)) u0
lemma iP:H 62277029562 (B 2047) 6:=a1 (M':=654313959) (A':=(B 2047)) [(24,26),(24,25),(29,35),(26,34),(25,33),(24,31),(6,8),(8,10),(6,9),(0,2),(2,4),(0,3)] (a7 (c5 o6)) u0
lemma iQ:H 55834787892 F 4:=a1 (M':=587204835) (A':=F) [(11,35),(7,34),(6,32),(11,29),(7,25),(6,24),(11,17),(7,16),(6,14),(1,4),(0,2)] (a6 (b9 o6)) f4
lemma Ag:H 66572251070 (B 2047) 9:=a8 dI (G (a3 2047 (a2 iN)) (G (a3 2047 (a2 D1)) (G iO (G (a3 2047 (a2 Ad)) (G iP (G (a3 2047 (a2 iQ)) Y)))))) fM
lemma iR:H 67612184510 (B 2047) 9:=a1 (M':=66572251070) (A':=(B 2047)) [(17,29),(16,28),(15,27),(14,26),(13,25)] (a7 (b9 o6)) Ag
lemma iS:H 51254397935 (B 2047) 9:=a1 (M':=66572251070) (A':=(B 2047)) [(30,14),(30,15),(14,13),(30,16),(17,35),(16,32),(15,33),(14,31),(13,34),(17,29),(16,27),(15,26),(14,25),(13,24),(8,9),(6,10),(2,3),(0,4)] (a6 (c8 o8)) Ag
lemma iT:H 68719218687 (B 2047) 12:=a8 dJ (G (a3 2047 (a2 D4)) (G D0 (G z4 (G (a3 2047 (a2 Ae)) (G iR (G iS (G z3 (G Z4 Y)))))))) fN
lemma iU:H 14176747520 F 3:=a1 (M':=184550080) (A':=F) [(24,25),(27,6),(6,9),(25,33),(24,7),(9,32),(7,30),(6,26)] (a7 (c8 o8)) w6
lemma iV:H 14176748352 (B 2031) 6:=a8 dK (G (a3 2031 (a2 iU)) Y) fO
lemma D5:H 30064887552 (B 3839) 6:=a1 (M':=14176748352) (A':=(B 2031)) [(33,9),(9,27),(27,34),(27,16),(9,15),(16,30),(15,6),(14,24),(6,32),(9,8),(8,26),(6,10)] (a6 (c4 o8)) iV
lemma iW:H 50344128 F 3:=a1 (M':=318768320) (A':=F) [(13,28),(10,12),(7,24)] (a7 (c4 o8)) s0
lemma Ah:H 117469632 (B 4030) 5:=a8 dL (G (a3 4030 (a2 iW)) Y) fP
lemma Ai:H 15032443776 (B 4091) 5:=a1 (M':=117469632) (A':=(B 4030)) [(7,13),(13,33),(25,32),(7,31),(13,6),(7,24),(13,12),(12,15),(6,8),(8,26),(7,14),(6,9)] (a6 (c5 o8)) Ah
lemma z6:H 23622411648 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(24,25),(27,34),(25,32),(24,31),(16,14),(16,13),(16,18),(14,21),(13,19),(6,10),(6,9),(6,8)] (a7 (c5 o8)) j6
lemma iX:H 32212379520 (B 3835) 8:=a8 dM (G (e8 (a6 (b9 o8)) D5) (G (e8 (a7 (b9 o8)) Ai) (G (a3 3835 (a2 z6)) Y))) fQ
lemma z7:H 31632654336 F 7:=a1 (M':=31625054016) (A':=F) [(10,22),(9,21),(8,20),(6,18)] (a6 (c8 p0)) u4
lemma Aj:H 29451091968 F 6:=a1 (M':=460064448) (A':=F) [(7,10),(25,28),(19,22),(10,34),(9,33),(7,31),(6,30)] (a7 (c8 p0)) h5
lemma D6:H 16361717760 F 6:=a1 (M':=31138633536) (A':=F) [(14,15),(31,12),(14,16),(16,32),(15,33),(14,30),(12,34),(8,6),(6,10),(16,27),(15,26),(14,25),(12,24),(10,21),(9,20),(8,19),(6,18)] (a6 (c4 p0)) k7
lemma Ak:H 25087967232 F 6:=a1 (M':=460064448) (A':=F) [(24,27),(24,28),(24,25),(28,6),(27,34),(24,9),(25,10),(24,7),(6,32),(6,21),(18,22),(18,19),(10,31),(9,30),(7,26),(6,20)] (a7 (c4 p0)) h5
lemma Al:H 32723435520 F 6:=a1 (M':=31138633536) (A':=F) [(30,31),(16,28),(15,27),(14,26),(12,25),(10,22),(9,21),(8,20),(6,19)] (a6 (c5 p0)) k7
lemma Am:H 33814216704 F 8:=a8 dN (G z7 (G Aj (G D6 (G Ak (G Al Y))))) fR
lemma An:H 32220120960 F 6:=a1 (M':=255591360) (A':=F) [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10)] (a7 (c5 p0)) u3
lemma U5:H 30541873152 F 5:=a1 (M':=30064887552) (A':=F) [(16,28),(15,27),(14,26),(10,22),(9,21),(8,20)] (a6 (b9 p0)) p6
lemma U6:H 23628088704 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(24,25),(27,34),(25,32),(24,31),(18,22),(18,21),(18,20),(6,10),(6,9),(6,8)] (a7 (b9 p0)) j6
lemma Yr:H 15270937472 F 5:=a1 (M':=654313959) (A':=F) [(24,6),(6,0),(0,33),(6,25),(25,1),(24,32),(7,26),(1,8),(1,2),(8,31),(0,29),(8,11),(7,5),(6,27),(5,21),(2,20),(1,19),(0,9)] (a6 (c8 p3)) D2
lemma Ys:H 27924104832 F 4:=a1 (M':=587204835) (A':=F) [(7,6),(6,34),(11,33),(7,31),(11,1),(6,5),(5,0),(11,22),(1,25),(0,29),(7,24),(6,21),(5,19),(1,10),(0,9)] (a7 (c8 p3)) f4
lemma U7:H 32723437440 (B 4087) 8:=a8 Tn (G (a3 4087 (a2 Al)) (G (a3 4087 (a2 An)) (G (a3 4087 (a2 U5)) (G (a3 4087 (a2 U6)) (G (a3 4087 (a2 Yr)) (G (a3 4087 (a2 Ys)) Y)))))) Wc
lemma Yt:H 16361718720 (B 4087) 8:=a1 (M':=32723437440) (A':=(B 4087)) [(30,28),(28,24),(27,32),(26,33),(25,31),(24,34),(20,21),(18,22),(8,9),(6,10)] (a6 (c4 p3)) U7
lemma Yu:H 25082032128 F 6:=a1 (M':=460064448) (A':=F) [(24,27),(28,25),(28,6),(27,34),(25,9),(25,10),(24,7),(7,32),(9,31),(6,30),(10,26),(10,18),(9,21),(7,22),(6,19),(10,16),(9,14),(7,13),(6,12)] (a7 (c4 p3)) h5
lemma U8:H 24696157632 F 6:=a1 (M':=460064448) (A':=F) [(24,28),(28,34),(27,32),(25,31),(24,30),(16,12),(16,18),(14,21),(13,19),(12,22),(8,9),(6,10)] (a6 (c5 p3)) h5
lemma U9:H 23991420288 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(25,18),(27,34),(18,21),(25,19),(24,32),(21,31),(19,28),(18,26),(6,10),(6,9),(6,8)] (a7 (c5 p3)) j6
lemma C2:H 22900985856 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(24,25),(27,34),(25,32),(24,7),(7,30),(6,28),(9,26),(9,18),(7,21),(6,19),(9,16),(7,14),(6,12)] (a6 (b9 p3)) j6
lemma Yv:H 15032443776 F 4:=a1 (M':=587204835) (A':=F) [(7,33),(25,32),(1,31),(1,6),(6,24),(7,0),(1,15),(1,11),(0,29),(7,5),(6,14),(5,13),(1,9),(0,8)] (a7 (b9 p3)) f4
lemma C3:H 16106189760 F 5:=a8 To (G Yv Y) Wd
lemma V0:H 7633662400 F 5:=a1 (M':=16106189760) (A':=F) [(30,12),(26,8),(6,32),(8,14),(6,25),(14,7),(12,31),(12,13),(8,24),(8,9),(7,33),(6,15)] (a6 (c8 m7)) C3
lemma Yw:H 117469632 F 4:=a1 (M':=587204835) (A':=F) [(26,29),(5,1),(1,0),(0,14),(0,11),(5,13),(1,12),(0,8)] (a7 (c8 m7)) f4
lemma q3:H 25082033600 F 8:=a8 Tp (G Yu (G U8 (G U9 (G At (G C2 (G V0 (G Yw (G Ab (G z6 Y))))))))) We
lemma C4:H 29451093696 F 8:=a1 (M':=25082033600) (A':=F) [(8,33),(6,31),(8,32),(8,27),(10,30),(7,34),(13,12),(12,16),(16,22),(14,21),(13,19),(12,18),(10,25),(8,26),(8,9),(7,24),(6,28)] (a6 (c4 m7)) q3
lemma V1:H 25087968704 F 8:=a1 (M':=25082033600) (A':=F) [(16,22),(14,20),(13,19),(12,18)] (a7 (c4 m7)) q3
lemma Yx:H 24702092736 F 6:=a1 (M':=460064448) (A':=F) [(24,28),(28,34),(27,32),(25,31),(24,30),(20,21),(18,22),(8,9),(6,10)] (a6 (c5 m7)) h5
lemma Yy:H 27269529600 F 5:=a1 (M':=187433664) (A':=F) [(9,6),(7,25),(25,34),(6,19),(19,33),(9,30),(7,28),(6,22)] (a7 (c5 m7)) j6
lemma Yz:H 22906404864 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(24,25),(24,6),(27,34),(25,32),(24,7),(7,18),(6,30),(6,21),(18,28),(18,19),(9,26),(7,22),(6,20)] (a6 (b9 m7)) j6
lemma V2:H 33814218688 (B 4087) 10:=a8 Tq (G (a3 4087 (a2 Am)) (G Yt (G U7 (G (a3 4087 (a2 C4)) (G (a3 4087 (a2 V1)) (G (a3 4087 (a2 z7)) (G (a3 4087 (a2 Yx)) (G (a3 4087 (a2 D6)) (G (a3 4087 (a2 h5)) (G (a3 4087 (a2 Aj)) (G (a3 4087 (a2 Ak)) (G (a3 4087 (a2 An)) (G (a3 4087 (a2 u3)) (G (a3 4087 (a2 U5)) (G (a3 4087 (a2 Yy)) (G (a3 4087 (a2 Yz)) Y)))))))))))))))) Wf
lemma V3:H 255652800 F 7:=a1 (M':=732695275) (A':=F) [(26,29),(20,23),(3,1),(1,0),(0,15),(0,11),(5,14),(3,13),(1,12),(0,8)] (a7 (b9 m7)) w8
lemma Za:H 14180155392 F 5:=a1 (M':=30064887552) (A':=F) [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(8,10),(16,27),(15,26),(14,24),(10,21),(9,20),(8,18)] (a6 (c8 m8)) p6
lemma y7:H 14176800768 F 5:=a1 (M':=187433664) (A':=F) [(24,27),(27,25),(27,6),(25,33),(24,7),(7,32),(6,30),(9,26),(9,18),(7,21),(6,19),(9,15),(7,14),(6,12)] (a7 (c8 m8)) j6
lemma Zb:H 7635468736 F 5:=a1 (M':=16106189760) (A':=F) [(30,12),(26,8),(6,32),(8,7),(12,31),(8,13),(6,25),(14,24),(13,20),(12,19),(8,18),(8,9),(7,33),(6,15)] (a6 (c4 m8)) C3
lemma Zc:H 16361780160 (B 3839) 9:=a8 Tr (G (a3 3839 (a2 V3)) (G (a3 3839 (a2 V0)) (G (a3 3839 (a2 Za)) (G (a3 3839 (a2 y7)) (G (a3 3839 (a2 z5)) (G (a3 3839 (a2 Zb)) Y)))))) Wg
lemma Zd:H 528349120 (B 3839) 8:=a8 Ts (G (a3 3839 (a2 V3)) Y) Wh
lemma Ze:H 32212379520 (B 3839) 7:=a8 Tt (G D5 Y) Wi
lemma Zf:H 31138633536 (B 3839) 7:=a8 Tu (G D5 Y) Wj
lemma Zg:H 32723435520 (B 3839) 7:=a1 (M':=31138633536) (A':=(B 3839)) [(30,31),(16,28),(15,27),(14,26),(12,25),(10,22),(9,21),(8,20),(6,19)] (a7 (c4 m8)) Zf
lemma V4:H 20719862976 (B 3069) 7:=a8 Tv (G (a3 3069 (a2 As)) Y) Wk
lemma Zh:H 20719862976 (B 4029) 7:=a1 (M':=20719862976) (A':=(B 3069)) [(28,30),(25,31),(24,34),(6,10)] (a6 (c5 m8)) V4
lemma Zi:H 15270937472 (B 4093) 6:=a1 (M':=654313959) (A':=(B 2047)) [(24,6),(6,0),(0,33),(6,25),(25,1),(24,32),(7,26),(1,8),(1,2),(8,31),(0,29),(8,11),(7,5),(6,27),(5,21),(2,20),(1,19),(0,9)] (a7 (c5 m8)) u0
lemma Zj:H 11995710144 F 5:=a1 (M':=187433664) (A':=F) [(21,33),(19,31),(18,30)] (a6 (b9 m8)) j6
lemma Zk:H 15267267456 F 4:=a1 (M':=587204835) (A':=F) [(7,25),(25,33),(7,24),(25,0),(24,32),(1,31),(1,11),(0,29),(7,5),(6,27),(5,26),(1,9),(0,8)] (a7 (b9 m8)) f4
lemma C5:H 16361718720 (B 4093) 8:=a8 Tw (G Zi (G (a3 4093 (a2 u3)) (G (a3 4093 (a2 z5)) (G (a3 4093 (a2 Zj)) (G (a3 4093 (a2 Zk)) Y))))) Wl
lemma Zl:H 32220243840 (B 4093) 8:=a1 (M':=16361718720) (A':=(B 4093)) [(24,26),(27,25),(26,34),(27,22),(26,16),(25,15),(24,14),(22,18),(20,21),(18,13),(16,30),(15,32),(14,33),(13,31),(8,9),(6,10)] (a6 (c8 l5)) C5
lemma Zm:H 318846144 (B 4030) 5:=a8 Tx (G (a3 4030 (a2 s0)) Y) Wm
lemma Zn:H 318846144 (B 4093) 5:=a1 (M':=318846144) (A':=(B 4030)) [(13,28),(10,12),(7,24)] (a7 (c8 l5)) Zm
lemma Zo:H 528349120 (B 4093) 8:=a8 Ty (G (a3 4093 (a2 u3)) (G Zn Y)) Wn
lemma Zp:H 32723437440 (B 4093) 8:=a1 (M':=16361718720) (A':=(B 4093)) [(24,34),(24,30),(27,32),(26,33),(25,31),(24,28),(20,21),(18,22),(8,9),(6,10)] (a6 (c4 l5)) C5
lemma Zq:H 3271557312 F 3:=a1 (M':=318768320) (A':=F) [(28,31),(10,30),(7,24)] (a7 (c4 l5)) s0
lemma y8:H 7633633728 (B 4030) 5:=a8 Tz (G (a3 4030 (a2 Zq)) Y) Wo
lemma V5:H 15036112896 (B 4091) 5:=a1 (M':=7633633728) (A':=(B 4030)) [(7,25),(25,33),(25,21),(25,20),(7,19),(21,8),(20,26),(19,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,13)] (a6 (c5 l5)) y8
lemma Zr:H 23628177408 F 4:=a1 (M':=184550091) (A':=F) [(24,0),(0,34),(6,32),(24,31),(0,27),(0,9),(6,3),(3,25),(0,7),(0,1),(9,22),(7,20),(6,19),(3,16),(1,14),(0,13)] (a7 (c5 l5)) w7
lemma Zs:H 32220241920 (B 3963) 7:=a8 Ua (G (e8 (a6 (b9 l5)) V5) (G (a3 3963 (a2 Zr)) Y)) Wp
lemma t8:H 117440967 (B 4094) 5:=a8 Ub (G (a3 4094 (a2 D8)) Y) Wq
lemma w4:H 117469639 (B 4094) 7:=a8 Uc (G t8 Y) Wr
lemma C6:H 27924211328 (B 4091) 7:=a1 (M':=117469639) (A':=(B 4094)) [(7,8),(7,6),(8,34),(6,33),(7,31),(8,13),(8,14),(8,12),(6,1),(14,22),(13,0),(12,21),(1,25),(0,26),(8,19),(7,24),(6,16),(2,15),(1,10),(0,9)] (a7 (b9 l5)) w4
lemma Zt:H 419432000 F 3:=a1 (M':=318768320) (A':=F) [(25,27),(7,9)] (a6 (c8 m9)) s0
lemma Zu:H 27262977600 (B 3069) 6:=a8 Ud (G (a3 3069 (a2 Zt)) Y) Ws
lemma Zv:H 23622411648 (B 3963) 6:=a1 (M':=27262977600) (A':=(B 3069)) [(32,27),(24,28),(24,31),(28,16),(27,14),(24,13),(16,6),(14,9),(13,10),(10,30),(9,8),(8,33),(6,34),(6,7)] (a7 (c8 m9)) Zu
lemma Zw:H 32220243840 (B 3963) 9:=a8 Ue (G Zs (G (e8 (a6 (c4 m9)) C6) (G Zv (G (e8 (a6 (b9 l5)) V5) (G (e8 (a7 (c4 m9)) Ai) Y))))) Wt
lemma Zx:H 27263080000 F 6:=a1 (M':=460064448) (A':=F) [(21,27),(9,18),(27,6),(6,34),(18,33),(21,30),(18,16),(18,15),(16,22),(15,10),(9,28),(10,19),(9,7),(7,12),(6,25)] (a6 (c5 m9)) h5
lemma Zy:H 27263078400 F 4:=a1 (M':=184550091) (A':=F) [(9,7),(7,6),(6,27),(27,25),(25,34),(9,33),(7,30),(6,28),(3,16),(1,15),(0,12)] (a7 (c5 m9)) w7
lemma Zz:H 30534533120 F 3:=a1 (M':=184550080) (A':=F) [(9,7),(9,6),(7,27),(27,25),(6,24),(25,34),(24,33),(9,32),(7,28),(6,26)] (a6 (b9 m9)) w6
lemma aA:H 31625170944 F 6:=a8 Uf (G C2 (G y7 (G Zy (G Zz (G Z9 Y))))) Wu
lemma V6:H 31625172800 F 8:=a8 Ug (G u4 (G Zx (G aA (G k7 (G C2 (G y7 (G p6 Y))))))) Wv
lemma aB:H 31632773120 F 8:=a1 (M':=31625172800) (A':=F) [(10,22),(9,21),(8,20),(6,18)] (a7 (b9 m9)) V6
lemma aC:H 23622411670 F 6:=a1 (M':=460064448) (A':=F) [(24,18),(18,34),(6,32),(24,31),(24,16),(6,14),(14,13),(13,8),(18,4),(16,25),(14,7),(13,19),(8,27),(8,2),(8,9),(7,21),(6,1),(4,28),(2,10),(1,22)] (a6 (c8 n0)) h5
lemma aD:H 22900985877 F 6:=a1 (M':=460064448) (A':=F) [(6,18),(24,27),(27,34),(24,9),(18,32),(24,21),(6,30),(21,26),(18,16),(18,14),(16,25),(14,7),(7,19),(7,12),(9,4),(7,2),(6,0),(4,28),(2,10),(0,22)] (a7 (c8 n0)) h5
lemma aE:H 23991420310 F 6:=a1 (M':=460064448) (A':=F) [(24,6),(6,18),(18,25),(25,34),(25,19),(24,32),(6,31),(7,26),(19,8),(18,4),(8,27),(8,2),(8,9),(7,21),(6,1),(4,28),(2,10),(1,22)] (a6 (c4 n0)) h5
lemma Ig:V 25082033623 (B 4094) 9 []:=f5 Mw (G w4 (G (a3 4094 (a2 aC)) (G (a3 4094 (a2 Ac)) (G (a3 4094 (a2 aD)) (G (a3 4094 (a2 aE)) Y))))) Hl
lemma Ih:V 25082033623 F 9 [63]:=f5 Mx (G q3 Y) Hm
lemma Ii:V 25082033623 F 9 []:=g3 63 (a7 (c4 n0)) Ig Ih
lemma aF:H 25082033623 F 9:=q4 Ii
lemma aG:H 29451204288 F 9:=a1 (M':=25082033623) (A':=F) [(8,33),(6,31),(8,32),(8,27),(10,30),(7,34),(8,13),(8,14),(16,1),(1,2),(14,22),(13,0),(12,4),(10,25),(0,26),(8,21),(7,24),(6,28),(4,19),(2,18),(1,15),(0,9)] (a6 (c5 n0)) aF
lemma aH:H 27924211328 (B 2043) 7:=a1 (M':=117469639) (A':=(B 4094)) [(7,8),(7,6),(8,34),(6,33),(7,31),(8,13),(8,14),(8,12),(6,1),(14,22),(13,0),(12,21),(1,25),(0,26),(8,19),(7,24),(6,16),(2,15),(1,10),(0,9)] (a7 (c5 n0)) w4
lemma aI:H 15036112896 (B 2043) 5:=a1 (M':=7633633728) (A':=(B 4030)) [(7,25),(25,33),(25,21),(25,20),(7,19),(21,8),(20,26),(19,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,13)] (a6 (b9 n0)) y8
lemma aJ:H 32220243840 (B 2043) 8:=a8 Uh (G aH (G (a3 2043 (a2 z6)) (G aI (G (a3 2043 (a2 p6)) Y)))) Ww
lemma aK:H 32220243840 (B 4091) 8:=a1 (M':=32220243840) (A':=(B 2043)) [] (a7 (b9 n0)) aJ
lemma aL:H 28998219456 (B 4091) 7:=a8 Ui (G C6 Y) Wx
lemma aM:H 7633662400 (B 4030) 6:=a8 Uj (G Ah (G y8 Y)) Wy
lemma aN:H 16106189760 (B 4091) 6:=a1 (M':=7633662400) (A':=(B 4030)) [(13,31),(7,33),(25,15),(7,9),(15,6),(7,24),(13,12),(12,30),(9,8),(8,26),(7,14),(6,32)] (a6 (c8 n1)) aM
lemma aO:H 13962104832 (B 4091) 5:=a1 (M':=7633633728) (A':=(B 4030)) [(7,25),(25,33),(25,31),(25,21),(25,20),(7,18),(21,8),(20,26),(18,32),(8,6),(7,24),(6,30),(8,15),(7,14),(6,12)] (a7 (c8 n1)) y8
lemma aP:H 33294251968 (B 4091) 9:=a8 Uk (G aK (G (a3 4091 (a2 U8)) (G aL (G (a3 4091 (a2 k7)) (G aN (G aO Y)))))) Wz
lemma aQ:H 11995755200 F 6:=a1 (M':=460064448) (A':=F) [(7,19),(7,25),(19,33),(25,18),(18,31),(7,30),(19,15),(18,13),(15,10),(13,22),(10,28),(10,12),(7,21),(6,27)] (a6 (c4 n1)) h5
lemma V7:H 16361780160 F 8:=a8 Ul (G D6 (G aQ (G y7 (G z5 Y)))) Xa
lemma aR:H 31146233856 F 6:=a1 (M':=31138633536) (A':=F) [(10,22),(9,21),(8,20),(6,18)] (a7 (c4 n1)) k7
lemma aS:H 33294251968 F 8:=a8 Um (G aR (G k7 (G z6 (G U6 Y)))) Xb
lemma aT:H 15267324800 F 5:=a1 (M':=721423083) (A':=F) [(24,6),(6,33),(6,9),(24,32),(3,25),(3,7),(0,31),(9,29),(0,11),(7,5),(6,26),(5,15),(3,14),(1,13),(0,8)] (a6 (c5 n1)) D3
lemma aU:H 28360312448 F 5:=a1 (M':=16106189760) (A':=F) [(33,9),(9,34),(9,15),(28,30),(15,6),(9,31),(12,7),(9,13),(15,27),(7,25),(13,22),(12,21),(6,32),(9,8),(8,19),(7,14),(6,10)] (a7 (c5 n1)) C3
lemma aV:H 32220241920 F 6:=a1 (M':=31138633536) (A':=F) [(30,31),(10,9),(9,8),(8,6),(6,12),(12,22),(10,21),(9,20),(8,19),(6,13)] (a6 (b9 n1)) k7
lemma aW:H 32723560320 F 8:=a8 Un (G U9 (G aT (G aU (G aV (G Aa Y))))) Xc
lemma Ij:V 33814345664 (B 3835) 11 []:=f5 My (G iX Y) Hn
lemma Ik:V 33814345664 (B 3831) 11 [258048]:=f5 Mz (G (e8 (a7 (b9 n1)) V2) Y) Ho
lemma Il:V 33814345664 (B 3839) 11 [16515072,258048]:=f5 Na (G (a3 3839 (a2 u4)) (G Zc (G Zd (G (a3 3839 (a2 q3)) (G (a3 3839 (a2 z7)) (G Ze (G Zg Y))))))) Hp
lemma Im:V 33814345664 (B 3839) 11 [258048]:=g3 16515072 (a6 (c8 n2)) Ik Il
lemma In:V 33814345664 (B 3839) 11 []:=g3 258048 (a7 (c8 n2)) Ij Im
lemma Io:V 33814345664 (B 3069) 11 [4363141380]:=f5 Nb (G V4 Y) Hq
lemma Ip:V 33814345664 (B 4029) 11 [17452565520,4363141380]:=f5 Nc (G Zh Y) Hr
lemma Iq:V 33814345664 (B 4093) 11 [1090785345,17452565520,4363141380]:=f5 Nd (G (a3 4093 (a2 C4)) (G Zl (G Zo (G Zp (G C5 (G (a3 4093 (a2 q3)) (G (a3 4093 (a2 u4)) Y))))))) Hs
lemma Ir:V 33814345664 (B 4093) 11 [17452565520,4363141380]:=g3 1090785345 (a6 (c4 n2)) Ip Iq
lemma Is:V 33814345664 (B 4093) 11 [4363141380]:=g3 17452565520 (a7 (c4 n2)) Io Ir
lemma Fw:V 33814345664 (B 3963) 11 [4032,4363141380]:=f5 Gu (G Zw Y) Fo
lemma Fx:V 33814345664 (B 4091) 11 [2181570690,4032,4363141380]:=f5 Gv (G (a3 4091 (a2 aB)) (G (a3 4091 (a2 aG)) (G (a3 4091 (a2 V6)) (G aP (G C6 (G (a3 4091 (a2 q3)) (G (a3 4091 (a2 V7)) Y))))))) Fp
lemma Fy:V 33814345664 (B 4091) 11 [4032,4363141380]:=g3 2181570690 (a6 (c5 n2)) Fw Fx
lemma Fz:V 33814345664 (B 4087) 11 [258048,4032,4363141380]:=f5 Gw (G V2 Y) Fq
lemma Ga:V 33814345664 F 11 [16515072,258048,4032,4363141380]:=f5 Gx (G Am (G C4 (G z7 (G V1 (G V7 (G aS (G aW (G u4 (G q3 Y))))))))) Fr
lemma Gb:V 33814345664 F 11 [258048,4032,4363141380]:=g3 16515072 (a7 (c5 n2)) Fz Ga
lemma Gc:V 33814345664 F 11 [4032,4363141380]:=g3 258048 (a6 (b9 n2)) Fy Gb
lemma Gd:V 33814345664 F 11 [4363141380]:=g3 4032 (a7 (b9 n2)) Is Gc
lemma Ge:V 33814345664 F 11 []:=g3 4363141380 (a6 (c8 n3)) In Gd
lemma d5:H 33814345664 F 11:=q4 Ge
lemma aX:H 318768339 (B 4030) 5:=a8 Uo (G (a3 4030 (a2 s0)) Y) Xd
lemma aY:H 187432971 (B 4030) 5:=a1 (M':=318768339) (A':=(B 4030)) [(27,25),(25,28),(7,10),(10,21),(7,19),(6,18),(3,1),(1,4)] (a7 (c8 n3)) aX
lemma aZ:H 184550091 (B 4030) 5:=a8 Up (G (a3 4030 (a2 D8)) Y) Xe
lemma bA:H 187433675 (B 4030) 7:=a8 Uq (G aY (G aZ Y)) Xf
lemma C7:H 119275975 (B 4094) 7:=a1 (M':=117469639) (A':=(B 4094)) [(14,20),(13,19),(12,18)] (a6 (c4 n3)) w4
lemma V8:H 221511693 (B 4094) 5:=a1 (M':=117440967) (A':=(B 4094)) [(25,27),(7,8),(8,21),(7,20),(6,18),(1,3)] (a7 (c4 n3)) t8
lemma V9:H 218104653 (B 4094) 5:=a1 (M':=117440967) (A':=(B 4094)) [(25,27),(7,9),(1,3)] (a6 (c5 n3)) t8
lemma C8:H 255591375 (B 4030) 9:=a8 Ur (G bA (G (e8 (a7 (c5 n3)) C7) (G (e8 (a6 (b9 n3)) V8) (G (e8 (a7 (b9 n3)) V9) Y)))) Xg
lemma bB:H 32220120990 (B 3070) 9:=a1 (M':=255591375) (A':=(B 4030)) [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] (a6 (c8 n4)) C8
lemma W0:H 255591375 (B 4094) 8:=a8 Us (G C7 (G (a3 4094 (a2 Z6)) (G V8 (G V9 Y)))) Xh
lemma bC:H 32220120990 (B 4094) 8:=a1 (M':=255591375) (A':=(B 4094)) [(24,27),(24,25),(27,34),(26,33),(25,32),(24,31),(20,21),(18,22),(8,9),(6,10),(2,3),(0,4)] (a7 (c8 n4)) W0
lemma bD:H 30064772892 (B 4094) 5:=a1 (M':=117440967) (A':=(B 4094)) [(7,8),(8,6),(6,34),(7,33),(8,32),(7,25),(6,26),(8,24),(7,10),(6,9),(2,0),(1,4),(0,3)] (a6 (c4 n4)) t8
lemma bE:H 30064885788 F 4:=a1 (M':=184550091) (A':=F) [(9,34),(7,33),(6,32),(9,27),(7,25),(6,24),(9,16),(7,15),(6,14),(3,1),(1,4),(0,2)] (a7 (c4 n4)) w7
lemma y9:H 30064887580 (B 4094) 7:=a8 Ut (G bD (G (a3 4094 (a2 bE)) Y)) Xi
lemma W1:H 14176748365 (B 4094) 7:=a1 (M':=30064887580) (A':=(B 4094)) [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(16,27),(15,26),(14,24),(8,9),(6,10),(2,3),(0,4)] (a6 (c5 n4)) y9
lemma W2:H 30534534940 (B 4094) 7:=a1 (M':=30064887580) (A':=(B 4094)) [(16,28),(15,27),(14,26)] (a7 (c5 n4)) y9
lemma bF:H 27917289114 (B 4094) 5:=a1 (M':=117440967) (A':=(B 4094)) [(7,6),(6,34),(8,33),(7,31),(8,25),(6,26),(8,10),(7,24),(6,9),(1,2),(2,4),(1,0),(0,3)] (a6 (b9 n4)) t8
lemma bG:H 33806092255 (B 4094) 9:=a8 Uu (G W1 (G W2 (G bF (G t8 Y)))) Xj
lemma bH:H 14180155405 (B 4094) 7:=a1 (M':=30064887580) (A':=(B 4094)) [(30,14),(30,15),(30,16),(16,32),(15,33),(14,34),(8,10),(16,27),(15,26),(14,24),(10,21),(9,20),(8,18),(2,3),(0,4)] (a7 (b9 n4)) y9
lemma bI:H 30541873180 (B 4094) 7:=a1 (M':=30064887580) (A':=(B 4094)) [(16,28),(15,27),(14,26),(10,22),(9,21),(8,20)] (a6 (c8 n5)) y9
lemma bJ:H 27924104858 (B 4094) 7:=a1 (M':=117469639) (A':=(B 4094)) [(7,6),(6,34),(8,33),(7,31),(13,14),(14,22),(13,21),(12,19),(8,25),(6,26),(8,10),(7,24),(6,9),(1,2),(2,4),(1,0),(0,3)] (a7 (c8 n5)) w4
lemma It:V 33814218719 (B 3070) 11 []:=f5 Nf (G bB Y) Ht
lemma Iu:V 33814218719 (B 4030) 11 [17452565520]:=f5 Ng (G C8 Y) Hu
lemma Iv:V 33814218719 (B 4094) 11 [1090785345,17452565520]:=f5 Nh (G bC (G W0 (G bG (G bH (G W2 (G bI (G C7 (G W1 (G bJ Y))))))))) Hv
lemma Iw:V 33814218719 (B 4094) 11 [17452565520]:=g3 1090785345 (a6 (c4 n5)) Iu Iv
lemma Ix:V 33814218719 (B 4094) 11 []:=g3 17452565520 (a7 (c4 n5)) It Iw
lemma w5:H 33814218719 (B 4094) 11:=q4 Ix
lemma Pw:V 68719476735 (B 2015) 13 (B 2015):=b4 Kz (G jV Y) Np
lemma Px:V 68719476735 (B 2031) 13 (B 2031):=b4 La (G jW Y) Nq
lemma Py:V 68719476735 (B 2039) 13 (B 2039):=b4 Lb (G (e8 (a6 (c5 n5)) Z4) (G (e8 (a7 (c5 n5)) D0) (G (a3 2039 (a2 D4)) (G (e8 (a6 (b9 n5)) z4) Y)))) Nr
lemma Pz:V 68719476735 (B 2043) 13 (B 2043):=b4 Lc (G (e8 (a7 (b9 n5)) iI) (G Af (G iL (G iM Y)))) Ns
lemma Qa:V 68719476735 (B 2045) 13 (B 2045):=b4 Ld (G D7 Y) Nt
lemma Qb:V 68719476735 (B 2046) 13 (B 2046):=b4 Le (G (e8 (c8 q0) z3) (G (a3 2046 (a2 D4)) (G (e8 (a6 (c4 q0)) D0) (G (e8 (a7 (c4 q0)) z4) Y)))) Nu
lemma Qc:V 68719476735 (B 2047) 13 (B 2047):=b4 Lf (G iT Y) Nv
lemma Qd:V 68719476735 (B 3039) 13 (B 3039):=b4 Lg (G (a3 3039 (a2 d5)) Y) Nw
lemma Qe:V 68719476735 (B 3055) 13 (B 3055):=b4 Lh (G (a3 3055 (a2 d5)) Y) Nx
lemma Qf:V 68719476735 (B 3063) 13 (B 3063):=b4 Li (G (a3 3063 (a2 d5)) Y) Ny
lemma Qg:V 68719476735 (B 3067) 13 (B 3067):=b4 Lj (G (a3 3067 (a2 d5)) Y) Nz
lemma Qh:V 68719476735 (B 3069) 13 (B 3069):=b4 Lk (G (a3 3069 (a2 d5)) Y) Oa
lemma Qi:V 68719476735 (B 3070) 13 (B 3070):=b4 Ll (G (e8 (a6 (c5 q0)) w5) Y) Ob
lemma Qj:V 68719476735 (B 3071) 13 (B 3071):=b4 Lm (G (a3 3071 (a2 d5)) Y) Oc
lemma Qk:V 68719476735 (B 3551) 13 (B 3551):=b4 Ln (G (a3 3551 (a2 d5)) Y) Od
lemma Ql:V 68719476735 (B 3567) 13 (B 3567):=b4 Lo (G (a3 3567 (a2 d5)) Y) Oe
lemma Qm:V 68719476735 (B 3575) 13 (B 3575):=b4 Lp (G (a3 3575 (a2 d5)) Y) Of
lemma Qn:V 68719476735 (B 3579) 13 (B 3579):=b4 Lq (G (a3 3579 (a2 d5)) Y) Og
lemma Qo:V 68719476735 (B 3581) 13 (B 3581):=b4 Lr (G (a3 3581 (a2 d5)) Y) Oh
lemma Qp:V 68719476735 (B 3582) 13 (B 3582):=b4 Ls (G (e8 (a7 (c5 q0)) w5) Y) Oi
lemma Qq:V 68719476735 (B 3583) 13 (B 3583):=b4 Lt (G (a3 3583 (a2 d5)) Y) Oj
lemma Qr:V 68719476735 (B 3807) 13 (B 3807):=b4 Lu (G (a3 3807 (a2 d5)) Y) Ok
lemma Qs:V 68719476735 (B 3823) 13 (B 3823):=b4 Lv (G (a3 3823 (a2 d5)) Y) Ol
lemma Qt:V 68719476735 (B 3831) 13 (B 3831):=b4 Lw (G (a3 3831 (a2 d5)) Y) Om
lemma Qu:V 68719476735 (B 3835) 13 (B 3835):=b4 Lx (G (a3 3835 (a2 d5)) Y) On
lemma Qv:V 68719476735 (B 3837) 13 (B 3837):=b4 Ly (G (a3 3837 (a2 d5)) Y) Oo
lemma Qw:V 68719476735 (B 3838) 13 (B 3838):=b4 Lz (G (e8 (a6 (b9 q0)) w5) Y) Op
lemma Qx:V 68719476735 (B 3839) 13 (B 3839):=b4 Ma (G (a3 3839 (a2 d5)) Y) Oq
lemma Qy:V 68719476735 (B 3935) 13 (B 3935):=b4 Mb (G (a3 3935 (a2 d5)) Y) Os
lemma Qz:V 68719476735 (B 3951) 13 (B 3951):=b4 Mc (G (a3 3951 (a2 d5)) Y) Ot
lemma Ra:V 68719476735 (B 3959) 13 (B 3959):=b4 Md (G (a3 3959 (a2 d5)) Y) Ou
lemma Rb:V 68719476735 (B 3963) 13 (B 3963):=b4 Me (G (a3 3963 (a2 d5)) Y) Ov
lemma Rc:V 68719476735 (B 3965) 13 (B 3965):=b4 Mf (G (a3 3965 (a2 d5)) Y) Ow
lemma Rd:V 68719476735 (B 3966) 13 (B 3966):=b4 Mg (G (e8 (a7 (b9 q0)) w5) Y) Ox
lemma Re:V 68719476735 (B 3967) 13 (B 3967):=b4 Mh (G (a3 3967 (a2 d5)) Y) Oy
lemma Rf:V 68719476735 (B 3999) 13 (B 3999):=b4 Mi (G (a3 3999 (a2 d5)) Y) Oz
lemma Rg:V 68719476735 (B 4015) 13 (B 4015):=b4 Mj (G (a3 4015 (a2 d5)) Y) Pa
lemma Rh:V 68719476735 (B 4023) 13 (B 4023):=b4 Mk (G (a3 4023 (a2 d5)) Y) Pb
lemma Ri:V 68719476735 (B 4027) 13 (B 4027):=b4 Ml (G (a3 4027 (a2 d5)) Y) Pc
lemma Rj:V 68719476735 (B 4029) 13 (B 4029):=b4 Mm (G (a3 4029 (a2 d5)) Y) Pd
lemma Rk:V 68719476735 (B 4030) 13 (B 4030):=b4 Mn (G C8 Y) Pe
lemma Rl:V 68719476735 (B 4031) 13 (B 4031):=b4 Mo (G (a3 4031 (a2 d5)) Y) Pf
lemma Rm:V 68719476735 (B 4063) 13 (B 4063):=b4 Mp (G (a3 4063 (a2 d5)) Y) Pg
lemma Rn:V 68719476735 (B 4079) 13 (B 4079):=b4 Mq (G (a3 4079 (a2 d5)) Y) Ph
lemma Ro:V 68719476735 (B 4087) 13 (B 4087):=b4 Mr (G (a3 4087 (a2 d5)) Y) Pi
lemma Rp:V 68719476735 (B 4091) 13 (B 4091):=b4 Ms (G (a3 4091 (a2 d5)) Y) Pj
lemma Rq:V 68719476735 (B 4093) 13 (B 4093):=b4 Mt (G (a3 4093 (a2 d5)) Y) Pk
lemma Rr:V 68719476735 (B 4094) 13 (B 4094):=b4 Mu (G w5 Y) Pl
lemma Rs:V 68719476735 (B 4095) 13 (B 4095):=b4 Mv (G d5 Y) Pm
abbrev I1:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Fb:List E:=O 68719476735 7957492831 [] F
abbrev Em:List (List E):=Fb.sublists.filter (fun l=>d8 68719476735 [] l&&U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dd:Em.all (fun l=>I1.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cf:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Bo {m:ℕ} (h:V 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g1 (b2 68719476735) (c6 68719476735) 7957492831 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cf x (G2 F m x hx)
  simpa [Bool.and_eq_true,e5,and_assoc] using hp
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
theorem Dr
  (every:∀ m ∈ I1,V 68719476735 (B m) 13 (B m)):x6 68719476735 13:=by
 apply a2
 apply q4
 have chk:X 68719476735 7957492831 60761983904 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cj (A6 (A:=F) chk) Y
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dd l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Bo (every m hm) zs hz hp
lemma Dj:x6 68719476735 13:=Dr (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Pw (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Px (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Py (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Pz (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qa (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qb (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qc (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qd (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qe (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qf (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qg (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qh (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qi (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qj (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qk (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ql (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qm (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qn (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qo (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qp (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qq (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qr (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qs (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qt (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qu (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qv (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qw (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qx (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qy (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Qz (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ra (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rb (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rc (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rd (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Re (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rf (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rg (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rh (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ri (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rj (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rk (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>V 68719476735 (B m) 13 (B m)) Rs Y)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,B7 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7957492831:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d9 d0 (C9 d0) (b6 l7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Fi i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:b6 l7 i=0
      . exact Or.inl hx0
      . by_cases hx1:b6 l7 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Do K3 (Nat.le_of_not_lt h))
 have hfin:b6 (v8 C.gates l7) C.output=e3:=by
  rw [← Fh,b6,Ek,List.map_map]
  congr 1;unfold l7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h9).length<=(if true then 1 else 0):=by
  rw [← Bf C]
  exact hnc
 have hb:=G0 (El C.gates hF A5.1 A5.2.1 true 12 l7 (C9 d0) hnc' K3 Nl hinv C.output hfin) hs
 rw [← A5.2.2] at hb
 exact Dj hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Sd (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7957492831:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124849__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def B9:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,9]⟩,⟨.or,[1,3]⟩,⟨.and,[1,7]⟩,⟨.or,[8,14]⟩,⟨.or,[5,15]⟩,⟨.or,[12,13]⟩,⟨.or,[2,10]⟩,⟨.or,[17,18]⟩,⟨.or,[6,13]⟩,⟨.and,[12,20]⟩,⟨.or,[11,21]⟩,⟨.and,[16,19]⟩,⟨.or,[22,23]⟩,⟨.not,[24]⟩],25⟩
theorem Ry:PEqualNP.MetaComplexity.FanInTwo B9:=by
 intro g hg
 simp only [B9,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124849__k14_aux
open PEqualNP.Outside.V_meta_124849__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124849__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7957492831 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7957492831 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨B9, Ry, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Sd C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
