import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_85883
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256 : Nat:=2 ^ 256 - 1
def negD (d w : Nat) : Nat:=(w ^^^ mask256)&&&d
def andD (d a b : Nat) : Nat:=(a&&&b)&&&d
def orD (d a b : Nat) : Nat:=(a|||b)&&&d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat:=if isOr then orD d a b else andD d a b
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs
def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {d y : Nat}
theorem Run.done : RunD d y 0 [y]:=fun _ dn _ _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs:=fun P dn q u b=>q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r):=fun P dn q u b=>u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r):=fun P dn q u v=>v c ka kb h0 hd hm (h P dn q u v)
theorem Run.fold {P : ∀ t ws,RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h',ih⟩=>⟨Run.one k h0 hd hm h',one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h',ih⟩=>⟨Run.two c a b h0 hd hm h',two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | one save _ _ _ _ ih=>cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one=>simp
  | two=>simp
def IsConst (d w : Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def iCB (d w : Nat) : Bool:=(w&&&d==0) || (w&&&d==d)
theorem isConstB_iff (d w : Nat) : iCB d w = true ↔ IsConst d w:=by
  simp [iCB,IsConst]
def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank,(v&&&d) = (w&&&d)
def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m:=w&&&d
  m==0 || m==d || bank.any (fun v=>(v&&&d)==m)
theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    (∃ b a,bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op,bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)
def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank,NatReach d roots p bank → Avail d bank T → L ≤ p
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem negD_and_sub {d d1 : Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (a : Nat) :
    negD d1 a&&&d = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all
theorem andD_and_sub {d d1 : Nat} (hsub : d&&&d1 = d) (a b : Nat) :
    andD d1 a b&&&d = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h2:=congrArg (fun v=>v.testBit i) hsub
  simp only [andD,Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all
theorem orD_and_sub {d d1 : Nat} (hsub : d&&&d1 = d) (a b : Nat) :
    orD d1 a b&&&d = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h2:=congrArg (fun v=>v.testBit i) hsub
  simp only [orD,Nat.testBit_and,Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all
theorem negD_const {d : Nat} (hd : d&&&mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b&&&d = 0) ∨ (binD d op a b&&&d = d) ∨ (binD d op a b&&&d = b&&&d):=by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [binD,andD,Nat.testBit_and,Nat.zero_testBit,ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [binD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [binD,andD,Nat.testBit_and,ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [binD,orD,Nat.testBit_and,Nat.testBit_or,ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a:=by
  cases op <;> simp [binD,andD,orD,Nat.and_comm,Nat.or_comm]
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,he⟩
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v&&&d = w&&&d) (h : Avail d bank v) : Avail d bank w:=by
  rcases h with (h0 | h1) | ⟨u,hu,hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u,hu,hue.trans he⟩
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b <;> simp [kept,List.countP_cons] <;> split <;> omega
theorem ctr {d d1 T : Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws,Avail d bank w) :
    ∃ q next,NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (iCB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : iCB d T = false:=by
      cases hc : iCB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a):=by
        have e:=negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r,Avail d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_,rfl⟩ | hw <;> simp [hw])
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have h1 : iCB d (negD d1 a) = true:=(isConstB_iff _ _).2 hc_neg
      have h2 : iCB d a = true:=(isConstB_iff _ _).2 hca
      have hk:=countP_kept_ge (iCB d) save a r
      simp only [List.countP_cons,h1,h2,ite_true] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank):=Or.inl ⟨bank,a,rfl,hp,ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a,List.mem_cons_self,by rw [negD_and_sub hd hsub a]; simp [negD,Nat.and_assoc,Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r,Avail d (negD d a :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_,rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have h2 : iCB d a = false:=by
        cases h : iCB d a with | false=>rfl | true=>exact absurd ((isConstB_iff _ _).1 h) hca
      have hk:=countP_kept_ge (iCB d) save a r
      simp only [List.countP_cons,h2,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=if conj then andD d1 a b else orD d1 a b
    set z0:=binD d (!conj) a b
    have hz_eq : z1&&&d = z0&&&d:=by
      cases conj
      · simp only [z1,z0,Bool.false_eq_true,ite_false,Bool.not_false,binD,ite_true]
        rw [orD_and_sub hsub]; simp [orD,Nat.and_assoc,Nat.and_self]
      · simp only [z1,z0,ite_true,Bool.not_true,Bool.false_eq_true,binD,ite_false]
        rw [andD_and_sub hsub]; simp [andD,Nat.and_assoc,Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (iCB d) ≤ (kept ka a (kept kb b r)).countP (iCB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if iCB d a = true then 1 else 0) + (if iCB d b = true then 1 else 0)
          ≤ 1 + (if iCB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : iCB d a = true:=(isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : iCB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : iCB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : iCB d z1 = iCB d b:=by
              simp only [iCB,hz_eq.trans he]
            simp [ha1,hzb]
        · have hb1 : iCB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = binD d (!conj) b a&&&d:=by rw [hz_eq,binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : iCB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : iCB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : iCB d z1 = iCB d a:=by
              simp only [iCB,hz_eq'.trans he]
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : iCB d a = false:=by
        cases h : iCB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : iCB d b = false:=by
        cases h : iCB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank):=Or.inr ⟨bank,a,b,!conj,rfl,hp,ha,hb⟩
      have hz_av : Avail d (z0 :: bank) z1:=Or.inr ⟨z0,List.mem_cons_self,hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (iCB d) ≤ (kept ka a (kept kb b r)).countP (iCB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem mask_idemp (d w : Nat) : (w&&&d)&&&d = w&&&d:=by
  simp [Nat.and_assoc,Nat.and_self]
theorem negD_mask (d a : Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b : Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b : Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem pull_one {d Y k ws} (hd : d&&&mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws,w ∈ negD d a :: b.map (·&&&d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (·&&&d)) ∧ RunD d Y k' ws':=by
  set z:=negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (·&&&d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      have ha_nc : ¬ IsConst d a:=by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z,negD,Nat.and_assoc,Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z,negD,Nat.and_assoc,Nat.and_self] using h1)
      obtain ⟨v,hv,hve⟩:=ha.resolve_left ha_nc
      set a':=a&&&d
      have ha'_mem : a' ∈ b.map (·&&&d):=List.mem_map.2 ⟨v,hv,hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=⟨fun e=>ha_nc (Or.inl e),fun e=>ha_nc (Or.inr e)⟩
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (·&&&d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have ez : negD d a' = z:=negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest):=by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0:=ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d:=ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a'):=List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a'):=by
          rw [ez,List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1,rest,le_rfl,hrest_nd,hrest_prop,hrest_sub,?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest):=h1
        have hnm : negD d a' ∉ (a' :: rest):=by
          rw [ez,List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1,a' :: rest,le_rfl,List.nodup_cons.2 ⟨ham,hrest_nd⟩,?_,?_,Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws,w ∈ binD d op a c :: b.map (·&&&d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (·&&&d)) ∧ RunD d Y k' ws':=by
  set z:=binD d op a c
  have hz_mask : z&&&d = z:=by cases op <;> simp [z,binD,andD,orD,Nat.and_assoc,Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (·&&&d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v,hv,hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v,hv,hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hz' : z = binD d op c a:=binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v,hv,hve⟩
          · exact absurd hca ha_nc
          · have he' : z&&&d = a&&&d:=hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v,hv,hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va,hva,hvae⟩:=ha.resolve_left ha_nc
      obtain ⟨vc,hvc,hvce⟩:=hc.resolve_left hc_nc
      set a':=a&&&d
      set c':=c&&&d
      have ha'_mem : a' ∈ b.map (·&&&d):=List.mem_map.2 ⟨va,hva,hvae⟩
      have hc'_mem : c' ∈ b.map (·&&&d):=List.mem_map.2 ⟨vc,hvc,hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=⟨fun e=>ha_nc (Or.inl e),fun e=>ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=⟨fun e=>hc_nc (Or.inl e),fun e=>hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c':=by
        intro heq
        dsimp only [a',c'] at heq
        have hz_eq : z = a':=by
          cases op
          · simp only [z,binD,Bool.false_eq_true,ite_false]; rw [← andD_mask,← heq]; simp [andD,a',Nat.and_assoc,Nat.and_self]
          · simp only [z,binD,ite_true]; rw [← orD_mask,← heq]; simp [orD,a',Nat.and_assoc,Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (·&&&d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z:=by
        cases op
        · simp [z,binD,a',c',andD_mask]
        · simp [z,binD,a',c',orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest):=by
        rw [ez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)):=by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept,mem_kept,(hrest_nd.erase a').mem_erase_iff,hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka,kb]
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0:=ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d:=ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail):=by
        rw [ez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail):=Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d&&&mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (·&&&d)) → RunD d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (·&&&d)) ∧ RunD d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b,a,rfl,hrb,ha⟩ | ⟨b,a,c,op,rfl,hrb,ha,hc⟩
    · have hsub' : ∀ w ∈ ws,w ∈ negD d a :: b.map (·&&&d):=by
        intro w hw; have:=hsub w hw; simp only [List.map_cons,negD,Nat.and_assoc,Nat.and_self] at this; exact this
      obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
    · have hsub' : ∀ w ∈ ws,w ∈ binD d op a c :: b.map (·&&&d):=by
        intro w hw; have:=hsub w hw
        have ez : binD d op a c&&&d = binD d op a c:=by cases op <;> simp [binD,andD,orD,Nat.and_assoc,Nat.and_self]
        simpa [List.map_cons,ez] using this
      obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem r2r {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d&&&mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD d (T&&&d) s ws:=by
  obtain ⟨v,hv,hve⟩:=ha.resolve_left hnc
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (·&&&d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v,hv,hve⟩
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {d y s ws} (hd : d&&&mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept,Bool.false_eq_true,ite_false,ite_true,List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD,ha,hi,hj,hmi,hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD,ha,hi,hj,hmi,hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept,Bool.false_eq_true,ite_false,ite_true,List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD,orD,ha,hb,hi,hj] | exact hw _ (by simp only [List.mem_cons]; tauto)
theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (hp.length_eq.trans hl) (fun w h=>hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _=>have hh:=run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh:=run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept,Bool.false_eq_true,ite_false,List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD,orD,ite_true,Bool.false_eq_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])
def moveBits (tag d w : Nat) : Nat :=
  ((w&&&tag)<<<d)|||((w>>>d)&&&tag) |||
    (w ^^^ ((w&&&tag)|||(w&&&(tag<<<d))))
theorem moved (tag d i w : Nat) (h : (tag&&&(tag<<<d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag<<<d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v : Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d : Nat) (h : (tag&&&(tag<<<d)) = 0) (a b : Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d : Nat) (h : (tag&&&(tag<<<d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def aMv (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def mOK (p : Nat × Nat) : Bool :=
  (p.1&&&(p.1<<<p.2)==0) && (moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all mOK = true) :
    (∀ a b,aMv ms (a&&&b) = aMv ms a&&&aMv ms b) ∧
    (∀ a b,aMv ms (a|||b) = aMv ms a|||aMv ms b) ∧
    (∀ a b,aMv ms (a ^^^ b) = aMv ms a ^^^ aMv ms b) ∧
    aMv ms 0 = 0 ∧ aMv ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,mOK,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [aMv,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [aMv,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [aMv,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [aMv,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [aMv,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w : Nat) (h : (tag&&&(tag<<<d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v : Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v : Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag<<<d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag<<<d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all mOK = true) :
    Function.Injective (aMv ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,mOK,beq_iff_eq] at hok
    intro a b h
    simp only [aMv,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all mOK = true)
    (hd : aMv ms d = d) (hY : aMv ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (aMv ms)):=by
  obtain ⟨hand,hor,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  have hneg : ∀ a,aMv ms (negD d a) = negD d (aMv ms a):=fun a=>by
    simp only [negD,hand,hxor,h256,hd]
  have hand' : ∀ a b,aMv ms (andD d a b) = andD d (aMv ms a) (aMv ms b):=fun a b=>by
    simp only [andD,hand,hd]
  have hor' : ∀ a b,aMv ms (orD d a b) = orD d (aMv ms a) (aMv ms b):=fun a b=>by
    simp only [orD,hand,hor,hd]
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (aMv ms) =
        negD d (aMv ms a) :: kept save (aMv ms a) (r.map (aMv ms)):=by
      simp [kept_map,hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : aMv ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (aMv ms a) (aMv ms b) else orD d (aMv ms a) (aMv ms b)):=by
      cases conj <;> simp [hand',hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (aMv ms) =
        (if conj then andD d (aMv ms a) (aMv ms b) else orD d (aMv ms a) (aMv ms b)) ::
          kept ka (aMv ms a) (kept kb (aMv ms b) (r.map (aMv ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all mOK = true)
    {d1 d2 : Nat} (hd : aMv ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2,Avail d1 roots1 (aMv ms r)) :
    ∀ {p bank},NatReach d2 roots2 p bank →
      ∃ bank',NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail d1 bank' (aMv ms v):=by
  obtain ⟨hand,hor,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail d1 b' (aMv ms v)) →
      Avail d2 b w → Avail d1 b' (aMv ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : aMv ms v&&&d1 = aMv ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b,a,rfl,hrb,ha⟩ | ⟨b,a,c,op,rfl,hrb,ha,hc⟩
    · obtain ⟨b',hrb',hbb⟩:=ih hrb
      have ha':=hav hbb ha
      refine ⟨negD d1 (aMv ms a) :: b',Or.inl ⟨b',aMv ms a,rfl,hrb',ha'⟩,?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (aMv ms a),List.mem_cons_self,by simp only [negD,hand,hxor,h256,hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b',hrb',hbb⟩:=ih hrb
      have ha':=hav hbb ha; have hc':=hav hbb hc
      refine ⟨binD d1 op (aMv ms a) (aMv ms c) :: b',
        Or.inr ⟨b',aMv ms a,aMv ms c,op,rfl,hrb',ha',hc'⟩,?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (aMv ms a) (aMv ms c),List.mem_cons_self,by
          cases op <;> simp only [binD,andD,orD,hand,hor,hd,ite_true,ite_false,Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all mOK = true)
    (hd : aMv ms d2 = d1) (hT : aMv ms T2 = T1)
    (hroots : roots2.all (fun r=>availB d1 roots1 (aMv ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L:=by
  obtain ⟨hand,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail d1 roots1 (aMv ms r):=fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : aMv ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)
def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v=>(v==a) || (v.testBit p.1==v.testBit p.2))
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0,_=>some pool
  | p + 1,bits =>
    let code:=bits&&&1023
    let op:=code&&&3
    let ia:=(code>>>2)&&&15
    let ib:=(code>>>6)&&&15
    if ia < pool.length && (op==2 || ib < pool.length) then
      let a:=pool.getD ia 0
      let b:=pool.getD ib 0
      let w:=if op==2 then negD d a else binD d (op==1) a b
      runChoices d (pool ++ [w]) p (bits>>>10)
    else none
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool,Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank',NatReach d roots (q + p) bank' ∧ ∀ v ∈ result,Avail d bank' v
  | 0,_,q,bank,pool,result,hr,hsup,hok=>by
    simp only [runChoices,Option.some.injEq] at hok; subst hok; exact ⟨bank,hr,hsup⟩
  | p + 1,bits,q,bank,pool,result,hr,hsup,hok=>by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at hcond
      obtain ⟨hia,hopb⟩:=hcond
      set code:=bits&&&1023
      set op:=code&&&3
      set ia:=(code>>>2)&&&15
      set ib:=(code>>>6)&&&15
      set a:=pool.getD ia 0
      set b:=pool.getD ib 0
      set w:=if op==2 then negD d a else binD d (op==1) a b
      have ha : Avail d bank a:=hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank):=by
        by_cases h2 : op = 2
        · simp only [w,h2,beq_self_eq_true,ite_true]
          exact Or.inl ⟨bank,a,rfl,hr,ha⟩
        · have hib : ib < pool.length:=hopb.resolve_left h2
          have hb : Avail d bank b:=hsup b (getD_mem hib)
          simp only [w,h2,beq_iff_eq,ite_false]
          exact Or.inr ⟨bank,a,b,(op==1),rfl,hr,ha,hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w],Avail d (w :: bank) v:=by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w,List.mem_cons_self,rfl⟩
      obtain ⟨bank',hrb',hsb'⟩:=runChoices_sound p (bits>>>10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank',by simpa [Nat.add_assoc,Nat.add_comm 1] using hrb',hsb'⟩
    · contradiction
def cCE (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p:=(hint>>>8)&&&15
  decide (s + p < LSub + ws.countP (iCB dSub)) &&
  match runChoices dSub rootsSub p (hint>>>12) with
  | none=>false
  | some pool=>ws.all (availB dSub pool)
theorem cCEs {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : iCB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : cCE dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T&&&d) s ws:=by
  intro hrun
  simp only [cCE,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hmatch⟩:=hchk
  cases hrc : runChoices dSub rootsSub ((hint>>>8)&&&15) (hint>>>12) with
  | none=>rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub,Avail dSub rootsSub v:=fun v hv=>Or.inr ⟨v,hv,rfl⟩
    obtain ⟨bank,hrb,hsb⟩:=runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws,Avail dSub bank w:=by
      intro w hw
      have hav:=(availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v,hv,he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T&&&d):=by
      intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q,next,hq,ht,hle⟩:=ctr hdSub hsub hnc' hrun hrb hws_av
    have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
    omega
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length==s + 1 then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {d T s : Nat} (hd : d&&&mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1 && d.testBit p.2 && !(T&&&d).testBit p.1 && (T&&&d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T&&&d) s ws) : coversP pairs s ws = true:=by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl,beq_self_eq_true,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u,v⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u,v) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  · simp only [hl,beq_iff_eq,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u,v⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u,v) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def uCv (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem uCvo {d T s : Nat} (hd : d&&&mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1 && d.testBit p.2 && !(T&&&d).testBit p.1 && (T&&&d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T&&&d) s ws) : uCv pairs ws = true:=by
  simp only [uCv,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u,v⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u,v) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  by_contra! hall
  have heq:=runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m : Nat) : Nat:=2 ^ m - 1
def pBt (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc=>(acc<<<1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (pBt rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [pBt]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [pBt,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [pBt,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
theorem projBit_negD {dm : Nat} (hd : dm&&&mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (w : Nat) :
    pBt rs (negD dm w) = pBt rs w ^^^ maskP rs.length:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit,Nat.testBit_xor,projBit_testBit,maskP,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    simp [hi,negD,hdr,hmr]
  · simp [hi]
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs,dm.testBit r = true) (a b : Nat) :
    pBt rs (andD dm a b) = pBt rs a&&&pBt rs b:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit,Nat.testBit_and,projBit_testBit,projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi,andD,hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs,dm.testBit r = true) (a b : Nat) :
    pBt rs (orD dm a b) = pBt rs a|||pBt rs b:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit,Nat.testBit_or,projBit_testBit,projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi,orD,hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i || xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length==s + 1 then
    dws.foldl (fun acc d=>acc|||((d.2.1 ^^^ mp)&&&d.2.2)) 0==mp
  else
    dws.foldl (fun acc d=>acc|||(d.2.1 ^^^ d.2.2)) 0==mp
theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w=>(w,pBt (pairs.map Prod.fst) w,pBt (pairs.map Prod.snd) w))) =
      coversP pairs s ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def value6 (a b c d e f : Bool) : Nat :=
  let x:=b.toNat + c.toNat
  let y:=(!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b,v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b,v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _=>have hh:=run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh:=run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih':=ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc,← hand]; exact ih' | grw [← Nat.add_assoc,← hor]; exact ih'
def eval6 (a b c d e f v : Nat):=value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem e6b {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum:=by
  apply score_bound h hl
  · intro v w
    simpa only [eval6,andD,Nat.testBit_and,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6,orD,Nat.testBit_and,Nat.testBit_or,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [],n=>n != 0
  | w :: ws,n=>decide (v w < n) && sumBelow v ws (n - v w)
theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n:=by
  induction ws generalizing n with
  | nil=>simp [sumBelow]
  | cons w ws ih=>rw [sumBelow,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]; omega
def sCk (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a:=code&&&255
  let b:=(code>>>8)&&&255
  let c:=(code>>>16)&&&255
  let d:=(code>>>24)&&&255
  let e:=(code>>>32)&&&255
  let f:=(code>>>40)&&&255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length==s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem sCn {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    sCk dm y s ws code = false:=by
  unfold sCk
  by_cases hok : dm.testBit (code&&&255) = true ∧ dm.testBit ((code>>>8)&&&255) = true ∧
      dm.testBit ((code>>>16)&&&255) = true ∧ dm.testBit ((code>>>24)&&&255) = true ∧
      dm.testBit ((code>>>32)&&&255) = true ∧ dm.testBit ((code>>>40)&&&255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha,hb,hc,hd,he,hf,hl⟩:=hok
    simp only [ha,hb,hc,hd,he,hf,hl,beq_self_eq_true,Bool.true_and]
    by_contra hbad
    have hsum:=(sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (e6b h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht:=Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1,ht.1.1.1.1.1.1.2,ht.1.1.1.1.1.2,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2⟩
def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length==s + 1 && pool.any (sCk dm y s zs)
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false:=by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [sCn h x]; simp
def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    (slack ≥ 1 &&
      (let w:=negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r:=ra.erase b
        [false,true].any fun conj =>
          let w:=if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))
theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys,RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a):=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length:=by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false:=by
    cases h : ws.contains (negD dm a) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true:=bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false=>simp [kept] at ht; simp [ht]
  | true=>simp [kept] at ht hh; simp [ht,show 2 ≤ s + 2 - ws.length by omega]
theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys,RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false:=by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true:=bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨conj,by cases conj <;> simp,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys,RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a):=by
      cases conj <;> simp [andD,orD,Nat.and_comm,Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj:=conj) (ka:=kb) (kb:=ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys,RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i && span f n (i + 1)
theorem sOk {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem rSp {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i : Nat) : Nat :=
  (T>>>(w * i))&&&(if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w : Nat) : Nat :=
  let x64:=(((w&&&4294967295) ^^^ seed) * 2654435761 +
            (((w>>>32)&&&4294967295) ^^^ seed) * 2246822519 +
            (((w>>>64)&&&4294967295) ^^^ seed) * 3266489917 +
            (((w>>>96)&&&4294967295) ^^^ seed) * 668265263 +
            (((w>>>128)&&&4294967295) ^^^ seed) * 374761393 +
            (((w>>>160)&&&4294967295) ^^^ seed) * 1274126177 +
            (((w>>>192)&&&4294967295) ^^^ seed) * 2869860233 +
            (((w>>>224)&&&4294967295) ^^^ seed) * 1640531527)&&&18446744073709551615
  let x:=(x64 ^^^ (x64>>>32))&&&4294967295
  let y:=((x ^^^ (x>>>16)) * 2246822519)&&&4294967295
  ((y ^^^ (y>>>13)) * 3266489917)&&&4294967295
def hz (seed : Nat) : List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + 2654435761 + hz seed t
def hk (seed : Nat) (zs : List Nat) : Nat:=hz seed zs&&&4294967295
def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))
def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (hA : Nat → Nat → Nat)
    (iH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i:=iH s h
  decide (i < N s) && (hA s i==h) && zs.isPerm (S s i)
def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    (slack ≥ 1 &&
      (let w:=negD dm a
       w != 0 && w != dm && !(dws.any (fun x=>x.1==w)) &&
         let dw:=(w,da.2.1 ^^^ mp,da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b:=db.1
      a ≤ b && (let r:=ra.erase db
        [false,true].any fun conj =>
          let w:=if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x=>x.1==w)) &&
            let dw:=if conj then (w,da.2.1&&&db.2.1,da.2.2&&&db.2.2)
                      else (w,da.2.1|||db.2.1,da.2.2|||db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))
theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hneg : ∀ a,(negD dm a,(dec a).2.1 ^^^ mp,(dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b,(dec a).2.1&&&(dec b).2.1,(dec a).2.2&&&(dec b).2.2)
       else (if c then andD dm a b else orD dm a b,(dec a).2.1|||(dec b).2.1,(dec a).2.2|||(dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs=>g (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l : List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hneg,hbin,List.map_cons]
theorem nextD_decor_eq {dm : Nat} (hd : dm&&&mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,pBt (pairs.map Prod.fst) w,pBt (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs=>g (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec,projBit_negD hd hr1,projBit_negD hd hr2,List.length_map]
  · intro c a b
    cases c <;> simp only [dec,↓reduceIte,Bool.false_eq_true,projBit_andD hr1,projBit_andD hr2,
      projBit_orD hr1,projBit_orD hr2]
def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp)&&&p.2 else p.1 ^^^ p.2
def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat:=(c.1 ^^^ x)|||c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x|||y))|||(c.2.1&&&(x ^^^ y))|||c.2.2
theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d:=(dw :: rest).length==s + 1
    ((cov3 mp d rest).1|||colB mp d dw.2==mp) = coversD mp s (dw :: rest):=by
  intro d
  have e : ∀ b : Bool,((cov3 mp b rest).1|||colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp b x.2) 0:=by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp b rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp b dw.2).testBit i)) =
        rest.any (fun x=>(colB mp b x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  have hf : ∀ b : Bool,(cov3 mp b rest).1|||colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x=>acc|||(if b then (x.2.1 ^^^ mp)&&&x.2.2 else x.2.1 ^^^ x.2.2)) 0:=by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length==s + 1
  · simpa only [Bool.false_eq_true,↓reduceIte] using congrArg (·==mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (·==mp) (hf true)
def nDc (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len:=dws.length
  let covF:=cov3 mp false dws
  let covT:=cov3 mp true dws
  let du0:=len==s + 1
  let du1:=len + 1==s + 1
  let db0:=len - 1==s + 1
  let db1:=len==s + 1
  let db2:=len + 1==s + 1
  dws.any fun da =>
    let a:=da.1
    (slack ≥ 1 &&
      (let pneg:=(da.2.1 ^^^ mp,da.2.2 ^^^ mp)
       let uok0:=(takeOne (if du0 then covT else covF) (colB mp du0 da.2)|||colB mp du0 pneg)==mp
       let uok1:=slack ≥ 2 && (((if du1 then covT.1 else covF.1)|||colB mp du1 pneg)==mp)
       (uok0 || uok1) &&
       (let w:=negD dm a
        w != 0 && w != dm && !(dws.any (fun x=>x.1==w)) &&
          let dw:=(w,pneg)
          let ra:=dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b:=db.1
      a ≤ b &&
        [false,true].any fun conj =>
          let pz:=if conj then (da.2.1&&&db.2.1,da.2.2&&&db.2.2)
                    else (da.2.1|||db.2.1,da.2.2|||db.2.2)
          let ok0:=(takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2)|||colB mp db0 pz)==mp
          let ok1a:=slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2)|||colB mp db1 pz)==mp)
          let ok1b:=slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2)|||colB mp db1 pz)==mp)
          let ok2:=slack ≥ 2 && (((if db2 then covT.1 else covF.1)|||colB mp db2 pz)==mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w:=if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x=>x.1==w)) &&
             let dw:=(w,pz)
             let r:=(dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))
theorem nDce (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nDc dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs=>coversD mp s dzs && g dzs):=by
  unfold nDc nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,hrest⟩
    refine ⟨da,hda,?_⟩
    rcases hrest with ⟨hsl,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩ | ⟨db,hdb,hab,conj,hcj,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    · left
      refine ⟨hsl,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
      set dw:=(negD dm da.1,da.2.1 ^^^ mp,da.2.2 ^^^ mp)
      set ra:=dws.erase da
      have hp : dws.Perm (da :: ra):=List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) da.2)|||colB mp (dws.length==s + 1) (da.2.1 ^^^ mp,da.2.2 ^^^ mp))==mp) =
          coversD mp s (dw :: ra):=by
        have hl : (dw :: ra).length = dws.length:=by simp [hp.length_eq]
        have hc : ∀ d,cov3 mp d dws = cov3 mp d (da :: ra):=fun d=>cov3_perm mp d hp
        have hc0:=cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hc0 ⊢
        · rw [hc false,takeOne_eq,hc0]
        · rw [hc true,takeOne_eq,hc0]
      have hcov1 :
          (((if dws.length + 1==s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1==s + 1) (da.2.1 ^^^ mp,da.2.2 ^^^ mp))==mp) =
          coversD mp s (dw :: da :: ra):=by
        have hl : (dw :: da :: ra).length = dws.length + 1:=by simp [hp.length_eq]
        have hc : ∀ d,cov3 mp d dws = cov3 mp d (da :: ra):=fun d=>cov3_perm mp d hp
        have hc1:=cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hc1 ⊢
        · rw [hc false,hc1]
        · rw [hc true,hc1]
      rcases hfx with ⟨hu0,hf0⟩ | ⟨⟨hsl2,hu1⟩,hf1⟩
      · left; exact ⟨hcov0 ▸ hu0,hf0⟩
      · right; exact ⟨hsl2,hcov1 ▸ hu1,hf1⟩
    · right
      refine ⟨db,hdb,hab,conj,hcj,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
      set pz:=if conj then (da.2.1&&&db.2.1,da.2.2&&&db.2.2) else (da.2.1|||db.2.1,da.2.2|||db.2.2)
      set w:=if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw:=(w,pz)
      have hdw : (if conj = true then (w,da.2.1&&&db.2.1,da.2.2&&&db.2.2)
                  else (w,da.2.1|||db.2.1,da.2.2|||db.2.2)) = dw:=by cases conj <;> rfl
      simp only [hdw]
      set ra:=dws.erase da
      set r:=ra.erase db
      have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d,cov3 mp d dws = cov3 mp d (da :: db :: r):=fun d=>cov3_perm mp d hp
      have hcov0:=cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1==s + 1) da.2) (colB mp (dws.length - 1==s + 1) db.2) |||
          colB mp (dws.length - 1==s + 1) pz)==mp) = coversD mp s (dw :: r):=by
        cases hd : (dws.length - 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov0 ⊢
        · rw [hc2 false,takeTwo_eq,hcov0]
        · rw [hc2 true,takeTwo_eq,hcov0]
      have hc_a : ∀ d,cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d=>cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a:=cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) db.2)|||colB mp (dws.length==s + 1) pz)==mp) = coversD mp s (dw :: da :: r):=by
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov1a ⊢
        · rw [hc_a false,takeOne_eq,hcov1a]
        · rw [hc_a true,takeOne_eq,hcov1a]
      have hcov1b:=cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) da.2)|||colB mp (dws.length==s + 1) pz)==mp) = coversD mp s (dw :: db :: r):=by
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov1b ⊢
        · rw [hc2 false,takeOne_eq,hcov1b]
        · rw [hc2 true,takeOne_eq,hcov1b]
      have hcov2:=cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1==s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1==s + 1) pz)==mp) = coversD mp s (dw :: da :: db :: r):=by
        cases hd : (dws.length + 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov2 ⊢
        · rw [hc2 false,hcov2]
        · rw [hc2 true,hcov2]
      rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0,hf0⟩
      · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a' ▸ hu1a,hf1a⟩⟩
      · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b' ▸ hu1b,hf1b⟩⟩
      · right; exact ⟨hsl2,hcov2' ▸ hu2,hf2⟩
  · rintro ⟨da,hda,hrest⟩
    refine ⟨da,hda,?_⟩
    rcases hrest with ⟨hsl,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩ | ⟨db,hdb,hab,conj,hcj,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    · left
      set dw:=(negD dm da.1,da.2.1 ^^^ mp,da.2.2 ^^^ mp)
      set ra:=dws.erase da
      have hp : dws.Perm (da :: ra):=List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) da.2)|||colB mp (dws.length==s + 1) (da.2.1 ^^^ mp,da.2.2 ^^^ mp))==mp) =
          coversD mp s (dw :: ra):=by
        have hl : (dw :: ra).length = dws.length:=by simp [hp.length_eq]
        have hc : ∀ d,cov3 mp d dws = cov3 mp d (da :: ra):=fun d=>cov3_perm mp d hp
        have hc0:=cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hc0 ⊢
        · rw [hc false,takeOne_eq,hc0]
        · rw [hc true,takeOne_eq,hc0]
      have hcov1 : (((if dws.length + 1==s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1==s + 1) (da.2.1 ^^^ mp,da.2.2 ^^^ mp))==mp) =
          coversD mp s (dw :: da :: ra):=by
        have hl : (dw :: da :: ra).length = dws.length + 1:=by simp [hp.length_eq]
        have hc : ∀ d,cov3 mp d dws = cov3 mp d (da :: ra):=fun d=>cov3_perm mp d hp
        have hc1:=cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hc1 ⊢
        · rw [hc false,hc1]
        · rw [hc true,hc1]
      rcases hfx with ⟨hc0,hg0⟩ | ⟨hsl2,hc1,hg1⟩
      · have hu0 : ((takeOne _ _|||_)==mp) = true:=hcov0.symm ▸ hc0
        exact ⟨hsl,Or.inl hu0,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl ⟨hu0,hg0⟩⟩
      · have hu1 : ((_|||_)==mp) = true:=hcov1.symm ▸ hc1
        exact ⟨hsl,Or.inr ⟨hsl2,hu1⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,hu1⟩,hg1⟩⟩
    · right
      refine ⟨db,hdb,hab,conj,hcj,?_⟩
      set pz:=if conj then (da.2.1&&&db.2.1,da.2.2&&&db.2.2) else (da.2.1|||db.2.1,da.2.2|||db.2.2)
      set w:=if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw:=(w,pz)
      have hdw : (if conj = true then (w,da.2.1&&&db.2.1,da.2.2&&&db.2.2)
                  else (w,da.2.1|||db.2.1,da.2.2|||db.2.2)) = dw:=by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra:=dws.erase da
      set r:=ra.erase db
      have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1:=by
        have:=hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d,cov3 mp d dws = cov3 mp d (da :: db :: r):=fun d=>cov3_perm mp d hp
      have hcov0:=cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1==s + 1) da.2) (colB mp (dws.length - 1==s + 1) db.2) |||
          colB mp (dws.length - 1==s + 1) pz)==mp) = coversD mp s (dw :: r):=by
        cases hd : (dws.length - 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov0 ⊢
        · rw [hc2 false,takeTwo_eq,hcov0]
        · rw [hc2 true,takeTwo_eq,hcov0]
      have hc_a : ∀ d,cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d=>cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a:=cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) db.2)|||colB mp (dws.length==s + 1) pz)==mp) = coversD mp s (dw :: da :: r):=by
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov1a ⊢
        · rw [hc_a false,takeOne_eq,hcov1a]
        · rw [hc_a true,takeOne_eq,hcov1a]
      have hcov1b:=cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length==s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length==s + 1) da.2)|||colB mp (dws.length==s + 1) pz)==mp) = coversD mp s (dw :: db :: r):=by
        cases hd : (dws.length==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov1b ⊢
        · rw [hc2 false,takeOne_eq,hcov1b]
        · rw [hc2 true,takeOne_eq,hcov1b]
      have hcov2:=cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1==s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1==s + 1) pz)==mp) = coversD mp s (dw :: da :: db :: r):=by
        cases hd : (dws.length + 1==s + 1) <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hcov2 ⊢
        · rw [hc2 false,hcov2]
        · rw [hc2 true,hcov2]
      rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
      · have u0 : ((takeTwo _ _ _|||_)==mp) = true:=hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
      · have u1a : ((takeOne _ _|||_)==mp) = true:=hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
      · have u1b : ((takeOne _ _|||_)==mp) = true:=hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
      · have u2 : ((_|||_)==mp) = true:=hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (hA iH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nDc dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs:=dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(cH s h cz) && !(foundH S N hA iH s h cz)))
theorem bAl {dm T : Nat} {pairs r1s r2s mp SD S N hA iH ori seed pool cH cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,pBt r1s w,pBt r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1 && dm.testBit p.2 && !(T&&&dm).testBit p.1 && (T&&&dm).testBit p.2) = true)
    (hr : ∀ {u ys},RunD dm (T&&&dm) u ys → RunD dm (T&&&dm) u (ori ys))
    (hcut : ∀ {u ys},cH u (hk seed ys) ys = true → ¬ RunD dm (T&&&dm) u ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar dm (T&&&dm) pairs r1s r2s mp SD S N hA iH ori seed pool cH s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD dm (T&&&dm) s (S s i):=by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb:=hc s hs i hi
    cases s with
    | zero=>simp [bar,zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T&&&dm) s pool zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(cH s h cz) && !(foundH S N hA iH s h cz))
      have hF (zs) (hz : RunD dm (T&&&dm) s zs) : F zs = true:=by
        have hcz:=hr hz
        have hcutf : cH s (hk seed (ori zs)) (ori zs) = false:=by
          cases h : cH s (hk seed (ori zs)) (ori zs) with
          | false=>rfl
          | true=>exact absurd hcz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,scr_no pool hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nDce,nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs=>coversD (maskP pairs.length) s (zs.map (fun w=>(w,pBt (pairs.map Prod.fst) w,pBt (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,pBt (pairs.map Prod.fst) w,pBt (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T&&&dm) s pool zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(cH s h cz) && !(foundH S N hA iH s h cz)))) = F:=by
        funext zs
        have hfst : (zs.map (fun w=>(w,pBt (pairs.map Prod.fst) w,pBt (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pMn (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (aMv ms)
    let h:=hk seed img
    if h < bestH then pMn seed orig rest img h else pMn seed orig rest best bestH
theorem pMnR {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms=>ms.all mOK && (aMv ms dm==dm) && (aMv ms Y==Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pMn seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pMn; dsimp only; split
    · exact pMnR seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pMnR seed orig h0 rest best bestH hok.2 hb
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i=>(w.map (·.testBit r)).getD i false):=by
  have hm : mask256.testBit r = true:=by simp [mask256_bit,hr]
  have hgd : ∀ i,(w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r:=by
    intro i; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? with | none=>simp | some v=>rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.all_cons,id_eq,andD,Nat.testBit_and,Nat.testBit_and,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.any_cons,id_eq,orD,Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    cases g.inputs with
    | nil=>simp [hm]
    | cons i l=>simp only [List.map_cons,List.headD_cons,negD,Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Bool.xor_true,hgd]
theorem eNb (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
theorem eNr (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat),NatReach mask256 roots p bank →
      (∀ v ∈ w,Avail mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail mask256 bank' v:=by
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by omega,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,binD mask256 false (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            Or.inr ⟨bank,_,_,false,rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr ⟨_,List.mem_cons_self,by simp [binD,andD,Nat.and_assoc,Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,binD mask256 true (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            Or.inr ⟨bank,_,_,true,rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [binD,orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i,l⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · refine ⟨p + 1,negD mask256 (w.getD i 0) :: bank,le_rfl,
            Or.inl ⟨bank,_,rfl,hr,hav_gd i⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]; exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2,bank2,by simp; omega,hr2,hsup2⟩
def x256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
theorem pBz (rs : List Nat) : pBt rs 0 = 0:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [pBt,List.foldr_cons,Nat.zero_testBit,Bool.false_eq_true,ite_false] at ih ⊢; rw [ih]; rfl
def gWD (bpb : Nat) (wD : Nat → Nat × Nat × Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0,_=>[]
  | n + 1,ids=>wD (fld ids bpb 0) :: gWD bpb wD n (ids>>>bpb)
def gWS (bpb : Nat) (wS : Nat → Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,ids=>wS (fld ids bpb 0) :: gWS bpb wS n (ids>>>bpb)
theorem gWe (bpb NW : Nat) (wA p1A p2A : Nat → Nat) (r1s r2s : List Nat)
    (hok : span (fun i=>(p1A i==pBt r1s (wA i)) && (p2A i==pBt r2s (wA i))) NW 0 = true)
    (n ids : Nat) :
    gWD bpb (fun i=>if i < NW then (wA i,p1A i,p2A i) else (0,0,0)) n ids =
      (gWS bpb (fun i=>if i < NW then wA i else 0) n ids).map (fun w=>(w,pBt r1s w,pBt r2s w)):=by
  have hwd : ∀ i,(if i < NW then (wA i,p1A i,p2A i) else (0,0,0)) =
      (let w:=if i < NW then wA i else 0; (w,pBt r1s w,pBt r2s w)):=by
    intro i; split
    · next hi =>
      have h:=sOk hok i (Nat.zero_le i) (by omega)
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      simp [h.1,h.2]
    · simp [pBz]
  induction n generalizing ids with
  | zero=>rfl
  | succ n ih=>unfold gWD gWS; simp only [List.map_cons]; rw [hwd (fld ids bpb 0),ih]
theorem dNC (dm goal : Nat) (roots : List Nat) (L cap rmin : Nat)
    (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (SS : Nat → Nat → List Nat)
    (NN : Nat → Nat) (hA iH : Nat → Nat → Nat) (sy : List (List (Nat × Nat)))
    (seed : Nat) (p6 : List Nat) (cH : Nat → Nat → List Nat → Bool)
    (hd : dm&&&mask256 = dm) (hncB : iCB dm goal = false)
    (hndR : (roots.map (·&&&dm)).Nodup) (hrlen : rmin + 1 = roots.length) (hle_cap : rmin ≤ cap) (hcap : cap + 1 = L)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd) (hmp : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (SS s j).map (fun w=>(w,pBt r1s w,pBt r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1 && dm.testBit p.2 && !(goal&&&dm).testBit p.1 && (goal&&&dm).testBit p.2) = true)
    (hsyms : sy.all (fun ms=>ms.all mOK && (aMv ms dm==dm) && (aMv ms (goal&&&dm)==goal&&&dm)) = true)
    (hcut : ∀ {u ys},cH u (hk seed ys) ys = true → ¬ RunD dm (goal&&&dm) u ys)
    (hchk : ∀ s ≤ cap,∀ i < NN s,bar dm (goal&&&dm) pairs r1s r2s mp SD SS NN hA iH (fun zs=>pMn seed zs sy zs (hk seed zs)) seed p6 cH s i = true)
    (hroot : span (fun s=>scr dm (goal&&&dm) s p6 (roots.map (·&&&dm)) || cH s (hk seed (pMn seed (roots.map (·&&&dm)) sy (roots.map (·&&&dm)) (hk seed (roots.map (·&&&dm))))) (pMn seed (roots.map (·&&&dm)) sy (roots.map (·&&&dm)) (hk seed (roots.map (·&&&dm)))) || found SS NN (fun s zs=>iH s (hk seed zs)) s (pMn seed (roots.map (·&&&dm)) sy (roots.map (·&&&dm)) (hk seed (roots.map (·&&&dm))))) (cap + 1 - rmin) rmin = true)
    (hprop : ∀ zs ∈ (roots.map (·&&&dm)).sublists,zs ≠ roots.map (·&&&dm) → uCv pairs zs = false) :
    Lower dm roots goal L:=by
  let ori:=fun zs=>pMn seed zs sy zs (hk seed zs)
  have hori : ∀ {u ys},RunD dm (goal&&&dm) u ys → RunD dm (goal&&&dm) u (ori ys):=fun h =>
    pMnR seed _ h sy _ (hk seed _) hsyms h
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dm goal:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncB; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=r2r hd hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&dm)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&dm)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndR)).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&dm)
  · subst heq
    have hmin : rmin ≤ s:=by have hl:=run_len hrun'; rw [List.length_map] at hl; omega
    have hr_sp:=sOk hroot s hmin (by omega)
    rw [scr_no p6 hrun',Bool.false_or,Bool.or_eq_true] at hr_sp
    rcases hr_sp with hcut_hit | hf
    · exact hcut hcut_hit (hori hrun')
    · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
      exact bAl hd hr1 hr2 hmp hSD hpairs hori hcut hchk s (by omega) _ hf.1 (Run.perm hf.2 (hori hrun'))
  · have hcov:=uCvo hd pairs hpairs hrun'
    have hbad:=hprop zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
def dD0:=0x55555555
def gD0:=0x44404000
def rD0:=[x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dD1:=0xaaaaaaaa
def gD1:=0xa8a0a000
def rD1:=[x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dD2:=0xff00ff00
def gD2:=0xec00e000
def rD2:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 4 0]
def dD3:=0xffff0000
def gD3:=0xece00000
def rD3:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0]
def dD4:=0x333300003333
def gD4:=0x222000002000
def rD4:=[x256.getD 0 0,x256.getD 2 0,x256.getD 3 0,x256.getD 5 0]
def dD5:=0xcccc0000cccc
def gD5:=0xc8800000c000
def rD5:=[x256.getD 0 0,x256.getD 2 0,x256.getD 3 0,x256.getD 5 0]
def dD6:=0xf0f00000f0f0
def gD6:=0xe0a00000e000
def rD6:=[x256.getD 0 0,x256.getD 1 0,x256.getD 3 0,x256.getD 5 0]
def dD7:=0xff000000ff00
def gD7:=0xea000000e000
def rD7:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 5 0]
def dD8:=0xffff00000000
def gD8:=0xeaa000000000
def rD8:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0]
def dD9:=0xaa00aa00aa00aa
def gD9:=0xa800a000a00000
def rD9:=[x256.getD 1 0,x256.getD 2 0,x256.getD 4 0,x256.getD 5 0]
def dD10:=0xcc00cc00cc00cc
def gD10:=0xc8008000c00000
def rD10:=[x256.getD 0 0,x256.getD 2 0,x256.getD 4 0,x256.getD 5 0]
def dD11:=0xf000f000f000f0
def gD11:=0xe000a000e00000
def rD11:=[x256.getD 0 0,x256.getD 1 0,x256.getD 4 0,x256.getD 5 0]
def dD12:=0xff000000ff0000
def gD12:=0xe8000000e00000
def rD12:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 5 0]
def dD13:=0xff00ff00000000
def gD13:=0xe800a000000000
def rD13:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 4 0]
def dD14:=0xa0a0a0a0a0a0a0a
def gD14:=0xa080a0008000000
def rD14:=[x256.getD 1 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD15:=0xc0c0c0c0c0c0c0c
def gD15:=0xc0808000c000000
def rD15:=[x256.getD 0 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD16:=0xf0f00000f0f0000
def gD16:=0xe0800000c000000
def rD16:=[x256.getD 0 0,x256.getD 1 0,x256.getD 3 0,x256.getD 5 0]
def dD17:=0xf0f0f0f00000000
def gD17:=0xe080a0000000000
def rD17:=[x256.getD 0 0,x256.getD 1 0,x256.getD 3 0,x256.getD 4 0]
def dD18:=0x2222222222222222
def gD18:=0x2220222020202000
def rD18:=[x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD19:=0x5555555500000000
def gD19:=0x4440400000000000
def rD19:=[x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dD20:=0x8888888888888888
def gD20:=0x8888888088808000
def rD20:=[x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD21:=0xaaaa0000aaaa0000
def gD21:=0xaaa80000a8a00000
def rD21:=[x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 5 0]
def dD22:=0xcccccccc00000000
def gD22:=0xccc8c88000000000
def rD22:=[x256.getD 0 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dD23:=0xffff000000000000
def gD23:=0xeee8000000000000
def rD23:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0]
def dD24:=0xffffffff
def gD24:=0xece0e000
def rD24:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dD25:=0xffff0000ffff
def gD25:=0xeaa00000e000
def rD25:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 5 0]
def dD26:=0xff00ff00ff00ff
def gD26:=0xe800a000e00000
def rD26:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 4 0,x256.getD 5 0]
def dD27:=0xf0f0f0f0f0f0f0f
def gD27:=0xe080a000c000000
def rD27:=[x256.getD 0 0,x256.getD 1 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD28:=0x3333333333333333
def gD28:=0x2220222020202000
def rD28:=[x256.getD 0 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD29:=0xaaaaaaaaaaaaaaaa
def gD29:=0xaaa8aaa0a8a0a000
def rD29:=[x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD30:=0xcccccccccccccccc
def gD30:=0xccc8c880ccc0c000
def rD30:=[x256.getD 0 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD31:=0xf0f0f0f0f0f0f0f0
def gD31:=0xe0e0e0a0e0e0e000
def rD31:=[x256.getD 0 0,x256.getD 1 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
def dD32:=0xff00ff00ff00ff00
def gD32:=0xee00ea00ec00e000
def rD32:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 4 0,x256.getD 5 0]
def dD33:=0xffff0000ffff0000
def gD33:=0xeee80000ece00000
def rD33:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 5 0]
def dD34:=0xffffffff00000000
def gD34:=0xeee8eaa000000000
def rD34:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0]
def dom_63:=0xffffffffffffffff
def goal_63:=0xeee8eaa0ece0e000
def roots_63:=[x256.getD 0 0,x256.getD 1 0,x256.getD 2 0,x256.getD 3 0,x256.getD 4 0,x256.getD 5 0]
namespace Q0
def prs : List (Nat × Nat):=[(6,14),(6,22),(10,14),(10,26),(12,14),(18,22),(18,26),(20,22),(24,26),(28,30)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD0.map (·&&&dD0)
def NN : Nat → Nat | 2=>3 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xb785869fa15ee6d942d88a8b
| 3,0=>0xd19f17d9ab502e104cc9d1c236a331fc
| 4,0=>0xd19f17d9
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x44444444000000005050505000000000550055000000000044440000000000005555000000000000440044000000000040404040
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x20200c203006141813
| 3,0,0=>0x4102864041030040414301408143034
| 4,0,0=>0x4102864
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x6f0000000000000293000000000000031c000000000000006000000000000003e0000000000000000c0000000000000003
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x3ff00000000000002b7000000000000035d00000000000003ea00000000000003ea000000000000035d00000000000002b7
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 7 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 7 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 7 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD0 (gD0&&&dD0) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 3 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 3 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD0 (gD0&&&dD0) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD0 rD0 gD0 5:=by
  refine dNC dD0 gD0 rD0 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 7 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q0
theorem lD0 : Lower dD0 rD0 gD0 5:=Q0.nC
namespace Q1
def prs : List (Nat × Nat):=[(5,13),(5,21),(7,15),(7,23),(9,13),(11,15),(11,27),(17,21),(19,23),(19,27),(25,27),(25,29)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD1.map (·&&&dD1)
def NN : Nat → Nat | 2=>2 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xf04641d507b697f2
| 3,0=>0xfe9e40cbe2f354c829f5571e0d0cfc94
| 4,0=>0x29f5571e
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x88880000000000008800880000000000a8a8a8a8000000008888888800000000aa00aa0000000000a8a8000000000000aaaa000000000000a800a80000000000a0a0a0a0
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x203006080803
| 3,0,0=>0x4103004041000740410005404100084
| 4,0,0=>0x4100054
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x3000000000000000060000000000000036f000000000000036c0000000000000c7000000000000003000000000000000f800000000000000060000000000000000f
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x74800000000000006640000000000000fff000000000000076c0000000000000e750000000000000fca0000000000000fca0000000000000e7500000000000009bf
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 9 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 9 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 9 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD1 (gD1&&&dD1) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 2 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD1 (gD1&&&dD1) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD1 rD1 gD1 5:=by
  refine dNC dD1 gD1 rD1 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 9 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q1
theorem lD1 : Lower dD1 rD1 gD1 5:=Q1.nC
namespace Q2
def prs : List (Nat × Nat):=[(9,13),(10,14),(10,26),(11,15),(11,27),(12,13),(12,14),(24,26),(25,27),(25,29),(28,29),(28,30)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD2.map (·&&&dD2)
def NN : Nat → Nat | 3=>1 | _=>0
def HT : Nat → Nat → Nat
| 3,0=>0xf9559d70
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000f000f00000000000cc00cc0000000000aa00aa00
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 3,0,0=>0x6080804
| _,_,_=>0
def sW : Nat → Nat | 3=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf800000000000000c60000000000000001e0000000000000319
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf940000000000000e6b00000000000009de0000000000000739
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 4 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 4 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 4 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD2 (gD2&&&dD2) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z3 : ∀ i,0 ≤ i → i < 1 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD2 (gD2&&&dD2) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD2 rD2 gD2 4:=by
  refine dNC dD2 gD2 rD2 4 3 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 4 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
end Q2
theorem lD2 : Lower dD2 rD2 gD2 4:=Q2.nC
namespace Q3
def prs : List (Nat × Nat):=[(17,21),(18,22),(18,26),(19,23),(19,27),(20,21),(20,22),(24,26),(25,27),(25,29),(28,29),(28,30)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD3.map (·&&&dD3)
def NN : Nat → Nat | 3=>1 | _=>0
def HT : Nat → Nat → Nat
| 3,0=>0xfa27a487
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000f0f0000000000000cccc000000000000aaaa0000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 3,0,0=>0x6080804
| _,_,_=>0
def sW : Nat → Nat | 3=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf800000000000000c60000000000000001e0000000000000319
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf940000000000000e6b00000000000009de0000000000000739
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 4 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 4 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 4 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD3 (gD3&&&dD3) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z3 : ∀ i,0 ≤ i → i < 1 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD3 (gD3&&&dD3) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD3 rD3 gD3 4:=by
  refine dNC dD3 gD3 rD3 4 3 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 4 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
end Q3
theorem lD3 : Lower dD3 rD3 gD3 4:=Q3.nC
namespace Q4
def prs : List (Nat × Nat):=[(5,13),(5,37),(9,13),(9,41),(12,13),(33,37),(33,41),(36,37),(40,41),(44,45)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD4.map (·&&&dD4)
def NN : Nat → Nat | 2=>3 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xcbf818c95d7af4103ad0c92f
| 3,0=>0xee8b3c4ee359f7bc74dcd3030604229d
| 4,0=>0xee8b3c4e
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x222200002222000030300000303000003300000033000000222200000000000033330000000000002200000022000000202000002020
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x20200c203006141813
| 3,0,0=>0x4102864041430140814303404103004
| 4,0,0=>0x4102864
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x6f0000000000000293000000000000031c000000000000006000000000000003e0000000000000000c0000000000000003
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x3ff00000000000002b7000000000000035d00000000000003ea00000000000003ea000000000000035d00000000000002b7
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 7 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 7 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 7 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD4 (gD4&&&dD4) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 3 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 3 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD4 (gD4&&&dD4) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD4 rD4 gD4 5:=by
  refine dNC dD4 gD4 rD4 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 7 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q4
theorem lD4 : Lower dD4 rD4 gD4 5:=Q4.nC
namespace Q5
def prs : List (Nat × Nat):=[(6,14),(7,15),(7,39),(10,14),(11,15),(11,43),(35,39),(35,43),(38,39),(38,46),(42,43),(42,46)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD5.map (·&&&dD5)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x98e2aba9
| 3,0=>0xbd5c9f76a61487f098e2aba9147e6ba8
| 4,0=>0xa61487f0
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xcccc0000000000008888000088880000cc000000cc000000c0c00000c0c00000888800000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x4041804080808340008080308080804
| 4,0,0=>0x8080834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000000f60000000000000c38000000000000030700000000000000c0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe400000000000005f60000000000000ebb0000000000000b5f00000000000005e4
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD5 (gD5&&&dD5) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD5 (gD5&&&dD5) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD5 rD5 gD5 5:=by
  refine dNC dD5 gD5 rD5 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q5
theorem lD5 : Lower dD5 rD5 gD5 5:=Q5.nC
namespace Q6
def prs : List (Nat × Nat):=[(5,13),(5,37),(6,14),(7,15),(7,39),(12,13),(12,14),(36,37),(38,39),(38,46),(44,45),(44,46)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD6.map (·&&&dD6)
def NN : Nat → Nat | 3=>1 | _=>0
def HT : Nat → Nat → Nat
| 3,0=>0xc489b486
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf0f0000000000000f0000000f0000000c0c00000c0c00000a0a00000a0a0
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 3,0,0=>0x6080804
| _,_,_=>0
def sW : Nat → Nat | 3=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf800000000000000c60000000000000031c000000000000001b
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf920000000000000e6d0000000000000b5c00000000000005bb
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 4 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 4 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 4 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD6 (gD6&&&dD6) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z3 : ∀ i,0 ≤ i → i < 1 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD6 (gD6&&&dD6) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD6 rD6 gD6 4:=by
  refine dNC dD6 gD6 rD6 4 3 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 4 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
end Q6
theorem lD6 : Lower dD6 rD6 gD6 4:=Q6.nC
namespace Q7
def prs : List (Nat × Nat):=[(9,13),(9,41),(10,14),(11,15),(11,43),(12,13),(12,14),(40,41),(42,43),(42,46),(44,45),(44,46)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD7.map (·&&&dD7)
def NN : Nat → Nat | 3=>1 | _=>0
def HT : Nat → Nat → Nat
| 3,0=>0xe4cd7c4d
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000f0000000f0000000cc000000cc000000aa000000aa00
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 3,0,0=>0x6080804
| _,_,_=>0
def sW : Nat → Nat | 3=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf800000000000000c60000000000000031c000000000000001b
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf920000000000000e6d0000000000000b5c00000000000005bb
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 4 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 4 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 4 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD7 (gD7&&&dD7) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z3 : ∀ i,0 ≤ i → i < 1 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD7 (gD7&&&dD7) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD7 rD7 gD7 4:=by
  refine dNC dD7 gD7 rD7 4 3 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 4 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
end Q7
theorem lD7 : Lower dD7 rD7 gD7 4:=Q7.nC
namespace Q8
def prs : List (Nat × Nat):=[(33,37),(33,41),(35,39),(35,43),(36,37),(38,39),(38,46),(40,41),(42,43),(42,46),(44,45),(44,46)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD8.map (·&&&dD8)
def NN : Nat → Nat | 2=>2 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x1c8e286217c510cf
| 3,0=>0xe8c9b625dd0f8f828fac3a2b8b6f19bd
| 4,0=>0x8b6f19bd
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xcc00000000000000c0c0000000000000eeee000000000000cccc000000000000f0f0000000000000ee00000000000000ff00000000000000e0e0000000000000aaaa00000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x101006101803
| 3,0,0=>0x4104004041030040410380404102804
| 4,0,0=>0x4102804
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x3000000000000000060000000000000036f000000000000036c0000000000000c7000000000000003000000000000000f800000000000000060000000000000000f
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xb480000000000000a640000000000000fff0000000000000b6c0000000000000e750000000000000fca0000000000000fca0000000000000e7500000000000005bf
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 9 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 9 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 9 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD8 (gD8&&&dD8) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 2 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD8 (gD8&&&dD8) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD8 rD8 gD8 5:=by
  refine dNC dD8 gD8 rD8 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 9 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q8
theorem lD8 : Lower dD8 rD8 gD8 5:=Q8.nC
namespace Q9
def prs : List (Nat × Nat):=[(5,21),(5,37),(7,23),(7,39),(17,21),(19,23),(19,51),(33,37),(35,39),(35,51),(49,51),(49,53)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD9.map (·&&&dD9)
def NN : Nat → Nat | 2=>2 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xdde5749cb7cfca4c
| 3,0=>0xdf3369144dd929e11fd3442014d982c5
| 4,0=>0x4dd929e1
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x88008800000000008800000088000000a800a800a800a8008800880088008800aa000000aa000000a800a80000000000aa00aa0000000000a8000000a8000000a000a000a000a0
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x203006080803
| 3,0,0=>0x4100074041000540410008404103004
| 4,0,0=>0x4100054
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x3000000000000000060000000000000036f000000000000036c0000000000000c7000000000000003000000000000000f800000000000000060000000000000000f
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x74800000000000006640000000000000fff000000000000076c0000000000000e750000000000000fca0000000000000fca0000000000000e7500000000000009bf
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 9 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 9 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 9 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD9 (gD9&&&dD9) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 2 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD9 (gD9&&&dD9) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD9 rD9 gD9 5:=by
  refine dNC dD9 gD9 rD9 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 9 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q9
theorem lD9 : Lower dD9 rD9 gD9 5:=Q9.nC
namespace Q10
def prs : List (Nat × Nat):=[(6,22),(7,23),(7,39),(18,22),(19,23),(19,51),(35,39),(35,51),(38,39),(38,54),(50,51),(50,54)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD10.map (·&&&dD10)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x618d9016
| 3,0=>0xd4930f76a68d29b5618d9016482d05c8
| 4,0=>0xd4930f76
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xcc00cc00000000008800880088008800cc000000cc000000c000c000c000c00088008800000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x8080834080808040008080304041804
| 4,0,0=>0x8080834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000000f60000000000000c38000000000000030700000000000000c0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe400000000000005f60000000000000ebb0000000000000b5f00000000000005e4
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD10 (gD10&&&dD10) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD10 (gD10&&&dD10) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD10 rD10 gD10 5:=by
  refine dNC dD10 gD10 rD10 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q10
theorem lD10 : Lower dD10 rD10 gD10 5:=Q10.nC
namespace Q11
def prs : List (Nat × Nat):=[(5,21),(5,37),(6,22),(7,23),(7,39),(20,21),(20,22),(36,37),(38,39),(38,54),(52,53),(52,54)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD11.map (·&&&dD11)
def NN : Nat → Nat | 3=>1 | _=>0
def HT : Nat → Nat → Nat
| 3,0=>0x95a2aef0
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf000f00000000000f0000000f0000000c000c000c000c000a000a000a000a0
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 3,0,0=>0x6080804
| _,_,_=>0
def sW : Nat → Nat | 3=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf800000000000000c60000000000000031c000000000000001b
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf920000000000000e6d0000000000000b5c00000000000005bb
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 4 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 4 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 4 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD11 (gD11&&&dD11) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z3 : ∀ i,0 ≤ i → i < 1 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD11 (gD11&&&dD11) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD11 rD11 gD11 4:=by
  refine dNC dD11 gD11 rD11 4 3 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 4 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
end Q11
theorem lD11 : Lower dD11 rD11 gD11 4:=Q11.nC
namespace Q12
def prs : List (Nat × Nat):=[(17,21),(18,22),(19,23),(19,51),(20,21),(20,22),(49,51),(49,53),(50,51),(50,54),(52,53),(52,54)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD12.map (·&&&dD12)
def NN : Nat → Nat | 2=>2 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xded96784a3673c06
| 3,0=>0x9356325075004dd32f9752dd2eac7849
| 4,0=>0x93563250
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff000000f0000000cc00000000000000aa00000000000000ff00000000000000cc000000c0000000aa000000aa000000f0000000f0000000cc000000cc000000aa000000a00000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x101006082033
| 3,0,0=>0xa080834040438340404186410080834
| 4,0,0=>0xa080834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xff0000000000000030000000000000000c00000000000000fc0000000000000030000000000000000cd0000000000000c30000000000000030e00000000000000c0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfff0000000000000b4800000000000005c80000000000000fc80000000000000b6e00000000000005dd0000000000000eb70000000000000b6e00000000000005dd
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 9 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 9 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 9 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD12 (gD12&&&dD12) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 2 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD12 (gD12&&&dD12) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD12 rD12 gD12 5:=by
  refine dNC dD12 gD12 rD12 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 9 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q12
theorem lD12 : Lower dD12 rD12 gD12 5:=Q12.nC
namespace Q13
def prs : List (Nat × Nat):=[(33,37),(35,39),(35,51),(36,37),(38,39),(38,54),(49,51),(49,53),(50,51),(50,54),(52,53),(52,54)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD13.map (·&&&dD13)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x8ad3204d
| 3,0=>0xee289e69e84da518cfd2b9ec8ad3204d
| 4,0=>0xee289e69
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000cc00cc0000000000f000f00000000000cc00000000000000aa00aa00000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x808180408080804040c080400080803
| 4,0,0=>0x8081804
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000003360000000000000c38000000000000030000000000000000c7
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe40000000000000b760000000000000ebb0000000000000b6400000000000005df
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD13 (gD13&&&dD13) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD13 (gD13&&&dD13) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD13 rD13 gD13 5:=by
  refine dNC dD13 gD13 rD13 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q13
theorem lD13 : Lower dD13 rD13 gD13 5:=Q13.nC
namespace Q14
def prs : List (Nat × Nat):=[(9,41),(11,27),(11,43),(19,27),(19,51),(25,27),(25,57),(33,41),(35,43),(35,51),(49,51),(49,57)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD14.map (·&&&dD14)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x9be4bc60
| 3,0=>0xc82885679be4bc605f6bc6d94f47314d
| 4,0=>0x4f47314d
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xa0a00000a0a000008080808080808080a0a0a0a000000000a000a000a000a000808000008080000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x4100804000808030404180404100834
| 4,0,0=>0x4100834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xc78000000000000031e0000000000000f8000000000000000670000000000000018
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xe7a000000000000073e0000000000000fd500000000000009ef000000000000063a
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD14 (gD14&&&dD14) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD14 (gD14&&&dD14) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD14 rD14 gD14 5:=by
  refine dNC dD14 gD14 rD14 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q14
theorem lD14 : Lower dD14 rD14 gD14 5:=Q14.nC
namespace Q15
def prs : List (Nat × Nat):=[(10,26),(11,27),(11,43),(18,26),(19,27),(19,51),(35,43),(35,51),(42,43),(42,58),(50,51),(50,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD15.map (·&&&dD15)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x5aea1452
| 3,0=>0xdfa69cc65aea145249731d031e711ecb
| 4,0=>0x49731d03
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xc0c0c0c0000000008080808080808080c0c00000c0c00000c000c000c000c000808080800000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x8080804000808030808083404041804
| 4,0,0=>0x8080834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000000f60000000000000c38000000000000030700000000000000c0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe400000000000005f60000000000000ebb0000000000000b5f00000000000005e4
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD15 (gD15&&&dD15) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD15 (gD15&&&dD15) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD15 rD15 gD15 5:=by
  refine dNC dD15 gD15 rD15 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q15
theorem lD15 : Lower dD15 rD15 gD15 5:=Q15.nC
namespace Q16
def prs : List (Nat × Nat):=[(18,26),(19,27),(19,51),(24,26),(25,27),(25,57),(49,51),(49,57),(50,51),(50,58),(56,57),(56,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD16.map (·&&&dD16)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x839f6c1f
| 3,0=>0xafe33526a632c058839f6c1f6106c0dc
| 4,0=>0x6106c0dc
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf0f0000000000000a0a00000a0a00000f0000000f0000000c0c00000c0c00000a0a000000000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x4041804080808040008080308080834
| 4,0,0=>0x8080834
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000000f60000000000000c38000000000000030700000000000000c0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe400000000000005f60000000000000ebb0000000000000b5f00000000000005e4
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD16 (gD16&&&dD16) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD16 (gD16&&&dD16) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD16 rD16 gD16 5:=by
  refine dNC dD16 gD16 rD16 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q16
theorem lD16 : Lower dD16 rD16 gD16 5:=Q16.nC
namespace Q17
def prs : List (Nat × Nat):=[(33,41),(35,43),(35,51),(40,41),(42,43),(42,58),(49,51),(49,57),(50,51),(50,58),(56,57),(56,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD17.map (·&&&dD17)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x4bf261ea
| 3,0=>0xd0aeea5e6e85b6234bf261ea481290c1
| 4,0=>0x481290c1
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf0f0000000000000c0c0c0c000000000f000f00000000000c0c0000000000000a0a0a0a00000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x40c0804080808040008080308081804
| 4,0,0=>0x8081804
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfc000000000000003360000000000000c38000000000000030000000000000000c7
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xfe40000000000000b760000000000000ebb0000000000000b6400000000000005df
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD17 (gD17&&&dD17) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD17 (gD17&&&dD17) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD17 rD17 gD17 5:=by
  refine dNC dD17 gD17 rD17 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q17
theorem lD17 : Lower dD17 rD17 gD17 5:=Q17.nC
namespace Q18
def prs : List (Nat × Nat):=[(5,13),(5,21),(5,37),(9,13),(9,41),(17,21),(25,29),(25,57),(33,37),(33,41),(49,53),(49,57)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD18.map (·&&&dD18)
def NN : Nat → Nat | 2=>2 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x21759b2f0a642794
| 3,0=>0xbb0ca9036da73ce75ad573c504eccf58
| 4,0=>0x6da73ce7
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x222222222222000022222200222222002020000020200000222200002222000022222222202000002200220022002200222222220000000022202200222022002020202020202020
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x203006080803
| 3,0,0=>0x40c006404141804041c180410081804
| 4,0,0=>0x4141804
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xfe00000000000000cf800000000000000000000000000000ce00000000000000f0000000000000000d80000000000000f0000000000000000d80000000000000007
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xff60000000000000efb00000000000004620000000000000ce20000000000000ff60000000000000ad90000000000000f940000000000000efb000000000000056f
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 9 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 9 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 9 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD18 (gD18&&&dD18) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 2 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 2 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD18 (gD18&&&dD18) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD18 rD18 gD18 5:=by
  refine dNC dD18 gD18 rD18 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 9 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q18
theorem lD18 : Lower dD18 rD18 gD18 5:=Q18.nC
namespace Q19
def prs : List (Nat × Nat):=[(38,46),(38,54),(42,46),(42,58),(44,46),(50,54),(50,58),(52,54),(56,58),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD19.map (·&&&dD19)
def NN : Nat → Nat | 2=>3 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xdb63fb1d7de9b913697e1a9e
| 3,0=>0xe0257e22a71908fe92ad6a893533287f
| 4,0=>0xe0257e22
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x4444444400000000505050500000000055005500000000004444000000000000555500000000000044004400000000004040404000000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x20200c283026101803
| 3,0,0=>0x4102864041430140410300408143034
| 4,0,0=>0x4102864
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x6f0000000000000293000000000000031c000000000000006000000000000003e0000000000000000c0000000000000003
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x3ff00000000000002b7000000000000035d00000000000003ea00000000000003ea000000000000035d00000000000002b7
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 7 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 7 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 7 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD19 (gD19&&&dD19) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 3 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 3 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD19 (gD19&&&dD19) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD19 rD19 gD19 5:=by
  refine dNC dD19 gD19 rD19 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 7 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q19
theorem lD19 : Lower dD19 rD19 gD19 5:=Q19.nC
namespace Q20
def prs : List (Nat × Nat):=[(7,15),(7,23),(7,39),(11,15),(11,27),(11,43),(19,23),(19,27),(19,51),(35,39),(35,43),(35,51)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD20.map (·&&&dD20)
def NN : Nat → Nat | 2=>42 | 3=>145 | 4=>149 | 5=>21 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xfc44b639fb40ec28f7dc30def1f67161f0898346ec63357fe86529e3e836ef4de6af0b69e40a0c61e0e97babd49ca409d36183d5ceb1dbb5c9888824c1398a7ab65899d7b41be537b1c9633aae45920aa96d21bb9fbd48519a0de6369397905a78226ee074372cac73ac92606fca24d16f1556f16928554a5f2a2b105dde289357185e9935a0c316353ae0fc3070b7ea2cc3871f200a514d13c506d113098f8001330e2c009dfb59
| 3,0=>0x707d61446ea955a66b45664c69ecba796928554a6641282e65348633629f72f75fd91f4f5f9ff7385eeb29585ad10e0157185e995692a79d55fa4bd352915056508f7c46506b48a549a72f8146bb6f3b45b1a473454d758f44c2db43414431c33a3e9e2d399dc9f83800616a35b9565935a0c31633d19e2030472cb52f747d082f208f862f17e0c32e9ec7ee2d91ee742c7d65472b2448fe282ea77c27ed10c1278b408724fe280624c6813d243b47c52384a2571f905f331f5160ee1eea647c1e837af51c283ff81b8ea0fe1919751b174fcfa914713a7214193abc13e6a02613cc121310267c340f897f0e0900f89706b70bf905982aae02338a3e017a3e48
| 3,1=>0xd70b0338d5dad0dcd4c9e61dd49ca409d36183d5d2ee8118d22095c4ce13c1b6ccd8a182cc9a613ecbf13654cb418f3fcae1eb10c870013cc504354bc4727670b95e5a8bb8c413c4b8b8382bb65899d7b6202a86ae45920aab051b77a9b918faa96d21bba8313516a7d0b2eaa7bcafb7a6434f3fa5b2ececa58c360ea477ccb8a3cd7a9da342dd23a2e43f689e1b647197f4313c94e3ad829397905a92307f2790d748fc906b88e18f2ed0318e9195428e4cdedc8de20a228d0eae0789e3b89d887a193e87e7a295876ee2ba84fc44d6822fbf04817bb37d80c2d0e97f5bdaed7d702e79789e7786778805957787862976e9631874d6b1cf74372cac73ac9260
| 3,2=>0xfda453a1f92e7721f9021c60f7526c5ff1f67161f1f2e197ef052a31eb6d8f0ee751ac3ce6807774e4269bffe219da9ae18f404ee0d20d12dc3907e6db49d48dd8aa2244
| 4,0=>0x70d9186d7016382c6c025c356b8df9c969320007675d589064ac84366144f937604519145fc23aae5e36703a5ce7d81f5ca3a91f5b1b38b3595154ef58a94edf5620ef6851731b1550a3d729506b48a54ef77b9b4d23c80f4acba1874a3b60904a126050467e6e834444154e42526e273ef2582636b70a3a35b956593394e9cf3264ac802f68ddf72f1edc312e4e7ecf2a3a68c12a39d5fe27ed10c125b9342720a4d6841f0f8a301eea647c1e862c7f1c5337ae1b105df61a344fe41919751b188880d2186182291521bfff151280d714137a03129092c811b0288b10267c340f8cab2b0f2546c00bfe125f089213af07c0d3cc0493289203acf86402338a3e
| 4,1=>0xd8725e64d5f3641fd0a7df79cb266582ca82c941ca44c004c8c2e661c4727670c3627690c2c4537fc28cc7e8bf4997f6bf247242be93ef82bdcb3c17bcc00208bc7033a5bb1761a6ba84460db8a0db2bb867f51fb82c432fb5a4361cb4f661c9b4101a1fb3bdeffab361b66db1e855f5b1972acaaf23b21faa800cc7a9068718a899e62ba5a8c5aca4055fb6a3cd7a9da059daff9ed0deeb9e1b64719d44984a9ca3c0269c312cbd9905c6f5961921a695cfbeaf950b63cf94e3ad8292a65a3c9143b2358f3f37f78f2ed0318e5acb2f86a4d76d83db51d1838a9b7e8247fb77822fbf04817bb37d7af2d12a7a463d7178ee2c77753d377774b3e6bb74870ef2
| 4,2=>0xfe1f8886fd241611fa9c8abff92e7721f90359a4f80cdb35f0a5566bf0126cf2ef052a31e96f3a6ee751ac3ce68051b3e2ba9167e2220014e13cc517e0d20d12dcf34a5cdb09c098da492abfd9a85c92d8aa2244
| 5,0=>0xfe1f8886fd241611e96f3a6ee2220014db09c098d9a85c92d8aa2244d0a7df79bf4997f6b361b66daf23b21f9c312cbd9905c6f574870ef26144f9375620ef684acba1872e4e7ecf1f0f8a30089213af03acf864
| 6,0=>0xd8aa2244
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0x88888080888080808880888088808800888888808800880088888800888088008888808088888000888888888080800088888880888800008888880088888000888888888880000088888888880080008888880088008800888888888888000088888080808080808888880088880000888888888800880088808880808080808888888888000000808080808080808088888800888888008880808088808080888880808888000088888888808080808880888088008800888888888080000088008800880088008888808088888080888088008880880088888888800080008888000088880000888888880000000088888000888880008880888088808880
| 0,1=>0x88008800880000008888880000000000888800008800000008080000888800000800080088008800888088008800880008088888000000000800880008008800880088008800800080808080808000008888808000000000888800008080000088888000888800008888888880000000088808880000000008880000088800008888000088800000888888800000000080808080800080008080800080808000888088800000000088008800800080008880000088800000880080008800800088880000000000008800880000000000880000008800000080808080000000008080000080800000800080008000800088808880888080808888888080808080
| 0,2=>0x808080808080808088888888000088880000000088888888000088880000880000008800880088888800888800008080000080808080888880808888008800880000000088888888008800880088000000880000888800888888008800800080008000808088808880888088080808080000000088888888080808080808000008080000888808088888080808000800080008008808880888088808000000008888888800008888000088880088008800880088080808080808080800008800880088000000808080808080008800008888000000800080808080808880808080808080008888880000000000808080008080808080808080808000
| 0,3=>0x88888888888800000000000088880088008888888888000000000088008888000000000000000088888800888888888888888888880000000088000000880808080888888888000000000808080880800000000000000808888808088888888888888888808000000808000008088000800000000000800000008000000008880888088808888888888888808880888888808888888000080008000800080000000088880000888800008888888800000000880088008800880088888888
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80c0194401cca1f0e6203073224881913238c78d1c64490e30470318a1624c88342608d803228019971a38c1063c63c68c3
| 2,0,1=>0x101829942a38c50b0e60869f32874719a0600c88320610080322607194261cc1060a6683073285499820200c118006281893
| 2,0,2=>0xb860e6581803147419821a30cb0d1c650e0e30435098a321cc5033c628d873
| 3,0,0=>0x40c0284284c38e404182a34040438e4041828e4140c48740419a074080c0074043540e4100c38e4080c0224040c7384220890e4220d50e4040c8074040400e4
| 3,0,1=>0x40dd0e4224818e4040c73b41e3528e428d438e4041c73c41e0868e4140c3a44061c74242228180404bc38e4220c80e404343004040c7474040c3c44043528e4
| 3,0,2=>0x1e3418e4040c28e404182874340c38e4061c73141408189408081804142c38e410083074080438e4224930e4040c48e4004490e30404007404cc38e404040224
| 3,0,3=>0x41c7304220d58e428f438e4061c739400203073040c3c64040e187410181874043460e404801874047c187414d41874003c68e3220c8074040c3c04140c3ad4
| 3,0,4=>0x640c38e4100c28e422081904140c4a44040c6074044838e42c0c38e428089874140c3b64040d087404194874284468e422f818e4285438e40028189300101803
| 3,0,5=>0x4183a342e0c38e404181854044c187404183b64042c38e400080803043460741e0c60740435f8e4220d30e4040c02d4043548e45c0c38e40404180404549834
| 3,0,6=>0x47418e428283074220c826400441903040db8e40050987304488074046438e400083053040cf0e4040c3c14284c1874284d38742808a8e4046c38e414085874
| 3,0,7=>0x101838e4224838e4220df8e40050a8e30028587328f838e4041c7454285418e4142c1874285538e4040c02a428d038e40435e8e40434625404183ac4045418e4
| 3,0,8=>0x80c38e4140d58741e3438e4000868c3042c48e4040c0224043418c41e0c38e4040c02c4142c3a44140c48e4080c00e4289c38e4047018e410183a34040c38e4
| 3,0,9=>0x46038e4
| 4,0,0=>0x40c38eeea086834a396b02061c7282061c74f5040c38e5aa080830e3941060e391a80100c38e4040c38ee8a081871dd94113061c7280061c74b428441871ca081900e9940020e3a5200040c8074
| 4,0,1=>0x40c38ea2a441874c394162061c7280040c3c84040c38ee0a081871d91400a061d2202061c75b5040c3bf1ca001031d2500021a94720206a438e504d41871cb701030e396802061c7280040438e4
| 4,0,2=>0x14081871ca08187543941030e3aaa80040c28e4000c749968081871d6541030e391a82061c75350008749948081891c914165061c7282061c76f5040c38e6ca081871d7d4002062472000e3a54b4
| 4,0,3=>0x14081800ea081900e3941030e396282061c75d5040c3d81ca4410d06394115061c7282060038e522081a61ca505030e3940030f225a0206007225cc081871ca081bd0e3940020f22520206303a55
| 4,0,4=>0x40c38eaea081800e89401106987202160c38e5e2081871ca089074c3941030e3baa88061c7235000818c0e8001120e390112061c7294041838e5040c38e9aa081871db1400207224a02061c7225
| 4,0,5=>0x14083030ea085871c9141030ea0728004183a34040c38ed2a081871dc94002260c3a020c0c3a35040c38ecea081871d214106061c7282260d3875140c38e48a101871c894002161c7202061c7615
| 4,0,6=>0x4541a71ca081b40e394103561c7282061ef0e51e081871ca081871da94154061c7282021c722505381871ca08303001d4a02061c7294049c38e5d6081871ca081874a39488a061c72821a1838e5
| 4,0,7=>0x40c38edaa081890e3941034e1c7282061e90e504341801ca101030e3941030fcc7280045418e428086871ca09f030e3941030a391a82061c749504343a51ca081871da147830e947282061c7635
| 4,0,8=>0x40c38edca081850e394103181c7280040c0224040c38e48a007830e39088206007282076838e504341871ca201030e3940144e1c7202078038e5040c3a61ca501a70e3941030e3a5a80040c38e4
| 4,0,9=>0x11040c38e5040c38e94a081cc0e394004061c720a040c3a45
| 5,0,0=>0x40c38e96a001030e3901034e1c7282061c749528081871ca081874a3941030e3a42820c0c38e5040c38e44a081800e394502061c7282061c72350008187908001031d2500030e3a5a00041c74a4
| 5,0,1=>0x11040c38e5040c38e94a081871c91410d061c7282061d30e5
| 6,0,0=>0x40c38e4
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>39 | 5=>39 | 6=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x700000000000000380000000000000038000000000000003800000000000001c00000000000000e0000000000000001c000000000000001c00000000000000e000000000000000e0000000000000000380000000000000fc0000000000000000700000000000001c00000000000000e3800000000000000070000000000000e00000000000000000700000000000001f8000000000000000700000000000001c00000000000000e0700000000000000380000000000000e00000000000000003800000000000001c700000000000000380000000000000e0000000000000001c00000000000000e0000000000000001c0000000000000003f
| 0,1=>0x1c0000000000000003800000000000000380000000000000e000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000e000000000000000e0000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000007
| 0,2=>0x700000000000001ff0000000000000e000000000000000e3f00000000000000380000000000000e3f00000000000000070000000000000e3f0000000000000e000000000000000fc700000000000001c00000000000000fc700000000000000070000000000000fc70000000000000e000000000000000ff800000000000001c00000000000000ff800000000000000380000000000000ff800000000000001ff0000000000000e3f0000000000000fc70000000000000ff80000000000000038000000000000000700000000000001c0000000000000000700000000000000070000000000000e0000000000000000070000000000000000
| 0,3=>0xfff000000000000003f0000000000000fff00000000000001c700000000000000000000000000000fff0000000000000ff80000000000000e070000000000000fff00000000000001f800000000000000000000000000000fff0000000000000fc70000000000000e38000000000000000000000000000000000000000000000fff0000000000000e3f00000000000001ff0000000000000fc000000000000001c000000000000001ff000000000000003800000000000001ff
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xbdf00000000000006ff0000000000000fbd0000000000000dfb0000000000000bdf0000000000000f6f0000000000000ff60000000000000dfb0000000000000ff60000000000000fbd0000000000000db90000000000000ff60000000000000b4f0000000000000df20000000000000fbd000000000000066f0000000000000fb4000000000000024f0000000000000dfb00000000000002df0000000000000bd60000000000000f6f00000000000006bd0000000000000f6600000000000004b90000000000000bdf00000000000004fb0000000000000f2d00000000000009d20000000000000f2400000000000009db00000000000006ff
| 0,1=>0x4b00000000000000d20000000000000099000000000000009d200000000000004b900000000000004b90000000000000f2400000000000004b900000000000004b900000000000002460000000000000b04000000000000094200000000000009d20000000000000f240000000000000f2400000000000009d200000000000009d20000000000000f24000000000000020d000000000000004b0000000000000624000000000000042900000000000000d2000000000000009900000000000009000000000000000420000000000000009000000000000002040000000000000042000000000000000900000000000006ff0000000000000f6f
| 0,2=>0x4b00000000000002df00000000000006240000000000000f2d000000000000042900000000000006bd000000000000020d000000000000066f0000000000000b040000000000000f6600000000000009420000000000000bd600000000000002460000000000000b4f0000000000000d200000000000000fb400000000000009900000000000000df200000000000004b00000000000000db900000000000000db000000000000062d0000000000000b460000000000000db000000000000004b9000000000000024f00000000000009d2000000000000024f000000000000024f0000000000000f24000000000000024f000000000000024f
| 0,3=>0x6ff00000000000000090000000000000bdf000000000000004200000000000000000000000000000f6f0000000000000fff00000000000002040000000000000dfb000000000000009000000000000000000000000000000fbd0000000000000fff0000000000000420000000000000000000000000000000000000000000000ff60000000000000fff0000000000000fff000000000000090000000000000000d200000000000009db000000000000009900000000000004fb
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 120 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 120 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 120 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 10 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD20 (gD20&&&dD20) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 42 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 42 0 = true)
theorem z3_0 : ∀ i,0 ≤ i → i < 64 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 64 0 = true)
theorem z3_64 : ∀ i,64 ≤ i → i < 128 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 64 64 = true)
theorem z3_128 : ∀ i,128 ≤ i → i < 145 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 17 128 = true)
theorem z3 : ∀ i,0 ≤ i → i < 145 → Z 3 i = true:=(rSp z3_0 (rSp z3_64 z3_128))
theorem z4_0 : ∀ i,0 ≤ i → i < 64 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 64 0 = true)
theorem z4_64 : ∀ i,64 ≤ i → i < 128 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 64 64 = true)
theorem z4_128 : ∀ i,128 ≤ i → i < 149 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 21 128 = true)
theorem z4 : ∀ i,0 ≤ i → i < 149 → Z 4 i = true:=(rSp z4_0 (rSp z4_64 z4_128))
theorem z5 : ∀ i,0 ≤ i → i < 21 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 21 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD20 (gD20&&&dD20) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 4 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD20 rD20 gD20 7:=by
  refine dNC dD20 gD20 rD20 7 6 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 120 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q20
theorem lD20 : Lower dD20 rD20 gD20 7:=Q20.nC
namespace Q21
def prs : List (Nat × Nat):=[(17,21),(19,23),(19,27),(19,51),(25,27),(25,29),(25,57),(49,51),(49,53),(49,57)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD21.map (·&&&dD21)
def NN : Nat → Nat | 2=>3 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xd2fe354ea668645d894624bf
| 3,0=>0xdf821a47c25fdaa99ecc8d5c95ca09b8
| 4,0=>0x9ecc8d5c
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xa0a00000a0a000008888000088880000aaaa0000a0a00000aa000000aa000000aaaa000000000000aaa00000aaa00000a8a80000a8a80000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x40214c101006101803
| 3,0,0=>0x4043054080c3054040c3054040c0064
| 4,0,0=>0x40c3054
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xe0000000000000380000000000000007000000000000003800000000000000070000000000000000e
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x123000000000000009e00000000000003eb000000000000027400000000000003c8000000000000037700000000000001bf
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 7 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 7 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 7 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD21 (gD21&&&dD21) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 3 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 3 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD21 (gD21&&&dD21) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD21 rD21 gD21 5:=by
  refine dNC dD21 gD21 rD21 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 7 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q21
theorem lD21 : Lower dD21 rD21 gD21 5:=Q21.nC
namespace Q22
def prs : List (Nat × Nat):=[(35,39),(35,43),(35,51),(38,39),(38,46),(38,54),(42,43),(42,46),(42,58),(50,51),(50,54),(50,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD22.map (·&&&dD22)
def NN : Nat → Nat | 2=>42 | 3=>145 | 4=>149 | 5=>21 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0xf2a1e1a6ecd3375add670dfeda5c14c9d582261ed06e0912c604c6d6bd360370bc76e8dabb75d2f9b9aa4279b68fd3efa7dc71f6a0ee4ab59ac8a54a9908a25b847733fe7742be1b73a500af6d2b04756c6825df68c3518d68580b8666bad25564e18975629985056250cdc85b58760f51074ffb4e046d024c03df9d49744e5e3a1ef9e635b20ab9357b449926e979491cf36a1719bf3ab818c8ee47185a649910f6b8e807303fde
| 3,0=>0x6c74d5286bdeee2d6b3a6e166ab31dd86a1eeb3e6748a44e64599036643ad17a629985055d23436e5c8ce9125c70e8e5591a14bc57296125558d7ce153927c325366ee4f527ad9b3526db0bf51074ffb508fa6314ff056b04a2da34d49744e5e462f8fe5456b0a4d4346b00542beed384200472841720b933f1a18e63b5b1164357b449935356bf93524f76a3524c51333b7bca033afcde83375690a32ccaa802c993d5f26e9794926743bc6235726e7225aa6f6221d98de21d394ef212dd732211913c42105624f20954f9b1cf36a171a8a974117e2707616435a3b16197859130635cc11361bd010e9af0d0f2bfbb70dec61440c0a650a0c09c5d30b0995ba
| 3,1=>0xe3e1150de39ad8d3e37d1864e22ecb69e06ec87add670dfed78a87bfd69bfed7d564cb33d49c557ccfe80b48ce9517bece60052bcbdd5a1dc9cd2e1cc8f8a8ffc761575ec750735dc4992111c3b82a89c380a382c338e57ec005e158baa311dfb9a11d8db82a2364b76030c6b5c6548fb59d1788b2bb5b5ab0f5f98aae7d56e1a9ffab24a9cdba85a8b9b1cfa3e22cdea30bc722a1ce3253a0ee4ab59e3a78b59ddf7b229c5b8e2f9bee38719b6323f89ac8a54a9a68f9119908a25b93d5198a91e741e290da747d8d0ea8558c95fd5586d6d252847733fe837996a182d453f07ce16ab877d3d4ad7745120e75ada74075702b2b735e9d2f714e9e266e4f9f68
| 3,2=>0xfdbf90b3fa40defdf8b13ac2f7ffc22cf6a8bb8af47bf8f4f3ab1491f2c34b21f2bd730cf2a1e1a6f268643af21e8149eff31828ef5524f3ef1fb5a0eb7416aae85470d4
| 4,0=>0x643ad17a615302015ef7cd555ded6a315c7bbccf5c70e8e55bac150558f1236157c0c2d557a7ad88578d74c753708b29527ad9b35216b3c851a825b35108de434ff056b04f11dab44999471e48c8f93c4191d4a64191356f3c6fd5793c4176173bc966bb39cf9ab33705f5df36c60463353f31a53237d7932d8731c82a62bf94289eb55227efd3d62702c40424dc948f23bb0d4b221f272621d394ef211913c421069f931f7decdd1d0e85361c86573e19d1522419b52da616435a3b1319351912d461c212120af11099eb170e84a8dd0d96c62f0d11f75b0c908cc90c0a650a0a3a64bb0a23c518076c0777064e6471047c9ec702f1670d02f004b802d658f4
| 4,1=>0xd93f8d45d917c8a0d8158b87cf08021bcefb9446ce50568bcc0a5b22cad2c04dc8f8a8ffc750735dc5abec4cc380a382c2678883c2657facc005e158beab382dbb85da73ba3e2216b8496a8ab5c6548fb4a74508b2bfcfe4b0f5f98aadc411c4aba0f799ab13b20da7f0c851a6bf4bbca6b9da8ea641cb32a50f80b5a42ed2a8a3e22cdea3aa68fea2e1b378a1eef0b79bdfea139a0ef1e2982c576297567ccf969e50ee9656b1af9496ec6593faf0fb8ef59ba98e80eabd8e5f40988dfc5e198cb0d0c18c95fd558a4219d985bc50a78511262e7cd88945796620fc7745120e7699bf467516aa8274ba498470beade46b91e5996acfd9e46ab31dd86939bb0e
| 4,2=>0xfea79829fdbf90b3fd9cb71afd035c37faa365bafa2090adf7e8cf50f76fdb1df74b9c0ef5374084f02a817bee78beeaece7a062ecc95317ec703fb2e8e1c67de78b4248e759a31ee306cd2ce1388f33dfb5866b
| 5,0=>0xf7e8cf50f76fdb1de8e1c67de1388f33dfb5866bb4a74508a6b9da8ea641cb32a3e22cde9bdfea138511262e58f1236157a7ad885108de434191d4a63705f5df2a62bf94289eb552221f27261f7decdd0a3a64bb
| 6,0=>0xa3e22cde
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xcc88c88800000000c8c8c8c000000000ccc8c0c000000000ccc0c8c000000000cc88cc8000000000cccc888000000000ccc8cc0000000000ccc0cc8000000000ccccc80000000000ccccc08000000000ccc0c0c000000000cccccc0000000000cc88888800000000ccc0cc0000000000ccccc0c000000000c8c8888800000000ccccc000000000008888888800000000ccc0ccc000000000c888c88800000000cc88cc0000000000cccc888800000000c8c8c0c000000000cccc880000000000c0c0c0c000000000cc88cc8800000000c8c0c8c000000000cccc808000000000cc00cc0000000000cccc000000000000cc80cc8000000000c8c8c8c800000000
| 0,1=>0xc0c0c00000000000ccc0000000000000cc00c000000000004400cc00000000004040c0c000000000c8c0c0c00000000044cc00000000000040c040c000000000c0c0c080000000008888880000000000cc88000000000000cc00880000000000cc80cc0000000000cccc8000000000004c4c0000000000004c004c0000000000cc00c80000000000ccc800000000000088888080000000008880888000000000c8c8000000000000c0c0808000000000c800c80000000000c080c08000000000cc00000000000000c0c0000000000000c000c00000000000888800000000000088008800000000008080808000000000c8c8c88800000000ccc8888800000000
| 0,2=>0x8888000000008888cccc0000000000cc000000000000cccc00cc0000000000c000c000000000c0ccc0cc00000000008800880000000088cc88cc000000000c0c000000000000cccc0c0c000000000c000c0000000000cc0ccc0c0000000008080808000000008c8c8c8c000000004444000000000000cccc4444000000004400440000000000cc44cc44000000004040404000000000c4c4c4c4000000000000cccc0000000000cc00cc000000000c0c0c0c00000000444444440000000000c0c0c00000000000888888000000000c00cc00000000000808888800000000c8888888000000000ccc00000000000008880888000000008888888000000000
| 0,3=>0xcccccc00000000000000cc000000000c0ccccc0000000000000c0c00000000c0000000000000000ccc0ccc00000000ccccccc000000000000c000c000000004444cccc000000000000444400000000880000000000000044cc44cc00000000cccccc88000000000044004400000000808000000000000080008000000000004c4c4c4c00000000ccccc8c800000000ccc8ccc80000000004040404000000000000cc0000000000cc00cccc000000000000c0c000000000c0c0cccc00000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x2e18398a1624c4060e608d803287c398a0624cd060e6581803224871821a30c78d1c62819e3288039913238cd0300608e063
| 2,0,1=>0x226071820c78c89220650a8e3220c81840600c1060a6441a13228019880c14ca1c1c650e8e32e34718a3a0ccb0d1c6080803
| 2,0,2=>0xa130e60869f3142c398a361cc78d18608c003285499821a84c20100628c873
| 3,0,0=>0x289c38e4040c02c4041c7304003c68e3140c48e4043418c4040c80742828307422f818e4220df8e4040c3c14140c3ad41e3418e4043528e40435e8e41e0c6074
| 3,0,1=>0x4490e322081904046038e4040c3c44042c48e4040400e408081804061c739428d038e4000868c3224818e404488074047c1874101838e4040c48e4080438e4
| 3,0,2=>0x10183a341e0c38e404183b6400203073220d58e4040c022404183ac400281893284d3874640c38e4061c7314047018e410181874140c4a44047418e42808a8e4
| 3,0,3=>0x40c7474220c80e428f438e404183a34080c00e4040e18741e3438e4220d30e400080803040dd0e4041c73c4040c6074040c3c040435f8e4041828e404041804
| 3,0,4=>0x285418e4140c487428089874100c38e404182a3400083053061c7424040c02d4224838e414085874045418e4340c38e40418185404040224224930e404346074
| 3,0,5=>0x4040074080c0224100c28e4040c38e4041c7454040db8e40050a8e3222818042e0c38e4045498345c0c38e4040c7384004419032c0c38e400101803046438e4
| 3,0,6=>0x419a074040438e404346254284c38e4140c3a44040c0284040c28e41e3528e404bc38e428f838e41e0868e4042c38e4140c3b64046c38e4044838e4142c38e4
| 3,0,7=>0x14081894284c1874220d50e4220c8074080c00740028587304343004220c8264142c3a44043548e4220890e404194874142c187404182874040c73b4044c1874
| 3,0,8=>0x40c02a428d438e4043460e414d41874285538e4140d5874040c3c64040d087400509873043540e4040cf0e404cc38e4284468e40480187410083074285438e4
| 3,0,9=>0x80c38e4
| 4,0,0=>0x40c38e9ea501a70e397582061c7284061c7225ac081871ca08303001d4103b41c7280043528e422081871ca081a90e3941030a1c7282061ec0e5040c3d21ca445030e394103681c7282061c7725
| 4,0,1=>0x40c38e92a0818750394402061c7294220c38e5040c38ec2a081871d21400206247200289c38e4040c00e44a081871d2d41030fcc7282260d3875040c48e48a28103001d400206403a021a0c00e5
| 4,0,2=>0x8180448081871d5d4162061c7282061c7755040c3a51ca081bd0e3941030e3b72821a1838e5041838e46a08187bc394502061c7282061c75f5000874994800187912d0103181c72820c0c38e5
| 4,0,3=>0x441a61c8081871d3541030ea8728a040c3a45040c38eb2a00103181d0106061d1a94040c38e5cc081871ca081800e396e02061c72821a1d28e5003c1871c8081900e994a0a061c7280040c3c84
| 4,0,4=>0x40c3bf1ca004030e390165061c7282061c72c5000c38e968081871d8d7882061c7280045418e422081801ca081871d9141030e3b7a82061c7765040c38ed0a5010d0e3940020c1d1a02062438e5
| 4,0,5=>0x81871c8081871da5414e061c7282240c38e5040c38e48a089830e394202061c728206003a25a0081871ca081871da945030e392282061c76d5100c38e46a09f030e39400207224a02061c7365
| 4,0,6=>0x28093871ca081871ddd4101061c7280042c38e4040c38e44a081e00e394002241c7202161c7245220c3a61ca081871db141030e3a8a82160c38e504341871ca081871c8d40020f225202073038e5
| 4,0,7=>0x40c38eb6a0038e952d01010e3912826a0c38e5040c38ee0a081871d554103561c72822a0d38e500089830e8001010e3908821a0c7280140c3a44000c749968081851c8d4002061472022a0c38e5
| 4,0,8=>0x40c6074aa001071d2901034e1c7282061c7675040c38ee8a3c1874a394a020c1c728f040c38e504483a61ca28106061d41030e3a5282061c72d5040c8071ca081871d754002063a4a02061d30e5
| 4,0,9=>0x11040d30e500101871c8081871d4d410d06947282a80c38e5
| 5,0,0=>0x40c38e44a086830e3941030e391a80040c38e4040c38e48a001871d2d0a02061c7282060038e50008187908081874a394502061c72820c0c38e5040c38e92a081871d2141030e3a5a91040c38e5
| 5,0,1=>0x41c74a4040d3871ca081871d294002063a4a02061d30e5
| 6,0,0=>0x40c38e4
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>39 | 5=>39 | 6=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x700000000000000380000000000000038000000000000003800000000000001c00000000000000e0000000000000001c000000000000001c00000000000000e000000000000000e0000000000000000380000000000000fc0000000000000000700000000000001c00000000000000e3800000000000000070000000000000e00000000000000000700000000000001f8000000000000000700000000000001c00000000000000e0700000000000000380000000000000e00000000000000003800000000000001c700000000000000380000000000000e0000000000000001c00000000000000e0000000000000001c0000000000000003f
| 0,1=>0x1c0000000000000003800000000000000380000000000000e000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000e000000000000000e0000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000007
| 0,2=>0x700000000000001ff0000000000000e000000000000000e3f00000000000000380000000000000e3f00000000000000070000000000000e3f0000000000000e000000000000000fc700000000000001c00000000000000fc700000000000000070000000000000fc70000000000000e000000000000000ff800000000000001c00000000000000ff800000000000000380000000000000ff800000000000001ff0000000000000e3f0000000000000fc70000000000000ff80000000000000038000000000000000700000000000001c0000000000000000700000000000000070000000000000e0000000000000000070000000000000000
| 0,3=>0xfff000000000000003f0000000000000fff00000000000001c700000000000000000000000000000fff0000000000000ff80000000000000e070000000000000fff00000000000001f800000000000000000000000000000fff0000000000000fc70000000000000e38000000000000000000000000000000000000000000000fff0000000000000e3f00000000000001ff0000000000000fc000000000000001c000000000000001ff000000000000003800000000000001ff
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xbdf00000000000006ff0000000000000fbd0000000000000dfb0000000000000bdf0000000000000f6f0000000000000ff60000000000000dfb0000000000000ff60000000000000fbd0000000000000db90000000000000ff60000000000000b4f0000000000000df20000000000000fbd000000000000066f0000000000000fb4000000000000024f0000000000000dfb00000000000002df0000000000000bd60000000000000f6f00000000000006bd0000000000000f6600000000000004b90000000000000bdf00000000000004fb0000000000000f2d00000000000009d20000000000000f2400000000000009db00000000000006ff
| 0,1=>0x4b00000000000000d20000000000000099000000000000009d200000000000004b900000000000004b90000000000000f2400000000000004b900000000000004b900000000000002460000000000000b04000000000000094200000000000009d20000000000000f240000000000000f2400000000000009d200000000000009d20000000000000f24000000000000020d000000000000004b0000000000000624000000000000042900000000000000d2000000000000009900000000000009000000000000000420000000000000009000000000000002040000000000000042000000000000000900000000000006ff0000000000000f6f
| 0,2=>0x4b00000000000002df00000000000006240000000000000f2d000000000000042900000000000006bd000000000000020d000000000000066f0000000000000b040000000000000f6600000000000009420000000000000bd600000000000002460000000000000b4f0000000000000d200000000000000fb400000000000009900000000000000df200000000000004b00000000000000db900000000000000db000000000000062d0000000000000b460000000000000db000000000000004b9000000000000024f00000000000009d2000000000000024f000000000000024f0000000000000f24000000000000024f000000000000024f
| 0,3=>0x6ff00000000000000090000000000000bdf000000000000004200000000000000000000000000000f6f0000000000000fff00000000000002040000000000000dfb000000000000009000000000000000000000000000000fbd0000000000000fff0000000000000420000000000000000000000000000000000000000000000ff60000000000000fff0000000000000fff000000000000090000000000000000d200000000000009db000000000000009900000000000004fb
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 120 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 120 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 120 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 10 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD22 (gD22&&&dD22) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 42 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 42 0 = true)
theorem z3_0 : ∀ i,0 ≤ i → i < 64 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 64 0 = true)
theorem z3_64 : ∀ i,64 ≤ i → i < 128 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 64 64 = true)
theorem z3_128 : ∀ i,128 ≤ i → i < 145 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 17 128 = true)
theorem z3 : ∀ i,0 ≤ i → i < 145 → Z 3 i = true:=(rSp z3_0 (rSp z3_64 z3_128))
theorem z4_0 : ∀ i,0 ≤ i → i < 64 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 64 0 = true)
theorem z4_64 : ∀ i,64 ≤ i → i < 128 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 64 64 = true)
theorem z4_128 : ∀ i,128 ≤ i → i < 149 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 21 128 = true)
theorem z4 : ∀ i,0 ≤ i → i < 149 → Z 4 i = true:=(rSp z4_0 (rSp z4_64 z4_128))
theorem z5 : ∀ i,0 ≤ i → i < 21 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 21 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD22 (gD22&&&dD22) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 4 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD22 rD22 gD22 7:=by
  refine dNC dD22 gD22 rD22 7 6 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 120 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q22
theorem lD22 : Lower dD22 rD22 gD22 7:=Q22.nC
namespace Q23
def prs : List (Nat × Nat):=[(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD23.map (·&&&dD23)
def NN : Nat → Nat | 2=>1 | 3=>4 | 4=>1 | _=>0
def HT : Nat → Nat → Nat
| 2,0=>0x2c610987
| 3,0=>0xf7d9a747e4cba5bda01bd0752c610987
| 4,0=>0xe4cba5bd
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000f0f0000000000000fff0000000000000cccc000000000000aaaa000000000000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 2,0,0=>0x80803
| 3,0,0=>0x4100804080c0804040c080400080803
| 4,0,0=>0x80c0804
| _,_,_=>0
def sW : Nat → Nat | 2=>25 | 3=>32 | 4=>32 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xf000000000000000cc00000000000000fc000000000000000380000000000000007
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xf240000000000000cd20000000000000ff60000000000000ab9000000000000054f
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 5 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 5 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 5 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def cH (_ _ : Nat) (_ : List Nat):=false
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD23 (gD23&&&dD23) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z2 : ∀ i,0 ≤ i → i < 1 → Z 2 i = true:=sOk (by decide +kernel : span (Z 2) 1 0 = true)
theorem z3 : ∀ i,0 ≤ i → i < 4 → Z 3 i = true:=sOk (by decide +kernel : span (Z 3) 4 0 = true)
theorem z4 : ∀ i,0 ≤ i → i < 1 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD23 (gD23&&&dD23) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 3 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD23 rD23 gD23 5:=by
  refine dNC dD23 gD23 rD23 5 4 3 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 5 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; simp [cH] at h
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z2 i (Nat.zero_le i) hi
    · exact fun i hi=>z3 i (Nat.zero_le i) hi
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
end Q23
theorem lD23 : Lower dD23 rD23 gD23 5:=Q23.nC
namespace Q24
def prs : List (Nat × Nat):=[(5,13),(5,21),(6,14),(6,22),(7,15),(7,23),(9,13),(10,14),(10,26),(11,15),(11,27),(12,13),(12,14),(17,21),(18,22),(18,26),(19,23),(19,27),(20,21),(20,22),(24,26),(25,27),(25,29),(28,29),(28,30)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[30833889247245,7804275785997,27535152907789,30838185066766,7804140264213]
def xsM:=rD24.map (·&&&dD24)
def NN : Nat → Nat | 4=>2 | 5=>13 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 4,0=>0xa5e77ed810b0ffaf
| 5,0=>0xfdbc1a64e6bdf076e352935fc66122d0ad1ff887a9139e3579108ee765823b2b5a4a16ef551a8fd04cbd42ba4973abaf05771dd9
| 6,0=>0x56f3e3af
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xff00000000000000f0f0000000000000f000f00000000000cccc000000000000cc00cc0000000000c0c0c0c000000000fcfcfcfc000000000000ffff0000000000ff00ff000000000f0f0f0f000000003333333300000000ff00ff0000000000fcfc000000000000ffff000000000000fc00fc0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 4,0,0=>0x3050404028406080805
| 5,0,0=>0x206044008060818882020180040c0800750818101001d800404040095081858202018206040470060818101180180040c04008508181011a01820604040086001810100294206043c0806
| 6,0,0=>0x40c080805
| _,_,_=>0
def sW : Nat → Nat | 4=>39 | 5=>46 | 6=>39 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x1f0000000000000018c00000000000001801800000000000003c0000000000000000780000000000000003c00000000018fdfbf0000000000001fff00000000000fe03f000000000073e7c00000000001fc38430000000001f01fc000000000018fc0000000000001ffe0000000000001801f8000000000018c183f000000000003c7bc0000000000632673
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x1f285000000000001cd602a0000000001c01ad500000000013bc528000000000132979400000000010952bc0000000001ffffff0000000000001ad500000000000d602a00000000003285000000000000c428430000000001f29fd50000000001ffe52a0000000001ffe52a0000000001f29fd50000000001cd7aff00000000013bd7bc0000000000e72e73
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 18 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 18 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 18 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def CN : Nat → Nat | 3=>2 | 4=>14 | 5=>20 | _=>0
def CH : Nat → Nat → Nat
| 3,0=>0xaad17067159af13e
| 4,0=>0xf16090d1b39ac483adfd8fc4a9ab593ea7db06467dfa80766c6944c95a04815f56f3e3af3235eca8302c167e1f1b52291a31153a0377b87d
| 5,0=>0xfe597b65f86c9982f510bb50e7ea28a8e5eed05d97ac742772ac659c65c37b485843c5c757f21dfd56f3e3af4c6c1a30494b77563fc11e693eec64af2ac4f8bf22f315992190a04e1410eacd13d58e0d
| _,_=>0
def CV : Nat → Nat → Nat
| 3,0=>0x430412010000042041201
| 4,0=>0x200000000411010000000000001000000000000100000000c010100000000000030000000080101000000000000000000000000010000000040100000000000000000000000000020000000000001
| 5,0=>0x20000000000000000000000000000000000000030000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000030000000000003000000000000100000000000020000000000002000000000000000000000000000000000000000
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 7 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD0 rD0 5 s ws hint
  | 1=>cCE dD1 rD1 5 s ws hint
  | 2=>cCE dD2 rD2 4 s ws hint
  | 3=>cCE dD3 rD3 4 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD24 (gD24&&&dD24) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z4 : ∀ i,0 ≤ i → i < 2 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 2 0 = true)
theorem z5 : ∀ i,0 ≤ i → i < 13 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 13 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD24 (gD24&&&dD24) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 3 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD24 rD24 gD24 7:=by
  refine dNC dD24 gD24 rD24 7 6 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 18 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD0 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD1 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD2 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD3 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q24
theorem lD24 : Lower dD24 rD24 gD24 7:=Q24.nC
namespace Q25
def prs : List (Nat × Nat):=[(5,13),(5,37),(6,14),(7,15),(7,39),(9,13),(9,41),(10,14),(11,15),(11,43),(12,13),(12,14),(33,37),(33,41),(35,39),(35,43),(36,37),(38,39),(38,46),(40,41),(42,43),(42,46),(44,45),(44,46)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[12137627976718,13224322140174]
def xsM:=rD25.map (·&&&dD25)
def NN : Nat → Nat | 4=>2 | 5=>8 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 4,0=>0xe56b325a8f0cb7bd
| 5,0=>0xc0a2d3d28634597983af6f3f6bc2c05c6a4459354c2b6026326a70421ca45315
| 6,0=>0x1026fbf4
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf0000000f000000000ff000000ff00000f0f00000f0f0000aaaa0000aaaa0000ffff0000000000005555000055550000aa000000aa000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa000000000000a0a00000a0a0
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 4,0,0=>0x2030404028406080855
| 5,0,0=>0xe1018210018004060840150e1018210198007060840a50e101821015800708084095001c20304194384062c1086
| 6,0,0=>0x7080c1085
| _,_,_=>0
def sW : Nat → Nat | 4=>39 | 5=>46 | 6=>39 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xc00c00000000000007f01f000000000038f3e0000000000000f37b0000000000fff0000000000000ff0c8400000000000003600000000000f80fe00000000000c70c1f000000000036c39c000000000000f000000000000000001b
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0xe40dad0000000000035012000000000018a24000000000005bf77b0000000000fff2520000000000a40884000000000058a7690000000000fcafed0000000000e75dbf0000000000b6cb9c00000000005bf252000000000043553b
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 12 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 12 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 12 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def CN : Nat → Nat | 3=>4 | 4=>16 | 5=>27 | _=>0
def CH : Nat → Nat → Nat
| 3,0=>0xe47e3a95ccc92dc3c388901db69bba28
| 4,0=>0xee6f2dd6c67858bbbfb5dc0db659d3a2a800cf3ba529bfa09ec0319591d35ba0743312dd7203e65162bffd5e589302713badabb531f6cac91026fbf4074e0374
| 5,0=>0xf8f436aee328c05de28f070ce285a4ecdef2b3c3d3f1eff1af857c0aa04e998fa035dc649d50216a9bbe7007909ede658d03688a8bc2bbf38a8e5c0580c31c777459381a541382204503fbfa404c761d3df79ed634a0efc12f1c621b2b6056d7206b90f81026fbf402c24fcc
| _,_=>0
def CV : Nat → Nat → Nat
| 3,0=>0xc010400000000c010400000300402000000030080200
| 4,0=>0x20000000000001000000000000400000000c0100000000000000400000000c010000000000401000000000080100000000000000000000000c010400000000c010000000000c010400000000000010000000000000000000000000000000000c0104
| 5,0=>0x100000000000010000000000000000000000000400000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000003000000000000200000000000000000000000000000000000000100000000000030000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000001
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 7 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD4 rD4 5 s ws hint
  | 1=>cCE dD8 rD8 5 s ws hint
  | 2=>cCE dD6 rD6 4 s ws hint
  | 3=>cCE dD7 rD7 4 s ws hint
  | 4=>cCE dD5 rD5 5 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD25 (gD25&&&dD25) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z4 : ∀ i,0 ≤ i → i < 2 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 2 0 = true)
theorem z5 : ∀ i,0 ≤ i → i < 8 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 8 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD25 (gD25&&&dD25) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 3 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD25 rD25 gD25 7:=by
  refine dNC dD25 gD25 rD25 7 6 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 12 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD4 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD8 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD6 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD7 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD5 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q25
theorem lD25 : Lower dD25 rD25 gD25 7:=Q25.nC
namespace Q26
def prs : List (Nat × Nat):=[(5,21),(5,37),(6,22),(7,23),(7,39),(17,21),(18,22),(19,23),(19,51),(20,21),(20,22),(33,37),(35,39),(35,51),(36,37),(38,39),(38,54),(49,51),(49,53),(50,51),(50,54),(52,53),(52,54)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD26.map (·&&&dD26)
def NN : Nat → Nat | 5=>1 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 5,0=>0xe5997122
| 6,0=>0x828dcee2
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xf000f000f000f000ff00ff0000000000ff000000ff000000cc00cc00cc00cc00aa00aa00aa00aa000f000f000f000f
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 5,0,0=>0x406080805
| 6,0,0=>0x406141015
| _,_,_=>0
def sW : Nat → Nat | 5=>39 | 6=>39 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x61c61f00000000007ff80000000000007e07e0000000000019b1dc00000000000639bb00000000001e39e0
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x75deff00000000007ff91200000000007f27ed00000000005bb5dc00000000002efbbb00000000000a2100
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 6 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 6 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 6 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def CN : Nat → Nat | 4=>1 | 5=>32 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0x828dcee2
| 5,0=>0xfb9c1761fb6b7f1ef44f6292eefc63d9e78283bde6c00b08e00853add95f8f48d92dc193c78d6881af731bcdaab8b69aa84254cb828dcee2692d4494565ee3f2552e06623f76c1883d411baa3c103e1a36a269ed31dcf1312a7078a815d21f320e33b9bd0cff1a7308f1f63307c93e9005cd491e05a3513f0497fe7b01735166
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x40000000000001000000000000300000000000000000000000000000000000000300000000000030000000000004000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000040000000000000000000000000200000000000040000000000000000000000000000000000000030000000000000000000000000300000000000010000000000003000000000000300000000000000000000000001000000000000000000000000010000000000001
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 8 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD9 rD9 5 s ws hint
  | 1=>cCE dD10 rD10 5 s ws hint
  | 2=>cCE dD11 rD11 4 s ws hint
  | 3=>cCE dD12 rD12 5 s ws hint
  | 4=>cCE dD13 rD13 5 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD26 (gD26&&&dD26) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z5 : ∀ i,0 ≤ i → i < 1 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 1 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD26 (gD26&&&dD26) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 3 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD26 rD26 gD26 7:=by
  refine dNC dD26 gD26 rD26 7 6 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 6 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD9 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD10 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD11 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD12 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD13 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q26
theorem lD26 : Lower dD26 rD26 gD26 7:=Q26.nC
namespace Q27
def prs : List (Nat × Nat):=[(9,41),(10,26),(11,27),(11,43),(18,26),(19,27),(19,51),(24,26),(25,27),(25,57),(33,41),(35,43),(35,51),(40,41),(42,43),(42,58),(49,51),(49,57),(50,51),(50,58),(56,57),(56,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD27.map (·&&&dD27)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | 5=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0x48aa4d6b
| 5,0=>0x48aa4d6b
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD14 rD14 5 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD27 (gD27&&&dD27) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD27 rD27 gD27 6:=by
  refine dNC dD27 gD27 rD27 6 5 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD14 _ hc
    · contradiction
end Q27
theorem lD27 : Lower dD27 rD27 gD27 6:=Q27.nC
namespace Q28
def prs : List (Nat × Nat):=[(5,13),(5,21),(5,37),(9,13),(9,41),(12,13),(17,21),(20,21),(25,29),(25,57),(28,29),(33,37),(33,41),(36,37),(40,41),(44,45),(49,53),(49,57),(52,53),(56,57),(60,61)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD28.map (·&&&dD28)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | 5=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xbd5bee2
| 5,0=>0xbd5bee2
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD18 rD18 5 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD28 (gD28&&&dD28) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 2 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD28 rD28 gD28 6:=by
  refine dNC dD28 gD28 rD28 6 5 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD18 _ hc
    · contradiction
end Q28
theorem lD28 : Lower dD28 rD28 gD28 6:=Q28.nC
namespace Q29
def prs : List (Nat × Nat):=[(5,13),(5,21),(5,37),(7,15),(7,23),(7,39),(9,13),(9,41),(11,15),(11,27),(11,43),(17,21),(19,23),(19,27),(19,51),(25,27),(25,29),(25,57),(33,37),(33,41),(35,39),(35,43),(35,51),(49,51),(49,53),(49,57)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD29.map (·&&&dD29)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | 5=>1 | 6=>1 | 7=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xae198b68
| 5,0=>0xae198b68
| 6,0=>0xae198b68
| 7,0=>0xae198b68
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x0
| 6,0=>0x0
| 7,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD20 rD20 7 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD29 (gD29&&&dD29) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 4 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD29 rD29 gD29 8:=by
  refine dNC dD29 gD29 rD29 8 7 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD20 _ hc
    · contradiction
end Q29
theorem lD29 : Lower dD29 rD29 gD29 8:=Q29.nC
namespace Q30
def prs : List (Nat × Nat):=[(6,14),(6,22),(7,15),(7,23),(7,39),(10,14),(10,26),(11,15),(11,27),(11,43),(18,22),(18,26),(19,23),(19,27),(19,51),(35,39),(35,43),(35,51),(38,39),(38,46),(38,54),(42,43),(42,46),(42,58),(50,51),(50,54),(50,58)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD30.map (·&&&dD30)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | 5=>1 | 6=>1 | 7=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0x7202f3a8
| 5,0=>0x7202f3a8
| 6,0=>0x7202f3a8
| 7,0=>0x7202f3a8
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x0
| 6,0=>0x0
| 7,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD20 rD20 7 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD30 (gD30&&&dD30) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 4 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD30 rD30 gD30 8:=by
  refine dNC dD30 gD30 rD30 8 7 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD20 _ hc
    · contradiction
end Q30
theorem lD30 : Lower dD30 rD30 gD30 8:=Q30.nC
namespace Q31
def prs : List (Nat × Nat):=[(5,13),(5,21),(5,37),(6,14),(6,22),(7,15),(7,23),(7,39),(12,13),(12,14),(20,21),(20,22),(28,29),(28,30),(36,37),(38,39),(38,46),(38,54),(44,45),(44,46),(52,53),(52,54),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD31.map (·&&&dD31)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xe34d1eac
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD11 rD11 4 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD31 (gD31&&&dD31) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD31 rD31 gD31 5:=by
  refine dNC dD31 gD31 rD31 5 4 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD11 _ hc
    · contradiction
end Q31
theorem lD31 : Lower dD31 rD31 gD31 5:=Q31.nC
namespace Q32
def prs : List (Nat × Nat):=[(9,13),(9,41),(10,14),(10,26),(11,15),(11,27),(11,43),(12,13),(12,14),(24,26),(25,27),(25,29),(25,57),(28,29),(28,30),(40,41),(42,43),(42,46),(42,58),(44,45),(44,46),(56,57),(56,58),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD32.map (·&&&dD32)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xa711e3a9
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD7 rD7 4 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD32 (gD32&&&dD32) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 1 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD32 rD32 gD32 5:=by
  refine dNC dD32 gD32 rD32 5 4 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD7 _ hc
    · contradiction
end Q32
theorem lD32 : Lower dD32 rD32 gD32 5:=Q32.nC
namespace Q33
def prs : List (Nat × Nat):=[(17,21),(18,22),(18,26),(19,23),(19,27),(19,51),(20,21),(20,22),(24,26),(25,27),(25,29),(25,57),(28,29),(28,30),(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD33.map (·&&&dD33)
def NN : Nat → Nat | 5=>2 | 6=>1 | _=>0
def HT : Nat → Nat → Nat
| 5,0=>0x7b3df2fc08529776
| 6,0=>0x8119fd28
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xcccc0000cccc0000ffff000000000000ff000000ff000000f0f00000f0f00000aaaa0000aaaa00003333000033330000
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 5,0,0=>0x101820201420304140806
| 6,0,0=>0x406082815
| _,_,_=>0
def sW : Nat → Nat | 5=>46 | 6=>39 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0xe003e0000000003ffc0000000000003c03f0000000000033030c0000000000001ce390000000003f1ffc1
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x2ae63be0000000003ffc8200000000003c93f14000000000334b4cb000000000153de790000000001519c41
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 6 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 6 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 6 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 7 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 7 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 6 0 (NN s)
def CN : Nat → Nat | 4=>1 | 5=>32 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0x8119fd28
| 5,0=>0xf5d581fef4d4c416eb2cc031eae06648dedee8d9c2a6908ab1312f6ead7513fda6e0d3f3a598ad14963f1b048fdb75598c4577888119fd287a911ad577676fe2738aa59e7339432672943f265b27a44c4c929ae847b261e33e9308e1349965653195cf042e2f43432cd53ce21fbb5dbf1d47619d1b86c3d7161643ce14f323d9
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x10000000000001000000000000000000000000010000000000001000000000000300000000000000000000000000000000000000200000000000000000000000001000000000000000000000000000000000000000000000000000000000000000030000000000002000000000000000000000000020000000000001000000000000200000000000000000000000001000000000000000000000000010000000000000000000000000200000000000030000000000001000000000000300000000000020000000000001
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 8 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD21 rD21 5 s ws hint
  | 1=>cCE dD16 rD16 5 s ws hint
  | 2=>cCE dD12 rD12 5 s ws hint
  | 3=>cCE dD23 rD23 5 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
def Z (s : Nat):=bar dD33 (gD33&&&dD33) prs r1g r2g mG SD SS NN hA iH ori 0 p6 cH s
theorem z5 : ∀ i,0 ≤ i → i < 2 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 2 0 = true)
theorem z6 : ∀ i,0 ≤ i → i < 1 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD33 (gD33&&&dD33) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 3 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD33 rD33 gD33 7:=by
  refine dNC dD33 gD33 rD33 7 6 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 7 6 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD21 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD16 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD12 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD23 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
end Q33
theorem lD33 : Lower dD33 rD33 gD33 7:=Q33.nC
namespace Q34
def prs : List (Nat × Nat):=[(33,37),(33,41),(35,39),(35,43),(35,51),(36,37),(38,39),(38,46),(38,54),(40,41),(42,43),(42,46),(42,58),(44,45),(44,46),(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[]
def xsM:=rD34.map (·&&&dD34)
def NN (_ : Nat):=0
def hA (_ _ : Nat):=0
def iH (_ _ : Nat):=0
def SS (_ _ : Nat) : List Nat:=[]
def SD (_ _ : Nat) : List (Nat × Nat × Nat):=[]
def CN : Nat → Nat | 4=>1 | 5=>1 | 6=>1 | 7=>1 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xd3e4625b
| 5,0=>0xd3e4625b
| 6,0=>0xd3e4625b
| 7,0=>0xd3e4625b
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x0
| 5,0=>0x0
| 6,0=>0x0
| 7,0=>0x0
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 6 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD22 rD22 7 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 0 zs sy zs (hk 0 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dD34 (gD34&&&dD34) s p6 xsM || cH s (hk 0 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 0 zs)) s (ori xsM)) 4 4 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dD34 rD34 gD34 8:=by
  refine dNC dD34 gD34 rD34 8 7 4 prs r1g r2g mG SD SS NN hA iH sy 0 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) (by decide +kernel) ?_ (fun _ _ _ hi=>False.elim (Nat.not_lt_zero _ hi)) rC pF
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD22 _ hc
    · contradiction
end Q34
theorem lD34 : Lower dD34 rD34 gD34 8:=Q34.nC
namespace S_63
def prs : List (Nat × Nat):=[(5,13),(5,21),(5,37),(6,14),(6,22),(7,15),(7,23),(7,39),(9,13),(9,41),(10,14),(10,26),(11,15),(11,27),(11,43),(12,13),(12,14),(17,21),(18,22),(18,26),(19,23),(19,27),(19,51),(20,21),(20,22),(24,26),(25,27),(25,29),(25,57),(28,29),(28,30),(33,37),(33,41),(35,39),(35,43),(35,51),(36,37),(38,39),(38,46),(38,54),(40,41),(42,43),(42,46),(42,58),(44,45),(44,46),(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(56,57),(56,58),(60,61),(60,62)]
def r1g:=prs.map Prod.fst
def r2g:=prs.map Prod.snd
def mG:=maskP prs.length
def p6 : List Nat:=[5605251094797,12215712231693,12125330350094,27711531713557,30997718513941,55139497411606,20049612647446,30966814999578,12198110824986,46261294602266,31001949912090,48568498915369,27608084514317,27746495499277,66228815466509,46351707670542,48594082861838]
def xsM:=roots_63.map (·&&&dom_63)
def NN : Nat → Nat | 4=>3 | 5=>28 | 6=>216 | 7=>505 | 8=>219 | 9=>27 | 10=>1 | _=>0
def HT : Nat → Nat → Nat
| 4,0=>0xcbeaa907bf4e13d546a64ca8
| 5,0=>0xfd8026b0f8d1cb16e5cd6df9dcb2ae83d904f15ed468b6f1ce9c9e3ece5e73dfccd201ddc4e5c1bcb282d09fa81e25daa5991e319bae4092994d1c32979b593293810a128a5f59fd7a77beb378fdb5a97292627e6faec38055b6acb251acb88b46c8f2e7435877f606db418b00588825
| 6,0=>0x4ba1910549634e6e49412b4049276ccd4796010244f08c75435f20aa42c09c32412f306740dcfbe2402fe5bc402ea3ca3f8ac0fb3e0478183d168a8f3cfa75873af33e5b3adcbf273ab63182391e776b39132a6a3832b4c93670018534e9b8a23477735d32e60792313d7f5f2e2940a82945333127ec75f327235dda24a72e7a23d379b323cb2f3622d5789f2237fd50207768111dbeddec1b8c6f041b3ede331b329c7c1b1b07b91a4e3c691a10977619a90c2e16e31a6915eba19514acd13d13b80e13139d3620117b4e32103308b20e959d7c0ca67dcd0bf4f7310b1b7eb90ab9dabe0846211007e22b20046fd53b02c8774901a98cd2008fed8d0018483a
| 6,1=>0x969b006c96761eef95acd05293c0353d92ceae2a90b8dd398fd6c4518df964248cf86e648b3d0e998b306fcc8b14c8138983b4ca882dda2887bc996f87731ab68732239b8629678986149c2f8310dcde815d7a0b80fcf8f48052f0557fadcb947e0201af7a983fc979e3979c795786d8789e3b7677c1885276295381752a840874652a4c7164a2bf70c2614c6d54dd226ce8008a6b811bd46af721ec6982a58b697595db66c378af655d999b64c11ea863cd411460bd18955ed4148c5e9d826d5d93cae95b9e39555ae3b92a5a2aaf0c59b866c358bfa0f0588f924457bf6a115697968354d297395485e14452e3664852c8b2d3528379df4f1289a64ef9a6b8
| 6,2=>0xde186a97ddb8e6c7dd92199cdd441b77dcef1fe2dbe261e7db69646bd839bbfcd7cbcf88d6920d59d52d0d32d4775a26d2bb08abd20c49c1d134bfc8cef0d37ece531d65cd56e5dbcc636ed8c9e59dc6c82c8e7fc5da2139c5937d7dc0502377bee40e66bead7150bc33487fbbefeff7bae0737cbadf2f9fba40da0eb968e1f5b83f15bfb7d7762ab74d73fab70e635bb6f52439b6d7d22cb6ba1d0cb6a076e7b63306beb465b952b43a42f8b4013845b364b431aea40d78adfee8b7ad2b33f0ad184748ab4af9dca84c5620a6ffdb5ba4e42941a49fb1bfa2eb9b19a107f4c8a07e6b029fb5bfe29e3256119bc143ee99db715c9717de6e970681b396d771cb
| 6,3=>0xfef71d40fe86ee22fe6978fdfdff0ff7f81d33c8f7752e17f6561157f39058b9f1744cd5f127725af1152a66eece8105eb652e19eade25a3ea7075c9e857bf58e8155168e7024717e69a99bfe635b00ee56aaeb6e2ebccd4e0f1802ddfd8ca7b
| 7,0=>0x23dfdb1722bf809120a9a9871fbb34411fb12bd91fa76cfa1f3b2c051f1a75c51e83342d1e7bc7fd1e1862bf1db5c56c1d732b981bc8e0631b9d8f031a70a06c1a1447e519f71c021981553e17ece42017dcaa701762118a170b4b2317070dfe16e47b6f169a41661632ce1c1604af8215d17d5c159654f21579df58154a74e6150cd01d13d56fec13472c3d131a84a312ef015011b0369f10fbfc7f10b9ecdc101f53c50fbae6390f7eb5840f164b430d0f70010cd68c5b0beefde50abab0760a4519be09bdff2408d7ae0408994fd907350d3106caf6b7054616f204ff196c04d15bce0411dfbe03b5c4ec03980dd302f02e6e02bf08f0022d3204012d9d25
| 7,1=>0x422aa9b141dcb5f741cf197f41c53a60415b9f0e4158f96b407fed2840737d1e405584923fea71743fac38523ee66a1a3e4fbbb73d39a0b23d08e2623bafccdc3b43ea0d3a48e865397b9c033969f198390bcd9938aecceb38a43b28387d89ea37d885cd37c2821a37b6329e3768424c3730bd1b36ac72e4368ad679368384443633bde435a072d03555b17235262a0134bc729034bb062d3435788733fae1e431e5d8a93190bbb82f8e07a42f2dfcfd2edbbb052e608a182d906c4b2d832d592cf5afac2caede392b3da19b2af62fd92ae0226e2a84977d2a4353e029fd4be62952a266291989612816300526ef293426d084e22630f68425fcd01b24bf8b66
| 7,2=>0x6409b2736334616b6322d0d56226585f612aae2f60a0df235f1a5a615ee3c2a05ed41f015e5cf9635e2a433a5ddf24c75d5256d55d2df3605ca003b15c11408f5bfd0afb5bc0999c5b9218745b6d0e5a5acd07f359a72f3359313f9158ca404a58518b4a57c24634575a9d4454c465515462858553f87a8552f4e85852bfeb3e526f80b452524ee4524cb0a051c6655751b2487d51ae4f2450c155fb4fa0c75a4e85fc104d0d7fd24cea3a204c2743164c26ea994c0fcd884b8ca4d64b85abff4b37817a4a81177549b23ac748aba5e1487587e8483f1a27480fb67547dd151d46a459514572dd11451bd33643cf7aaa430c83a042a58e0d426ae8ad4260e89d
| 7,3=>0x81076fd081019006808f61b47fea3cf37f70243b7f66733e7edd8ce07de8863b7dcbb4cf7dbea9e87d94036a7d364e187aa7eddd7a6bf2fe795178ba792ed8327927a68d78c745c1786a3ef376ee641276cf7d7d765720fa763b270375f8288675a1a0d87558221f751a986274ddb8a474d6ef5574b0f55974396a28741dec7d7345838a72eaa81f722097cd71a1141e715da0c3706ddf27701532aa6f0ce8f26e4021236dfd55756daa723c6d29a0ae6c517f836b1e42826a85627669592ec168c2c60768a04ecc688654a86862ad696848df3067a17bd9679a87186797464a6782d9d26775544c6752d2af66b25d4264e295ff64db591264a17f4a6478c649
| 7,4=>0x9b5501889a40cfd69a25281d9a17e2bb98d67f99986fff079856cefb97544fcd96d771cb96c7630f95e941b194e813a6944316109427b0ee93bee184934abd0392e2f5d792e233a192c9e36c92b97569921c500f919cae779181d6849109bb10909b1a928efe20798ea9dd068e3990578e2f5bfd8e1b94b68df1cfea8daf53c18cce823b8c6538498c2c2e4a8bf49baa8b0dc5178b0ce38e8ae0936d8aa4220e8a54baf98a11b6bf89df099289c2ca66890ad06b88e9acdd88ae055788886fa1882d8f49875cb60c870ba4c186510d8e8550086d84fce5d784942b69840a7cae83be9ca28398948e834c85dc82ac48a282749e66824997a88175e2e181133a71
| 7,5=>0xbf3f3904bf335849bee11683bdeebf68bd227a51bc15d8a9bbefcebebbd10896bb92385dbb1f9f5eba61e4aeba431394ba00cc92b8f53f31b8f388c0b85c5d26b83b3f0bb821044ab688cf79b660eaedb624798eb4d742cfb45c74c1b23bcb47b1df69f9b1c41eb7b0745bddb01854d2af419db0af39fa7dae49fbb0ad54b8a7acba8fc4ab876b3bab569de4aa095902a9b811c9a9078a88a892e642a7efc3bfa71862e4a705b79ca5209aa0a4a83e1da4a7e5a0a302127ca1b1588ca18abe7da154adefa11433aaa0f682efa0ee998ca0dc27ba9efdfd209efcfe659e29de6e9df3d8189d09c42e9ce4810d9cd4b1d49c0165029bfdb54d9bd0f2029b8d7ea7
| 7,6=>0xdf578ac6df418713de995816de91d209de393f78dd92bad3dc84460fdc3578c5dc17f96ddbb47d80dba95360dacf3b88dabad95dda0f0434d9ca5330d7ea0361d7cabbc3d756639ad736edc3d6fa7c64d53265b9d4ea8143d4b3cb85d32e2a22d315a706d2e77752d0cb0857cfdb93fbcf72860dcf3fb6afcdf46e70cd57ea5ccc17a643cbea12b1cb74440bcb5ef1c6cb359e30cab0b3a8ca43e710ca220f25ca09622ec9f0d386c94e5a5ec92ddb04c81b56efc72c4b14c72b2994c725cba4c6c11c2ac61ec365c5b0d6f1c584df6cc5481888c4dc0ed3c49546cac494732ec430feddc3c7a7dec2cf533bc275143bc23f8c4bc143c10ec1074fafc02276e0
| 7,7=>0xff892db9ff62439dfe2cb11efc37accbfb799556faa39506faa05606fa38d901f93ee88ef9231e8ef87f67bff80ba0c2f7b19f76f77ef827f73c273cf70a05b5f69282b6f66e6e43f5657c14f48c84cbf3d5fc8ff2a0d842f25ed5e0f22bb3ddf163e3b9f120705ef10f6c77f09ea0e4efd0a3deefbd7fe5efb43997ef92ff15ee9d560aee5b4667edfd4fa3ed9d18d3ed77c340ed6ffce5ec3fdc8be992ede2e94a187ae91c1599e8492443e6752cdde62c9656e5ee5dc9e4f6ad07e4ad2951e4644ee5e3618e74e3251d15e2ad91e4e2600499e1b1f5d6e01a81d0e0153bdadfcc45ea
| 8,0=>0x51eeb9dc515b787750c8e11c4d6806234d3a61334b1a2c6e4a55932f4a1e008f4a1d7b1c48e81740473557104530d7c6440bec094348f4ff425933633fe8a9b13f3b66a03e8c2d163e05411f3dbb5c693a8ba30839f4d4f139829a8636cdea3b33a956f532e914dd2fca79032f3dab112dfc94cb2dcf78dd2d14ef3b2b4f10142b1c93cd2a8ca5e6295db64226afb98d26a3fc0e264dd9c1250ca54922cae42f1ef8d40e1df236cb1cdf625b1c08cf581bc125ed1a29cf2818c8ad0818699ee61346f34a103b0ff30af721d50a818b1d0a68de2609c3da0909add656086ed880078bc70c078aa58c074105ae0620ccc305a2c2c5053b8acb01a33d060166cba7
| 8,1=>0x92cefcac920dcb1c911eac8590e719e58f0dce8d8ee578088e7601b68d0af39a8bec20ce8b96fd728ae0936d88d503e0883c911586d3050e8539573683932b95822e95777d72bf777c1e97c07ba366057aa8645d79db17fb796b49917903b7207839c262770beedc76e3003c76939259769339dc74ed66b8745a5ddc72e6ae8272e1d72b71c08cfd6fdf2c546ec006106d78d2e36c002a1b6b3f9e666ac1d3d56993fd8568c2c607675ac908651f075e64b537a8647700c963dfc35c601ab0396006e8f25fc200b55f9aa7fd5f7ac0325d61b7735bfd0afb5a73c3dd59480a48584c601855f5d0ea55a9f0de556c4c155500d6b054df2a945434ebe4528ec043
| 8,2=>0xe155fee7de895a66dc306dfada84a415d90bec5ed8b64af3d87eb853d736edc3d726df07d6164905d4872ce6d3295f64d318f161d19bdc75d018055ace230107cc8baa42cc5417a2c99ad374c96a4c63c750d050c5c150cbc30bc49ac2fac0b3c143c10ebf3d08d8be2b30c7bb0769d5b943f92fb69aa2fbb6987d8db660eaedb57a145ab54ce2b0b5107151b498e620b45a32b7b44b58d5b2009016b12b9bf3b0cd5b1fb074aea2af7e0f0faa9e3452aa6fb4e3a92241ffa8e5d0a0a500fb42a4d84241a12b0aeb9fc471629f433e989db1d2cd9d20f26c9c0d63619bc9f0069af06ec19a06ab2b9990bb8998ac706694ffa491932f154a931f673692f2a3eb
| 8,3=>0xff9eb4fcfd81f649fbe8a022fac160a6f8bbd91ef8724d4af6c066e5f6aadfa2f683f586f5a1ed73f4aad4cdf29f2028f29b473ff235d2c0f19acc55efa119a8edb4349fec1ef982ebbc444aeb6c27c4eabf1752e94d65c6e8f2623ae88595a2e7653394e3618e74e2f50778
| 9,0=>0xf88f504af6f7f985f6c066e5efdd8b07dc6cdf59d38e9142d3521fe3cf6d4a85c78d41afb54ce2b0b3415323a92241ffa514b3a0932f154a91285d1482b8af5b7c5b091f6f9d27096db544426b7c0fc54b569dcd48ce5478370a5b9a31ad54f126ec2aec1077815201a33d06
| 10,0=>0xd38e9142
| _,_=>0
def dB : Nat → Nat → Nat
| 0,0=>0xffffff00ffffff00ff000000ff000000ff00fa00ff00f000fafa0000f0f00000fffffa00fffff000f0f0f0f0f0f0f0f0fff0aaa0fff00000ffaaffaaff00ff00aaaaaaaaa0a0a0a0fffafafafff0f0f0ffaaaaaaff000000fffafffafff0fff0ff00ff00ff00ff00fafafafaf0f0f0f000000000fffffffffff0fff0fff0fff0faaafaaaf000f0000000ffff0000ffff3333333333333333ffffffff00000000f00ff00ff00ff00f5555555555555555fff0f0f0fff0f0f0fafafa00f0f0f000aaaaaaaaaaaaaaaafffa0000fff00000ccccccccccccccccffff0000ffff0000fa00fa00f000f000ccc8ccc8ccc0ccc0aaaaaaaa00000000a0a0a0a0a0a0a0a0
| 0,1=>0x5f005f005f005ffcfcf0f0fcfcf0f0c0c0c0c0c0c0c0c0fafaaaaaf0f000005f5f5f5f5f5f5f5f4c4c4c4c4c4c4c4c33333f3f33333f3faaaaa0a0aaaaa0a00f0a0f0a0f000f00333333ff333333ffffccff00ffccff00cc00cc00cc00cc00aaaaaa00aaaaaa0055555555ffffffffffff0f0fffff0f0f0f0f00000f0f0000fffff000fffff000f000f000f000f000fffff0f0fffff0f0f0f00000f0f00000cccccc00cccccc000f0f0f0f0f0f0f0f00ff00ff00ff00fffff0ff00fff0ff00000f00ff000f00ffaaa0a0a0aaa0a0a0fffaffaafff0ff00fa00aa00f0000000055505550fff0fffccccc0c0ccccc0c0aaa0aaa0aaa0aaa0000f000f000f000f
| 0,2=>0x303030f0303030f000f0f0f00ffffff000f00ff0f0fffff555f55ff555f55ff0033003f0033003ffffffff000000000ccc0ccc0ccc0ccc0aaaaaaa0aaaaaaa0ccccccc0ccccccc0f0f0f000f0f0f00003330fff03330ffffcccf000fcccf000f0c0f000f0c0f000003300ff003300ff03030f0f03030f0f000f0f0f000f0f0f0055555500ffffffaaa0aa00aaa0aa00050555550f0ffffffaaa0000f0000000fff00000fff00000ffaaf0a0ff00f000fffff0a0fffff000f0f5f0f5f0fff0fffffffafafffff0f0ccccc8c8ccccc0c0ffffaaaaffff0000f0a0f0a0f000f000050f55ff050f55ff005f5f5f005f5f5f0055005500ff00ff050505050f0f0f0f
| 0,3=>0x50f050f050f050fffa0a0a0ffa0a0a03f3f3f3f3f3f3f3f00c000c000c000c000a000a000a000a0fcf0fcf0fcf0fcf0ffc0ffc0ffc0ffc0fafaf0f0fafaf0f0faf0faf0faf0faf0ffa0ffa0ffa0ffa0ffaaff00ffaaff00aa00aa00aa00aa00ff0fff0fff0fff0fcccc0000cccc0000aaaa0000aaaa00000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00cc00cc00cc00cc00aa00aa00aa00aaffffff00ff00ff00fffff0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0ff00ff00f0f0f0f00000000000ff00ff0000000000ff000000ff000000f000f000f000f0ffff000000000000ff00ff00000000000f0f0f0f000000000f000f000f000f00fff0f0f000000000
| 0,4=>0xf000f0f0f0f0ffcfcfcf0fcfcfcf0fff0f0f0ff000000000f000f00ff00fffff0ff00f0f00000fff0ff0000000000ffccffc0ffccffc0fff0fff000000000333f333f333f333ffffffff0fffffff0555f555f555f555ffffcfff0fffcfff0030f030f030f030f003f003f003f003fffaa0000ff000000faf0aa00faf0aa00
| _,_=>0
def sB : Nat → Nat → Nat → Nat
| 4,0,0=>0x90805070150403020100506030501005
| 5,0,0=>0x1f091205070161d1c1a050701600041005072350c281a22072761f091a050126604191312050760425241a0507600040b05070150004100f052151b1012050701606031a050701604131202010061e081a050701604101812051760416130501006000c040b070d5
| 5,0,1=>0x100f05070e50414030501006000c040b050a500040b0507115061312050100604131a220121600040f050720504031a0207016041513120500604131a0217016000c0b05070e5000c1a2207275
| 6,0,0=>0x4131a0501003f704131a05010041704133c241a050770418131244050775a04131a05590770004130501382a60425133c1a0507704131a050701507000c2e0507200e60c04131a05074370414031a05070170c04131a05074d7000c0405072a276041312050100297000c1f091a050a600102e0507010e6
| 6,0,1=>0xc04131a22072170004100f0507016000c04130500406044a131a05070171f1e121a05070172d04131a050121700041322072a1160c04131a05074f7000c31050730296000c1f091a070d60c1f09601a050770413121a2b070170c044b2e05072170c04131a05074270416131a05070170413081a0507017
| 6,0,2=>0xc2f1a05072060c04131a05075e7041812031a050770c0418131a2207704131a0517014070c04131a2b075f700041a2b072911600042e050720116001a050732290e6000507012a290e6041813121a0517700040913050100604130f1a0507237000004100f05075000412050100296000c0413220a2a6
| 6,0,3=>0x413481a050701700041a220701296041013120501007001f1e1a0507326001f1e0507012a600041a05003229600040501002a2960004131a2b073260004132b07012a60c04351a5334077000c041a0739296000c041a3407526000c041a2b0a296000c042e050a2060013120501000e60409131a0501267
| 6,0,4=>0x1b13121a0507017000c2d2c050a29600131a0500320e60004102e0507326000c041a0736296002f131a0507326000c042e070d206450410131205077005a4b131a050760c04131a22075b7000c04105405076041d121a05070174918131a0507017002d2c05072911604091312050701704133c1a05074d7
| 6,0,5=>0x419131a0507017001a050a290e11600041a0507012760c04131a073a297000c102e050a0e60410131a220701700041a05013b2960418133c1a05077000c1f103e05076000c043534072a6000c040b0507206000c042b072a29600102e05070e1160413121a0207017002d132c0507326000c043e3d07296
| 6,0,6=>0x4131a05072360c044a131a05077001f1e1a050a11604131a0507012370413121a46070170c04131a05075570004131a07391160004131a2b0a1160c0413121a2b0772d18132c050701700041a0501212960414131a05010070c0413081a0507700041a050133296000c2d2c070d2960004102e0501216
| 6,0,7=>0x5072a290e116000c28131a22076002f131a050a116001f091a0507016000c041a073a2960413121a220701700131a0501210e60c040913050100700040507322a2960c04131a05075d7041413120501007000c041205002960c04281a05075c7000c04133d07516000c04100f05076000c102e070d0e6
| 6,0,8=>0x41a220729116001f1e05072a1160410181a050100704130f4c1a050770004132b072a1160004131a05074d600130507322a0e6000c131205000e604131a0507014d7000c050a2a290e600041a050138296002d132c050a1160004131a07361160004102e050a1160c1f4b1a0507217000c05072a290e6
| 6,0,9=>0x4133c1a05072970004132207012a604131a0507014f70004181312050060c04131a05595870415131a05010070c4918131a05077041312030501007000c041a220a296000c1f1e050a2a60004281a050732604131a0501004070004130500322a6000c041307392a6000c04132b0a2a60c04131a2b07217
| 6,0,10=>0x41013120517017041018121a0507747131c1a05070170004050a2a29116000c041307362a6041312050100407000c1f1a05075060410131a0501387000413050100406000c04100b0507604131a05070137700000c281a2207504131e1205010074513121c1a05077000c070d2a290e60004131a2207326
| 6,0,11=>0x4131a05010020700043c1a0507296000c041a050a2760004281a05014e600000c040b05075041513121a05077000c0422072a29600041018120507604101203050701704131a0501210e70418131a220701700041a05072711600041a2b0701296000c041a0b0507600042e050701206000c1f1e070d2a6
| 6,0,12=>0xc2d1a05072760004281a050a116044b131a0501217002d2c05070129600130f1a05070e6001a050100290e60c4b131a05075870004130501212a60613121a05070170c04131a0507237000c045605072060004130501332a60c04131a57072170c1f091a05072670c2d281a05072770013050a2a0e116
| 6,0,13=>0xc4b131a05586000c1a2c22072960414131a05170170413121c0501007000c041a070d276001f091a05071160004131a220a1160c1f091a0507017
| 7,0,0=>0x413050a2a116000c0405072a702970c04131e1a0501008000c04131205072a70c0428131a05074e8000c041013070d2a700000c2d281a0507600041305072a6f11700001a050701290e60c04131a055907208000c04102e0572077000c0435131a2b0770c0410131a0557078002d04131a0507327000c0413801a05077002d04130507012a7
| 7,0,1=>0xc041a05077d297000c1f041a050a297000c6b04131a050a7000004131a2b07016000c0410133e050770004130f1a05070170004101a0507012970413121a050701298000c13631a050a0e70c0410131a0507388000c04131a0507517000c69131a05070e70413121c1a0507018000c04138e1a2b07700000c04281a070d6001f041a050729117
| 7,0,2=>0xc2d041a070d2970004133c1a050701700001f1e1a0507016000c1a680507290e70c04131a05072a6e8000c046a1305072a7001f04131a0507327000c0413052b072a7000c04102e050720700000c042805072a6000c04131a0507837000c0413070d2a307000004130f1a05076000c6c041a0507297001f04130507012a70000041a050100296
| 7,0,3=>0xc04131a05078c7000c041305072a6e7000c0484131a05077000c04351a0507297000c1305072a700e70045041a050701297000c041a0522072970c04131a7234072a82d0418131a0507018000c1305072a610e7000004133c1a0507600041305072a0e117000c048d131a0507700000c041322072a6000c041a050729207000c0410135605077
| 7,0,4=>0x4131a0507012a298000c04281a05074e70000131a0501000e6000c0489131a0507700041a2c050729117000004102e0507016000c041a2e0507207000c04137234072a70c04131a05072a6d800002f131a050701600000c047305076160010131a0507010e7000c0413050a2a0e7000c0410181a050770c04131a0507210e8000c2d0405072a297
| 7,0,5=>0x4121a050701297000c04130507332a7000c136305072a0e700000c042e0507206000c0415131a0507700041a05070129657000c041305072a6d7000c041a2c050a297000c04131a0507407000c131a0507200e70004131e1a050a11700002d132c0507016000c1a050729670e7000c1f041a070d2970004131a0507014170c04131a050700208
| 7,0,6=>0xc041a055907297000c1a050700290e7000c1f1a0572072970004131a050732297000c1f0405072a29700000c04351a34076000c04781a0507297000c6b041305072a70004130507012a297000c04130507212a7000c864b131a05077000410131a05010070004131a2c050732700000c041a2b07296000c04102e0559077000c040572072a297
| 7,0,7=>0xc0418131a05072a8000c04288a1a05077000c0405072a62297450410131a0507018000c0413070d2a0e70c0410131a05220780c044b131a0507218000c04133e1a22077000c13771a05070e700000c04105605076002d04131a050a11700000c131a2c220760004130507712a117000409131a0507017000c0410882e050770c04131a053d07208
| 7,0,8=>0xc041a68050a297000c101a0507290e7000c0405072a2920700041305072a61117000c1a053d07290e7005a0410131a050770004131a2e0507327000c2d1a2c0507297000c0428631a05077000c137a1a05070e7000c0489131a2207700041a0507296611700131a0507290e117000c1f104b1a05077000c0413541a05077000c0469131a050a7
| 7,0,9=>0x41a0507012a297001f04101a05071170c1f0413121a05078000c0413050a2a61700131a2e05070e117000c04791a05072970c04131a723d072980c04131a050100298000c041a2c070d297000c04181305072a7000c041a050a29667000c131a050a290e70013121a0507010e7000c0464102e0507700041a050701290e7000476131a0501007
| 7,0,10=>0xc04131a05072070004131a05072011700000c31130507306000c1f04101a050a7000c131a2e050a0e7000c04641a050a297000c042c05072a297000c0410131a2b077041013121a0507018000c1305072a620e7000c1f133e1a050770004131e05072a117000c04133e05072a7001f04131a050a1170418131a2c050701800000c2d2c0507296
| 7,0,11=>0xc102e05070e6000410131205070170c04131a0507003f8000c041a050a29677000c131a68050a0e70c0410131a0507858000428131a05070170000041a050732296000c6c04131a050a7000c04731a05072070c0418131a4405078000c04131e050a2a70000040507012a296000c6c04101a05077000413121a0501007000c04130507382a7
| 7,0,12=>0xc1a0507290e6000c041363050a2a700001a0507290e11600131a0507012a0e70c0435131a5305078000c79131a05070e7000c04131a0507527000c04691305072a700000413120501006000c041a070d29667000c0410351a05077000c131a070d290e7002d041305072a117000c04131a050a207000c1a050701290e700041a05070029117
| 7,0,13=>0x130507012a0e6000c04131a2b07017000c0405072a2966700000c1a050a290e6000c1305072a290e7000c046805072a297000c04731a0507297000c04131a0507507000c1a050729650e7000c2d0413050a2a70410131a0507010e80c2d04131a0507218000c0413070d2a61700450413121a05077000413771a0507117000c04138e1a05077
| 7,0,14=>0xc6c04131a05072a8000413781a0507117000c04131e070d2a7000c048b131a05077000004131a2b071160004131a050a29117000c041a723d07297000c1f04101a070d7000c04130f1a05077000c131a2e070d0e7000c041a050100297000c2d10132c050770000131a0507320e60004101a050729117000c04751a05072970004131a2c050a117
| 7,0,15=>0xc04131a053d07828000410131a050732700000c04131a0739600000c04131a2b0a6000410130507012a7000c04131a070d207000c046405072a297000c04133c1a05077000c04101a050a2970c8604131a0507218000c040913050700700001f1e1a05071160004181a05070129700131a0507000e117000c1f1e1a0507017001f041305072a117
| 7,1,0=>0x4104b131a0507018000c0405072a29677000c041a0507297c700000c1f1e1a050a6000004131a05003260004131a2e050a117000004281a0507016000c6c041305072a7000004130501002a6470413121a05070180c0435131a05072a8000c04281a05072970c2d0418131a05078000c1f0413050a2a70c1f04131a0507218000c1f101a0572077
| 7,1,1=>0x2f131a05071160c0409131a050726800000c1a070d290e6000c1a05072a290e7000c131a0501000e7000c0413050a2a627000c10131a05070e70010131a05070e117000c04102e0507017000c041305072a207000c1a0507296e0e7000004131a2207016000c04761a0507297000c2f131a05070170c1f04101a0507218000c2d0413070d2a7
| 7,1,2=>0x2d132c05071160413121a0507010e8000c040507002a297002d041a0507012970c04131a050721208000c04131a05073f7000c04131a0507417000c0410131a570770018131a0507010e7000c2d132c05070170004130507012a307000004102e0507116000c04351305072a7004504130507012a70c0410131a0507878000c04130522072a7
| 7,1,3=>0xc1a0507296d0e7041413121a0507018000c04121a050729700000c04131a07366000c04137705072a700041a05072965117000c04101a070d29700000c04102e050a600000c05072a290e6000c041a05076f29700000c2f131a050a60c04131a05073b29800000c2f101a05076000c310405072a297000c10131a050a0e7000414131a0507017
| 7,1,4=>0xc04131a0507827000418131a0501007000c04053d072a297000409131a050711700000c1f1e1a070d6000c76131a05070e700000c04133e3d076000c047305072a297000c04137a05072a70c0409131a050701800131a0507740e117000c1f0413070d2a7000410131a050121700000c2d132c050a60000041a050a2911600041305072a29117
| 7,1,5=>0xc131a05076f0e700000c1f1e05072a6000004131a05013b6000c0409131a050a7000c04130559072a70004131e1a0501007000c041a052b07297000c1f130572072a7000c04137805072a7001f041a05070129700000c04132b072a6000c0413050a2a297000413120507012a7000c041005072a29704131a2c050701298000c041a050a29657
| 7,1,6=>0xc047e131a05077000004131a050133600000c2d132c070d6000c041a05072a29700041a05072a291172d0410131a0507018000475131a0507117000c0405072a3029700000c04102e070d60000131a050a0e11600000c2f131a070d6000c13121a05070e700041a0507290e117000c04131a0507277000c10131a070d0e700000c041a2207296
| 7,1,7=>0xc041a050a2a297000c0413070d2a297000c6a131a05070e7000410131a050a117000c040507012a297000c041a070d29657000c04131a05078f7000c0410751a050770004131a0507320e700000c2f1305072a6000c041a05073b297000004131a05012160004130507012a0e7000c101305072a0e70c04884b131a05078000c041a050a290e7
| 7,1,8=>0xc0405072a2965700041813121a05077041312031a050701800041a0507296d117000c04104b2e05077000c0405072a6f297000c04102e0507217000c0409131a070d7000c04281a05072770c040960131a05078000428131a05071170004131a0507322a7000410181a050701700000c0405072a29600000405072a29116000c04791305072a7
| 7,1,9=>0x131a05072a0e117000c0428131a050a700000c04131205006000c04102e0507717000c130507742a0e70c0410131a052b078000c0410281a0507700000c04050a2a296000c6b041a050729704131e121a0507018000c041a050721297000476131a0507117000c046413050a2a7000c041a05073329700041a2c050701297000c0410131205077
| 7,1,10=>0xc0475131a05072a80418131a0507010e800000c1305072a0e600001305072a0e116000c131a050a2a0e70413121a05070140800000c041a050727600000c04131a073a6000c130507012a0e7000c041a070d290e7000415131a050701700041a05077129117000c0410131a22077000c04091305072a70004131a050701407000004130507322a6
| 7,1,11=>0x131a050701290e7000c131a0507210e7000c04181a0507297000004131a05013860418131a0507012a8000c0405072a290e7000c04281a0507747041881131a05070180c0410131a0507588000c131a05076d0e7000c041a050770297000c1305072a6f0e7000c041a0507297b72d0413121a0507018000c041a070d2a297000c04131a05077f7
| 7,1,12=>0x418130507012a7000004281a0507116000c0428131a070d704131e1a0507012a8000c043e1a05072970004130507012a61700000c04070d2a296000c04281a0507017000c04101305072a70004101305072a117000c04751305072a7000c0405072a296e7000413121a051701700041a0507012966700000c13050a2a0e6000c2d28131a05077
| 7,1,13=>0xc04281305072a70004131e0507012a7000c0410131a055870004131a050100297000c131a070d2a0e70c8604131a05590780c04131a05077d298001f04101a05070171f0413121a050701800131a2e0507010e7000c041a050738297000004131a2207116000c041a560507297000c041013050a2a7000c04131a22070170c0410131a0507338
| 7,1,14=>0xc04691a05072970004131a050a0e1170004131a05070120700000c1f091a05076000c04761305072a7000c0414131a05077000c6b0410130507700000c04131a220a6002d041a0507291170004130507742a117000c18131a05070e7000c0405072a296d70004131e1a050732700041305072a30117000c046a131a050a700000c04281a050a6
| 7,1,15=>0xc2d041a050a2970004131a050a2a117000c040507712a297000c130534072a0e7000c0413050a2a3070c1f04101a055907800000c13070d2a0e60418131a440507018000c1f041a0507207
| 8,0,0=>0xc04131a070d0e70004131a050771117000c1f041a050729700000c0413050a2a6000c6b04131a050770004131a050701297000c04131a0507217000c041a057207297000c04131a05073370004131a2c0507017000c13631a05070e7000c04131a05076d70c04131a2c0507298000c041305072a6f700000c041305072a60000041305072a116
| 8,0,1=>0xc041a2c05072970c0410131a05720780c860410131a050780004131e1a0507117000c04130534072a7000c04133e1a0507700000c0413070d2a60c04131e1a0507018000c0418131a05077000c041305072a0e70c04131a680507298000c04131a05077070c04131a0534072a8000c04131a070d2a70c2d0410131a050780004131a2e0507017
| 8,0,2=>0xc04131a050700298000c04130507712a70c04131a05072a6180c0410131a0507208000c0413631a050a70c0464131a2e05078000c0469131a05077002d04131a05071170c04131a0507712a80c2d04131a0507018000c04131e1a050a70000041a050701296000c04131a0507387000c04131a56050770c1f0410131a050780c0464131a0507298
| 8,0,3=>0xc131a2e05070e7000410131a0507017000c04641a05072970c04131a053d072980c0410131a2c05078001f04131a0507117000c04131e1a070d70c04131e1a05072a8000c041305072a707000c041305072a6170c1f04131a05070180000131a0507010e6000c041a050729667000c131a0507290e7000c041a680507297000c2d04131a050a7
| 8,0,4=>0x4504131a0507017000c04136305072a7000c04131a05220770c04131a2c05077480c0410131a0559078000c04131a0507207000c2d04131a070d7000c041a050729677000c131a6805070e7000c6c04131a05077000004131a0501006000c04131a05077d7000c04131e05072a70c0413631a05072a8000c1f04131a050a7000c1f04101a05077
| 8,0,5=>0xc041a053d072970c0479131a053d078000c04137a1a05077000c1f04131a070d70004131a0507291170c04131a0572072a80004131a2c0507117000c0413771a050770c04131a05070129800000c1a0507290e60c04131a2c0507018000c2d041305072a7000c041a0507002970c0410131a68050780c041088131a05078000c0435131a05077
| 8,0,6=>0xc041305072a62700000c1f1e1a050760004131a2e0507117000c04131a0559077000c131a0507000e7000c1f131a0572077000c1f041305072a7000c0413781a050770c04131a2e050701800000c04131a2b076000c04130572072a7000c04131a050a297000413121a0507017000c04101a0507297000c04131a2c050a70c046410131a05078
| 8,0,7=>0x4131a0507012a7000c0479131a05077000c04131a070d2970c04131a05072a298000c041a050701297000c04131a2c070d700000c04102e0507600000c2f131a050760004131a0507010e7000c04131a68050a7000c10131a05070e7000c131a053d070e7000c2d131a2c050770c0410131a0507008000c04131a2e050a7000c04101a2e05077
| 8,0,8=>0x4131a050700117000c0409131a05077000c04131a2e070d7000004131a0507326000004130507012a6000c131a0507740e700000c041a050a296000c041305072a2970c0476131a0507008000c0464131a050a7000c04132c05072a7000c041a0507296570c0410131a053d07800000c041a050729600000c2d132c050760000041a050729116
| 8,0,9=>0xc04131a0501007000c0410131a05077000410131a0507117000c0475131a050770c0464131a05072a8000c041a0507296e700000c131a050a0e60c0410131a0507018000c04136805072a7000c0473131a05077000c041a0507290e70c04131a050771298000c04132e05072a700000c131a05070e60000131a05070e116000c131a0507010e7
| 8,0,10=>0xc131a070d0e6000c131a05072a0e70c0413631a2c05078000c0476131a050770004131a050774117000c041a0507296d7000c0428131a050770004131e1a050701700000c0405072a296000c04641305072a7000c0410131a050a7000418131a05070170c04131a2e0507718000c04131a723d07700000c041a070d296000c041a05072a297
| 8,0,11=>0xc0413053d072a7000c04731305072a7000004131a050a116000c0413121a05077000c04131a0507657000c0410131a070d70c0410131a05072a800000c1305072a0e6000c04131a05076f70c04131e1a6805078000c31041305072a7000c04130507002a7002d04131a05070170c0410131a05070e8000c041a050771297000c131a0534070e7
| 8,0,12=>0xc04131a0507012a8000c041305072a3070c0410131a05077180c04131a2e05720780004131a05070e11700000c04131a220760c04104b131a050780c04131a0507010e80c0410131a05072180c04131a0507742a8000c046a131a05077000c04131a052b07700000c04281a05076001f04131a0507017000c04101305072a70c04131a057207298
| 8,0,13=>0xc04131a050a2a7000c04130507012a7000c04131a7234077000c04131a05073b7000c04131a050a0e70c04131e1a0507008000c04131a05072a7000c2d041a05072970004131a05072a117000c04130507742a7000c04131a05076e7
| 9,0,0=>0xc131a05070e60c04131a0507007000c041a05072960c0464131a050770c04131a68050770c04131a2e050770004131a05070160c04131a05072970c04131a2c050770c1f04131a050770c04131a05720770c2d04131a050770c0413631a050770c04131e1a050770c04131a0507717000c041305072a6
| 9,0,1=>0xc04131a0534077000c04131a070d60c04131a05072a70c04131a05070e7000c04131a050a6000c04131a050760004131a05071160c04131a05070170c04131a05077470c0410131a050770c04131a053d077
| 10,0,0=>0xc04131a05076
| _,_,_=>0
def sW : Nat → Nat | 4=>44 | 5=>52 | 6=>60 | 7=>68 | 8=>68 | 9=>60 | 10=>52 | _=>0
def wA (i : Nat):=fld (dB (i / 512) (i / 32 % 16)) 64 (i % 32)
def q1 : Nat → Nat → Nat
| 0,0=>0x3ffff007fffff0003c000007e00000003c030007e0180000331c0006180000003fff0007fff8000033030f0618180ff03f000007f80000003c1ff0ffe01ff000001c00f800000e703f1f0ffff8180ff03c1c00ffe00000003f1ffffff81ffff03c03f007e01ff000331f0ffe18180ff000000007fffffff03f03ff07f81ffff0301f00fe001800000003fff8001ffff03f1f111ff83830703ffffff80000000030ff00fe07f800003fe3ff0638d8c1803f030f07f8180ff0331f000618180000001c00f9c7273e703f1c0007f800000000e0eee007c7cf803ffc0007ffe0000030030006001800000000eee00007cf80001c00f8000000000000000000000e7
| 0,1=>0x3fc0ff81fe0018033e30f061fd80ff000000e0000000f80331c00fe180000003ffffffffffff18000e0eee007c7c1803f1ff1fff83ff070001c0001c7200e700c1cf0f9e007f0003f1f1ffff8383ff03ce3f007e7dff0000000e0000007c000001c0001c72730003fe3ff07fffffff03ffcf0ffffe7f0000cfc0001e7e000003fff0007fff8000030030006001800003fff0f07fff80ff0330000061800000000e0e00007c7c0000cfcf0f9e7e7f00003fc0ff81fe00ff03f03f007f81ff00000fc0ff807e00ff000000001c0000e703f1ff0fff81ff00030000006000000000fe0ff01ffe7fff000e00e0007c00f8000000001c0073e7000fc00f807e0000
| 0,2=>0xc1c10f9e020300000fcf0f81ffffff000fc0ff9e7fffff03ffffffe3ff8cff0031c01f8182000703fffff00000000000000ee000007cf80001c0001c7273e7000e0ee0007c7cf8033030006181800000f1cfff9f827fff030e3000607d800003003000600180000031c0ff818200ff00c1cf0f9e027f00000fcf0f807e7f00003e3ff001ffffff000000001c00730000ce3ff01e7fffff0301c0006000000003f000007f80000003c1f0007e01800003fff0007fff8000033e30f061ff80ff03fff0ffffff80ff000e00ee007c00f803ffc00ffffe0000030030006001800000cfffff827f8cff003fffff81ffff18003e00f001fe00ff00ce0f001e7e7f00
| 0,3=>0xcfcf0f827e0c0003c000007e0000e703ffff1fffffff07000000e0000000f800000000000000e703303ef06181fcff03c03fe07e01fff80331f0f07df380ff033030f07d81f3ff03c03f007e01ffe703c1ff007e73ff00000000001c00730003cfff0ffe7fff00000e0000007c00000001c0001c720000000e0e0e007c7c000001c00f9c727300000e00ee007c00f80001c00f807200e703ffff007e01ff0003fff0f0618180ff03f03ff0618180ff03f03ff07e01ff00033030f000000000003fc0ff80000000003fc00001fe0000003000f0018000ff03ffc0000000000003c03f000000000000cfcf0f8000000000c00f001e007f0003f030f000000000
| 0,4=>0xfc00f9e7e7f00033e3ef061fdfcff03f030f07e000000000fc00f81fe00ff03f03f006180000003f03f000000000003ce3fe07e7dfff803f03ff00000000003fff11fffff830703fffff07fffffff03ffffffe3ff8c1803fe3ff07ffdffff00cfc10f9e7e0300003fc01f81fe000703c1c0007e000000033000007d807300
| _,_=>0
def q2 : Nat → Nat → Nat
| 0,0=>0x3ffffcd7fffff7b03c908007e28280003c93f457e29ff290377c08879d6005203ffffcd7fffff7b0334b4f2e99795ff03fd9bb7ffbe6ad603dbff7ffe69ffad0153d33fb8d2d3e703ffffffffffffff03dbdb3ffe686a8403ffffffffffffff03c93f457e29ff290377f7fff9d7d7ff000000006fbfbd7b03fdbff7ffbfffff0353f77ff841d7ad000037778001d7ad01519111b882830703ffffff90404284030274486841952902ac2cc0430d0c1803fdbcf2ffbfbdff0377f7cd79d7d77b0153d33fbcf2f3e703ffc8887ffe285202ae6eee477d7cf803ffc8887ffe2852034137457801d72902ae6eee477d7cf80153d33f9040428401109032a89291e7
| 0,1=>0x2640880144001003befcfaefffbdff022424e2411514f80377d3bff9d642d602ef6fcd576d6e1802ae6ecc476d6c1801519315b882c3070153d03abcf2b1e700cb4b0d16686a0001519133b882838703ef7fcd7f7dff7902882e4446297c280153d30d3cf2f36302ac2cc06fbfbd7b03ffcb8d7ffe6a5200cb48081668280003fffcc87fffbd7b030034406801952903fffcfaffffbdff033480806996005202ae6ecc477d7c7800cb4b0d16686a000036c0ba81d600d603fdbfc57fbfff7b0002403a8040008401519032bcb2b1e703ffffffffffffff034113057800420000ac088007be285202ae6cea477d3cf801519337bcb2f3e70002400800400000
| 0,2=>0x410101100002000002430d01d7d77b0002403a8669bdad02ae6cfac34d0c9c001080108082000603ffffff9040428402ac2ee6473d7cf80153d33fbcf2f3e702ae6eee477d7cf80334b4c06997957b005183379082428603ae7cc86f7dbd79032434c069159579001080328082008600410305100042000002430d00404200002424c00197957b015193053cb2f36300882c400629bd290353c0087840000003fd88807fbe285203dbfc7afe69bdad03fffcfaffffbdff0334b4f2e99795ff03ffffffffffffff02ae6eee477d7cf803ffdbbffffe6ad60310b472e80195ad008a6c7a82490c8c002667cd0145461800240080019600520088080006282800
| 0,3=>0x8a48080248080003d99832febab9e701dbdb1dbeeaeb07002400a2011400d000108032809200c603bcbef6efbffdff03ed3fe77f3dfff90377f4fafdf7b5ff0375b7f7fdb7f7ff03d9bf77febbffef03dbff4d7efbff6b014113053c20f32103cb7f4d7e69ff2902ae4888477c28500153c0083cf22042008a4a0c066868000043430d14606200002640aa015400d00012c03a80d200c603ffffcd7e69ff2903fffcfaf9d795ff03fdbff7f997d7ff03fdbff7fe29ffad0334b4f2800000840036c0ba804000840036c08801d60052003480b2819600d603ffc8881040000003c93f451000420000cb4b0d1040420000c90b0516286a0003fdbcf290000084
| 0,4=>0x240080668280003befefeeffffdff03fdbcf2fe2828840002400801d6005203fdbfc57996425203fdbfc51000420003ef7fef7f7dfff903fdbff7900042840153d119b8c2830703ffffffffffffff02ae6cc8434d0c1803ffffffffffffff00434109104002000012c01880c2000603dbc8087e682800037593857db6f373
| _,_=>0
def p1A (i : Nat):=fld (q1 (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2A (i : Nat):=fld (q2 (i / 512) (i / 32 % 16)) 64 (i % 32)
def wD (i : Nat):=if i < 144 then (wA i,p1A i,p2A i) else (0,0,0)
def wS (i : Nat):=if i < 144 then wA i else 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wdok : span (fun i=>(p1A i==pBt r1g (wA i)) && (p2A i==pBt r2g (wA i))) 144 0 = true:=by decide +kernel
def SD (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWD 8 wD (pk&&&15) (pk>>>4)
def SS (s j : Nat):=let pk:=fld (sB s (j/256) (j/16%16)) (sW s) (j%16); gWS 8 wS (pk&&&15) (pk>>>4)
def hA (s i : Nat):=fld (HT s (i/64)) 32 (i%64)
def iH (s h : Nat):=bsr (hA s) h 11 0 (NN s)
def CN : Nat → Nat | 4=>15 | 5=>289 | 6=>2677 | 7=>6295 | 8=>1017 | 9=>17 | _=>0
def CH : Nat → Nat → Nat
| 4,0=>0xf805938ae0e5ee88df183b97d4f4d689d3d76ca7bbefeff7a7c4a5eb930b31ed8c9de08884afd53376d240da37b892dd32d7e92b2f12f4b309c1c758
| 5,0=>0x3284b4b631c313d0317f8f0230cac40a2fe781e02fc0b5892fb6ab602ee288c62e2940a82c9aafa22919896129143b5427ec75f326c7c9d424dddf6824ad3c31245d5aad2339a12d22dfa8871fb567ea1f07d8c61e768f761e643b5f1e1862bf1d099fd21cddb97a1b83a2141a0eb3a619920e971981553e1890807f181e9f5b1800f7b51793aeb9172c9d061630d79215fe158815d17d5c1547104c13ee21a013a9b07813578e8e1321e5e0131a84a3116708071142ddb210dbc0720f5e7b850eaf38760cf2f3750cb1d56b0bc895a50b00376c098a886a09102ec6075e70070708bba306636b77059c713305842ba2054616f20139d3320063286a0019388e
| 5,1=>0x69c3d8b9692b56b968b2af71682ca80c6782d9d264d5660364bc67d4626a2ba960d5e644605263c25f36042b5eab7aa85e0bbb075dc0712e5ce6e8a65c70bbca5abc07175a573d8358f9c35157fe85be579b6c9f569db816566ed88e5616a2f75080b6044ecb1d0c4e836adf4de894484d7a77124c3dfa8f4bed53754b55de364ab3884c4a19e5694983bd314936177d479bbef14720da5d44b61f30445888ac443b6fb843d3063e439bfcc4416c75f541215719400b0b0e3fea71743fd3cf973ee66a1a3ee19ce93e889cd73ca5e9f13bf478af3a7726ac38dfc1ad3853665d37895f8b3769e0be373d92d7363e80f834abeb5f3367879e32f2a66d32bf4b5a
| 5,2=>0xa36666baa306b5b2a13d4a2ba08cf2f99fa3f7409efcfe659ededaa99dae41659c03b9fb9ba2b1d89b05b3079a48e67c9858e87697dd63f0970525c695ffebf494778f1f94431610940a7e0f9406d2dd92c77f1f90c666888f9a7a4b8d9d18dc8d7612558d6955618ab9340d89f96ffc89c2ca668780281086762e0c84afd53384a0113884942b69839b3938830038f982ecb43b81a87d2f8136e4d280f039567f4aa0b47e39409d7e3844ec7bf4548479d9983079d3e98879ccff1277ac4aad773477c576aa5f99761bcb1674a677f874317fe172df176e724d1a0170292dbc6f5dfbde6d36f6b46b8e9ae36b4fda406b3578e16b1a0e106a605ccd6a129a7d
| 5,3=>0xd983b783d963503dd83ed26dd8203c46d8056d0dd41a97f5d38e9142d32e2a22d2db0c34cf3f5acdcf3a17f4cea89fd3cd3d6625cc00e85ccb6b1e3bcb01816bcaebbed7ca285455ca17329bc9fc5aa8c91dc55dc7e05714c72c086ac72983f4c4ce3e0ec3f438b9c3d0d054c39994cfc27c90dbc207b05fc1bc7410c0c22b2cc0a7052ebf4836f4bead7150bd530ecebbb37e98bab7c0bcba8f224fba431394b9116298b821044ab7cea93ab70c0f6fb6e2868ab60e878eb5e7639ab33b32cdb166c7feb05aefacb0479697afeea064ae45fe9cadad5935ad2d38efabcecf95aaba5d20a9f1d8c4a7ed5b5fa74e2696a6f658a1a62baf9ea5b28a27a52203a4
| 5,4=>0xffa04fc8ff8b0ee8ff6c6b3afb4fb0fdfaaca3defa049cc7f9be4532f8e3f2f9f88b28a7f7b19f76f4e18660f4183d8ff294f965f22b2f43ef248ca2ee1fa676edf47ad4ea049bbbe5862332e4886530e47ff8afe4053693e30080c5e22aaad6e12abca8e11f3e95df21c59ade91d209ddf45530dc44127edba37c91dad733c7da828e47
| 6,0=>0x5ae8b3105ad5660059eaedc05794a500567c48805628211055c39fa0559db200556ec93053cbb2d052db8210509a59304f3cf3604d15bce04cd338e04ccd48f04b5523404252c94040de7b703f5dc0c03a91cdf03929111038b4716038a4c8b0384468c037ea41d03616876036105f803461bc8033e1b7a033845b3032e607c031b621e0305cf1a02fd07b002c095df027ce4d10278c8bd0272a4eb02536a86022250940217ceb70206223a01fb3a4c01e4d08701d7cbda01c72a7901c3a7ac01a33d06018ad6f10166cba7015477ec014c6cf4014b99320142d5e60124d03500f6c28d00cb8508007f499000763efe0033e5aa000e1c300003e5d700029e3e
| 6,1=>0xac7aecc0ac3ca340ac1cbca0ab5ac880a818b1d0a68de260a583f0b0a5525900a2923fc0a2269140a1852270a16a2db0a0db8dc09f5a2a309e1eede09d02dc909c3da0909add65609a1d92d098d604f098ac6b70957b5a50951ba3b08fc116208d5097b08d08ec708cc4b4208ad3ea6089e5def089a08fc086cba77086b8bfb085c924d0853e9a2084b5d80084a011b081fac2e080b09b507ec483107c9c03607acea08078bc70c078aa58c07722b43075f1249074eeaa40719351006ecfa1606d86da806ce303306b308390686c79d0676f5210671b05b063b3f450620ccc306195d2e05ffebe205fc7b8305f958d205f213c105eb856d05e1463305d85035
| 6,2=>0x10ec4e6b10e60a4210e4cdfa10df51a410b2715e10a83fe510a725dc10a2e78010916152107faaef106c8c781069aa1a104f51af10276bc710171a320fbd06d70fbc5c7a0f8239120f7a1d4b0f2653360ed5e2e20ec1d3960eb965b40e8224a80e464da70e427da80e37e9980e2465090e1552a30de167f40dd8fbde0dafa9e50da0ad3e0d9a6f530d99fd0c0d927b280d79fb8a0d504b070d3bde420d354f530d26f74f0d15706e0ce578d60cc1c7270ca248900c9b786f0c57d0940c4023a10c356c680bf09adf0beefde50be3971e0be2a4520bd07ee90bb76b450bb28c860ba3e3880b86b5d10b7e9df40b5dd75a0b17e4b20b08c03d0ad7dacf0ad03049
| 6,3=>0x1776465e173f99a917305ec017243664170a0fd016e47b6f16cdb9bd16cd9e7116c50af016bd52d516b3b31816a07ff116984b6f1685630c165f8d9d165dd0071604de5115e888d415d3399d15d17d5c15c0c515157e223115746988152e96f11513a9651513545614cd4bfc14afcb5f14a52988149e587614995aef1494c3a7147966071440fdf9141d36f4140a667413730afe1336e6191325efae12ff283912fcf9d912ef015012e8c91312c29b1812c0006e12bbadd012ac6da61270095f1217132c121622ab11eb734111e500be11dada3e11cbb82f11bb43c911b0369f11a0af771176ba6d11708ded11679a831148aaca1132a1dc1125b99510ecac0f
| 6,4=>0x1d9922b61d96c6381d84351a1d7130011d21d0381d1839ce1d16b08e1d099fd21cced6541cc7902f1cb18fc91ca3ee681c9df77b1c9921001c81a9ec1c5616a91c342f6d1c08cf581bf8d2ba1bee787e1bc8e0631bc2e5dc1b9fbeb41b9ccea21b86bf4a1b7ac2191b4f62991b1a55551b17d1231aed08d21ae375191ad7ead11ad5e0fd1aa99d991a9fb1651a966df91a7e953d1a76ef2c1a604b061a5d032619f822e419f71c0219e4070a19cbf4e419c362a419b6b62919a299311997129119917df21981f55d193905711936840c192f30c1192ef6c518e8591518699ee61854f60618163bc418153f9317ecb68717bd4b6f17b7d9d917b606b417af6f1f
| 6,5=>0x234abc9123466a87232cad6a230c570322f2808922d9de7e22b13c8b22ac2e57229cf477227caac0225fa355225acf3b220d0aeb21fdda4e21b048e9219d2f672168392d2157916221477dac2131dd002120f111210d725a210574d420e565d820dab93820c7834920bc30b220ba67bd20b3abb220a9a98720a4bb882079fdc820754f8720733eed205b97712024b2b8201e20841ff65e451fe85de71fa541c51f788f7d1f7744231f6bba4f1f57ac741f3553eb1f20c39f1f1b57c31ef8d40e1eedb3541ee454081ec0f8221ebade691eafcb731eab30551eaa1d8f1ea4dab61e992bfb1e8486c31e64945a1e1fe36d1e1862bf1e1362951de4963f1dafa3ca
| 6,6=>0x2af4c4462ab749032a99237f2a8745512a476c8c2a46d5fa2a1d33ce29fc14d529d9801829ce6b2829cb8b7229bea13a29a6693729a458e12998d54e2992f1b129742ca8294fa0382948568a2916459528f97a9028af7f3528a08b6328781cf12877ec95286f42d7283ac411282dea7927de4aa027db4cdd27da879d27d9bea627d747e627c61517279f4639273c4f48272aba8d2710892f26f6b0d626da2b9426d94121268bc3cc264dd9c1262625cf261a987c25fd2fd525f91a9825c64b3a259ecf882532088225270fcd250e7592250ca54924daf90524b8a3b324a653b62490980b24864b7124667c162425992423e97d662385a39d235c3d3423598d47
| 6,7=>0x30b9489430b1ac32307d99fb307cfc413051abd73016dfc3300f9c34300d66c12fef99812fe910d52fda4aff2fda3c922f9ee3592f91418c2f82d6ca2f77caf32f697e682f67a4cc2f52462d2f3dab112f2caf712efddd6a2ee526362ed1e8e42e7a0b3c2e639d722e53e7262e4e0d322e4b98a32e1aa7a82e197cad2e0d19a12dfcb2132dfc94cb2df309fb2dd663552dcf78dd2dae82012dab443e2da956042d96a2342d906c4b2d60c7802d60a3462d5c89762d1850d72d14a4ad2d0392952cfa1e202ce5b1972c8b852f2c74c9712c27f4d32c031b962bc4be1d2baed5402ba125432b91f9992b8ca9172b79bcea2b46303a2b2727682b0915202af71e32
| 6,8=>0x36aabd1136a9f47a36a1bbab36920d97366f7f38366b6264364c5a463626788236240fd0361e3637361b440135fc793435a0e9f035a007c7357fa452357cb9c0356f21083558a98335262a0135079b5334f988c434c726ee345b2db134421814342a3766341fb5b833f327f233ecf86433e921e133d9b45333c01eaf33be4982338b8b5a337143473362e594335ac2b63347686a333e10ba3312722533104438330b12c332e51a8732c1dc3f32bb575932a7b236328f424332880c6c32848013327ac63d326b43873244879e32207721320b201f31f7d77831f35f5031ef6bb331eb7a7431e8a817317aaa50314cedd130f47e1c30ecd16e30cb178630bf0254
| 6,9=>0x3c6461383c57ead33c1f50eb3c149a393bc92ab73bc028f63bbd39c13bbb88b33baf2cf53b5f7e7b3b22c24f3b0b942c3ad8e40f3ad23c643acf4ce43ac5235d3abd12b33aacf3dc3aa2d9c73a8686533a7278fa3a675c843a569ea73a1dc12a3a03a9a939d378543986b80d3982ca2b39829a8639434295393ae59f3923b165390d4d4839085350390352ff38ece87f38d78a3338b3dd2938aecceb389f9dba38988fb53890d68838725b8c386d2b823855e7f1382cf9e0381b43ab380c4b1437ce8e0137b9e35b37979b9d37922ed0378f5beb3778154d3768424c3721334b370176b336ee81e036ebace736dc6a7f36d6ae7136ce6c9836b79d5236ac72e4
| 6,10=>0x43fbc4d343e6292043b11b6e43a4f62d43889efa436f00f9436d3429431921c74319002e42d5f6bc42bcce4a42b18d4d422df73b420d9c61420369654203067741f6e26041f0354641e5bf6941a13cee419a7dc94198ab7a418d1b024181cb02417bd410416f778d416ce99f41564e2e414a3862414952d84129e6504127f7574127939540ebfb3e40c33acf40b3f659403e3c3940221cd43fea71743fb409033fae00153f4f20ec3f3cbee63f3be9453f1d93d43ef5d3d83ec94b263ea9f8bb3e9f55753e5611593e37ad5b3e09334e3daf1dde3dae17253d900ccc3d7f30a43d6343b63d4b0c333d39a0b23d1a36a83d18bdf43d143ef33ceabd813cb32ae1
| 6,11=>0x4a4b13564a1fb70c4a1eba7649f1768f49ae055d49a30b2349a15422499d3391499cd6c64980547c4970a668496f5f89495cf4504953a05a4936d33a4931b4d2492907f4492380c7491d62b5490257ca48f51a9a48e10e1448cfc3a248c8bf8b487b9630483c44ec481a6cbe481947bf480539f647c4b83147b5f2af47b25bb947a2a789479f64d447873b01475c96384736237b47359bb3471beb094718a4334700e8e046fd247b46d391424687c2b04649681b4647824f45ef817845ccc2e545b2664845807408457d2570455b73214530d7c645272436451ebb94451607214510a8ce4506261044ff948a44f003a644b64e7544ae541d44653cae4425015d
| 6,12=>0x500e82cd500374b34fcf68284fb9f7364fb175c74f9509d74f92ef354f8fd23a4f7d08de4f55fc804f04c8d54ecb75c34ec799b64ea81ae94ea709de4e88a44d4e7fef1b4e6b751b4e5a62f24e4be5714e1a48694e129de34dedffc04d9ca4b34d9aaca54d93f4bf4d86d92d4d7e8b084d70dfeb4d561f134d47e6bc4d44c12a4d1d8a844cd5a3e64cb99aff4cad36fe4cab77a24ca7c2144c9cdced4c94e8604c8344694c82f1a44c7c503d4c75f08b4c6f19ad4c6f06434c632e3a4c61183a4c4b5f044c32d0554c2d0e834c2bc3784c1dcb194b8a497a4b7f98484b4890444b343ba74afb7ed04af636ad4ae6b6714ae5fb5d4adbb6934ad764ae4a8ffa2d
| 6,13=>0x55a9f0de55a987ed55a4acf65589c5b9557dedb0557d1c9e5572d04e556c4c15556c304155443d115519d7095517a2ec5502ec8855026d6354e0fd4b549e5a33548a07925469c694545fe4c95449d4d2542e414754186acc540d0f6353f9dd1f53dd6e7a53d1953f53c339e653c113c653954fa553833981536c886e53598af153555e38530ae5b152ba6d6c5297654052911109528ec0435283ef8e526d2c2e5263cf9d5247b74a5231b3975230921752139ef751f2871151b560d7519eead9519d052851765627516c7f48516270e5515b7877512ffef7512b0c575113771c50fb6bb350d0b22550ad6dc150646ff7504f3312502cb8fa5023c3bc501ba856
| 6,14=>0x5d12892e5d11c4e45d10545e5cf1e6555cef5f0d5ce4c5765cd55d325ca003b15c96ca375c9669345c96168e5c396b395c1ef9e55c0de2785bfd0afb5bc3ec8f5b55a7155b48ecc45b3358675b274bfa5b0152cf5ad754675ab94cb95aa2f74c5a7e2f805a62b48b5a469a425a27dc265a1ce8715a0a28e359e3477959c705c259a69b7d59a2db4b599efd3559524d5f590013e458f771f4589a8bed585fb653584677875810048e57fe648557ec9bbb57eb1dd057df9e5d57747fae57735832576a649e5769a07957603e6557455193572e35255707694e56e14c4c56c48fb856a5a9ce5659de94564ab96c56231271561a4dc7560d90d355f5d0ea55dc5856
| 6,15=>0x63b75651638c1581637f17c66364daa16353d9b76334616b633129746324e859630f8b716300127c62af4b90628ca8a26257e857624dc48f623e444362183fbd6205327f61e37a3461cf7d2b61c508316165f777614e9416614be98a613bc028610f49ef610b9f0d60ed7c2760e9d5b460bbe0df60aacb4060a3dc9160953142606275cc603f94a46032a167601ab039601231d46006e8f25fb41a7b5fadda325f9aa7fd5f86fe8d5f66af105f5e428f5f567b235f5003f55f3596435eedbef65edcb3405e9d37475e98dd3b5e92bfba5e84c76f5e7dd3dd5e5176955e3b37e75dde4a4e5ddce5d25dcdadea5d7c383f5d79bb7b5d5e94f35d55b60d5d5256d5
| 6,16=>0x6aa0f53e6a69d4ae6a47ade76a3e25c46a32da166a31c1a06a1ba59b6a0ac76769c58ab669b3614e69758c4769660dcd6961ed68695d83cb69523f54692f1706691f225a68ca4d9d68c2c60768be3ec8688654a86845d8836802c6b468007eb167fb434167ed5a1667c210b76782d9d26779e92d6775b0c5676d878d675f11476752d2af674476a46722bca6671fcab56713e69a66ac29f66690a46966781e4d66527cd7663d0bd76630a4ec65f31aec65d9038565c9386e65c9361365c422166597100764ef1a7164eb307c64d9c90f64bcef4164b6676f6470668b6467a9376455229864511b8d6446ed4a640e71776409b27363f5501063f4087763c5ff88
| 6,17=>0x718040a17175fc6971753c1e714f179371418ab9713f92de7139485271381928711bfd5571155b2b70f40f5b70eaf4f770d9902170d6e30f70d5f10d70ac0e8f707bd67d706130257021201e7014dfe56fe5a06f6fdf2c546fcf943b6fab93786f5dfbde6f3cbfe96f1046e66f01dc016ef676b26ed194126ebe43656eb18c786e6eeba26e5e4d786e4664356e41446a6e3055686dff06ad6de70cdc6cfb15de6cf648ad6cf141006cea7bf66ce891066ce58e9b6cc1f9006cbb2d9b6cb463a06c8fc8286c674e176bdb73e26bc273086b93c1206b866fbc6b6c37cd6b63957c6b5bcc516b53fbd66b1ba8a56afc5e8f6aca668d6ac1d3d56aa79dcd6aa6c282
| 6,18=>0x76c6346976bc884676ad33f47698ce9276964efb769339dc767f508c766e31db762896b97625ce1c7622ae587609b68876070b3d75e58b8975b9267275b1a92875ab4f0b75a65bf2758b73887584bbc17570bfe9756e6600756824a675652f79755206037540e8d07528d37f75251400751c935d751a822574fded5274f3b3b474e364db74e2960374ae8e87749caabf7490af22748834847483cc2d73f9c02373f8992873f5d7f173f0410b73e1adaa73cb43e573c23cd97377ac307362fb657345838a732b903d7311c9587307f0d272e7041272ae36c072adbb6572a45ab572940d6a7270bfdb72451faf7242c1bf71f8eaa371ca661771a1141e7197ca5c
| 6,19=>0x7dac14dc7d9ad5917d94036a7d749bbc7d72bf777d29afa77cdcc0427cd9c34e7cd361847ca281bb7c6f78857c37266e7c33dd5c7c30388c7c23d1a17c16cf157c1638be7c06a9cc7c02b4f37bfaa1ff7bdadbb17bb4bd5b7ba9ba007ba366057b9fc2777ad6bb067ac023667ab44b5d7aaf368c7aa994247a91ea2a7a2c8c4f7a2389e27a07d03f79e32a2379dd0bce79db17fb79bc21817956ea84794d47b479458764792b1cf27922fa877915075b7903b72078eccf8e78ebd20978dbc68178b8850978a281567892dbd6787efe167807a2df77effd4477e0abc777cb672777b5eac4776d51657737138d7735d45d772e3a08771759e7770beedc76d7ffce
| 6,20=>0x8468d24a8466b9c0845f3479845c5e6a8450a4e284330c718431d7fe8406f7e78405d0a883d1d39783cd4da783bd4d6483b339d383b09c9d83932b95835a70fc83256d3682f1230882e8696482d5c19282d24a608273b30c8260ad6e8258483b824d2ae381f2b47581942d178186da5281629a3a81583e15813f510c813ecd3281394e91812ec1b0812088da8104a6cc80fc260b80ea4ea180df868680c007b980bbbf1880ac86888067de087fe489eb7fcc8cb47fb8d8357fac57ff7f92c64b7f4bbef17f3eddb47f3a1dd37f33f1c17f2e21c47f124dc97efb80b77ed950b17e7d7db97e3752d37e1a71067e11a9227dd571437dc17ad37db53d6c7db00285
| 6,21=>0x8b96b00f8b8a3e3c8b858d008b2db9818b21abca8b1140928aec42158aebca1f8ae2912e8ab4af758a55ace18a18499a8a11307789daedd689d4bd0489c34845899ae518897216f3896f9c91896dafcb89187a0688f5ceb088f36beb88ad3b7e889abcb088963d3988880ae7885ad93d885a47d98857e64f88485e1788404aea883c91158838ef5b881cf553881146fa87dec3d287dae79f87af886987770dd68768e8d487639ec3875e49e6873c26ca8739eb6987384d10871b677386f90edf86f36b1986b22db486097c7185f435f485f30ccd85db961885d2abe785c4d4be85bb97bf8560379884f9582984f8a17d84e59b9784db541e84bd482384942b69
| 6,22=>0x9159022b91522dad914b6e239126db009111e742911085b1910790e390f9b95390cb35f990c7f5f490af9a3e90a76b8090a0be60909a6a659067b6a7903dc81b9021cf539003afe18fdec9cf8fcdbf668fb85a768fb814708fb7f6cc8f9653808f4a07908f448c228f1891a18ef700be8edfded58ed21c5b8eb5a9368eb3f4378e94756a8e7601b68de07e778db4b5078d9ed48f8d9989e78d9228d08d8e9b2d8d7279808d5c737c8d0ca76f8d0af39a8d017b178ce701a48cad36ab8ca951a48ca060a98c9a135d8c9553b98c8398da8c7c07b08c2c2e4a8c22a9678bf83c038befbceb8bec20ce8be568728bcbf1d68bc935f28bc8b21f8bb77f508ba9cbac
| 6,23=>0x95c9096295c20ad495972334955fa0a99558ffbe95332dff950e2b09950a7c6194fb460594db600a94d1f40c94b96eb594b5572f946e667a94631e1e9458b411945350dc94528bad944be348941a28449406a4b19401066d93fa5ae293f4928d93f427b393ea201293aee562939d228a939d1e289387485e935825f59354a505934abd0393480b1e934166c393356246932ff726932f154a931f673693189b7c9307aaa492fbaed292f2a3eb92cefcac92b7b02a92b2a85892aa638492a1187d9289c9ec92861ae6923e39649239c3fc921ab3a4920dcb1c920ae6e692090f3591c810c891c474b491acea3c91a8050991a5b29991a1bb58919cae77916aecf0
| 6,24=>0x9c9f99749c8888ba9c47154b9c4064189c2b06059c2a97439c0d63619c0165029be2c9469b7e2c1e9b6dc7229b2efd109af771d89adbb7a89acdd4b89abb196e9aa9078b9a95f2939a8a28dc9a8931999a5ccc9d9a5c670b9a5939a59a3dc47f9a24a2fe99f5d57599f4fa7199f4a4f599df55b899b1d25399a2bcb09992542999925386996e23f999626c619958cca5992b592898e305e198d2d3e698c26cff98a0da3f9894f4d3984bceeb98427f089840579898111ff197df8df697d3c62b979911eb9762ad80975cc323974ec92f973acafe9728f1619718764e96aeebcd96a02a9b964e08b19617366695ec35e695e06f4a95dce4ad95dc558e95d262c8
| 6,25=>0xa39a7d66a399f1caa31b1ce1a30a5092a2f630d2a2a49dcca290bfaea287bbe4a2713c66a2264570a2163642a207ee99a1d74a69a1c4a2f3a1abffeaa1565261a154adefa154acb9a13aadaca12b0aeba12a776da107295ca0e3252ea0e195eca0a4951aa09fb65ba08f9176a05bdfc99ff426f89fa6a39a9fa143ed9f7e23919f6cc9f29f62376c9f433e989f11d4be9f0b9d779f05d3ce9efcfe659ec08d069e91bb839e7a1c379e77f08c9e3bc7cb9e30e65b9e2d5c999e22a7fd9e0935239db8cef29db2e1d99db1d2cd9d8134149d7a13629d5658669d52df8b9d35b4f19d2fbbcc9d2164279d052dc99cfeb7819cc8f7bd9cc8f46c9ca858419ca00dcd
| 6,26=>0xa981ed7ca95ee0cea94a7409a9462f72a92241ffa9070515a906f6b6a8ff4e5ca8f79049a8e5d0a0a8e52222a8d8c2e8a8c1dadfa8b970b0a8aa0e36a89ba513a88ac633a87b3a04a842ae1aa836a76ea7fd93aca7f1873ba7db4c7ca7d9fa37a7c94bc9a7c6010ca7affa7fa7a0c016a780ce4ca7606b32a72804e5a6f72860a6ee7b09a6e9b5a5a6dbbd8fa6d06191a68dab37a6728122a66f3ddba65dcc81a64e1e6da63d0fa1a62fc866a611c42ba5fe8844a5d99b50a5c6e2c5a5995c7ea58fbd09a58e385aa58b0861a572de40a5209aa0a515e367a4f2e93da4d30b8aa4cc6bbfa4c78df3a4b44c80a4b2f8f5a4937a28a3d855fda3be428ca3b9f5c6
| 6,27=>0xae5a7198ae41c401ae313d6fae128ecfae1024afae08d6f4adfa0908aded2b48adde05aeadda4df6adbefbdfadaf453ead96c65bad95a053ad8e40ffad68e658ad54b8a7ad4137a3ad359dc0ad2b2bf1ad11be0aad089934acf4a009acf21ceeacdd2233acc32290aca99aa8aca03e38ac89815eac6d0069ac1fb4b7ac13afacac043488abf0b090abe7d660abdb7e8cabc8a66aabc1c8d3aba8534cab9cb8f6ab8d4b4bab6a25e8ab2158fdab080326aaf636c4aad3e90daac7fb7baac76c91aac57aa0aac4fb7baabb12e9aaacd57daa477c42aa216a5caa1d8fa3aa0bb8f5aa041684a9f46262a9e64820a9e36beca9cb023aa9ba75d1a9af0887a994ea71
| 6,28=>0xb37ca004b36a745bb3683e60b35dee12b338ba23b322e881b318a597b303f3dfb2f31136b2ed1c9eb2d1cb04b2bfeaf4b2bcdffcb2a8d72db29fb777b241b8c4b24163e3b23d4faab2009016b1d9fe81b1bff8ccb1af103fb1a2f89ab19c2537b18c16deb1855ef8b1702bbeb169c864b160f3d7b130c2d0b0f4b9adb074aea2b058b315b04f93c0b03cc93db037ea7eb0373730b030dee3b0243a8eb01eceb5b018fc3bb017f467aff8305cafe06b90afd8c93bafd5104dafc37c23afbd2684af92fb3eaf7bb3b3af5e50f5af4b69a2aefe38a5aefd9717aefb9be8aed38e32aed130dfaece9635aecd20ccaebaf8abaea0c6edae9e8aa0ae8fada0ae77a9a9
| 6,29=>0xb8b18d82b8a94a85b88fc46cb84d9b3fb838de87b8318132b7f47c38b7ca4a6fb7b27dffb7acd118b7ac7e53b7955511b774ebb3b7419bd6b703f5d0b6e20143b6b443b3b6ae1357b69aa2fbb6987d8db68f6a21b67f3633b67559c7b6724caeb667b9ffb64c5e1ab62358aab606b8abb605e142b5f8d188b5dac07db5bd2509b5a92190b57a145ab55de981b55624bfb54ce2b0b54a47bfb5479b38b5411873b53dc688b52a34aab4f96ebeb4f493d5b4ec7b90b4d6b6f5b498e620b49498e4b48b9fdcb470350bb42582c6b41e2333b4152df5b3fb4506b3f77dd9b3e91cccb3e75548b3c66fa0b3c49c7bb3af5f9eb3a9a91eb3a1e281b392048bb385f7e5
| 6,30=>0xbe1aee55be1898b7bde39f01bddf804ebddcd500bdd21efebdb86ffbbd9fa8efbd733022bd6da0cfbd2f86d8bcfeb2d8bcf48a99bcc8fd84bcbdb93fbcb83f4ebcac8e5bbc9b5155bc7e5b00bc7a3471bc711231bc69bfd3bc669813bc37e1c0bc36a1f6bc353e69bc1cf446bbe6fc80bbd10896bbc75543bbc2e2a6bb83e108bb82e9bebb75bf90bb66423bbb65e9e7bb64623bbb61b3f0bb5bced7bb4bf82abb0769d5bb014cd0bae32dffbacf8de9bac04432babdb810bab8b356bab5092bbaa6915abaa2d156ba9e483dba852fbbba7fd9aeba605ae1ba34b5b4b9f6086cb9e5efc5b981c15fb959a5d0b952a9f4b91a219fb90f7218b9048d54b8f564f0
| 6,31=>0xc39cfdccc37d5996c3538eaec3403c61c32fbf2bc327007cc30bc49ac30b73fdc2fac0b3c2f11af9c2eb8194c2e1190fc2b47c2cc28a4774c27631a8c2746546c2733780c2600d8dc257c1d4c244a2bcc23f8c4bc236194fc2066f6fc1d555fbc1ce500bc197b689c17d1b79c16b25b4c143c10ec1392667c1074fafc105e505c0e98eccc0e8e6adc0d93899c0d70297c0ce39a5c0abc2a3c0812bbec067d3d4c02b4ee5bfee70debfde00b4bfd9e576bfbcbc65bf8953d7bf79e20cbf6e75fdbf671d90bf4d8932bf3a5a45bf36d28cbf2e953bbf1bd2f3bf17171dbee4e9c9bec8bea0bebac41ebe9df539be71a829be696502be541ec4be4493eabe1ba0b2
| 6,32=>0xc9de0ea4c9c7bfeac9bac470c9b8d224c9aab926c96a4c63c959cb90c9450d59c93eac4ac937c1d4c8d067e7c8c6de28c8c36bb5c8bd7400c8b411e7c8afd33ec8ab7357c881db7ec858eb2dc84d1717c7d69e3cc7c1cf48c7a08f60c785d0c2c76b20b9c72cda8fc704c5a0c6f79476c6f722cdc6f17cb5c6e4da9cc6b7ef5dc6b46406c6abba76c6a7b946c664f4b7c650a287c5fa26bcc5f2e694c5ee49c7c5a7bc2fc59818d3c5872d45c582c26fc5388f32c5170646c4fb9b75c4da7028c4cf4cf6c4c8c5e6c4c87ae9c4c097e7c48748fac47dd89ec45575a8c430feddc4270721c424c5ccc41c6c4bc408c48dc3fded75c3f8532bc3c3f302c3a70031
| 6,33=>0xd0b45075d09c4b6ed0979e24d06293f6d060ddc7d060da08d010eff6d009c1e8d001e80ecffe6e35cff2270bcfe3d9e8cf9fb7b7cf647d7ccf46eba9cf3f5acdcf2e1f5acf0ce365cefb93f2cef08b3dcee1ec7ccec00627cea6c923ce96a233ce6ff400cdfdf32ecdf46e70cddff9a1cddb575dcda307aecd5deba9cd56f0f1cd4280d8ccdd029accd95b7bccc2cc8accaf55c5cc8de6f2cc8baa42cc70a5f4cc263373cc1bfc88cbad7920cba9996ecb942a2ecb8e6a3fcb7fd3d9cb3d397ecb37d2accb225826cb212ee5cafea42acad93be7cac01c1ecaa86a15ca7118baca625b24ca4a1dc9ca34cae8ca325f22ca2984f2ca220f25ca03ef7ac9fb295f
| 6,34=>0xd65d851dd63cfe7cd6363873d6356da0d632b442d60be471d5837db5d5720164d5674057d53a4d15d532f4f2d530fd17d52d86fad4ff67fdd4f81031d4d15ca2d4bd62b2d4aa1fdfd48d0b86d4742439d46ffe0fd41a97f5d418753fd3ed02c4d3eb6ae7d3e42d7fd3ddc61dd3cb3334d3c63ca2d3c4c865d3bbb261d3b2f5e3d3a90736d3a24b83d39a8c44d38e9142d3760d56d36b492ed36af2e5d33118b0d318f161d3070181d2f1b8c3d2eb21fdd2e7b74ed2dd025fd2c7bc0dd296ad4fd2823eb9d27b3b04d2668552d23a102bd20cba72d1eaa674d1e6013ed1c1972fd14d226ed12be0a8d116311ad109814ad0e2ab39d0d5bcb5d0cb0857d0b8edd0
| 6,35=>0xdbf9073bdbe5ee75dbbcc039dbbc9bb9dbb22e91dbab6866db8b4588db8a6c8ddb8144c8db641acfdb52d9eddb4844a9dafcb573daf643ffdaf4ffe1daed22a7dada28b9dad5e191dad16600da919c4bda84a415da7b7e45da733fc6da663be0da612a76da5f9c14da5989b5da2f9392da144e0bda112474d9cc56e7d9b43ba9d970864bd96ff0e4d96b49a8d94584a5d926355fd90d1d1ad9093004d8ef578bd8d4003cd8d3ab98d8753666d85f124bd843a77ad83a766ed8233000d82291e1d7f1c513d7e0eb1ad7d7eff7d7d7c65bd7bfd8bbd7b15748d7646157d736edc3d72d5db5d726df07d6fa7c64d6cc3950d6c72471d6bf7c5cd69fa0f9d6622a14
| 6,36=>0xe19cc623e18d1648e182aea2e17c8ae7e16605f5e16115afe12a68fde11f3e95e0da0763e0c869cde0b56eaee0a332a9e09cba4ae0815bd1e05aeff4e04787b1e037ea2be0153bdae009f556dfc38c8bdf9744dadf8602a3df84c224df4ae65ddf43d29cdeefb4cbdeed2370dedfdfa3ded51304deb55911deb423d4dea0a0c5de89aa02de8907a1de7c0b04de797e74de457343de1df688de082823ddf0a98eddeb4bbedde734f0dddefa62ddcb0269ddac7bd7dda938b3dd74e937dd4a132cdd47f45add21c352dd206410dd067194dcff7f72dcfea94bdcdd3c42dcd569eddcd25f5adcc29d08dcb40778dc93f7cadc84460fdc8212e5dc306dfadc0c7839
| 6,37=>0xe78c74a7e77fb478e7653394e7579fbae7452faae73d9023e72a7684e720d37fe71dcee7e7046860e6eb9b11e6a57e78e659a91de6506915e636f82de622eba7e61d8074e605a01fe5d3d224e5c7e466e5ac4911e587e4dce580f7bae5668928e530bb45e5305b14e5215bb0e510ed91e502b928e4f8d8d3e4d75b2fe4bfe4d9e4ad2951e4a0a701e4854a97e470b7f2e43a3772e427dd86e413cfbde400f9d5e3f8e37de3ec0aeee3e251e1e3adfa9be3a5d51ce38fd583e34bf006e343d1c2e3312f8ee3210e1ce310fb88e2f4e2afe2ef17bce2b2ef18e2a9d13be296120ee238e0bde2327693e20bdb3fe2085365e1fd6b74e1eae339e1b1f5d6e1af0f71
| 6,38=>0xedd7abdfedc766d4edb4349fed8b7768ed52ef13ed4b556ced3e94beed1a1411ed1939a0ece738e9ecaa556fec9ea5b7ec2df223ec262703ec25d8bfec24f83dec1816aaec094616ebddfdefebd69f8aeb4d3609eb1cc26eeb17904aeb07779ceb06d644eaf0b69eeabf2e2aeaa397edea7ff325ea68f8b9ea679845ea5582c4ea141fe5e9ee163de9e92b23e9a7fb12e9977112e9567c83e955b658e94d65c6e948028ee8f2623ae8e4053fe8e3ecf7e8dc9c23e8c78992e8ba0d69e8b6e951e8ae3560e891ab47e88595a2e8667189e8492443e823968be80ff5c1e7ff4637e7f455d5e7e18e15e7d8eb04e7c71bd9e7c33dd0e7c13db5e7b2e1f7e7aac2f3
| 6,39=>0xf4192acdf3e01d33f3db367ef3d6e403f3d6c82df3c49b28f3ac137cf3a9c4aff369330bf36689b3f354472ef33482a1f315ff15f311b50af30585c2f2b5790bf2a7342df285013bf25a980ff2594f33f163e3b9f15c9120f0d2dacdf0c1529ff0a80cedf0666c7bf058579ff0578c92f043e1f5f037da23f032a62ff0154af6efedcd27efe6d4d2efd0a3deefc39907ef9e851def7d23e7ef7ba875ef7889daef6f3495ef6820b8ef01bc61eef3be79eeef4272eedf88f4eeddac4eeed3fb67eea28c59ee9e6172ee99c796ee98e912ee98c85aee83fdabee7d5220ee49ae44ee47171aee46cc8dee2bf304ee2234beee108833ee09b3d3ee02f0beedd7b8d0
| 6,40=>0xfa02bbadf9fa2179f9f1e947f9e36bf4f9dd80e6f9d3ee9ff9b3750df99dbd92f966d3ccf9644bd4f944c75ff93c8927f934171ff9274e78f8c8613ef8b3295df80ba0c2f7fcb170f7fc0fc1f7f840fcf7bf6f3df7bee068f7bd0074f7a294d6f7a0ae3bf78fcecaf76ac8a5f761ffbdf71bcfbcf70adcc8f6f5362ff6f2d80bf6c066e5f65fffc5f65ca9e4f6553009f62b2e35f60c5ef4f60c1dddf5f1dd40f5e12d37f5ba24e4f5853457f5843f3df5792f58f549b38df52d28f4f514757df509f45af503517bf4fe9e43f4f8fb1cf4f50aa9f4e0ffbcf4d91036f4d8d611f4bca032f4aad4cdf4aa4772f4a921b4f4803bc4f46c2260f461f8dbf4389ff8
| 6,41=>0xffe00ce8ffd6b42dffc5ec18ffc3905dff97031eff8e1f13ff8dad8dff7a6895ff705855ff1e1f3cff028d9cfefc00eefee5725cfee56e79fe90b082fe4dd144fe446a26fdfdbc63fdcb24a0fdbec5a1fda9e0c2fda4a00afd89cbc2fd843d46fd540691fd4a36defd1bc214fcf5d266fcd2b573fcc6a8a6fcaa5abafc865f0cfc6681e7fc5c37f4fc091e2bfbe8a022fbe74b05fbde4731fbcd8eeafbbf0512fb89a2ecfafe7012fae0cbcefad7fadefac160a6faa465d4faa05606fa9fabbffa904b71fa73943ffa6c4a8dfa63e4a7fa0b5ce0
| 7,0=>0x3021e6a02e0af8602de272d02d396c802caa39802c5ad0b02af5258029c5efd0299f3ed028dab430286d5480277e15e0277525702729c080268874c0267faf5024ab6d001ff860601f2c2a901e0416801dae86601d8121501d4492d01cfcad401b8de5c01a33d060192f868017d681f016f8b8b016a92fd0166cba701636e4e016034e1014862a5013e8a0601312d02012be4040121a0ef01174c140115fde200f0810800e9af3100e4572600dadab500d5415100cbeb6600c3cd6f00bebd0800bb04f400ba61f600b7257c00b0448a00a10161008e690f008e4f1c008596900081918d006f2f3400686efd006240db005ad434003cc1940039616e0011af76
| 7,1=>0x51e715c051a8ea20516b1de0515065b05100a8a050ac67504f28d2c04ef79c804e886d504d5207404d48f6704d40ef704d3002504c982d804c6ee3904c600c104bf672a04b1d4ff04a9958404a865bd04a6d54304a1e6b904972f4304966a2e0495db0f049144d104898f62047d97800464318004622889045fc425045cd86b044179b7042bfa690425b4e40410ef600408ff5104060b6b04030f3a03e2af7903e077df03dcd58e03dbf20603d600a903d2484c03c1230c03b681dc03b42d59039faebd039d5416039045880386a1ec037986a503737f59036b036b036a804f0363299a0337393d032f7a90032e607c0313121f030c4f28030ba71403051fe3
| 7,2=>0x7859062077fae27077d5f050776855b0774930b076af88e07661195075f12490757bbb907517462074f55ad074d8e52074105ae073fe8dc073c45ab07303ac807230c8807209822070c9eda0704944f06ffd44c06d0699c06cea9da06cbf6bc06c3c7ca066736f2066069030660446006533c73064a173906479769063f6157063e0e4106288bbc0620ccc3061be75906195d2e06009ba205f794cb05f7075f05f0f68a05f0e21805e45b6405c56d7d05c3a4f105bd1cc905bce77305a3e51505a2c2c505a16122059c5f8b05931c1f058c8f99057a22c005623d7d055e29c005415bff053bea2a053b8acb053b59d4053930a6052f07f5052d3559051fef03
| 7,3=>0x9d5d7a709ce1f8c09c3da0909add65609a48951099871cf09749a52097164f70967067a09636369096189590959eb7a09551b7d094471b60936f9e609342389091f460109024e3708eaa87008e986f008e7281608e4b78f08df7ad208d360cf08d2103b08b5f41c08ac641908aa7c5a08a4632e089b93e2088cdbf9088b852608889b480884e4610879ca3a086ed880086e3579086a64a908671fda08661b7d084f0816084b752c08326721082297c2081c50440818460d080ebfe2080c2b2f07f67fca07ccd87607ccaad707cc25b307cae20a07c9ed0307c98d2207c8e36b07b53ecc07b13c0807a7e8a907a3a1490799d0d8078bc70c078b5c0307873f37
| 7,4=>0xc01a54e0bfe56190bf3a6260bf2e6f20bedc21b0be9cd870be94a340be3157d0bdbd4f30bd65f230bd07ee90bcfed520bcb75b50bc99da80bc7bf8a0bb76b450bb072510b99edc40b98d8b50b922a4f0b7ea5d70b5ed7240b4dd1710b4293e50b321ba20b2bfe030b2729140b26c1600b22bb6d0b1edcad0b0cb7ba0b0acb9e0b08bce40b03ad850aef69ba0ae46fac0addf0940acf27270ace9bd70a988fa00a9709370a9610df0a8feba70a818b1d0a7357830a70927d0a60a8140a5aead70a3983230a38715c0a339ab00a2c6cc70a2436b50a1e47c40a1856430a184e1c0a05df540a032e6409f83ca509f6173709f59a2b09f0823109eff27d09e04150
| 7,5=>0xea2ddf70e9957fd0e9372510e80e9a00e80b85f0e7cfcf30e7461080e6f7f300e686c400e65037f0e5b40700e5392c10e4e24ce0e48ed730e25df330e2356420e20fc6f0e1ca5d60e19d8e20e0c60f80dffae930df321420de8cd0e0ddd4e0f0dcf22c40db66ce90daf56ac0da73ab00da072c00d8bf3070d87bbe30d8654aa0d823abe0d703e490d68003b0d4ff8970d41ecc50d2432090d0a48800d005f2c0cefa5c60cd46e650cc782e00cc145860cb6ce090ca866ef0c9b786f0c9b3c240c7f3b690c684f530c65f29c0c619af80c5f4d5b0c5bca7d0c5a31120c4b8a040c3633920c2c95cd0c2437dd0c186d640c1228dd0c0915660c06becc0c061417
| 7,6=>0x10f341a610f135a310f0a17210eba9bd10eb00df10e7367e10e60a4210e371c310e2bc1c10df117010d0d9bf10d082ff10c0701910bc0f5810af2cb2109501d110778152107145be106a15231068f3a310622d78106075f8105f492a104542b3103ca4e2103bf8601039b31e10336f9a10288c15101a93c2100860bf10077fc51001e1711001477d0ff32be50fdd7bc70fd3dda00fb813b20fac58f90f8dca4b0f6039230f44ce520f4135250f2af39c0f205f1f0f159f5c0f026a900eff1ada0ef96d5f0ef544490ef06cf20eeeb6260ee749760ee030e70edbe2950ed3be3a0ed21be90ec4c6160ebec8270eb8dad60eb8d6ca0eb84bf40ea906110ea624a7
| 7,7=>0x1336e6191334fbe31330b5bd132d83a8132a6a201329a70413168cf1130f60aa130a81eb130617e712f7847b12f1960312ea046612e055e212daf80012c29b1812c0006e12b7a9cf12b4f3a712b3a2db12aec42e12a8cdfc12a22820129e0f191299be31128c246d1274bf231271c526126e193a124bdbd11243b912123e61bd123c3c4f1230ad4f12092ba51208e4d71208b7a211f0a25a11e1169d11ded31511d895b411d52f3911cb606011b3b58511b07f5d11aae4c011a69deb119eb0c4119442331192e2ad118f3de41179daa01178ecbd1166061011563361114d2697114c8390114c711a1132a1dc1127eaa3111615ad110e6b8e10febd7a10f9ce92
| 7,8=>0x15b45b3515a29b8b15a07a78157c5a6e1561219715346e2d1527cb591522b26315124ce7150dc67715094efb1502a87a150273cb14fd652614f7b95514e094cd14de4a0f14dd561514ce9d4714c84e4914b966aa14b7413c14a15ab8148946bf148301ce14790e3414644d3c144a1d4e1449dc9b1448a7d0143cc19b142c983d141fddd314109162140fcf171401cafb13fe930b13fd4b2b13fa7b3d13f20bbc13f078fa13eb85ef13d662c113c67a8613c4718913c0d9cc13ba6dbb13b4e65c13b380ff1398d809139792611390e488138f9cbc138e4bb2136ba65f1366e65c135a551d1355eea013513af513507aae134fbb2e1346f34a1343bcb0133ef62b
| 7,9=>0x1860d443185ec9fc1849a83c183799e71835cda5182ef1ac1814b07818143d101812e9f018084ef118026f6617f4011717f127c617e7889b17e4352517deefb217d5452717c597fa17bdf03e17b7d9d917b1fbcc17a6d2f5178e2e7c176e0a3d176d9425176989c617598b3c1755ecd5174279c51731d9ab172e6025172c920a1710cdbf17105a6b170a0fd016fc3ebd16f3084d16ec8a5916e6362016d6c4a016ccb3df16b6fa2416b63f7516b224bf16ab2897166ace2116695e44166423d41649e8ce163951e0162e5518162c2faa161bbd4a1614f1c31607bc8315fdab1b15f4dc6e15e9adc215d604be15cfb77915cf2a0215ca190515c7487315c3a873
| 7,10=>0x1ad78d511ad36b7c1ad2bbbe1ac7bf321ab29c3b1ab20be51aab55131aa580611aa373b01a99c7251a96fa1d1a88d6d21a622cd91a5d03261a5708591a4e2e011a4c8a2e1a3d6aad1a3ae1121a3266a11a3145211a29cf281a166d531a1337101a0ef0711a075cbf19ed5dc919ebf1ee19ea3bc119c8804a19c2d1fc19ab93d5199f9cc61996d6cd1974840c19644be91954f6d019543457194b426119355c67192f30c1192bc39419258732191a673f19195e0a190c6a6a190b55b6190787c11905665b18f5deb218f3177618e7e86018e5fe0e18e3073618ce593f18c9d9b318c8ad0818c76c5818b31bd018ae93ee18aba43118a14a46188cbe0618664b3a
| 7,11=>0x1d390e751d34752e1d3473cf1d3359e41d3315911d2fa4121d2bbd051d282ab21d1d8ae51d1383701d0f7dbb1d0a232d1d026c831cff2e311cf5f78d1ced59b11cec55a11ceb10ca1ce8a72b1ce77fd01cdfea341cdf625b1cc7e60d1cc47a7f1ca4fbb21c81a9ec1c75b0c81c6a799e1c63923c1c62e4ef1c5bc2de1c58e6841c5475eb1c3909821c316ae51c2541611c1a18871c1534301c08cf581bf5bd741becb90c1be912861bd40bc41bcc5df91bcbeba31bc699571bc5c7331bc125ed1bbf1b021bb244581b9279ff1b80aa181b62695e1b625bd91b4fb7ce1b43d18c1b40ebf41b1c893f1b1a55551b145c301af723dc1ae66a5c1ae203731adc862f
| 7,12=>0x1fe40cc61fd866b91fcdaf801fc21fae1fb8bf7c1fb241a01fb072971fa1c15c1f73ef4c1f6d6f4c1f6284bd1f5fb1b91f57ac741f426f8f1f2fac151f2b7df11f24b53e1f18dabe1f0e66cb1f094a6d1efeb0441edea7ed1ed7e4441ec0f8221ebc62af1eb642e41eaf835c1eaa1d8f1ea4ef3b1e9e7f751e921b011e7730b61e7121d31e6e18b51e6dac301e6bb9411e66040d1e4c6c761e4b5e661e3d2b3e1e33cc561e3007b51e2ac8e91e2593d61dfc4fa51df336491df236cb1dca754d1dbf52681db98cc21db47c0b1db164c91dae71411d90a6c11d8c6cb61d89deb61d85aa5a1d7a6bec1d714fe71d67b0bc1d5875951d4cac351d4774411d3b4b5a
| 7,13=>0x2283a94b228244bd226fc688226b02c822634415225acf3b22543b6b22527a10224c82f8224537b7223be771223971fd222c930422271f7d22224737220fafc72203a10f21fb453821d7b9b021d5de6e21d02efd21ce294a21c3893721c08a1121ad4594219e63ef218d1a79216b6d50216acce3216227112155bd342147ecfd213bfc6f21398931212a8849211fb185211984622103f1c520f01d1120eb5e8c20e2966f20d7732b20ba4cee20b7e53020addd2b2097b0712096a36a2089cbb320805d6c207c10b62079fdc820754f87207087252069877c2057b5722049369d203852dd202d658f2027ebdc2027eb39200b82f8200aa17a1fe943ec1fe57e9b
| 7,14=>0x25c4d99425b471d8258bae73257ca306256e85b225376e2525192dec250f944f250e0b25250ca54925031aa824fc813e24ea32e024e71d6f24e399a724d033ea24cdcb1624bbb19324b99687249c32c6248c1ef32480b457247b67a2246fdde224665c2e2462abe524593e0d24581b1f244e23a4244b26dc2428a2012414e2a12400c2ee23dbf9c323dac0d123d99f5123c85f3123c5dd5723be73b223b5c30f23b1b99323a80ac2239bea55239551b1238e7a5223813bb423636afe235e5f5123598d47233c5b7e230a51c623081d3f22e19ad522d5b5a722cf94ea22cb465622c1c5d322ac2e5722a86e1b22a78fd822a55f2a229f76b7228e72d02288b854
| 7,15=>0x283cbb2d282f6904282dd53928250d0428227100281ed84d28151c6127fc118c27f1b26627e2045227d7222527bdfeb127b7a32527adb00427acbb2527acb04227a978b427986a6a2791dd7927891012277bf34827741d83276d07552762549a275da6bd275226b52740534c2731a6af2731a69a272129642720f3cc271a1b5d271441062710c5f4270c101726f26e7326ec2aec26e2853226c04ebd26b7d7eb26afa1d926a3fc0e26878ef22683dd5e26768b0b266c511e266b86ad266a5e3326678aaf26638039265c91d9265177c6264dd9c126386f68263655d626360cf5262098ce2612d3ce26116862260f7aec2604fb9125fbfe0925e2730125db524a
| 7,16=>0x2acab38c2ac90b1e2abd9caf2abc7b2f2ab9d7902aad87c62aaa6df12aa5adee2a9d24af2a94876d2a8ca5e62a8478b12a83f33e2a77486f2a6d03d62a6257dd2a40a4532a3646b12a302e5e2a2e40152a26a5c529fb499f29f1b16229de9eb229de028829db4e0e29d8a95629d39d5229d0fea229c89ca129ae322029ad9a7029a6693729a2412a29928187298e2810298ac068298a35062982d059297f10cd2962c115295db64229296a6e2925c3742920b05d2920a0e5291efe6b291d349c290c11012905361428fdfe8028d60c6a28a4f30e288fd6a128823828287ef0eb286f42d72869763a2864f1db285c1c49285b9fa72849400a28481b8228427f8c
| 7,17=>0x2cf563a52ce799b52ce616bb2ce5b1972ce5365c2ce3a19a2cdfabf92cdf3cd12cbd89272cb848612cb60f9a2cb4d5ee2caa12b82ca76f312c9cdd902c8c86142c8b64942c6986082c64ec642c60f2ab2c6004bd2c35ccc12c347e1c2c2606c52c1f5c5f2c1eca3a2c1ca9252c0e1e362c0016cd2bfa8d9e2bf5c87f2bee9f692bd840c32bd79dbc2bd094272bb5d7b82ba800582b9681452b93287e2b931e8e2b8981a72b62023a2b5cd04b2b4fbd882b4f10142b4851c32b4729f82b39283d2b367d822b30072a2b2bbf192b2754372b218bcb2b1c93cd2b103e7b2b0284f52afffcd22af52f4f2af40dcf2ae8eeef2ae01d942acedd912acd841e2acd1d05
| 7,18=>0x2f2c27d82f2bf7d82f16bd7f2f13c25f2f1358932f0f7e492efe42d52efddd6a2efbe5572ef35f832eef7d632ee2245e2ed93bc32ec9b6bd2ec499112ebcb0232eb0caee2eaf6eed2eae955e2eaa773f2e9a109c2e985fb32e6f5e7d2e62af862e5af76b2e50b2502e4135932e2efcfc2e2635212e1c60e32e07243d2dfc94cb2df255e22deaf3602de6cdc62de23dbf2dda41262dd5c9df2dd246692dcf78dd2dca10572dc0236c2db7235f2db26b0b2d9ab3c92d99ffaa2d93077e2d927db72d874e312d86f4ea2d814af32d78f8262d7050d22d461a362d4220e52d2d424c2d2acce72d2a60102d280dd82d2541752d173e992d14ef3b2d0d37202d03fa74
| 7,19=>0x31b45a8131adce4b31ad54f131a925f731a0d297319f73a3319504c33193c4dd318d0b50316e23cc316c238f3162f61c315d3f0231583b833157755a3155a5fb31545abf314b90073137b510312c4fda3120ca5b311cb898311383ee310e3a58310908f2310788e530e6524430c6d37730a1c381309c8c75309b2bd3309204c7308d4c963084bb22307cfc41306e849430472d0b303c251f303255b4302ed0983029cd0730282458301bd7aa301a44463012d6e73007749a30069a742fe910d52fdbe9c92fcee4eb2f9f99002f9cdd682f98eae12f85dfde2f824a252f7fb05c2f699d2e2f5b762f2f50fd5c2f4fa8af2f3dab112f3250042f2e5a412f2caf71
| 7,20=>0x34c174d334b898ab34b672ef34b18b5b34afab2034aa4d0e34a5baae34931a39348f928c3461e96e3445558f34273cf33420fa7d340e049633e6ed7933d4196533ce394033b35aa033a956f533a478363395861a337701563363b577332c38f433201cd5330f765e3307e3253301ae6e32ee506532ed980d32e53bf432daac8532d8b47f32cf766032cb71c632ca9dc932c9c99f32bdef9f32bd49ae32ad25db32aca37e327ee5fa326e240e326df4253263101932615e39324e3f6d3249dfe73248530532482566324182243234128f3232a39d3231ed2132260c41321ab72f321493c232126e5431fd293131dc3f3b31dc1e3d31d5449431c1c98c31b624ba
| 7,21=>0x378219ff3766af2e375bf50937540fed37481f6b372ab00d372a9d83370ba818370a5b9a36ff048836efaabd36ebace736dae2e236ca9fe036ba912436adc6f436a7d55936a1bbab36a04e5c369d82f23691fb393681ecaf367ae68c3670bbf2366f81aa3668bbbc36661176362bac72362862d7361bfe5e361b0a263614a7313610413a360f1fba35e39a2735e261d635e0d17735d83b2135d76b7735b61c0735ae60f635a892cb35a41779359f5150359df9d3359afa18359a99af3589c916356cfced356153c9355cb2bf3550f16f354d91053548aadb3545a2b63539a762352e58ba352cd4ed3521d9b0351fb442351f0df635079b533501938034fa722f
| 7,22=>0x3a1856323a0ad1ff39ff829339d128d639c65eb139c1bcb739b73fdd39adf570399877f0398ea08a398dd72139887e663974e7ee396ecffb396982153953e6793946e511394629273944dc953943f4223941b47b393d31d7393388713931ef75392f8833392e9b25392d6e553918896e38f4795638f06d2b38ef4bab38ed03a538e5224238e3285b38dbeb7c38d78a3338d1903238a5ed1338a367c4389f9e7b3888d6553881ca5738785dce38784d64387553d838715583386561b23857c91d385463a4384b87d0383a83e93836125638324c5438225df8381bf9283802054237f104f337e87fe737cae66537b4225837aa50b637a264cd3790814c378572e2
| 7,23=>0x3ca9629b3c87b6b63c7fdffb3c7035193c59c23c3c56158a3c507c843c4ffbe43c47f6333c3dfe373c3511b33c03af5d3c01df533c0091763bfdbe113bf4273c3bebdf133be32f4c3be0cb423bd307293bd255533bcd84453bc05fb63bbf1bc83b9d66963b9be5393b9b74893b99a5703b7e38b93b6d6b973b6cb0323b686eaf3b51bdeb3b47cdd33b41197b3b31a9b83b2880283b24db203b2198c63b1ec7ee3b163ee73b127c753aefadf33aeab8e23ae17bea3ada42f93ad3d1253ac537983ac2cd3e3ab33c943ab2b81b3aa2a95f3a8ef3463a8d98213a8c067f3a86e3053a82530c3a7d5c133a6e94573a691a783a63f0d53a61e2f13a4f31a93a229fdf
| 7,24=>0x3eb5b98e3ead4d3c3eaa0f993ea5342e3e95eca03e9430473e92a6963e8fe16b3e8c2d163e8b250f3e85b5613e7c70913e7c1fb63e76d93c3e74b17a3e721da03e6ce87e3e61f5853e5294af3e45ee723e3cd3bf3e35ac413e0c5f173e06dfec3e05411f3e006e6d3df47a483df3fa8d3de4df1b3de466bd3de01c423dd06e2e3dcbc1923dc8f3983dbb8aa03dbb5c693dad73ea3da8f6be3da01fcf3d7d138c3d6a5dee3d5f5b403d54c03d3d4b0c333d426ea13d3f6ec33d3bb9f33d3229963d2b2fd73d27b92c3d24d3643d1d79ab3d0f8ded3d0530963cede3c33ce1c74f3cdd30a23cdbbf4b3cc515d13cbed2143cbdb1d53cb37b723cad61633caaff70
| 7,25=>0x4201e83341f9925c41f91ac541efc3fd41e44aa641dbf33241d901a741c1f5f641b7fa6441b3e80541aee7e341abe8ec41a61b2f4192fb4f418aab7a4181f76841654eb24163b47c415ca09241535406415257cb4150d923414ffd00414b91dd4146e3c84137e935413258ee412cf7674121fa294111ce4941098e6040dabf9040d34f2340a3346040a002df4099342240761872406ecf634065772540652f87406179b5403f88e04026e2fe401c7d83401b4ad14006d5e23fd42a843fd12f3d3fcd721a3fcaf7c33fc00b1e3fbb3dc03fb9aad33fae446d3f80d0ec3f7ded1d3f72379b3f5242943f4d69de3f3b66a03f3aa4fb3f3227083edc8da93ebf8a21
| 7,26=>0x449620fc44814b3b4474b71c4473959c4468e053445763084453b6cd444bc27e4436bc9a442954644414c596440fb64c440bec09440a5aee43fb5f8f43f9931643f5871643ee6fb843e6f58a43e21da643d02da943cdfc0a43cd7cba43b7f4b743aadc9743988493437e1e17436b8dbb4364a0784348f4ff434483594326c1f2431210ea4309bcd34308f25642e248e242cd01d042c67d3d42c1454942a6b9b642a66a08429cd3864293796942879eec428116e942749e344269d28542672ab94264f02042623c51425c715642593363425558534249854f4222d22f421cc20442148596421385d2421237e24211f6ef4211848f420d9c61420bf39b420533d3
| 7,27=>0x48086e7748065ab448059b0947f2640e47f1831847f15c0147ef304c47edd2e747eaa17247e4d3d047da0ba047bd9b6e47b4a34247aa49d0479f64d4476ebbc6476dcaab476c2975476a7b2d4762f3754758a4e44751ce3647506bb747499824473d5a3f472c9ca2472acc544729c4f3471a4ea4471125e946fc69de46f8e5b146e666e346d28c9646b16db846acca194696c666468fb92a468d70b0468d6bf5467e4aaa4640f1e44613b2c746095f4445fc24a745c48a4345bf5c7d45b4930745b31f1745a3600f4583f743456df52045619cfb455fad41455a28e44530d7c64528cee245149d804503bbf744f1248844e43d2a44d9db3e44a3f7a34497ebb6
| 7,28=>0x4a89d97e4a79bc804a7495b64a4d778a4a4b8e904a3cc9c44a29b7004a1e72a24a1e008f4a1d7b1c4a1921d04a0f7fcc4a0d64514a08fceb49f782c849f4815749ee0e9949e8c1c149e109bd49d5708b49ce450549c53c5d49c3f2b549b74204498638d24985eca0497faf6449781ae149761fa2496dfb30496afc824957f36149562b2d494664604942d5c64942303949335cfe490aa0034905ffd848f150de48e8174048e117e348d1a45948ce547848b96ef948b349fc4892113a488fdf8948875a0148861457488422ce48622d254858b4974843ff7d483d0c9c482ba1ab482519d6482244e4481db40c48195c3a481947bf48189a20480e05f8480a99d8
| 7,29=>0x4d3a61334d2988634d1ad59d4d16952f4d0eb83a4cf75bb74cf64e194cdbf0e64cc9301e4cc1baa94cbec9534cb6e1564cb250674cab77a24ca39b1a4ca133494c9f9f994c94e8604c8664a34c8377ee4c8344694c8257f44c8025434c76b0f94c6e2c924c66a23d4c5d2eec4c293a1b4c2901984c015ffa4bfbcfee4bf312854bd2f84e4bcc83a74bae001b4ba88dce4ba09dbf4b8a2b984b7ddee04b78e14f4b613a594b569dcd4b52ec4b4b4e98c94b4a83a04b4805a84b444fd64b29de674b29c7d44b26a12a4b1b6ac04b12e0f74b0f39204af26bc34ae0fdec4ad466764ad0a4744ac9effb4abe58424aa4bf6c4a9cbe514a9b61a24a93f6294a8ffa2d
| 7,30=>0x4ffbbb684ff8a2f64fd3faa94fcf46d84fc9f2654fc4674b4fa796ee4f994ceb4f9923ec4f91ee354f8fd23a4f7f78a74f7bc4934f7768474f75ab224f7395b04f713d244f6720174f63c4214f536c224f50b5db4f4acfaa4f482d764f4639cc4f435d7f4f28039c4f2800d64f22ddbf4f0c528f4f09faff4efefa4e4ef8e1d54eeeeb924eed039a4ee065984edc46624ebf99204eb260f54ea8358a4ea7e8a14e9767dd4e97199a4e92e2284e88217e4e6d79864e6d26ef4e5519e04e4baf944e46a50b4e29857c4e1efa504e0f25dd4dfc4eb64ddf80764dac90d64d9036554d7790294d6ddc104d6d75774d6806234d6792dd4d4ca0c94d47e6bc4d3e3363
| 7,31=>0x52403cc05234b69c522bef70522a4df45219ff475215c7f751eeb9dc51debd6c51d48a2d51c2e17251af7c9551a02816519d7dc2517a8f89517031305165fd0e515b7877514f9349514b05585138e120513716c251317627512ffef7512e6a6e51198dc7511630dd5109efc251014e8050fc022350f8904c50f847a550f4cc2b50f38d9850ec356550defac850d3f8e950d3972450ce985450c98e9050c8e11c50b2fb5a50a77be7509b5cd35095e8b5508ca0cb508c6fbd5086e7bf507db2eb507093d55068c87e50684d4c50612ebc505d7a2d5059ee9c50574576505529045054b19b504e938f5042dc26503a465a502395be501fd629500a601f5002c9ab
| 7,32=>0x54a55bf25485dd255476c42e547256d95471b5f1545e8f92544d1b2c5448533f543e86ea543e6a1954391b2754286ef2542410685419e9b3541960a65405995f53f24e9d53f0421c53eda1a753e79f0953d7a7b253cd6b6653b34ecc53ae708753a8ce0453a7944c5399586a538224795363aff753609ece535bb5475356205253508e415333e14653220f2552fd53d352fc325b52fbc93352fb58f152e909e252d05d5752d037e552c9987c52c12c8252c04e9b52ba59db52b4bed852b0de8a52aac39e52a938c252a7135452a0f79152a0cfce52a0718f5294f683528ec04352816ba4527c39a4527aa2045270fbbe526425a752607d4652459802524153ec
| 7,33=>0x57ba721557b522ab57b2d35857b27fe057b24f0257ac063f57ab271957a2bf2557932313578c5ee4578aca53577bb921577b40b8577363d75754b24e574bda025745b16757415212573a87e55726971d56db73c656daa7a256cb2d7956beb0bd56ae08585698cdd856939caf56651f685654ef20565419025645fbbd56348ffa5632c7d8561e13a95619a9ad55fe94dc55f18a5f55ed2cfc55d2617f55d1944b55be247855b95f8b55ae15bc55a97f5855a8a1a055980e5c558d27725572d04e556caf9f55528ef6554a72835537f5be5532984c552fdab6552e1cd555194df35511fd315501b5875500d6b054e7970554df2a9454da58e954d7b7d354d4fa81
| 7,34=>0x5ac7620d5ac27be35ac2088e5a9a5d0a5a86d1415a74c4565a62c03e5a60abb75a5eae7c5a5512c35a4a8fbd5a469a425a3c313d5a39c68e5a37d4db5a37527e5a1d828a5a0e4d0e5a0763d159c2b37359a5dee859a10dfb5998471b598f121b598dd9dc598d2bd659830cc2597e666d594e7bc259480a485941267f5940d3ba5926dc52590bdaca590b98e958f1bf6858e0245558c96ed358c59bed58c474ad58bf891158b7dc7358b6790158b29fd1588f3dcb58804d655867cae9585ba03b585a664a584c6018584a9c54584979d85837c0a75827773a58269f2558214f18580feeb9580f8caf57dbc43e57d7a80957d7775b57c7d6c557bc7d1057bc5b8c
| 7,35=>0x5d5be2745d4c2ab65d46fbc85d3f6fd85d32779a5d286e235d260db55d2581585d242a0d5d2173b35d1a6ca75d0b70005d0a8a695d025e7f5cfd3dea5cf837ca5cec02c95cc576b25cc176745cb470295ca4f6ca5c9252b65c697bc55c6978745c53f30b5c4fdecb5c2d07155bf9697c5bf2cf0a5be9a3f05be5d1ae5be424a15be1c41e5bd74c615baff73c5baf8f355b9969695b968dfd5b94aa945b930d9f5b902ad65b7c523f5b7961405b7607265b5d6b2f5b5cd4a65b5c32de5b5627e65b5369f65b4b9e9f5b495ff75b3c02275b3766c95b287bb45b1d6ddd5b0ea64a5b089c0b5b0582535af9e98f5af9431d5ae960b65ae83f365adc7ad35adb2776
| 7,36=>0x6011e89e600769295ffde9a85ffc24145fde3eda5fd3e7c95fd3b6655fc200b55fbd40b25fba378c5fb4692e5fa7508b5f9eccbb5f9aa7fd5f99c29b5f85ddf95f858f565f80ad815f7cd1c55f728da35f6ce7475f671ad85f64f56a5f646a7a5f613aea5f5e369e5f5336b95f341efc5f3110e55f25081c5f197a755edf118a5ec4d6bd5ec084425ebead9d5eba28045ead4e7b5ea2b7825ea1e2895e9115f85e8d28fc5e8876715e83598e5e765c735e665c8a5e5e94ff5e4a9a2c5e468c375e3d2afe5e398f705e3225705e1f062b5e195a8d5e10e0c15df825205df50b4b5dc677d05dc558d85dc0c8e95d72432c5d6c70035d655dfd5d61b7735d5bec5f
| 7,37=>0x62fd25cb62f3f7d562df245b62d554ae62c2f9cd62ba7e2a628f2c6c627df8c9627b9c1a62793af3627217a0625e16d96257eaac623dfe0362316593622dd123621d5e06620ceae261ff776861f9a34961f5955961e39d9361d433cf61cfe69261c48b8561b96ddd61ae3aa9619b70116191d3b96183f0346179919d6165ca566157cae6614d76bd614ba9f36147f58961461900613ab6796136ef2361291c83611886216115725160f9896160e73c9f60dd0b3560d73c8660d6d9ce60d0031d60cc6d5960cb8ef360bb074b60ba6ec560acf4b060a2513060953142608f78f8607aeccb6078dece60541401604da22d603c9e46601acbdf601ab039601939a1
| 7,38=>0x64f4bfe964e6d55a64e3185c64ddbe8f64cfb96464c7568d64bf9d4464b72e9964b537a864af747664a5899464a4327364926b9a648bd1ce6484f81f64819cf8647e2326647abd3a647928c5647700c9646c530164551f0a643f90726436d2f4642fe7a16427394e64254fe36423fca0641f0536641efedc641e29e2640fec4a640c4cf46402180c63ff866963f5d86063ee5e9963ec173b63dfc35c63de6f0a63dddcc163d3e1b263c3043963acf90a63a8a2b963a5e92a639403fd6393ed7a6390ff636387f9b66386da50637688b3635211f4634da9926345ed76633ea1516336c9d1632f85ce632e644e6319899f630ef75362fea32862fe83f862fd7c4c
| 7,39=>0x67daadbe67d49c7b67cc9a0567b5fe8f679b05866780fe86677998ef671f7929671e57a9670ccc5766fcfbc566ef2ed866e3595666d6719a66c6e43766b2001866ac29f666a5329b66a08d186659f185663608db661e75da6613052a660f23a5660c9ce865fd2bab65f488d865eef7c965ec6a4965e02be565de067765d2f7f965c7b84765c70cbd65c4c11465c29ba665c1059465b5276c65b47ee065b2ec8c65af3e2365aa8abb65a9693b65a52d10659c69d26597cffa659733c465932d4c657c412a6578e22a656e3117656798cb65634d6465519518654a463c6547c68b6547017f6545e2256541ccae653dfc5f65355fd8651f8bd7651f075e650058ab
| 7,40=>0x6a68b31c6a3b81726a35efb36a3196ce6a21a76b6a153d3a6a1038eb6a0ac76769fc904369fae28369eda40869ea980369e3379969cb295269cb0dc869c77e6e69afbd5269a8588c69a5fd7b69a5daf2699c971b6993fd85698784e2696b8cf96968954b695db37c69578c26694da4336941887369416b206936b7a6692e2566692d487b69220a3a69067094690459b768fc30ae68f8fe5068f0a02068e5370968c8c01568bfbf4f68a39f0a689d44cf689c707f689a40096887a1d56878f614687498596868cd02685980266854d8a76850907368457f5f68244031682245f9681d7aa96814bcff6812ebaa6800d28967f4797367f2913b67ef52f667e29db8
| 7,41=>0x6c7e46326c76baa86c76092a6c72e1586c690a746c5bcee26c54c7c96c476ce46c41d4d36c3b6b546c30101f6c269b216c20b5396c13fe4f6c002a1b6bf98adf6bf40e7f6bd938e26bd83c776bc738906bc3c9a26bbde5976bb4d79a6ba504ad6b9ee2af6b9dc5bf6b9509ee6b903b536b7fdae46b7e91e26b7c0fc56b664e436b63957c6b5ffd9f6b5d774e6b51d80d6b4c96276b3316196b2da89e6b1df4ed6b0a9f496b08cd176b0791646b066fe46b0240366affe8106af7e7a86aef00296aebc6df6aeae07c6ae740a56ae584db6ae1ba556ad13a776aca80e26ac1d3d56ab868ed6aae14106a91ea496a8a26ac6a8976c36a878d086a7d8cff6a762e9b
| 7,42=>0x6fa447696fa2baf56fa216726f9d27096f9a5be86f7d0aa76f6669026f4f41936f3b36fd6f37f52b6f246c466f233d176f1d45f46f145d8a6f1456066f1046e66ef0829b6eddba086ed3d5876ece7e376ec945086ec938c96eb919056eb4eef76ea3aa906e8873706e8394b16e6e397c6e5bc7ff6e4f16ca6e3d74a46e3a4b4d6e32be9b6e3105266e2aed5c6e28c3976e15b97e6e0e7a746e0ba0f76de4a87e6ddc726c6dd9c8686dd931b56db5a84d6db544426d9385bf6d86e35f6d78d2e36d5b5dc06d487c5f6d47461b6d3fa4616d10a7446d0c43a46d02678d6d01b3bc6cf4c5486cc9a9b16cc673b46cc4cb086cbdb57b6ca66daa6c99b0696c86c964
| 7,43=>0x7249db107244caaf724147927240499d723ec37b723e48a7723c8bcd723a57ac7236c4407235e2b37232b1f27224decc721d6c22720e1c057207b7397206bcdc7200d0cb71fdcb3171f8eaa371da7ec571ca661771c08cfd71bb45da71ab322871a912f571805a1b7180499b71689d10714d9207713e0db8712f7c7571013f797100da3a70ffca5170fc086d70fbd5ef70f96ae170f56d3470d3197e70d0c54270c960f670b5a89870b2afbf70a876ac70a623577095c2ad708949f87078351c70703aab706f70be70444461702831967024c594700fb3c3700b336f700123dc6ffca9236ffb0ca56feedcca6fdf2c546fd7960a6fd4d2696fd47fb66fb51a0c
| 7,44=>0x74ab5715749f390a749ee335749caabf749a9a5a748d4e1a7488df8274803cb57471c4927469892874346ecd7432495f742a4d49740d5da873fc8ad273ceb68773cc1c8a73c954f073bf437c73bc358573b8bd6273b0acad73a9dc2773a021ec737f89a47368f206735eceec73582698733c35c2733a5c18733574ce73329f5e73320b827313e02c731211a67309568872e6ae8272e1d72b72dda7b472d2291772cfadc972c14fce72c05b8772b8a36772b12d4972adbb6572a565cc72906637728f456872896d317281be8d72722298726cea807269e1ad726996be7266d0387265aeb87260a98c725d434b725ca5297259d67972566db872514d84724e6796
| 7,45=>0x771055fb770beedc7701df32770137a376e3003c76db6e9f76bebba876b8fe5976b590d376b2b07176af21f376a68edd76957de576939259769339dc76886295766b8a9676682a1f76681f7c765c377f765ad03a764eb70b7649246476404d6f763c37ff763b516d76325fd0762f6c48762d3a34761588897612301075fb66f375fa95de75e9460575de821f75d66af775ce9d0075ce2c4575c095e675b9d13e75b9267275b46fdf75b410987593b637757e81317573909575612b83755904bc755678f275479d9a754744b27543e752752359cd751a82257519dcd575090e7174ed66b874e2706374de164874d74fc974cf67cc74c4e0ba74b1da5274ab7c08
| 7,46=>0x796b49917965d3c179639176795f392d795a482179516bec7948975b791aa8bb791359217903b72079039c0d7901769f78faaf1778f3de0478f22f2b78ea4b1678dbc68178d5b45878c79e1c78bd7a6b78bba79278afd54d789e21b87897884378946a7c788c7dff78860a5478833f4c786ad04078646eff784e1d69784c04c07843414778338b2a7831cff37805ad6278016df977fd510377fa635c77f21b4077ee94fd77ead23577e95f7577e30d6c77da2b5377b9c46d77b5dbc277b38be577ac8e1a779e5427779b361b7796502c778f7f4b778d78ab778351f677821f4877820fb677800f3c7765cbd2776290e9775b735c7758df4b774bbf5677379dea
| 7,47=>0x7c5b091f7c5845b27c55e2b77c51cd687c3b41827c1b1e0b7c0793ae7bf0176f7be9a1c27be5693e7be466057bd1332c7bcec0287bc025427bbedb617bbcdc887bb6a0957bb5c85b7ba366057ba1b0007ba095737b9c81757b8b4ccd7b8afcaf7b85dd0a7b7cdef57b69659c7b66f4a67b6256b27b608ff97b391c087b2ac4127b0237f87af68ff27af289e47ade72127ad217697ac5c6997aaaafe67aa8645d7aa2df3a7aa21f5a7a9ed7137a9c92d07a97f02d7a82bfb77a7bc5287a6fd6d77a6f71397a6d0b1d7a6298847a558e0d7a3dc0dd7a2793077a1e517d7a0e158079e3b78a79e0edca79d83c8f79c8742579c73f7e79ab736b799ea69c7992f578
| 7,48=>0x7f281fba7f039d3f7efcb5dd7ef600797eed998c7ee28db57ec3ee177ebcffb97eb96a6f7eabc3a57eaac6fc7e9d41677e94a1a77e9174617e8c862b7e8745da7e862f6d7e81ebcd7e7a05f07e7863717e717ba67e58eb257e423ddb7e22cf847e1f0be37e1c8ff27e0326db7e002b317def88c47de8d94e7de2c4997dd571437dccf57e7db8118b7d77cad67d68736a7d6774d57d6494ae7d4661097d422f4b7d3cac9a7d2b96517d1d2dcd7d1797bd7d0247697cffc78e7cf0f2267ce3a6ec7ce049497cdcc0427cd650877ccb8a427cca68c27cca25037cc99e4f7cc8e13e7cc76a427cb50f357cb1728b7ca281bb7c9437b57c7bb64d7c69a9fe7c5cf4ca
| 7,49=>0x819abd8a818be6948163d93181629a3a81607e5a815a2e7581467569813fb101813f510c813f2ade813ae449812ec1b0812d128781210e4b81101055810c1a078109fbde8109acad8109a40781071cc580fdca0380e5ece280dfe0bd80ddcccc80dc7b0380ce4b5b80c5c6c980b0640b80a5906c80a36c0780948c85807d0c938073142580579430804a21448047b5298043c76e803ef9b88036a2c6802a73bb8012d88080101532800365a07ff356e47fee025c7fead13b7fda7cbf7fd87f847fd2e0b77fc14e537fa90f747fa8a15c7fa06b4a7f8499b07f82934a7f7a64217f71e4d87f7187f37f6976817f57eaf27f53d3977f52b2177f44aabb7f2ee09e
| 7,50=>0x83da95eb83cad6f583c706e583acba208398d73383932b958386b2748384187c8380f7d9837418c6837051358356ba3683511bf28344a8128338be95832e82cd832b68f8832536a083241520831d11458319153a8316614b8305b7d3830496538304104082f64e1c82e95c5982d41a2c82cda85682cc7da082c94e7d82c42be682c01e9682b9661282b8af5b829c9a8e829b44bb829acd89828cdd1e8285cbe982715c098262e55d8260ad6e825e7a4b8252683982430f7a8238bc2c8230eab1822e95778228b49f8225368f822171ee8220674d8219c7d6820dd8df81fad10081f2241881f1988381e2053781d8643b81bd25e981ba3c5781a1ab64819bd47a
| 7,51=>0x8611dc41860d9a33860c7b8986085f5f86024dba85ee000685e2ceed85e18bde85c923e985bf1c0485b49e9e85a1b32285971bc4858cb28a858606c38584f57b858003b4857a00e68574bdac85690b4b8563b9c5855d499d855bfb8d854b2a73854745ea853dcad0852ee407852d66a88527c71d851b6f41851491bb8511afae8507a7fa8502babc8500f80184f247e384f20cf984b95c1084a8037884a7d9bb84a05766849b6705848854e48481b41c8480242f847b35ec846c9d70846b680184679d4b844e2fd88442ff2384324f2f84315bef842ef6a284271f83841c888a841b4a5884138170840edbc683fd2a9683fc3dcf83f3666283e7c87e83e0860f
| 7,52=>0x884b10be88444fc888360a7788350d0b8830d290882ec4868820c559881e9feb881a0c3a880790238807097888036c1088001fb687fd2f9887ed8c1387dfbdb487dae79f87d97f5e87b3729b87a704bf8786bbea877ce639877abd8b8778699887770dd6876c816487639ec3875a7709874a4a8b8747b9ab872e907b8726a34c871e17a3871de651871661468710cd9a8704183586fe6eeb86fdc13c86f1545886ec562f86e3d88486dba63786d3050e86d0f23486cdad1986cc883786970228868bf60d867fdd09867f9c99867c76ad866c67f1866571bc86610bdc8654e80e8650fd20863649d58634959d861f087e861afab1861ab8498612fdc18611e028
| 7,53=>0x8afef2a48af572688ae2912e8ae169d38abb9db68a9892128a8932f88a8815758a7e24388a5d3a428a55ace18a51a0588a4765838a41ff4b8a3ac1138a2c96dd8a2576148a1bbb208a15eab98a0d9c898a08349c8a077ace8a043e078a001c7f89fab06e89e3743989dfd07489d796d989d51ddb89d45b6989d3e45b89d3dd3a89ca2cff89c9a41989c1616989b28e7189aec22e89a0538d89a00439898c6402898883ec8973379f896a1bfb8960d7158958fafe8951623c892db86289258aac892273c1891ebca08916734288fe2d9988f7fff488f43f0088f014db88d503e088afcb9f88a56874889892818876a94f8874bf19886e3902885808ee88517548
| 7,54=>0x8e3f81f98e2b3c188e1106108dff3a608dfa8b208df3a9788dec845f8de7e5aa8dc3850f8dae6e5f8da9621c8d9046e88d828e878d632afa8d61b11a8d5c6ec08d4bb4948d4b02328d49b6188d2c988b8d154a828d1421f48d0d52518d0af39a8d06af4f8cfacf8e8ce85fa18ce034308cd4f53c8cbb3a5c8caf34ad8c9853508c8d8c338c81b7908c8140da8c7d2d088c7179ac8c6598f18c2e53b88c2e26198c258c858c1b587a8c157dc98c1042868c062d908bee3c8c8bec20ce8bd345758bcaa3118bc536728bba96a18baa56b58ba89cea8ba79c948b92c0ca8b8bb9c48b8087608b71cd668b5a8c138b5177e88b3fdd088b3b5fcf8b2ef8748affc005
| 7,55=>0x90e23b2690d35b1d90cb35f990b96a9490b8f34e90b2bd3390ad984790a76b8090973a5c904d1fbd904be16c90335c009031ab719027708390195f0c90132eb290113c4790015e108ff485cf8fd4e31a8fd314928fc292dd8fb934518fad00818f90bede8f77b0538f7342d78f6dda438f6bce878f650ca38f6222818f4127c18f3ee8f38f3b59ca8f25b4868f2229948f2120d88f0dce8d8ef4a3548ef3ef2e8eee21e68ed3cd0f8ed187cd8ed15d2e8ec83d768ec43b108ec01f0f8ebfa0df8eba75578eb9e3ae8eb19a1c8eade5688eadad168ea906a98ea772008e8b63208e8a59068e7601b68e6a71288e68832f8e64952e8e4a059a8e4468878e3ff29e
| 7,56=>0x935ae8a193503168934894979341ef05932f154a931ec306931101f7930c054293039b7a92f2a3eb92ef8f5e92dec0fa92d6906f92cf21cd92cefcac92aedf2992a4763d929648bc928cfa35927c2f8b92682ec49260c8b692553c259246dd3892421c899238acf79237151a92330010921d83049219dda3920dcb1c9209796d9202c71991e4743491dd4d3791d159bd91ce98d191beda1791b351f791b0833a919f32da918ade87917f565891785f23916b8f119160087491520d7f914b43359148928e91290a889128e2ed91285d149120386f911eac85911adf2c9113ac759103cd4e9102d9c390ff4e1c90fddd2c90f564ad90f3444b90e719e590e6dd75
| 7,57=>0x95df433695dce4ad95d4555895cda97495b42add95a79a0795a5ce6b959f655c959b6c6195913bd295893d0f9588f9d395863f839582b18b9581ea739568add29552b0e595347679952cd63b9529bb589526594894ffa49194f96a6294f6dbaf94ed304794eb0abd94e929a394dfeb5c94d0b99594ca6ee594c0aad994ae76539491e6f89491984f948df6ae94852a049482da5a9480e3119480d9dc94667def9451854f944d3fb1944ba801943b3988943897449431f51b942dde1094292518941a2844941105ee940849fc9404bdeb94030e7a93e9e0c593e38fad93e103ba93d61ea593d0dbe393ce5d2d93c5198a939ae5389370a8fa936cac809361f59c
| 7,58=>0x981b796e97fee82497f735e997f6f81597f694ce97f3558797f25fca97ec1ca497e0467297d4d6cf97cb4f8997cb1e8c97c3c61f97c01cf097b0954897afb3bb97a23eec97a16a5497a15e35979d661b97986af1978b3dca97852f809782c01f978038bd9738d2a3973865c8972a6418970ca0c8970525c69700e09796f318a796f0d59b96cff66d96c7b8e696c332c396c0e09996bbd06396b6a74896aabc7e96a5b830969e0db7968f51ad9680ac7c967b319b96674a719665da229660f8b8965bebdd965b1b3a9657378e964b3f6e96439efb963fb16b963ae1de9639cb2a96356dc896344e099632b14f962bcae1962247b4960f532295e96cbd95e23fca
| 7,59=>0x9a72c4d59a71318f9a5ccc9d9a4c687f9a3dc47f9a330d469a276c269a1ab0879a190a129a18b43d99fcfa9c99fca21f99fa0dbd99f4e4ad99d3b2c499d0f80799ca39cc99c50f7f99c4724799c4189499abc3b699a7864099a41e5199a2f530999fe6d59999f51f9994703d9990bb89998fd819998c03e89985a518997b344699544a2a994433ea993a15149935e12899213e3a99164ca398e6a96798e5fb0b98d79df798d4445598cee6fd98b47f7398adb6f598ac706698aa820998aa02e498a7adaf989f75579892eeb0988e7170987f6f6f987783df9858f46998552f7098522a449847d150983a866498393b349837eb2498219cbe981e6fe7981c8053
| 7,60=>0x9cd9f7c69cc8f7bd9cc8f46c9cc5bb439cbbb4829cb2d1189cb16ef29ca1cd319c8daa879c8c830d9c83980d9c7fdf899c6d1f639c6c08ce9c6734c29c53d2569c4d42a89c4a56ee9c4814c39c358cc39c2e19569c2679f49c0e56369c0d63619c0cade49be0b34d9bcde18d9bc9f0069bbf35b39bb9b1ae9baf29839bad4ac39ba7cb539ba55fd29ba069e19b9e87cc9b93f8e49b8d9cf79b7fdf3f9b74e5709b70a8649b6818039b5ec3ed9b5965879b3989a49b26de059b21f7db9b21d2e79b1c877b9af6c5739af06ec19aed619d9aec19339aeacd8c9ae330aa9ae114f69add17209adafc8b9adab54c9ad049fa9aba2bb69a99a5389a9243a29a90060d
| 7,61=>0x9f1b75c29f17cb4b9f13b5aa9f10b4319f0cce489f07a9209efdb1f79eecbcf49edbd7039ed53ba89ec24ba09eb72dd59ea889b49ea7c3419e9620c49e92c0639e706bb39e4bb16d9e3c04889e26fb049e15e64c9e11cca09e0e4b469e0476289df7e18f9df18fd39de68a2b9de100fc9dbc64679db1d2cd9d89e2299d800ac39d7f7e6a9d79e89f9d7991ec9d774caa9d75a5cb9d7434649d7135339d6fd0569d603a349d5fae199d562d909d55137c9d4d37089d45fc719d44803e9d3d77409d3395759d25e1db9d24f2aa9d20f26c9d20055e9d0ced9e9d03a0499cfe64de9cfcb3c49cf9bd899cefd9029ced9d279ce8814b9cde52b89cdba2ad9cda812d
| 7,62=>0xa26f09a0a2623472a25ef360a2565ca9a2513a65a24e2697a24d617ca22f628aa22c94d2a22bce0ea2257bcfa2180aaea207ee99a1f84a25a1e74955a1ddbfdda1c7ca88a1b5dd4ea1b27a0ca1b20f03a1ae948ca1ad44a3a1a5e2b0a19b54d9a191ab8ea1716ddda14a2092a143d273a13df15ba12b0aeba126751ca11da478a11ca14ba107c7eaa1051dd5a0e118e9a0dc7c1ba0d49688a0be07a3a0bd847da0a614dda0a4951aa0a4250da0a21ffca0921d5fa0869610a07e4282a07b422aa0662e75a0477fc3a013e526a00fac5c9ff145409fe2255a9fd166be9fbcd4b49fb8b9c79fb1932f9f90df709f8cdec29f8800039f79458f9f42452d9f22e7d3
| 7,63=>0xa5759c41a5534791a54e4de0a515e367a514b3a0a507f6aca500fb42a4feff66a4d51076a4cc5542a4ca1608a4c489e3a4b91221a4b517ffa4b46ab1a49fd42ea49f13bfa49a9eb5a48f9126a47d6e47a47ccb40a475898fa4735f0fa45da3b2a452e3eea44b3102a408bac5a3f05db7a3e124a9a3dc7c68a3d4f2e6a3d48956a3b90518a3b67e70a39a5cd3a3975594a393dbfea38dd883a38ca179a3683701a35a5a00a34f9b75a34adb72a346c686a33c5801a3380591a327c944a314a6d5a31158e1a30f3c13a30ebd41a2edfc43a2e120f9a2ded80aa2da8c83a2be867ba2ad8294a2a2d361a29168c5a289ec4fa2860875a285d457a27b4112a27223de
| 7,64=>0xa81422f9a80f3da3a7fb1a8fa7f7dffba7e6f14fa7dfd9f1a7db6ddfa7d4d044a7cfe673a7c52077a7c1c586a7b2d14aa7aac3e5a7a285a7a79d3da4a777835da7606b32a74be6dfa732f4bfa71de29aa6fc93d8a6f97c33a6f47981a6ea601ca6e73198a6c50138a6c04671a6b789eea6b14a06a69c87cfa699a71aa6987effa69020e4a68c2e0ca67773eda6728122a66f3ddba66725e7a644ece9a63a55f0a639516ba6360fc3a62edac8a61f6174a605efcfa604a908a60340c1a5ff4083a5f87c54a5ec59eda5ea84fea5e520bea5e3d643a5d5b4dfa5c606cba5c4a156a5bc6c1da5b6a499a5abb617a5a74283a597fdbaa5978568a58ada31a589e63a
| 7,65=>0xab1b2f2cab172eadab12be3baaf2499baaf0242daaee8eb4aaea4feaaadee748aad71aa5aacde361aac4fb7baab79bd8aaad9705aa9e3452aa995368aa972dfaaa954049aa920ebcaa8f3d6aaa6fb4e3aa685d3faa44b204aa334384aa21d480aa1adda3aa06e990a9f55042a9eb7ebfa9e16e53a9d1dc19a9ce2ca6a9c7b4d3a9c16960a9ab2cf7a9a48950a999738fa996045fa9768592a968e871a9536a94a94b931da94969a4a92e878ea92241ffa91d0e44a916e3bca8fb9015a8f08cc0a8ede9cea8e5d0a0a8c9e5bfa8bd6fb6a8bd1021a8ad0165a8aca21ea8a2bf79a89fbe56a897968da872b574a87094fba86a3724a854464aa8218cafa8166b96
| 7,66=>0xadc4e1c6adb97a87adb69058adb0b50fadb08e30ada17874ad544140ad450a93ad3d501dad3932caad35c87ead359dc0ad295048ad1e5243ad0ea42fad080c24ad053b4cacff3739acf151e3acd381d4accfa7deacc8866cacc84a03acc81c64acbffddfacba162eaca86183ac98b36fac8b8ee3ac83cb80ac8255c5ac817675ac7314e6ac6ddef1ac56af92ac5443feac54256dac5367e5ac45da2cac420561ac3e6c23ac337e7cac289a7dac0ac673abf936f6abe0e2ecabc8e7f9abc8a66aabb65ed8abaf05a7aba5f958ab89bca7ab7a011aab712bbeab6e66b8ab5bda87ab5b5b4cab55cf7bab4e0071ab404127ab3fbe1aab2e290cab289dd1ab24649c
| 7,67=>0xb0cdeb85b0cd5b1fb0ccdd78b0bc5ff4b0b32882b0ad83f2b090e9c0b0779f63b074aea2b0587262b0583ee9b0571d69b048c3d6b03cc93db0383d43b0361db2b0312401b02c2220b026ccd2b01d2db1b0143ba9b00be0f2afed3a72afafff68afa62828af7e0f0faf7bb3b3af7a3c26af71996daf5f1075af5aa4a5af558911af50cf39af45ce9eaf457be0af35ba0faf1df671af189cf4af061a42af0065b5aeed44a0aed76596aed171d2aece9635aec25dbcaeb402f6aeafc27baea3a309ae9f9d1bae9f5bb4ae966e27ae87bfe9ae747f6fae5cc4e1ae5881b8ae327f05ae299ca7ae25460badf415efadee9021aded9855ade79b22addf4959add84dc5
| 7,68=>0xb31cac56b30ad484b2f841a7b2f4cbe7b2efe22fb2e37f5fb2cbb342b2cb8ac4b2bf7791b2b2f8dcb2ab89c9b2a49ba7b29051e6b28db745b283692eb28013c5b27a4e33b2795c3eb27736d0b2757cd7b2711ac7b259f07cb257aae7b24c5d20b24ac580b245e188b244a09fb23bac84b238ad62b2227260b21f2b76b21a657cb20eaf99b20bb2a2b2009016b1e49a85b1d39006b1c4f3f9b1c2ab19b1a7d759b1998facb17e354eb17923f7b1702bbeb16ff541b16f872ab15f4649b15a085fb158aaf9b14aa711b13ff6fab13d6f11b12b9bf3b12a9afdb122d4eab1100ad7b0ef2a94b0ecdfd6b0ebebdcb0e8c5f0b0e81171b0e08e52b0ddfa41b0db5275
| 7,69=>0xb57037ffb56655adb556016db5528ee7b54ce2b0b54aeadcb542717bb5410855b53fa0bfb53da2fbb51c0a1ab5107151b50af800b504e155b501d2c9b4fffe32b4fc8b4db4fa1e7cb4f881efb4f7d1b4b4e63664b4d8ed54b4ce86a1b4baf8c9b4a3d187b498e620b4894d79b4774367b45a32b7b44d9e17b44b58d5b448afafb43d8773b434465fb42bb093b426074bb41d0b23b4149499b40ee776b40530c0b3f64ddbb3f4deecb3ec6637b3ea27b3b3de6636b3ddcfadb3d42dc1b3d1aa80b3c8b48db3c54a41b3bb5c9eb3a471e7b38b0fc4b386f684b37c29ecb37849e3b368d280b364829cb361b6b2b35528cab34e02fab3415323b3355603b32c6121
| 7,70=>0xb7d7cebdb7cfbbb4b7bab6b3b7b657f5b7b27dffb7acd118b7aaabe3b7a0c9bdb7a03c1db79c32d4b79b292ab7867b38b770f1a0b76b4173b7636b3ab754687eb7526753b73d3035b714a915b713cddfb70e8a24b70cafecb70a7507b7024694b6f97120b6ed9c94b6e9afa4b6e892fdb6e65291b6e20143b6d9a0e8b6d14ff6b6d02e76b6b5e525b6b4c3a5b6abc414b6a9c5ecb6987d8db691dbc8b65e319cb65c0c2eb6552120b6513cd9b64a4fdfb63864efb62f8258b60a8a9bb605e142b5fdf325b5f7c784b5f3322fb5f209beb5eca730b5e437b9b5d77a78b5bb9f8fb5a5d339b5a3492fb59b67aeb594cf52b5898307b583db7eb579a2d4b577335f
| 7,71=>0xbaec140fbada9144bad38824baca3dccbac50824bab8b356baa556fdbaa0b0c8ba7cae7cba788498ba709afcba654267ba48a2faba3d9460ba3765f6ba1bceaaba0bb800b9fefb0cb9cdc28fb9c71407b9b270a9b9b107bab9ae6710b9aba936b9a13734b99ae991b996172fb992fc3fb98ac62db986792ab986685db9826bf4b9719b42b9715553b952fcb9b9398848b9295ff7b925bb36b91f870eb90962f3b8f35f40b8edf822b8eb55f2b8e8166db8e53075b8d7f46fb8d0d08fb8beae3fb89768bfb8914bebb88d2e8db88c5615b8854be8b8731f76b85b2c78b840b702b820263eb817651fb809d13bb7f9845fb7f75ef1b7f362f3b7e9c99fb7d7e2ec
| 7,72=>0xbd773437bd70136ebd6b64e1bd69c96fbd68fcd0bd64523ebd50c6edbd35cc7fbd33a8dcbd325f96bd2a59b8bd29a6ecbd1b2f3dbd10ee83bd0b2f03bcfe3ca1bcfa23ccbcf8e451bcee1760bcdf280abcd95be3bcb5dee6bcb37326bcb32c7bbcb27aecbc95cc74bc88edefbc7a65cebc79444ebc70272dbc6e978fbc664b39bc610b6fbc553eb8bc4fedb9bc472097bc42f583bc3c068dbc3b1d0dbc37e1c0bc3681a3bc17db23bc045b02bc00bca0bbea3c37bbe32fdbbbc91242bbc8e194bbc1ebb7bbbe6efbbbabafbbbbaaa7b4bb9db562bb9901acbb90bd18bb89242abb6d235abb61b3f0bb4bbadcbb46e4f6bb3e66bfbb29f646bb0f6b85bb0769d5
| 7,73=>0xc0325cafc018976fc013e94ac00cc1c2bffaca0fbfdaa7d5bfd13716bfcd3978bfc8b69abfc458d6bfae6256bfaaf83abfa79e09bf9d4bd0bf937331bf78f112bf78d553bf76cba4bf7029dfbf67715fbf577ce8bf40986fbf3e434fbf3d08d8bf3a56fdbf2e5a1abf2bd73ebf0a61febf0a1071bf009779befa01b5beee88b3beedd4fdbeea7dddbee806e1bee61f68bed7fd36becf3c58bec95a35bec8bea0bebac41ebeb703e2beb3e61cbeb278cbbe9df539be9c7518be8612f7be7371f9be6f99b9be53cd7ebe519934be480aeabe3b5844be3973e8be2b30c7be1f6d7fbe19465fbe0eecc3bdc8e151bdc1f303bdb96bacbd9b182abd89e6fabd7a04b0
| 7,74=>0xc2fd5c04c2f47244c2cffe98c2cee484c2cdbe27c2b291d5c2aca6dbc2a2a272c2996eb8c2931d49c290d7e8c283123ec26de090c26d5b1dc2610432c25c6f88c25b0bb8c257c6c3c24fff38c247052fc242e0cec2333909c22ca220c1fd7ca8c1f6a43dc1ce500bc1c9c6c5c1bc7709c1a96bb2c1a70f28c17f93adc16561cac163ad65c1601293c154f0d0c1545811c13598b1c1337c70c11b3b10c1162019c10e2269c10c4012c0f59360c0e350e2c0e0c946c0df0f0cc0d0da16c0ca475ac0c94662c0b7d01cc0aac88dc09e75b0c09212c7c0916deac08a5aafc08780c7c0861f50c07c1ba5c0748cc1c06554bec05dd21bc05ae5fec052e528c0475541
| 7,75=>0xc62bc9f3c612f69cc604b425c5ea134ec5d7a937c5c150cbc5bcf760c5b30000c5aaa651c56c4c09c54905a6c5388f32c52d3fd8c52592dec524715ec5225093c4fd0946c4fc1dd3c4f8de1bc4d928c2c4d54735c4a7c596c4a72fabc493bb69c4928869c48d86b2c4869b7bc4840d55c475d260c473d622c46aa5fec46684c9c45ce08ec459a217c4574a0ac44a2a1cc443fda0c433a2cbc42028cec40c3618c40390a8c3f19720c3e5b7ecc3dac7d7c3cd1c37c3ba9895c3b80e7bc398bac4c3967a91c39324a4c382b34ac372713bc3538eaec34c706cc347e55cc33cc5fec33b806cc3387aaec33606a7c31f547ec31b4e37c3167255c30bc49ac30484e7
| 7,76=>0xc8a459f2c89eb67ec889c5d5c8786ef1c86a6385c8567824c8468943c841aa84c8385783c82ef7fcc82347cbc820b3efc81535b7c80eb981c802a9f8c7fa73e6c7f62bddc7f38245c7ef8c1ec7d69e3cc7d0f605c7ce8379c7cb7736c7c54bebc7c02090c7bc3204c7af27d0c7a9c683c7a6e26ac7975363c795510dc793bcffc792311ec78d41afc789a673c7709801c76b20b9c76513a2c75da5dbc75b411dc752fd4ec747a228c73f85b5c720ad86c717f575c717a1cec7064cddc6e392c1c6e189b6c6dcc9b3c6d81427c6b46406c6abe863c69f93d5c69b3badc69707b3c67df706c677f2a7c66ff20dc6659297c63c9529c6362552c6353b8cc630f72b
| 7,77=>0xcb7eee83cb7e85a7cb73402acb665a06cb605ecfcb58fb65cb4e5842cb40e5cbcb3d750fcb3bcc8bcb3bbb6bcb359420cb32ed71cb258f74cb0fc1e2cb0bb734caf5b965cae9b414cae1f21ecadea84fcadda030cadd644acac92dc7cab1db38caac0f4bcaabcfa7caa8d5dcca75b129ca698886ca67c335ca5ed14dca599a3fca5585f2ca47c5edca4178bdca3e858aca277314ca0b2a92ca012c1cc9f4c01ec9f3e3aac9f39e9ec9de0ea4c9dbe965c9d0fc62c9c0eda6c9b876f6c9a456c5c97c0597c96fc9bac96a4c63c969f6e5c959ace9c936a39fc9238502c91e2e65c914cd20c90027a7c8f1c2e4c8e09784c8de13d7c8d510dec8bf12b3c8a5241b
| 7,78=>0xcdf9d8fbcdf1f8f3cdeab404cdea8ba6cde68fa8cddbc473cdd960abcdd91d26cdbddd75cdb91986cdb72ab5cda90434cd71fd69cd718be3cd6fac33cd6ec280cd66f680cd64e992cd6392fecd583da8cd48f65fcd43de8dcd3ae5a1cd3458a0cd32d559cd2f0a95cd2b4e5fcd21a0e3cd1eb2b4cd1dda27cd0c5696cd0a9ccbcd03b1bcccf4e80bccea842fcce87bd5ccd5693eccd1d738ccc3a867ccbbb7d6cc9d49b1cc9a607acc993bdfcc9350e9cc8baa42cc769126cc61e95bcc6150cacc5a373bcc5417a2cc4f38e3cc478304cc3e905fcc2cd31bcc2ad72ecc16cf68cbfee891cbd90ecacbb5cb63cba5fafdcba4017ecb9ea01ecb8e9463cb82eb16
| 7,79=>0xd060da08d058b850d05800dcd0551163d03b5a31d037bf45d02f1e67d02468a9d018055ad00dde8dd0056888cfe578b8cfe2af2ccfdccf07cfd2a0cacfb7ecbccfa4f5e5cf92b21dcf904ce8cf8ffc72cf72de71cf72b9fccf6d4a85cf45342dcf3f5acdcf3c1fa9cf385642cf28fa51cf1a519ecf1678eccf02b5d7cf00ffafcef6bb2ccef36093ceef4bb0cedc4ab5ced29b21ced27627cecd3b9ccecc8566ceca7c99cec9ed20cec62ee9ce9f9ee2ce9eb483ce841edcce835482ce7b90e5ce701e15ce583a22ce51e14bce455897ce3e5cf8ce3d9e2dce378b94ce282fd7ce230107ce22f227ce1e568dce116795ce08b10ace024ab6cdfdf32ecdfdf003
| 7,80=>0xd34e66c3d34b891dd3295f64d31a3ddfd30e9684d305984ad2fe3d33d2f10c13d2eef510d2ecee05d2e99cc0d2dd025fd2dcb167d2d76a21d2afad9ed2ae1a7bd2a65930d2a620a7d2a2f6b1d28fb10ad267a39bd2489a7ad237ce6ed236f89ed201a7bad1fd0b30d1e6013ed1ddaacfd1d11257d1c90e1fd1aea342d19bdc75d18f407ed1889014d17fb467d17c50dfd1701909d16fc1b1d15a29f0d153db1ad1484aded1436072d13cce31d1310e9ad1208874d115f6f8d105bba9d0f76e1ad0f5ccbdd0f51f98d0f19d14d0e7dfe5d0e78a46d0e63cdcd0dda1d6d0d0b1ebd0c935d5d0c584e8d0bd291ad0b2c959d0a7e4b7d0924cd5d06c01a3d0677363
| 7,81=>0xd59cdd01d59362abd591304dd587574dd57f8418d57ed6bdd577f7dad5756daad569f859d55a736fd553725cd54a9956d546ac28d5317004d52ab28bd519e648d50d27c1d4f6fb50d4eaa5a1d4df9de1d4da6b33d4d0a27ad4d08ad9d4cafa5ad4c8ae8cd4a775e2d4a712d1d4872ce6d47feb4ad47d079fd477d2c5d4686d24d4669eaed463643fd462f96bd45d96aed45c70a0d4522e33d44abb87d4387329d436c362d4344d35d41bff96d4109b09d3f382cad3eb3c94d3ea60a3d3e772d0d3e2fdc8d3de16e5d3c63ca2d3c51786d3b27eb5d3b1156ad3a94d86d3a68445d39f1713d39dcf33d399e5a4d38e9142d389cb43d371baa9d35af6acd3521fe3
| 7,82=>0xd80a22eed8024e63d7fd21bdd7f9dbaad7e687ddd7e58a69d7e2bcc4d7d5d0ded7cef57dd7b4c118d7b3a712d7b15748d7aa4ecfd7a789b7d7a6ef21d7967a8fd776fbc2d76c7570d762b488d75e7446d74b924fd74a1ecfd74724c7d72b96d8d726df07d7227acfd713c554d707c166d7014f1ed6fe43bad6fd0f83d6ea6da8d6e3d6e2d6d23ac3d6c90ca8d6c47819d6b74c8ad6b061d5d69fa0f9d69c2de8d69bf0bad6907650d67f456fd6767920d67328c6d66b6b7dd669263bd668f942d6635d58d65213c5d650e74bd63bd186d63842f8d6174ea5d6036ab8d5e6505dd5e317a7d5e2538cd5c294ded5b7d70dd5b2642fd5aebdbdd5a16048d5a09dda
| 7,83=>0xdabbe303daba3580daab7737da9ac2ddda87c0aada87b934da86e81eda8441b0da80b367da7d01fbda7ad362da742287da73ef84da6acdc2da5989b5da4da1b8da4a76bfda4832b6da3f2240da13d6e6d9ff4233d9cc789ed9c9f230d9c728ead9c229b4d9bdb3a5d9b3db06d9b1e47cd9af9c6ad9a29b2ad99e3edfd99ba745d999a528d98e65a1d96eca18d952bb12d9326261d922ae80d9167e39d911e96ad910c7ead91063e7d90bec5ed8fa78aad8f65371d8f21aebd8e47d28d8e37c9dd8d4cf14d8cf7affd8b64af3d8abe9fdd8a861a6d897693dd895cf27d885c06bd87eb853d879d994d8746043d86d374ed86cf55bd85ff3a3d85610c6d80fce15
| 7,84=>0xdcace3bedca48ab9dc978dbedc929fe0dc9295e5dc88f27cdc885b2cdc7fb214dc7f8178dc7df77bdc72a537dc6cdf59dc62e30fdc5f8debdc5e5be9dc479e88dc43e961dc2c2ea8dc295207dc10ebf8dc0c9aeadc07ad7bdbf90d18dbf73f78dbf4b9aedbef0084dbeebb3cdbe99d46dbe77465dbe6ca72dbe38579dbcd431adbbcda34dbbcc039dbb41fcddb9ee3a4db94a100db8f242ddb8d098fdb8c70d9db84a747db63e401db560086db4a4984db49fc67db493ac2db471eb2db3c7883db3a7883db371822db341791db33f8b4db325f99db1fa441db1a9566db1498c4db0dd825db0c62e0daff1b7adafe5f18dafd39fcdadea6bbdad6f6fadad297f8
| 7,85=>0xdf73f20ddf689995df654fc6df5abe5fdf49ba78df3f46c1df3ad5e4df36ea57df2ad8c2df1f305dded0f9e1dec8253fdeb92b5ddeb4ffcfdea1e6eedea116d9de938993de91d7d4de8e1fa7de895a66de8333fbde78c79dde78ba99de71c86ade70d218de67c92ade4ce907de4aa197de3dcccdde34a5bede21deb2de13fafbde02893dde01e636ddf21308ddea88f9ddbfac40dda6f190dda57869dda50c66dd9a0f1fdd98b064dd8f37c4dd83a243dd824701dd724a43dd657afddd4c1633dd4a08dadd421db5dd26b2e4dd1f77c9dd1e5649dd1603dcdd15e2f2dd1501c7dd0dc3a6dd067194dcf996f6dcf112a7dcec1950dce2c750dcdd3c42dcd25f5a
| 7,86=>0xe2780da9e26ee7f2e25254abe24f1263e24ca08ae244322fe21efec2e20bdb3fe1ea3a75e1e6f808e1e696f7e1e57572e1d954c1e1d8c721e1b2e50ce194990ae17d7e44e17d7254e16e4308e1640d3fe161cd20e15c10b5e155fee7e132d38ae131b20ae12ef940e1198d88e1068de8e0fee52ce0ec28cbe0d1b382e0d17e92e0b8d47be0b3b57de0a6796ee09f8c63e09cba4ae095d343e093ebf4e09193dee08ad292e04e433ee047a3fee0474cf0e0440ed4e01e4c13e0191ec2e0083f07e00828dde007fa12e0052d1ee001970bdffc8ee3dff458d1dff266fbdfeb1a44dfe67cc1dfc8df14dfc7d941dfc27402dfacf744df96a771df8ce357df8263cb
| 7,87=>0xe4f886fee4d11b7de4c76b0de4bd0877e4ba2484e4b62127e4af4ebfe4a9e3a3e49b4d79e46c6cb5e45c359be452d2fae4500a1ce43cb6cee43a3772e43531a7e42c49d3e42b2bace428979be4243177e41edda2e40feaa4e405c412e3fff1c8e3f93739e3e7a593e3e12ae3e3e04fd7e3deff42e3dec04ce3dc3b74e3c57acfe3adfa9be3a5d78be38ec01ee389ab9de36bce5ae36ae687e363ff25e362f22ce35b7132e354e2d4e337d7cce326ddb2e31fa3c4e31d604ee307e54ce303b802e3035dcbe2f50778e2eb338de2e3989ce2e2cdd8e2e1e860e2da1212e2c8608ae2c355ede2be179fe2b8fe55e2aa949ee2a6711be2948354e289e060e28174ac
| 7,88=>0xe7d04332e7c8735de7c3d4a0e7b8711ee7adda25e7a7667ee7a738dfe79b827ce79770c2e78fdf90e789fec7e7759e5be767a87de75fde22e74bdb35e749fcbce74737ffe744e36ce73e88ede73d676de72a28cee72356eae70ef5ede7070c2fe6bd4879e6bc79abe6b36fdae6b188cfe6ab5418e68c3aa7e67e6f31e66428f6e65b54c4e65b4369e6503d95e6448016e63d9a3de63bc49ce62c10e3e629f4d3e5fd8e35e5fd8c3fe5ef3901e5db4d9de5d8f370e5d38ea4e5cec0b0e5c17cdce5bf90f6e5b94628e59d3c46e59bd30ee58e4d58e5804c8ae57d50cde57598b2e56b64c6e5641f8ce556f8a8e541f2c5e52c1f09e5202be9e51eef8ae4ffbee7
| 7,89=>0xea344cfeea25d05dea1ba007ea19c078ea1369f5ea0ae47dea06247ae9efc144e9e639a9e9e47706e9dd8d58e9cec41de9cd7e9ce9c386b6e9a7865ae9909115e9875a83e9769beae9765fb4e96e80f2e9609837e95c877ee95b90bae95a7584e9490a8ae948f6fae946ed3fe939ee55e92ab90ee91d63b7e910f467e90b6bafe9071898e9027b6de8f76ae8e8f5ae28e8f424f5e8f2623ae8e696bee8cfde1ce8ce867be8cd5f1ae8ca96d6e8c82370e8c414f8e8b6d2d3e8b5f0dbe8aeb25ce8acb89fe8a9853ae8961beae8876444e88595a2e86efc06e86bbbfae86a64d5e84dc8a3e8157b32e80c83a2e7fb7fbbe7f003bee7df1e31e7de9be4e7dc6d17
| 7,90=>0xecd3b4a6eccb6c1cecc1ecd0ecb57343ecb3c55cecb35472eca077b3ec9ea5b7ec9c2206ec9a7e8eec8a0b09ec6c0ff4ec58de1cec4bb212ec302fc5ec272f94ec1ef982ec10fb36ebfc602bebf4d649ebee99d1ebdf57aeebdddc9febd2fd12ebd2cca1ebbc444aebb454b3ebb28bf3eb9fbe0deb96609deb93ca8feb822b77eb7fd2ebeb7c6c6beb789be8eb6c27c4eb6944afeb5a894deb591d1beb4854a0eb45ac8beb37608aeb29b749eb26a90beb241f5feb180d85eb172ed4eaf9cc7fead6c2d9ead2ca96eabf1752eabc27b6eaba3893eab2b4aaeaad8164eaac472aeaaa7838eaa397edea8f6223ea7c3ec6ea7106d2ea6f7d78ea51439eea40ea4b
| 7,91=>0xef6afd0bef67eb26ef65954eef5ee9baef5dc83aef190746ef131603eef84847eee89a33eed7a9ddeed3fb67eed2d40ceec9442eeec325f8eec01113eebbdce5ee978a08ee9662adee879b49ee7f9185ee72bb6eee713948ee6e34c1ee6b0b6bee666309ee4ea47bee47171aee437a56ee409cb3ee38e3bbee245dbeee1e2afaee0aa5bbee09b3d3edf64253edf3ef71edebeb8dede5e2daede34f6dedb75b5cedb4349fedb189deed9890e1ed981f5bed976f61ed8ef1b6ed8ed057ed8d6abfed7dce3bed7c7d4ded75b59bed5d9eb2ed5b9acced5b6f45ed59ca98ed3e94beed2fc07aed2b43aaed21df39ed082e5aed01d4e3ecf7f41eecd776e3ecd5a27b
| 7,92=>0xf21f6a02f217238ff216472af210ab64f20cfeeff20466b1f1f1cc0ef1d0b051f1b98457f1a6a423f1a17d39f19c8015f196fcb7f1903ec8f1901555f18c694af1839309f181d630f180f904f17ae1dcf16aaa67f14ce69cf14918f6f147ae36f1479bc9f1460d61f13e2ae5f1286cd0f0f92e04f0f8bf8bf0f78f44f0ee072df0edc05bf0e3cff1f0e3293bf0de9416f0cbc3abf09d1bc7f0920fa8f0898e10f086bdf2f082c28af07ef66cf0671c39f0658dddf055232bf04beee2f04381abf04046c2f03871eff0330a4bf032a62ff0324ef5f02c8ecbf0287f7af01c83eaf0037f7cefe7508fefdd8b07efd7755defc80800efa119a8ef7e239aef7532f2
| 7,93=>0xf4740c90f4706ab9f46e636ef45f66d2f45dabfff45af5dff446566ef43dce4cf43d4ba5f4360d01f428c65af426a60ff41e2276f4078436f400da46f3fdefe4f3ee41d0f3ea897ef3e9ef1df3e854daf3da4109f3cbb253f3c64d9cf3c47ecbf3bf299ff3bb7509f3b15c9cf387bdb9f383930bf3822917f3816d9df375d8ccf3713749f36b7290f3606e06f34d3af6f33b71c9f31ae07ff3179a41f30d80b7f3093091f2e9a7faf2c2c767f2b37b2ff2b31953f2a8672df2a55e70f29f2028f29b473ff290b046f290126ef2889e5ef285dfa3f27bc33ff275d512f2713070f26bb1a8f262aec9f25d1db1f25bdb61f254adcbf242b443f23c00d4f235d2c0
| 7,94=>0xf707d8e4f6f7f985f6d54942f6d39ddaf6c982edf6c729faf6c066e5f6aadfa2f6a019e9f692c7a7f688fff8f683f586f68259a4f66f417ef66ef0a0f65f428cf65c1c52f64df02df64cc84ff64ac704f64306ddf63d5f6ef6324580f62be271f62b2e35f623bdfbf60fc173f60c1dddf609b631f5fae3a6f5f4ea7ff5f26b30f5f0111ef5e0a920f5be7247f5b5a0b7f5b52b39f5afdbd6f5a1ed73f59a8b28f5932591f5899574f579bf66f574878ff56a8bdaf55ae623f556c493f556a00ff55508c2f538d14ef531a587f51a74c1f51a7091f50516aef4f8fb1cf4f53787f4ea839ef4c90fcaf4bca032f4aad4cdf49d26b4f488a495f47da7e7f47660b0
| 7,95=>0xf9d01accf9c15afdf9ae1e3df9ab2b37f9a4d913f9990440f99495c3f9725451f9704d3af96567faf955918ff9510ae2f93a7058f935c4fcf92fc572f92e228ff8ff9542f8fc3d31f8f9ff6df8f161b6f8ecb03ef8d2eecbf8bbd91ef8badb62f8b9f8a6f89fe08cf88f504af8882d4af8780e3bf871c7d7f8624eb0f8303bfef828d0f3f81f4da2f81f4849f81c60c7f819b069f8082ebcf7f46775f7f09529f7f059e5f7eb9ceaf7e5fcc6f7e06244f7dbb46cf7d3fc1ff7cd22baf7c75965f7be6b40f7baa426f7b988dcf7b2497ef7a3ff27f7a3405bf79b7305f7969b7df78aedd5f7882680f7613524f73cd599f72fa4e5f71d56ccf71c6658f714181a
| 7,96=>0xfc91bceafc81926efc7554a1fc5de8a8fc53ff7afc4d64a7fc47e4f5fc436a4afc3dc201fc294600fc279e0ffc20420afc15fef0fc1306f7fbf4055bfbeb9398fbea33fcfbe953d8fbe36dacfbe24c2cfbe18a7efbd1887efbd0967cfbbb9139fbac2ec3fba93dc4fba1157efb9901cffb8a7779fb8955f9fb6ef74afb5b3820fb3a2978fb2c8b95fb2c3537fb13160efb024a8efaed73a6fae6fd5afad443cdfacef282facd4364fa90474afa9031fbfa84ef47fa787363fa76b6f0fa60f986fa58b4aafa416339fa4148f5fa2d9bf2fa2c2710fa2a9cbafa27f054fa25d5abfa24b42bfa1f7d30fa1f7688fa0bd329fa06e886f9e97e79f9e0b0ebf9dddb6c
| 7,97=>0xff0d1c5cfec248c7fec1bbf4fec1b330fec084c6febde1b7febce070feb645d8feab95effe9dc233fe9c7f88fe87eee9fe803b8afe7eb338fe7668bbfe7585ccfe678e93fe619b95fe59ae6bfe514d68fe38c3f2fe323a0ffe2801a4fe2708a1fe21e3aafe1b80a9fe12a1a8fe0cab66fe0a1e76fe057cf6fdfa7062fdee0c58fdcdad17fdc720c6fdc2f1f8fdc28a76fdb679b8fdac86c3fdaa05d8fd965150fd8b5f58fd89cbc2fd8922e4fd867ad8fd81f649fd6d028cfd540691fd4fa1e6fd478186fd4584eafd441881fd3ff3d2fd356fecfd1b99bcfd03f774fd02ecc5fce8d448fce2c56bfcd3a91afccec9adfcc9048cfcb46b36fc9f80c1fc991b39
| 7,98=>0xfff4e63ffff4b4aaffee5923ffe3b0c3ffe22cf9ffd96b43ffa9609fff9eb4fcff99d63dff899177ff85631dff82b729ff6102ecff5a48bdff559b3bff52b1c7ff49ce9aff34fdcfff33d142ff32a058ff3164abff0dac10ff0d4938
| 8,0=>0x11b64bff11aae4c0116016d2110afd6410f0a17210b16818107781521073bffe0fefbccc0faf93c90ee511e50ec884de0ebf4d9a0ea906110dbf96df0cd60d1e0cc1cca80ca24ddb0c9e0c570c563a950b9b48830b54616f0b374d8a0b35efdf0aa8f4270a60a81409feca3f0967067a08f0699f08b5f41c08aa7c5a08907df8086e357908065e62073c45ab069eeccd0695a14a0668204a05f958d2059eaedc04f3376104ed02aa04cf27f204c600c104b6c60204a865bd047631bf0333774f03118ff103051fe303021e6a02842a9c01fb5f37016d9e6101467db5013fe61001174c1400d1f0a400cbeb6600b872620093376a00453c8f003eace1002036cd
| 8,1=>0x2447639024055383239bea5523310071231e20e722df3f3622d789a122a3e304227560f62142312620f54f3b20ea4e8a20ae2334208ea467206aae872027ebdc2021effa1ee2aff31edd7e481ec745221eaa1d8f1e921b011e6205351e1c5c4f1d757fd41d0becce1cfacd2c1cdcc02b1bf8b88d1bbe6c9e1b43d18c1aeadb591ad78d511ad36b7c1ac198af1aa62dde1a9e9e381a5476d61986398b1980779f1961a2381955cf691943f92018088afc16bd1d7b1681bc1f162d16bd162210d6160019d2153f19d914e094cd14de4a0f1449dc9b144887a213fd4b2b138f9cbc136ba65f133c2d5f1336e619130f60aa12d505401216b0441207d1bf11d662b6
| 8,2=>0x330c36553307e32532bb575932684adb3206201b31fe384531c889d831ad54f131a894ee3170e39231583b833149a7e130e6524430c6d37730c3116930a17726301e3d542f57c43f2f3250042f00fca22ef5dea52edac2b72ebb43ea2e7da6f22dfb0ae72de508d72d8c0e342d6133f32d36f2db2cf9fa862cc67b172cb07cec2ba092092b8527382b839b572b62023a2b1109472b095fae2b090c072b01a7932a45ba8629f3f66929f0cd8b29a46a39292e02732915db9728811659287ef0eb284b0c5028250d0427bcab5027a978b42720f3cc26ec2aec26c04ebd267838b5265d0a2d26386f682604fb9125ac055e24fdaa4b24bbb193249c32c6248bc5cb
| 8,3=>0x433b24b14326b1434307327642749e3441dc277141dbf33241c2ea464168577d41234967410fc082406de5fe40544d4840527b2d3fae446d3f554e3a3f3aa4fb3efbfb803ec402313e721da03e699a6e3e2d290f3df0ac6c3daf1dde3d25fb183d0232233ce10e663ccd04e53c757ae83c1970f13c0091763bfb8d273bc3a0de3b6863173b5ddfa93b2cbf5c3aefadf33a648f413a4853b13a402ce33a0d9a3539fa9a1c3992ca81396ba14438693cfe37a74e1d3790814c370a5b9a36efa76c36ce6c9836a93b0c36a282d535d76b7735984d463578405a351f0df634a5d266345d6bdc34496b153410d89433e0e99533d4196533ce39403329c07b3322435f
| 8,4=>0x52d1411e529bb847526860cf526425a7522a4df45215c7f751fe2cbc51d9569851aca28f516de786512ffef750f9989350a4beab5014b965500a601f5002656f4f7395b04f713d244f4fe8ea4f2800d64f0882094ecefb284e4849064dfc4eb64df78eb34df4813a4de12b7d4dcfba414d76a1094cbec9534cb57f314bf969bc4bece9f44b8149c94b569dcd4b4ee5b24b2ed1a64b06ba194ae73b4c4a9cbe514a77d23b4a2d35dc49b0fb2f499cfe414944338748ce54784891e31948912ec4482ba1ab481db40c481ac08447e6bb2f47d2951c479f64d4476c2975475c50c04616fbd64614786445231c434521a86d44c168c244ad0dbb4453f48643ba494d
| 8,5=>0x63f4cda963d51afc639bd776636a59766311fb1062ae7f726286dc0d626b713c623735a8620ceae261b3f4af619b70116136ef2360ba6ec5604fe96a604f52e15fd3b6655f6de2c35ec084425e195a8d5e161e645e10e0c15dfd3d625df25a1b5de0fcbe5d93f1265d46fbc85cdd1d505c6978745c5fbbd95c488e7e5c26154f5c0dcb005c0b1aa25b74f40d5b73d8285af9431d5ab894335a9b1fdb5a3c313d5a0352625867cae95850d10b5823026758064eed57f8ee6f577049b756ae13f9568baba2565419025602159d55980e5c558866f05519d7095516bd34545a3c8a543ed1b954330f0c542410685419e9b353915626538cffa05359555f534f3273
| 8,6=>0x7311c95872f0721172a95bdf729169197271ea4c7259d679723a57ac71f118cc71bcbafa70fc086d70db1ef570b2afbf7059b98c70575cd5700b336f6f9d27096f1425a66f1046e66ef517be6e9645016e8873706e64c1bc6dcf13806db544426d89dc086cf3b8706cdaf1296cd621c86c7e46326c37bcbb6c1b40146bbc4c436b8e496c6b8b3b116b7c0fc56b76fa9b6b6697026b577bce6acf69926a8bd2096a3d7e806a3b817269ea3c6069e24c51696b8cf968fc30ae68de6ce368a1fb84686f01b968512e5e682ff1e568171f1d67a59792679122a7677dacb2671fcab566bc0dd1666e2e96655bfd36651d4e3d64dae39a64bd262664926b9a642e2bcd
| 8,7=>0x84195572841790bf83c26bb382d41a2c82d0122682c94e7d82c6a6b182b8af5b828fe9ae827c3dfc8243c69e822171ee8217765c81aaf6fb80f64d5080731425805be3d7802a73bb8014f0e37f53d3977f0343a87ebbc01e7eb2d36f7ea56a6a7e97689e7e3f983a7e22af5a7dd3c4897db9ea837db43c357d3cac9a7d1d2dcd7cbfc3787cbb43ec7c92b47f7c7be0717c5b091f7b528a7e7b0237f87a32fa9778fb7fc2787b752077effd4477b5dbc2774bbf56771686ff771055fb770137a376f68a4576d2ca9976b75fc8768b286a7635234b75cc78e575aa4c35757f303a7552bdfa75479d9a750b1f277428bfde7409411173f34baa73329f5e73294597
| 8,8=>0x93068f4c92f0237992e0e79c92d38e9792b6034a92ae1a5c9289c9ec92873e7892421c89923e396491d6439791c7341891785f23915b7e1b9141070e91285d1490f564ad90ebebb590a2581e907ccecd8faa4ba28f01a8b48efeb8078ef3ef2e8ed187cd8eade5688ddf2beb8d7f55b68d5113b38d0716578ce85fa18ce7d64e8c95ed0c8c10f0e68c1042868bf172198bb268438b6eed9e8b61d40c8a76fbae8a67f5448a043e0789f63ac189a1ac31887d300488647e35883f8ddd87cb098a8786bbea872dc5b786e8af73867fdd0985c9ba7285c923e985b74488858003b4852d66a885270d81850aee9b84f55bfe84c7758184b6df00846b6801845be947
| 8,9=>0xa5ea84fea5db61c2a5d5b4dfa5c75cf3a5978568a57361a1a514b3a0a4cc29c9a472133aa3cefca9a3bde070a2859a80a2661bb3a1e6fc66a1e564c6a15bc827a1344e2da101cd28a0f36ce3a066e521a0477fc39f8cdec29f2313f19f1e29959f19ea619f07a9209ee06de49ed5d86b9eb437779e162b6a9d79e89f9d24f2aa9d20055e9ce0b5e49cc8f46c9c885e1d9c459e649c2bee229bbc509e9b8d9cf79b21f7db9b1475d19afce2d89a0089f399a786409980a549996c5a409913640d990f055f98c991c498aa02e498973c9f97aec23f96f318a7969e0db79649e08295f78a54955f4ef095291f4994dfeb5c949de611948df6ae9475f5e2946e667a
| 8,10=>0xb613ebd7b5eca730b591924fb50af800b4e9b1deb4b3b4c6b4a03487b491c557b41d557ab3a95da4b368d280b3415323b304e1c4b2a3cb2eb2844c61b27ce81ab2468419b15f4649b0e8c5f0b0348ba6af60645daf200c66aed26825aec5d0afae6b26b9adf301b7adbfaf3ead7def0cad7756d9ad46c485ad359dc0ad2745b8ad05e9a2acf92c61ac861719ac4a1ed0abaf05a7ab785201ab1b2f2caaea4feaaa812363a9a48950a975617ca94b931da9145703a8b26533a872b574a864ffd5a8620695a7e6f14fa7d4d934a7b96e63a798f9c3a7400390a735ed92a6fa5c8fa6ed1827a6cb3c61a6739504a6728122a63d826fa622179ea605efcfa5f74bf2
| 8,11=>0xc6d08e94c6b46406c68a9c41c66f6302c6289fe1c619e4b5c6141a96c5ec2e82c5e7f2b8c5662014c5388f32c493bb69c4869b7bc47c0482c467c40cc448453fc4400207c42e087fc40c3618c3f8532bc3c4f125c36bfaf2c3167255c28d0333c2075924c16977d6c163ad65c112ddecc0a73121c0966103c039f8b7bfd70c6ebfbd0a3cbfa19f6bbf67715fbf19e5edbeed291fbed9a96fbecc91afbe8dffd9bd9fa8efbd8b1249bd3fe5fbbc3c068dbc1fa13abc18b1fabbe4e84fbbc8e194bb61b3f0bb254291baf8495cba27504eb960f297b9373f9fb9295ff7b82fd452b7bb5335b79fdac0b779a194b7406d33b6abc414b691dbc8b631a6f9b6291c1c
| 8,12=>0xd4ed72a6d4b10147d3c63ca2d3a68445d38e9142d3521fe3d2e07a64d2d3b45cd2c0958dd2a65930d2365cc8d22e14c9d165d885d1310e9ad0cc2be9d06b8fc6d0677363d060da08d0056888cfb8a2c9cf904ce8cf81a58ccf6d4a85cf30d926cf06edf8cef7da1dcebbeb1bce114d24cdbbeab8cd5a4b86cd48f65fcce20a59cc5a373bcc4aea5fcc478304cc36e998cc36ac9acbf23cc2cbd407f1cb40e5cbcb1b19aecb0fc1e2cae7916dca1572a8c9ddd482c9b876f6c9a456c5c9849785c981efb9c9590304c8ec2313c87e1be3c8468943c828b3aac802a9f8c7f38245c7e637e2c7cbfd5cc7a9c683c78d41afc7558b2dc71fce87c6fd3092c6f00d61
| 8,13=>0xe4a5f942e485f6bee43531a7e3ede827e3dc3b74e373892ee3441c50e27799a6e24c6178e213ea1ae1fda3b0e1339984e0f2dddbe0d7730ae0bbd2fbe0a6796ee0715573e06272f8dfd6d377dfa1c125df774743def59cbcde938993de5c6e1dde1e3019dddefa62ddd521c3dd10eaeadc6cdf59dbeebb3cdbdbd66ddbdac9aedbcb958cdb4cdd95db4a4984db2fc5f2db1f77c5da86e81eda79ccceda783035da5989b5da4da1b8da33e144da06f2c2da039a49d9dab03ed9b473ced8904d6ed84b989cd842122bd7fec7e1d7b0adb5d6c074b0d6aabb66d694e9c0d67959bfd67328c6d6635d58d65718f1d631b3d6d5c829cad59c9c61d55a736fd55657a7
| 8,14=>0xf30b05c1f2d6b2c8f2c2c767f25bdb61f1f5f5b6f1e336e7f181d630f14dd8f9f13c6c6bf0f81988f0bc0f31f0727b9af02a4333efdd8b07ef4720c3ef137eeeeefed7aceefba232eed3fb67eed2d40cee47171aee245dbeed93b887ed7dce3bed2972b2ed07dd7bece6f6eaeccc1bd6ec8e00b7ec3c7af7ebf8fa5ceb4fa025eb36969deb295ee9eb180d85eb1717d0eaf6a9f2ea1e8dd0ea03467ae9765fb4e95a7584e95523fee94eb3d6e92f3509e8acb89fe80045ffe7cc0024e7b8711ee7863c30e736124be71fc269e7157f59e6f6008ce6b188cfe69bf3b3e68caef4e64fe484e63530d7e63479b3e60b320fe5cca0eee57d50cde551e893e4dcea3f
| 8,15=>0xffd6479cff9dbf47ff136214fed2edf1fe521eeffe32a022fe0a1e76fde64ee6fdbcf33afd8b5f58fd72671ffd2841b5fd22e8c7fd12a873fc7fdba9fc036640fbc64108faf21b57fae23fd4fa9c26b7fa80bbe6fa58b4aafa241b88f9ee31aef9990440f97354acf8f1e7cef88f504af856dae9f852deebf84aa400f81f4849f81a8f51f813dd62f7f87291f7f478b3f7d4f9e6f7b02dd0f6f7f985f6bb8826f6b6004ef5fae3a6f57c48c0f549b38df4f53787f4ad1a0ff4a4276cf493c257f488a495f4826494f46e098df43d4ba5f424c639f42315aaf4164e03f3c132aaf37f5b70
| 9,0=>0xe63530d7d4ed72a6c7e637e2c6289fe1bb61b3f0ad359dc095f78a54887d300482d41a2c68de6ce35215c7f74f2800d64f0882093e699a6e3322435f2f32500404f33761
| _,_=>0
def CV : Nat → Nat → Nat
| 4,0=>0x8010b0014932500304000005350820b0000040040213000000000001800149314c430200149304c0300000c9504c830000000000c0107000c9514c8301001884350c30b00000000c0107000005350820b0014d204803000010d5250c300
| 5,0=>0x524c42130010520480309000005250c20000000000c9104000000010010500000504c820000000000c410f00000000c910400109314c430d0000000000011000c9514c8301000005110d20000000000c01070001a4000e302000005310920b000000000000b0000000084106000003248520400000000c0111000004148020900000000c010700000000c910800149325003040018d511093010000053508200000005010d20000000000c010700085204413090014d425083000000000000004000000000000b000000008010a
| 5,1=>0x8010a001095150830100000324c12000015121484301000000010010500000000000170019521500302000000000000a00000514c8201001094148530100000544c820000000001001050015121484301000000000001a0000000000017000000010010600180324c83060000000000004000000000001a0000032485204000000000001e00000540c920b00000000c910b00000505082000015121484301001895110d30100109314c430d00000000000170000000084106000004350c200000000000000100000540c920b
| 5,2=>0x10910440309000005110d20b00000001001030000040484209000000000001a0000051412201000005210d20b001853210030200000000c011700000000c0107000000000000b00000544c820b0000000000012000005050c20000188434c9300000000000000c00184425083000000000000001000005250020400109515083010000000000018001052048030900000540c920b0018d5110930100109314c430d001052048030900000325002040000000000012000000010810b0000041480209000000010010500000524c0200
| 5,3=>0x1a4000630200000524c4213000000000000400000001001050000020480200001512148430100000000c4105000c93148530200000001001050000040080203000004008020300149215003020015121484301000000000001a000005110920b00000000c0107000000000001a0015121484301000005040a20b000000008010a00109414853010018d5210530100185321003020000000000017000004350c20b000000000001100000000c01070010d5250c3000014d21484302000000000001e00188544c53010010d10440309
| 5,4=>0x4350c20000000535082000000032485204000000008010b000005310920b00000000c0107000000000001200000504c820000000500c9201000005110d200001893110030200191510c93010000021100206000000000000a00000000c0107000000000000000000324852040000052500204000000010810b0010d5250c300000000000001a00000000c410500000000c0107000c9514c830100000514c8201001953210030200000000c910400191520c130000109314c430d00000000c41050001a51500302000000008010b
| 5,5=>0xc9504c83000010520480309001000380a302000005050820000000000c91080018941084300000000000001800000000c91040010d5250c3000000000084106000000000001a000000000001100000000c410500000001001060000000000000000000000001a0001a2150030200151324c830000191530843010000053480200001512148430100000510c920b000000010010600000544c820b00000000c410500109314c430d000000000001a00185540c83010000051109200000c9504c8300000854048430900000000c0107
| 5,6=>0x120000000100104000000000a10300000000c010700000000c410f00000500c5201001915308130000000500c92000014941504301000005010d200000000008010a0000000000018000004008020300000404842090018d54085301000005250c200000005110920b000000000001a001052048030900000000000170014932500304000005150820100000000c011700000000c01070000000000010000005310920b0014d2148430200151214843010000000100105000005040a20000000000c910b0018d410c4300
| 5,7=>0x2110020600000324c8203000005110d20b00000000000170000000100103000c9514c830100000000000000018405880300000005210d20b000005040a200000000000000a000004008020600000000000170000000100105000c9400803040000000080100000003250020400000000c011100000048412090001a52500302000000008010b000005250020400000400802060010520480309000000008010a0014941504301000005110920b0000000000017000005250020400000325002040000000000018000005110920b
| 5,8=>0x300149314c43020001a4000a30200000000c9108000000000000a0010002806302000003250020400000001001060010d5250c3000000051109200000000008410600000524c421300000314c4204000000008010b00000000c910600000524c421300000000c4105000000000001f001853210030200000000c01070000000100113000005140a201000005110d20000000000c91060018c5448530100000000c4105000005010920000000325002040000032500204000000000001a00000524c421300000544c820b
| 5,9=>0x14521500302
| 6,0=>0x524c420100000000c910600000000000020018d2110030200000000c810b00000000c5102000000010010300188434c93000000043440209000000000000200180534853020000000081109000000004110900000001001030000002806201000000000000a000000000a1000000000100104000000000a100000c932100302000000280620100000531092000000050006201000000000000a000000000a103000000010010600000000c9104000000000001a000000000000100000535082000000000100105000000000001a
| 6,1=>0x100105000000000001200000514c820000000404842090000042441209000000000000600000511092000000000000001000000000000000000511092000000000100102000000000000f000000000a10b000000380a20100000000c0117000000000001a00000000c510d000000010010500000000c5101001893110030200000048852090000000081109000000000001200000000000130000000100104000000280220900000214412090000000000005000000480a20000000524c4201000000000e1060000000000001
| 6,2=>0x1100000000c91040018d2110030200000500c520100000000c91040018432485302000005210d2000000000000000000000000000b000005010d200000000010810000000500c920100000540c9200000000001210300000500c9201000005350820b000000008010b000000000e10600000000c510400000400802060000000000014000000000000000000000c0117000005000e2000000053105201000004000a202000000000001700000504c820000000000c1109001953110030200000000000050000000006106
| 6,3=>0x100113000000010810b0000052402200000000000001400000028022000000000109100000c9414c830d000000001210b00000544842010000000041109000000010910b000005010920b000000000a104000005350820b00000000061010000054484201000000000e10000000500c920000000000000140000000000001000005350820b000000000000b00000000000080000000000011000c531100302000000000a100000004244020900000511092000000000100104000000000000600000500c52010019521100302
| 6,4=>0x400802030000000085104000000008010b0000000100102000000480620100000000c910b0000000000003000000000e109000000010910b00000000c9104000000000001a000000000000400000000000020000000006104000000000001a000000000e104000000480e200000000000000400000524c4202000003148520200000000000020000053085201000000000a10600000424c420d00000000021090000021484201000000010010400000325002040000000000014000004148020900000001001030000000000014
| 6,5=>0xa000000000a104000000000000600000000000170019531100302000000484120900000000c01170000000000008000000010010500149314c430100000000c4105000000000210300000001001050000002806202000005000620100151324c830000000000c910b00000000c9104000000000001a000000010010500000028022000000000000007000005110920b0000052500204000000010010300000000c41060000000000012000000000000a0000000100102000005010920b00000324c8201000000380a201
| 6,6=>0x500c920100000000121000000000100105000005350820b00000000c9104000000000000000000001001050000051500202000000010810b0000031485202000004148020900000324c820200000520c12000000000100106001952150030200000544c420100000544c420100000214842010000053480200000c93210030200000000000010000000000008000000008010b000005448420100000000000040000000100102000000000000800000001001040000000000011000000000e10400000000000130018d21100302
| 6,7=>0x170000003806201000005448420100000524c420100000524c4202000000000a103000000000000200000000121060000021484204001853004030100000000000120000042485201000005140e2020000000000017000005050c200000000000000f000000000001900000000c910b000000000a109000005448420100000000c110000000000c910400000214842090000000000013000000000000b000000000e10400000414802090000000081100000000008010000000524c4202000005110d2000000053508200
| 6,8=>0x32480204000000010910100000001001040018941084300000005110d2000018941084300000000000000100000540c9200000000000000500000544c420100189311003020000000100105000005110920000000000c510d00000514c820100000000c510400184324853020000004841209000005110920b00000000c910200000524c42020000000000013000000000000a00000000c8100000000001210b000004000a202000000010010400109314c430d00000544c820100000524c4201000000000000600000000c5102
| 6,9=>0x500c52010000000000001001853004030100000534842010000021441209000005348420100000000c9104000000000000a0000000100104000000000000a00000000c9108000005350820b000000000000c000005110d20b00000524c4201000005350820b000000000e10b000005100a20000000500c92010000000000008000000000a104000000008010b00000000000010000000100104000004148520100000000c510100000000c4105000005100a201000000000001400000000c910400000000c9108000000480a202
| 6,10=>0x5110d2010000000000000000000000000000000000000080014d214843020000000100106000004148020900000000c5109000000000000a00000544c420100000000c910400000000c910400000000c91040000000000013000000000000500000000c1100000000000001700000400802030000000000004000000000001a00000544842010000000100106000005040a200000000000000a00000000841060000000012104000000010d10b000005250c20000000544c4201000000008010600000000121030000053481200
| 6,11=>0x48c120900000000c010700000314c420100189311003020000000041109000000010010600000500c9201000005308120000000000c8101000000000000400000324c820100000534842020000000000004000000004110900000001001040000000000002000000000001700000000c010300000000000060000053485202000000000001200000215002020000000000004000004350c20000000000c41050000000000006000000008410600000000000040000000012104000005348520200000000c4105000005300a201
| 6,12=>0x1001030000000002104000005110920b000000380220000000000c410300000544c4201000000484120900000525002040000000000011000005250420000000000c1100000000380620200180314c430100000000c91040000000000007000005110d20b000005350820b0000000000000000000000000a000000280620000000000000050000000000012000000000000b00000000c910400000000c9104000000000000c000000000000b00000000c011700000314c420100000000000040000053485202
| 6,13=>0x610300000500c9201000004348420900000000c910b00000000c11000000000000017000000008510100000000000120000000000018000000000210400000000000080000032481200000005140a201000000000000800000534852010014d21484302000000000000500000000c91040000000000000000854048430900000000c5109000000000000e000000000000000000000c810b000000000000500000314c420200000028062090000053508200000000000a10300000001001050000000100106000000000000f
| 6,14=>0x58852010000050109200000c9321003020000000000011000005210d20000000038022090000005885201000003248520200000059052010000005909201000000008510900000001001050000051109200000000000001a0000000000008000005140a20200000048062010000053508200000000008010b0000042441209000004350c20b000000010010600000524c420200000000c9104000000008110000000524c02000000000100105000004000a2020000000000006000000000001200000000c510200000000c8103
| 6,15=>0x4148020900000544c82000000000000001000000000000a0000000100106000000000000a0000000000012001853210030200000000c9101000000000e103000000000a1040000043441209000000000a10200000000411090000000000012000000010010400000000c910400000000c9100000000000e100000000000000000000540852000000021484209000005000620100000000000040000000084106000000000001a000000000610200000000c910400151324c8300000000010c1000000020480200
| 6,16=>0x40080204000000010010400000214842010000000000005000005110d20b00180314c4301000000008010b0018432485302000000010c10b00000000000170018405880300000005140e200000004148020900000000c0117000000000000b00184324853020000054484201000005140a201000003248120000000000c0117000000000001a000005348420100000000c41030000000100104000000010010600000324c8200000000000000a0000000000012000000000000a0000000084109000000480e202000000010810b
| 6,17=>0x105204803090000000000005000000000e1000000042508200000000000000a000000588520100000000c0107000000000000c000000000000a00000000c910b000000004110900000000c91040000052412201000000000a1030000002806202000000000000000000028062010018941084300000000000a10300000000c9104000000000e104000000000000300185400403020018432485301000000000000b000005110d20b00000514c820200000000c910400000000c810300000535082000000000100103000005350820b
| 6,18=>0x511092000000000100105000005110920b000005140a201000000000610900000000c9102000000000a1030000042440209000000001210b00000000c910d000c9514c83020000000000008000000000a10b000000008510900000314c4201000005350820b000000000000800000000000050000000100103000000000001400000524c42010000000085101000003250020400000001001060000000000000000005440620100000048c520900000000c810b0000050508200000000000000a000000000e104
| 6,19=>0x53484202000000000000e0000041480209000005110d20b000000000000a00000544c820b000000000000800000000841060000005900202000005348420200000324c82000000000081109000000000000a00000434402090000000000008000000008010a000000000a10400000000000140000000081109000004350c20b0000000100104000005250020400000000c01070000040006202000000000000e00000000c4105000000000000b000005350820000000000c9100000000000001a00000434402090000000000010
| 6,20=>0xc51020000000000000000000000e10b00000000c1100000000000000100000000c910400000000c9104000000000000b000000000000f000000010010200000524c420100000000c9104000000010810b0000000000002001952110030200000000c410f000005110d20b00000000000120000000109100000000584020200000000000000000021484202000004000a20200000000000040000004841209000005308520000000514c82010000000100104000000010810b000000000001a000002148420900000000c0107
| 6,21=>0x10000000000000a0000032500204000005240e20000151324c83000000000100104000000000000500000434802090000000000001000000000000f000005250c200000000000001a000005350820b00000000c5101000000000e106000000010010500000000c911f00000324c520200000000c910400149215003020000005884201000000010810b0000000085109000004348020900000000851010000004806201000004000e20200000000c810b0000000100105001843248530100185400403020000000000013
| 6,22=>0x5350820b00000544c92000000043505201000005110920b000005448420100000000c1109000000000000800000000c91060000000012103000005350820000000000c011700000414802090000040080204000000000000b000000008510900000000c910b00000000c91040014951500302000005250c200000000008410600000000121000000000100105000000000a10600000000851040000000000006000004350c20b000000000001200000000c9104000000000000e000000000000000000434402090000000100106
| 6,23=>0x324c8202000000000000b00000544c820b000005350820b0000000084106000000000000e0000021484202000000010810b000005350820b000000000a10200000314c4202000000000000a00000000000000000000100104000000008410600151324c8300000000280620200000000c51020000000000008000004350c20b000000000000e00000000000140000040040202000000000000a00000434802090000054484201000000000001200000535082000000000000004000000008010a000000001210300000524c4202
| 6,24=>0xc9100000000000a1040001a4000630200000000c9104000000000e104000004148020900000434802090000000012100000005240620100000424402090000000002109000000000610100000524c420100000000121030000000012104000000380a20000000001001050000000100104000000000000a000005110920000000000000060000000100113000000000000e000000000001a00000500c920600000000c91040000000000011000000000001100000324c8201000000010010500000000811000000000000004
| 6,25=>0x10010400000500c9201000004348020900000000000000000000084106000000000e106001802150030200000540c920000000544c42010018540040302000000000a104000005110920b00184058803000018405880300000000000a10900180544c9300000000010810300151324c8300000000000000b0000000000000000004244020900000000c910200000104402090000000081109000004350c20b0000000000000001953110030200000324c820100180325003020001a51500302000005110920000000000c9106
| 6,26=>0xc9514c8301000000000000b00000544842010000020480209001443248530d00000434c9200000000010d1000000000000000000000000000b00000400c02030000000000012000000000000a00000544c820b00000000c910400000500062010000000100105000000008410900000000851010018931100302000000480220000000000c9100000005110920000000000c0107000000010010600000000000120000000002103000000000000300000000c910400000324c52020019532100302000005350820b0000000002103
| 6,27=>0x801000000000085101000000010010400000000021030000000002104000005348020400000000000040000005884200000000480e2010000000000008000000000000000000000c910400000001001050000000084106000000000000000000544c820b00000000811000000040080203000005350820000000514c8201000000008010b000000008010b0014c324853020000000000005000000008410600000000811090000000000000000003250020400000000c9101000004000e202000005110920b00000000c1109
| 6,28=>0x1905348530200000424c920000000000c910b00000000c0107000000000000b00000000c010700000544c820b0000000084106000004048420900000524c4201000000000a10b000000008010b000003248520200000324852010000000100102000005250020200000544c820b00000000c910600000000000130010d5250c300000000000000a00000000c9104000000000a1030000000000008000000000e10000000001001040000000000006000000000610400000524c42010000053508200000000010d1000000000100104
| 6,29=>0x61020000053508200000000000e10600000524c42010000021484201000000000000000000000c91040000000105101000000008410600000000c9104000005110d20000000000c9104000004008020600000000c010700000058c92000000021484201000000000000f00000500c52010000041480209000000010010500000544c420100000514c8201000000008110000184324853010000053484201000000010010200000000000030000000100106001854004030200000000121030000053484202000000000000c
| 6,30=>0x6000000000001a000000000a10100000535042000000000100106000000010110000000000c91040000021500202000005110920000000000c9104000003210020200000000c010700000001001040000000000017000005110d20b00000400802060000000000005000000000000f000000010010400000000c9108000000000001a00000000c9104000000010010600189311003020000000000020000000484120900000000c41130000000000013000000000001a0000000000012000000000000b0000002806201
| 6,31=>0x5110d20b00000000c4105000004350c20b0000000000017000000000000e000004148520100188434c93000000000002103000004008020300000001001030000040080204000c9514c830200000000411090000053485202000000000000100000000c4105000000010010400000048812090000000100104000000000000400189410843000018540040302000004350520100000001001030014d42508300000000010010400000400c020300149314c430100000000c9104000000001210600000214842010000053006201
| 6,32=>0x32485202000000000000600000000c4106000005040e2000000040040202000003248520100000424402090000000100104000000000000a000000000e10b0000002806201000000000a10b000000000001a0000000000005000000010010300000000c910b0000000000012000000010010300000000c81030014d425083000000000000006000000380a200000000000000a000000000001a000000000001200000048412090000041480209000000000000b000000000e103000000010010500000000000080018931100302
| 6,33=>0x10010500000000c9104000000000000a000000008010b000000000001700000000c9102000004004020200000540812000000000002106000005150c2010000000081109000000000a101000000000e10b0000050508200000000001210600000001001030000000000002000004350c20b000000480e2000000000000008000000480e200000000000001100000000000060018031500302000000000000100000324c8200000000480a2010000000105101000000000a103000000000000400000214842010000000000013
| 6,34=>0xe000003148520200000001001030000000000002000000010c100000c921500302000005350820b00000000c41050000000006101000000000000c0000000000012000005250c200000000000e104000000000a100000000000000b00000000c910400000000000040018931100302000000000210b00000000c9104000000000a1060000000000006000005250c20000000500c9201000000000610300000000000040000000000005000000380a201000000000001200000524c020000000000000020000000006103
| 6,35=>0x85104000000010010600000544842010014021441309000000000001a000005350820b000005110d20b000000000001e00000000000000000000000008000000000001400000000c411300000500c52010000000000014000000000a10b00000000000050000002806202000000010c10600149314c43020000000006103000000000e10900000524c420000000000c0107000000000610400000000000120000050006201000005140a20000000000000020000000100105000000000000a00000500c92010000000100103
| 6,36=>0x100104000000000e10000000058c12000000053085201000000008410600000000c0107000000010010300000000000070000005885201000000000000500000000c810b00180315003020014940040302000000010010400000000c4103000004004020200000038062010010d5250c300000000000000000000000c91040000000000001000005110d200000005140a20200000000c41050000000000004000000000001a000000480e20000000000c4103000000000e10100000324c8201000000380a2010018432485301
| 6,37=>0x610900000000c91040000003802200000000480a200000000010010400000000811000000000100104000005110920b00000000c5104000000000e1010000000000008000000000000a00000000c4103000000000000800000540852000000000000001000000000000600000324c120000000000c4113000000380220000000534852020018021500302000000000000200000504c8200000000000a103000000488520d000000010c10600000324c82010000000012104000005100a201000003250020400000000c910b
| 6,38=>0x2100000003248520200000000000060000000000008000004350420000000544c420100000000c910400000000c011700000500c920100000000c1109000000000000b000004350c2000000052500200001854004030200000524c4201000000000610100000000c0117000000000001200000524c420100000000000050000000100104000005440e200000005250c200000005250c20000000000061090001a215003020000000000010000000008010b00189311003020000000000005000005110d2000000040080206
| 6,39=>0x50508200000000000a10600000514c8201000000000001a000004350c200000005010d20b0000000006101000000000000a00000000c910400000544c520100000000c5104000000010810b0000000085109000000001210b000000380620100000524c42010014d21484302000000000000400000000000130000000000005000000000000a000000000000b000000000001400000510c92000014c324853010000000000001000000000a103000000000a1040000000100106000000480a20000000424852010000000100104
| 6,40=>0x19053485301000000001210100000000000080000000100106000000010010500000000c01070014d425083000014d42508300000000180220900195211003020000000000012000000000000b0000000000000000000000000a00000324c820100188434c930000000500c920b000000001210b0000000000007000000000001200000000c91060000032500204000000000000e00000000000060000000100106000000000210400000500c5201000000008010300000524c420200000500c5201000000480e2010000000006103
| 6,41=>0x100000052101200000005140a202000c9321003020000000006106001000380a302000005050c20000000000c5101000000000000b00000000c010700149314c430100000038062010000000000012000005010d20b00000324c8200000000010010400149314c43010000000000004000000000e10400000400802030000041480209001840588030000000058c92000000000000005000000380620900000000c810b00000525002040000040080206000005348420100000544c4201000005210d2010000053508200
| 6,42=>0x425082000000050508200000000000e10400000000c41040000052500204000000000e104000005000620100000314c42010014d21484302000005240620100000000c011700000048c1209000000000000100000544c820b00180215003020014d21484302000000000000a00000001001020000005881200000000000000000000524c420100000000c910400000500c920b000000000e103000000000a10300000500c520100180325003020000000000012000005150020200000000c0103000005348420100000524c4201
| 6,43=>0x8010b000000000000a0000000000012000005110920b00000500c5201000004344020900000000c1109000001044020900000500c92010000000100105000000000000100000324c820000000324c8206000005050c20000000000c9104000000008010b00184424c930000000038062020000004885209000000000000c0000000000000000000000001a001953110030200000544c82000014d2148430100000000c9104000000008010b00000000c910b0000000085109000000000000c000c9514c83010000000100104
| 6,44=>0x5110d20000000324c820000000000c9104000000010010400000414802090000000100103000000010010400000000c910400000524c4201000000010010400000500c520100000544c8200000c9514c830200000000c9104000000000001a000000008010b00000048022000000051500202000000010010400000000c11090000040080206000000380a202000000000a10b0000053508200000000380a20d00000000121000000053508200000000000000600000000851010000000000000000000010010300000000c5109
| 6,45=>0xc410300000000c910400000504c82000000051109200001952110030200000404842090000000000001000000000001400000531092010000000000012000002148420100000324c520200000000000140000000000011000000000000100000324c820b000000000000a000000000000400000000c510200000524c420100000000c910b0000000012106000000008010b00000000851090000053484201000005348420100000000000120018405880300000000000a10100000000c91040000000100105000005110d200
| 6,46=>0x5448520100000000c9104000005110920b000000000000b00000000c9108000000000e100000004250820000000000c910b000000008010b0000000081109000000000e100000000000a100000005350820000185500c9301000000000001300000500c52010000000000000000000010c10b0000000109100000000000000b00000325002040000053484200000000010c1000000000080100001803250030200000500c92010010d5250c3000000005884201000000008410600000500c9201000000588520100000504c8200
| 6,47=>0x1300000001001040018405880300000852110030200000314c4201001952110030200000001001060000002806209000004350c2000000000100105000000480e20000000000000010000000000008000005050c200000005348420200000544842010000005884202001893008030100000424c920400000000c5102000000000000f000000000000a00000324812000018d21100302000000000000200180215003020000000000017000000008410900000000c8106000000000001300000434802090018530040301
| 6,48=>0x5050820000000000000000000000000006001953110030200000000c9101000c932100302000000000210600000000061040000040484209000000010010200000325002040018d410c4300000000380a209000005110d20b00000000c9104000000008510900000000c9106000000000000400000504c82000000000000008000005350820b000000008010b000005350820b000000280220900184425083000000000000011000002148420100000000021090000052500204000000000000600000028062020000053484202
| 6,49=>0x544c42010000000084106000005110920b000000000000b000005250020400000314c42040000003802200000000008510100000000c510200000514c0201000000000a10100000000c910400000000c4113000000008110900000048c5209000000380a200000000000000a00149314c430200180314c430100000214842010000005885201000000000e1000000043480209000000000a10400000324852020000000041109000000010c10b0014d42508300000000000001a000005050820000000324c12090000053402200
| 6,50=>0x1700000000000110000000002100000005140a2010000000100102000000480a20100000000c510200000000c510d00000000000170018442508300000004350c20b00000524c42010000043440209000005010d20b000000010010400000000c810300000000c41050000000000006000000000a10000000000000140019531100302000000000e10300000000c910400000001001050000000006109000000000000a00000000000170000000000000000005440a201000005240e2000000000000013000000000001c
| 6,51=>0x5010920b0000000100103000005110d2000000000100106000000000000c0000000100104000005110d20b0000042505201000005348520200180314c430100180215003020000000000001000c9514c83010019532100302000000008010b00000000000050000005885202000000000000a0000000000013000005250c200000000000000600000000c910200000325002040000000100104000000000a10400000324c820d00150434c9300001853004030100180325003020000000085109000000008410600188434c9300
| 6,52=>0x500c920b0010d2148430d0000000000007000005141220100000000c4103000005440a200000005308520100000038022000000000002106000000010910b000004000a202000000010010400000324c820000000514c820200000000c0107000005350820b000000380220000000000000010000021484202000000010c106000000000a104000000000a100000000008010b000000000e101000005010d20b0000040080203000005000620100000544c820000000544c8200000000000000000149314c43020000000000001
| 6,53=>0x4350c20000000000c910b0000000100103000000380a2010000000012100000000000210900184425083000000000000006000004350c20b0000000012100000000000000c00000414c820d0000000000011000000000e1090000000100113000000000001700000001001040018d2110030200149314c4302000000000e1030000041480209000000000a1040000000081109000000001210600000000c91040000000100105000004244120900000534842010000053508200000000000000400000000021090010d5250c300
| 6,54=>0x4000620200000000c910b00000000c9106000000000000700000520c520200000400802030000000000001000000000001a000000488120900180315003020019521100302000000010010400000001001050000000000006000005110920b0000042508200001843248530200000324c820400180325003020000000000012000000000e106000005010920b00000324c8202000000000a103000000000000b00000001001050008521100302000000280220000000000c9101000002148420900000001001040000041480209
| 6,55=>0x500c920100000000851010000000100104000000000000500000544c820b00000520c52010000052504201000000480620100000000c9104000000000001a00000001001050000000100104000000000e1040000005900202000005350820b0018021500302000000000e104000003110020300000000c510000000000c410500000000000030000000012104000000008010a0001a525003020018021500302000000000000400000000000050010d5250c300000000010d10b000004348020900000000c910100000000c9104
| 6,56=>0x1001020000000012100000000000a104000004348420d00000000c4105000003248520400000000000040000000085101000005350820b00000000c510100000001001030000021484201000000000001300000324c82010000000100104000000008010300000000000080000000006104000004350c20b0000000000004000005350820000000204412090014d214843010000000000004000c93210030200000511092010000000000005000000000000b0000000080103000005350820b000c53110030200000000c8103
| 6,57=>0x4350c2000000000000001001953110030200000000061060000000000001000000000a10900000414802090000000000008000000000001a000000008010b000005340a200000000000001a000005110920b000000000000a000000000210b00000000000060000004841209000000000000000000048022000010d5250c30000000000c81030000000100106000002148420d0000000006104000004350c20b0000000000000000005348520100000000c1109000000000e101000000000e1060000000002106000005340a200
| 6,58=>0x5000000008010000000524c4202000000380a20100000000c9100000000000e10b000005110920b0000000000017000004148020900000000c9104000000000e1000018d2110030200000000000050000040040202000005350020000000001001060014d42508300000000000000500000001001040019532100302000005350820b00000000c91040000040040202000000010010600000544c420100000524c42010000000100106000000000000b00000524c4202000000010910b00000000801030000053508200
| 6,59=>0x500c920b000000000000b00000544c820b0000053508200001803150030200000535082000000000006102000000000001a00000000c91040000000000005000000000000e00000414852010000000000005000000000001900000000c91040000052006201000005110d200000005110d200000004108420000000038062000000000000001000000000000a000000010d100000000000000100000540c920b00000314c420d0000000002104000000010010500000544c420100000524c420100000514c82020000000000002
| 6,60=>0x480220000000324c82060000000100106000000000000200188434c9300000000008510000000544c820b000002148420400000000c11000000005840202000000000000f0000000100104000000010110000000104402090000000000001000005350820400000324c820b0000000000005000000000000200000324c8200001844250830000184425083000014d4250830000189410843000000000100105000000010c10b0000000012104000004244020900000544c82000000000002103000004350c2000000000000005
| 6,61=>0x105101001953210430000000000000030000000000001000000001210600000001001030000000000013000000010d100000000000001c00180314c430100000000000120000000100104000000280620100000001001040000051508201000004244120900000000c41060018532100302000000008510400000000c910000000400802030000000000012000000000000600000514c820200000000000120000000000005000005348520200000311002030000032485201000005110920b000000000001300188434c9300
| 6,62=>0xa00000038062000000000006106000000000a10600000000c9104000000000000b000000000000200000001001130000000000006000000000e10b0000000000000000000000a10200000524c4201000000000000800000001001030014d4250830000000204802090000000041109000000380620900000321002020000042508200000000000000b0000000000012000000000001700000514c82010000052105201000005448420100184324853010018d21100302000000000000200000000811090000000100104
| 6,63=>0x80000002806201000005348520100000001001030000000100106000005110d20b00000535082000000000012104000000010c10000000544c8200000000001210b00000500c9201000000010c10300000000000040000000000014000000000210400000000c0103000005110d2000000000000005000005110d20b000004248520100000058c5202000000001210600000001001040000005885202000000010c10b00000524c42010000000000014000000380a2000000000000012000000380a20000000000c9104
| 6,64=>0x5348520000000500c520100000434842090018031500302000000000001a000000001210b000000010010300000510c92030010910440309000000380a2000000000000006000000010010500000544c020000000504c820000000000c810b000000000000500000000c910b000000000000a000005348520200000000121040000000100102000c531100302000000000000b000000000e1060000000000014000000000000a00000000000080000053508200000000000000a0000000101100000000000610100000324c8201
| 6,65=>0x510c920100000000000170000040080204000000000e10b000004148020900000534802000000052500202000000380a202000000000000a00000000000070000000000000000004350c200000005348420100000524c4201000000000000400000424c420d000004350c20b0000000000006000000000001400000000000120000053485202000000010010200000515082010000050006201000005100a20200000500062010000042441209000000000210600000000000040000000000003000000010010500000324c8206
| 6,66=>0x10810b000000000a10b00000000c41030010d5250c30000000400802060000053504200000000480620000000524c4202000000000210400000000000120000043441209000004000a202000000380a20000000000c41030000000006106000005010920b00000204802000000000100105000000000210600000000c0107000000010c10b00000504c820000000000c91040000000100105000000000000a00000000c910b0000041480209000000000000b0000000000006000000280620100180534853010000000000002
| 6,67=>0x5110d20b00000000c4106000000000001200000500c9201000000000a1030000054480200000005240e202000000000000700000540c920b000000000001a000000000000c000000000000500000000c01070000041485201000000010110000000000000010000000000012000005000620100000001001040000000100105001853004030100000000021090000000006101000000000000b000004350c20000000520c52000000005905201000000000000b000000000210400000524c420200000505082000000002806201
| 6,68=>0x8410600000544c420100000000061030000000000000000000480a20100000000c810b000000004110900000000c0103000000010910000000505082000000000000012000005000620100000038062010000000000001000004250820000000000c910400149314c430200000000c91020000000012103000000000000100000000000050000040080204000005348420100000000000110000032100202001803150030200000001001050000021484201000000000000c000000010010300000544c82010000000100103
| 6,69=>0x8410600000000c01070000004806201000000010510100000000000000000021484202000005110d2000000000100103000000000000800184324853020000053481200000005350820b000000380a20900000000c410300000000c910400000524c4202000000008510900000000c0107000005000620100000424412090000000100104000000000000700000000c910b00000000c910400151324c8300000005350820b0000004841209000000488520d00000544c8200000000000001a00000048022000000000105101
| 6,70=>0x380620100000000c910400000000061010000031485202000005010d20b000000000001700000000c410600000000c9104000000000e1000000000100104000000010010300000544c820000000544c820b00000504c8200000005110d20b00000214842010000000100106000000010010400000000c91040000000100104000000000a10b00000524062020000000000011000000480a20000000500c9201000005000a200000000480a2000000000000005000000000000b0014d42508300000005110d2000000000000014
| 6,71=>0xa000000008110900000510c92020000000012104000000010810b00000524c4202000000480a2000000000085109000000000210300000000c510100000000c010700000500c920b00000000000120000000040102000000008010a000000000000800000000c810b0000000000012000005110920b000000000000400000000811000000032500204000000000e100000000000610900000324c8201000005110920b000000000000000000000c9104000004008020300000000c810300000524c42010000000006101
| 6,72=>0x19000000000000e001893110030200000424402090001a4000a302000000000000400000544c8200000000000001a000005350820b00000000000050000000000000000000008410600000000411090000000100106000000000000a000000010010400000000c910600000000851090000000100104000004350c2000000000006104000000380a20200000524c42010000000000003000005308520100000000c11090010002806302000000000000600000524c4201000000008110900000000021000000050006201
| 6,73=>0x4000e202000005448520100000000061060000051109200000000000000800000000c810b000000000000c000000010010600000000c510200000000c91020000000000008000000000a104000005348520100000505082000000000000011000000000000000000524c42010000003806201000000010010600000511092010000042505201000000480a201000c9514c830200000000c01070000000041109000000000000b00149314c43020000000000000000000010010500000000c9106000000000001a0000000100106
| 6,74=>0x280620200000500c920100000000c1109000000280620d0000005884201000005350820000000001001040000000100103000000280220000000000c911f00000058852020000053485201000005010d20b000000000000b0000000100103000000008510400000000c9104000000010810b000000000000b00000000000050000032481200000005350820b001952110030200145215003020000000000001000000001210600000500c520100000000000130000000100106000000010010500000000811000000000000005
| 6,75=>0x8110900000000c9104000000010d1000000054484201000005210d20b000002048020000000058c920200000000c9106000000010010600000000c910400000000000140000000085109000c932100302000000008010300000000c910400000000c910400000000c9104000000000000200000500c520100000500c920b0000000006106000000000001200000000c910400000500c5201000005310120000000500c52010000002802200000004350c20b0000000000008000000000000500000000021040000000000008
| 6,76=>0x324c820000000424402090000000000012000000010810b00000000841060000051109200000000000001400000000c91000000000080103000005110d2000000000000017000000008110900000000c810b00000000c0107000000010010300000000c81030000000100104000000000000e00000535082000000000006104000005350820000000000c51020000032500204000000000000e0018d410c4300000005110920b00000000c910d000000000001200000000c0107000000000001f00000000c4105000000000a104
| 6,77=>0x40080206000002150020200000511092000000001802209000000380a200000000000000000000500c520100000000c010300149314c43020000000000014000000000000b00000544c8200000000000a1060000040080206001954004030200000000000040000000000008000c9514c8301000004348020900000000c910b00000000021060000000000004000004008020300000324c820100000524c4201001953110030200000524c420100000000000020014d51500302000000000000b000c9514c83020000021441209
| 6,78=>0x500c52010014d21484301000000000a101000000000000100000544c42010000000000011000000000000a0019521100302001893110030200000000c1109000000000000200184544c93000000000000008000000000000700000000c1109000005110d200000000000a103000000000a102000000000000c0000000000002000005110d20b00000000c9104000000000000f000005348420200000534812000000004806200001844250830000000544c820b00000000c410500000324c820000000000000050000000000005
| 6,79=>0xc1109000000480e2000000000100104000005350820000151324c83000000000000006000000010010600000000c910b0000021481209000002148420100000544c820b00000424852010000032500204000000000a10400000324c1200000000000e106001000380630200000000000120000000084106000000010010600000524c4201000000000a10400000524c42020000003802209000000380a20200000000121000000051109200000000000a106000005350820b00000504c820000000520c5201000c9514c8302
| 6,80=>0xa100000005000620100000000c91060000000100103000005250c200000000000610300000000c91040018d21100302000005110d20b00000000c810b00000000c41030000043440209000000480e20100000000000000000000080100000000588420200000000c91010019521100302000000000000b00000000000010000021484202000000000000000188434c9300000000000001a00000540c1200000005100e200000000000000800000544c820b00000544842010000000000003000000000e10b0001a4000e302
| 6,81=>0x13000000010c10b00000000c9104000001044020900184434c93000000041480209000000000000400149314c430100000000c9104000000000000b000000000001700000000c910b000002148420900000000c010700000000c9106000c9321003020000005885201000000000001300149314c4302000000000000b001953110030200000000c9104000000010010500000000c0106000000000000a00000001001030000000100103000005250c2000000000000002000000001210000000525002040000000000006
| 6,82=>0x1952110030200000540c520000000000c91040000000006101001953110030200000000c510d0000000100106001854004030200000000c51020000021484202000000000000200000000000080000032500204000000000000100000410c4200000005348420200000001001050000000000012001803250030200000524c4201000000000000500000001001040000000085104000000588020000000525002040000003806202000005348420100000000c91000014d2148430100000000c5102000000380620d0000040080204
| 6,83=>0x6109000000000000a000005110d20b00000510c9201000005010920b00000000c0107000004350c20b000000000001400000001001050014d21484302000000008110900000000c1109000000001210100000000811090018941084300000000000e100000000000000f000000000a10b000004348020900000000411090000000000007
| 7,0=>0x210900000000061000000000006106000000000e109000000000a109000000000001a000000000000400000000c9106000000000e10600000000c8103000000008010b0000000012104000000000a10000000000c4102000000000a101000005250c200000000000a10400000000000030000000000014000000000e10600000000c91000000000000006000000000000600000000c910b00000000000090000005840201000000008510100000000c110000000000c510d000002110020200000000000020000051480202
| 7,1=>0x61010000000002101000000000000b0000000006101000000001210b0000004806201000000000000a000000000a103000000010910b000000000a1090000000000017000000000e10600000048022000000000085109000000010910b00000000000080000000000004000000000a101000000000000e0000000085101000000000a104000000000000100000434c920000000000000060000000000007000000000a100000000000000200000001001020000000000006000000000a109000000000a100000000000a102
| 7,2=>0x4010200000000061010000000100104000000000e100000000000e1060000000000006000000001210b00000000c51020000043504200000000000610100000000061020000042508200000000000a103000000000001300000425082000000000100104000000000610100000000c01020000000000004000000000000b00000300802010000000000001000000000a10b00000000c9101000000000000400000000c9102000000000000b000000000000100000000000030000000084104000000000000e000000000a102
| 7,3=>0x324c820000000000c910400000000c910000000000c810b00000000000130000000100103000000004010900000000801000000000000003000000000610200000000c9104000000008010b0000000000004000000000a1030000000000009000000000e10100000000061020000005884200000000000a100000000008010000000000c910400000058842000000000000000000000000610d00000000c910b000000010c104000000480e20100000000c5101000000000e10000000000000060000000100106000000000000b
| 7,4=>0x30000000000000000000000a10100000314c4201000000010010600000000c5102000000000a100000000000000b000000000210b00000000c81010000000000012000000010c10300000000c9100000000000000000000000121010000000000003000000000e10600000000000060000000000017000000000000b0000000085101000000000000b00000000121020000000002106000000000000400000000000010000000006101000000010d10000000000000040000000085102000000000000b000000010d100
| 7,5=>0x12100000000000a10100000434c920000000510c92020000000000003000000000a1020000000012100000000000000b0000000000005000000000a102000000000001200000000851020000000012100000000000e1040000000000004000000000000400000001081030000000000005000000000210900000000121000000000012106000000008510100000000c510d000005250020200000314c420100000000c910200000000c81000000000006101000000008510100000000c910000000001091000000000100106
| 7,6=>0xa10300000544c82000000000085101000000000a102000000000a100000000010d10b00000000000170000000000006000000000e102000005100a200000000000a10d000005150c2020000000000012000000000a106000000000210900000000000080000000000006000000008410600000000000110000000000003000000010010600000048022020000000104100000000000000500000000021000000000002100000000000000b00000500c5202000000001210000000000c91010000000000003000000000a101
| 7,7=>0x140000052440201000000000a1010000000085101000000000e1020000000000000000000000a1090000000000012000000000a100000000000001f000000000a10b000000008410600000001081000000000006101000000000a102000000000610100000000c910d000004000e20200000000c910100000000c410100000000c4103000004000a202000000000000800000000c011700000000000040000000012100000000000001100000000c910600000544c8200000000280220900000400062020000000006101
| 7,8=>0x50000021100202000000000a101000000010d100000000010810000000000000080000000085109000000008010000000000c0107000000000e101000000000001a0000000006101000000000e101000004000620900000000000060000005884200000000001210b00000000000050000000000003000000010910000000000121060000005900202000000000e100000000000000b00000000000030000000000004000000008410600000000061030000000002104000000000610200000324c8200000000000a104
| 7,9=>0x80000000000013000000000a10000000001081010000000041109000000000a106000000010510100000515002020000000080103000000000e1000000000000006000000000001b00000000000080000000012103000005150c2010000000000005000000000001d000000000e1000000000080106000005348420100000314852020000000012101000004000e20200000058c920000000000061020000004802200000000000001a0000000000012000000000a101000000010010200000000851010000000104101
| 7,10=>0x5000000000e1000000000002109000000000a10200000000c9104000000000e10400000000061010000000000005000000000e1010000000000003000000008510d0000000084101000000008510d0000000000004000000000001300000000000010000000000008000000008410100000000851090000000012104000000280620100000000c91020000000084106000000000a103000000001210b00000000411090000000000007000005240620100000000801000000000100102000000000610100000514c8202
| 7,11=>0x61020000042508200000000000a103000000000e106000000000000a000000000210200000000c9100000004000a202000000000a1000000000100103000000008510900000514c02020000000000003000000000a100000005150c201000000000610900000000c5102000000000a10b000000000610100000000c1109000000010010600000000c9102000000000e10b000000000000600000000411090000000006101000000008110900000534842000000000000004000000000610100000534842000000000000011
| 7,12=>0xc510100000324c8200000000000e1060000000000004000000000e1020000000000004000000000a1030000000000005000005350420000000000c910d000000010010300000000c9102000000000000000000000000000000000000011000000000a101000000000000400000000c910b00000000061090000000108100000000010410b0000051109200000000010c1060000000000006000000000000300000000c510d0000000006102000000000000700000425082000000000041109000000000e1000000000000003
| 7,13=>0x851020000000000006000000008510100000058c920000000000c9100000000000610b000000000000700000000c5102000000001210b0000000100104000000000e104000000000e104000000001210b000000001210b000000000000400000524402010000000100100000000008010900000000c910100000000c410100000000000000000050006201000000010d10b000000000a10200000000c910100000000c9106000000000a106000000008010000000000c91040000000002106000005340a2000000000002109
| 7,14=>0x28022010000040006202000004000e202000000000a10100000000c4103000000000000400000000c91040000000084101000000000a1030000053500202000000000e109000000000a1000000000002101000000008410200000314c4201000000000e10000000048022000000052500202000000000e103000000480a2010000000006101000000000000400000000061010000000006109000000280220000000000c410600000000c4103000000000e10000000000c9100000000000a10100000314c42010000000000017
| 7,15=>0xc41030000000000000000000000a1010000000000010000005250420200000000c9104000000000a104000000000e10d000000000610d00000001091010000000002109000000010d10b0000000000005000000000000b00000324c8202000000000000500000000c01030000000000013000000000000000000000c81060000000000001000000000a1010000000000001000000010010200000000851010000000012100000000000a102000000000000200000500c9201000000010c10b0000030040201
| 7,16=>0xa106000000000000b000000000610100000000c41030000000100104000000000e102000005000a2000000000000002000000000000500000000000050000043504200000000000000600000000c9100000000480e202000000000e10b000000000000400000000000060000000080100000000010c10b0000000000011000000010d100000000000000300000000c910000000000c9106000000000a10b00000000c4103000000004110900000001091010000000000004000000000e102000000008010b0000000002106
| 7,17=>0x210000000510c92020000000000006000000000210400000000000090000000006101000000000a10b000000010010400000000c510100000000801000000053504200000000001210100000000c1109000000000610200000434c920000000000c9100000000000e10200000000000060000000000005000000000a100000000000000d0000000006103000000000a1030000051109200000000000e109000000000000600000000841040000000000002000000000a100000000000000400000000841060000053500200
| 7,18=>0x4000a20200000000000070000000000006000000000000b000000000a1000000000000006000000010d10b0000000000002000000000001f000000000e10100000000c910b000000010010300000001091010000000000006000000000000600000000c910b0000000104101000000000e100000004108420000000038062000000000085102000000000610200000000c910b0000000085101000000000000a0000000085109000000010010600000500c52020000000085102000000008410300000000000030000000012103
| 7,19=>0xc910b000000010d100000000000001d00000000c4104000000010010b00000000c910200000000c1104000000000a1020000000080100000000480e20000000000c4101000000008510200000000000120000000002109000000000000600000000061020000005884200000000000a10b0000000000000000000000001200000000411090000003802200000000000a109000004350c20000000001051010000000000013000000000a101000000000000400000001001000000052440201000000000a1030000000000002
| 7,20=>0xe106000000000001a0000000000008000000180220100000525002020000000000003000000000a100000000008510d0000000000013000000000a100000000008010400000000000010000000012101000000010810600000000021090000000012104000000004110900000000c010700000000c910400000000c510200000534842020000021484202000000010010400000000c910100000000c9104000000000610900000000061000000000000006000000000000300000001001030000000085101000000000e106
| 7,21=>0xc11000000000000003000000000000000000000c910b000000008010b00000404c4209000000008510100000514c020100000000c9106000000000e106000000001210300000000000010000000012101000000000000600000000c910200000000801090000000081109000000008510100000000061090000000085109000000010810b000000000610200000000841040000000000012000000010810b00000524c0200000000000610d000000000000a000004148020900000000841010000000000001000000000a102
| 7,22=>0x411090000000006101000000000a106000000000a10900000000801060000000002100000000000610200000000841020000000012100000000000e10b0000000000006000000000610d000000008510200000000061090000000002109000000000610200000000000000000000000004000000000a10b000000000000500000000c9101000000001210b000005240620200000000c810100000000c9100000000000a1060000000000005000000000a10200000000c910400000001081060000000006102000000000a102
| 7,23=>0xe109000000000e100000000000000400000000000050000000000004000000000000b00000000000140000000002109000000000000100000400062020000000109100000000000000000000048062000000000000006000004350c200000000000a102000000000a10400000000c910b000000000a10400000028062010000000041109000000000e1000000000080103000005250c200000005250c20000000001001060000000084102000000000e10b000000008510d000000000001a00000000061010000000000006
| 7,24=>0x300000001001030000000012101000000000000800000058c9200000000000e1000000000000008000000000a10b0000021500202000000000000b0000000002109000000001210600000000411090000000006101000000000a1040000000012101000000000e103000000000a1090000000000006000000480e200000000001210000000000c910400000314c4202000000000a10400000000c9106000000000e10100000000c9101000005000620100000000000040000000000005000000000000b000005200e200
| 7,25=>0xc410300000000c81000000000002109000000000001300000514c820100000524c0200000000000000a00000524c020200000000c9100000000000a103000000000000a000000000000600000000c51020000000000002000000000000400000524c42000000000081109000000000e100000000008510d000000000000b0000000100103000004000e202000000000000400000000c1100000000010c10000000524c42010000000000001000000590020200000000c8101000000000e1060000000000000
| 7,26=>0x4000e202000000008010b00000000c8103000000000a100000000010c10b00000000c410100000000000040000000002109000000000e101000000380a200000000004110900000000c81020000000012104000000000000500000500c520200000000000000000000006101000000000610b0000000100106000000000000a000000280620200000510c920200000001091010000000084106000000000000b000005010d200000000008510200000000c810b0000000012100000000000a10b00000000061060000000012101
| 7,27=>0x535042000000040040202000000000001700000000000030000000000017000005348420200000000c510100000038062010000000000004000000000a10b0000000000000000000000a104000000008110900000510c9201000000000210400000000c910b000005110920000000000c5101000004000a202000000000a100000000000000a00000000c810300000000000030000000000003000000000e104000005300a200000000001210000000001001020000000000002000000000001300000525042020000000084101
| 7,28=>0x324c0201000000001210b00000000000040000000100104000000000e10000000214842020000000000004000000010910b000000000210300000000000070000000000001000000000a101000000000000300000000851020000000012100000000000a1000000000000004000000000a1010000000012100000000000210900000000851010000000041109000000000a100000000000000800000000061020000000000003000000000a10b00000000c4103000000010c1060000053508200000000010c100000000000000e
| 7,29=>0x6102000000000000e000000010c10000000000000050000000000006000000000a1030000053085201000000000000b000000008510100000000061020000050006202000000000e10400000524c02000000000002109000000000a109000000000610d00000524c42000000000012100000000010c101000000001210000000000000060000000006104000000380620000000000841030000000085101000004000e2020000000000013000000010910000000000c9101000000000000a00000001001060000000000007
| 7,30=>0xa106000000010d10000000000c81060000000002109000000010c10000000544c8200000000000a101000000010910400000000c9104000000000610200000000c9104000000480a2010000000100104000005000620100000018022010000000000006000000000610d0000000000005000000000e106000005110d20000000000c5102000000000e102000000000001c0000000000007000000001210100000000c011700000000c510d000000000a1020000000002100000000480e20200000525002020000000085109
| 7,31=>0x140000003802201000000000000a000000000610200000000c91040000040006202000000000e104000000000e101000000000e10600000000000060000000109101000000480e200000000000e104000000480a20000000514c02010000000000014000000000e10100000324c820100000000121000000000080103000000000001c0000000000004000000480e201000000010010400000000851020000000084104000000000a109000000000e1000000000000003000000000000600000000c01000000000108104
| 7,32=>0x30000000000010000000000e10b000000000e100000000000e1000000000006109000000000e1060000000080103000000000210100000000c9104000000000a10000000000c8101000000000e10100000435042000000000006101000000000a104000000000e10b00000000c910d000005348020000000000061010000000002109000000010810b000000000610d000000000a10200000314c42020000053484200000000000e1020000000080102000000000001c000005250020000000000c010b000000480a202
| 7,33=>0xe10b000000000e10b0000000000007000000010010500000000000090000000012100000000000e10d00000000061060000000000004000000000a106000000008510200000000000100000000002109000000010810000000000c910400000000000030000000000012000000008510d00000000c51020000000000004000000000000000000000000050000000006101000000000000b000000000e10000000000c51010000000085109000000000210000000000061090000000002104000000000000a000000001210b
| 7,34=>0xa1020000002806200000000000a102000000000210b000000000000e000000000000b00000000000170000000084102000000000000600000000c5101000000000e106000000000e10b000000000e1000000000000000000000001210400000314c420200000000000000000000000001000000480e200000000000a10b0000000006109000000000e10600000000c810b000002150020200000000000110000000085109000000008010900000510c9200000000000610900000000c5101000000008510d0000000000001
| 7,35=>0xc4103000000000a1000000000000007000000000000b00000000000010000000002100000000000000a0000053500202000000000e109000004350c20000000000000000000000000004000000010c10200000000000060000000000007000000008510900000000801090000000000003000000000e10400000000c91010000000000005000003248520200000000841030000000006101000000480620000000028062020000052504202000005340a2000000000000005000005110d2000000000000006000005340a200
| 7,36=>0x52500200000000000210900000524c420200000000000100000052504201000003210020200000000c510d000000000000400000000061060000000000012000000010c100000000000a10000000000000080000004802200000000000000f000000000a106000000010010600000000c51010000000108103000000008510d0000000000006000000000001700000000c0107000000000610900000524c0200000000000e100000000000a10b0000000006101000000004110900000000c91040000000085101000004000e202
| 7,37=>0x81109000000000a104000000380220200000000000050000000006102000000000000100000000851090000000000002000005240620100000000851010000000100104000000010910000000515082010000043504200000000000610900000000c5101000000000a10200000000061020000000041109000000010c10b00000001001020000000000000000000000000b0000000084104000003004020100000400062020000000012106000000000e10600000000000110000000041109000000000000400000000c5101
| 7,38=>0x21500202000000010810b0000000000001000000010c10000000000c510900000001001020000053500200000000000e101000000010d1010000000108100000000000001b000000000a1030000053500200000000000610400000000c910b0000000100104000000000001f00000000000190000000081109000005250c202000000000000500000000121000000000002109000000000000300000000c510d00000000c510100000400402020000000000007000000000a101000000008110000000510c92010000000000000
| 7,39=>0x610100000000c0100000000000000000000000c4103000000008510900000000c1100000000010810b0000000006109000000010d10100000000c81030000000012106000000010d10b000000280220200000000c510200000000411090000000000005000000000000d00000000c9100000000010910b000000010010400000000811090000000081100000000008010000000000411090000000000005000000000e10200000000c910000000000c91000000000000016000000000a101000000010c10b00000510c9200
| 7,40=>0x324c8200000000000001a00000038022090000000006101000000000a102000000000e10b000000000000500000000000010000000109100000000001210200000000c8100000005110d2000000000085102000004350c2000000000000003000000000a101000004108420000000524c42000000000000007000004108420000000001001000000003806200000000000000f000000000a10600000410842000000003806200000000000e103000000001210b0000000000002000000000210900000514c82010000000100103
| 7,41=>0xb00000000c011700000000c81030000000000004000005100a201000000000610200000000000040000005900202000000008510200000000021040000052440202000000000e1060000000012102000000000610100000000021000000000085101000000000e10000000000061020000000006101000000000e109000000010810600000000811090000052504202000000008510100000000c9101000000010810b0000000006102000004000620200000000c91040000000000006000000000a1040000003806201
| 7,42=>0x851090000000080109000000000e1020000000000003000000000a10300000000c910b0000000000003000000000000b000000000000600000000c910d0000005885202000000000000a0000052406202000000001210300000001001040000000000004000000000e10600000000c91000000000000009000000000a106000000000e106000000000e10b000000000001200000000021090000000000004000000000a10d00000300402010000002802201000000000610200000000000050000000012100000000000000b
| 7,43=>0x425082000000000000005000000000e1010000000012103000000000001a00000000000030000000000005000000010810b000000010910000000000851010000000100103000000000000a00000000c5101000000480a200000005000a200000000000000a000000000a100000000000e100000000000610000000000000060000000012101000000000001700000514c820200000000121000000000006102000000000a100000000000a100000000000a102000000008110000000314c420200000018022020000000000002
| 7,44=>0x6000000000001400000000000080000000100103000000000000900000000000010000000081100000005200e200000000000000400000324c820000000000c41050000000000000000000000a10600000001091010000000040101000000000001100000000c41020000000000006000000008410900000000021000000000000007000000010c106000000000a101000000010d10b0000000000011000000000000b000004000e2020000000000014000000000610100000000c9102000000000e104000000000a101
| 7,45=>0x811000000000000003000000000e1000000000012102000000000000600000000c91020000000000003000005350020200000000c510900000001091010000000000000000000000e101000005110d20000000000c810b00000000401090000000006101000000000000b00000000c9100000000000e10b00000000c510100000000c5102000000008510d0000040006202000000000a103000000000e10100000215002020000000000004000000000000600000000c510200000000c910100000000c41010000000085101
| 7,46=>0x3000000000001900000000000030000000012100000000000a101000000584020200000000411090000000000013000000001210b0000000085101000000000e102000000000a1000000052504201000000008410300000000c9104000005348520200000001001040000000012104000000000a10400000000000080000000000005000000000a10200000000000000000000002106000000008010300000000c81010000004806200000005250020200000000c910b000003248520200000000021000000000085102
| 7,47=>0x80000000000005000000000000500000000061020000000000002000000000a10100000544c820000000000000040000000085101000000004110900000000000050000053480200000000000e1030000000002100000000000000000000000000020000000000005000000000000600000000000120000000040109000000000000400000404c8209000000000000400000000121030000000081100000000000000b0000000100105000000000210200000000000060000000000006000005250020000000000c8101
| 7,48=>0x51480202000005250c20200000324c82000000000000008000000000610100000000c510d0000000000005000004004020200000000401090000000000009000000000a101000000000000200000000801060000000006102000000000210200000000851020000042508200000000000210b0000000012100000000008110000000000000030000000000000000000000000b0000000000000000000380a200000000000001900000000000040000000000005000000380a200000000000e10100000000061040000000000003
| 7,49=>0x2103000000000000000000000411090000053508200000000000000b000000010c10000000000c0106000000000e1030000000006101000000000a104000005350820000000000c91020000030080201000000000a100000000010c100000000000e10200000000c9104000000000001200000324c8201000000000a1020000000006103000000480e20200000510c920000000000c910b000000000a10300000000000080000000000004000003150020200000000000060000000041109000000000e1060000000000006
| 7,50=>0x1210600000000811090000041084200000000000e10400000410c920d000000000210300000000000060000000000005000000000a10b000000000000900000000000190000000002109000000000000800000000000050000000000003000000001210000000000c91020000002806201000000000000000000000c910000000000c910900000000c9101000000000210b0000000012100000000000610200000000c910000000000c5102000000000a1010000000006102000000000000900000510c9200000000000e109
| 7,51=>0x5000620200000544c8200000000000a10b0000000000012000000000e10b00000000061010000000000014000000000e10b000000000e100000000000000000000000121060000000006101000000010010400000524c4201000000000a10000000000c8101000000004110900000000c810b00000000000030000053484200000000000610200000000061010000000000006000000000a1000000052504200000000008510d00000000000140000000000007000000000e101000000000000400000000061020000000012100
| 7,52=>0x6102000000000a10100000000c9101000000000000100000000c81060000000000005000000000000b000000008410600000000000140000000085104000000008110000000000c01020000000100104000000000e100000000380a202000000000a102000004250820000000000c51090000032100202000000000e100000000008010b0000000000005000000000000b000000000e100000000000a100000000000210100000000c910d0000003806202000000000a102000000010010400000000c91040000000000006
| 7,53=>0x500c9201000002150020200000000c910100000000c41010000051480202000000000a10200000000061040000000000000000000000610100000524c4201000000000a1030000000000004000000000e1060000000100103000000000000600000000c5109000002150020200000000c810b000005100a20200000000c51010000005885202000000000a109000000000a10600000000c9100000000008010100000001041010000000100104000005150020200000324c8200000000000e10300000000401090000000084106
| 7,54=>0x32485201000000004010100000500c5201000000000a1010000000085101000000000e10100000000000030000000002100000000000000a000000000610b00000000c0107000000000a10b00000324c820000000524062020000000002100000003248520200000000851010000000081100000000010d10b0000051109200000000000000200000515002020000000085101000000000e101000003248520200000000021090000053480200000005150820100000534802000000000002103000000000e1020000000080100
| 7,55=>0x30000000006102000000480620000000000000030000000085101000000010c10b000000001210300000000c910200000000c810b00000000000030000053500202000000000a100000000000000000000000121010000000000004000000000610000000000c510200000000c910000000000061010000000012104000000000a1040000000000006000000380220200000000000060000000000003000000000e1000000000085101000000010010400000000c910400000000c41030000053484200000000010d100
| 7,56=>0x500c920000000000061010000000000004000000000e1000000000084102000000000000300000000000040000050085201000000000a10300000000c9100000000000e1000000000104100000000000000600000000061010000000000007000005250c2020000000080100000005110d2000000000012100000000000000500000000811090000040040202000000000e101000000000000300000048062000000000006102000000000e1000000000105101000005350820000000000c010b0000042508200000000000000b
| 7,57=>0xc510100000211002020000000041109000005250c2010000000000004000000000000800000028022010000000000004000000000a106000000000610200000000c810d00000000c9106000000000610200000540c92000000000000003000000010c103000000000210600000524c0202000000000610d00000000c910400000000841010000000000013000000584020100000000c51020000000085102000000001210b0000000000008000000000a1020000000080104000000000a104000000000210900000500c5201
| 7,58=>0x1700000000c1100000000010d10b00000000c910000000000c91060000000002109000000000000400000000811090000000085109000000010d100000000380220000000000c510200000000000130000000000005000000000a10b00000000c910b00000500c9202000000010c106000000000000b0000003802201000000000000600000324852020000000100104000000008410100000000000000000040040202000000001210b00000000000040000000085102000000000a10300000000000060000000000004
| 7,59=>0xc9106000000004110900000000c4106000000000e1060000000100104000000000a1000000041084200000000000a10b0000000000017000000000000500000000061010000000006109000000000000b0000000000003000000000e10600000000801090000000000004000000001210000000000000060000000100102000000000000a00000048062010000000085101000000000a10600000000000040000000002109000000000000600000000c9100000000008010000000000c910400000000c91000000000108103
| 7,60=>0x700000000061040000000000006000000000000500000000c0103000000010910000000000c010100000000c41060000000000006000000588520200000001091000000000084106000000000001a000000000000b0000000012100000000000000e000000000e10400000000411090000000000007000000000e10100000000121000000000000004000000000001400000000c9101000000000610100000001001040000000006102000000000a1020000000100105000000000000100000511092000000000000001
| 7,61=>0xa103000000000a1000000051508201000000000000400000000c910b00000000c1109000000008510d000000010410000000000411090000000085102000000000000600000000061020000000000004000000010010600000400402020000000000003000000001210000000000c4102000000000000300000000851010000000000001000000000610900000000c910000000000c41060000000000006000003248420000000000000000000005885202000000000e10b000000000a100000000000a1040000000000007
| 7,62=>0x12104000000000a10b00000324c82000000000000003000000000000b0000000085102000000000e10b000000000e10000000000c910200000000c91010000000006109000000380a202000000010410b000000000e10000000000061020000000002104000005250c200000000000a10b0000000012102000000000a10400000001091010000000006109000005250020200000000000070000005885201000005000a201000000000e10b00000515002020000000000000000000010010000000000c91020000000100103
| 7,63=>0x3250020200000000c51020000000012101000000000e100000000000a10000000000c1100000000000e103000000000e104000000010d10000000000c5101000000000a10600000000c5101000000008510200000000c9101000000000e1090000000081109000000008510100000000411090000000002109000000000000e000000000001100000000121010000000000004000000000000a000000000e101000005210d200000000000210300000000000050000003802200000000000000000000000c5101000000001210b
| 7,64=>0x1210100000000841090000000006102000000008110900000001051010000000002109000000010c1000000000084101000000480a20000000000c810300000000000030000000006100000005000a200000000008510100000000c9102000000480a20000000514c0202000000000000900000000061090000053500202000005000a200000000000a100000005148020200000000c9104000000000e10400000000c01070000031500202000000010c10b0000000006101000000008410300000000000050000000006101
| 7,65=>0x5200e200000005200e200000005348420000000524c02010000000006101000000010d10100000038062020000000000013000005100e2000000000006109000000000e10200000515082020000000000004000000000a1000000000085109000000010d10100000500c5201000000000001d00000324852010000000012103000000010010300000000c910200000000000170000000100104000000000e106000000008010b000000008110900000000c9102000000000000400000524c420200000000c41030000000002100
| 7,66=>0x514c02010000000081100000005250c20000000000811000000000080106000000000610200000000c810000000000000070000003806201000000010d1000000000006101000000000000b000000000e101000000000e1000000000000004000000000000400000000c510100000000841010000000085102000000000a10000000000c8106000000000610d0000000100103000000000000500000000061060000000000005000000000a1060000000085102000000000a100000000000000300000000021000000002806201
| 7,67=>0x10c10b000000001210b000000000610b00000000c51020000000085102000000000001700000000121000000000084104000005100a201000003008020100000000c9106000000001210b000000000a10b000000000000b000005250c20100000000411090000000000004000000000e1000000000000003000000000210b00000000c8101000000010810b0000005840201000000000001300000000021000000000000000000000280620200000000061010000000002100000000000a10000000000c1109000000010d101
| 7,68=>0x70000000105101000000000e1000000000002109000000000001200000000000060000000000013000004000e20200000000c910000000000000020000000081109000000000000100000000c5102000000000a103000000001210000000524c42020000000006101000000001210000000321002020000000085102000000000e10b000000010810b000000000001700000000000040000000012100000000010910b000000000001a000000000a10b000000001210b00000000c4102000000001210300000000c0103
| 7,69=>0xe106000000000e10b0000000000008000000000610900000000000170000000085102000000010c103000000000e10b00000000121010000005880200000000000e1020000000000003000000000a1040000000085101000000000210100000000c510d0000000100105000000000210400000000c410300000000000050000000000002000000000e106000000000a104000000000000500000000c910200000000411090000000002102000000000000300000000c8101000000000e100000000000a1030000000006103
| 7,70=>0x10910100000000c810b00000000c8100000000000210200000000000190000000085101000000000000b0000000000001000000000e10b00000410c420000000000811090000000100104000000000e102000000380a20200000000000030000000085102000005250c200000000000a10b00000000c8106000000000000200000000121020000000100106000000000001200000000021090000003802200000000010c10b000000000610300000000000060000000000004000000010010600000000021000000000084101
| 7,71=>0x5148020200000000000120000000006101000000000610200000000c810300000000000050000000000004000000000001100000000061010000000100103000000380a2010000000080103000000480620100000000021030000000000002000000000210b000000008510d0000002806202000000000e10300000000000050000000085109000000000a10600000001001030000000000003000000000000e00000000c0106000000001210300000000851090000000000002000000000e10900000000000040000000000005
| 7,72=>0x60000000085101000000000e10b0000052440202000000000e106000004100e20000000000c41020000000000005000000008510d0000000000008000000010810300000038022000000051500202000000000a10b000000000210900000001001050000000000005000000000001c00000000c9102000000000e10400000000000030000000012100000000000210000000000c4109000000000000600000000000060000000000005000000000e101000000000a10000000000c010300000000851020000005885201
| 7,73=>0x17000000000a10200000000c9106000000000000500000000c910d000000000001400000000c4101000000000a100000000000a106000005340a200000000000e1040000040006202000000000000500000000c51020000000000012000000000a102000000000a100000000000e10600000510c92010000000085101000000000a10400000000c4105000000000610300000000c410400000000c510100000000c510d0000000084102000004008520900000000000030000000081109000000008510100000000c9102
| 7,74=>0x50000000000002000000008410600000000061010000004802200000000000a109000000000a10000000524062010000000006100000000000000300000500c520100000000000060000000000000000000000210300000514c0202000000000610200000000000170000000000003000000000001900000000c91020000000000007000000000a101000000010010600000000c9100000000000a10b000000000000b000000000000500000000c91040000000100104000000000a10000000000c91020000053480200
| 7,75=>0xb0000000000004000000010d10000000500c92000000000100102000000000a10b000000010910b000000010c100000000000000b00000000851020000000006102000000000a10b0000053485201000000000000800000000c910600000000021090000000000003000000000a101000000000a10100000000c9100000000000210900000314c4202000000008410b000000000a101000000000a101000000000000100000000c91020000000006102000000008410300000524c420200000524c0201000000010d101
| 7,76=>0x400000000c910b000005350820000000001001040000000000004000000000a10300000000c9100000005350020000000000411090000000100103000000000001c0000002802200000000000a1020000000100104000005250c20000000000411090000000080103000000000000500000000c01010000000085102000000008110900000000000080000000000005000000000000b000000008110900000000c910100000000c410100000001091000000000080102000000010d100000000000000100000000c9106
| 7,77=>0x610200000000c910000000000061010000000006101000000010c10300000000c91000000000080100000000000a100000000000a10100000000c91040000000000005000000008010000000000c9100000005110d2000000000085102000000000000500000000c0100000000000a100000000000610600000000c9100000005110d200000000000610100000000000030000051480201000000010010600000000000170000000000001000000000a103000005350820000000000c910b00000000841060000000080100
| 7,78=>0xa100000000000e101000000000000d000000000a10d00000000c81010000000084103000005000e200000000010010500000000c910000000000c0103000000010810b000000000a1030000005840202000000000a10200000000c4106000004000e2020000000000004000000008510100000000c9102000000000a101000005340a2000000000085101000000010d1000000000002103000000000000b00000324c8202000000000a101000000000a109000003248520d0000000012104000000000a104000000000000a
| 7,79=>0x121040000051508201000000008010300000000000060000000100106000000000a10200000500c9201000005010d200000000010810000000524c4201000000000000b000000480220000000000121010000000000003000003250020200000534842020000000000007000000008510d0000000085101000000010910b000000001210b0000000000012000000000e10400000000c9101000005150c201000000000a10b0000000000001000005200620100000000c91010000041084200000000380620000000000c5101
| 7,80=>0x51500202000000000000300000000c810b000000000a10400000000000030000000085109000004000a202000000010d101000000010910000000000121030000000000005000000000e104000000010d100000000000a109000000010910000000000811090000000000004000003150020200000311002020000000006102000000008010b000000010810b000000008010000000000061020000000012100000000001210600000000061020000000100102000000001210b00000000c91040000000000005000000000e10b
| 7,81=>0x8010000000000c910000000000c810b000000000a109000000380a2010000002802200000000000a1030000000000006000000010910000000000000050000000000000000000000a102000000000001f00000000c0106000000000000100000000c41030000053500200000000000e10600000000c910200000000121060000000000017000000000e1000000053500200000000010d10000000000000000000000000003000000000e100000005110920000000500c9200000000000a10b00000000000050000051109200
| 7,82=>0x500c920100000000c9100000000000a1030000000012101000000000a100000000000e102000000008010b000004000e20200000000c4103000000000610400000000000040000000100104000000000610200000000c0100000000000000b00000001001020000000006101000000010510100000414c020900000000c51010000000000005000000000a10400000000c4101000000008510100000000000040000000108100000000010510100000400062020000000104100000000000e10400000534802000000000000004
| 7,83=>0x6102000005000620200000400062020000000000003000000000a101000000010d10b000000000e1000000000002109000000480620200000500c52010000000000002000000000a101000000008510100000000851010000000006102000000000a1060000000109101000000010010200000000c81030000000100103000000000a100000000004110900000000851020000000000002000000000a10900000514c0202000000000610300000000841090000000012106000000588020000000001081000000021484202
| 7,84=>0x324c02010000000000003000000001210b000000000000500000000841010000000000007000000000000b000000010910000000000c91040000000085109000000000a10100000000c4101000000000e100000000000a1010000000006102000000000e10000000000c51010000032104200000003248520100000000c01170000000002109000000010010400000000c510100000001091000000000000015000000000000300000314c420200000000c81040000000000005000000000e100000000480a2020000003806202
| 7,85=>0xc0102000000008510d000000004110900000000000000000000002106000000000e10b000000000001100000000c9104000000001210b0000000006101000000000a106000000010010500000000000080000000000005000000000e1030000000000002000000000000000000000c910400000000121020000000000001000000000000300000000851020000000000013000000001210b000000488520d000000000a10400000000c910d00000000c1100000005100a20200000000801030000000085102000000000a109
| 7,86=>0x1b000000000e1040000000000001000005000a20200000000000050000000002104000000008410900000001081060000000012101000000001210b0000000084101000000000a100000000010c101000000000000a000000380a200000000008510200000000000010000000002100000005100e2000000001802201000005100e20000000314c42020000000100100000000000210900000000000130000050085201000000000a10100000000851020000000006102000000010010400000515002020000000100105
| 7,87=>0x210b000000010d10400000000c5102000000010c10000000000c910200000000801090000000084100000000000a100000000008010300000000000050000000000006000000010c10b000000000e106000000000000500000000c81010000000000002000004000620200000000c110900000000c0107000000000210300000324c8201000000008510200000000000110000000108100000000010010400000000c810b000000480220200000000411090000000000010000005148020100000000021060000000000016
| 7,88=>0x5000a20100000000801000000005885202000000000e10600000000c9100000000000a102000005340a200000000000000500000000c910200000000c910200000000c0103000000380620200000000000070000000000003000000000a10d000000000e106000005250420100000000000070000000002109000000000000a00000000121010000000100102000000000000200000500c9202000003110020200000000c910b0000000041109000000000e103000000000a100000000010010300000535082000000000084102
| 7,89=>0x1000000000c9104000004000a20200000000000060000000002106000000000000a0000050085202000000000e10000000000c010600000048022000000000084106000000000a10d000000000e106000000008410100000000c91040000000100104000000008510200000000c4102000004000e2020000000000000000000000610200000000c4104000000000e103000000008510100000000c81010000000000008000005250c2010000000108104000000000a104000000010810b00000000061010000000000003
| 7,90=>0xe1020000000100104000000010410200000324c8202000000000610100000000000060000000000007000000008510900000000000020000002802202000000000a104000000380620000000000c9102000000000e10b00000000000030000000000004000000000a10100000000061010000054085202000005150c2020000000000003000000000000a0000000000013000000000001a000000000000300000000c510100000534842020000000002101000000000e1040000000041109000000001210b000000380a201
| 7,91=>0x21000000000000004000005350020000000000000000000000006102000000010d10b0000000000006000002148420200000058852010000000109100000000008010b000000000610d000000000e101000000000a101000000010510100000000c810b000000000001c000000000210000000000000000000000041109000000588020000000000121020000021484202000000000a103000005250c2000000005880200000000380a200000000000a1000000021484202000003150020200000001001060000000006101
| 7,92=>0x1001040000000000005000000000a101000000000e10000000000c910200000000c81000000053508200000000010510100000000021020000021484201000000010c10000000000801000000000100104000000000000600000000c910000000000121040000050006201000000008510900000000c910600000410c420000000000000030000000006103000000000610b000000004110900000410c42000000000000006000000010d10000000410c4200000000000000b0000040006202000000000a100000000000e100
| 7,93=>0xa1040000000000006000000000610100000000c910d000000008410b000000000a102000000000610100000000c410b000000000000900000000c510100000410842000000003806200000000000001a00000000c11090000000000003000000590020200000001001050000000006102000000008510d0000000041109000000000000800000534802000000000006102000000001210b0000000000005000000000a10000000000c9100000000000610000000500c920100000000c410400000000c81060000000000019
| 7,94=>0xa102000000010c10300000314c4202000000000000200000514c8202000000480a2020000000000009000000000e1010000000000000000004000620200000000000000000000109101000000000000a000000008010b00000000000040000030080201000000010c100000000000610200000000c510100000000c910b00000000c9104000000000610d0000000080109000000000a100000000010010600000000851020000000085101000000000a101000000010810b000000000000600000000c910d0000000000001
| 7,95=>0xc8100000000000a102000000010010400000001001060000000000017000000000000800000000021020000000002100000000000000400000000c0117000000000a10000000048062000000000002100000000000610900000000c910600000000121000000000006109000000000e10d0000000085102000005250c2020000000000003000005100a200000000000a100000000000e10200000000000010000000000001000000380a20d000000008510d0000000006103000000000610900000000c0101000000000a103
| 7,96=>0x610100000000c910000000000121010000000041109000000588520100000000021090000052500202000000010d10b000000000a100000000000a102000000000a10000000000c11000000050085201000000000000b0000000000005000004000620200000000c910b0000000100105000000000a10100000000851090000000080109000000000001f000000000e103000000010810100000001001040000032500202000000000a10d000000010010400000314c4201000000008410300000000c5104000000000a10b
| 7,97=>0xc910400000000061090000000000013000000000e109000000004110900000000000120000000000005000000000001300000000061020000000108106000000000210600000515082020000000084101000000000000100000000c11000000000000003000004000e20200000000000130000000085101000000000000000000000c9104000005348020000000000c910200000000c810b000000000a104000000000e100000000001210600000000c910000000001001020000000000003000000004110900000524c4202
| 7,98=>0x600000000841090000000100106000000000a102000000000e101000000380a20000000000121060000000006101000000000a100000000000000b000000000000700000000000050000004806201000000000e101000000000e10b00000000121010000000006103000000000210900000000c91000000000000006000000000000600000000000080000000006101000000000a10b000000000000a00000001051010000000002102000000000210900000000c91010000000100104000000000a1040000000000008
| 7,99=>0x5000e200000000010010300000515082020000053484201000000010d1000000000000004000000000a101000000000000000000001001030000000000006000000000000f000000008010b0000000000004000000000000b0000021484202000000000000b000000000e10b000000008010b00000000000030000000100102000000000a10300000000061020000000000004000000000001100000000c910b0000000002104000000000a100000000180220100000000000060000000000007000000010c10b0000000006101
| 7,100=>0x8510100000000851090000000000000000000000000600000001001030000000085101000000480e2020000000085102000000000a1060000000000006000000000000b00000001091000000040040202000000010910b000000000a1030000000109104000000000a10000000000c9104000000008510200000000c91000000000000006000000000e101000000000a10b0000000000005000000000a10000000514c020100000000c5101000000000000300000000c5102000005000e20000000000061010000021484202
| 7,101=>0xc81010000000000003000000000000a000000380a200000000000e1040000000000003000000000e10100000000c91020000000006102000000000000300000000c9109000000000000f000000000000a000002110020200000000c0107000000000a100000000000610d000005010d2000000000108100000000000000600000000c41030000000000005000005010d200000000010810000000000c51020000000080104000000000000300000000000000000021484201000000000000e000000000e1020000000000000
| 7,102=>0xc910900000000c51090000000085109000000000210000000214842010000000000008000000000a1010000000085102000000280620000000000c5102000000000000400000000411090000000000009000000000000000000000c510d00000000000060000000000003000000010c102000000000000100000500c9201000000000000b0000000012106000000000e106000004100e200000000000000a00000000000060000000100102000000008510d0000000084101000002144120900000000000060000002802202
| 7,103=>0xc4101000000000a10300000000411090000000000007000000010910000000410c420000000001091000000052504200000000000a1020000051480201000000000a10100000000000040000000000013000000480a202000000004110900000400062020000000002100000000000000300000535082000000040006202000000010c100000000000e100000000000000b000000000e10300000500c9200000000000e1000000000002109000000000e10200000500c920000000000c910200000000c01030000000000006
| 7,104=>0x17000000008010900000059002020000000000017000000000001c000000010d10000000524c420200000000121030000031100202000000000610200000001001000000000085101000000000610200000000061010000000006102000000000000b00000000c9104000000010c1000000000100106000000480a200000005000a20000000524402010000000000007000000000a1020000000000005000000008110900000000c410100000000c91010000002802200000000000000400000000c91010000000000008
| 7,105=>0xa10100000000000030000000000005000000008510100000000c910400000000c910600000000000090000000006109000000010010600000001091000000000041109000000010c10b000000000000f000005150020200000000000040000052500202000000000001700000001001040000000000005000000010c10b000000000a10100000000000060000000085101000000000001400000314c4201000000000a102000000000000500000414c8209000000480a20100000544c9200000000000e1060000000006101
| 7,106=>0x8110000000000c5102000000000000700000000c910d000000008110000000000c5101000000000a103000000000000b000000000610200000510c9201000000000000300000000c9104000000000e10400000000021060000000108106000004000a202000000000a10200000000c910400000000c410100000514c820200000000c91000000000000003000005150c201000000000e10200000000061010000000000000000000000e10d000000010410000000000c41060000000084101000000000001d000005200e200
| 7,107=>0x10d10000000525002000000000100104000000000a101000000000a10100000000000060000000002101000000000a102000000000a103000000000a10b00000000000010000000006101000000000a10900000000c4105000000000210900000000000060000000006106000005240620200000000c9102000000008110900000000000030000000006102000000000e104000000010c10b000000000a102000000010810b0000000000002000000000a1020000000000005000000000001100000000000140000052500202
| 7,108=>0x10910100000000c9102000000010810b0000000085102000000000000a000000000610300000000841060000000000017000000480a2000000000000017000005000a200000000000610200000000c510d00000000c8103000000000e1010000053480200000000000001f000000000a10600000000061060000000081109000000000a1000000003802202000000000a102000000000000b0000000006104000000000000b000000000210000000000000030000000040109000000000e1030000000000005000000000210b
| 7,109=>0xb000000004110900000000000020000000080109000005200e20000000000000080000000041109000000000e100000000000e103000000000000a00000000401090000050109200000000000a100000005210d2000000004841209000000000e10b0000000084109000000000e10100000000021060000000006109000000000000a000000000a106000000000e10200000000000040000000100103000000000a10200000000000020000000108103000000000610b000000000000300000000000180000000000011
| 7,110=>0xc910200000000000050000000006106000000000e1060000040040202000000000e10000000048062000000000085102000000000a106000000000a102000000000a102000000000e10000000000c410300000000c910000000000061010000000100104000000000e10b00000000000020000000000006000000000a106000000000000300000000c410d000000280220200000000c9109000000010c10b0000000000003000004000a202000000000000000000000061020000000085102000000008510100000524c0202
| 7,111=>0xa10d000000000000b00000001001060000000006109000000480e202000000010910b00000000000120000000000004000000010010600000000000010000040006202000000000e1010000000100103000000000000500000324c820d00000000c41030000005840202000000000e10400000000000060000021484201000003210020200000000411090000000100104000000000000b000000010810b00000000c91040000000081100000000000e109000000000000b00000000000000000000006102000000000e10b
| 7,112=>0x10010000000324c82020000005900202000000008510d000000000e10000000000c4103000000000a109000000000610100000000c510d00000000c910100000000c910200000000c5101000000010d1010000000000004000000000000500000000000040000000006102000000000000b00000000c51020000000000000000000000e104000000000a102000000000000a000000010010400000000c9100000000010010b00000000c51020000000006101000000000e1020000000006100000000000a103000000008510d
| 7,113=>0x4000000001210000000000851020000000012101000000000e100000000000e1020000000000008000000000000f0000000000009000000000e10000000028062000000000000006000000000000400000000000190000000006101000000000000500000000121040000000000005000000000000600000001081020000000108100000000000000b0000000002109000000000e104000000000610200000000c910400000434c920000000000000050000000000013000000000000300000000851020000000006101
| 7,114=>0x50000000081100000000000a1010000053508200000000000a10300000000c8101000000001210b0000000000000000000480a2010000000000004000000008510900000000c910600000000c5109000000001210100000000061010000000100104000000000000700000000000020000000000006000000000e10200000000c810000000000c010100000000c810000000514c820200000000c41060000000000011000000000000500000514c82020000000012101000000000a10400000524402010000000002100
| 7,115=>0x80109000000000000600000000c8106000000001210b00000000801040000000012100000000000a10000000000000020000000006102000000000000500000000000020000000084106000000000e10000000514c82010000000109100000000000a1010000000081104000000000610100000000000090000000000003000005250420100000000851020000000000012000000000e10b0000000108101000000000000300000000000050000000085102000000000a106000000000e10100000000000120000052500202
| 7,116=>0x841010000000006101000000000000000000000c91060000000000014000000000a10b0000004806202000000010d10000000000000070000000109100000000010d10b000000000001700000000061000000000006101000000000a106000000000a102000005008520100000000061020000000000014000000000a102000000000a1000000000000013000000000e102000002148420d000000000e10000000000000030000000100104000000000a104000000000a10000000000c410300000000c9106000000000a100
| 7,117=>0x100105000000000a1000000000000009000000000a106000000000a10100000000000000000000000011000000000a10100000000c9100000000000e101000002110020200000535082000000000080109000000000000100000000000050000000000005000005100a200000000008510900000000c91000000000000006000000000000b00000001081000000000000012000005100a200000000000a10b0000000000013000000000000f0000000104102000000000a1030000000000000000000010810b0000000006102
| 7,118=>0xf0000000012103000000000e10b0000000006106000000000000b00000000c910000000000c8100000000000001900000500c5202000000000e10b00000000000060000000006102000000000a10b000000000000300000510c920200000000c81040000000100103000000000000600000000c91000000000100106000000000000400000000c91000000000000007000000000a103000000000a1000000052406202000000004010200000000c4103000005110d200000000010910b000000008110000000000c910d
| 7,119=>0xc110000000000c0104000000000001200000000061020000000000007000000000a100000000280620900000000c010600000000c9104000004000a202000000000610900000000c1109000000000e10000000000c81000000003802202000000000a1060000000002100000000000000a000000000e10000000000121060000000000000000000000e100000000000e1060000000006101000000480a200000000000a1000000000000006000000000a106000005000a20000000000000040000000000005000000000e104
| 7,120=>0xe10100000058c92000000000000006000000000a10000000000c110900000000c5102000000480e202000005200e200000005000a202000000000210000000000000080000000006104000000000001400000000000060000000012101000000000a104000000000210400000000000030000000085101000000000e10b0000000041109000000280620200000314c420d0000000000003000000000000500000000000030000000000002000000000a10100000000c510900000000c910100000000c11000000050006201
| 7,121=>0x5408520100000001001030000000000003000000000001a000000008510100000524c4202000000000e100000003210020200000000c810000000000121030000000081109000005000e200000000008110900000524c02020000000000008000000010d1000000000100106000000010810b000000000e1020000000000008000000000000400000000851010000000104100000000000a10100000000c410300000000061010000000000000000000000a1030000000002104000000000000b00000000000020000000006101
| 7,122=>0xe100000000000e10100000000841020000000000003000000000e10600000535082000000000104101000000000000600000000c810b000000000e102000000000e10b000000000a1010000040040202000000000e10000000000c9102000000480e201000000000000600000001001040000000006102000000000e101000000008510200000000000070000000085109000000000000700000000000030000051109200000000010d10100000000811000000004806202000000000000700000500c92020000031100202
| 7,123=>0x80103000000000a101000004000a2020000000006101000000008510200000000121000000050085202000000000000b00000000c9102000000000000e000005000a2020000000000014000000010910b000000008010b000000000a101000000001210b000000001210b000002148420100000000c910000000000c51010000000085104000000000a10900000000000190000000081109000000000a10000000000000060000000006102000005110d2000000000012100000000000610100000000c510900000000c1100
| 7,124=>0x2148420d0000000084109000000000a10000000000851010000000000001000000000e1010000000006101000000000001f0000002806200000000000000700000000851020000000012101000000000000100000028062000000000006102000000000e1020000000000012000000000a101000000000000400000000000090000031500202000000000001700000018022020000053504200000005150c202000004348420d0000000000009000000000a103000000008410d0000000000004000000000a101000000000a102
| 7,125=>0xa0000000000004000000000a101000000000000600000001001040000000000006000000000a104000000000a10100000321002020000000000004000000008010b000000000000b000000000000100000000c910b000005250420000000001001040000052504200000000000000600000000c0103000000000000300000000000050000000100102000000010c10b000000000000a000000000a102000000000a1060000000006101000000008510200000000061020000000000006000000000a1000000000002101
| 7,126=>0xb00000000c91010000000006102000000180220100000000000050000000000008000000000000100000000c9100000000001210b000000010010600000000061010000000081109000000000a10300000000c910b0000000040109000005244020200000000000040000052406202000000000e10200000000000050000000080109000005250020200000000000050000000084109000005110920000000000c110000000514c82010000000002100000000000210b000000000000b0000000085109
| 7,127=>0xa10b000000000a10b0000000000003000000000a100000000008010000000000000000000000012100000000010d10b00000514c0201000005240620100000000000140000000012100000000010010300000000c41030000000085102000000000610200000000c5101000000380220200000000000100000000006109000000000a1000000000084106000000000a1030000052504202000000000a10b000005340a2000000000000001000005100e200000000000a1060000000006106000000000a10d0000000080103
| 7,128=>0x61010000000000004000000000000b00000000000040000000100106000000000000200000000c91060000032504200000000000000b000000001210400000000c81020000000000006000000000a100000000000a1040000001802202000000000e101000000000610200000000c9104000000000a10000000000c0103000000008010b000000000e10000000314c420d0000000000004000000008510100000000c9104000000000e1060000000002103000000000610d0000000000004000000000610b000000000000b
| 7,129=>0x4004020200000000c910b00000000000020000000105101000000008510200000000c810b00000000000010000000006106000000000000300000000000030000000012100000000000000b000000008510100000000c9104000000000a106000000010c10b0000000000004000000000001400000524c02020000000000005000000000000e00000000121030000000002103000000000610200000000c91000000000000005000000000a10100000001001040000000085101000000000000b00000000c41060000000000002
| 7,130=>0xb000000000000b0000000085101000005100e20000000501092000000050109200000005210d20000000000000060000000085101000005210d2000000021484201000000001210000000000411090000002806202000000000610200000000c9101000000000000300000000121000000000000011000000000e1000000000000007000000000610100000001001040000000040109000000000000000000000c91010000000085102000000008510900000000c8100000000001210000000000121010000000000006
| 7,131=>0x400000000c4103000000000000d000003004020100000028022010000053508200000000010d10000000524c4202000000000e10000000321002020000000000017000000000e1000000000012100000000000a1010000000000009000000000610900000000c9102000000000000500000000c4103000000000a10300000000c5101000000480e201000000000000f000000000a101000000000a10400000058802000000000080109000000000000500000000000030000000000005000000010d1000000000006102
| 7,132=>0x10d10b00000510c9201000000000a106000000000e102000000000000a00000000c51020000000000012000000000e10200000000000130000000012100000000010510100000000c0102000000010c1010000000006101000000000000300000000c9100000000000a100000000000000e0000000080106000000000e102000000000000b0000000000005000000000e101000005110d20000000000000120000000000004000000008510200000000c910200000410c420000000000851010000000108100
| 7,133=>0xa101000002110020200000000121010000000000002000000008510200000525002020000000000015000000000000400000000000170000000000006000000000001400000000c510000000000c810b000000000e10b0000000000004000000008510200000000851090000000085101000000001210b000000000a10000000000c910400000000000010000000000009000000004110900000315002020000000006102000000000e1060000000000006000000000210000000000c5101000000000e101000000000000b
| 7,134=>0x210400000400402020000000000000000000000a10b00000000c01070000000085102000000010910100000000c01090000000000003000002148420900000000c8102000000000000a000000008510d0000000006109000000001210b000000000a10b0000000000007000004000a2020000000000005000000000a106000000000e10400000000000110000000080106000003248520100000000061010000000100103000000000a10200000000c410600000000c8103000000000a101000000000e1010000000085109
| 7,135=>0x50006202000000000a1000000000000011000000000000b000000000e1010000000000003000000000a10000000000c91010000000000005000000000a10b00000000c01030000000100105000000000a1010000000000005000000000000f000000000a10b0000000000003000000000a100000000000000300000511092000000000040109000004000e20200000000121000000005880200000000010c10b000000000e104000000000001300000000c910b00000000851020000000109101000000000a103000000000a109
| 7,136=>0x841010000000000003000000000e10100000001001060000052406201000000000001700000000411090000000000005000005250c2010000000006101000000010910000000000000040000000000004000000000e1020000000000004000000000e1000000000006102000000000001400000000c9106000005244020200000000c910000000000000060000000012104000000584020100000000c9100000000000a1090000000100106000000000a10000000000c9106000000001210b00000038062020000000006102
| 7,137=>0x1210b000000000000b0000000000004000000010d10b00000000000060000000000000000000008110900000000061020000000000005000005100a202000000000e1000000000012100000000010010300000000841060000000000008000000000a106000000008010300000000000090000000006109000000000001100000000c910b00000000c5102000000000610100000000000120000031500202000005100a201000000000a10d0000000080109000000000a10000000434c920000000000c9104000000008410b
| 7,138=>0x32500202000000000e10b000005150020200000000000010000000000007000000010d100000000000a10d000000000a10b0000000000005000000000000400000000c9100000000010010000000000061020000002806202000000000a10b00000414c820d000000008010b000000000e10400000000c910b000000000001f000000000610d000000000000b0000000105101000000000000600000000000040000000100104000000000e10000000000c9100000000000000a000000008410000000000000070000000012106
| 7,139=>0x1210b000005000e2000000000041109000000010010400000000c91000000000000012000000000a10300000000801030000000000005000000008010000000000c910000000000c9100000000000e10100000000000060000000000012000000588420000000000c9100000000000000300000000c41010000010440209000000001210b0000000000004000000480e201000000000e10b00000000c910b00000000c9101000000000e101000000000e109000000000a100000000000a102000000000a1020000052500202
| 7,140=>0x1081000000000000012000000010810b000000008510100000000c8106000000000a102000000000a100000000000000d000000000a10d0000052006202000000000000500000000061040000000002109000000000001000000000c91040000000100106000002148420100000000c91010000000006100000000000000500000000c510100000000021000000004802202000000000a10000000524c4202000002148420200000028062010000032100202000000010d1000000000000019000000000000b0000000085102
| 7,141=>0x21010000000002109000000000001d000000000a10000000000c9104000000000000500000000c810600000058852010000000006101000000000610900000058c92000000000085101000000001210b00000500c520200000524c4201000005110920000000000c8101000000001210200000000c910b000005100e2000000000085102000000000210000000000c8103000000000001300000000c8101000000010510100000000000070000000000013000000000001900000001001030000000002109000005010d200
| 7,142=>0x10d10400000524c0201000000000000a000000480e200000000000a10000000000c01070000000100103000000000e10000000500c9200000000000e10b00000000c9101000000000000500000000000080000000000012000000000a101000000000000500000000c910400000000000010000000080100000000004110900000000c0106000000000e1000000000000012000000000001c0000000000017000000000210900000525042010000030040201000000280220100000000121030000000000005000000000e101
| 7,143=>0x315002020000000080100000000000001c0000000000003000000010810b00000000000010000000000001000000010010300000001001030000000085109000000000a1090000000000007000000000a101000000000210400000000c1109000000000a1030000000000005000005350820000000000000040000002802200000000000000a000000000e1060000000109100000000000000a0000020480209000000000000b000000000000400000001091000000000108106000000000a10b000000004010200000000c4106
| 7,144=>0x6101000000000001200000000c91040000000002106000000000000800000000c810200000000851020000000000013000002150020200000000c91000000052440202000000000a1060000000000003000000000e109000000000a10b000000001210000000000c910600000524c02010000000081109000000010d10100000000c510200000000c910400000058c920000000000c4103000000001210b000000008510000000510c9200000000000000300000500c5201000000000000a000005000e2000000000109101
| 7,145=>0xc910100000000c810900000000c41030000032485202000000008510100000000c5102000000000e10100000000000010000000000005000000000a1060000005880200000000000610900000000c9100000000000610b00000000c910b000000000e10b000000000000e000000010010400000000851010000000000004000000000a10b000000000e102000000000e101000000000e10b000000000a1030000000000004000000008510d000005010d2000000000108100000000008010b00000324c02010000000109101
| 7,146=>0x84109000000000001a000000000a10b000000000000b00000000c910400000000c9100000000000001d00000000000120000000100103000000000a10b000000000e10b000000000e100000000010010300000500c92000000000000004000000000e1000000042440209000000000a10b00000410c4200000000000001f000000000000600000000c410300000000851010000000000003000000000000600000000000050000000000005000000008510100000000c510d000000010c10000000000c910400000000c9104
| 7,147=>0x6103000000004110900000000000000000000100104000000000a10300000104402090000000000000000000000000100000000c810b000000010910b000005350420000000000c910d000000008510200000000c910000000000c910600000000000090000000000008000000000610900000028022000000000000004000000010910000000000c9104000000000e100000000000a10000000000000070000051109200000000000a101000000010010b0000003806202000000000a10000000500062020000000084101
| 7,148=>0xe1010000000085101000000008510d00000000000060000000085101000000000a102000000000210900000000c010300000000061090000032500202000000000a10400000038022010000021484201000005100a202000005250c2020000000012100000000000000b000000000e1040000000012100000000000a1000000000000012000000000000f000000000a109000005110d2000000021484202000000000000a0000000000010000000010010600000000000010000000000003000000000a1040000000006102
| 7,149=>0x1c0000051508202000000000e10b000000000a10100000000401020000000002109000000000e109000000280620100000000c9102000000010010200000000c8100000000000610100000000c810200000000061020000000000000000000008110900000000000080000051500202000000000a10b000004000e202000000000000600000000c410100000524c4202000000000000b000000000000b000000000001300000000c9100000000000210900000000c910b000000000001400000000061030000000000004
| 7,150=>0x800000000c810100000038062090000000012106000000000e10900000000061010000000000006000000000a100000000480220200000000121040000000109101000000000e10100000000000030000000000012000000000e101000000000610200000000c5104000000010c10100000001001040000000085102000000000000400000500c52020000000000004000000000000300000324c8200000000010c102000005244020200000510c9202000004240620d00000000c5102000000000000600000000c910b
| 7,151=>0x30000000000005000000000000300000000000040000000012101000000000a10100000000000040000031500202000000000a101000000000001a000000008510100000000c9101000000000e1060000000000004000000010810b000000008510200000000000040000000012104000000000000b000005008520200000000000050000053484200000000000a109000000000a102000004000e202000004000a202000000000000600000204802090000000109100000000000001d00000524c4201000000380a201
| 7,152=>0x10010400000000c0100000000001210b00000000c510100000000000050000000000000000000000e10b00000000c5102000000008010b000000000001200000000851090000000006109000000008510900000000c5101000000000000b000000000a106000000000e103000000000e10600000058852020000000000002000000000a10b00000000c91040000000041109000003250020200000000021040000000012102000000010c10600000000851010000000000007000000000a10200000000000000000000006109
| 7,153=>0xe1060000000012100000005000e20000000000c5102000000000a109000000480e2000000000006101000000000e1090000000000005000000000a10600000000000170000000080100000000000a106000000380a2000000000109100000000000000600000000c810300000000c9100000000380a2020000000000004000000010010200000000c9104000000000210b00000001001030000000000003000000000a10b00000000c8100000000000210000000028022020000000000004000000000a10300000000c810b
| 7,154=>0x524c0200000000000210b000000000a1060000000000011000000001210b00000000c5101000000000e106000005010d20000000000000040000000108100000000000000a000000000610400000038062020000050006202000000000e101000000000a1040000000012104000000010010600000000851010000000000002000000010410b000000000a10b000000000001a00000000000060000000000006000000008510d000000000000500000000000030000000085101000000000e101000000000e10000000000c9102
| 7,155=>0xe104000000000610100000000c4104000000000000000000000841090000000006102000005100a20000000000000010000000000004000000000a10100000000000050000000000006000000000610d0000000006101000000010810000000000c910000000000c9102000000000000900000535002020000000012101000000000a1030000000012100000000008510100000000000140000000006102000000004110900000000c410200000000c51020000000000004000000000a103000000010c1000000000104100
| 7,156=>0x500000000c91000000002802200000000000000500000000c9100000000010910000000000000070000000000006000000010c10b0000000000006000000008510d000000010810b000000000e102000000000e1000000000085102000000000000600000000c51020000000000007000000000e10d0000000006101000000000e104000000000e100000000000a10300000500c920000000000c510100000000c81010000000012102000005100a20200000000c810b000000008510900000038062010000051480201
| 7,157=>0x40101000000000000400000001001020000003802201000000000e10d000000000000b00000000c0104000000000000e000000010d10000000000000140000000100106000000000001300000000c0107000000010d10b0000000000002000000000000900000000000130000000002106000005100a20100000000c8100000000000e100000000000e10200000001001040000000000011000000000a10b00000001081020000000105101000000000000b0000051500202000000001210200000000021040000000000003
| 7,158=>0x411090000000100105000000000000e0000000105101000000000a10300000525042020000000000006000000000e10b0000004802202000000010010200000000c9106000000000a1010000000000012000000000a10200000001051010000000006102000000000e10b00000000c0100000000000a10200000524c420100000000c11000000000000017000000000a10200000434c9200000000000e10200000000c110000000324c820000000000c910100000434c920000000000c010600000000000020000000000003
| 7,159=>0xc510100000524c4202000000000000b0000000000007000000000a102000000000a10000000000121010000000012104000000000a1010000000000008000000008510100000000c11000000000085101000000000e10b0000000000012000000000610100000001001040000000002102000000000e10200000000c410300000524c4200000000010010000000000000000000000012106000000000000100000000c910b0000032500202000000000001f000000000000e000000000610100000000000050000000084103
| 7,160=>0x10d100000000000a10b000000000000400000000c41060000000000005000000010d100000000000000500000000c9104000000000000200000000801000000000000019000000000e104000005150820200000324852010000005884200000005100a2000000000000005000000000a101000000008010600000000c110400000000000030000005884200000000000000a0000000000000000000000e10b00000000c91020000021500202000000000000b000000001210100000000c910400000001001020000000006102
| 7,161=>0x8510200000000021090000000006101000000010810b00000000851020000000006101000000010010300000424c92000000000000000000000000000f00000000841040000000000001000000000a101000000000e10000000500c920100000000000190000000012100000000000001700000000000030000040484209000000000000b000000008510100000000000030000000105101000000010c100000000000000b000000010010300000000c0100000000000001f00000000c0107000000000000800000000c9104
| 7,162=>0x1210000000000000120000031100202000000000a102000000000a1060000002806200000000000000f00000524c0200000000000610d000000000a1020000000000004000000010d10b00000058402010000000108100000000280620d00000000c1100000000008510d000000000000e00000000000040000000000014000000000a101000000000e10b000000010810300000000000050000000100103000000380a202000000010c1030000000000000000000001210400000000c510100000000000170000000000000
| 7,163=>0x514802020000052504200000000000000b00000000c510200000000c910000000324c020100000000c510d000000000a103000000000a10900000000c9102000000000e10b000000000a10300000000c9109000000001210000000000c41030000000012100000000010810b0000000000004000000000000a000000000a10100000000c5102000000000001d000000000210200000500c5201000000000610400000000c5101000000001210b000000000a1040000000109101000005250c20100000000c51010000005840202
| 7,164=>0x21090000000006106000000000001700000000000070000000085101000000000000b000005110d200000004000a20200000000c8103000000010010b0000000080100000000000000b00000000061020000000085102000000000000300000000c9101000000008110000000000c910b000000000001c00000000061020000000000000000000000000100000000c810b000000000e10200000000c91040000000100106000000000a101000000000000600000424c420d000000000a106000000010c10b0000000000003
| 7,165=>0x1001030000000085109000000000000600000000c41030000000000005000000000210900000000c9102000000000e1000000000100104000000000a10200000000000040000000000005000000010010400000000c910d000000000a10100000058c920000000058c920000000321002020000000000004000000000e100000000000000100000000c8106000005008520100000000c81000000000006101000000000001c000000008510d000000000e100000000000a109000000000a10900000000000050000000000012
| 7,166=>0x85109000000010d1000000043504200000000000e10200000524c4200000000000610900000324c820100000000c910100000000c410100000000c410200000000000030000000000008000000000a1010000000000006000000000e10400000000000090000000000004000000000000f00000000851020000000100105000000010c1030000052500200000000380620100000000061010000000000005000000008510d0000003802201000000010c103000000000a100000000008410900000000000010000000000006
| 7,167=>0x8510200000000061020000000006101000000000a1000000000000004000000000e1020000005885201000004000e2020000000109100000000000000900000000021090000000000003000005100a20100000000000000000000085102000000380a2090000000081100000000000a101000000000000a000003250020200000000c4105000000000001a000000001210600000000841030000000000000000000010010600000000c01030000000006101000000000610d00000000121040000000085102
| 7,168=>0xc910100000000000050000053504200000000000210000000535042000000000012104000000000e10100000000c9102000000000210400000000c910100000000000010000000006102000000000a101000000000210900000000000070000052504200000000000000300000510c920000000511092000000000085101000000000e10200000524c4202000000000a10000000511092000000004806202000000000210000000000c010300000000c91040000000000014000000000000500000000c410600000000c8100
| 7,169=>0x1001050000000002104000000010910b00000000c110000000000c9106000000001210b0000000085102000000000000500000000c5101000000000a102000000010910b0000000002100000000001210000000000c0101000000010c1060000000100104000000010c1010000000012101000000000e1020000000041109000000000000b0000000006101000000000000400000000c51010000000041109000000000001c00000000c8100000000000a1020000051508202000000008010600000001051010000000000001
| 7,170=>0xe106000000480a20000000000000010000000006101000000010010200000000c4103000000000000000000515082010000003802202000000001210600000000000090000052504201000000000000400000000c810b000000000000a000000000000300000500c92010000050109200000000000001200000000000040000000100106000000000610900000000c810b000005210d2000000000000009000004350c200000000000000500000000851090000000000014000005348020000000524c42010000000000006
| 7,171=>0xa1040000053500202000000001210100000000c91040000000100104000000000a10600000000121010000021484201000000000e106000000000001100000000c910b00000000000010000000012101000000000001a00000524c020100000000851020000000006102000000010c106000000010d1010000000000005000000000e10000000000c0101000000000a103000005100a20000000000c5109000000000e10b000000000000f000000000a1010000000000017000000000210b00000500c52010000000000006
| 7,172=>0x400000524c020200000000c91020000000000013000000000001d000000000e1000000000000004000000000a106000000000e10400000000c5102000000000000300000000000040000000000005000000010010400000000c9100000000010810000000000c5109000000000000b00000000061010000000041109000000000000600000000000060000000000012000000000000b00000000000120000032500202000005000a202000000000a101000000008510200000000c810200000000000040000000000002
| 7,173=>0xe10b00000000000060000000000003000000010810300000000c91060000000000001000000000a10b00000500c5201000000000000a00000000c910200000514c820200000001041020000041402209000000000001400000000000170000000041109000000000a10600000000c910b0000051500202000000000000300000000c110000000000c9100000000000610200000500c92020000031100202000000000e101000000000610d00000000c4101000000008010b000000000000500000000c910b000000000a104
| 7,174=>0x100104000000000e100000000000000f0000000000006000000000a10b000004000a2020000000085102000000010510100000000000040000050085202000000000210000000324c820000000038062010000000085109000000008410900000000c9104000000000e102000000000a1020000050109200000000000000500000000851010000000002106000000008410200000000021090000000105101000005210d20000000000021040000000000004000000000610d000000584020200000000000030000000000006
| 7,175=>0x20000000085109000000000a1000000000080100000000000210200000000c910200000000000070000000002104000000000a10b00000000c9100000000480e20000000000411090000000000002000000480e2000000000100103000000000e101000000000e100000000000210b000000180220200000000000010000000040109000005150c2020000042508200000000010c10b00000000c810b0000000000006000000010010400000314c4201000000010010200000514c0202000000000e101000000001210b
| 7,176=>0x1700000524c02000000000012103000000000a103000000000000500000524c020000000000021090000000000007000000000a10100000000c910100000000021000000000084100000000380a202000000000610900000000121060000000000005000000010910b0000000000007000000010910b000000000000400000000061020000000000000000000000e104000000000a101000000008410300000001081000000000002109000002110020200000000c9100000000008010b0000000085102000005100a202
| 7,177=>0x4250820000000000401090000000012102000000000a106000004100a20000000000000070000000000003000000000a1090000000006104000000000e10100000000000080000002806200000000000000a000000000a1040000000000004000000380a20100000000c4103000000000a10200000000851090000000080109000000000a10400000524402020000000000005000000000000000000000021000000031100202000000000210600000000851020000021500202000000000000b00000000851020000000084109
| 7,178=>0xe106000005000a2010000000000006000004000a20200000000c510900000000c910200000000c4101000000000e101000000000a1020000000006101000000001210000000000c910000000000c9101000005250420000000000c910d000005348420100000000c9100000000000610900000000c910100000000000130000000000006000000000e10b00000000c9104000000000a10400000324c820200000000c910000000000c810300000000841090000000006106000000000000300000324852020000000000005
| 7,179=>0x2109000000000000100000000c510d00000214842010000000084106000000001210b00000001001040000000084101000000000610200000524c4201000000380620d000000000e104000000000210900000000c4106000000000001d000000000000b00000000c410600000000061090000000006102000000000000100000000411090000000109100000000000a10300000000061020000000085101000000000000a00000000000030000004806202000000000610900000000c910b00000000c910000000314c4202
| 7,180=>0x1210000000314c420100000524c420000000000851010000000000004000000000a10000000524c42000000000000005000005250c20200000000c410300000000000030000000000011000000000e10400000000061010000000000001000004004020200000514c0202000000000e10100000000061010000000006102000000000e1090000000100104000000000000b0000051508201000000000a1040000000000002000000008410200000000c91040000000000006000000000000500000500c92010000000000003
| 7,181=>0x4110900000000121060000000085101000000000000300000000061020000000100102000000000000500000544c82000000000000005000000000610900000434c92000000000109101000000008010000000000000040000000000000000000000000800000000c910600000000401090000000109101000000010c10b00000515002020000000041109000000010010400000000c1109000000010d1000000000012100000000000a104000004100a20d00000000061020000000000004000000000e1030000000100103
| 7,182=>0x1210100000324c82000000000000004000005000a2020000000000004000000000a1000000000000006000000000000500000000000040000052440201000000000001200000000000120000000100105000000000210900000000c910600000000000040000000109100000000000000100000000c810b000000000000a00000000c510200000058402020000000000005000000010010400000000000040000000081100000000000a109000000010910b000000000a10b000000000a102000000000e10b000000000610d
| 7,183=>0x21030000000100104000000008510900000500c92020000031100202000000000610100000500c5201000000000e100000004250820000000000000040000000000004000000000a101000000010d10000000314c4201000000000610100000000061020000000012104000000480a2010000000000000000000010c10b000000000610100000000c9100000002148420200000000411090000051480201000000000a10b00000000000010000000081109000000000e10b000000000e1000000000000001000000000e106
| 7,184=>0xa10b000000010d10b000000008510200000000021020000000081104000000000000500000000c91060000000006109000000000000400000410c42000000000109101000000000e1030000050109200000000010c10200000000c910900000000c91010000030080201000005210d200000000000000e0000000100103000000000e1010000000084103000000000000b000000010c103000000000e101000000000000900000000121000000000000011000000000a1010000000012100000000000a10b0000000000004
| 7,185=>0x480a202000000000e10100000000000090000021100202000000000a104000000000000b00000000000170000000085109000000000e100000000000e10000000534842000000000000011000004000a20200000000000060000000085102000000000e102000000000000400000000c910100000500852020000000002109000000000a1030000005885202000000000e106000000000a1040000000000002000000000000500000000000170000000000000000000000000b000000000e10400000000000010000000081109
| 7,186=>0x10c103000000000001100000000c8106000000000a104000005348420100000000c910b00000314c42020000000000012000000000a1090000000084100000000000e100000000000a10600000425082000000001802209000005110d200000000000a100000000000a106000004100a200000000008510200000000c4101000005110d200000000010c10b000000000001300000000061010000000000001000000000a1000000042508200000000000a1020000001802202000000000a104000005150c2020000000085101
| 7,187=>0x130000041480209000000000a10d00000000c8101000000008010b000000001210b000000000e10b000000000e1010000000006102000000010810b00000000061010000000000014000000010910b00000001001030000004806202000000000a10200000314c42020000000000019000000000e10b00000000121040000000000006000000000a102000000000000500000000c810200000524c4201000000000000b000000000a10200000000000040000000000009000000010810b00000000061090000000000007
| 7,188=>0x510c920200000000061020000004806201000000000e101000000000a10200000000061020000000006101000000000a10200000500c92010000000000007000000000a100000004350420000000000c910200000000000170000053500202000000000e10b000004350420000000038022000000000000007000000000000b00000001051010000000000004000000000000100000000c910000000000c510200000000061020000000000006000000000a1020000052500200000000000000600000525002000000000012100
| 7,189=>0x10010600000000061000000000000000000000000001b0000000108104000004000e202000000000a100000000000e104000000000610100000000021090000000012100000000000a1000000000081109000000000e10b000000000a10100000314c4201000000000210b00000000811000000000006109000000000000a000000000e10b000000000a100000000000002000000000c8103000000000000b000000000a103000000000610400000000c9104000005000a20100000000061010000051500202000000000a100
| 7,190=>0xc4105000000010c10600000000061010000000040109000000008110900000000000060000000100104000000000000e000000010910100000001001050000053484202000000008510100000000c41060000000081109000000000a10400000000000090000000000003000000000e100000000000a10300000000021040000000000017000000000000b0000021100202000000000610200000000c51010000000000004000000010410b00000510c9200000000000610400000510c920000000000c9100000000010c10b
| 7,191=>0x40000000000017000000000a102000000000000600000000000130000000012100000000000e100000005000a2010000000041109000000000000800000000061010000021484202000000000000200000000c9101000000000610100000300402010000000000006000000000610200000000061010000000012100000004350c200000000000000e000000000e101000005000a20200000000c9106000005250020200000000c4100000000000a10b0000000100103000000000210900000324c02010000000000003
| 7,192=>0x2802202000000008010300000424c420d000000000000100000000c9104000000000001c0000000012101000000000210b0000000085101000000000e10b0000000002109000000000e1040000000000012000000000a10100000000000020000000000005000000000610100000000c4103000000000001400000000c011700000000021030000050085201000000010010300000500c92020000031100202000000000a1010000000012100000000010d10b0000000006102000000010d10b000000000a1020000000000006
| 7,193=>0x3000000000e100000000000000e000004000a202000000380a2010000000000004000005008520200000000121060000000000005000000008510900000000021090000000006101000004000a202000000010910b00000000c910000000000c91000000005900202000000000210000000000c910100000000c41010000000000006000000000001a000000000a10b0000000006102000000000000d0000000081109000000380220000000000c910200000000c910100000000c410100000000061020000000000003
| 7,194=>0x480a20200000000000080000000006100000000000a101000000000000800000000851010000040006202000000000a106000000000a100000000000000200000000061090000053085202000000000a10000000000061060000000006101000000000e1000000030080201000000000a10000000000061040000042508200000000000a1060000001802202000000000000e000005150c20200000000851020000000085102000005008520200000514c8201000000008510900000324852010000000002100000000000e10b
| 7,195=>0x324c8200000000010c103000005100e200000000000e102000005150c2010000000000006000000000000b000000000610b00000000c5109000000010910b000000000610900000000000100000000006101000000000a10b0000000100105000000000a104000000000001c0000000006101000000000610100000000061010000000000005000000000000800000000021000000050109200000000008510d000000000a101000000380a2020000000000003000000000a102000000008510100000314c420200000000c1109
| 7,196=>0xc5102000000000000600000000c910b00000000c810100000000c9109000000000e10100000000000020000000006101000000000e109000000008510100000000c110900000000c5101000000000000900000000c4100000000000000500000000c91040000000000003000000000610400000000411090000000000005000000000001f000000000610200000000c4101
| 8,0=>0xa1000000000002102000000000000600000000000110000000000002000000000000600000000000010000000000002000000000000200000001001020000000000001000000000e101000000000e10900000000801000000000000001000000000001c00000000c0102000000000a1020000000006101000000000e10d00000001041020000000000009000000000a10100000001041010000000000004000000000000100000000c4102000000000000100000000c8102000000010d10000000000000060000000080101
| 8,1=>0xa1010000000084102000000000000d0000000000011000000008510100000000c5102000000000000100000000000040000000040102000000010c1010000000040101000000000e10000000000c8102000000000e100000000010d100000000000000000000000000000000000000000000000000000400000000000010000000000001000000010810200000001041000000000000002000000000000400000000000060000000000003000000000610d0000000000004000000001210000000000000030000000000007
| 8,2=>0xb0000000000003000000010810000000000000050000000000001000000000000900000000c81020000000108102000000000000400000000000010000000000004000000010410200000000000070000000000003000000000000600000000000010000000000003000000000000100000000c91000000000000017000000000610d0000000000005000000000e102000000000000b00000000000030000000000001000000000000000000000000070000000084100000000000000300000000000090000000000001
| 8,3=>0x10810200000000000000000000000001000000000000100000000000090000000000006000000000000b000000000e1000000000000002000000000a1090000000000000000000000000400000000801000000000080100000000010810000000000851020000000000001000000000000000000000c5102000000000000b00000000000010000000000003000000000000600000000000020000000000009000000000000b000000000e10000000000000070000000000002000000000000b00000000c81010000000000003
| 8,4=>0xc81000000000000005000000000000400000000c5101000000000000100000000000070000000000017000000004010100000000000010000000000002000000000000600000000c5102000000000000200000000000060000000000002000000000a10200000000c810100000000021090000000000006000000000e10100000000c01000000000000006000000000a101000000010c1020000000000001000000000e1020000000108101000000000000300000000c9102000000001210000000000121000000000000000
| 8,5=>0x108101000000000210900000000000020000000080102000000000000000000000000000000000040101000000000000000000000000060000000000000000000000000400000000c810000000000c910000000000c9100000000010c1020000000000002000000000e1000000000000000000000000000100000000000000000000012101000000008410000000000841000000000000006000000000000d000000010810000000000000000000000000006000000000000b00000000000090000000000004000000000e100
| 8,6=>0x200000000c8102000000000000b00000000000040000000040102000000010010200000000000020000000000002000000010810200000000c810d000000000000b00000000c5101000000000000000000000000030000000000004000000000000300000000000010000000000006000000000000b0000000000003000000000210000000000000090000000000005000000000000b0000000000002000000000000b000000000000200000000000090000000085101000000000000300000000c91020000000000000
| 8,7=>0x400000000c010000000000c0100000000000e100000000000000100000000061010000000000002000000000000b0000000000001000000000000600000000000000000000012100000000000000000000000c91010000000000003000000000000e000000000000900000000c8100000000000e1020000000000002000000001210200000000c9102000000000000000000000c0101000000000000500000000000000000000000009000000010010200000000c0100000000000210000000000000030000000080100
| 8,8=>0x3000000000e101000000000000400000000000010000000000005000000000000000000000000000000000085102000000000000000000000c010100000000c510d000000008410000000001001020000000000002000000000000d00000000000020000000000003000000000e1000000000000000000000000000100000000000040000000000004000000000000b000000000a1020000000000000000000000000100000000c4102000000000000000000000000060000000000009000000000000000000000c9102
| 8,9=>0x2000000000210100000000000010000000006101000000000e10000000000000010000000000000000000001210100000000000090000000000001000000000000400000000000040000000000002000000000000b00000000000040000000000003000000000000300000000121000000000000009000000000000000000000000000000000100102000000000000b000000000001700000000000040000000000001000000000000500000000000000000000000000000000000610100000000c91010000000000000
| 8,10=>0x50000000000017000000000000200000000000020000000000006000000000e1020000000000001000000000000700000000801000000000012100000000008410900000000c410000000000021000000000000003000000010010200000000000030000000006100000000000a1000000000084102000000000e100000000000a1020000000000000000000000000d0000000080100000000000000500000000801010000000000003000000000000b00000000000000000000000001000000000000400000000c4102
| 8,11=>0x100000000000060000000000001000000000000200000000c4109000000000001c0000000084100000000000000d0000000100102000000000a10100000000000030000000006102000000000a10000000000000040000000000002000000000a10200000000c410100000000000000000000000003000000000000300000000c4102000000001210000000000c910d0000000000005000000000000300000000000000000000006101000000008010200000000000030000000104102000000000000b0000000000009
| 8,12=>0x100000000121000000000000006000000001210000000000000060000000012100000000010c1020000000104102000000000000000000000c910000000000000000000000000006000000000000b0000000000003000000000000200000000121020000000081109000000000000600000000841000000000000004000000000000400000000000000000000080100000000000000100000000000060000000000003000000000000400000000000040000000006100000000010010200000000c91000000000084102
| 8,13=>0x100000000061000000000006100000000000a100000000000a100000000000000600000000021020000000000001000000000000d00000000841010000000000003000000000000300000001001000000000000001000000000a10100000000000020000000084102000000000001c0000000000007000000000e101000000000000200000000000030000000000000000000000e10200000000c4101000000000a1020000000006102000000000000200000000000010000000000006
| 8,14=>0x40000000085109000000000000300000000c0100000000000000300000000c0102000000000a1020000000000002000000010c1020000000000001000000000000400000000c9100000000000000f00000000801010000000104101000000000000000000000c010200000000c0100000000000001c0000000000002000000000000600000000000060000000084100000000000210100000001041020000000006101000000000000300000000c410000000000c4100000000000000400000000000030000000000002
| 8,15=>0x30000000104101000000010c10200000000000000000000000003000000000e1020000000000002000000000000000000000c81010000000000000000000000000b000000000000b00000000000000000000000004000000000000b0000000000006000000000a10d000000000610100000000000010000000000004000000000000b0000000040102000000000000000000000000020000000000000000000000000600000000c410d000000000000b00000000841010000000000001000000000a100000000000a100
| 8,16=>0x30000000100100000000000610200000001001000000000002100000000000000300000000c0101000000000000b0000000000004000000000001700000000c010000000000000000000000000000000000010810100000000000040000000000004000000000a10100000000000030000000000005000000010c1000000000000002000000000a1020000000000009000000010c101000000000e102000000000001c000000000000300000000000060000000000009000000000000200000000000060000000000000
| 8,17=>0x9000000000000b00000000000040000000109100000000000000300000000c51010000000000000000000010c10100000000061020000000000004000000000000000000000c81020000000000004000000000210000000000000000000000000000000000000e1020000000000000000000000000b00000000000110000000000009000000008410d0000000000001000000008510200000000000030000000000005000000000000200000000000030000000108101000000000000000000000000020000000040102
| 8,18=>0x8510200000000801090000000000003000000010810200000001001020000000000006000000000e1020000000000006000000000000b0000000000002000000000000b0000000000006000000000000b0000000000003000000000000100000000000010000000000009000000010c1010000000000017000000000000b000000004010200000000061020000000109100000000010410100000000000000000000000000000000000001700000000000030000000000009000000000a101000000000000b0000000000001
| 8,19=>0x50000000000002000000000a10d00000000c0102000000000000400000000c81010000000000001000000001210000000000c01010000000000000000000000000b000000010c100000000010c100000000000000700000000c510200000000000030000000080102000000000000100000000000010000000000002000000000000300000000000050000000012100000000000000b000000000610900000000000070000000040102000000000210000000000000040000000000003000000000e1010000000006102
| 8,20=>0x1210200000000000010000000000004000000000a10000000000801020000000000004000000010d100000000000e10100000000851010000000000003000000000000300000001001020000000000009000000008510200000000000060000000104100000000008510200000000c4100000000000000d00000000401010000000000009000000000000300000000c9101000000000000d0000000000006000000000000100000000000040000000006100000000000000d000000000a1000000000000002
| 8,21=>0x2102000000000000600000000c5101000000000e10100000000c510100000000000090000000040101000000000000d00000000c0109000000000000200000000000060000000000002000000000000d00000001091000000000109100000000000000600000000121000000000000004000000000a1000000000108101000000008010200000000000090000000000004000000008410100000000841020000000000001000000004010900000000c41000000000000004000000000000000000000000020000000000000
| 8,22=>0x100100000000000001c00000000000040000000000006000000000000b00000000000060000000000003000000000000500000000000040000000000002000000000000600000000c81020000000000009000000000000b0000000000001000000000e10d0000000000002000000001210200000000c4100000000008010200000000061000000000000003000000000a100000000000000300000000000090000000000004000000000000200000001001020000000085101000000000a10000000000c9102000000000000d
| 8,23=>0x10d10000000000000020000000100100000000010c10000000000000020000000000005000000000000100000000121020000000000002000000010010000000000000040000000006109000000000000600000001041000000000104100000000010410000000000021020000000000004000000000a100000000000000400000000000010000000000001000000000000400000000c81090000000100102000000000000b0000000000007000000000000300000000000020000000000004000000000000b000000000000b
| 8,24=>0xc510200000000c4102000000000000500000000000060000000000003000000000000200000000000030000000000001000000000000100000001081000000000000002000000000000900000000c910100000000000040000000000005000000000e1020000000000002000000000a1010000000000001000000000000900000000000050000000000000000000000000b000000008510d000000000000100000000000020000000012101000000000000100000000c010100000000c41010000000108102000000010d100
| 8,25=>0x1000000001210100000000000040000000000005000000000000000000000000000000000100100000000010410000000000000000000000000004000000000000200000000000000000000000009000000000001700000000000010000000000001000000000610200000000000040000000085101000000000000300000000000110000000000006000000000000000000000000000000000002102000000000000400000000c41010000000000006000000000000b0000000000002000000000e100000000000a102
| 8,26=>0x4000000000000b000000000610200000000000010000000000001000000000a1090000000000003000000010010200000000000000000000000003000000000000900000000c5102000000000000600000000000040000000000009000000000a102000000000000100000000000020000000084101000000000e10200000000000020000000000002000000000000000000000000010000000000005000000000000b00000000c4102000000010c100000000000000100000001081000000000000006000000000000b
| 8,27=>0x20000000000006000000000e10100000000000030000000000017000000000000b0000000000004000000000e102000000000000000000000000000000000000001000000000000400000000000000000000000000000000000000600000000c9102000000000000b00000000000020000000000017000000000000100000000000010000000000001000000000610200000001041010000000000002000000000000000000000000060000000000000000000000000100000000c81000000000000002000000010c100
| 8,28=>0x200000000061010000000000000000000000000900000000c010200000000c410100000000061020000000006102000000010c100000000000e100000000000e100000000000000b000000000000200000000c81010000000000007000000000000500000000841020000000000001000000010810000000001081000000000041109000000000000000000000000030000000109100000000000000000000000000070000000000006000000000000b0000000000003000000010d1000000000000009
| 8,29=>0x9000000000e100000000000a102000000000000b000000000000b00000000000060000000000003000000000e10100000000000030000000000000000000000000b0000000000009000000000000400000000000000000000000009000000010010200000000000090000000000004000000000a101000000000000100000000000010000000104102000000000000b00000000c410000000000000060000000080101000000010c1010000000000009000000000a10100000001091000000000002101
| 8,30=>0x109100000000000000100000000000020000000002101000000000000d00000000c0102000000000610100000000000040000000104100000000000000d00000000c810000000000c810000000000000020000000000002000000000000d000000000000b000000000610100000000c9101000000000000000000000c910000000000000020000000000004000000000000b000000000000600000000000030000000000009000000000610200000000000040000000000003000000000000000000000000000000000000006
| 8,31=>0x90000000000000000000000000b000000000000000000000000000000000000000000000000a10200000000c81000000000104100000000000a100000000000000b00000000000090000000000006000000000000b0000000000006000000010c102000000000e101000000000000b0000000084101000000010d1000000000000007000000000000a000000000000400000000801010000000012100
| 9,0=>0xd0000000000001000000000000100000000000020000000000002000000000000200000000000000000000000000000000000000000000000000020000000000001000000000000000000000000000000000000002000000000000000000000000010000000000009
| _,_=>0
def cA (s i : Nat):=fld (CH s (i/64)) 32 (i%64)
def ciH (s h : Nat):=bsr (cA s) h 15 0 (CN s)
def cC (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint&&&255 with
  | 0=>cCE dD34 rD34 8 s ws hint
  | 1=>cCE dD29 rD29 8 s ws hint
  | 2=>cCE dD30 rD30 8 s ws hint
  | 3=>cCE dD26 rD26 7 s ws hint
  | 4=>cCE dD33 rD33 7 s ws hint
  | 5=>cCE dD27 rD27 6 s ws hint
  | 6=>cCE dD25 rD25 7 s ws hint
  | 7=>cCE dD16 rD16 5 s ws hint
  | 8=>cCE dD31 rD31 5 s ws hint
  | 9=>cCE dD20 rD20 7 s ws hint
  | 10=>cCE dD14 rD14 5 s ws hint
  | 11=>cCE dD24 rD24 7 s ws hint
  | 12=>cCE dD18 rD18 5 s ws hint
  | 13=>cCE dD22 rD22 7 s ws hint
  | 14=>cCE dD15 rD15 5 s ws hint
  | 15=>cCE dD17 rD17 5 s ws hint
  | 16=>cCE dD11 rD11 4 s ws hint
  | 17=>cCE dD4 rD4 5 s ws hint
  | 18=>cCE dD19 rD19 5 s ws hint
  | 19=>cCE dD28 rD28 6 s ws hint
  | 20=>cCE dD32 rD32 5 s ws hint
  | 21=>cCE dD9 rD9 5 s ws hint
  | 22=>cCE dD10 rD10 5 s ws hint
  | 23=>cCE dD12 rD12 5 s ws hint
  | 24=>cCE dD13 rD13 5 s ws hint
  | 25=>cCE dD7 rD7 4 s ws hint
  | 26=>cCE dD2 rD2 4 s ws hint
  | 27=>cCE dD6 rD6 4 s ws hint
  | 28=>cCE dD0 rD0 5 s ws hint
  | 29=>cCE dD21 rD21 5 s ws hint
  | 30=>cCE dD8 rD8 5 s ws hint
  | 31=>cCE dD23 rD23 5 s ws hint
  | 32=>cCE dD3 rD3 4 s ws hint
  | _=>false
def cH (s h : Nat) (ws : List Nat):=let i:=ciH s h; decide (i < CN s) && (cA s i==h) && cC s ws (fld (CV s (i/32)) 52 (i%32))
def sy : List (List (Nat × Nat)):=[]
def ori (zs : List Nat):=pMn 1 zs sy zs (hk 1 zs)
def Z (s : Nat):=bar dom_63 (goal_63&&&dom_63) prs r1g r2g mG SD SS NN hA iH ori 1 p6 cH s
theorem z4 : ∀ i,0 ≤ i → i < 3 → Z 4 i = true:=sOk (by decide +kernel : span (Z 4) 3 0 = true)
theorem z5 : ∀ i,0 ≤ i → i < 28 → Z 5 i = true:=sOk (by decide +kernel : span (Z 5) 28 0 = true)
theorem z6_0 : ∀ i,0 ≤ i → i < 64 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 64 0 = true)
theorem z6_64 : ∀ i,64 ≤ i → i < 128 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 64 64 = true)
theorem z6_128 : ∀ i,128 ≤ i → i < 192 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 64 128 = true)
theorem z6_192 : ∀ i,192 ≤ i → i < 216 → Z 6 i = true:=sOk (by decide +kernel : span (Z 6) 24 192 = true)
theorem z6 : ∀ i,0 ≤ i → i < 216 → Z 6 i = true:=(rSp (rSp z6_0 z6_64) (rSp z6_128 z6_192))
theorem z7_0 : ∀ i,0 ≤ i → i < 64 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 0 = true)
theorem z7_64 : ∀ i,64 ≤ i → i < 128 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 64 = true)
theorem z7_128 : ∀ i,128 ≤ i → i < 192 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 128 = true)
theorem z7_192 : ∀ i,192 ≤ i → i < 256 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 192 = true)
theorem z7_256 : ∀ i,256 ≤ i → i < 320 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 256 = true)
theorem z7_320 : ∀ i,320 ≤ i → i < 384 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 320 = true)
theorem z7_384 : ∀ i,384 ≤ i → i < 448 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 64 384 = true)
theorem z7_448 : ∀ i,448 ≤ i → i < 505 → Z 7 i = true:=sOk (by decide +kernel : span (Z 7) 57 448 = true)
theorem z7 : ∀ i,0 ≤ i → i < 505 → Z 7 i = true:=(rSp (rSp (rSp z7_0 z7_64) (rSp z7_128 z7_192)) (rSp (rSp z7_256 z7_320) (rSp z7_384 z7_448)))
theorem z8_0 : ∀ i,0 ≤ i → i < 64 → Z 8 i = true:=sOk (by decide +kernel : span (Z 8) 64 0 = true)
theorem z8_64 : ∀ i,64 ≤ i → i < 128 → Z 8 i = true:=sOk (by decide +kernel : span (Z 8) 64 64 = true)
theorem z8_128 : ∀ i,128 ≤ i → i < 192 → Z 8 i = true:=sOk (by decide +kernel : span (Z 8) 64 128 = true)
theorem z8_192 : ∀ i,192 ≤ i → i < 219 → Z 8 i = true:=sOk (by decide +kernel : span (Z 8) 27 192 = true)
theorem z8 : ∀ i,0 ≤ i → i < 219 → Z 8 i = true:=(rSp (rSp z8_0 z8_64) (rSp z8_128 z8_192))
theorem z9 : ∀ i,0 ≤ i → i < 27 → Z 9 i = true:=sOk (by decide +kernel : span (Z 9) 27 0 = true)
theorem z10 : ∀ i,0 ≤ i → i < 1 → Z 10 i = true:=sOk (by decide +kernel : span (Z 10) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rC : span (fun s=>scr dom_63 (goal_63&&&dom_63) s p6 xsM || cH s (hk 1 (ori xsM)) (ori xsM) || found SS NN (fun s zs=>iH s (hk 1 zs)) s (ori xsM)) 6 5 = true:=by decide +kernel
theorem pF : ∀ zs ∈ xsM.sublists,zs ≠ xsM → uCv prs zs = false:=by decide +kernel
theorem nC : Lower dom_63 roots_63 goal_63 11:=by
  refine dNC dom_63 goal_63 roots_63 11 10 5 prs r1g r2g mG SD SS NN hA iH sy 1 p6 cH (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by omega) (by omega) rfl rfl (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ rC pF
  · intro s j; exact gWe 8 144 wA p1A p2A r1g r2g wdok _ _
  · intro u ys h; unfold cH at h; simp only [Bool.and_eq_true] at h; have hc:=h.2; unfold cC at hc
    split at hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD34 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD29 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD30 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD26 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD33 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD27 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD25 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD16 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD31 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD20 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD14 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD24 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD18 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD22 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD15 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD17 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD11 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD4 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD19 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD28 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD32 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD9 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD10 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD12 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD13 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD7 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD2 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD6 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD0 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD21 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD8 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD23 _ hc
    · exact cCEs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lD3 _ hc
    · contradiction
  · intro s hs; interval_cases s
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun _ h=>(Nat.not_lt_zero _ h).elim
    · exact fun i hi=>z4 i (Nat.zero_le i) hi
    · exact fun i hi=>z5 i (Nat.zero_le i) hi
    · exact fun i hi=>z6 i (Nat.zero_le i) hi
    · exact fun i hi=>z7 i (Nat.zero_le i) hi
    · exact fun i hi=>z8 i (Nat.zero_le i) hi
    · exact fun i hi=>z9 i (Nat.zero_le i) hi
    · exact fun i hi=>z10 i (Nat.zero_le i) hi
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11:=S_63.nC
def pt6 (r : Nat) : Fin 6 → Bool:=fun i=>r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64,roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val):=by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64,dom_63.testBit r.val = true:=by decide +kernel
theorem l2c (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64,T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ,HasCircuitSize 6 f t → lb ≤ t:=by
  rintro t ⟨C,hfan,hsz,hev⟩
  have hsup0 : ∀ v ∈ roots_63,Avail mask256 roots_63 v:=fun v hv=>Or.inr ⟨v,hv,rfl⟩
  obtain ⟨p,bank,hp,hr,hsup⟩:=eNr C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out:=(execN C.gates roots_63).getD C.output 0
  have hout : out&&&dom_63 = T&&&dom_63:=by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r,hlt⟩,Bool.and_true,Bool.and_true]
      have h1:=eNb C.gates roots_63 r (by omega) (fun g hg=>(hfan g hg).1)
      have h2:=congrArg (fun l=>l.getD C.output false) h1
      rw [roots_63_bits ⟨r,hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r:=by
        simp only [out,List.getD_eq_getElem?_getD,List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none=>simp | some v=>rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r,hlt⟩).symm)
    · have hd : dom_63.testBit r = false:=by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64:=by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd,Bool.and_false,Bool.and_false]
  have hav_out : Avail mask256 bank out:=by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63&&&mask256 = dom_63:=by decide
  have hm256 : mask256&&&mask256 = mask256:=by decide
  have houtm : (out&&&mask256)&&&dom_63 = T&&&dom_63:=by
    rw [Nat.and_assoc,Nat.and_comm mask256 dom_63,hd63,hout]
  have hnc_m : ¬ IsConst dom_63 (out&&&mask256):=fun hc=>hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out:=fun hc=>hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1,Nat.and_comm,hd63]))
  obtain ⟨s,ws,hs,_,hws,hrun⟩:=r2r hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws,Avail dom_63 roots_63 w:=fun w hw=>by
    obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u,hu,by rw [Nat.and_assoc,Nat.and_comm mask256 dom_63,hd63]⟩
  obtain ⟨q,next,hq,hav_q,hqp⟩:=ctr hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL:=hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t:=hsz
  omega
  theorem l6 : ∀ t : ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool=>(17215267552513548288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
    l2c _ goal_63 11 (by decide +kernel) (by unfold IsConst; decide) low_63
  def wit11 : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and,[0,5]⟩,⟨.or,[3,6]⟩,⟨.and,[3,6]⟩,⟨.and,[1,4]⟩,⟨.or,[8,9]⟩,⟨.or,[4,7]⟩,⟨.and,[7,10]⟩,⟨.or,[0,1]⟩,⟨.and,[11,13]⟩,⟨.and,[2,14]⟩,⟨.or,[12,15]⟩],16⟩
  theorem wit11_mono : PEqualNP.MetaComplexity.Monotone2 wit11:=by
    intro g hg
    simp [wit11] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp,by decide⟩
  theorem wit11_eval : ∀ x : Fin 6 → Bool,
      wit11.eval (List.ofFn x) =
        Nat.testBit (4008241824 * 2 ^ 32 + 3974160384) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0):=by
    decide +kernel
end PEqualNP.Outside.L_meta_85883
theorem PEqualNP.Outside.L_meta_85883 : (∀ s : ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool=>Nat.testBit (4008241824 * 2 ^ 32 + 3974160384) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3974160384) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)):=by
  intro s hs
  have h11 : 11 ≤ s:=PEqualNP.Outside.L_meta_85883.l6 s (by simpa only [show (17215267552513548288 : ℕ) = 4008241824 * 2 ^ 32 + 3974160384 from rfl,PEqualNP.MetaComplexity.tableIndex] using hs)
  exact ⟨PEqualNP.Outside.L_meta_85883.wit11,PEqualNP.Outside.L_meta_85883.wit11_mono,h11,PEqualNP.Outside.L_meta_85883.wit11_eval⟩
