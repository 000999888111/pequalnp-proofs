import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_64221
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 25 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 25):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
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
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b
  · simp [kept]
  · simp [kept,List.countP_cons]
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_false (d w:Nat) : nrmD false d w = w&&&d := rfl
theorem nrmD_and_d_false (d w:Nat) : nrmD false d (w&&&d) = nrmD false d w := by
  simp [nrmD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff_false (d w:Nat) :
    (nrmD false d w ≠ 0 ∧ nrmD false d w ≠ d) ↔ ¬ IsConst d w := by
  simp [nrmD,IsConst,not_or]
theorem nrmD_opD_false (d:Nat) (op:Nat) (hop : allowedB false op = true) (a b:Nat) :
    ∃ op',allowedB false op' = true ∧
      nrmD false d (opD d op a b) = opD d op' (nrmD false d a) (nrmD false d b) := by
  rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨0,rfl,by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
      cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
  · exact ⟨1,rfl,by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
      simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
      cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
  · contradiction
  · contradiction
theorem avail_nrm_mem_false {d:Nat} {b:List Nat} {w:Nat} (h : Avail false d b w) (hnc : ¬ IsConst d w) :
    nrmD false d w ∈ b.map (nrmD false d) := by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,_,_⟩
  · exact absurd hc hnc
  · exact List.mem_map.2 ⟨v,hv,by simp [nrmD,he]⟩
  · contradiction
theorem perm_erase_two {α : Type} [DecidableEq α] {rest:List α} {a' c' : α}
    (hnd : rest.Nodup) (hne : a' ≠ c') :
    rest.Perm (kept (decide (a' ∈ rest)) a' (kept (decide (c' ∈ rest)) c' ((rest.erase a').erase c'))) := by
  refine (List.perm_ext_iff_of_nodup hnd (nodup_kept _ a' _ (nodup_kept _ c' _ ((hnd.erase a').erase c')
    ((hnd.erase a').not_mem_erase)) (by
      rw [mem_kept]; rintro (⟨_,h⟩ | h)
      · exact hne h
      · exact hnd.not_mem_erase (List.mem_of_mem_erase h)))).2 ?_
  intro x
  rw [mem_kept,mem_kept,(hnd.erase a').mem_erase_iff,hnd.mem_erase_iff]
  by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;> simp_all
theorem pull_two_false {d Y k ws} (hd : d&&&mask256 = d)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD false d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB false op = true)
    (ha : Avail false d b a) (hc : Avail false d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD false d (opD d op a c) :: b.map (nrmD false d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD false d)) ∧ RunD false d Y k' ws' := by
  set z:=nrmD false d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD false d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD_false d op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff_false d _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨hu,_⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD false d c:=by dsimp only [z]; rw [← nrmD_and_d_false d (opD d op a c),ec,nrmD_and_d_false]
          exact hzb (hz_eq ▸ avail_nrm_mem_false hc hcn)
        · contradiction
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff_false d _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨hu,_⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD false d a:=by
            dsimp only [z]; rw [← nrmD_and_d_false d (opD d op a c),hcm,ea,nrmD_and_d_false]
          exact hzb (hz_eq ▸ avail_nrm_mem_false ha ha_nc)
        · contradiction
      set a':=nrmD false d a
      set c':=nrmD false d c
      have ha'_mem : a' ∈ b.map (nrmD false d):=avail_nrm_mem_false ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD false d):=avail_nrm_mem_false hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff_false d a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff_false d c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨hu,_⟩ | ⟨hu,_⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask false d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask false d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · contradiction
          · contradiction
        have hez' : z = opD d op' a' a':=by rw [← heq] at hez; exact hez
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD false d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD false d Y k (opD d op' a' c' :: rest):=by rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=fun hm=>hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)):=perm_erase_two hrest_nd hne_ac
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD false d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup:=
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
theorem reach_to_run_aux_false {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hr:NatReach false d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD false d)) → RunD false d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD false d)) ∧ RunD false d Y k' ws' := by
  induction p generalizing bank with
  | zero => intro Y k ws hnd hprop hsub hrun; subst hr; exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD false d (opD d op a c) :: b.map (nrmD false d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two_false hd hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run_false {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hnc : ¬ IsConst d T) (hr:NatReach false d roots p bank) (ha : Avail false d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD false d (T&&&d) s ws := by
  have hTmem : T&&&d ∈ bank.map (nrmD false d):=avail_nrm_mem_false ha hnc
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD false d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux_false hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem lower_base {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} (h : availB u d roots T = false) :
    Lower u d roots T 1:=by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht:=(availB_iff u d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p=>omega
def moveBits (tag d w:Nat):Nat :=
  ((w&&&tag) <<< d)|||((w >>> d)&&&tag) |||
    (w^^^((w&&&tag)|||(w&&&(tag <<< d))))
theorem moved (tag d i w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) (a b:Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a^^^b) = (moveBits tag d a^^^moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms:List (Nat × Nat)) (w:Nat):Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def moveOK256 (p:Nat × Nat):Bool :=
  (p.1&&&(p.1 <<< p.2)==0)&&(moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b,applyMoves ms (a&&&b) = applyMoves ms a&&&applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a|||b) = applyMoves ms a|||applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a^^^b) = applyMoves ms a^^^applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v:Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_opD (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd : applyMoves ms d2 = d1) (op a b:Nat) :
    applyMoves ms (opD d2 op a b) = opD d1 op (applyMoves ms a) (applyMoves ms b):=by
  obtain ⟨hand,hor,hxor,_,h256⟩:=applyMoves_hom ms hok
  unfold opD; split_ifs <;> simp only [andD,orD,negD,hand,hor,hxor,h256,hd]
theorem applyMoves_runD {u d Y s} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD u d Y s ws) :
    RunD u d Y s (ws.map (applyMoves ms)):=by
  obtain ⟨_,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have eop:=applyMoves_opD ms hok hd op a b
    have e1 : (opD d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opD d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves {u:Bool} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2:List Nat} (hroots : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank},NatReach u d2 roots2 p bank →
      ∃ bank',NatReach u d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail u d1 bank' (applyMoves ms v):=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail u d1 b' (applyMoves ms v)) →
      Avail u d2 b w → Avail u d1 b' (applyMoves ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : applyMoves ms v&&&d1 = applyMoves ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
    · have hve : applyMoves ms v&&&d1 = negD d1 (applyMoves ms w)&&&d1:=by
        rw [← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
      have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
      exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    obtain ⟨b',hrb',hbb⟩:=ih hrb
    have ha':=hav hbb ha; have hc':=hav hbb hc
    refine ⟨opD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b',applyMoves ms a,applyMoves ms c,op,hop,rfl,hrb',ha',hc'⟩,?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr (Or.inl ⟨opD d1 op (applyMoves ms a) (applyMoves ms c),List.mem_cons_self,by
        rw [applyMoves_opD ms hok hd]⟩)
    · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {u:Bool} {d1 d2 T1 T2 L:Nat} {roots1 roots2:List Nat}
    (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r=>availB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower u d1 roots1 T1 L) : Lower u d2 roots2 T2 L:=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r):=fun r hr =>
    (availB_iff u _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : applyMoves ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
  · have hve : applyMoves ms v&&&d1 = negD d1 T1&&&d1:=by
      rw [← hT,← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
    have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
    exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
def pairOK (d T:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&(T.testBit p.1 != T.testBit p.2)
def essOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  pairOK d T p&&roots.all (fun v=>(v==a)||(v.testBit p.1==v.testBit p.2))
theorem countP_ge_sublist (p:Nat → Bool) {xs ys:List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs,a ∈ ys) (hall : ∀ a ∈ xs,p a = true) :
    xs.length ≤ ys.countP p:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih =>
    have ⟨hna,hnd'⟩:=List.nodup_cons.1 hnd
    have ham : a ∈ ys:=hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a):=List.perm_cons_erase ham
    rw [hperm.countP_eq,List.countP_cons,hall a List.mem_cons_self]
    have ih':=ih hnd' (fun x hx=>by
      have hne : x ≠ a:=fun e=>hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx=>hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true,List.length_cons]
    omega
def essMonoOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&!T.testBit p.1&&T.testBit p.2 &&
    !a.testBit p.1&&a.testBit p.2 &&
    roots.all (fun v=>(v==a)||(!(!v.testBit p.1&&v.testBit p.2)))
theorem lower_slice_false {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB false dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essMonoOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower false dSub rootsSub TSub L) :
    Lower false d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run_false hd hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail false dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff false _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail false dSub next TSub:=avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essMonoOK,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨⟨⟨⟨hr1,hr2⟩,ht1⟩,ht2⟩,ha1⟩,ha2⟩,hiso⟩:=hok
    by_contra hnot
    have hle_t : (T&&&d).testBit r2 ≤ (T&&&d).testBit r1:=by
      apply runD_bits_le_mono hrun r2 r1 hr2 hr1
      intro w hw
      rcases hiso w (hws_sub w hw) with rfl | hnw
      · exact absurd hw hnot
      · cases hw1 : w.testBit r1 <;> cases hw2 : w.testBit r2 <;> simp_all
    rw [ht1,ht2] at hle_t
    exact absurd hle_t (by decide)
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok; exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_false {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essMonoOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower false d roots T (singles.length - 1) := by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run_false hd hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essMonoOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hr1,hr2⟩,ht1⟩,ht2⟩,_⟩,_⟩,hiso⟩:=hok
    by_contra hnot
    have hle_t : (T&&&d).testBit r2 ≤ (T&&&d).testBit r1:=by
      apply runD_bits_le_mono hrun r2 r1 hr2 hr1
      intro w hw
      rcases hiso w (hws_sub w hw) with rfl | hnw
      · exact absurd hw hnot
      · cases hw1 : w.testBit r1 <;> cases hw2 : w.testBit r2 <;> simp_all
    rw [ht1,ht2] at hle_t
    exact absurd hle_t (by decide)
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
def availM (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  if m==0||m==d then true else bank.any (fun v=>v==m)
theorem avail_of_availM {bank pool:List Nat} {d:Nat}
    (hsup : ∀ v ∈ pool,Avail false d bank v ∧ v&&&d = v) {w:Nat}
    (hb : availM d pool w = true) : Avail false d bank w := by
  unfold availM at hb; dsimp only at hb
  split at hb
  · rename_i hc; simp only [Bool.or_eq_true,beq_iff_eq] at hc; exact Or.inl hc
  · rw [List.any_eq_true] at hb; obtain ⟨v,hv,he⟩:=hb
    rw [beq_iff_eq] at he; obtain ⟨hav,hvm⟩:=hsup v hv
    exact avail_of_eq (hvm.trans he) hav
def stepOp (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB false g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availM d st.2 om then st
    else if availM d st.2 g.2.1&&availM d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem stepOp_sound {d:Nat} {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach false d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail false d bank v ∧ v&&&d = v) :
    ∃ bank',NatReach false d roots (stepOp d st g).1 bank' ∧ ∀ v ∈ (stepOp d st g).2,Avail false d bank' v ∧ v&&&d = v := by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab; simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availM hsup hab.1
        have hb:=avail_of_availM hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv; rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩),opD_mask_self d g.1 g.2.1 g.2.2⟩
        · exact ⟨avail_cons _ _ (hsup v hv).1,(hsup v hv).2⟩
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {d:Nat} {roots:List Nat} (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach false d roots st.1 bank → (∀ v ∈ st.2,Avail false d bank v ∧ v&&&d = v) →
      ∃ bank',NatReach false d roots (runOps d st ops).1 bank' ∧ ∀ v ∈ (runOps d st ops).2,Avail false d bank' v ∧ v&&&d = v := by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound st g hr hsup
    exact ih (stepOp d st g) bank1 hr1 hsup1
def checkPool (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availM dSub st.2)
def checkPoolG (dSub LSub s:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat) (ws:List Nat):Bool :=
  let c:=ws.countP (isConstB dSub)
  if decide (s + st.1 < LSub + c) then
    let st':=stepOp dSub st g
    decide (s + st'.1 < LSub + c)&&ws.all (availM dSub st'.2)
  else false
theorem checkPool_sound {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower false dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach false dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail false dSub bank v ∧ v&&&dSub = v)
    (hchk : checkPool dSub LSub s st ws = true) :
    ¬ RunD false d (T&&&d) s ws := by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail false dSub bank w:=fun w hw =>
    avail_of_availM hsb (List.all_eq_true.1 hall w hw)
  have hnc' : ¬ IsConst dSub (T&&&d):=by
    intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hnc' hrun hrb hws_av
  have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
  omega
def subValidB (d dSub T TSub:Nat):Bool :=
  (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub)&&!(isConstB dSub TSub)
theorem cpcs {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower false dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPoolG dSub LSub s (runOps dSub (0,rootsSub.map (·&&&dSub)) ops) g ws = true) :
    ¬ RunD false d (T&&&d) s ws := by
  unfold checkPoolG at hchk; dsimp only at hchk
  split at hchk
  · simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
    have hsup0 : ∀ v ∈ rootsSub.map (·&&&dSub),Avail false dSub rootsSub v ∧ v&&&dSub = v:=by
      intro v hv'; obtain ⟨r,hr,rfl⟩:=List.mem_map.1 hv'
      exact ⟨Or.inr (Or.inl ⟨r,hr,by rw [Nat.and_assoc,Nat.and_self]⟩),by rw [Nat.and_assoc,Nat.and_self]⟩
    obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound ops (0,rootsSub.map (·&&&dSub)) rootsSub rfl hsup0
    obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound _ g hr1 hsup1
    exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
  · contradiction
theorem checkRootSub_sound {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower false dSub rootsSub TSub LSub)
    (hchk : checkPool dSub LSub s (0,rootsSub.map (·&&&dSub)) ws = true) :
    ¬ RunD false d (T&&&d) s ws := by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub.map (·&&&dSub),Avail false dSub rootsSub v ∧ v&&&dSub = v:=by
    intro v hv'; obtain ⟨r,hr,rfl⟩:=List.mem_map.1 hv'
    exact ⟨Or.inr (Or.inl ⟨r,hr,by rw [Nat.and_assoc,Nat.and_self]⟩),by rw [Nat.and_assoc,Nat.and_self]⟩
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub.map (·&&&dSub)) rootsSub rfl hsup0 hchk
def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def unorientedCov (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&((T&&&d).testBit p.1 != (T&&&d).testBit p.2)) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,bne_iff_ne] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1 hp.1.2 hall
  exact hp.2 heq
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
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
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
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
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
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
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i:Nat):Nat :=
  (T >>> (w * i))&&&(if w==6 then 63 else if w==11 then 2047 else if w==13 then 8191 else if w==14 then 16383 else if w==19 then 524287 else if w==20 then 1048575 else if w==28 then 0xfffffff else if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let r:=(w^^^seed) % 268435399
  (r * r + r) % 268435399
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&0xfffffff
def found (S:Nat → Nat → List Nat) (N:Nat → Nat) (idx:Nat → List Nat → Nat)
    (s:Nat) (zs:List Nat):Bool :=
  decide (idx s zs < N s)&&zs.isPerm (S s (idx s zs))
def foundH (S:Nat → Nat → List Nat) (N:Nat → Nat) (htAt:Nat → Nat → Nat)
    (idxH:Nat → Nat → Nat) (s h:Nat) (zs:List Nat):Bool :=
  let i:=idxH s h
  decide (i < N s)&&(htAt s i==h)&&zs.isPerm (S s i)
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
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
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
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
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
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
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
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
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def mkWire (dictB:Nat → Nat → Nat) (ndict dw dmask i:Nat):Nat :=
  if i < ndict then (dictB (i / 32) (i / 2 % 16) >>> (dw * (i % 2)))&&&dmask else 0
def addP (pm i d L:Nat) (rs:List Nat) (ops:List (Nat × Nat × Nat)):List (Nat × Nat × (Nat × List Nat)) :=
  if pm.testBit i then [(d,L,runOps d (0,rs.map (·&&&d)) ops)] else []
theorem mem_addP {pm i d L rs ops e} (h : e ∈ addP pm i d L rs ops) :
    pm.testBit i = true ∧ e = (d,L,runOps d (0,rs.map (·&&&d)) ops):=by
  unfold addP at h; split at h
  · rename_i ht; exact ⟨ht,List.mem_singleton.1 h⟩
  · simp at h
def isoOK (ms:List (Nat × Nat)) (d1 d2 T1 T2:Nat) (r1 r2:List Nat):Bool :=
  ms.all moveOK256&&(d1&&&mask256==d1)&&(applyMoves ms d2==d1) &&
    (applyMoves ms T2==T1)&&r2.all (fun r=>availB false d1 r1 (applyMoves ms r))
theorem lower_iso_b {d1 d2 T1 T2 L:Nat} {r1 r2:List Nat}
    (ms:List (Nat × Nat)) (h : isoOK ms d1 d2 T1 T2 r1 r2 = true)
    (h1 : Lower false d1 r1 T1 L) : Lower false d2 r2 T2 L := by
  simp only [isoOK,Bool.and_eq_true,beq_iff_eq] at h
  exact lower_iso ms h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 h1
def sliceOK (d dSub T TSub:Nat) (r rSub:List Nat) (singles:List (Nat × Nat × Nat)):Bool :=
  (d&&&mask256==d)&&(dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub) &&
    !(isConstB d T)&&!(isConstB dSub TSub)&&r.all (availB false dSub rSub) &&
    decide (singles.map Prod.fst).Nodup &&
    singles.all (fun e=>isConstB dSub e.1&&essMonoOK d (T&&&d) (r.map (·&&&d)) e.1 e.2)
theorem lower_slice_b {d dSub T TSub L:Nat} {r rSub:List Nat}
    (singles:List (Nat × Nat × Nat))
    (h : sliceOK d dSub T TSub r rSub singles = true)
    (hprior : Lower false dSub rSub TSub L) : Lower false d r T (L + singles.length) := by
  simp only [sliceOK,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at h
  exact lower_slice_false h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2
    h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 singles h.1.2 h.2 hprior
def essOKB (d T:Nat) (r:List Nat) (singles:List (Nat × Nat × Nat)):Bool :=
  (d&&&mask256==d)&&!(isConstB d T)&&decide (singles.map Prod.fst).Nodup &&
    singles.all (fun e=>essMonoOK d (T&&&d) (r.map (·&&&d)) e.1 e.2)
theorem lower_ess_b {d T:Nat} {r:List Nat}
    (singles:List (Nat × Nat × Nat)) (h : essOKB d T r singles = true) :
    Lower false d r T (singles.length - 1) := by
  simp only [essOKB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at h
  exact lower_ess_false h.1.1.1 h.1.1.2 singles h.1.2 h.2
def mkReadSt (wireAt:Nat → Nat) (stPool:Nat → Nat) (idw:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,p=>wireAt (fld (stPool (p / 4)) idw (p % 4)) :: mkReadSt wireAt stPool idw n (p + 1)
def mkSS (wireAt:Nat → Nat) (stPool:Nat → Nat) (stOffB:Nat → Nat → Nat) (idw offw s j:Nat):List Nat :=
  let v:=fld (stOffB s (j / 3)) offw (j % 3)
  mkReadSt wireAt stPool idw (v&&&15) (v >>> 4)
def mkReadOps (wireAt:Nat → Nat) (opPool:Nat → Nat) (opw idw idm:Nat):Nat → Nat → List (Nat × Nat × Nat)
  | 0,_=>[]
  | n + 1,p =>
    let code:=fld (opPool (p / 2)) opw (p % 2)
    (code&&&3,wireAt ((code >>> 2)&&&idm),wireAt ((code >>> (2 + idw))&&&idm)) ::
      mkReadOps wireAt opPool opw idw idm n (p + 1)
def mkPO (wireAt:Nat → Nat) (opPool:Nat → Nat) (opOffB:Nat → Nat → Nat) (opw idw idm ooffw s j:Nat):List (Nat × Nat × Nat) :=
  let v:=fld (opOffB s (j / 3)) ooffw (j % 3)
  mkReadOps wireAt opPool opw idw idm (v&&&15) (v >>> 4)
def bar (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov false dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov false dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz))
    | p :: ps =>
      !(nextD_cov false dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !((p :: ps).any fun e=>checkPoolG e.1 e.2.1 s e.2.2 g zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&!(isConstB d T)&&decide ((roots.map (·&&&d)).Nodup) &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → coversP false pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD false d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower false d roots T L := by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at hinit
  obtain ⟨⟨⟨hd,hncb⟩,hnd_xs'⟩,hpairs⟩:=hinit
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run_false hd hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=coversP_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem lower_of_search_any {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&!(isConstB d T)&&decide ((roots.map (·&&&d)).Nodup) &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hno : ∀ zs ∈ (roots.map (·&&&d)).sublists,coversP false pairs zs = true → ∀ s ≤ L - 1,RunD false d (T&&&d) s zs → False) :
    Lower false d roots T L := by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at hinit
  obtain ⟨⟨⟨hd,hncb⟩,hnd_xs'⟩,hpairs⟩:=hinit
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run_false hd hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  exact hno zs (List.mem_sublists.2 hsub) (coversP_ok hd pairs hpairs hrun') s (by omega) hrun'
theorem barP_eq (dm Y mp:Nat) (SD S N htAt idxH ori seed mkPools s i) :
    barP dm Y mp SD S N htAt idxH ori seed mkPools s i =
      bar dm Y mp SD S N htAt idxH ori seed
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s' - 1) e.2.2 g zs) s i := by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD false dm (T&&&dm) v ys → RunD false dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD false dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar dm (T&&&dm) mp SD S N htAt idxH ori seed mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD false dm (T&&&dm) s (S s i) := by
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
      let F (g:Nat × Nat × Nat) (zs:List Nat) :=
        coversP false pairs zs&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD false dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq false hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD false (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(mkCut (s + 1) i g zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(foundH S N htAt idxH s h cz)))) = F:=by
        funext g zs
        have hfst : (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pickMin (seed:Nat) (orig:List Nat):List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (applyMoves ms)
    let h:=hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {u:Bool} {dm Y v} (seed:Nat) (orig:List Nat) (h0 : RunD u dm Y v orig) :
    ∀ (syms:List (List (Nat × Nat))) (best:List Nat) (bestH:Nat),
      syms.all (fun ms=>ms.all moveOK256&&(applyMoves ms dm==dm)&&(applyMoves ms Y==Y)) = true →
      RunD u dm Y v best →
      RunD u dm Y v (pickMin seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w:List Nat) (g : Gate):Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs:List Gate) (w:List Nat):List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 25)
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
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 25)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def isNotGate (g : Gate):Bool:=match g.op with | .not=>true | _=>false
theorem execN_reach (u:Bool) (gs:List Gate) (roots:List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs,isNotGate g = false) :
    ∀ (p:Nat) (w bank:List Nat),NatReach u mask256 roots p bank →
      (∀ v ∈ w,Avail u mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.countP (fun g=>!isNotGate g) ∧ NatReach u mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail u mask256 bank' v:=by
  have hm256 : mask256&&&mask256 = mask256:=Nat.and_self _
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by simp,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail u mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReach u mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail u mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail u mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 0 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,0,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by simp [opD,andD,Nat.and_assoc,Nat.and_self]⟩)
        · rw [hgi] at hlen; simp at hlen
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 1 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,1,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [opD,orD]; cases mask256.testBit r <;> simp⟩)
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have hbad:=hmono rfl g List.mem_cons_self
          simp [isNotGate,h] at hbad
        | true =>
          have hn : (!isNotGate g) = false:=by simp [isNotGate,h]
          rw [hn]; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
          rcases hgi : g.inputs with _ | ⟨i,l⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]
                exact avail_neg hm256 (hav_gd i)⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg'=>hmono hu g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    cases hb : !isNotGate g <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hp1 ⊢ <;>
      exact ⟨p2,bank2,by omega,hr2,hsup2⟩
def xs10:List Nat :=
  [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000,
   0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
theorem xs10_bits : ∀ (i j : Fin 5), xs10.map (·.testBit (5 * i.val + j.val)) = PEqualNP.Represents.oneEach i j := by
  decide +kernel
theorem side5_not_rep {T cap : Nat}
    (hlow : Lower false mask256 xs10 T (cap + 1)) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
        C.size ≤ cap ∧
        PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit T (5 * i.val + j.val)) C) := by
  rintro ⟨C, hmono, _, hsz, hrep⟩
  have hfan : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g hg; obtain ⟨h1, h2⟩ := hmono g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
    rcases h1 with h1 | h1 <;> simp [h1, h2]
  have hno_not : (false = false) → ∀ g ∈ C.gates, isNotGate g = false := by
    intro _ g hg; obtain ⟨h1, _⟩ := hmono g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h1 | h1 <;> simp [isNotGate, h1]
  have hsup0 : ∀ v ∈ xs10, Avail false mask256 xs10 v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, hp, hreach, hsup⟩ := execN_reach false C.gates xs10 hfan hno_not 0 xs10 xs10 rfl hsup0
  have hout_eq : (execN C.gates xs10).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 25
    · simp only [hlt, decide_true, Bool.and_true]
      let i : Fin 5 := ⟨r / 5, by omega⟩
      let j : Fin 5 := ⟨r % 5, by omega⟩
      have hij : 5 * i.val + j.val = r := by dsimp [i, j]; omega
      have h1 := execN_bit C.gates xs10 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [← hij, xs10_bits i j] at h2
      have hgd : ((execN C.gates xs10).map (·.testBit (5 * i.val + j.val))).getD C.output false =
          ((execN C.gates xs10).getD C.output 0).testBit (5 * i.val + j.val) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs10)[C.output]? with | none => simp | some v => rfl
      rw [hgd, hij] at h2
      have hev : (C.wires (PEqualNP.Represents.oneEach i j)).getD C.output false = Nat.testBit T (5 * i.val + j.val) := hrep i j
      change (C.gates.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun k => l.getD k false)]) (PEqualNP.Represents.oneEach i j)).getD C.output false = _ at hev
      rw [hev, hij] at h2
      exact h2
    · simp [hlt]
  have hav_out : Avail false mask256 bank ((execN C.gates xs10).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs10).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hav_T : Avail false mask256 bank T := avail_of_eq hout_eq hav_out
  have hlb : cap + 1 ≤ p := hlow p bank hreach hav_T
  have hc_le : C.gates.countP (fun g => !isNotGate g) ≤ C.gates.length := List.countP_le_length
  have hsz' : C.gates.length ≤ cap := hsz
  omega
-- [SIDE5-PREFIX-END]

def dom_6 : Nat := 0x129
def goal_6 : Nat := 0x101
def roots_6 : List Nat := [0x9, 0x120, 0x21, 0x108]
def dom_52 : Nat := 0x1200012
def goal_52 : Nat := 0x1000002
def roots_52 : List Nat := [0x12, 0x1200000, 0x200002, 0x1000010]
def dom_93 : Nat := 0x273
def goal_93 : Nat := 0x3
def roots_93 : List Nat := [0x13, 0x260, 0x21, 0x42, 0x210]
def dom_298 : Nat := 0x5816b
def goal_298 : Nat := 0x48103
def roots_298 : List Nat := [0xb, 0x160, 0x58000, 0x8021, 0x10042, 0x40108]
def dom_301 : Nat := 0x98273
def goal_301 : Nat := 0x8003
def roots_301 : List Nat := [0x13, 0x260, 0x98000, 0x8021, 0x10042, 0x80210]
def dom_304 : Nat := 0xc8339
def goal_304 : Nat := 0x48101
def roots_304 : List Nat := [0x19, 0x320, 0xc8000, 0x8021, 0x40108, 0x80210]
def dom_348 : Nat := 0xb0016b
def goal_348 : Nat := 0x100103
def roots_348 : List Nat := [0xb, 0x160, 0xb00000, 0x100021, 0x200042, 0x800108]
def dom_351 : Nat := 0x1300273
def goal_351 : Nat := 0x1100003
def roots_351 : List Nat := [0x13, 0x260, 0x1300000, 0x100021, 0x200042, 0x1000210]
def dom_354 : Nat := 0x1900339
def goal_354 : Nat := 0x1100101
def roots_354 : List Nat := [0x19, 0x320, 0x1900000, 0x100021, 0x800108, 0x1000210]
def dom_410 : Nat := 0x1398260
def goal_410 : Nat := 0x1108000
def roots_410 : List Nat := [0x260, 0x98000, 0x1300000, 0x108020, 0x210040, 0x1080200]
def dom_413 : Nat := 0x19c8320
def goal_413 : Nat := 0x1148100
def roots_413 : List Nat := [0x320, 0xc8000, 0x1900000, 0x108020, 0x840100, 0x1080200]
def dom_529 : Nat := 0xb5816b
def goal_529 : Nat := 0x148103
def roots_529 : List Nat := [0xb, 0x160, 0x58000, 0xb00000, 0x108021, 0x210042, 0x840108]
def dom_532 : Nat := 0x1398273
def goal_532 : Nat := 0x1108003
def roots_532 : List Nat := [0x13, 0x260, 0x98000, 0x1300000, 0x108021, 0x210042, 0x1080210]
def dom_535 : Nat := 0x19c8339
def goal_535 : Nat := 0x1148101
def roots_535 : List Nat := [0x19, 0x320, 0xc8000, 0x1900000, 0x108021, 0x840108, 0x1080210]
def dom_593 : Nat := 0x1bd837b
def goal_593 : Nat := 0x1148103
def roots_593 : List Nat := [0x1b, 0x360, 0xd8000, 0x1b00000, 0x108021, 0x210042, 0x840108, 0x1080210]
def dom_599 : Nat := 0x1bdec1b
def goal_599 : Nat := 0x114a003
def roots_599 : List Nat := [0x1b, 0x6c00, 0xd8000, 0x1b00000, 0x108401, 0x210802, 0x842008, 0x1084010]
def dom_624 : Nat := 0x1bdef7b
def goal_624 : Nat := 0x114a103
def roots_624 : List Nat := [0x1b, 0x360, 0x6c00, 0xd8000, 0x1b00000, 0x108421, 0x210842, 0x842108, 0x1084210]
def dom_625 : Nat := 0x1def7bd
def goal_625 : Nat := 0x114a105
def roots_625 : List Nat := [0x1d, 0x3a0, 0x7400, 0xe8000, 0x1d00000, 0x108421, 0x421084, 0x842108, 0x1084210]
abbrev dom_627 : Nat := mask256
abbrev goal_627 : Nat := 18129159
abbrev roots_627 : List Nat := xs10
theorem lowS_6:Lower false dom_6 roots_6 goal_6 3:=lower_ess_b [(0x9,5,0),(0x120,3,8),(0x21,3,0),(0x108,5,8)] (by decide +kernel)
def isoMvS_52:List (Nat×Nat):=[(0x29,1),(0x120,2),(0x120,4),(0x120,6),(0x120,8),(0x120,10),(0x120,12),(0x120,14),(0x20,16),(0x100,15),(0x100,16)]
theorem lowS_52:Lower false dom_52 roots_52 goal_52 3:=lower_iso_b isoMvS_52 (by decide +kernel) lowS_6
theorem lowS_93:Lower false dom_93 roots_93 goal_93 2:=lower_ess_b [(0x13,5,0),(0x21,4,0),(0x42,4,1)] (by decide +kernel)
namespace S_298
def pG:List (Nat×Nat):=[(5,0),(3,8),(3,18),(3,0),(3,1),(5,8),(5,15),(6,1),(6,8),(16,1),(16,15),(16,18),(3,15),(5,1),(5,18),(6,0),(6,15),(6,18),(16,0),(16,8)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_298.map (·&&&dom_298)
def gM:=goal_298&&&dom_298
def NN:Nat→Nat
|2=>0x3
|3=>0xf
|4=>0x17
|5=>0xa
|6=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<4 then (if a<3 then (if a==2 then (if b<1 then (if b==0 then 0x65c57d439bc694 else 0) else (if b==1 then 0x9dca554 else 0)) else 0) else (if a==3 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x644521c40ad764 else 0) else (if b==1 then 0x885c6947c29838 else 0)) else (if b<3 then (if b==2 then 0x89ca6f4886ac74 else 0) else (if b==3 then 0x9c49f9c9ae9f1e else 0))) else (if b<6 then (if b<5 then (if b==4 then 0xa4bba249c6a554 else 0) else (if b==5 then 0xa98a97ea82a3f8 else 0)) else (if b<7 then (if b==6 then 0xc8d93c4b4bb004 else 0) else (if b==7 then 0xca2a258 else 0)))) else 0)) else (if a<5 then (if a==4 then (if b<6 then (if b<3 then (if b<1 then (if b==0 then 0x390fa4c291046c else 0) else (if b<2 then (if b==1 then 0x3f2d1ac3a2027c else 0) else (if b==2 then 0x831a7887aa9280 else 0))) else (if b<4 then (if b==3 then 0x86ea6bc86ea0be else 0) else (if b<5 then (if b==4 then 0x886a6f4884a13c else 0) else (if b==5 then 0x9ae9f9c90bbbc4 else 0)))) else (if b<9 then (if b<7 then (if b==6 then 0xa4bba24a33b46c else 0) else (if b<8 then (if b==7 then 0xa6a9e40a4d9f84 else 0) else (if b==8 then 0xa80a3c6a6d3f6a else 0))) else (if b<10 then (if b==9 then 0xb4bb004b33aa4c else 0) else (if b<11 then (if b==10 then 0xc758e0cb4d9564 else 0) else (if b==11 then 0xc8a9ca0 else 0))))) else 0) else (if a<6 then (if a==5 then (if b<2 then (if b<1 then (if b==0 then 0x819a1d0151060c else 0) else (if b==1 then 0x8f3b60c86ea13c else 0)) else (if b<3 then (if b==2 then 0xa33b46c90bbbc4 else 0) else (if b<4 then (if b==3 then 0xa5539b2a3599cc else 0) else (if b==4 then 0xb358facb33aa4c else 0)))) else 0) else (if a==6 then (if b==0 then 0x8f3b60c else 0) else 0))))
def dB (a b:Nat):Nat:=(if a==0 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x2c000000b else 0) else (if b==1 then 0x10042058000 else 0)) else (if b<3 then (if b==2 then 0x80210010042 else 0) else (if b<4 then (if b==3 then 0xb020404010b else 0) else (if b==4 then 0x102c2058142 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0xb0200058002 else 0) else (if b==6 then 0x204058162 else 0)) else (if b<8 then (if b==7 then 0x6000162 else 0) else (if b<9 then (if b==8 then 0xb0084000002 else 0) else (if b==9 then 0x202c4058160 else 0))))) else 0)
def sP (k:Nat):Nat:=(if k<27 then (if k<13 then (if k<6 then (if k<3 then (if k<1 then (if k==0 then 0x19cc3 else 0) else (if k<2 then (if k==1 then 0x32506 else 0) else (if k==2 then 0x3106a else 0))) else (if k<4 then (if k==3 then 0x28c0b else 0) else (if k<5 then (if k==4 then 0x11868 else 0) else (if k==5 then 0x30dac else 0)))) else (if k<9 then (if k<7 then (if k==6 then 0x30dc2 else 0) else (if k<8 then (if k==7 then 0x30c22 else 0) else (if k==8 then 0x2a5ea else 0))) else (if k<11 then (if k<10 then (if k==9 then 0x2a402 else 0) else (if k==10 then 0x3260a else 0)) else (if k<12 then (if k==11 then 0x31122 else 0) else (if k==12 then 0x89862 else 0))))) else (if k<20 then (if k<16 then (if k<14 then (if k==13 then 0x89872 else 0) else (if k<15 then (if k==14 then 0x34c6c else 0) else (if k==15 then 0x34d22 else 0))) else (if k<18 then (if k<17 then (if k==16 then 0x11922 else 0) else (if k==17 then 0x29131 else 0)) else (if k<19 then (if k==18 then 0x98c46 else 0) else (if k==19 then 0x88c5 else 0)))) else (if k<23 then (if k<21 then (if k==20 then 0x898a3 else 0) else (if k<22 then (if k==21 then 0x29060 else 0) else (if k==22 then 0x28c0b else 0))) else (if k<25 then (if k<24 then (if k==23 then 0x20d82 else 0) else (if k==24 then 0x7c846 else 0)) else (if k<26 then (if k==25 then 0x11461 else 0) else (if k==26 then 0x28dc0 else 0)))))) else (if k<40 then (if k<33 then (if k<30 then (if k<28 then (if k==27 then 0x18402 else 0) else (if k<29 then (if k==28 then 0xc145 else 0) else (if k==29 then 0x88c3 else 0))) else (if k<31 then (if k==30 then 0x11883 else 0) else (if k<32 then (if k==31 then 0x2a410 else 0) else (if k==32 then 0x22402 else 0)))) else (if k<36 then (if k<34 then (if k==33 then 0x48445 else 0) else (if k<35 then (if k==34 then 0x8c4 else 0) else (if k==35 then 0x944a3 else 0))) else (if k<38 then (if k<37 then (if k==36 then 0x31123 else 0) else (if k==37 then 0x28c02 else 0)) else (if k<39 then (if k==38 then 0x18191 else 0) else (if k==39 then 0x88b3 else 0))))) else (if k<47 then (if k<43 then (if k<41 then (if k==40 then 0x11a63 else 0) else (if k<42 then (if k==41 then 0x2cd20 else 0) else (if k==42 then 0x2a402 else 0))) else (if k<45 then (if k<44 then (if k==43 then 0x18622 else 0) else (if k==44 then 0x118a4 else 0)) else (if k<46 then (if k==45 then 0x29060 else 0) else (if k==46 then 0x4242 else 0)))) else (if k<50 then (if k<48 then (if k==47 then 0x11461 else 0) else (if k<49 then (if k==48 then 0x20c20 else 0) else (if k==49 then 0x8045 else 0))) else (if k<52 then (if k<51 then (if k==50 then 0x11489 else 0) else (if k==51 then 0x22460 else 0)) else (if k<53 then (if k==52 then 0x8045 else 0) else (if k==53 then 0x11663 else 0)))))))
def sO (a b:Nat):Nat:=(if a<4 then (if a<3 then (if a==2 then (if b==0 then 0x63033003 else 0) else 0) else (if a==3 then (if b<2 then (if b<1 then (if b==0 then 0x1140d4094 else 0) else (if b==1 then 0x1d4194154 else 0)) else (if b<3 then (if b==2 then 0x294254214 else 0) else (if b<4 then (if b==3 then 0x3543142d4 else 0) else (if b==4 then 0x4143d4394 else 0)))) else 0)) else (if a<5 then (if a==4 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x4f54a5455 else 0) else (if b==1 then 0x5e5595545 else 0)) else (if b<3 then (if b==2 then 0x6d5685635 else 0) else (if b==3 then 0x7c5775725 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x8652d4815 else 0) else (if b==5 then 0x9559058b5 else 0)) else (if b<7 then (if b==6 then 0x9f53949a5 else 0) else (if b==7 then 0xa95a45 else 0)))) else 0) else (if a<6 then (if a==5 then (if b<2 then (if b<1 then (if b==0 then 0xba6b46ae6 else 0) else (if b==1 then 0x815775c06 else 0)) else (if b<3 then (if b==2 then 0x9a5cc6c66 else 0) else (if b==3 then 0xd26 else 0))) else 0) else (if a==6 then (if b==0 then 0xc06 else 0) else 0))))
def wAt:=mkWire dB 20 25 0x1ffffff
def SS:=mkSS wAt sP sO 5 12
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 6 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_298 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_6 3 s (0,roots_6.map (·&&&dom_6)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_298 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_6 h
def symsG:List (List (Nat×Nat)):=[[(0x1,18),(0x2,7),(0x20,11)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_298==dom_298)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_298 gM v ys):RunD false dom_298 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_298 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 23 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_298 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 2 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→coversP false pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD false dom_298 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_298 roots_298 goal_298 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_298
theorem lowS_298:Lower false dom_298 roots_298 goal_298 7:=S_298.noCircuit
namespace S_301
def pG:List (Nat×Nat):=[(5,0),(5,15),(4,0),(4,1),(6,1),(16,1),(16,15),(19,15),(4,15),(5,1),(6,0),(6,15),(9,0),(9,1),(9,15),(16,0),(19,0),(19,1)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3ffff
def xsM:=roots_301.map (·&&&dom_301)
def gM:=goal_301&&&dom_301
def NN:Nat→Nat
|2=>0x1
|3=>0x1
|_=>0
def HT:Nat→Nat→Nat
|2,0=>0x512598c
|3,0=>0xb15d1c
|_,_=>0
def dB (a b:Nat):Nat:=(if a==0 then (if b<2 then (if b<1 then (if b==0 then 0x4c0000013 else 0) else (if b==1 then 0x10042098000 else 0)) else (if b<3 then (if b==2 then 0x100420010042 else 0) else (if b==3 then 0x98042 else 0))) else 0)
def sP:Nat→Nat
|0=>0x198
|1=>0xa3
|_=>0
def sO:Nat→Nat→Nat
|2,0=>0x3
|3,0=>0x34
|_,_=>0
def wAt:=mkWire dB 7 25 0x1ffffff
def SS:=mkSS wAt sP sO 3 7
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 2 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_301 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_93 2 s (0,roots_93.map (·&&&dom_93)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_301 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_93 h
def ori (zs:List Nat):=zs
theorem ori_ok {v ys} (h:RunD false dom_301 gM v ys):RunD false dom_301 gM v (ori ys):=h
def Z (s:Nat):=barP dom_301 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s:Nat) (hs:s≤3):∀ i<NN s,bar dom_301 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
def RootZ (zs:List Nat) (s:Nat):Bool:=decide (s+1<zs.length)||cutRoot s zs||found SS NN idx s (ori zs)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootAnyChecked:xsM.sublists.all (fun zs=>!(coversP false pG zs)||span (RootZ zs) 4 0)=true:=by decide +kernel
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤3) (h:RunD false dom_301 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_301 roots_301 goal_301 4:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_301
theorem lowS_301:Lower false dom_301 roots_301 goal_301 4:=S_301.noCircuit
namespace S_304
def pG:List (Nat×Nat):=[(5,0),(3,8),(3,18),(3,0),(5,8),(4,0),(5,15),(9,8),(19,15),(19,18),(3,15),(4,8),(4,15),(4,18),(5,18),(9,0),(9,15),(9,18),(19,0),(19,8)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_304.map (·&&&dom_304)
def gM:=goal_304&&&dom_304
def NN:Nat→Nat
|2=>0x1
|3=>0x1
|4=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<3 then (if a==2 then (if b==0 then 0xc076974 else 0) else 0) else (if a<4 then (if a==3 then (if b==0 then 0x9076794 else 0) else 0) else (if a==4 then (if b==0 then 0x87f45dc else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<2 then (if b<1 then (if b==0 then 0x640000019 else 0) else (if b==1 then 0x100420c8000 else 0)) else (if b<3 then (if b==2 then 0x100420040108 else 0) else (if b==3 then 0x80232008321 else 0))) else 0)
def sP (k:Nat):Nat:=(if k<1 then (if k==0 then 0x2be else 0) else (if k<2 then (if k==1 then 0xbb else 0) else (if k==2 then 0x519 else 0)))
def sO (a b:Nat):Nat:=(if a<3 then (if a==2 then (if b==0 then 0x3 else 0) else 0) else (if a<4 then (if a==3 then (if b==0 then 0x34 else 0) else 0) else (if a==4 then (if b==0 then 0x75 else 0) else 0)))
def wAt:=mkWire dB 8 25 0x1ffffff
def SS:=mkSS wAt sP sO 3 7
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 2 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_304 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_6 3 s (0,roots_6.map (·&&&dom_6)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_304 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_6 h
def symsG:List (List (Nat×Nat)):=[[(0x1,8),(0x8,2),(0x10,5),(0x8000,3)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_304==dom_304)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_304 gM v ys):RunD false dom_304 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_304 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s:Nat) (hs:s≤4):∀ i<NN s,bar dom_304 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
def RootZ (zs:List Nat) (s:Nat):Bool:=decide (s+1<zs.length)||cutRoot s zs||found SS NN idx s (ori zs)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootAnyChecked:xsM.sublists.all (fun zs=>!(coversP false pG zs)||span (RootZ zs) 5 0)=true:=by decide +kernel
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤4) (h:RunD false dom_304 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_304 roots_304 goal_304 5:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_304
theorem lowS_304:Lower false dom_304 roots_304 goal_304 5:=S_304.noCircuit
namespace S_348
def pG:List (Nat×Nat):=[(5,0),(3,8),(5,20),(3,0),(3,1),(5,8),(6,1),(6,8),(21,1),(21,20),(23,8),(23,20),(3,20),(5,1),(6,0),(6,20),(21,0),(21,8),(23,0),(23,1)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_348.map (·&&&dom_348)
def gM:=goal_348&&&dom_348
def NN:Nat→Nat
|3=>0x4
|4=>0x6
|5=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<4 then (if a==3 then (if b<1 then (if b==0 then 0xa43f0c5153b849 else 0) else (if b==1 then 0xba7f527ba7eb79 else 0)) else 0) else (if a<5 then (if a==4 then (if b<1 then (if b==0 then 0x3a7f655243f1f3 else 0) else (if b<2 then (if b==1 then 0x8a7e5c1741f765 else 0) else (if b==2 then 0xab9b1818a7ef6f else 0))) else 0) else (if a==5 then (if b==0 then 0xa7f09d else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<3 then (if b<1 then (if b==0 then 0x2c000000b else 0) else (if b<2 then (if b==1 then 0x200042b00000 else 0) else (if b==2 then 0x1000210200042 else 0))) else (if b<4 then (if b==3 then 0x1600084000100 else 0) else (if b<5 then (if b==4 then 0x1600210100161 else 0) else (if b==5 then 0x1000216200162 else 0)))) else 0)
def sP (k:Nat):Nat:=(if k<6 then (if k<3 then (if k<1 then (if k==0 then 0x7360 else 0) else (if k<2 then (if k==1 then 0x9480 else 0) else (if k==2 then 0x2ba3 else 0))) else (if k<4 then (if k==3 then 0x2b48 else 0) else (if k<5 then (if k==4 then 0x4310 else 0) else (if k==5 then 0x4319 else 0)))) else (if k<9 then (if k<7 then (if k==6 then 0x602b else 0) else (if k<8 then (if k==7 then 0x243 else 0) else (if k==8 then 0x25a3 else 0))) else (if k<11 then (if k<10 then (if k==9 then 0x5480 else 0) else (if k==10 then 0x3102 else 0)) else (if k<12 then (if k==11 then 0x1075 else 0) else (if k==12 then 0x2543 else 0)))))
def sO (a b:Nat):Nat:=(if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x8411004 else 0) else (if b==1 then 0xc4 else 0)) else 0) else (if a<5 then (if a==4 then (if b<1 then (if b==0 then 0x1a555505 else 0) else (if b==1 then 0x295915f5 else 0)) else 0) else (if a==5 then (if b==0 then 0x2e6 else 0) else 0)))
def wAt:=mkWire dB 12 25 0x1ffffff
def SS:=mkSS wAt sP sO 4 10
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_348 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_6 3 s (0,roots_6.map (·&&&dom_6)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_348 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_6 h
def ori (zs:List Nat):=zs
theorem ori_ok {v ys} (h:RunD false dom_348 gM v ys):RunD false dom_348 gM v (ori ys):=h
def Z (s:Nat):=barP dom_348 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s:Nat) (hs:s≤5):∀ i<NN s,bar dom_348 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 1 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→coversP false pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤5) (h:RunD false dom_348 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_348 roots_348 goal_348 6:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_348
theorem lowS_348:Lower false dom_348 roots_348 goal_348 6:=S_348.noCircuit
def isoMvS_351:List (Nat×Nat):=[(0x1,15),(0x11,1),(0x2,1),(0x4,1),(0x10,15),(0x10,2),(0x40,1),(0x80,1),(0x8,13),(0x108,14),(0x8,17),(0x40000,3),(0x108,15),(0x100,16)]
theorem lowS_351:Lower false dom_351 roots_351 goal_351 5:=lower_iso_b isoMvS_351 (by decide +kernel) lowS_304
def isoMvS_354:List (Nat×Nat):=[(0x9,20),(0x42,1),(0x42,3),(0x2,20),(0x2,21),(0x2,23)]
theorem lowS_354:Lower false dom_354 roots_354 goal_354 6:=lower_iso_b isoMvS_354 (by decide +kernel) lowS_348
def isoMvS_410:List (Nat×Nat):=[(0x3,2),(0x3,7),(0x10,6),(0x10040,3),(0x3,11),(0x10,9),(0x11,14),(0x2,16),(0x3,20),(0x10,18),(0x2,3),(0x2,22),(0x2,23)]
theorem lowS_410:Lower false dom_410 roots_410 goal_410 4:=lower_iso_b isoMvS_410 (by decide +kernel) lowS_301
def isoMvS_413:List (Nat×Nat):=[(0x1,2),(0x2,3),(0x1,7),(0x8,6),(0x2,9),(0x10040,5),(0x3,12),(0x8,3),(0x8,11),(0x9,17),(0x2,18),(0x1,22),(0x2,15),(0x1,3),(0x2,22),(0x8,21),(0x2,2)]
theorem lowS_413:Lower false dom_413 roots_413 goal_413 7:=lower_iso_b isoMvS_413 (by decide +kernel) lowS_298
theorem lowS_529:Lower false dom_529 roots_529 goal_529 8:=lower_slice_b [(0xb00000,5,20)] (by decide +kernel) lowS_298
namespace S_532
def pG:List (Nat×Nat):=[(5,0),(5,15),(4,24),(4,0),(4,1),(21,24),(5,20),(6,1),(9,24),(16,1),(16,15),(19,15),(19,24),(21,1),(21,20),(4,15),(4,20),(5,1),(5,24),(6,0),(6,15),(6,20),(6,24),(9,0),(9,1),(9,15),(9,20),(16,0),(16,20),(16,24),(19,0),(19,1),(19,20),(21,0),(21,15)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x7ffffffff
def xsM:=roots_532.map (·&&&dom_532)
def gM:=goal_532&&&dom_532
def NN:Nat→Nat
|3=>0x4
|4=>0x10
|5=>0xc
|6=>0x2
|_=>0
def HT (a b:Nat):Nat:=(if a<5 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x62afe53552f0f6 else 0) else (if b==1 then 0x986b6f969e220a else 0)) else 0) else (if a==4 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x2f833e006c560a else 0) else (if b==1 then 0x3e9ef7a356ac09 else 0)) else (if b<3 then (if b==2 then 0x3ef95da3e9f0f6 else 0) else (if b==3 then 0x440558a417fcf1 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x5e6690a51e2889 else 0) else (if b==5 then 0x9c1e6be898dbfa else 0)) else (if b<7 then (if b==6 then 0xaa8f971a21c08a else 0) else (if b==7 then 0xfa2de3de570c79 else 0)))) else 0)) else (if a<6 then (if a==5 then (if b<3 then (if b<1 then (if b==0 then 0x30992051a09089 else 0) else (if b<2 then (if b==1 then 0x6091ef93eff48a else 0) else (if b==2 then 0x709179c60ec559 else 0))) else (if b<4 then (if b==3 then 0x7a2439573d5808 else 0) else (if b<5 then (if b==4 then 0x7d641d97d09b79 else 0) else (if b==5 then 0xda6d1adbe6382d else 0)))) else 0) else (if a==6 then (if b==0 then 0x1a636e91a09089 else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x4c0000013 else 0) else (if b==1 then 0x2600000098000 else 0)) else (if b<3 then (if b==2 then 0x420084108021 else 0) else (if b<4 then (if b==3 then 0x130027080210 else 0) else (if b==4 then 0x2620085080213 else 0)))) else (if b<8 then (if b<6 then (if b==5 then 0x7098213 else 0) else (if b<7 then (if b==6 then 0x530085098210 else 0) else (if b==7 then 0x4204c5188231 else 0))) else (if b<9 then (if b==8 then 0x2730085398000 else 0) else (if b<10 then (if b==9 then 0x21004e0318063 else 0) else (if b==10 then 0x108261 else 0))))) else 0)
def sP (k:Nat):Nat:=(if k<21 then (if k<10 then (if k<5 then (if k<2 then (if k<1 then (if k==0 then 0x4a087 else 0) else (if k==1 then 0x4a904 else 0)) else (if k<3 then (if k==2 then 0x1b08b else 0) else (if k<4 then (if k==3 then 0x4a1a4 else 0) else (if k==4 then 0x3104b else 0)))) else (if k<7 then (if k<6 then (if k==5 then 0x69003 else 0) else (if k==6 then 0x2006e else 0)) else (if k<8 then (if k==7 then 0x124cd else 0) else (if k<9 then (if k==8 then 0x2504 else 0) else (if k==9 then 0x4a082 else 0))))) else (if k<15 then (if k<12 then (if k<11 then (if k==10 then 0x41041 else 0) else (if k==11 then 0x79009 else 0)) else (if k<13 then (if k==12 then 0x2006c else 0) else (if k<14 then (if k==13 then 0x14126 else 0) else (if k==14 then 0x4a0a4 else 0)))) else (if k<18 then (if k<16 then (if k==15 then 0x49880 else 0) else (if k<17 then (if k==16 then 0x31011 else 0) else (if k==17 then 0x20223 else 0))) else (if k<19 then (if k==18 then 0x2586 else 0) else (if k<20 then (if k==19 then 0x48d84 else 0) else (if k==20 then 0x71040 else 0)))))) else (if k<32 then (if k<26 then (if k<23 then (if k<22 then (if k==21 then 0x41489 else 0) else (if k==22 then 0x10203 else 0)) else (if k<24 then (if k==23 then 0xdd2 else 0) else (if k<25 then (if k==24 then 0x31482 else 0) else (if k==25 then 0x21c03 else 0)))) else (if k<29 then (if k<27 then (if k==26 then 0xcc5 else 0) else (if k<28 then (if k==27 then 0x19882 else 0) else (if k==28 then 0x69009 else 0))) else (if k<30 then (if k==29 then 0x8066 else 0) else (if k<31 then (if k==30 then 0x199a4 else 0) else (if k==31 then 0x91040 else 0))))) else (if k<37 then (if k<34 then (if k<33 then (if k==32 then 0x20066 else 0) else (if k==33 then 0x199a5 else 0)) else (if k<35 then (if k==34 then 0x29040 else 0) else (if k<36 then (if k==35 then 0x20873 else 0) else (if k==36 then 0x8d05 else 0)))) else (if k<40 then (if k<38 then (if k==37 then 0x41482 else 0) else (if k<39 then (if k==38 then 0xa0803 else 0) else (if k==39 then 0x10cc5 else 0))) else (if k<41 then (if k==40 then 0x418a4 else 0) else (if k<42 then (if k==41 then 0x10403 else 0) else (if k==42 then 0x198a4 else 0)))))))
def sO (a b:Nat):Nat:=(if a<5 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x84044004 else 0) else (if b==1 then 0xc4 else 0)) else 0) else (if a==4 then (if b<3 then (if b<1 then (if b==0 then 0x1a5155105 else 0) else (if b<2 then (if b==1 then 0x2852351f4 else 0) else (if b==2 then 0x3753252d5 else 0))) else (if b<4 then (if b==3 then 0x4654153c5 else 0) else (if b<5 then (if b==4 then 0x5555054b5 else 0) else (if b==5 then 0x5a5 else 0)))) else 0)) else (if a<6 then (if a==5 then (if b<2 then (if b<1 then (if b==0 then 0x6b66565f6 else 0) else (if b==1 then 0x7c6766715 else 0)) else (if b<3 then (if b==2 then 0x8e5886826 else 0) else (if b==3 then 0x9f6996936 else 0))) else 0) else (if a==6 then (if b==0 then 0xa575f6 else 0) else 0)))
def wAt:=mkWire dB 21 25 0x1ffffff
def SS:=mkSS wAt sP sO 5 12
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 6 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP (k:Nat):Nat:=(if k<2 then (if k<1 then (if k==0 then 0x195301 else 0) else (if k==1 then 0x48928d else 0)) else (if k<3 then (if k==2 then 0x1b5289 else 0) else (if k==3 then 0x301289 else 0)))
def oO (a b:Nat):Nat:=(if a<5 then (if a==4 then (if b<3 then (if b==1 then 0x2 else 0) else (if b==3 then 0x2122 else 0)) else 0) else (if a==5 then (if b<2 then (if b==1 then 0x61 else 0) else (if b==2 then 0x1c4000 else 0)) else 0))
def PO:=mkPO wAt oP oO 12 5 31 7
def pmB (a b:Nat):Nat:=(if a<5 then (if a==4 then (if b<4 then (if b==1 then 0x10 else 0) else (if b<5 then (if b==4 then 0x8 else 0) else (if b==5 then 0x1 else 0))) else 0) else (if a<6 then (if a==5 then (if b<1 then (if b==0 then 0x22 else 0) else (if b<4 then (if b==1 then 0x9 else 0) else (if b==4 then 0x6 else 0))) else 0) else (if a==6 then (if b==0 then 0x7 else 0) else 0)))
def PM (s j:Nat):=fld (pmB s (j/2)) 3 (j%2)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_301 4 roots_301 ops++addP pm 1 dom_351 5 roots_351 ops++addP pm 2 dom_410 4 roots_410 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_532 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_301 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_351 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_410 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_52 3 s (0,roots_52.map (·&&&dom_52)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_532 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_52 h
def symsG:List (List (Nat×Nat)):=[[(0x1,20),(0x2,23),(0x10,17),(0x10040,3)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_532==dom_532)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_532 gM v ys):RunD false dom_532 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_532 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_532 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
def RootZ (zs:List Nat) (s:Nat):Bool:=decide (s+1<zs.length)||cutRoot s zs||found SS NN idx s (ori zs)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootAnyChecked:xsM.sublists.all (fun zs=>!(coversP false pG zs)||span (RootZ zs) 7 0)=true:=by decide +kernel
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤6) (h:RunD false dom_532 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_532 roots_532 goal_532 7:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_532
theorem lowS_532:Lower false dom_532 roots_532 goal_532 7:=S_532.noCircuit
def isoMvS_535:List (Nat×Nat):=[(0x9,20),(0x10042,1),(0x10042,3),(0x2,20),(0x2,21),(0x2,23)]
theorem lowS_535:Lower false dom_535 roots_535 goal_535 8:=lower_iso_b isoMvS_535 (by decide +kernel) lowS_529
namespace S_593
def pG:List (Nat×Nat):=[(5,0),(3,8),(3,18),(4,24),(3,0),(3,1),(5,8),(21,24),(4,0),(4,1),(5,15),(5,20),(6,1),(6,8),(9,8),(9,24),(16,1),(16,15),(16,18),(19,15),(19,18),(19,24),(21,1),(21,20),(23,8),(23,18),(23,20),(23,24),(3,15),(3,20),(3,24),(4,8),(4,15),(4,18),(4,20),(5,1),(5,18),(5,24),(6,0),(6,15),(6,18),(6,20),(6,24),(9,0),(9,1),(9,15),(9,18),(9,20),(16,0),(16,8),(16,20),(16,24),(19,0),(19,1),(19,8),(19,20),(21,0),(21,8),(21,15),(21,18)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffffffffffffff
def xsM:=roots_593.map (·&&&dom_593)
def gM:=goal_593&&&dom_593
def NN:Nat→Nat
|3=>0x6
|4=>0x39
|5=>0xe9
|6=>0x128
|7=>0x7e
|8=>0x13
|9=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<6 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x4fc2a030555fc3 else 0) else (if b<2 then (if b==1 then 0x7d41b596e757a9 else 0) else (if b==2 then 0xc8ff829a1b7dae else 0))) else 0) else (if a<5 then (if a==4 then (if b<14 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x20b5f50190b70 else 0) else (if b<2 then (if b==1 then 0x51f9ab03731d1 else 0) else (if b==2 then 0xbc45660ac4967 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0xe94a050c8d14f else 0) else (if b==4 then 0x1618e49145f731 else 0)) else (if b<6 then (if b==5 then 0x1fc47c417102a9 else 0) else (if b==6 then 0x289d82c25374d6 else 0)))) else (if b<10 then (if b<8 then (if b==7 then 0x2ab381528c0c47 else 0) else (if b<9 then (if b==8 then 0x2d2ad1f2b9ffa9 else 0) else (if b==9 then 0x320b12b2e3d8a0 else 0))) else (if b<12 then (if b<11 then (if b==10 then 0x34b47eb33d44a7 else 0) else (if b==11 then 0x364adf5354718a else 0)) else (if b<13 then (if b==12 then 0x3866eda3771577 else 0) else (if b==13 then 0x45eb8c541723cf else 0))))) else (if b<21 then (if b<17 then (if b<15 then (if b==14 then 0x4d44c434d27ea0 else 0) else (if b<16 then (if b==15 then 0x51e9a444d54adf else 0) else (if b==16 then 0x560de51540ecdf else 0))) else (if b<19 then (if b<18 then (if b==17 then 0x5c1abf059bd3df else 0) else (if b==18 then 0x644996c5de3549 else 0)) else (if b<20 then (if b==19 then 0x6edcd546469a98 else 0) else (if b==20 then 0x78c3ae5717a339 else 0)))) else (if b<25 then (if b<23 then (if b<22 then (if b==21 then 0x811f1dd7daa1ef else 0) else (if b==22 then 0x8afdb86829015e else 0)) else (if b<24 then (if b==23 then 0x987138a97948e0 else 0) else (if b==24 then 0xb46f09fa0cc8b3 else 0))) else (if b<27 then (if b<26 then (if b==25 then 0xc8dbd4cb617293 else 0) else (if b==26 then 0xd586b38ca39cb0 else 0)) else (if b<28 then (if b==27 then 0xe6d350fd7d559e else 0) else (if b==28 then 0xed27bfd else 0)))))) else 0) else (if a==5 then (if b<58 then (if b<29 then (if b<14 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x7dc2f0014221 else 0) else (if b<2 then (if b==1 then 0x3488460200d79 else 0) else (if b==2 then 0x5b3a980569d49 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x630ca60618998 else 0) else (if b==4 then 0x73962e0697bed else 0)) else (if b<6 then (if b==5 then 0xb31c7808a0361 else 0) else (if b==6 then 0xb6a2c60b59718 else 0)))) else (if b<10 then (if b<8 then (if b==7 then 0xc692d40bdeeac else 0) else (if b<9 then (if b==8 then 0xd9839c0ce2b98 else 0) else (if b==9 then 0xf4b1650e94a05 else 0))) else (if b<12 then (if b<11 then (if b==10 then 0x10cdf1d0f8eaf6 else 0) else (if b==11 then 0x11c2c03110093d else 0)) else (if b<13 then (if b==12 then 0x131c8311204842 else 0) else (if b==13 then 0x14ee4271402eca else 0))))) else (if b<21 then (if b<17 then (if b<15 then (if b==14 then 0x165d4ea15d02fe else 0) else (if b<16 then (if b==15 then 0x168f51f168a893 else 0) else (if b==16 then 0x16bb8ca16a99ea else 0))) else (if b<19 then (if b<18 then (if b==17 then 0x175d60f17376aa else 0) else (if b==18 then 0x17d7fcc17bf5e3 else 0)) else (if b<20 then (if b==19 then 0x183f5fa17e779f else 0) else (if b==20 then 0x19197ba189d9da else 0)))) else (if b<25 then (if b<23 then (if b<22 then (if b==21 then 0x195db13195d36d else 0) else (if b==22 then 0x19d262c197c1e1 else 0)) else (if b<24 then (if b==23 then 0x1a8c6ee1a10554 else 0) else (if b==24 then 0x1b402e01b0228e else 0))) else (if b<27 then (if b<26 then (if b==25 then 0x1cc23851c18cb4 else 0) else (if b==26 then 0x1e17d5a1d35697 else 0)) else (if b<28 then (if b==27 then 0x1e6c3551e18f4d else 0) else (if b==28 then 0x202db4b1ff0895 else 0)))))) else (if b<43 then (if b<36 then (if b<32 then (if b<30 then (if b==29 then 0x20e6c7e20ba4eb else 0) else (if b<31 then (if b==30 then 0x21e65d321312b5 else 0) else (if b==31 then 0x229cd332226aff else 0))) else (if b<34 then (if b<33 then (if b==32 then 0x239af8a22c8d8e else 0) else (if b==33 then 0x23d51e823c86e3 else 0)) else (if b<35 then (if b==34 then 0x247ee432417fba else 0) else (if b==35 then 0x251365e24c9027 else 0)))) else (if b<39 then (if b<37 then (if b==36 then 0x29976b02797417 else 0) else (if b<38 then (if b==37 then 0x2d2405c2b54718 else 0) else (if b==38 then 0x3149df13018bd9 else 0))) else (if b<41 then (if b<40 then (if b==39 then 0x31f0521319d917 else 0) else (if b==40 then 0x3602784342edd5 else 0)) else (if b<42 then (if b==41 then 0x36b8ee43645309 else 0) else (if b==42 then 0x372072336ea281 else 0))))) else (if b<50 then (if b<46 then (if b<44 then (if b==43 then 0x37f7d4837f48a3 else 0) else (if b<45 then (if b==44 then 0x38e4822380973a else 0) else (if b==45 then 0x3ad9bd93a23479 else 0))) else (if b<48 then (if b<47 then (if b==46 then 0x3d5f3e43b9733c else 0) else (if b==47 then 0x3f414f43e5ea2d else 0)) else (if b<49 then (if b==48 then 0x406d2d03f807f6 else 0) else (if b==49 then 0x41f4fed41723cf else 0)))) else (if b<54 then (if b<52 then (if b<51 then (if b==50 then 0x426d5694228b2f else 0) else (if b==51 then 0x435547d42b897f else 0)) else (if b<53 then (if b==52 then 0x44672ad4430565 else 0) else (if b==53 then 0x45cfe34453b959 else 0))) else (if b<56 then (if b<55 then (if b==54 then 0x473bbf2463c646 else 0) else (if b==55 then 0x4961e2648b8b70 else 0)) else (if b<57 then (if b==56 then 0x4ac859e498a076 else 0) else (if b==57 then 0x4d4c4234c08583 else 0))))))) else (if b<87 then (if b<72 then (if b<65 then (if b<61 then (if b<59 then (if b==58 then 0x4e0b23f4d54adf else 0) else (if b<60 then (if b==59 then 0x4f1c9394e55423 else 0) else (if b==60 then 0x50ba0214f94a63 else 0))) else (if b<63 then (if b<62 then (if b==61 then 0x517b5955161e82 else 0) else (if b==62 then 0x523af0851c9c97 else 0)) else (if b<64 then (if b==63 then 0x533b84c52f1668 else 0) else (if b==64 then 0x551319454615f5 else 0)))) else (if b<68 then (if b<66 then (if b==65 then 0x559c28a55984f2 else 0) else (if b<67 then (if b==66 then 0x58a03ec581d365 else 0) else (if b==67 then 0x5c6323158b920c else 0))) else (if b<70 then (if b<69 then (if b==68 then 0x5d4dd2c5ce5a36 else 0) else (if b==69 then 0x5fa3eea5da08ad else 0)) else (if b<71 then (if b==70 then 0x60f99bf5fa7277 else 0) else (if b==71 then 0x635ca89626d44f else 0))))) else (if b<79 then (if b<75 then (if b<73 then (if b==72 then 0x65a6952653eb99 else 0) else (if b<74 then (if b==73 then 0x665d0b266504d2 else 0) else (if b==74 then 0x673b4196706368 else 0))) else (if b<77 then (if b<76 then (if b==75 then 0x691d52968cd8f0 else 0) else (if b==76 then 0x6af09656985ef9 else 0)) else (if b<78 then (if b==77 then 0x6d668476c805be else 0) else (if b==78 then 0x6fb0f466db9192 else 0)))) else (if b<83 then (if b<81 then (if b<80 then (if b==79 then 0x72dbf5b72b76d6 else 0) else (if b==80 then 0x786d54673f3853 else 0)) else (if b<82 then (if b==81 then 0x7c932db7b575ca else 0) else (if b==82 then 0x7f782bf7c956b2 else 0))) else (if b<85 then (if b<84 then (if b==83 then 0x824abc1811f763 else 0) else (if b==84 then 0x85d4f918506ea1 else 0)) else (if b<86 then (if b==85 then 0x893fd4688f5f37 else 0) else (if b==86 then 0x8b470448a24b00 else 0)))))) else (if b<102 then (if b<94 then (if b<90 then (if b<88 then (if b==87 then 0x8c674038b900f4 else 0) else (if b<89 then (if b==88 then 0x8c8f6dc8c8bf5c else 0) else (if b==89 then 0x918a1cc901f886 else 0))) else (if b<92 then (if b<91 then (if b==90 then 0x91c70ae9197d95 else 0) else (if b==91 then 0x972e0ee91f3e14 else 0)) else (if b<93 then (if b==92 then 0x97a7b099755f71 else 0) else (if b==93 then 0x9b6fea6994488d else 0)))) else (if b<98 then (if b<96 then (if b<95 then (if b==94 then 0x9c7efad9b7c92b else 0) else (if b==95 then 0x9e52fad9e081dd else 0)) else (if b<97 then (if b==96 then 0x9faaadf9fa7348 else 0) else (if b==97 then 0xa520f48a4026f6 else 0))) else (if b<100 then (if b<99 then (if b==98 then 0xa58b548a560d8d else 0) else (if b==99 then 0xac5a316a7dd83c else 0)) else (if b<101 then (if b==100 then 0xb325f3eb25ea39 else 0) else (if b==101 then 0xb4477b6b388b6d else 0))))) else (if b<109 then (if b<105 then (if b<103 then (if b==102 then 0xbde7afbbbb8bf3 else 0) else (if b<104 then (if b==103 then 0xc216af8bf934f9 else 0) else (if b==104 then 0xc2edc3ec28c0e8 else 0))) else (if b<107 then (if b<106 then (if b==105 then 0xc451307c3e92b2 else 0) else (if b==106 then 0xca39cb0c5b7453 else 0)) else (if b<108 then (if b==107 then 0xccf297bcaf0410 else 0) else (if b==108 then 0xce79002ce2d362 else 0)))) else (if b<113 then (if b<111 then (if b<110 then (if b==109 then 0xd4c6175d489230 else 0) else (if b==110 then 0xd6b7f7ad512414 else 0)) else (if b<112 then (if b==111 then 0xd980227d6fd7d0 else 0) else (if b==112 then 0xdcabd00dc99e20 else 0))) else (if b<115 then (if b<114 then (if b==113 then 0xde56b0fdcb0920 else 0) else (if b==114 then 0xe5b2ac1e17b197 else 0)) else (if b<116 then (if b==115 then 0xec4ce6fe7216eb else 0) else (if b==116 then 0xf529590 else 0)))))))) else 0))) else (if a<8 then (if a<7 then (if a==6 then (if b<74 then (if b<37 then (if b<18 then (if b<9 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0xa0e88003ac05 else 0) else (if b==1 then 0x125e2100b287a else 0)) else (if b<3 then (if b==2 then 0x1b31be01575e8 else 0) else (if b==3 then 0x23ae9e0239cab else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x3a9f1e02db121 else 0) else (if b==5 then 0x4127e603bde0a else 0)) else (if b<7 then (if b==6 then 0x4dc43c047456a else 0) else (if b<8 then (if b==7 then 0x5532060508bcf else 0) else (if b==8 then 0x5d2a9d055d9ce else 0))))) else (if b<13 then (if b<11 then (if b<10 then (if b==9 then 0x60852405f7322 else 0) else (if b==10 then 0x62fd6f0629d42 else 0)) else (if b<12 then (if b==11 then 0x6eacdf06bec84 else 0) else (if b==12 then 0x7ea634075dc67 else 0))) else (if b<15 then (if b<14 then (if b==13 then 0x8a0d9408729fc else 0) else (if b==14 then 0x9120cd08eaf78 else 0)) else (if b<16 then (if b==15 then 0xbb9368093638e else 0) else (if b<17 then (if b==16 then 0xc4d8430c1e806 else 0) else (if b==17 then 0xdb96010ce448d else 0)))))) else (if b<27 then (if b<22 then (if b<20 then (if b<19 then (if b==18 then 0xe78f740e72991 else 0) else (if b==19 then 0x101a3f20f2f6d4 else 0)) else (if b<21 then (if b==20 then 0x1145fad10b2d06 else 0) else (if b==21 then 0x1294e161169466 else 0))) else (if b<24 then (if b<23 then (if b==22 then 0x135b0ab134b576 else 0) else (if b==23 then 0x1412558139575a else 0)) else (if b<25 then (if b==24 then 0x1612472143ab2a else 0) else (if b<26 then (if b==25 then 0x17df891175df2a else 0) else (if b==26 then 0x18b891718476a6 else 0))))) else (if b<32 then (if b<29 then (if b<28 then (if b==27 then 0x196f077194003a else 0) else (if b==28 then 0x19dce3219b925b else 0)) else (if b<30 then (if b==29 then 0x1a43f041a246d5 else 0) else (if b<31 then (if b==30 then 0x1a6725a1a52dfa else 0) else (if b==31 then 0x1be498c1adae35 else 0)))) else (if b<34 then (if b<33 then (if b==32 then 0x1c698c31c2b68b else 0) else (if b==33 then 0x1f36c1b1c9b0ec else 0)) else (if b<35 then (if b==34 then 0x1fbab961fb928d else 0) else (if b<36 then (if b==35 then 0x2218aac216234c else 0) else (if b==36 then 0x23ce28423a2747 else 0))))))) else (if b<55 then (if b<46 then (if b<41 then (if b<39 then (if b<38 then (if b==37 then 0x241a31723e55b3 else 0) else (if b==38 then 0x24a5593241e2bc else 0)) else (if b<40 then (if b==39 then 0x25e584c257fe71 else 0) else (if b==40 then 0x28891fe27773ce else 0))) else (if b<43 then (if b<42 then (if b==41 then 0x28eae5e28964a2 else 0) else (if b==42 then 0x29e0b6e2970260 else 0)) else (if b<44 then (if b==43 then 0x2ad223b2a494b5 else 0) else (if b<45 then (if b==44 then 0x2c243612bc9eb7 else 0) else (if b==45 then 0x2cdaac12c2bb17 else 0))))) else (if b<50 then (if b<48 then (if b<47 then (if b==46 then 0x2e0dc272d83d77 else 0) else (if b==47 then 0x2f4c87e2e4cf29 else 0)) else (if b<49 then (if b==48 then 0x305c4813002fde else 0) else (if b==49 then 0x31f5d2e316e374 else 0))) else (if b<52 then (if b<51 then (if b==50 then 0x33a9a54332749f else 0) else (if b==51 then 0x35215ce33e4256 else 0)) else (if b<53 then (if b==52 then 0x364bc4235f6e58 else 0) else (if b<54 then (if b==53 then 0x37023a2365ce59 else 0) else (if b==54 then 0x375d79d37135b9 else 0)))))) else (if b<64 then (if b<59 then (if b<57 then (if b<56 then (if b==55 then 0x3a91afa39350e5 else 0) else (if b==56 then 0x3cc233d3af8c03 else 0)) else (if b<58 then (if b==57 then 0x3d5f0d83cdb15d else 0) else (if b==58 then 0x414c2453e6846e else 0))) else (if b<61 then (if b<60 then (if b==59 then 0x43c91c84226c5c else 0) else (if b==60 then 0x441d1a0441208e else 0)) else (if b<62 then (if b==61 then 0x45c814345119e3 else 0) else (if b<63 then (if b==62 then 0x482341545f5cce else 0) else (if b==63 then 0x4ac568f4912c50 else 0))))) else (if b<69 then (if b<66 then (if b<65 then (if b==64 then 0x4bc2bc14b29ad4 else 0) else (if b==65 then 0x4cf0dc04bf146b else 0)) else (if b<67 then (if b==66 then 0x4d663804d3f47a else 0) else (if b<68 then (if b==67 then 0x4db54424da7520 else 0) else (if b==68 then 0x4f072f44e009c3 else 0)))) else (if b<71 then (if b<70 then (if b==69 then 0x4fbda544f48490 else 0) else (if b==70 then 0x516999350a250f else 0)) else (if b<72 then (if b==71 then 0x51db0e351c4a53 else 0) else (if b<73 then (if b==72 then 0x539b39a520db03 else 0) else (if b==73 then 0x551bd9c551af26 else 0)))))))) else (if b<111 then (if b<92 then (if b<83 then (if b<78 then (if b<76 then (if b<75 then (if b==74 then 0x57deaf6552ec06 else 0) else (if b==75 then 0x58157a458025c7 else 0)) else (if b<77 then (if b==76 then 0x5836b425817397 else 0) else (if b==77 then 0x58c824e5840706 else 0))) else (if b<80 then (if b<79 then (if b==78 then 0x5c632315997fe6 else 0) else (if b==79 then 0x5d199915c8f497 else 0)) else (if b<81 then (if b==80 then 0x5ece4695dabafd else 0) else (if b<82 then (if b==81 then 0x5f7951b5eea665 else 0) else (if b==82 then 0x5fa3eea5f84bc9 else 0))))) else (if b<87 then (if b<85 then (if b<84 then (if b==83 then 0x603f1716002b14 else 0) else (if b==84 then 0x605b7b7605a64a else 0)) else (if b<86 then (if b==85 then 0x61197e8608a7f4 else 0) else (if b==86 then 0x61b65d061a4509 else 0))) else (if b<89 then (if b<88 then (if b==87 then 0x62a6af961cff48 else 0) else (if b==88 then 0x632a83962b5f25 else 0)) else (if b<90 then (if b==89 then 0x636c685635d259 else 0) else (if b<91 then (if b==90 then 0x6485bec637fe2a else 0) else (if b==91 then 0x664df466561f3a else 0)))))) else (if b<101 then (if b<96 then (if b<94 then (if b<93 then (if b==92 then 0x68456d666b7192 else 0) else (if b==93 then 0x69182536869bd1 else 0)) else (if b<95 then (if b==94 then 0x6a18b9769f6ee2 else 0) else (if b==95 then 0x6a801056a6ceaa else 0))) else (if b<98 then (if b<97 then (if b==96 then 0x6bf04df6b9e957 else 0) else (if b==97 then 0x6cba1356c039d5 else 0)) else (if b<99 then (if b==98 then 0x6de621d6d61f96 else 0) else (if b<100 then (if b==99 then 0x6e80eb56e5b24b else 0) else (if b==100 then 0x70893546f68f95 else 0))))) else (if b<106 then (if b<103 then (if b<102 then (if b==101 then 0x71972f771132a8 else 0) else (if b==102 then 0x71addf771a91d7 else 0)) else (if b<104 then (if b==103 then 0x73ca00d73c8cfe else 0) else (if b<105 then (if b==104 then 0x75e4c4874417d7 else 0) else (if b==105 then 0x7abf1767a4727a else 0)))) else (if b<108 then (if b<107 then (if b==106 then 0x7e1f90a7ac51c5 else 0) else (if b==107 then 0x7e9242c7e2ed36 else 0)) else (if b<109 then (if b==108 then 0x7f80efb7f48782 else 0) else (if b<110 then (if b==109 then 0x80ced7b7f9e87c else 0) else (if b==110 then 0x82023ce8195fb6 else 0))))))) else (if b<129 then (if b<120 then (if b<115 then (if b<113 then (if b<112 then (if b==111 then 0x86fd9e282e9ecb else 0) else (if b==112 then 0x895f02e8824647 else 0)) else (if b<114 then (if b==113 then 0x8a5e67789ad499 else 0) else (if b==114 then 0x8c7fd958c34e62 else 0))) else (if b<117 then (if b<116 then (if b==115 then 0x8e6d1b38e30c0f else 0) else (if b==116 then 0x9066ef7904e9a1 else 0)) else (if b<118 then (if b==117 then 0x923aef89105101 else 0) else (if b<119 then (if b==118 then 0x933b83c9245c06 else 0) else (if b==119 then 0x94f6a11937038a else 0))))) else (if b<124 then (if b<122 then (if b<121 then (if b==120 then 0x9751a6d9589cc0 else 0) else (if b==121 then 0x98081cd97aaabe else 0)) else (if b<123 then (if b==122 then 0x9abea0c994c06d else 0) else (if b==123 then 0x9ba18159aeb0b5 else 0))) else (if b<126 then (if b<125 then (if b==124 then 0x9d7b1df9beb9f9 else 0) else (if b==125 then 0xa3b544aa183a43 else 0)) else (if b<127 then (if b==126 then 0xa520d28a4d451e else 0) else (if b<128 then (if b==127 then 0xa8e5680a7f8ba6 else 0) else (if b==128 then 0xaa858c8a957ed7 else 0)))))) else (if b<138 then (if b<133 then (if b<131 then (if b<130 then (if b==129 then 0xaba6ec1ab5a9c1 else 0) else (if b==130 then 0xac7d6b7abb8da1 else 0)) else (if b<132 then (if b==131 then 0xb2ca87eaced9f3 else 0) else (if b==132 then 0xb52b022b456e44 else 0))) else (if b<135 then (if b<134 then (if b==133 then 0xb60cef9b556799 else 0) else (if b==134 then 0xb6f05afb62e78c else 0)) else (if b<136 then (if b==135 then 0xb9b8ddcb82ea25 else 0) else (if b<137 then (if b==136 then 0xc71d8b2bedbba5 else 0) else (if b==137 then 0xc91db4bc7d4012 else 0))))) else (if b<143 then (if b<140 then (if b<139 then (if b==138 then 0xca9c73cc9d42ab else 0) else (if b==139 then 0xccf6ddbcc4067b else 0)) else (if b<141 then (if b==140 then 0xcef7074ce40914 else 0) else (if b<142 then (if b==141 then 0xd1d4bdbcf1dd70 else 0) else (if b==142 then 0xd5c8b74d512414 else 0)))) else (if b<145 then (if b<144 then (if b==143 then 0xd75989cd6a313c else 0) else (if b==144 then 0xdca543dd95c0a9 else 0)) else (if b<146 then (if b==145 then 0xf4a13c1dd4e360 else 0) else (if b<147 then (if b==146 then 0xf7a1782f79cb62 else 0) else (if b==147 then 0xfaab5dff824e1b else 0))))))))) else 0) else (if a==7 then (if b<31 then (if b<15 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x17661201563e3 else 0) else (if b<2 then (if b==1 then 0x3dcae702e36f4 else 0) else (if b==2 then 0x8c74e4042e66f else 0))) else (if b<5 then (if b<4 then (if b==3 then 0xcd4b460c1e3e6 else 0) else (if b==4 then 0x11ad7f30e02abf else 0)) else (if b<6 then (if b==5 then 0x126ee7a12405d0 else 0) else (if b==6 then 0x1424f2f136e7cf else 0)))) else (if b<11 then (if b<9 then (if b<8 then (if b==7 then 0x151d795147e3d2 else 0) else (if b==8 then 0x175db0a1621843 else 0)) else (if b<10 then (if b==9 then 0x193fc1a17e73a2 else 0) else (if b==10 then 0x1a4055e1a18da9 else 0))) else (if b<13 then (if b<12 then (if b==11 then 0x1b242f31a6db93 else 0) else (if b==12 then 0x2087c361e5c505 else 0)) else (if b<14 then (if b==13 then 0x254be78246188a else 0) else (if b==14 then 0x26025d82568074 else 0))))) else (if b<23 then (if b<19 then (if b<17 then (if b<16 then (if b==15 then 0x2833fdf27971f7 else 0) else (if b==16 then 0x28a5087284d957 else 0)) else (if b<18 then (if b==17 then 0x29ea0942933934 else 0) else (if b==18 then 0x2bbb2fd2a79088 else 0))) else (if b<21 then (if b<20 then (if b==19 then 0x2d34ba12c71a5d else 0) else (if b==20 then 0x30965a62f95c62 else 0)) else (if b<22 then (if b==21 then 0x332924532d691b else 0) else (if b==22 then 0x34b8a2b33df9a5 else 0)))) else (if b<27 then (if b<25 then (if b<24 then (if b==23 then 0x395b46235b936f else 0) else (if b==24 then 0x3c626573c00a47 else 0)) else (if b<26 then (if b==25 then 0x436e305413c8fe else 0) else (if b==26 then 0x44610c24424a65 else 0))) else (if b<29 then (if b<28 then (if b==27 then 0x453b739447d708 else 0) else (if b==28 then 0x474c78a45f1e99 else 0)) else (if b<30 then (if b==29 then 0x48139c547a1d7b else 0) else (if b==30 then 0x50259265012430 else 0)))))) else (if b<47 then (if b<39 then (if b<35 then (if b<33 then (if b<32 then (if b==31 then 0x51f6f6c50dc086 else 0) else (if b==32 then 0x53ea27e53530e9 else 0)) else (if b<34 then (if b==33 then 0x55c059954eabc2 else 0) else (if b==34 then 0x58b890758021a7 else 0))) else (if b<37 then (if b<36 then (if b==35 then 0x5902aeb58c3615 else 0) else (if b==36 then 0x5f5ba4259b924b else 0)) else (if b<38 then (if b==37 then 0x60121a25f7dd60 else 0) else (if b==38 then 0x6111af7605b397 else 0)))) else (if b<43 then (if b<41 then (if b<40 then (if b==39 then 0x6ba0613662431f else 0) else (if b==40 then 0x6c8a3dd6c56d73 else 0)) else (if b<42 then (if b==41 then 0x6efe7426e8877a else 0) else (if b==42 then 0x71e549670a1ce6 else 0))) else (if b<45 then (if b<44 then (if b==43 then 0x747d23e724b837 else 0) else (if b==44 then 0x77c9b017488e48 else 0)) else (if b<46 then (if b==45 then 0x7bd41a87ad4853 else 0) else (if b==46 then 0x7d6dfbe7c8a908 else 0))))) else (if b<55 then (if b<51 then (if b<49 then (if b<48 then (if b==47 then 0x8fc8e128b1c89f else 0) else (if b==48 then 0x909f6088fdacf2 else 0)) else (if b<50 then (if b==49 then 0x9c509769a506dd else 0) else (if b==50 then 0xa5b01dd9ddad2d else 0))) else (if b<53 then (if b<52 then (if b==51 then 0xa858582a66693d else 0) else (if b==52 then 0xabf5f63ab3f803 else 0)) else (if b<54 then (if b==53 then 0xad3fa9cac5b401 else 0) else (if b==54 then 0xaebe68dadf61fc else 0)))) else (if b<59 then (if b<57 then (if b<56 then (if b==55 then 0xba80affb5f6b2c else 0) else (if b==56 then 0xc0c738ebd7dffa else 0)) else (if b<58 then (if b==57 then 0xd4f6983c128fee else 0) else (if b==58 then 0xdd4df40d5ad0e3 else 0))) else (if b<61 then (if b<60 then (if b==59 then 0xf193f9eea19273 else 0) else (if b==60 then 0xf2948e2f24a6fe else 0)) else (if b<62 then (if b==61 then 0xf557b21f4a13c1 else 0) else (if b==62 then 0xf83f1c2f8344a9 else 0))))))) else 0)) else (if a<9 then (if a==8 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x3618ebd0cc6fd8 else 0) else (if b==1 then 0x44340f3437d993 else 0)) else (if b<3 then (if b==2 then 0x4533a48447d2e8 else 0) else (if b<4 then (if b==3 then 0x724b4175f6e419 else 0) else (if b==4 then 0x753357e747ce1e else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x8a8888e89d212e else 0) else (if b==6 then 0xac5afe1907d352 else 0)) else (if b<8 then (if b==7 then 0xdc9f252c7d3df2 else 0) else (if b<9 then (if b==8 then 0xf83eda2e8505c0 else 0) else (if b==9 then 0xf93f6e6 else 0))))) else 0) else (if a==9 then (if b==0 then 0x907cf32 else 0) else 0))))
def dB (a b:Nat):Nat:=(if a<2 then (if a<1 then (if a==0 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x6c000001b else 0) else (if b==1 then 0x36000000d8000 else 0)) else (if b<3 then (if b==2 then 0x420084108021 else 0) else (if b==3 then 0x2100420840108 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x21b0420000103 else 0) else (if b==5 then 0x80207b40108 else 0)) else (if b<7 then (if b==6 then 0x1080236108123 else 0) else (if b==7 then 0x37b0631148121 else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x290247bd8108 else 0) else (if b==9 then 0x21b0200108361 else 0)) else (if b<11 then (if b==10 then 0x24202852d8142 else 0) else (if b==11 then 0x5b00851d8100 else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x2100625188371 else 0) else (if b==13 then 0x2210242318363 else 0)) else (if b<15 then (if b==14 then 0x21006e1318163 else 0) else (if b==15 then 0x23b0463000100 else 0))))) else 0) else (if a==1 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x21b06e0948129 else 0) else (if b==1 then 0x6300c7b40100 else 0)) else (if b<3 then (if b==2 then 0x2280200108121 else 0) else (if b==3 then 0x4206c5100100 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x20802003d8363 else 0) else (if b==5 then 0x1b0205b00102 else 0)) else (if b<7 then (if b==6 then 0x205188231 else 0) else (if b==7 then 0x2100436040100 else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x2090001b10042 else 0) else (if b==9 then 0x2106c7bd8042 else 0)) else (if b<11 then (if b==10 then 0x37204b7108023 else 0) else (if b==11 then 0x7b00c70d8310 else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x1b06002d8143 else 0) else (if b==13 then 0x1b06c0210062 else 0)) else (if b<15 then (if b==14 then 0x3b00428d811b else 0) else (if b==15 then 0x21b0436310142 else 0))))) else 0)) else (if a<3 then (if a==2 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x5b06c4048000 else 0) else (if b==1 then 0x3b0200ad814a else 0)) else (if b<3 then (if b==2 then 0x240258042 else 0) else (if b==3 then 0x3690252000300 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x200201080330 else 0) else (if b==5 then 0x12906f68d8108 else 0)) else (if b<7 then (if b==6 then 0x23b06e21d8361 else 0) else (if b==7 then 0x21006a004011b else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x2100460840368 else 0) else (if b==9 then 0x20006c58d8318 else 0)) else (if b<11 then (if b==10 then 0x21b0004210162 else 0) else (if b==11 then 0x2000004948369 else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x2000241180310 else 0) else (if b==13 then 0x210020010011b else 0)) else (if b<15 then (if b==14 then 0x80204a5036a else 0) else (if b==15 then 0x200000718823b else 0))))) else 0) else (if a==3 then (if b<3 then (if b<1 then (if b==0 then 0x219042184010a else 0) else (if b<2 then (if b==1 then 0x28094813b else 0) else (if b==2 then 0x21006f684037b else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x41b5014a else 0) else (if b==4 then 0x36906d32d8372 else 0)) else (if b<6 then (if b==5 then 0x36300c7bc0378 else 0) else (if b==6 then 0x3180637b40368 else 0)))) else 0)))
def sP (k:Nat):Nat:=(if k<601 then (if k<300 then (if k<150 then (if k<75 then (if k<37 then (if k<18 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then (if k==0 then 0x1424208 else 0) else (if k==1 then 0x62420b else 0)) else (if k<3 then (if k==2 then 0x142468c else 0) else (if k==3 then 0x1e38280 else 0))) else (if k<6 then (if k<5 then (if k==4 then 0x2038280 else 0) else (if k==5 then 0x624691 else 0)) else (if k<7 then (if k==6 then 0xe34602 else 0) else (if k<8 then (if k==7 then 0xa4800a else 0) else (if k==8 then 0x800513 else 0))))) else (if k<13 then (if k<11 then (if k<10 then (if k==9 then 0x28a13 else 0) else (if k==10 then 0x1454984 else 0)) else (if k<12 then (if k==11 then 0x2c14900 else 0) else (if k==12 then 0x1a5c20a else 0))) else (if k<15 then (if k<14 then (if k==13 then 0x1808518 else 0) else (if k==14 then 0x40cc8d else 0)) else (if k<16 then (if k==15 then 0x66069a else 0) else (if k<17 then (if k==16 then 0x386c100 else 0) else (if k==17 then 0x1a5c90a else 0)))))) else (if k<27 then (if k<22 then (if k<20 then (if k<19 then (if k==18 then 0x2e0019f else 0) else (if k==19 then 0x28c20 else 0)) else (if k<21 then (if k==20 then 0x4484b84 else 0) else (if k==21 then 0x368c100 else 0))) else (if k<24 then (if k<23 then (if k==22 then 0xa9000a else 0) else (if k==23 then 0x2e10509 else 0)) else (if k<25 then (if k==24 then 0x42908d else 0) else (if k<26 then (if k==25 then 0x67468c else 0) else (if k==26 then 0x1c24280 else 0))))) else (if k<32 then (if k<29 then (if k<28 then (if k==27 then 0x80800a else 0) else (if k==28 then 0x801285 else 0)) else (if k<30 then (if k==29 then 0x98317 else 0) else (if k<31 then (if k==30 then 0x144d384 else 0) else (if k==31 then 0x1235404 else 0)))) else (if k<34 then (if k<33 then (if k==32 then 0x4034b83 else 0) else (if k==33 then 0x800198 else 0)) else (if k<35 then (if k==34 then 0x43d485 else 0) else (if k<36 then (if k==35 then 0x541c68c else 0) else (if k==36 then 0x365c100 else 0))))))) else (if k<56 then (if k<46 then (if k<41 then (if k<39 then (if k<38 then (if k==37 then 0x1a1158a else 0) else (if k==38 then 0x4b81ac else 0)) else (if k<40 then (if k==39 then 0x4c1784 else 0) else (if k==40 then 0x146069a else 0))) else (if k<43 then (if k<42 then (if k==41 then 0xe48108 else 0) else (if k==42 then 0xa4800a else 0)) else (if k<44 then (if k==43 then 0x800531 else 0) else (if k<45 then (if k==44 then 0x28985 else 0) else (if k==45 then 0x146c317 else 0))))) else (if k<51 then (if k<48 then (if k<47 then (if k==46 then 0x3c34b84 else 0) else (if k==47 then 0xa1000a else 0)) else (if k<49 then (if k==48 then 0x800516 else 0) else (if k<50 then (if k==49 then 0x441485 else 0) else (if k==50 then 0x61c691 else 0)))) else (if k<53 then (if k<52 then (if k==51 then 0xe5c20b else 0) else (if k==52 then 0x5e11703 else 0)) else (if k<54 then (if k==53 then 0x809930 else 0) else (if k<55 then (if k==54 then 0x4a8c8d else 0) else (if k==55 then 0x61c6b3 else 0)))))) else (if k<65 then (if k<60 then (if k<58 then (if k<57 then (if k==56 then 0x5834d02 else 0) else (if k==57 then 0x1a8c90a else 0)) else (if k<59 then (if k==58 then 0x18ac509 else 0) else (if k==59 then 0xc38d else 0))) else (if k<62 then (if k<61 then (if k==60 then 0x14a4b84 else 0) else (if k==61 then 0x3a34202 else 0)) else (if k<63 then (if k==62 then 0x1a5c92a else 0) else (if k<64 then (if k==63 then 0x42c509 else 0) else (if k==64 then 0x100c392 else 0))))) else (if k<70 then (if k<67 then (if k<66 then (if k==65 then 0x141c202 else 0) else (if k==66 then 0xe3422b else 0)) else (if k<68 then (if k==67 then 0xc0808a else 0) else (if k<69 then (if k==68 then 0x801ab4 else 0) else (if k==69 then 0x28997 else 0)))) else (if k<72 then (if k<71 then (if k==70 then 0x14d8284 else 0) else (if k==71 then 0xe34602 else 0)) else (if k<73 then (if k==72 then 0x1a11583 else 0) else (if k<74 then (if k==73 then 0x6e49507 else 0) else (if k==74 then 0x80c48d else 0)))))))) else (if k<112 then (if k<93 then (if k<84 then (if k<79 then (if k<77 then (if k<76 then (if k==75 then 0x61c6b8 else 0) else (if k==76 then 0x5e18239 else 0)) else (if k<78 then (if k==77 then 0x808030 else 0) else (if k==78 then 0x28f17 else 0))) else (if k<81 then (if k<80 then (if k==79 then 0x1268201 else 0) else (if k==80 then 0x744810a else 0)) else (if k<82 then (if k==81 then 0xc38d else 0) else (if k<83 then (if k==82 then 0x1424292 else 0) else (if k==83 then 0x1a48110 else 0))))) else (if k<88 then (if k<86 then (if k<85 then (if k==84 then 0x76c03a0 else 0) else (if k==85 then 0xef0684 else 0)) else (if k<87 then (if k==86 then 0x4e48130 else 0) else (if k==87 then 0xcc0d else 0))) else (if k<90 then (if k<89 then (if k==88 then 0x12dc201 else 0) else (if k==89 then 0x240800a else 0)) else (if k<91 then (if k==90 then 0x76283be else 0) else (if k<92 then (if k==91 then 0x7ebc284 else 0) else (if k==92 then 0x344810a else 0)))))) else (if k<102 then (if k<97 then (if k<95 then (if k<94 then (if k==93 then 0xcc0d else 0) else (if k==94 then 0x2674284 else 0)) else (if k<96 then (if k==95 then 0xa11c8a else 0) else (if k==96 then 0xd786 else 0))) else (if k<99 then (if k<98 then (if k==97 then 0x3a14240 else 0) else (if k==98 then 0x464810a else 0)) else (if k<100 then (if k==99 then 0x2838d else 0) else (if k<101 then (if k==100 then 0x3018d02 else 0) else (if k==101 then 0xc5c20a else 0))))) else (if k<107 then (if k<104 then (if k<103 then (if k==102 then 0x40d08d else 0) else (if k==103 then 0x5e19e92 else 0)) else (if k<105 then (if k==104 then 0x34080b0 else 0) else (if k<106 then (if k==105 then 0x40cc0d else 0) else (if k==106 then 0xe34604 else 0)))) else (if k<109 then (if k<108 then (if k==107 then 0x1a68103 else 0) else (if k==108 then 0x40c3a0 else 0)) else (if k<110 then (if k==109 then 0x3a34d04 else 0) else (if k<111 then (if k==110 then 0x1b04203 else 0) else (if k==111 then 0xc3c2 else 0))))))) else (if k<131 then (if k<121 then (if k<116 then (if k<114 then (if k<113 then (if k==112 then 0xe16192 else 0) else (if k==113 then 0x8ec00a else 0)) else (if k<115 then (if k==114 then 0x88397 else 0) else (if k==115 then 0x589c902 else 0))) else (if k<118 then (if k<117 then (if k==116 then 0x881000a else 0) else (if k==117 then 0x40ce86 else 0)) else (if k<119 then (if k==118 then 0x3a34292 else 0) else (if k<120 then (if k==119 then 0x8ec10a else 0) else (if k==120 then 0x89785 else 0))))) else (if k<126 then (if k<123 then (if k<122 then (if k==121 then 0x5868902 else 0) else (if k==122 then 0x80968a else 0)) else (if k<124 then (if k==123 then 0x20ce8d else 0) else (if k<125 then (if k==124 then 0x5e14240 else 0) else (if k==125 then 0x80a28a else 0)))) else (if k<128 then (if k<127 then (if k==126 then 0x8c29785 else 0) else (if k==127 then 0x5e14202 else 0)) else (if k<129 then (if k==128 then 0x240800a else 0) else (if k<130 then (if k==129 then 0x28ea3 else 0) else (if k==130 then 0x3678282 else 0)))))) else (if k<140 then (if k<135 then (if k<133 then (if k<132 then (if k==131 then 0xa0800a else 0) else (if k==132 then 0x11c518 else 0)) else (if k<134 then (if k==133 then 0x9018b84 else 0) else (if k==134 then 0x8ec003 else 0))) else (if k<137 then (if k<136 then (if k==135 then 0x88485 else 0) else (if k==136 then 0x1214245 else 0)) else (if k<138 then (if k==137 then 0x91800a else 0) else (if k<139 then (if k==138 then 0x28485 else 0) else (if k==139 then 0x5214202 else 0))))) else (if k<145 then (if k<142 then (if k<141 then (if k==140 then 0x8211d8a else 0) else (if k==141 then 0xc48d else 0)) else (if k<143 then (if k==142 then 0x3a80b84 else 0) else (if k<144 then (if k==143 then 0x92400a else 0) else (if k==144 then 0x428485 else 0)))) else (if k<147 then (if k<146 then (if k==145 then 0xe35384 else 0) else (if k==146 then 0x2e1002a else 0)) else (if k<148 then (if k==147 then 0x28f06 else 0) else (if k<149 then (if k==148 then 0x4225384 else 0) else (if k==149 then 0x341000a else 0))))))))) else (if k<225 then (if k<187 then (if k<168 then (if k<159 then (if k<154 then (if k<152 then (if k<151 then (if k==150 then 0x7628486 else 0) else (if k==151 then 0xe34b84 else 0)) else (if k<153 then (if k==152 then 0x8b800a else 0) else (if k==153 then 0xd097 else 0))) else (if k<156 then (if k<155 then (if k==154 then 0x5868101 else 0) else (if k==155 then 0x460800a else 0)) else (if k<157 then (if k==156 then 0x428c1d else 0) else (if k<158 then (if k==157 then 0xe34b92 else 0) else (if k==158 then 0x341010a else 0))))) else (if k<163 then (if k<161 then (if k<160 then (if k==159 then 0xc48d else 0) else (if k==160 then 0xf28b92 else 0)) else (if k<162 then (if k==161 then 0x881008a else 0) else (if k==162 then 0xd786 else 0))) else (if k<165 then (if k<164 then (if k==163 then 0x4214902 else 0) else (if k==164 then 0x8ec10a else 0)) else (if k<166 then (if k==165 then 0x76297a3 else 0) else (if k<167 then (if k==166 then 0x5f28284 else 0) else (if k==167 then 0x464810a else 0)))))) else (if k<177 then (if k<172 then (if k<170 then (if k<169 then (if k==168 then 0x4b452f else 0) else (if k==169 then 0x541c684 else 0)) else (if k<171 then (if k==170 then 0x4648101 else 0) else (if k==171 then 0x760052f else 0))) else (if k<174 then (if k<173 then (if k==172 then 0x1425184 else 0) else (if k==173 then 0x9634d02 else 0)) else (if k<175 then (if k==174 then 0x2400187 else 0) else (if k<176 then (if k==175 then 0x2284a3 else 0) else (if k==176 then 0x1235b84 else 0))))) else (if k<182 then (if k<179 then (if k<178 then (if k==177 then 0x9810103 else 0) else (if k==178 then 0xc038d else 0)) else (if k<180 then (if k==179 then 0x128c901 else 0) else (if k<181 then (if k==180 then 0x240800a else 0) else (if k==181 then 0x284a3 else 0)))) else (if k<184 then (if k<183 then (if k==182 then 0x1328292 else 0) else (if k==183 then 0x8ec00a else 0)) else (if k<185 then (if k==184 then 0x28e97 else 0) else (if k<186 then (if k==185 then 0x3a5c902 else 0) else (if k==186 then 0x8b800a else 0))))))) else (if k<206 then (if k<196 then (if k<191 then (if k<189 then (if k<188 then (if k==187 then 0xd617 else 0) else (if k==188 then 0x9a14902 else 0)) else (if k<190 then (if k==189 then 0x821010a else 0) else (if k==190 then 0x102838d else 0))) else (if k<193 then (if k<192 then (if k==191 then 0xe18902 else 0) else (if k==192 then 0x80a703 else 0)) else (if k<194 then (if k==193 then 0xc3c1 else 0) else (if k<195 then (if k==194 then 0xf2a084 else 0) else (if k==195 then 0x344810a else 0))))) else (if k<201 then (if k<198 then (if k<197 then (if k==196 then 0xd60d else 0) else (if k==197 then 0x1424b92 else 0)) else (if k<199 then (if k==198 then 0x3410100 else 0) else (if k<200 then (if k==199 then 0x200518 else 0) else (if k==200 then 0x1424b92 else 0)))) else (if k<203 then (if k<202 then (if k==201 then 0x4018902 else 0) else (if k==202 then 0x2e1182f else 0)) else (if k<204 then (if k==203 then 0x67500d else 0) else (if k<205 then (if k==204 then 0xc5c200 else 0) else (if k==205 then 0x4001cf else 0)))))) else (if k<215 then (if k<210 then (if k<208 then (if k<207 then (if k==206 then 0x14b031a else 0) else (if k==207 then 0x1a5c201 else 0)) else (if k<209 then (if k==208 then 0x341052c else 0) else (if k==209 then 0x624686 else 0))) else (if k<212 then (if k<211 then (if k==210 then 0x5834d02 else 0) else (if k==211 then 0x3408083 else 0)) else (if k<213 then (if k==212 then 0xd60d else 0) else (if k<214 then (if k==213 then 0x3b04202 else 0) else (if k==214 then 0x464810a else 0))))) else (if k<220 then (if k<217 then (if k<216 then (if k==215 then 0x429786 else 0) else (if k==216 then 0x4234292 else 0)) else (if k<218 then (if k==217 then 0x4648003 else 0) else (if k<219 then (if k==218 then 0x28486 else 0) else (if k==219 then 0x588dd82 else 0)))) else (if k<222 then (if k<221 then (if k==220 then 0x4611d8a else 0) else (if k==221 then 0x80c48d else 0)) else (if k<223 then (if k==222 then 0xe35417 else 0) else (if k<224 then (if k==223 then 0x4b8083 else 0) else (if k==224 then 0x4c1784 else 0)))))))) else (if k<262 then (if k<243 then (if k<234 then (if k<229 then (if k<227 then (if k<226 then (if k==225 then 0x1235192 else 0) else (if k==226 then 0x825c203 else 0)) else (if k<228 then (if k==227 then 0xd60d else 0) else (if k==228 then 0x5880b81 else 0))) else (if k<231 then (if k<230 then (if k==229 then 0xc6800a else 0) else (if k==230 then 0xc4a0 else 0)) else (if k<232 then (if k==231 then 0xe5de92 else 0) else (if k<233 then (if k==232 then 0x2e11d8a else 0) else (if k==233 then 0x40ce8d else 0))))) else (if k<238 then (if k<236 then (if k<235 then (if k==234 then 0x3a35384 else 0) else (if k==235 then 0x8b800a else 0)) else (if k<237 then (if k==236 then 0x40c4a7 else 0) else (if k==237 then 0x3a34b92 else 0))) else (if k<240 then (if k<239 then (if k==238 then 0x804003 else 0) else (if k==239 then 0x284c1 else 0)) else (if k<241 then (if k==240 then 0x1341384 else 0) else (if k<242 then (if k==241 then 0x7a4800a else 0) else (if k==242 then 0x428485 else 0)))))) else (if k<252 then (if k<247 then (if k<245 then (if k<244 then (if k==243 then 0x9a34292 else 0) else (if k==244 then 0x2408003 else 0)) else (if k<246 then (if k==245 then 0x28f05 else 0) else (if k==246 then 0xedc902 else 0))) else (if k<249 then (if k<248 then (if k==247 then 0x80400a else 0) else (if k==248 then 0x28985 else 0)) else (if k<250 then (if k==249 then 0x2614202 else 0) else (if k<251 then (if k==250 then 0x80800a else 0) else (if k==251 then 0x828a9e else 0))))) else (if k<257 then (if k<254 then (if k<253 then (if k==252 then 0xf286c1 else 0) else (if k==253 then 0x808003 else 0)) else (if k<255 then (if k==254 then 0x4290a7 else 0) else (if k<256 then (if k==255 then 0x3035384 else 0) else (if k==256 then 0x2e48003 else 0)))) else (if k<259 then (if k<258 then (if k==257 then 0x228486 else 0) else (if k==258 then 0xa234b84 else 0)) else (if k<260 then (if k==259 then 0x1a9c203 else 0) else (if k<261 then (if k==260 then 0x804509 else 0) else (if k==261 then 0x14246a7 else 0))))))) else (if k<281 then (if k<271 then (if k<266 then (if k<264 then (if k<263 then (if k==262 then 0x1a9c202 else 0) else (if k==263 then 0x400509 else 0)) else (if k<265 then (if k==264 then 0x1498292 else 0) else (if k==265 then 0x949c200 else 0))) else (if k<268 then (if k<267 then (if k==266 then 0x808509 else 0) else (if k==267 then 0x60bc34c else 0)) else (if k<269 then (if k==268 then 0x1a18d02 else 0) else (if k<270 then (if k==269 then 0x4001ac else 0) else (if k==270 then 0x4474284 else 0))))) else (if k<276 then (if k<273 then (if k<272 then (if k==271 then 0x129c200 else 0) else (if k==272 then 0x2408552 else 0)) else (if k<274 then (if k==273 then 0x1460685 else 0) else (if k<275 then (if k==274 then 0x2e11700 else 0) else (if k==275 then 0x4648187 else 0)))) else (if k<278 then (if k<277 then (if k==276 then 0x624686 else 0) else (if k==277 then 0xb0c200 else 0)) else (if k<279 then (if k==278 then 0x4e10507 else 0) else (if k<280 then (if k==279 then 0x6246c1 else 0) else (if k==280 then 0xa1012e else 0)))))) else (if k<290 then (if k<285 then (if k<283 then (if k<282 then (if k==281 then 0x80001af else 0) else (if k==282 then 0x141c292 else 0)) else (if k<284 then (if k==283 then 0x4034b81 else 0) else (if k==284 then 0x24101ac else 0))) else (if k<287 then (if k<286 then (if k==285 then 0x141c697 else 0) else (if k==286 then 0xa10101 else 0)) else (if k<288 then (if k==287 then 0x20112f else 0) else (if k<289 then (if k==288 then 0x4424284 else 0) else (if k==289 then 0x1236084 else 0))))) else (if k<295 then (if k<292 then (if k<291 then (if k==290 then 0xc10103 else 0) else (if k==291 then 0x2c17d3 else 0)) else (if k<293 then (if k==292 then 0x1236084 else 0) else (if k<294 then (if k==293 then 0x1a9c203 else 0) else (if k==294 then 0x40c4d0 else 0)))) else (if k<297 then (if k<296 then (if k==295 then 0x5e8c904 else 0) else (if k==296 then 0xa1000a else 0)) else (if k<298 then (if k==297 then 0x28986 else 0) else (if k<299 then (if k==298 then 0x128c904 else 0) else (if k==299 then 0x8ad68a else 0)))))))))) else (if k<450 then (if k<375 then (if k<337 then (if k<318 then (if k<309 then (if k<304 then (if k<302 then (if k<301 then (if k==300 then 0x40c38d else 0) else (if k==301 then 0xe35b92 else 0)) else (if k<303 then (if k==302 then 0x2408003 else 0) else (if k==303 then 0x428c17 else 0))) else (if k<306 then (if k<305 then (if k==304 then 0xe36a04 else 0) else (if k==305 then 0x2e48003 else 0)) else (if k<307 then (if k==306 then 0x2283a0 else 0) else (if k<308 then (if k==307 then 0xaabc304 else 0) else (if k==308 then 0x1a9c230 else 0))))) else (if k<313 then (if k<311 then (if k<310 then (if k==309 then 0xc4ca else 0) else (if k==310 then 0x1280292 else 0)) else (if k<312 then (if k==311 then 0xa0800a else 0) else (if k==312 then 0x28c56 else 0))) else (if k<315 then (if k<314 then (if k==313 then 0x9a14202 else 0) else (if k==314 then 0x241000a else 0)) else (if k<316 then (if k==315 then 0x1028497 else 0) else (if k<317 then (if k==316 then 0xe18202 else 0) else (if k==317 then 0xa10003 else 0)))))) else (if k<327 then (if k<322 then (if k<320 then (if k<319 then (if k==318 then 0x43c521 else 0) else (if k==319 then 0x5834d04 else 0)) else (if k<321 then (if k==320 then 0xd04203 else 0) else (if k==321 then 0xc48d else 0))) else (if k<324 then (if k<323 then (if k==322 then 0x4224284 else 0) else (if k==323 then 0x8096a2 else 0)) else (if k<325 then (if k==324 then 0xd60d else 0) else (if k<326 then (if k==325 then 0x588c902 else 0) else (if k==326 then 0x80808a else 0))))) else (if k<332 then (if k<329 then (if k<328 then (if k==327 then 0xd6b86 else 0) else (if k==328 then 0xb014902 else 0)) else (if k<330 then (if k==329 then 0x2e4810a else 0) else (if k<331 then (if k==330 then 0x80cc0d else 0) else (if k==331 then 0x4224685 else 0)))) else (if k<334 then (if k<333 then (if k==332 then 0x2e4820a else 0) else (if k==333 then 0xce8d else 0)) else (if k<335 then (if k==334 then 0xe5e604 else 0) else (if k<336 then (if k==335 then 0xa0800a else 0) else (if k==336 then 0x28d9d else 0))))))) else (if k<356 then (if k<346 then (if k<341 then (if k<339 then (if k<338 then (if k==337 then 0x30b1182 else 0) else (if k==338 then 0x80800a else 0)) else (if k<340 then (if k==339 then 0x28eba else 0) else (if k==340 then 0x1216604 else 0))) else (if k<343 then (if k<342 then (if k==341 then 0x1a1410a else 0) else (if k==342 then 0x20cc56 else 0)) else (if k<344 then (if k==343 then 0x68bc302 else 0) else (if k<345 then (if k==344 then 0x808030 else 0) else (if k==345 then 0x8c2406 else 0))))) else (if k<351 then (if k<348 then (if k<347 then (if k==346 then 0x12353bd else 0) else (if k==347 then 0x808003 else 0)) else (if k<349 then (if k==348 then 0x42ac85 else 0) else (if k<350 then (if k==349 then 0xe1495a else 0) else (if k==350 then 0x80400a else 0)))) else (if k<353 then (if k<352 then (if k==351 then 0x29885 else 0) else (if k==352 then 0xb614202 else 0)) else (if k<354 then (if k==353 then 0x80800a else 0) else (if k<355 then (if k==354 then 0x5c290c1 else 0) else (if k==355 then 0x7ebc284 else 0)))))) else (if k<365 then (if k<360 then (if k<358 then (if k<357 then (if k==356 then 0xa48103 else 0) else (if k==357 then 0xe88d else 0)) else (if k<359 then (if k==358 then 0x1219b92 else 0) else (if k==359 then 0x1b04203 else 0))) else (if k<362 then (if k<361 then (if k==360 then 0xc3bc else 0) else (if k==361 then 0x4c14202 else 0)) else (if k<363 then (if k==362 then 0xa1010a else 0) else (if k<364 then (if k==363 then 0x7628c0d else 0) else (if k==364 then 0x4234b84 else 0))))) else (if k<370 then (if k<367 then (if k<366 then (if k==365 then 0x4b8003 else 0) else (if k==366 then 0xc1604 else 0)) else (if k<368 then (if k==367 then 0x3a9c902 else 0) else (if k<369 then (if k==368 then 0x1a9c20a else 0) else (if k==369 then 0xc4dc else 0)))) else (if k<372 then (if k<371 then (if k==370 then 0xe14902 else 0) else (if k==371 then 0x2e12ea2 else 0)) else (if k<373 then (if k==372 then 0x760c38d else 0) else (if k<374 then (if k==373 then 0x60bc304 else 0) else (if k==374 then 0x46080b2 else 0)))))))) else (if k<412 then (if k<393 then (if k<384 then (if k<379 then (if k<377 then (if k<376 then (if k==375 then 0x42af2f else 0) else (if k==376 then 0x5835384 else 0)) else (if k<378 then (if k==377 then 0x480800a else 0) else (if k==378 then 0x228385 else 0))) else (if k<381 then (if k<380 then (if k==379 then 0xbe18202 else 0) else (if k==380 then 0x4e08030 else 0)) else (if k<382 then (if k==381 then 0x229620 else 0) else (if k<383 then (if k==382 then 0xc0bc202 else 0) else (if k==383 then 0x808030 else 0))))) else (if k<388 then (if k<386 then (if k<385 then (if k==384 then 0x290a3 else 0) else (if k==385 then 0x3a81182 else 0)) else (if k<387 then (if k==386 then 0x80800a else 0) else (if k==387 then 0x28a9d else 0))) else (if k<390 then (if k<389 then (if k==388 then 0x9a18b84 else 0) else (if k==389 then 0x3448103 else 0)) else (if k<391 then (if k==390 then 0x20ce8d else 0) else (if k<392 then (if k==391 then 0xe34602 else 0) else (if k==392 then 0x1a14103 else 0)))))) else (if k<402 then (if k<397 then (if k<395 then (if k<394 then (if k==393 then 0x20cc20 else 0) else (if k==394 then 0x5e81182 else 0)) else (if k<396 then (if k==395 then 0x2e4820a else 0) else (if k==396 then 0xcc0d else 0))) else (if k<399 then (if k<398 then (if k==397 then 0xb014202 else 0) else (if k==398 then 0x4b800a else 0)) else (if k<400 then (if k==399 then 0xd623 else 0) else (if k<401 then (if k==400 then 0x3018d02 else 0) else (if k==401 then 0x804003 else 0))))) else (if k<407 then (if k<404 then (if k<403 then (if k==402 then 0x22b085 else 0) else (if k==403 then 0x1234b84 else 0)) else (if k<405 then (if k==404 then 0x1a5c90a else 0) else (if k<406 then (if k==405 then 0x20c3e2 else 0) else (if k==406 then 0x5e18240 else 0)))) else (if k<409 then (if k<408 then (if k==407 then 0x80a2b0 else 0) else (if k==408 then 0xc6c1786 else 0)) else (if k<410 then (if k==409 then 0x5e18202 else 0) else (if k<411 then (if k==410 then 0x4e10130 else 0) else (if k==411 then 0x20cf8d else 0))))))) else (if k<431 then (if k<421 then (if k<416 then (if k<414 then (if k<413 then (if k==412 then 0x5835182 else 0) else (if k==413 then 0xc3010a else 0)) else (if k<415 then (if k==414 then 0x760c38d else 0) else (if k==415 then 0x5f28304 else 0))) else (if k<418 then (if k<417 then (if k==416 then 0xa10130 else 0) else (if k==417 then 0x5c28f0d else 0)) else (if k<419 then (if k==418 then 0x5e11d82 else 0) else (if k<420 then (if k==419 then 0x2e11db0 else 0) else (if k==420 then 0x61c686 else 0))))) else (if k<426 then (if k<423 then (if k<422 then (if k==421 then 0xc68100 else 0) else (if k==422 then 0x8041ac else 0)) else (if k<424 then (if k==423 then 0x6b0697 else 0) else (if k<425 then (if k==424 then 0xc10101 else 0) else (if k==425 then 0xc982f else 0)))) else (if k<428 then (if k<427 then (if k==426 then 0xc68101 else 0) else (if k==427 then 0x4041ac else 0)) else (if k<429 then (if k==428 then 0x5834b84 else 0) else (if k<430 then (if k==429 then 0x4608003 else 0) else (if k==430 then 0x660e86 else 0)))))) else (if k<440 then (if k<435 then (if k<433 then (if k<432 then (if k==431 then 0xc5c902 else 0) else (if k==432 then 0x20c38d else 0)) else (if k<434 then (if k==433 then 0xa1014e else 0) else (if k==434 then 0x2408187 else 0))) else (if k<437 then (if k<436 then (if k==435 then 0xf90685 else 0) else (if k==436 then 0x2408003 else 0)) else (if k<438 then (if k==437 then 0x28c05 else 0) else (if k<439 then (if k==438 then 0x9418b92 else 0) else (if k==439 then 0x200187 else 0))))) else (if k<445 then (if k<442 then (if k<441 then (if k==440 then 0x3014902 else 0) else (if k==441 then 0x240800a else 0)) else (if k<443 then (if k==442 then 0x684305 else 0) else (if k<444 then (if k==443 then 0x4611d82 else 0) else (if k==444 then 0x760d786 else 0)))) else (if k<447 then (if k<446 then (if k==445 then 0x9418284 else 0) else (if k==446 then 0x8ec1af else 0)) else (if k<448 then (if k==447 then 0x1234305 else 0) else (if k<449 then (if k==448 then 0x4e10103 else 0) else (if k==449 then 0x61e50d else 0))))))))) else (if k<525 then (if k<487 then (if k<468 then (if k<459 then (if k<454 then (if k<452 then (if k<451 then (if k==450 then 0xa48100 else 0) else (if k==451 then 0x4283a0 else 0)) else (if k<453 then (if k==452 then 0x5e19192 else 0) else (if k==453 then 0x808003 else 0))) else (if k<456 then (if k<455 then (if k==454 then 0x1474292 else 0) else (if k==455 then 0xc10101 else 0)) else (if k<457 then (if k==456 then 0x2c32af else 0) else (if k<458 then (if k==457 then 0xc8c902 else 0) else (if k==458 then 0x76001af else 0))))) else (if k<463 then (if k<461 then (if k<460 then (if k==459 then 0x1219184 else 0) else (if k==460 then 0xa48103 else 0)) else (if k<462 then (if k==461 then 0x624686 else 0) else (if k==462 then 0xc8c900 else 0))) else (if k<465 then (if k<464 then (if k==463 then 0x800189 else 0) else (if k==464 then 0xe19417 else 0)) else (if k<466 then (if k==465 then 0x2404003 else 0) else (if k<467 then (if k==466 then 0x624323 else 0) else (if k==467 then 0x4648100 else 0)))))) else (if k<477 then (if k<472 then (if k<470 then (if k<469 then (if k==468 then 0x20c486 else 0) else (if k==469 then 0x5e18202 else 0)) else (if k<471 then (if k==470 then 0x803330 else 0) else (if k==471 then 0x581a097 else 0))) else (if k<474 then (if k<473 then (if k==472 then 0x8ec003 else 0) else (if k==473 then 0x674317 else 0)) else (if k<475 then (if k==474 then 0x80b380 else 0) else (if k<476 then (if k==475 then 0x28e85 else 0) else (if k==476 then 0xc9c202 else 0))))) else (if k<482 then (if k<479 then (if k<478 then (if k==477 then 0x40051d else 0) else (if k==478 then 0x3074284 else 0)) else (if k<480 then (if k==479 then 0x240800a else 0) else (if k<481 then (if k==480 then 0x674317 else 0) else (if k==481 then 0x2410100 else 0)))) else (if k<484 then (if k<483 then (if k==482 then 0x428397 else 0) else (if k==483 then 0x3a35384 else 0)) else (if k<485 then (if k==484 then 0x808083 else 0) else (if k<486 then (if k==485 then 0x6746a7 else 0) else (if k==486 then 0x8ed700 else 0))))))) else (if k<506 then (if k<496 then (if k<491 then (if k<489 then (if k<488 then (if k==487 then 0x40c397 else 0) else (if k==488 then 0x5e14904 else 0)) else (if k<490 then (if k==489 then 0x240800a else 0) else (if k==490 then 0x734305 else 0))) else (if k<493 then (if k<492 then (if k==491 then 0x2410101 else 0) else (if k==492 then 0x29785 else 0)) else (if k<494 then (if k==493 then 0x1214904 else 0) else (if k<495 then (if k==494 then 0x80400a else 0) else (if k==495 then 0x1424292 else 0))))) else (if k<501 then (if k<498 then (if k<497 then (if k==496 then 0x8ec12e else 0) else (if k==497 then 0xd785 else 0)) else (if k<499 then (if k==498 then 0xa48202 else 0) else (if k<500 then (if k==499 then 0x400509 else 0) else (if k==500 then 0xe1493b else 0)))) else (if k<503 then (if k<502 then (if k==501 then 0x821010a else 0) else (if k==502 then 0x61c686 else 0)) else (if k<504 then (if k==503 then 0xd04200 else 0) else (if k<505 then (if k==504 then 0xce0c3ca else 0) else (if k==505 then 0xa10101 else 0)))))) else (if k<515 then (if k<510 then (if k<508 then (if k<507 then (if k==506 then 0x40052f else 0) else (if k==507 then 0x3019384 else 0)) else (if k<509 then (if k==508 then 0x804003 else 0) else (if k==509 then 0x744317 else 0))) else (if k<512 then (if k<511 then (if k==510 then 0xc9c200 else 0) else (if k==511 then 0xce00509 else 0)) else (if k<513 then (if k==512 then 0x1214201 else 0) else (if k<514 then (if k==513 then 0x80400a else 0) else (if k==514 then 0x1424327 else 0))))) else (if k<520 then (if k<517 then (if k<516 then (if k==515 then 0x4e10100 else 0) else (if k==516 then 0x428486 else 0)) else (if k<518 then (if k==517 then 0x1a8c904 else 0) else (if k<519 then (if k==518 then 0x2400187 else 0) else (if k==519 then 0x624317 else 0)))) else (if k<522 then (if k<521 then (if k==520 then 0xa10100 else 0) else (if k==521 then 0x51c51d else 0)) else (if k<523 then (if k==522 then 0x1a69184 else 0) else (if k<524 then (if k==523 then 0x400187 else 0) else (if k==524 then 0x3018d04 else 0)))))))) else (if k<563 then (if k<544 then (if k<534 then (if k<529 then (if k<527 then (if k<526 then (if k==525 then 0x2404003 else 0) else (if k==526 then 0x624317 else 0)) else (if k<528 then (if k==527 then 0x1a9c202 else 0) else (if k==528 then 0x804189 else 0))) else (if k<531 then (if k<530 then (if k==529 then 0x5834317 else 0) else (if k==530 then 0x4e10003 else 0)) else (if k<532 then (if k==531 then 0x7a0486 else 0) else (if k<533 then (if k==532 then 0x4e10101 else 0) else (if k==533 then 0xc48d else 0))))) else (if k<539 then (if k<536 then (if k<535 then (if k==534 then 0xc14902 else 0) else (if k==535 then 0x400518 else 0)) else (if k<537 then (if k==536 then 0x3a1a084 else 0) else (if k<538 then (if k==537 then 0x7608003 else 0) else (if k==538 then 0x1484284 else 0)))) else (if k<541 then (if k<540 then (if k==539 then 0x1a14902 else 0) else (if k==540 then 0x404198 else 0)) else (if k<542 then (if k==541 then 0x3034292 else 0) else (if k<543 then (if k==542 then 0x7608003 else 0) else (if k==543 then 0x6b0323 else 0)))))) else (if k<553 then (if k<548 then (if k<546 then (if k<545 then (if k==544 then 0xa48202 else 0) else (if k==545 then 0x760ce8d else 0)) else (if k<547 then (if k==546 then 0x7834284 else 0) else (if k==547 then 0x5c00187 else 0))) else (if k<550 then (if k<549 then (if k==548 then 0xf04202 else 0) else (if k==549 then 0x4e10003 else 0)) else (if k<551 then (if k==550 then 0x624341 else 0) else (if k<552 then (if k==551 then 0x9810100 else 0) else (if k==552 then 0x228385 else 0))))) else (if k<558 then (if k<555 then (if k<554 then (if k==553 then 0xc434b84 else 0) else (if k==554 then 0x2408187 else 0)) else (if k<556 then (if k==555 then 0xef0685 else 0) else (if k<557 then (if k==556 then 0x2e04003 else 0) else (if k==557 then 0x6b1006 else 0)))) else (if k<560 then (if k<559 then (if k==558 then 0x2ef4900 else 0) else (if k==559 then 0xc386 else 0)) else (if k<561 then (if k==560 then 0xc5c201 else 0) else (if k<562 then (if k==561 then 0x80019f else 0) else (if k==562 then 0xe18b92 else 0))))))) else (if k<582 then (if k<572 then (if k<567 then (if k<565 then (if k<564 then (if k==563 then 0x80808a else 0) else (if k==564 then 0x60be806 else 0)) else (if k<566 then (if k==565 then 0xa10100 else 0) else (if k==566 then 0x42909d else 0))) else (if k<569 then (if k<568 then (if k==567 then 0x1a9de84 else 0) else (if k==568 then 0x200187 else 0)) else (if k<570 then (if k==569 then 0x1424284 else 0) else (if k<571 then (if k==570 then 0x7a4810f else 0) else (if k==571 then 0x6bc305 else 0))))) else (if k<577 then (if k<574 then (if k<573 then (if k==572 then 0xd04200 else 0) else (if k==573 then 0x808189 else 0)) else (if k<575 then (if k==574 then 0x5e18292 else 0) else (if k<576 then (if k==575 then 0x80400a else 0) else (if k==576 then 0x624341 else 0)))) else (if k<579 then (if k<578 then (if k==577 then 0xc9c200 else 0) else (if k==578 then 0xc4d0 else 0)) else (if k<580 then (if k==579 then 0xc14904 else 0) else (if k<581 then (if k==580 then 0x400509 else 0) else (if k==581 then 0x581423b else 0)))))) else (if k<591 then (if k<586 then (if k<584 then (if k<583 then (if k==582 then 0x240800a else 0) else (if k==583 then 0x29605 else 0)) else (if k<585 then (if k==584 then 0xa48101 else 0) else (if k==585 then 0x20052c else 0))) else (if k<588 then (if k<587 then (if k==586 then 0xee8202 else 0) else (if k==587 then 0x240800a else 0)) else (if k<589 then (if k==588 then 0x61c337 else 0) else (if k<590 then (if k==589 then 0x6e5c201 else 0) else (if k==590 then 0xc38d else 0))))) else (if k<596 then (if k<593 then (if k<592 then (if k==591 then 0xe14902 else 0) else (if k==592 then 0x80b48a else 0)) else (if k<594 then (if k==593 then 0xf906a7 else 0) else (if k<595 then (if k==594 then 0x808003 else 0) else (if k==595 then 0x61c354 else 0)))) else (if k<598 then (if k<597 then (if k==596 then 0xc10101 else 0) else (if k==597 then 0xc17ca else 0)) else (if k<599 then (if k==598 then 0x409c202 else 0) else (if k<600 then (if k==599 then 0x800507 else 0) else (if k==600 then 0x1484485 else 0))))))))))) else (if k<901 then (if k<751 then (if k<676 then (if k<638 then (if k<619 then (if k<610 then (if k<605 then (if k<603 then (if k<602 then (if k==601 then 0x1a19384 else 0) else (if k==602 then 0x200189 else 0)) else (if k<604 then (if k==603 then 0x4224284 else 0) else (if k==604 then 0x4e1008a else 0))) else (if k<607 then (if k<606 then (if k==605 then 0x624686 else 0) else (if k==606 then 0xc9c202 else 0)) else (if k<608 then (if k==607 then 0xc48d else 0) else (if k<609 then (if k==608 then 0x9419384 else 0) else (if k==609 then 0x400189 else 0))))) else (if k<614 then (if k<612 then (if k<611 then (if k==610 then 0x5818904 else 0) else (if k==611 then 0x4e10130 else 0)) else (if k<613 then (if k==612 then 0x61ee0d else 0) else (if k==613 then 0xc9c200 else 0))) else (if k<616 then (if k<615 then (if k==614 then 0x40e909 else 0) else (if k==615 then 0x1a18292 else 0)) else (if k<617 then (if k==616 then 0x7608198 else 0) else (if k<618 then (if k==617 then 0x4234284 else 0) else (if k==618 then 0x2408003 else 0)))))) else (if k<628 then (if k<623 then (if k<621 then (if k<620 then (if k==619 then 0x660323 else 0) else (if k==620 then 0xc10100 else 0)) else (if k<622 then (if k==621 then 0xc0c2c else 0) else (if k==622 then 0x3a14202 else 0))) else (if k<625 then (if k<624 then (if k==623 then 0x800080a else 0) else (if k==624 then 0xe18292 else 0)) else (if k<626 then (if k==625 then 0x7608003 else 0) else (if k<627 then (if k==626 then 0x141d384 else 0) else (if k==627 then 0xa08080 else 0))))) else (if k<633 then (if k<630 then (if k<629 then (if k==628 then 0x11c52c else 0) else (if k==629 then 0xe9c902 else 0)) else (if k<631 then (if k==630 then 0x40400a else 0) else (if k<632 then (if k==631 then 0x141d392 else 0) else (if k==632 then 0x3410100 else 0)))) else (if k<635 then (if k<634 then (if k==633 then 0xd606 else 0) else (if k==634 then 0xe1823b else 0)) else (if k<636 then (if k==635 then 0x401930 else 0) else (if k<637 then (if k==636 then 0x3014904 else 0) else (if k==637 then 0x240800a else 0))))))) else (if k<657 then (if k<647 then (if k<642 then (if k<640 then (if k<639 then (if k==638 then 0x14b0305 else 0) else (if k==639 then 0x809700 else 0)) else (if k<641 then (if k==640 then 0x20c3a3 else 0) else (if k==641 then 0x8434b84 else 0))) else (if k<644 then (if k<643 then (if k==642 then 0x7608187 else 0) else (if k==643 then 0x5834284 else 0)) else (if k<645 then (if k==644 then 0xa48103 else 0) else (if k<646 then (if k==645 then 0xd60d else 0) else (if k==646 then 0xc8c904 else 0))))) else (if k<652 then (if k<649 then (if k<648 then (if k==647 then 0x404189 else 0) else (if k==648 then 0x14bc284 else 0)) else (if k<650 then (if k==649 then 0x2408090 else 0) else (if k<651 then (if k==650 then 0x6b0685 else 0) else (if k==651 then 0x348c200 else 0)))) else (if k<654 then (if k<653 then (if k==652 then 0x20c486 else 0) else (if k==653 then 0x1ae8202 else 0)) else (if k<655 then (if k==654 then 0x400187 else 0) else (if k<656 then (if k==655 then 0x1460284 else 0) else (if k==656 then 0xa10080 else 0)))))) else (if k<666 then (if k<661 then (if k<659 then (if k<658 then (if k==657 then 0x40509 else 0) else (if k==658 then 0xa10101 else 0)) else (if k<660 then (if k==659 then 0x400518 else 0) else (if k==660 then 0x3018b92 else 0))) else (if k<663 then (if k<662 then (if k==661 then 0x808083 else 0) else (if k==662 then 0x601d00d else 0)) else (if k<664 then (if k==663 then 0xc14200 else 0) else (if k<665 then (if k==664 then 0x29089 else 0) else (if k==665 then 0x4018b92 else 0))))) else (if k<671 then (if k<668 then (if k<667 then (if k==666 then 0x800187 else 0) else (if k==667 then 0x3a18b92 else 0)) else (if k<669 then (if k==668 then 0x4e10103 else 0) else (if k<670 then (if k==669 then 0x61d00d else 0) else (if k==670 then 0x809700 else 0)))) else (if k<673 then (if k<672 then (if k==671 then 0x40ce85 else 0) else (if k==672 then 0x4018292 else 0)) else (if k<674 then (if k==673 then 0x4001af else 0) else (if k<675 then (if k==674 then 0x3a78284 else 0) else (if k==675 then 0x80808a else 0)))))))) else (if k<713 then (if k<694 then (if k<685 then (if k<680 then (if k<678 then (if k<677 then (if k==676 then 0x141c6a3 else 0) else (if k==677 then 0x2e13380 else 0)) else (if k<679 then (if k==678 then 0xce86 else 0) else (if k==679 then 0xac18282 else 0))) else (if k<682 then (if k<681 then (if k==680 then 0x400198 else 0) else (if k==681 then 0x1474284 else 0)) else (if k<683 then (if k==682 then 0x2e1006a else 0) else (if k<684 then (if k==683 then 0x674337 else 0) else (if k==684 then 0xa10100 else 0))))) else (if k<689 then (if k<687 then (if k<686 then (if k==685 then 0x28ed0 else 0) else (if k==686 then 0x3a18b84 else 0)) else (if k<688 then (if k==687 then 0x404198 else 0) else (if k==688 then 0x5e19e84 else 0))) else (if k<691 then (if k<690 then (if k==689 then 0x808030 else 0) else (if k==690 then 0x734305 else 0)) else (if k<692 then (if k==691 then 0x8b8080 else 0) else (if k<693 then (if k==692 then 0xc397 else 0) else (if k==693 then 0xc9de84 else 0)))))) else (if k<703 then (if k<698 then (if k<696 then (if k<695 then (if k==694 then 0x7608189 else 0) else (if k==695 then 0x601c684 else 0)) else (if k<697 then (if k==696 then 0x1a10101 else 0) else (if k==697 then 0x1ad807 else 0))) else (if k<700 then (if k<699 then (if k==698 then 0xc5c904 else 0) else (if k==699 then 0x404189 else 0)) else (if k<701 then (if k==700 then 0xe3423b else 0) else (if k<702 then (if k==701 then 0x404030 else 0) else (if k==702 then 0x14b1384 else 0))))) else (if k<708 then (if k<705 then (if k<704 then (if k==703 then 0x2e10080 else 0) else (if k==704 then 0x2283d0 else 0)) else (if k<706 then (if k==705 then 0xa1012e else 0) else (if k<707 then (if k==706 then 0xce001af else 0) else (if k==707 then 0xe14902 else 0)))) else (if k<710 then (if k<709 then (if k==708 then 0x240800a else 0) else (if k==709 then 0x141c327 else 0)) else (if k<711 then (if k==710 then 0x1a14202 else 0) else (if k<712 then (if k==711 then 0x40051d else 0) else (if k==712 then 0xe14949 else 0))))))) else (if k<732 then (if k<722 then (if k<717 then (if k<715 then (if k<714 then (if k==713 then 0x8ec10a else 0) else (if k==714 then 0x61c6a7 else 0)) else (if k<716 then (if k==715 then 0xa10101 else 0) else (if k==716 then 0x28e8d else 0))) else (if k<719 then (if k<718 then (if k==717 then 0x3a8c202 else 0) else (if k==718 then 0x4e4810a else 0)) else (if k<720 then (if k==719 then 0xc38d else 0) else (if k<721 then (if k==720 then 0x408c101 else 0) else (if k==721 then 0x200507 else 0))))) else (if k<727 then (if k<724 then (if k<723 then (if k==722 then 0x3a8c202 else 0) else (if k==723 then 0x240808a else 0)) else (if k<725 then (if k==724 then 0x61c6a7 else 0) else (if k<726 then (if k==725 then 0xa10101 else 0) else (if k==726 then 0x297d0 else 0)))) else (if k<729 then (if k<728 then (if k==727 then 0xc14902 else 0) else (if k==728 then 0x2001d1 else 0)) else (if k<730 then (if k==729 then 0x1340284 else 0) else (if k<731 then (if k==730 then 0x80808a else 0) else (if k==731 then 0x60beb86 else 0)))))) else (if k<741 then (if k<736 then (if k<734 then (if k<733 then (if k==732 then 0xa48202 else 0) else (if k==733 then 0x20cc0d else 0)) else (if k<735 then (if k==734 then 0x5e18202 else 0) else (if k==735 then 0x240985e else 0))) else (if k<738 then (if k<737 then (if k==736 then 0x5834305 else 0) else (if k==737 then 0x2e10083 else 0)) else (if k<739 then (if k==738 then 0x2838d else 0) else (if k<740 then (if k==739 then 0xc8c902 else 0) else (if k==740 then 0x4041ac else 0))))) else (if k<746 then (if k<743 then (if k<742 then (if k==741 then 0xe34b84 else 0) else (if k==742 then 0x460800a else 0)) else (if k<744 then (if k==743 then 0x6b031a else 0) else (if k<745 then (if k==744 then 0xa10100 else 0) else (if k==745 then 0x28c06 else 0)))) else (if k<748 then (if k<747 then (if k==746 then 0xc5c23b else 0) else (if k==747 then 0x2001a1 else 0)) else (if k<749 then (if k==748 then 0xf28b84 else 0) else (if k<750 then (if k==749 then 0x80800a else 0) else (if k==750 then 0x29085 else 0))))))))) else (if k<826 then (if k<788 then (if k<769 then (if k<760 then (if k<755 then (if k<753 then (if k<752 then (if k==751 then 0xa10101 else 0) else (if k==752 then 0x404521 else 0)) else (if k<754 then (if k==753 then 0x3034284 else 0) else (if k==754 then 0x808083 else 0))) else (if k<757 then (if k<756 then (if k==755 then 0x297a3 else 0) else (if k==756 then 0xb819384 else 0)) else (if k<758 then (if k==757 then 0x400189 else 0) else (if k<759 then (if k==758 then 0x141c292 else 0) else (if k==759 then 0xc14247 else 0))))) else (if k<764 then (if k<762 then (if k<761 then (if k==760 then 0x68448d else 0) else (if k==761 then 0x2f30200 else 0)) else (if k<763 then (if k==762 then 0xc386 else 0) else (if k==763 then 0x9414201 else 0))) else (if k<766 then (if k<765 then (if k==764 then 0x200509 else 0) else (if k==765 then 0xe18240 else 0)) else (if k<767 then (if k==766 then 0x514030 else 0) else (if k<768 then (if k==767 then 0x601c304 else 0) else (if k==768 then 0x80b180 else 0)))))) else (if k<778 then (if k<773 then (if k<771 then (if k<770 then (if k==769 then 0xc0386 else 0) else (if k==770 then 0xc9c240 else 0)) else (if k<772 then (if k==771 then 0x808187 else 0) else (if k==772 then 0x5e182cc else 0))) else (if k<775 then (if k<774 then (if k==773 then 0x808003 else 0) else (if k==774 then 0x67433a else 0)) else (if k<776 then (if k==775 then 0x1a14202 else 0) else (if k<777 then (if k==776 then 0x40ced0 else 0) else (if k==777 then 0x1a1823b else 0))))) else (if k<783 then (if k<780 then (if k<779 then (if k==778 then 0x405807 else 0) else (if k==779 then 0x60bc304 else 0)) else (if k<781 then (if k==780 then 0x808035 else 0) else (if k<782 then (if k==781 then 0x14b0327 else 0) else (if k==782 then 0x4610100 else 0)))) else (if k<785 then (if k<784 then (if k==783 then 0x428e86 else 0) else (if k==784 then 0x1a19392 else 0)) else (if k<786 then (if k==785 then 0x200187 else 0) else (if k<787 then (if k==786 then 0x1424284 else 0) else (if k==787 then 0x8b806c else 0))))))) else (if k<807 then (if k<797 then (if k<792 then (if k<790 then (if k<789 then (if k==788 then 0x684485 else 0) else (if k==789 then 0x7410101 else 0)) else (if k<791 then (if k==790 then 0xd786 else 0) else (if k==791 then 0xd04202 else 0))) else (if k<794 then (if k<793 then (if k==792 then 0x4041a1 else 0) else (if k==793 then 0xe806a3 else 0)) else (if k<795 then (if k==794 then 0xa10103 else 0) else (if k<796 then (if k==795 then 0x67650d else 0) else (if k==796 then 0x2e10080 else 0))))) else (if k<802 then (if k<799 then (if k<798 then (if k==797 then 0x404509 else 0) else (if k==798 then 0x5e80304 else 0)) else (if k<800 then (if k==799 then 0x4e10030 else 0) else (if k<801 then (if k==800 then 0x625006 else 0) else (if k==801 then 0xc14202 else 0)))) else (if k<804 then (if k<803 then (if k==802 then 0x20cc0d else 0) else (if k==803 then 0xc8c202 else 0)) else (if k<805 then (if k==804 then 0x40052f else 0) else (if k<806 then (if k==805 then 0x3a19392 else 0) else (if k==806 then 0x808083 else 0)))))) else (if k<816 then (if k<811 then (if k<809 then (if k<808 then (if k==807 then 0x684685 else 0) else (if k==808 then 0x3448100 else 0)) else (if k<810 then (if k==809 then 0xce86 else 0) else (if k==810 then 0x588c101 else 0))) else (if k<813 then (if k<812 then (if k==811 then 0x80800a else 0) else (if k==812 then 0x6b0341 else 0)) else (if k<814 then (if k==813 then 0x4610101 else 0) else (if k<815 then (if k==814 then 0x40c48d else 0) else (if k==815 then 0x5e1823b else 0))))) else (if k<821 then (if k<818 then (if k<817 then (if k==816 then 0x804030 else 0) else (if k==817 then 0x141cbbd else 0)) else (if k<819 then (if k==818 then 0x8ec101 else 0) else (if k<820 then (if k==819 then 0x2c1786 else 0) else (if k==820 then 0x3a34b84 else 0)))) else (if k<823 then (if k<822 then (if k==821 then 0x2410103 else 0) else (if k==822 then 0x6b0685 else 0)) else (if k<824 then (if k==823 then 0x2e10101 else 0) else (if k<825 then (if k==824 then 0xce8d else 0) else (if k==825 then 0x4018282 else 0)))))))) else (if k<863 then (if k<844 then (if k<835 then (if k<830 then (if k<828 then (if k<827 then (if k==826 then 0x800198 else 0) else (if k==827 then 0x3018b92 else 0)) else (if k<829 then (if k==828 then 0x804003 else 0) else (if k==829 then 0x14242bd else 0))) else (if k<832 then (if k<831 then (if k==830 then 0xa10100 else 0) else (if k==831 then 0x40451e else 0)) else (if k<833 then (if k==832 then 0xbcbc323 else 0) else (if k<834 then (if k==833 then 0x404003 else 0) else (if k==834 then 0x1478284 else 0))))) else (if k<839 then (if k<837 then (if k<836 then (if k==835 then 0x808080 else 0) else (if k==836 then 0x283b7 else 0)) else (if k<838 then (if k==837 then 0xd04b84 else 0) else (if k==838 then 0x80019d else 0))) else (if k<841 then (if k<840 then (if k==839 then 0x660317 else 0) else (if k==840 then 0x2e10080 else 0)) else (if k<842 then (if k==841 then 0xcc06 else 0) else (if k<843 then (if k==842 then 0xc5c202 else 0) else (if k==843 then 0x200198 else 0)))))) else (if k<853 then (if k<848 then (if k<846 then (if k<845 then (if k==844 then 0x1218b84 else 0) else (if k==845 then 0x40400a else 0)) else (if k<847 then (if k==846 then 0x60b1006 else 0) else (if k==847 then 0xc9c100 else 0))) else (if k<850 then (if k<849 then (if k==848 then 0xd620 else 0) else (if k==849 then 0xc9c202 else 0)) else (if k<851 then (if k==850 then 0x80819f else 0) else (if k<852 then (if k==851 then 0x4234305 else 0) else (if k==852 then 0x404003 else 0))))) else (if k<858 then (if k<855 then (if k<854 then (if k==853 then 0x14b0323 else 0) else (if k==854 then 0xc8c201 else 0)) else (if k<856 then (if k==855 then 0xc48d else 0) else (if k<857 then (if k==856 then 0xa4812e else 0) else (if k==857 then 0x800187 else 0)))) else (if k<860 then (if k<859 then (if k==858 then 0xa484305 else 0) else (if k==859 then 0x7608003 else 0)) else (if k<861 then (if k==860 then 0x441c284 else 0) else (if k<862 then (if k==861 then 0x900080 else 0) else (if k==862 then 0x28385 else 0))))))) else (if k<882 then (if k<872 then (if k<867 then (if k<865 then (if k<864 then (if k==863 then 0xa10145 else 0) else (if k==864 then 0x400507 else 0)) else (if k<866 then (if k==865 then 0xf40292 else 0) else (if k==866 then 0x920800a else 0))) else (if k<869 then (if k<868 then (if k==867 then 0x141c284 else 0) else (if k==868 then 0xa10100 else 0)) else (if k<870 then (if k==869 then 0x428f06 else 0) else (if k<871 then (if k==870 then 0x1a1423b else 0) else (if k==871 then 0x200507 else 0))))) else (if k<877 then (if k<874 then (if k<873 then (if k==872 then 0xe1a204 else 0) else (if k==873 then 0xa48103 else 0)) else (if k<875 then (if k==874 then 0x22838d else 0) else (if k<876 then (if k==875 then 0x1a14902 else 0) else (if k==876 then 0x7600507 else 0)))) else (if k<879 then (if k<878 then (if k==877 then 0xf28284 else 0) else (if k==878 then 0x80808a else 0)) else (if k<880 then (if k==879 then 0x61c6b7 else 0) else (if k<881 then (if k==880 then 0xa48100 else 0) else (if k==881 then 0x283ca else 0)))))) else (if k<891 then (if k<886 then (if k<884 then (if k<883 then (if k==882 then 0x405c201 else 0) else (if k==883 then 0x200507 else 0)) else (if k<885 then (if k==884 then 0x1280284 else 0) else (if k==885 then 0x8ec00a else 0))) else (if k<888 then (if k<887 then (if k==886 then 0x28397 else 0) else (if k==887 then 0x2e11d81 else 0)) else (if k<889 then (if k==888 then 0x400507 else 0) else (if k<890 then (if k==889 then 0x141cb92 else 0) else (if k==890 then 0x2408080 else 0))))) else (if k<896 then (if k<893 then (if k<892 then (if k==891 then 0x28397 else 0) else (if k==892 then 0xac14902 else 0)) else (if k<894 then (if k==893 then 0x7600507 else 0) else (if k<895 then (if k==894 then 0x1424284 else 0) else (if k==895 then 0x8ec080 else 0)))) else (if k<898 then (if k<897 then (if k==896 then 0x28485 else 0) else (if k==897 then 0x1214902 else 0)) else (if k<899 then (if k==898 then 0x40400a else 0) else (if k<900 then (if k==899 then 0x1424292 else 0) else (if k==900 then 0x3448100 else 0)))))))))) else (if k<1051 then (if k<976 then (if k<938 then (if k<919 then (if k<910 then (if k<905 then (if k<903 then (if k<902 then (if k==901 then 0xcc06 else 0) else (if k==902 then 0x4610101 else 0)) else (if k<904 then (if k==903 then 0x20052c else 0) else (if k==904 then 0x3018d02 else 0))) else (if k<907 then (if k<906 then (if k==905 then 0x2410103 else 0) else (if k==906 then 0x2c1786 else 0)) else (if k<908 then (if k==907 then 0xc48202 else 0) else (if k<909 then (if k==908 then 0x40182f else 0) else (if k==909 then 0xe16612 else 0))))) else (if k<914 then (if k<912 then (if k<911 then (if k==910 then 0x240800a else 0) else (if k==911 then 0x141c2bd else 0)) else (if k<913 then (if k==912 then 0x8080e7 else 0) else (if k==913 then 0xc1786 else 0))) else (if k<916 then (if k<915 then (if k==914 then 0xa1012e else 0) else (if k==915 then 0x8a00187 else 0)) else (if k<917 then (if k==916 then 0xe18b84 else 0) else (if k<918 then (if k==917 then 0x98c003 else 0) else (if k==918 then 0x61c317 else 0)))))) else (if k<928 then (if k<923 then (if k<921 then (if k<920 then (if k==919 then 0x4e48100 else 0) else (if k==920 then 0x40d606 else 0)) else (if k<922 then (if k==921 then 0x1a14904 else 0) else (if k==922 then 0x404507 else 0))) else (if k<925 then (if k<924 then (if k==923 then 0xe34284 else 0) else (if k==924 then 0x80800a else 0)) else (if k<926 then (if k==925 then 0xf70327 else 0) else (if k<927 then (if k==926 then 0x404003 else 0) else (if k==927 then 0x141d184 else 0))))) else (if k<933 then (if k<930 then (if k<929 then (if k==928 then 0x8ec100 else 0) else (if k==929 then 0x684305 else 0)) else (if k<931 then (if k==930 then 0x808080 else 0) else (if k<932 then (if k==931 then 0x141e505 else 0) else (if k==932 then 0x9810100 else 0)))) else (if k<935 then (if k<934 then (if k==933 then 0x61c305 else 0) else (if k==934 then 0xa10100 else 0)) else (if k<936 then (if k==935 then 0x20051d else 0) else (if k<937 then (if k==936 then 0x3a14202 else 0) else (if k==937 then 0x80800a else 0))))))) else (if k<957 then (if k<947 then (if k<942 then (if k<940 then (if k<939 then (if k==938 then 0x4274305 else 0) else (if k==939 then 0x404003 else 0)) else (if k<941 then (if k==940 then 0x141c284 else 0) else (if k==941 then 0x80406c else 0))) else (if k<944 then (if k<943 then (if k==942 then 0xf08317 else 0) else (if k==943 then 0x7608003 else 0)) else (if k<945 then (if k==944 then 0x5818284 else 0) else (if k<946 then (if k==945 then 0x2408003 else 0) else (if k==946 then 0x6b0305 else 0))))) else (if k<952 then (if k<949 then (if k<948 then (if k==947 then 0x2408080 else 0) else (if k==948 then 0x6b0305 else 0)) else (if k<950 then (if k==949 then 0x808080 else 0) else (if k<951 then (if k==950 then 0x61c33a else 0) else (if k==951 then 0x808080 else 0)))) else (if k<954 then (if k<953 then (if k==952 then 0x228397 else 0) else (if k==953 then 0x1a14202 else 0)) else (if k<955 then (if k==954 then 0x20c3d0 else 0) else (if k<956 then (if k==955 then 0x5e14202 else 0) else (if k==956 then 0x40400a else 0)))))) else (if k<966 then (if k<961 then (if k<959 then (if k<958 then (if k==957 then 0xe80304 else 0) else (if k==958 then 0x804030 else 0)) else (if k<960 then (if k==959 then 0x28485 else 0) else (if k==960 then 0xc9c202 else 0))) else (if k<963 then (if k<962 then (if k==961 then 0xc3a0 else 0) else (if k==962 then 0xa10101 else 0)) else (if k<964 then (if k==963 then 0x800509 else 0) else (if k<965 then (if k==964 then 0x4224305 else 0) else (if k==965 then 0x804003 else 0))))) else (if k<971 then (if k<968 then (if k<967 then (if k==966 then 0x4224305 else 0) else (if k==967 then 0x404003 else 0)) else (if k<969 then (if k==968 then 0xe19184 else 0) else (if k<970 then (if k==969 then 0x80808a else 0) else (if k==970 then 0x61c6a3 else 0)))) else (if k<973 then (if k<972 then (if k==971 then 0xa10101 else 0) else (if k==972 then 0x795786 else 0)) else (if k<974 then (if k==973 then 0x8ec100 else 0) else (if k<975 then (if k==974 then 0xc0386 else 0) else (if k==975 then 0xc10101 else 0)))))))) else (if k<1013 then (if k<994 then (if k<985 then (if k<980 then (if k<978 then (if k<977 then (if k==976 then 0x1ad807 else 0) else (if k==977 then 0x8ec101 else 0)) else (if k<979 then (if k==978 then 0xc0386 else 0) else (if k==979 then 0xc14202 else 0))) else (if k<982 then (if k<981 then (if k==980 then 0x40051d else 0) else (if k==981 then 0xc9c23b else 0)) else (if k<983 then (if k==982 then 0x200187 else 0) else (if k<984 then (if k==983 then 0xc14202 else 0) else (if k==984 then 0x20051d else 0))))) else (if k<989 then (if k<987 then (if k<986 then (if k==985 then 0xaf4202 else 0) else (if k==986 then 0x400507 else 0)) else (if k<988 then (if k==987 then 0xe19392 else 0) else (if k==988 then 0x404003 else 0))) else (if k<991 then (if k<990 then (if k==989 then 0xe19392 else 0) else (if k==990 then 0x808083 else 0)) else (if k<992 then (if k==991 then 0x674685 else 0) else (if k<993 then (if k==992 then 0x3448100 else 0) else (if k==993 then 0xc386 else 0)))))) else (if k<1003 then (if k<998 then (if k<996 then (if k<995 then (if k==994 then 0x3448101 else 0) else (if k==995 then 0xc386 else 0)) else (if k<997 then (if k==996 then 0xa48202 else 0) else (if k==997 then 0xcc06 else 0))) else (if k<1000 then (if k<999 then (if k==998 then 0xc5c201 else 0) else (if k==999 then 0x200507 else 0)) else (if k<1001 then (if k==1000 then 0xc5c202 else 0) else (if k<1002 then (if k==1001 then 0x404507 else 0) else (if k==1002 then 0x5e18284 else 0))))) else (if k<1008 then (if k<1005 then (if k<1004 then (if k==1003 then 0x80800a else 0) else (if k==1004 then 0x660305 else 0)) else (if k<1006 then (if k==1005 then 0x808080 else 0) else (if k<1007 then (if k==1006 then 0x660305 else 0) else (if k==1007 then 0xa10080 else 0)))) else (if k<1010 then (if k<1009 then (if k==1008 then 0x28486 else 0) else (if k==1009 then 0xa10101 else 0)) else (if k<1011 then (if k==1010 then 0x228486 else 0) else (if k<1012 then (if k==1011 then 0xc14202 else 0) else (if k==1012 then 0x20dfaf else 0))))))) else (if k<1032 then (if k<1022 then (if k<1017 then (if k<1015 then (if k<1014 then (if k==1013 then 0xc8c202 else 0) else (if k==1014 then 0xc38d else 0)) else (if k<1016 then (if k==1015 then 0xc14202 else 0) else (if k==1016 then 0xced0 else 0))) else (if k<1019 then (if k<1018 then (if k==1017 then 0xc10101 else 0) else (if k==1018 then 0x40182c else 0)) else (if k<1020 then (if k==1019 then 0x5819384 else 0) else (if k<1021 then (if k==1020 then 0x404003 else 0) else (if k==1021 then 0x5819384 else 0))))) else (if k<1027 then (if k<1024 then (if k<1023 then (if k==1022 then 0x804003 else 0) else (if k==1023 then 0xf40317 else 0)) else (if k<1025 then (if k==1024 then 0x59c003 else 0) else (if k<1026 then (if k==1025 then 0xe18292 else 0) else (if k==1026 then 0xa10103 else 0)))) else (if k<1029 then (if k<1028 then (if k==1027 then 0x674686 else 0) else (if k==1028 then 0xa10101 else 0)) else (if k<1030 then (if k==1029 then 0x674686 else 0) else (if k<1031 then (if k==1030 then 0x4608080 else 0) else (if k==1031 then 0x61d006 else 0)))))) else (if k<1041 then (if k<1036 then (if k<1034 then (if k<1033 then (if k==1032 then 0xa10101 else 0) else (if k==1033 then 0x6be806 else 0)) else (if k<1035 then (if k==1034 then 0xa10100 else 0) else (if k==1035 then 0x676506 else 0))) else (if k<1038 then (if k<1037 then (if k==1036 then 0x2e10080 else 0) else (if k==1037 then 0x61e506 else 0)) else (if k<1039 then (if k==1038 then 0xa10100 else 0) else (if k<1040 then (if k==1039 then 0xd086 else 0) else (if k==1040 then 0xa10101 else 0))))) else (if k<1046 then (if k<1043 then (if k<1042 then (if k==1041 then 0xd086 else 0) else (if k==1042 then 0xa10101 else 0)) else (if k<1044 then (if k==1043 then 0x2283a0 else 0) else (if k<1045 then (if k==1044 then 0xc14202 else 0) else (if k==1045 then 0xd7ca else 0)))) else (if k<1048 then (if k<1047 then (if k==1046 then 0xc8c201 else 0) else (if k==1047 then 0x200189 else 0)) else (if k<1049 then (if k==1048 then 0xc8c202 else 0) else (if k<1050 then (if k==1049 then 0x404189 else 0) else (if k==1050 then 0x5e18284 else 0))))))))) else (if k<1126 then (if k<1088 then (if k<1069 then (if k<1060 then (if k<1055 then (if k<1053 then (if k<1052 then (if k==1051 then 0x8001ed else 0) else (if k==1052 then 0x674317 else 0)) else (if k<1054 then (if k==1053 then 0x2e10080 else 0) else (if k==1054 then 0xce86 else 0))) else (if k<1057 then (if k<1056 then (if k==1055 then 0xa48202 else 0) else (if k==1056 then 0xd606 else 0)) else (if k<1058 then (if k==1057 then 0xc5c202 else 0) else (if k<1059 then (if k==1058 then 0x20019d else 0) else (if k==1059 then 0xc5c202 else 0))))) else (if k<1064 then (if k<1062 then (if k<1061 then (if k==1060 then 0x40019d else 0) else (if k==1061 then 0xe1423b else 0)) else (if k<1063 then (if k==1062 then 0x80800a else 0) else (if k==1063 then 0x30b0305 else 0))) else (if k<1066 then (if k<1065 then (if k==1064 then 0x404003 else 0) else (if k==1065 then 0xe1423b else 0)) else (if k<1067 then (if k==1066 then 0x240800a else 0) else (if k<1068 then (if k==1067 then 0x28385 else 0) else (if k==1068 then 0xa48101 else 0)))))) else (if k<1078 then (if k<1073 then (if k<1071 then (if k<1070 then (if k==1069 then 0x200507 else 0) else (if k==1070 then 0x1218b84 else 0)) else (if k<1072 then (if k==1071 then 0x808003 else 0) else (if k==1072 then 0x601c312 else 0))) else (if k<1075 then (if k<1074 then (if k==1073 then 0x808080 else 0) else (if k==1074 then 0x601c312 else 0)) else (if k<1076 then (if k==1075 then 0x7a10100 else 0) else (if k<1077 then (if k==1076 then 0x674305 else 0) else (if k==1077 then 0x2410100 else 0))))) else (if k<1083 then (if k<1080 then (if k<1079 then (if k==1078 then 0x61c327 else 0) else (if k==1079 then 0x4e10100 else 0)) else (if k<1081 then (if k==1080 then 0x61c31a else 0) else (if k<1082 then (if k==1081 then 0x4608080 else 0) else (if k==1082 then 0x20d606 else 0)))) else (if k<1085 then (if k<1084 then (if k==1083 then 0x1a14202 else 0) else (if k==1084 then 0xc3bc else 0)) else (if k<1086 then (if k==1085 then 0x8080e7 else 0) else (if k<1087 then (if k==1086 then 0xc0386 else 0) else (if k==1087 then 0x4e10167 else 0))))))) else (if k<1107 then (if k<1097 then (if k<1092 then (if k<1090 then (if k<1089 then (if k==1088 then 0xc386 else 0) else (if k==1089 then 0x2ef4201 else 0)) else (if k<1091 then (if k==1090 then 0x20c386 else 0) else (if k==1091 then 0xaf4202 else 0))) else (if k<1094 then (if k<1093 then (if k==1092 then 0xd786 else 0) else (if k==1093 then 0xa11d82 else 0)) else (if k<1095 then (if k==1094 then 0x28386 else 0) else (if k<1096 then (if k==1095 then 0xc14902 else 0) else (if k==1096 then 0x200507 else 0))))) else (if k<1102 then (if k<1099 then (if k<1098 then (if k==1097 then 0xc14902 else 0) else (if k==1098 then 0x200507 else 0)) else (if k<1100 then (if k==1099 then 0xcdc202 else 0) else (if k<1101 then (if k==1100 then 0x200187 else 0) else (if k==1101 then 0x1218284 else 0)))) else (if k<1104 then (if k<1103 then (if k==1102 then 0x20019f else 0) else (if k==1103 then 0xc14240 else 0)) else (if k<1105 then (if k==1104 then 0x8a00187 else 0) else (if k<1106 then (if k==1105 then 0xc14202 else 0) else (if k==1106 then 0x400187 else 0)))))) else (if k<1116 then (if k<1111 then (if k<1109 then (if k<1108 then (if k==1107 then 0xa018292 else 0) else (if k==1108 then 0x7600187 else 0)) else (if k<1110 then (if k==1109 then 0x9418284 else 0) else (if k==1110 then 0x400187 else 0))) else (if k<1113 then (if k<1112 then (if k==1111 then 0x9418292 else 0) else (if k==1112 then 0x200187 else 0)) else (if k<1114 then (if k==1113 then 0x4018b84 else 0) else (if k<1115 then (if k==1114 then 0x400187 else 0) else (if k==1115 then 0xe14904 else 0))))) else (if k<1121 then (if k<1118 then (if k<1117 then (if k==1116 then 0x40400a else 0) else (if k==1117 then 0xe14904 else 0)) else (if k<1119 then (if k==1118 then 0x4b800a else 0) else (if k<1120 then (if k==1119 then 0xe1423b else 0) else (if k==1120 then 0x8ec003 else 0)))) else (if k<1123 then (if k<1122 then (if k==1121 then 0x61c317 else 0) else (if k==1122 then 0x8ec080 else 0)) else (if k<1124 then (if k==1123 then 0x61c317 else 0) else (if k<1125 then (if k==1124 then 0x407380 else 0) else (if k==1125 then 0x141c284 else 0)))))))) else (if k<1164 then (if k<1145 then (if k<1135 then (if k<1130 then (if k<1128 then (if k<1127 then (if k==1126 then 0x2e48100 else 0) else (if k==1127 then 0xc386 else 0)) else (if k<1129 then (if k==1128 then 0x2e48101 else 0) else (if k==1129 then 0xc386 else 0))) else (if k<1132 then (if k<1131 then (if k==1130 then 0xc14902 else 0) else (if k==1131 then 0xc3d6 else 0)) else (if k<1133 then (if k==1132 then 0x4610101 else 0) else (if k<1134 then (if k==1133 then 0xd606 else 0) else (if k==1134 then 0xa10101 else 0))))) else (if k<1140 then (if k<1137 then (if k<1136 then (if k==1135 then 0x11c507 else 0) else (if k==1136 then 0xb30902 else 0)) else (if k<1138 then (if k==1137 then 0xc386 else 0) else (if k<1139 then (if k==1138 then 0xaf4902 else 0) else (if k==1139 then 0xc386 else 0)))) else (if k<1142 then (if k<1141 then (if k==1140 then 0xa48202 else 0) else (if k==1141 then 0x28386 else 0)) else (if k<1143 then (if k==1142 then 0xc9c202 else 0) else (if k<1144 then (if k==1143 then 0x20019d else 0) else (if k==1144 then 0xc9c202 else 0)))))) else (if k<1154 then (if k<1149 then (if k<1147 then (if k<1146 then (if k==1145 then 0x40419d else 0) else (if k==1146 then 0x60bc304 else 0)) else (if k<1148 then (if k==1147 then 0xa48100 else 0) else (if k==1148 then 0x61d006 else 0))) else (if k<1151 then (if k<1150 then (if k==1149 then 0x2e48200 else 0) else (if k==1150 then 0xc386 else 0)) else (if k<1152 then (if k==1151 then 0x2e48201 else 0) else (if k<1153 then (if k==1152 then 0xc386 else 0) else (if k==1153 then 0x2e48202 else 0))))) else (if k<1159 then (if k<1156 then (if k<1155 then (if k==1154 then 0xc386 else 0) else (if k==1155 then 0x809701 else 0)) else (if k<1157 then (if k==1156 then 0xc385 else 0) else (if k<1158 then (if k==1157 then 0xa49d82 else 0) else (if k==1158 then 0xc386 else 0)))) else (if k<1161 then (if k<1160 then (if k==1159 then 0x2e100e7 else 0) else (if k==1160 then 0xc386 else 0)) else (if k<1162 then (if k==1161 then 0x7a10101 else 0) else (if k<1163 then (if k==1162 then 0x61c305 else 0) else (if k==1163 then 0x808080 else 0))))))) else (if k<1183 then (if k<1173 then (if k<1168 then (if k<1166 then (if k<1165 then (if k==1164 then 0xe80305 else 0) else (if k==1165 then 0x7608003 else 0)) else (if k<1167 then (if k==1166 then 0xe18284 else 0) else (if k==1167 then 0x404003 else 0))) else (if k<1170 then (if k<1169 then (if k==1168 then 0xc1423b else 0) else (if k==1169 then 0x400187 else 0)) else (if k<1171 then (if k==1170 then 0xe18292 else 0) else (if k<1172 then (if k==1171 then 0x404003 else 0) else (if k==1172 then 0xe18292 else 0))))) else (if k<1178 then (if k<1175 then (if k<1174 then (if k==1173 then 0x404003 else 0) else (if k==1174 then 0x5818284 else 0)) else (if k<1176 then (if k==1175 then 0x404003 else 0) else (if k<1177 then (if k==1176 then 0x601c304 else 0) else (if k==1177 then 0x4e10100 else 0)))) else (if k<1180 then (if k<1179 then (if k==1178 then 0xc386 else 0) else (if k==1179 then 0x4e10101 else 0)) else (if k<1181 then (if k==1180 then 0xc386 else 0) else (if k<1182 then (if k==1181 then 0xa48202 else 0) else (if k==1182 then 0xc386 else 0)))))) else (if k<1192 then (if k<1187 then (if k<1185 then (if k<1184 then (if k==1183 then 0x2410101 else 0) else (if k==1184 then 0x61c305 else 0)) else (if k<1186 then (if k==1185 then 0x407380 else 0) else (if k==1186 then 0xe18284 else 0))) else (if k<1189 then (if k<1188 then (if k==1187 then 0x404003 else 0) else (if k==1188 then 0x141c284 else 0)) else (if k<1190 then (if k==1189 then 0x808080 else 0) else (if k<1191 then (if k==1190 then 0x141c305 else 0) else (if k==1191 then 0x808080 else 0))))) else (if k<1197 then (if k<1194 then (if k<1193 then (if k==1192 then 0xf40305 else 0) else (if k==1193 then 0x404003 else 0)) else (if k<1195 then (if k==1194 then 0x9418284 else 0) else (if k<1196 then (if k==1195 then 0x200187 else 0) else (if k==1196 then 0xe18b84 else 0)))) else (if k<1199 then (if k<1198 then (if k==1197 then 0x404003 else 0) else (if k==1198 then 0xe18b84 else 0)) else (if k<1200 then (if k==1199 then 0x404003 else 0) else (if k<1201 then (if k==1200 then 0xe18284 else 0) else (if k==1201 then 0x3 else 0))))))))))))
def sO (a b:Nat):Nat:=(if a<6 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x21000880004 else 0) else (if b==1 then 0x510020800c4 else 0)) else 0) else (if a<5 then (if a==4 then (if b<9 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x89403aa0185 else 0) else (if b==1 then 0xc54058a0275 else 0)) else (if b<3 then (if b==2 then 0x1014076a0365 else 0) else (if b==3 then 0x13d4094a0455 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x17940b2a0545 else 0) else (if b==5 then 0x1b540d0a0635 else 0)) else (if b<7 then (if b==6 then 0x1f140eea0725 else 0) else (if b<8 then (if b==7 then 0x22d410ca0815 else 0) else (if b==8 then 0x269412aa0905 else 0))))) else (if b<14 then (if b<11 then (if b<10 then (if b==9 then 0x2a54148a09f5 else 0) else (if b==10 then 0x2e14166a0ae5 else 0)) else (if b<12 then (if b==11 then 0x31d4184a0bd5 else 0) else (if b<13 then (if b==12 then 0x35941a2a0cc5 else 0) else (if b==13 then 0x39541c0a0db5 else 0)))) else (if b<16 then (if b<15 then (if b==14 then 0x3d141dea0ea5 else 0) else (if b==15 then 0x40d41fca0f95 else 0)) else (if b<17 then (if b==16 then 0x449421aa1085 else 0) else (if b<18 then (if b==17 then 0x4854238a1175 else 0) else (if b==18 then 0x4c14256a1265 else 0)))))) else 0) else (if a==5 then (if b<39 then (if b<19 then (if b<9 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x5058276c1356 else 0) else (if b==1 then 0x54d829ac1476 else 0)) else (if b<3 then (if b==2 then 0x59582bec1596 else 0) else (if b==3 then 0x5dd82e2c16b6 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x6258306c17d6 else 0) else (if b==5 then 0x66d832ac18f6 else 0)) else (if b<7 then (if b==6 then 0x69d8342c03b5 else 0) else (if b<8 then (if b==7 then 0x6e58366c1ad6 else 0) else (if b==8 then 0x72d838ac1bf6 else 0))))) else (if b<14 then (if b<11 then (if b<10 then (if b==9 then 0x77583aec1d16 else 0) else (if b==10 then 0x7bd83d2c1e36 else 0)) else (if b<12 then (if b==11 then 0x80583f6c1f56 else 0) else (if b<13 then (if b==12 then 0x84d841ac2076 else 0) else (if b==13 then 0x895843ec2196 else 0)))) else (if b<16 then (if b<15 then (if b==14 then 0x8dd8462c22b6 else 0) else (if b==15 then 0x9258486c23d6 else 0)) else (if b<17 then (if b==16 then 0x96d84aac24f6 else 0) else (if b<18 then (if b==17 then 0x9b584cec2616 else 0) else (if b==18 then 0x9fd84f2c2736 else 0)))))) else (if b<29 then (if b<24 then (if b<21 then (if b<20 then (if b==19 then 0xa458516c2856 else 0) else (if b==20 then 0xa89853aa2976 else 0)) else (if b<22 then (if b==21 then 0xad1855cc2a86 else 0) else (if b<23 then (if b==22 then 0xb15857ec2ba5 else 0) else (if b==23 then 0xb5d85a2c2cb6 else 0)))) else (if b<26 then (if b<25 then (if b==24 then 0xba585c6c2dd6 else 0) else (if b==25 then 0xbed85eac2ef6 else 0)) else (if b<27 then (if b==26 then 0xc35860ec3016 else 0) else (if b<28 then (if b==27 then 0xc798630c3135 else 0) else (if b==28 then 0xcc18654c3246 else 0))))) else (if b<34 then (if b<31 then (if b<30 then (if b==29 then 0xd098678c3366 else 0) else (if b==30 then 0xd4d869ac3485 else 0)) else (if b<32 then (if b==31 then 0xd9586bec3596 else 0) else (if b<33 then (if b==32 then 0x26946e2c36b6 else 0) else (if b==33 then 0xe0d86fac3776 else 0)))) else (if b<36 then (if b<35 then (if b==34 then 0xe55871ec3896 else 0) else (if b==35 then 0xe9d8742c39b6 else 0)) else (if b<37 then (if b==36 then 0xee58766c3ad6 else 0) else (if b<38 then (if b==37 then 0xf2d878ac3bf6 else 0) else (if b==38 then 0x2b947aec3d16 else 0))))))) else (if b<58 then (if b<48 then (if b<43 then (if b<41 then (if b<40 then (if b==39 then 0xfa587c6c3dd6 else 0) else (if b==40 then 0xfed87eac3ef6 else 0)) else (if b<42 then (if b==41 then 0x1035480ec4016 else 0) else (if b==42 then 0x10798830c4126 else 0))) else (if b<45 then (if b<44 then (if b==43 then 0x10c18854c4246 else 0) else (if b==44 then 0x11098878c4366 else 0)) else (if b<46 then (if b==45 then 0x1151889cc4486 else 0) else (if b<47 then (if b==46 then 0x119988c0c45a6 else 0) else (if b==47 then 0x11e188e4c46c6 else 0))))) else (if b<53 then (if b<50 then (if b<49 then (if b==48 then 0x12258908a47e6 else 0) else (if b==49 then 0x126d892ac48f6 else 0)) else (if b<51 then (if b==50 then 0x12b5894ec4a16 else 0) else (if b<52 then (if b==51 then 0x12fd8972c4b36 else 0) else (if b==52 then 0x13458996c4c56 else 0)))) else (if b<55 then (if b<54 then (if b==53 then 0x138d89bac4d76 else 0) else (if b==54 then 0x13d589dec4e96 else 0)) else (if b<56 then (if b==55 then 0x141d8a02c4fb6 else 0) else (if b<57 then (if b==56 then 0x14658a26c50d6 else 0) else (if b==57 then 0x14ad8a4ac51f6 else 0)))))) else (if b<68 then (if b<63 then (if b<60 then (if b<59 then (if b==58 then 0x14f58a6ec5316 else 0) else (if b==59 then 0x153d8a92c5436 else 0)) else (if b<61 then (if b==60 then 0x15858ab6c5556 else 0) else (if b<62 then (if b==61 then 0x15cd8adac5676 else 0) else (if b==62 then 0x16158afec5796 else 0)))) else (if b<65 then (if b<64 then (if b==63 then 0x165d8b22c58b6 else 0) else (if b==64 then 0x16a58b46c59d6 else 0)) else (if b<66 then (if b==65 then 0x16ed8b6ac5af6 else 0) else (if b<67 then (if b==66 then 0x17358b8ec5c16 else 0) else (if b==67 then 0x177d8bb2c5d36 else 0))))) else (if b<73 then (if b<70 then (if b<69 then (if b==68 then 0x17c58bd6c5e56 else 0) else (if b==69 then 0x180d8bfac5f76 else 0)) else (if b<71 then (if b==70 then 0x18558c1ec6096 else 0) else (if b<72 then (if b==71 then 0x18858c36c11c5 else 0) else (if b==72 then 0x18cd8c5ac6276 else 0)))) else (if b<75 then (if b<74 then (if b==73 then 0x19158c7ec6396 else 0) else (if b==74 then 0x195d8ca2c64b6 else 0)) else (if b<76 then (if b==75 then 0x19a58cc6c65d6 else 0) else (if b<77 then (if b==76 then 0x19ed8ceac66f6 else 0) else (if b==77 then 0xd0ec6816 else 0)))))))) else 0))) else (if a<8 then (if a<7 then (if a==6 then (if b<49 then (if b<24 then (if b<12 then (if b<6 then (if b<3 then (if b<1 then (if b==0 then 0x1a698d28c68d7 else 0) else (if b<2 then (if b==1 then 0x1ab9cd4ee6a07 else 0) else (if b==2 then 0x1b0dcd78e6b57 else 0))) else (if b<4 then (if b==3 then 0x1b5dcda2c6ca7 else 0) else (if b<5 then (if b==4 then 0x1bb1cdcae6de7 else 0) else (if b==5 then 0x1c05cdf4e6f37 else 0)))) else (if b<9 then (if b<7 then (if b==6 then 0x1c55ce1ec7087 else 0) else (if b<8 then (if b==7 then 0x1ca9ce46e71c7 else 0) else (if b==8 then 0x1cf9ce70c7317 else 0))) else (if b<10 then (if b==9 then 0x1d4dce98e7457 else 0) else (if b<11 then (if b==10 then 0x1da1cec2e75a7 else 0) else (if b==11 then 0x1df5ceece76f7 else 0))))) else (if b<18 then (if b<15 then (if b<13 then (if b==12 then 0x1e45cf16c7847 else 0) else (if b<14 then (if b==13 then 0x1e95cf3ec7987 else 0) else (if b==14 then 0x1ee5cf66c7ac7 else 0))) else (if b<16 then (if b==15 then 0x1f39cf8ee7c07 else 0) else (if b<17 then (if b==16 then 0x1f8dcfb8e7d57 else 0) else (if b==17 then 0x1fe18fe2e7ea7 else 0)))) else (if b<21 then (if b<19 then (if b==18 then 0x2031d00ae7fe7 else 0) else (if b<20 then (if b==19 then 0x2081d034c8137 else 0) else (if b==20 then 0x20d5d05ce8277 else 0))) else (if b<22 then (if b==21 then 0x2125d084e83c6 else 0) else (if b<23 then (if b==22 then 0x2179d0aee8507 else 0) else (if b==23 then 0x21c9d0d8c8657 else 0)))))) else (if b<36 then (if b<30 then (if b<27 then (if b<25 then (if b==24 then 0x221dd100e8797 else 0) else (if b<26 then (if b==25 then 0x2271d12ae88e7 else 0) else (if b==26 then 0x22c5d154e8a37 else 0))) else (if b<28 then (if b==27 then 0x2319d17ee8b87 else 0) else (if b<29 then (if b==28 then 0x236dd1a8e8cd7 else 0) else (if b==29 then 0x23c191d2e8e27 else 0)))) else (if b<33 then (if b<31 then (if b==30 then 0x2411d1fae8f67 else 0) else (if b<32 then (if b==31 then 0x24659224e90b7 else 0) else (if b==32 then 0x24b5d24ce91f7 else 0))) else (if b<34 then (if b==33 then 0x2509d276e9347 else 0) else (if b<35 then (if b==34 then 0x255dd2a0e9497 else 0) else (if b==35 then 0x25a9d2c8c95e6 else 0))))) else (if b<42 then (if b<39 then (if b<37 then (if b==36 then 0x25fdd2f0e9717 else 0) else (if b<38 then (if b==37 then 0x2651d31ae9867 else 0) else (if b==38 then 0x26a5d344e99b7 else 0))) else (if b<40 then (if b==39 then 0x26f9d36ee9b07 else 0) else (if b<41 then (if b==40 then 0x274d9398e9c57 else 0) else (if b==41 then 0x279dd3c0e9d97 else 0)))) else (if b<45 then (if b<43 then (if b==42 then 0x27f1d3eae9ee7 else 0) else (if b<44 then (if b==43 then 0x28459414ea037 else 0) else (if b==44 then 0x2895d43cea177 else 0))) else (if b<47 then (if b<46 then (if b==45 then 0x28e99466ea2c7 else 0) else (if b==46 then 0x2939d48eea407 else 0)) else (if b<48 then (if b==47 then 0x298dd4b8ea557 else 0) else (if b==48 then 0x29e1d4e2ea6a7 else 0))))))) else (if b<74 then (if b<61 then (if b<55 then (if b<52 then (if b<50 then (if b==49 then 0x2a35d50cea7f7 else 0) else (if b<51 then (if b==50 then 0x2a89d536ea947 else 0) else (if b==51 then 0x2addd560eaa97 else 0))) else (if b<53 then (if b==52 then 0x2b15c890cabe7 else 0) else (if b<54 then (if b==53 then 0x2b6995a6eacc7 else 0) else (if b==54 then 0x2bb9d5ceeae07 else 0)))) else (if b<58 then (if b<56 then (if b==55 then 0x2bf1d5eae4606 else 0) else (if b<57 then (if b==56 then 0x2c45d614eb037 else 0) else (if b==57 then 0x2c95d63ceb186 else 0))) else (if b<59 then (if b==58 then 0x2ce59666cb2c7 else 0) else (if b<60 then (if b==59 then 0x2d35d68ceb3f7 else 0) else (if b==60 then 0x2d89d6b6eb547 else 0))))) else (if b<67 then (if b<64 then (if b<62 then (if b==61 then 0x2dddd6e0eb697 else 0) else (if b<63 then (if b==62 then 0x2e2dd70acb7e7 else 0) else (if b==63 then 0x2e81d732eb927 else 0))) else (if b<65 then (if b==64 then 0x2ed5975ceba77 else 0) else (if b<66 then (if b==65 then 0x2f259784ebbb7 else 0) else (if b==66 then 0x2f75d7acebcf7 else 0)))) else (if b<70 then (if b<68 then (if b==67 then 0x2fc9d7d6ebe47 else 0) else (if b<69 then (if b==68 then 0x301dd800ebf97 else 0) else (if b==69 then 0x3071d82aec0e7 else 0))) else (if b<72 then (if b<71 then (if b==70 then 0x30c5d854ec237 else 0) else (if b==71 then 0x3119d87eec387 else 0)) else (if b<73 then (if b==72 then 0x316dd8a8ec4d7 else 0) else (if b==73 then 0x31c198d2ec627 else 0)))))) else (if b<86 then (if b<80 then (if b<77 then (if b<75 then (if b==74 then 0x3211d8faec767 else 0) else (if b<76 then (if b==75 then 0x3265d924ec8b7 else 0) else (if b==76 then 0x32b5d94ecca07 else 0))) else (if b<78 then (if b==77 then 0x3305d976ccb47 else 0) else (if b<79 then (if b==78 then 0x3355d99eccc87 else 0) else (if b==79 then 0x33a9d9c6ecdc7 else 0)))) else (if b<83 then (if b<81 then (if b==80 then 0x33f9d9f0ccf17 else 0) else (if b<82 then (if b==81 then 0x344dda18ed057 else 0) else (if b==82 then 0x349dda40ed1a6 else 0))) else (if b<84 then (if b==83 then 0x34f1da6aed2e7 else 0) else (if b<85 then (if b==84 then 0x3545da94ed437 else 0) else (if b==85 then 0x3599dabeed587 else 0))))) else (if b<92 then (if b<89 then (if b<87 then (if b==86 then 0x35eddae8ed6d7 else 0) else (if b<88 then (if b==87 then 0x3641db12ed827 else 0) else (if b==88 then 0x36959b3ced977 else 0))) else (if b<90 then (if b==89 then 0x36e5db64edab7 else 0) else (if b<91 then (if b==90 then 0x3739db8eedc07 else 0) else (if b==91 then 0x37899bb6edd56 else 0)))) else (if b<95 then (if b<93 then (if b==92 then 0x37d99bdeede87 else 0) else (if b<94 then (if b==93 then 0x3825dc06cdfc7 else 0) else (if b==94 then 0x18fd9c2eee107 else 0))) else (if b<97 then (if b<96 then (if b==95 then 0x38addc4ace1e7 else 0) else (if b==96 then 0x3901dc72ee327 else 0)) else (if b<98 then (if b==97 then 0x3955dc9cee477 else 0) else (if b==98 then 0x1cc6ee5c7 else 0)))))))) else 0) else (if a==7 then (if b<21 then (if b<10 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x39e5dce30e6a7 else 0) else (if b==1 then 0x3a421d110e808 else 0)) else (if b<3 then (if b==2 then 0x3a961d3cee986 else 0) else (if b<4 then (if b==3 then 0x3af61d6b0ead8 else 0) else (if b==4 then 0x3b521d990ec57 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x3bad9dc70edc7 else 0) else (if b==6 then 0x3bfe1df2cef18 else 0)) else (if b<8 then (if b==7 then 0x3c561e1cef077 else 0) else (if b<9 then (if b==8 then 0x3cb21e4aef1d8 else 0) else (if b==9 then 0x3d0e1e770f347 else 0))))) else (if b<15 then (if b<12 then (if b<11 then (if b==10 then 0x3d6a1ea50f4b7 else 0) else (if b==11 then 0x3dc61ed4ef628 else 0)) else (if b<13 then (if b==12 then 0x3e1e1f00ef797 else 0) else (if b<14 then (if b==13 then 0x3e7a1f2eef8f8 else 0) else (if b==14 then 0x3ed21f5aefa67 else 0)))) else (if b<18 then (if b<16 then (if b==15 then 0x3f2e1f870fbc7 else 0) else (if b<17 then (if b==16 then 0x3f8ddfb70fd38 else 0) else (if b==17 then 0x3fe61fe30fea7 else 0))) else (if b<19 then (if b==18 then 0x40422012f0018 else 0) else (if b<20 then (if b==19 then 0x40a2204110188 else 0) else (if b==20 then 0x40fe2070f0308 else 0)))))) else (if b<31 then (if b<26 then (if b<23 then (if b<22 then (if b==21 then 0x415de09f10478 else 0) else (if b==22 then 0x41b9a0cd105e8 else 0)) else (if b<24 then (if b==23 then 0x420de0f710747 else 0) else (if b<25 then (if b==24 then 0x42662124f08a8 else 0) else (if b==25 then 0x42bde152d0a18 else 0)))) else (if b<28 then (if b<27 then (if b==26 then 0x4312217af0b67 else 0) else (if b==27 then 0x437221a910cc8 else 0)) else (if b<29 then (if b==28 then 0x43ce21d710e47 else 0) else (if b<30 then (if b==29 then 0x442e220710fb8 else 0) else (if b==30 then 0x448a2236f1138 else 0))))) else (if b<36 then (if b<33 then (if b<32 then (if b==31 then 0x44ea2265112a8 else 0) else (if b==32 then 0x454a229511428 else 0)) else (if b<34 then (if b==33 then 0x45a9e2c5115a8 else 0) else (if b<35 then (if b==34 then 0x4605e2f311718 else 0) else (if b==35 then 0x4661e32111888 else 0)))) else (if b<39 then (if b<37 then (if b==36 then 0x46be234f119f8 else 0) else (if b<38 then (if b==37 then 0x471e237f11b78 else 0) else (if b==38 then 0x477a23aef1cf8 else 0))) else (if b<40 then (if b==39 then 0x47d1e3d911e66 else 0) else (if b<41 then (if b==40 then 0x391de40711fb8 else 0) else (if b==41 then 0x486e2427120b8 else 0))))))) else 0)) else (if a<9 then (if a==8 then (if b<3 then (if b<1 then (if b==0 then 0x48d6245932239 else 0) else (if b<2 then (if b==1 then 0x4936248cf23d9 else 0) else (if b==2 then 0x4991e4baf2558 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x49ee64e7126b8 else 0) else (if b==4 then 0x4a52251af2849 else 0)) else (if b<6 then (if b==5 then 0x4ab9e54b329c9 else 0) else (if b==6 then 0x12b58 else 0)))) else 0) else (if a==9 then (if b==0 then 0x12bd8 else 0) else 0))))
def wAt:=mkWire dB 110 25 0x1ffffff
def SS:=mkSS wAt sP sO 7 17
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 10 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP (k:Nat):Nat:=(if k<157 then (if k<78 then (if k<39 then (if k<19 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then (if k==0 then 0xe050c0d else 0) else (if k==1 then 0x3c111474 else 0)) else (if k<3 then (if k==2 then 0xc0d0a6d else 0) else (if k==3 then 0x14740e05 else 0))) else (if k<6 then (if k<5 then (if k==4 then 0x8790a11 else 0) else (if k==5 then 0xa050c01 else 0)) else (if k<7 then (if k==6 then 0xe111a9c else 0) else (if k<8 then (if k==7 then 0xc0d04b5 else 0) else (if k==8 then 0xe090a05 else 0))))) else (if k<14 then (if k<11 then (if k<10 then (if k==9 then 0xe094e11 else 0) else (if k==10 then 0x14090c0d else 0)) else (if k<12 then (if k==11 then 0xc110805 else 0) else (if k<13 then (if k==12 then 0xc010a0d else 0) else (if k==13 then 0xa0d0805 else 0)))) else (if k<16 then (if k<15 then (if k==14 then 0xc010405 else 0) else (if k==15 then 0x8051a09 else 0)) else (if k<17 then (if k==16 then 0xa050e49 else 0) else (if k<18 then (if k==17 then 0xe090019 else 0) else (if k==18 then 0x8090c0d else 0)))))) else (if k<29 then (if k<24 then (if k<21 then (if k<20 then (if k==19 then 0x8050af5 else 0) else (if k==20 then 0xc010a49 else 0)) else (if k<22 then (if k==21 then 0x8050e49 else 0) else (if k<23 then (if k==22 then 0xa110c01 else 0) else (if k==23 then 0x8050c0d else 0)))) else (if k<26 then (if k<25 then (if k==24 then 0xc0d0a49 else 0) else (if k==25 then 0xc0d0e11 else 0)) else (if k<27 then (if k==26 then 0xe050805 else 0) else (if k<28 then (if k==27 then 0xa110a11 else 0) else (if k==28 then 0x4050e09 else 0))))) else (if k<34 then (if k<31 then (if k<30 then (if k==29 then 0xc0d0619 else 0) else (if k==30 then 0xa110805 else 0)) else (if k<32 then (if k==31 then 0xc0d0e09 else 0) else (if k<33 then (if k==32 then 0xe050405 else 0) else (if k==33 then 0xa090a09 else 0)))) else (if k<36 then (if k<35 then (if k==34 then 0xcec0405 else 0) else (if k==35 then 0xc010e11 else 0)) else (if k<37 then (if k==36 then 0xe110805 else 0) else (if k<38 then (if k==37 then 0x8050a49 else 0) else (if k==38 then 0xe490a49 else 0))))))) else (if k<58 then (if k<48 then (if k<43 then (if k<41 then (if k<40 then (if k==39 then 0x8050c0d else 0) else (if k==40 then 0xc110e01 else 0)) else (if k<42 then (if k==41 then 0xe110615 else 0) else (if k==42 then 0xa090619 else 0))) else (if k<45 then (if k<44 then (if k==43 then 0xe110019 else 0) else (if k==44 then 0xc010a11 else 0)) else (if k<46 then (if k==45 then 0x4054605 else 0) else (if k<47 then (if k==46 then 0xe010cec else 0) else (if k==47 then 0xa090615 else 0))))) else (if k<53 then (if k<50 then (if k<49 then (if k==48 then 0x2e050c01 else 0) else (if k==49 then 0x8050e11 else 0)) else (if k<51 then (if k==50 then 0x30090e49 else 0) else (if k<52 then (if k==51 then 0xa110c01 else 0) else (if k==52 then 0x6194609 else 0)))) else (if k<55 then (if k<54 then (if k==53 then 0xc0d0805 else 0) else (if k==54 then 0x14740e05 else 0)) else (if k<56 then (if k==55 then 0xc013c09 else 0) else (if k<57 then (if k==56 then 0xa050805 else 0) else (if k==57 then 0xa110e49 else 0)))))) else (if k<68 then (if k<63 then (if k<60 then (if k<59 then (if k==58 then 0x8050e09 else 0) else (if k==59 then 0xc010619 else 0)) else (if k<61 then (if k==60 then 0xe110a05 else 0) else (if k<62 then (if k==61 then 0xc014e11 else 0) else (if k==62 then 0x1a9c0a05 else 0)))) else (if k<65 then (if k<64 then (if k==63 then 0xa110e11 else 0) else (if k==64 then 0x8050e11 else 0)) else (if k<66 then (if k==65 then 0x8050c0d else 0) else (if k<67 then (if k==66 then 0xa090e49 else 0) else (if k==67 then 0x4050c01 else 0))))) else (if k<73 then (if k<70 then (if k<69 then (if k==68 then 0xe010cec else 0) else (if k==69 then 0xc0d5e09 else 0)) else (if k<71 then (if k==70 then 0xa050c01 else 0) else (if k<72 then (if k==71 then 0xe090e11 else 0) else (if k==72 then 0xa111205 else 0)))) else (if k<75 then (if k<74 then (if k==73 then 0xc010c0d else 0) else (if k==74 then 0x1a9c0a05 else 0)) else (if k<76 then (if k==75 then 0xc115a11 else 0) else (if k<77 then (if k==76 then 0xe010a0d else 0) else (if k==77 then 0xc114008 else 0)))))))) else (if k<117 then (if k<97 then (if k<87 then (if k<82 then (if k<80 then (if k<79 then (if k==78 then 0xe010a0d else 0) else (if k==79 then 0xc014004 else 0)) else (if k<81 then (if k==80 then 0xe090a05 else 0) else (if k==81 then 0xc091211 else 0))) else (if k<84 then (if k<83 then (if k==82 then 0xe010405 else 0) else (if k==83 then 0xc010615 else 0)) else (if k<85 then (if k==84 then 0xa090405 else 0) else (if k<86 then (if k==85 then 0xa110e11 else 0) else (if k==86 then 0xe114605 else 0))))) else (if k<92 then (if k<89 then (if k<88 then (if k==87 then 0x190a09 else 0) else (if k==88 then 0xc010a09 else 0)) else (if k<90 then (if k==89 then 0xc010e11 else 0) else (if k<91 then (if k==90 then 0x8051a05 else 0) else (if k==91 then 0xe490805 else 0)))) else (if k<94 then (if k<93 then (if k==92 then 0xc090c0d else 0) else (if k==93 then 0xe010405 else 0)) else (if k<95 then (if k==94 then 0x4050c01 else 0) else (if k<96 then (if k==95 then 0x8050e09 else 0) else (if k==96 then 0xa110e01 else 0)))))) else (if k<107 then (if k<102 then (if k<99 then (if k<98 then (if k==97 then 0x8050c0d else 0) else (if k==98 then 0xa110e05 else 0)) else (if k<100 then (if k==99 then 0x4050e09 else 0) else (if k<101 then (if k==100 then 0xe090a11 else 0) else (if k==101 then 0xe090805 else 0)))) else (if k<104 then (if k<103 then (if k==102 then 0xa110805 else 0) else (if k==103 then 0xa090e11 else 0)) else (if k<105 then (if k==104 then 0x4052e05 else 0) else (if k<106 then (if k==105 then 0xa090e05 else 0) else (if k==106 then 0xe050a05 else 0))))) else (if k<112 then (if k<109 then (if k<108 then (if k==107 then 0x8050c01 else 0) else (if k==108 then 0x30090e49 else 0)) else (if k<110 then (if k==109 then 0x8050c0d else 0) else (if k<111 then (if k==110 then 0xe050e09 else 0) else (if k==111 then 0x3a110a05 else 0)))) else (if k<114 then (if k<113 then (if k==112 then 0xf9d0804 else 0) else (if k==113 then 0xa050a09 else 0)) else (if k<115 then (if k==114 then 0xe090619 else 0) else (if k<116 then (if k==115 then 0xa050c0d else 0) else (if k==116 then 0xc010e09 else 0))))))) else (if k<137 then (if k<127 then (if k<122 then (if k<119 then (if k<118 then (if k==117 then 0xa110805 else 0) else (if k==118 then 0x8050a09 else 0)) else (if k<120 then (if k==119 then 0x8050e09 else 0) else (if k<121 then (if k==120 then 0xa490e49 else 0) else (if k==121 then 0xa050c01 else 0)))) else (if k<124 then (if k<123 then (if k==122 then 0x8050e09 else 0) else (if k==123 then 0x190e49 else 0)) else (if k<125 then (if k==124 then 0xe050c01 else 0) else (if k<126 then (if k==125 then 0xc0d0805 else 0) else (if k==126 then 0x24090805 else 0))))) else (if k<132 then (if k<129 then (if k<128 then (if k==127 then 0x8050c01 else 0) else (if k==128 then 0xe111a09 else 0)) else (if k<130 then (if k==129 then 0xc110a09 else 0) else (if k<131 then (if k==130 then 0xa090e11 else 0) else (if k==131 then 0xe015809 else 0)))) else (if k<134 then (if k<133 then (if k==132 then 0x6150c05 else 0) else (if k==133 then 0xa050c01 else 0)) else (if k<135 then (if k==134 then 0xa090809 else 0) else (if k<136 then (if k==135 then 0xe092e05 else 0) else (if k==136 then 0xc0d0805 else 0)))))) else (if k<147 then (if k<142 then (if k<139 then (if k<138 then (if k==137 then 0xc0d0e09 else 0) else (if k==138 then 0xe110805 else 0)) else (if k<140 then (if k==139 then 0x8050a09 else 0) else (if k<141 then (if k==140 then 0xc0d2e11 else 0) else (if k==141 then 0x14490805 else 0)))) else (if k<144 then (if k<143 then (if k==142 then 0x1a050c01 else 0) else (if k==143 then 0xa0d0a05 else 0)) else (if k<145 then (if k==144 then 0xc090e01 else 0) else (if k<146 then (if k==145 then 0xc0d0e09 else 0) else (if k==146 then 0xa051205 else 0))))) else (if k<152 then (if k<149 then (if k<148 then (if k==147 then 0xe090c01 else 0) else (if k==148 then 0xe490805 else 0)) else (if k<150 then (if k==149 then 0xc0d0a11 else 0) else (if k<151 then (if k==150 then 0xe111411 else 0) else (if k==151 then 0xa050c0d else 0)))) else (if k<154 then (if k<153 then (if k==152 then 0xe110805 else 0) else (if k==153 then 0x4e110a05 else 0)) else (if k<155 then (if k==154 then 0x60090a0d else 0) else (if k<156 then (if k==155 then 0x8050405 else 0) else (if k==156 then 0xe110c0d else 0))))))))) else (if k<235 then (if k<196 then (if k<176 then (if k<166 then (if k<161 then (if k<159 then (if k<158 then (if k==157 then 0x4050a11 else 0) else (if k==158 then 0xc010cec else 0)) else (if k<160 then (if k==159 then 0xe110405 else 0) else (if k==160 then 0x8050c01 else 0))) else (if k<163 then (if k<162 then (if k==161 then 0xa110e11 else 0) else (if k==162 then 0x46050e09 else 0)) else (if k<164 then (if k==163 then 0xb9d0804 else 0) else (if k<165 then (if k==164 then 0xc0d0c01 else 0) else (if k==165 then 0x3a110e05 else 0))))) else (if k<171 then (if k<168 then (if k<167 then (if k==166 then 0xc0d0e09 else 0) else (if k==167 then 0xc0d1409 else 0)) else (if k<169 then (if k==168 then 0xe490805 else 0) else (if k<170 then (if k==169 then 0xe490805 else 0) else (if k==170 then 0xc110a09 else 0)))) else (if k<173 then (if k<172 then (if k==171 then 0xa090805 else 0) else (if k==172 then 0xe050a09 else 0)) else (if k<174 then (if k==173 then 0x8050805 else 0) else (if k<175 then (if k==174 then 0xc110e01 else 0) else (if k==175 then 0xc010c0d else 0)))))) else (if k<186 then (if k<181 then (if k<178 then (if k<177 then (if k==176 then 0xa090a11 else 0) else (if k==177 then 0x2e110e05 else 0)) else (if k<179 then (if k==178 then 0x3a110e05 else 0) else (if k<180 then (if k==179 then 0xa090a09 else 0) else (if k==180 then 0xcec0405 else 0)))) else (if k<183 then (if k<182 then (if k==181 then 0x4050a0d else 0) else (if k==182 then 0xa0d0c01 else 0)) else (if k<184 then (if k==183 then 0xc016011 else 0) else (if k<185 then (if k==184 then 0xcec0405 else 0) else (if k==185 then 0xc010e01 else 0))))) else (if k<191 then (if k<188 then (if k<187 then (if k==186 then 0xe050c0d else 0) else (if k==187 then 0x4050c01 else 0)) else (if k<189 then (if k==188 then 0xc0d0a05 else 0) else (if k<190 then (if k==189 then 0xa110e05 else 0) else (if k==190 then 0xa050c01 else 0)))) else (if k<193 then (if k<192 then (if k==191 then 0x8050805 else 0) else (if k==192 then 0xc010e49 else 0)) else (if k<194 then (if k==193 then 0xc010805 else 0) else (if k<195 then (if k==194 then 0xc0d0e11 else 0) else (if k==195 then 0xa090c01 else 0))))))) else (if k<215 then (if k<205 then (if k<200 then (if k<198 then (if k<197 then (if k==196 then 0xa110e11 else 0) else (if k==197 then 0xc0d0805 else 0)) else (if k<199 then (if k==198 then 0x3a090e05 else 0) else (if k==199 then 0xe050c01 else 0))) else (if k<202 then (if k<201 then (if k==200 then 0xc0d3a11 else 0) else (if k==201 then 0x8051411 else 0)) else (if k<203 then (if k==202 then 0x12050e09 else 0) else (if k<204 then (if k==203 then 0xc090c01 else 0) else (if k==204 then 0xe090c0d else 0))))) else (if k<210 then (if k<207 then (if k<206 then (if k==205 then 0x40080c11 else 0) else (if k==206 then 0xc110a0d else 0)) else (if k<208 then (if k==207 then 0xa0d4004 else 0) else (if k<209 then (if k==208 then 0x6190a05 else 0) else (if k==209 then 0xa110e11 else 0)))) else (if k<212 then (if k<211 then (if k==210 then 0xc0d0e05 else 0) else (if k==211 then 0xc0d0e09 else 0)) else (if k<213 then (if k==212 then 0xc110a09 else 0) else (if k<214 then (if k==213 then 0xe010a0d else 0) else (if k==214 then 0xa490805 else 0)))))) else (if k<225 then (if k<220 then (if k<217 then (if k<216 then (if k==215 then 0xa110e05 else 0) else (if k==216 then 0xc0d0e11 else 0)) else (if k<218 then (if k==217 then 0x2e050a09 else 0) else (if k<219 then (if k==218 then 0xa0d0e11 else 0) else (if k==219 then 0x4050e01 else 0)))) else (if k<222 then (if k<221 then (if k==220 then 0xe050c01 else 0) else (if k==221 then 0xc0d0a09 else 0)) else (if k<223 then (if k==222 then 0x14740e05 else 0) else (if k<224 then (if k==223 then 0x1d0a11 else 0) else (if k==224 then 0xa115e11 else 0))))) else (if k<230 then (if k<227 then (if k<226 then (if k==225 then 0x6194609 else 0) else (if k==226 then 0xa090e11 else 0)) else (if k<228 then (if k==227 then 0xc115805 else 0) else (if k<229 then (if k==228 then 0xe110a0d else 0) else (if k==229 then 0x58090e11 else 0)))) else (if k<232 then (if k<231 then (if k==230 then 0xe110a05 else 0) else (if k==231 then 0xa110619 else 0)) else (if k<233 then (if k==232 then 0x190a11 else 0) else (if k<234 then (if k==233 then 0xe090e09 else 0) else (if k==234 then 0x12050c25 else 0)))))))) else (if k<274 then (if k<254 then (if k<244 then (if k<239 then (if k<237 then (if k<236 then (if k==235 then 0xc010c0d else 0) else (if k==236 then 0xc0d0805 else 0)) else (if k<238 then (if k==237 then 0xc090405 else 0) else (if k==238 then 0x4050c0d else 0))) else (if k<241 then (if k<240 then (if k==239 then 0xc0d0a09 else 0) else (if k==240 then 0xa090805 else 0)) else (if k<242 then (if k==241 then 0x4050c0d else 0) else (if k<243 then (if k==242 then 0x8050e09 else 0) else (if k==243 then 0xe490a49 else 0))))) else (if k<249 then (if k<246 then (if k<245 then (if k==244 then 0xc0d0a11 else 0) else (if k==245 then 0x8050e11 else 0)) else (if k<247 then (if k==246 then 0xe010a0d else 0) else (if k<248 then (if k==247 then 0x40040c11 else 0) else (if k==248 then 0xa090a09 else 0)))) else (if k<251 then (if k<250 then (if k==249 then 0x84040c5d else 0) else (if k==250 then 0xa050e11 else 0)) else (if k<252 then (if k==251 then 0xc0d0805 else 0) else (if k<253 then (if k==252 then 0xa110c01 else 0) else (if k==253 then 0x8090c0d else 0)))))) else (if k<264 then (if k<259 then (if k<256 then (if k<255 then (if k==254 then 0xc0d7a05 else 0) else (if k==255 then 0xc0d0e05 else 0)) else (if k<257 then (if k==256 then 0xe111405 else 0) else (if k<258 then (if k==257 then 0xe110405 else 0) else (if k==258 then 0x8040805 else 0)))) else (if k<261 then (if k<260 then (if k==259 then 0xa090b9d else 0) else (if k==260 then 0xc110619 else 0)) else (if k<262 then (if k==261 then 0xe090a0d else 0) else (if k<263 then (if k==262 then 0xe090c0d else 0) else (if k==263 then 0xa111205 else 0))))) else (if k<269 then (if k<266 then (if k<265 then (if k==264 then 0xe010019 else 0) else (if k==265 then 0xa0d5e05 else 0)) else (if k<267 then (if k==266 then 0xa0d0405 else 0) else (if k<268 then (if k==267 then 0xe056011 else 0) else (if k==268 then 0x4050c0d else 0)))) else (if k<271 then (if k<270 then (if k==269 then 0x8090a05 else 0) else (if k==270 then 0x8050c0d else 0)) else (if k<272 then (if k==271 then 0xc010a05 else 0) else (if k<273 then (if k==272 then 0x8050e05 else 0) else (if k==273 then 0x8050a49 else 0))))))) else (if k<294 then (if k<284 then (if k<279 then (if k<276 then (if k<275 then (if k==274 then 0xe110e49 else 0) else (if k==275 then 0xe015805 else 0)) else (if k<277 then (if k==276 then 0xe115e09 else 0) else (if k<278 then (if k==277 then 0xe110615 else 0) else (if k==278 then 0xe050a05 else 0)))) else (if k<281 then (if k<280 then (if k==279 then 0xa110019 else 0) else (if k==280 then 0xe010c11 else 0)) else (if k<282 then (if k==281 then 0xa090c05 else 0) else (if k<283 then (if k==282 then 0xc090c09 else 0) else (if k==283 then 0xa110e01 else 0))))) else (if k<289 then (if k<286 then (if k<285 then (if k==284 then 0xe010e09 else 0) else (if k==285 then 0xa095e19 else 0)) else (if k<287 then (if k==286 then 0xc0d0e05 else 0) else (if k<288 then (if k==287 then 0xc0d0405 else 0) else (if k==288 then 0xa090805 else 0)))) else (if k<291 then (if k<290 then (if k==289 then 0x8050e09 else 0) else (if k==290 then 0x8090a0d else 0)) else (if k<292 then (if k==291 then 0xa050e05 else 0) else (if k<293 then (if k==292 then 0xe114e11 else 0) else (if k==293 then 0xc010a11 else 0)))))) else (if k<304 then (if k<299 then (if k<296 then (if k<295 then (if k==294 then 0xa111a09 else 0) else (if k==295 then 0xe094609 else 0)) else (if k<297 then (if k==296 then 0xc111211 else 0) else (if k<298 then (if k==297 then 0xc114008 else 0) else (if k==298 then 0xc094004 else 0)))) else (if k<301 then (if k<300 then (if k==299 then 0xc090405 else 0) else (if k==300 then 0xa090805 else 0)) else (if k<302 then (if k==301 then 0xa090c11 else 0) else (if k<303 then (if k==302 then 0xa090405 else 0) else (if k==303 then 0xc0d0805 else 0))))) else (if k<309 then (if k<306 then (if k<305 then (if k==304 then 0x8051411 else 0) else (if k==305 then 0x8052409 else 0)) else (if k<307 then (if k==306 then 0xa050c0d else 0) else (if k<308 then (if k==307 then 0xa0d0e05 else 0) else (if k==308 then 0xc110e01 else 0)))) else (if k<311 then (if k<310 then (if k==309 then 0x4050805 else 0) else (if k==310 then 0x4050cec else 0)) else (if k<312 then (if k==311 then 0xe110805 else 0) else (if k<313 then (if k==312 then 0xa050a0d else 0) else (if k==313 then 0xa090c0d else 0))))))))))
def oO (a b:Nat):Nat:=(if a<6 then (if a<5 then (if a==4 then (if b<4 then (if b==2 then 0x50000000 else 0) else (if b<8 then (if b==4 then 0x55 else 0) else (if b==8 then 0x294000 else 0))) else 0) else (if a==5 then (if b<32 then (if b<21 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x3d0000 else 0) else (if b==1 then 0x1b405d0134 else 0)) else (if b<3 then (if b==2 then 0x8d01f4 else 0) else (if b==3 then 0x9d0000 else 0))) else (if b<10 then (if b<6 then (if b==4 then 0x2b40000000 else 0) else (if b==6 then 0x274 else 0)) else (if b<11 then (if b==10 then 0x2f4 else 0) else (if b==11 then 0x3340000000 else 0)))) else (if b<26 then (if b<23 then (if b<22 then (if b==21 then 0xdd0000 else 0) else (if b==22 then 0x3b4 else 0)) else (if b<24 then (if b==23 then 0xed0000 else 0) else (if b==24 then 0x43400003f4 else 0))) else (if b<28 then (if b<27 then (if b==26 then 0x4740000000 else 0) else (if b==27 then 0x12d0000 else 0)) else (if b<29 then (if b==28 then 0x4f4 else 0) else (if b<30 then (if b==29 then 0x14d0000 else 0) else (if b==30 then 0x574 else 0)))))) else (if b<57 then (if b<40 then (if b<37 then (if b<34 then (if b==32 then 0x5b40000000 else 0) else (if b==34 then 0x5f4 else 0)) else (if b<38 then (if b==37 then 0x6340000000 else 0) else (if b==38 then 0x6b419d0000 else 0))) else (if b<55 then (if b<50 then (if b==40 then 0x6f40000000 else 0) else (if b==50 then 0x1cd0000 else 0)) else (if b<56 then (if b==55 then 0x774 else 0) else (if b==56 then 0x1fd07b4 else 0)))) else (if b<71 then (if b<67 then (if b<63 then (if b==57 then 0x20d0000 else 0) else (if b==63 then 0x874 else 0)) else (if b<69 then (if b==67 then 0x8b40000000 else 0) else (if b==69 then 0x23d0000 else 0))) else (if b<74 then (if b<72 then (if b==71 then 0x934 else 0) else (if b==72 then 0x20d0000 else 0)) else (if b<75 then (if b==74 then 0x9740000000 else 0) else (if b<76 then (if b==75 then 0x9f400009b4 else 0) else (if b==76 then 0xa340000000 else 0))))))) else 0)) else (if a<7 then (if a==6 then (if b<49 then (if b<25 then (if b<13 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0xad32a8ca73 else 0) else (if b==1 then 0xb030000000 else 0)) else (if b<5 then (if b==3 then 0x2d8cb33 else 0) else (if b<6 then (if b==5 then 0x2f0cb93 else 0) else (if b==6 then 0xc232fcc000 else 0)))) else (if b<9 then (if b<8 then (if b==7 then 0xc530000000 else 0) else (if b==8 then 0x320c000 else 0)) else (if b<10 then (if b==9 then 0x32cc000 else 0) else (if b<12 then (if b==10 then 0x344cce3 else 0) else (if b==12 then 0x350c000 else 0))))) else (if b<19 then (if b<15 then (if b<14 then (if b==13 then 0xd730000000 else 0) else (if b==14 then 0x368c000 else 0)) else (if b<17 then (if b==15 then 0x368c000 else 0) else (if b<18 then (if b==17 then 0xe33380cdd3 else 0) else (if b==18 then 0x398c000 else 0)))) else (if b<21 then (if b<20 then (if b==19 then 0x3b0ce93 else 0) else (if b==20 then 0x3bcc000 else 0)) else (if b<23 then (if b==21 then 0x2b4cf23 else 0) else (if b<24 then (if b==23 then 0xf533d4c000 else 0) else (if b==24 then 0x3e0c000 else 0)))))) else (if b<36 then (if b<31 then (if b<27 then (if b<26 then (if b==25 then 0xfb30000000 else 0) else (if b==26 then 0x10133f8c000 else 0)) else (if b<28 then (if b==27 then 0x410c000 else 0) else (if b<29 then (if b==28 then 0x10a30001073 else 0) else (if b==29 then 0x10d30000000 else 0)))) else (if b<33 then (if b<32 then (if b==31 then 0x11330001103 else 0) else (if b==32 then 0x11630001133 else 0)) else (if b<34 then (if b==33 then 0x11c3464c000 else 0) else (if b<35 then (if b==34 then 0x47cc000 else 0) else (if b==35 then 0x494d223 else 0))))) else (if b<43 then (if b<40 then (if b<38 then (if b==36 then 0x494c000 else 0) else (if b==38 then 0x12830000f53 else 0)) else (if b<41 then (if b==40 then 0x12e34acc000 else 0) else (if b<42 then (if b==41 then 0x13434c4c000 else 0) else (if b==42 then 0x13a34dcc000 else 0)))) else (if b<46 then (if b<44 then (if b==43 then 0x14034f4c000 else 0) else (if b<45 then (if b==44 then 0x14030000c83 else 0) else (if b==45 then 0x1493518d433 else 0))) else (if b<47 then (if b==46 then 0x152353cd4c3 else 0) else (if b<48 then (if b==47 then 0x1553488c000 else 0) else (if b==48 then 0x1583 else 0))))))) else (if b<74 then (if b<62 then (if b<55 then (if b<52 then (if b<51 then (if b==49 then 0x15e300015b3 else 0) else (if b==51 then 0x16430001613 else 0)) else (if b<53 then (if b==52 then 0x59cc000 else 0) else (if b<54 then (if b==53 then 0x16a30000000 else 0) else (if b==54 then 0x16d3 else 0)))) else (if b<58 then (if b<57 then (if b==55 then 0x1703 else 0) else (if b==57 then 0x17630001733 else 0)) else (if b<59 then (if b==58 then 0x17c35e4c000 else 0) else (if b<61 then (if b==59 then 0x5e4c000 else 0) else (if b==61 then 0x5fcc000 else 0))))) else (if b<67 then (if b<64 then (if b<63 then (if b==62 then 0x1883614d823 else 0) else (if b==63 then 0x2a8c000 else 0)) else (if b<65 then (if b==64 then 0x18b30000000 else 0) else (if b<66 then (if b==65 then 0x638c000 else 0) else (if b==66 then 0x1943644c000 else 0)))) else (if b<70 then (if b<68 then (if b==67 then 0x19a365cc000 else 0) else (if b==68 then 0x19d3 else 0)) else (if b<71 then (if b==70 then 0x1a0300016a3 else 0) else (if b<73 then (if b==71 then 0x1a33 else 0) else (if b==73 then 0x1a630000000 else 0)))))) else (if b<85 then (if b<80 then (if b<77 then (if b<76 then (if b==74 then 0x1a93 else 0) else (if b==76 then 0x1b236bcdac3 else 0)) else (if b<78 then (if b==77 then 0x6d4c000 else 0) else (if b<79 then (if b==78 then 0x14036e0c000 else 0) else (if b==79 then 0x15230000000 else 0)))) else (if b<82 then (if b<81 then (if b==80 then 0x1be36ecc000 else 0) else (if b==81 then 0x704dbb3 else 0)) else (if b<83 then (if b==82 then 0x710dc43 else 0) else (if b<84 then (if b==83 then 0x71cda63 else 0) else (if b==84 then 0x1cd30001ca3 else 0))))) else (if b<93 then (if b<89 then (if b<88 then (if b==85 then 0x1d330001d03 else 0) else (if b==88 then 0x1d630000000 else 0)) else (if b<91 then (if b==89 then 0x764c000 else 0) else (if b<92 then (if b==91 then 0x1df30001dc3 else 0) else (if b==92 then 0x1e230000000 else 0)))) else (if b<96 then (if b<94 then (if b==93 then 0x368c000 else 0) else (if b<95 then (if b==94 then 0x1e537a0de53 else 0) else (if b==95 then 0x7acc000 else 0))) else (if b<97 then (if b==96 then 0xfb3 else 0) else (if b<98 then (if b==97 then 0x1f137b8c000 else 0) else (if b==98 then 0x1f43 else 0)))))))) else 0) else (if a<8 then (if a==7 then (if b<20 then (if b<10 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x1f920001f72 else 0) else (if b==1 then 0x1fb20000000 else 0)) else (if b<3 then (if b==2 then 0x7f49fd2 else 0) else (if b<4 then (if b==3 then 0x20120001ff2 else 0) else (if b==4 then 0x205280ca032 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x2072 else 0) else (if b==6 then 0x82ca092 else 0)) else (if b<8 then (if b==7 then 0x834a0b2 else 0) else (if b<9 then (if b==8 then 0x211283c9f92 else 0) else (if b==9 then 0x854a132 else 0))))) else (if b<15 then (if b<12 then (if b<11 then (if b==10 then 0x1fd2864a172 else 0) else (if b==11 then 0x874a1b2 else 0)) else (if b<13 then (if b==12 then 0x2212884a1f2 else 0) else (if b<14 then (if b==13 then 0x207281ca232 else 0) else (if b==14 then 0x22528948000 else 0)))) else (if b<17 then (if b<16 then (if b==15 then 0x227282ca0b2 else 0) else (if b==16 then 0x229200020f2 else 0)) else (if b<18 then (if b==17 then 0x8aca2b2 else 0) else (if b<19 then (if b==18 then 0x21f28b48000 else 0) else (if b==19 then 0x8c4a2f2 else 0)))))) else (if b<31 then (if b<25 then (if b<22 then (if b<21 then (if b==20 then 0x834a332 else 0) else (if b==21 then 0x23728d48000 else 0)) else (if b<23 then (if b==22 then 0x23b28e4a372 else 0) else (if b<24 then (if b==23 then 0x23b280ca3b2 else 0) else (if b==24 then 0x22528f48000 else 0)))) else (if b<27 then (if b<26 then (if b==25 then 0x23f28fc8000 else 0) else (if b==26 then 0x90ca412 else 0)) else (if b<28 then (if b==27 then 0x2472874a452 else 0) else (if b<30 then (if b==28 then 0x92ca492 else 0) else (if b==30 then 0x23f28fca3d2 else 0))))) else (if b<36 then (if b<33 then (if b<32 then (if b==31 then 0x251293ca4d2 else 0) else (if b==32 then 0x25520002532 else 0)) else (if b<34 then (if b==33 then 0x23f2964a572 else 0) else (if b<35 then (if b==34 then 0x25b20000000 else 0) else (if b==35 then 0x25d20000000 else 0)))) else (if b<38 then (if b<37 then (if b==36 then 0x24920000000 else 0) else (if b==37 then 0x984a5f2 else 0)) else (if b<39 then (if b==38 then 0x994a632 else 0) else (if b<40 then (if b==39 then 0x25d29a4a672 else 0) else (if b==40 then 0x26b29748000 else 0))))))) else 0) else (if a==8 then (if b<3 then (if b<1 then (if b==0 then 0x26d10000000 else 0) else (if b<2 then (if b==1 then 0x26e19b84000 else 0) else (if b==2 then 0x27119c066f1 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x9b86711 else 0) else (if b==4 then 0x27219c84000 else 0)) else (if b<6 then (if b==5 then 0x27310000000 else 0) else (if b==6 then 0x2731 else 0)))) else 0))))
def PO:=mkPO wAt oP oO 16 7 127 14
def pmB (a b:Nat):Nat:=(if a<7 then (if a<5 then (if a==4 then (if b<6 then (if b==4 then 0x2 else 0) else (if b<12 then (if b==6 then 0x2 else 0) else (if b==12 then 0x40 else 0))) else 0) else (if a<6 then (if a==5 then (if b<45 then (if b<32 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x80 else 0) else (if b==1 then 0x240 else 0)) else (if b<3 then (if b==2 then 0x804 else 0) else (if b==3 then 0x81 else 0))) else (if b<9 then (if b<7 then (if b==5 then 0x1 else 0) else (if b==7 then 0x2 else 0)) else (if b<15 then (if b==9 then 0x1 else 0) else (if b<17 then (if b==15 then 0x2 else 0) else (if b==17 then 0xc0 else 0))))) else (if b<37 then (if b<35 then (if b<33 then (if b==32 then 0x2 else 0) else (if b==33 then 0x2 else 0)) else (if b<36 then (if b==35 then 0x2 else 0) else (if b==36 then 0x1 else 0))) else (if b<41 then (if b<40 then (if b==37 then 0x1 else 0) else (if b==40 then 0x1 else 0)) else (if b<42 then (if b==41 then 0x2 else 0) else (if b<44 then (if b==42 then 0x4 else 0) else (if b==44 then 0x1 else 0)))))) else (if b<84 then (if b<57 then (if b<51 then (if b<49 then (if b==45 then 0x1 else 0) else (if b==49 then 0xc else 0)) else (if b<56 then (if b==51 then 0x1 else 0) else (if b==56 then 0x40 else 0))) else (if b<61 then (if b<58 then (if b==57 then 0x80 else 0) else (if b==58 then 0x2 else 0)) else (if b<75 then (if b==61 then 0x1 else 0) else (if b<82 then (if b==75 then 0x80 else 0) else (if b==82 then 0x40 else 0))))) else (if b<106 then (if b<94 then (if b<86 then (if b==84 then 0xc1 else 0) else (if b==86 then 0x1 else 0)) else (if b<101 then (if b==94 then 0x80 else 0) else (if b<104 then (if b==101 then 0x40 else 0) else (if b==104 then 0x2 else 0)))) else (if b<112 then (if b<108 then (if b==106 then 0x40 else 0) else (if b==108 then 0x40 else 0)) else (if b<113 then (if b==112 then 0x104 else 0) else (if b<115 then (if b==113 then 0x40 else 0) else (if b==115 then 0x4 else 0))))))) else 0) else (if a==6 then (if b<70 then (if b<38 then (if b<20 then (if b<9 then (if b<4 then (if b<1 then (if b==0 then 0xc4 else 0) else (if b<2 then (if b==1 then 0x5 else 0) else (if b==2 then 0x40 else 0))) else (if b<7 then (if b<5 then (if b==4 then 0x80 else 0) else (if b==5 then 0x2 else 0)) else (if b<8 then (if b==7 then 0x100 else 0) else (if b==8 then 0x4 else 0)))) else (if b<12 then (if b<10 then (if b==9 then 0xc0 else 0) else (if b<11 then (if b==10 then 0x1 else 0) else (if b==11 then 0x80 else 0))) else (if b<15 then (if b<14 then (if b==12 then 0xc0 else 0) else (if b==14 then 0x2 else 0)) else (if b<18 then (if b==15 then 0x41 else 0) else (if b==18 then 0x40 else 0))))) else (if b<29 then (if b<25 then (if b<21 then (if b==20 then 0x40 else 0) else (if b<23 then (if b==21 then 0x280 else 0) else (if b==23 then 0x8 else 0))) else (if b<27 then (if b<26 then (if b==25 then 0x40 else 0) else (if b==26 then 0x181 else 0)) else (if b<28 then (if b==27 then 0x100 else 0) else (if b==28 then 0x80 else 0)))) else (if b<32 then (if b<30 then (if b==29 then 0x3 else 0) else (if b<31 then (if b==30 then 0xc0 else 0) else (if b==31 then 0x340 else 0))) else (if b<36 then (if b<35 then (if b==32 then 0x5 else 0) else (if b==35 then 0x43 else 0)) else (if b<37 then (if b==36 then 0x40 else 0) else (if b==37 then 0x20 else 0)))))) else (if b<53 then (if b<46 then (if b<41 then (if b<39 then (if b==38 then 0x200 else 0) else (if b<40 then (if b==39 then 0x80 else 0) else (if b==40 then 0x4 else 0))) else (if b<43 then (if b<42 then (if b==41 then 0x1 else 0) else (if b==42 then 0x4 else 0)) else (if b<44 then (if b==43 then 0x8 else 0) else (if b==44 then 0x80 else 0)))) else (if b<49 then (if b<47 then (if b==46 then 0x100 else 0) else (if b<48 then (if b==47 then 0xc0 else 0) else (if b==48 then 0x1 else 0))) else (if b<51 then (if b<50 then (if b==49 then 0x2 else 0) else (if b==50 then 0x81 else 0)) else (if b<52 then (if b==51 then 0x100 else 0) else (if b==52 then 0x280 else 0))))) else (if b<63 then (if b<58 then (if b<54 then (if b==53 then 0x5 else 0) else (if b<57 then (if b==54 then 0x100 else 0) else (if b==57 then 0x1 else 0))) else (if b<61 then (if b<60 then (if b==58 then 0x3 else 0) else (if b==60 then 0x40 else 0)) else (if b<62 then (if b==61 then 0x3 else 0) else (if b==62 then 0x41 else 0)))) else (if b<66 then (if b<64 then (if b==63 then 0x40 else 0) else (if b<65 then (if b==64 then 0x2 else 0) else (if b==65 then 0xc1 else 0))) else (if b<68 then (if b<67 then (if b==66 then 0x2 else 0) else (if b==67 then 0x81 else 0)) else (if b<69 then (if b==68 then 0x82 else 0) else (if b==69 then 0x8d else 0))))))) else (if b<110 then (if b<88 then (if b<78 then (if b<73 then (if b<71 then (if b==70 then 0x1 else 0) else (if b<72 then (if b==71 then 0x104 else 0) else (if b==72 then 0x1 else 0))) else (if b<76 then (if b<74 then (if b==73 then 0x100 else 0) else (if b==74 then 0x80 else 0)) else (if b<77 then (if b==76 then 0x80 else 0) else (if b==77 then 0x40 else 0)))) else (if b<82 then (if b<80 then (if b==78 then 0x1c0 else 0) else (if b<81 then (if b==80 then 0x340 else 0) else (if b==81 then 0x1 else 0))) else (if b<86 then (if b<85 then (if b==82 then 0x3c0 else 0) else (if b==85 then 0x80 else 0)) else (if b<87 then (if b==86 then 0x80 else 0) else (if b==87 then 0x80 else 0))))) else (if b<98 then (if b<93 then (if b<89 then (if b==88 then 0x3 else 0) else (if b<92 then (if b==89 then 0x2 else 0) else (if b==92 then 0x1 else 0))) else (if b<95 then (if b<94 then (if b==93 then 0x141 else 0) else (if b==94 then 0x3 else 0)) else (if b<97 then (if b==95 then 0x2 else 0) else (if b==97 then 0xa else 0)))) else (if b<101 then (if b<99 then (if b==98 then 0x1 else 0) else (if b<100 then (if b==99 then 0x40 else 0) else (if b==100 then 0x4 else 0))) else (if b<105 then (if b<102 then (if b==101 then 0x104 else 0) else (if b==102 then 0x4 else 0)) else (if b<106 then (if b==105 then 0x4 else 0) else (if b==106 then 0x81 else 0)))))) else (if b<126 then (if b<119 then (if b<115 then (if b<111 then (if b==110 then 0x380 else 0) else (if b<114 then (if b==111 then 0x4 else 0) else (if b==114 then 0x182 else 0))) else (if b<117 then (if b<116 then (if b==115 then 0x1 else 0) else (if b==116 then 0xc else 0)) else (if b<118 then (if b==117 then 0x140 else 0) else (if b==118 then 0x1 else 0)))) else (if b<122 then (if b<120 then (if b==119 then 0x40 else 0) else (if b<121 then (if b==120 then 0x80 else 0) else (if b==121 then 0x42 else 0))) else (if b<124 then (if b<123 then (if b==122 then 0x2 else 0) else (if b==123 then 0x41 else 0)) else (if b<125 then (if b==124 then 0x100 else 0) else (if b==125 then 0x4 else 0))))) else (if b<139 then (if b<133 then (if b<127 then (if b==126 then 0x1 else 0) else (if b<128 then (if b==127 then 0x84 else 0) else (if b==128 then 0x100 else 0))) else (if b<136 then (if b<134 then (if b==133 then 0x3 else 0) else (if b==134 then 0x4 else 0)) else (if b<137 then (if b==136 then 0x140 else 0) else (if b==137 then 0x2c0 else 0)))) else (if b<143 then (if b<141 then (if b<140 then (if b==139 then 0x7 else 0) else (if b==140 then 0xa else 0)) else (if b<142 then (if b==141 then 0x83 else 0) else (if b==142 then 0x3 else 0))) else (if b<146 then (if b<144 then (if b==143 then 0x4 else 0) else (if b==144 then 0x8 else 0)) else (if b<147 then (if b==146 then 0x104 else 0) else (if b==147 then 0x3 else 0)))))))) else 0))) else (if a<8 then (if a==7 then (if b<29 then (if b<15 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x7 else 0) else (if b<2 then (if b==1 then 0x7 else 0) else (if b==2 then 0x204 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x18f else 0) else (if b==4 then 0x40 else 0)) else (if b<6 then (if b==5 then 0x40 else 0) else (if b==6 then 0x43 else 0)))) else (if b<11 then (if b<9 then (if b==7 then 0x3c2 else 0) else (if b<10 then (if b==9 then 0x3c4 else 0) else (if b==10 then 0x380 else 0))) else (if b<13 then (if b<12 then (if b==11 then 0xf else 0) else (if b==12 then 0x1c6 else 0)) else (if b<14 then (if b==13 then 0x3c2 else 0) else (if b==14 then 0x3 else 0))))) else (if b<22 then (if b<18 then (if b<16 then (if b==15 then 0x86 else 0) else (if b<17 then (if b==16 then 0x204 else 0) else (if b==17 then 0x3 else 0))) else (if b<20 then (if b<19 then (if b==18 then 0xc7 else 0) else (if b==19 then 0x42 else 0)) else (if b<21 then (if b==20 then 0x107 else 0) else (if b==21 then 0xc0 else 0)))) else (if b<25 then (if b<23 then (if b==22 then 0x181 else 0) else (if b<24 then (if b==23 then 0x84 else 0) else (if b==24 then 0x6 else 0))) else (if b<27 then (if b<26 then (if b==25 then 0xc7 else 0) else (if b==26 then 0x1 else 0)) else (if b<28 then (if b==27 then 0x1c0 else 0) else (if b==28 then 0x104 else 0)))))) else (if b<46 then (if b<37 then (if b<33 then (if b<30 then (if b==29 then 0x4 else 0) else (if b<32 then (if b==30 then 0x2c4 else 0) else (if b==32 then 0x1c4 else 0))) else (if b<35 then (if b<34 then (if b==33 then 0x82 else 0) else (if b==34 then 0x1df else 0)) else (if b<36 then (if b==35 then 0x4c1 else 0) else (if b==36 then 0x5c0 else 0)))) else (if b<40 then (if b<38 then (if b==37 then 0x1 else 0) else (if b<39 then (if b==38 then 0x1d3 else 0) else (if b==39 then 0x1df else 0))) else (if b<42 then (if b<41 then (if b==40 then 0x400 else 0) else (if b==41 then 0x82 else 0)) else (if b<45 then (if b==42 then 0x187 else 0) else (if b==45 then 0x5c4 else 0))))) else (if b<55 then (if b<49 then (if b<47 then (if b==46 then 0x84 else 0) else (if b<48 then (if b==47 then 0x101 else 0) else (if b==48 then 0x4 else 0))) else (if b<52 then (if b<50 then (if b==49 then 0x404 else 0) else (if b==50 then 0x4c4 else 0)) else (if b<53 then (if b==52 then 0x7 else 0) else (if b==53 then 0x4c0 else 0)))) else (if b<58 then (if b<56 then (if b==55 then 0x43 else 0) else (if b<57 then (if b==56 then 0x10 else 0) else (if b==57 then 0xc4 else 0))) else (if b<60 then (if b<59 then (if b==58 then 0x5c0 else 0) else (if b==59 then 0x5c4 else 0)) else (if b<61 then (if b==60 then 0x400 else 0) else (if b==61 then 0x17 else 0))))))) else 0) else (if a<9 then (if a==8 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x110 else 0) else (if b==1 then 0x17 else 0)) else (if b<3 then (if b==2 then 0x1d7 else 0) else (if b<4 then (if b==3 then 0x5c7 else 0) else (if b==4 then 0x1d7 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x17 else 0) else (if b==6 then 0x5c0 else 0)) else (if b<8 then (if b==7 then 0x117 else 0) else (if b<9 then (if b==8 then 0x5d4 else 0) else (if b==9 then 0x17 else 0))))) else 0) else (if a==9 then (if b==0 then 0x17 else 0) else 0))))
def PM (s j:Nat):=fld (pmB s (j/2)) 6 (j%2)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_298 7 roots_298 ops++addP pm 1 dom_413 7 roots_413 ops++addP pm 2 dom_532 7 roots_532 ops++addP pm 3 dom_348 6 roots_348 ops++addP pm 4 dom_354 6 roots_354 ops++addP pm 5 dom_351 5 roots_351 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_593 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_298 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_413 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_532 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_348 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_354 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_351 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_535 8 s (0,roots_535.map (·&&&dom_535)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_593 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_535 h
def symsG:List (List (Nat×Nat)):=[[(0x9,20),(0x2,23),(0x10,17),(0x10040,3)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_593==dom_593)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_593 gM v ys):RunD false dom_593 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_593 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c1 : ∀ i, 32 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 25 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split z4_c0 z4_c1)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c7 : ∀ i, 224 ≤ i → i < 233 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 224 = true)
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split z5_c0 z5_c1)
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := (range_split z5_c2 z5_c3)
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := (range_split z5_c4 z5_c5)
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 233 → Z 5 i = true := (range_split z5_c6 z5_c7)
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := (range_split z5_m0_0 z5_m0_1)
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 233 → Z 5 i = true := (range_split z5_m0_2 z5_m0_3)
private theorem z5 : ∀ i, 0 ≤ i → i < 233 → Z 5 i = true := (range_split z5_m1_0 z5_m1_1)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 192 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 224 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 256 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6_c9 : ∀ i, 288 ≤ i → i < 296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 288 = true)
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := (range_split z6_c0 z6_c1)
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := (range_split z6_c2 z6_c3)
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := (range_split z6_c4 z6_c5)
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := (range_split z6_c6 z6_c7)
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 296 → Z 6 i = true := (range_split z6_c8 z6_c9)
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := (range_split z6_m0_0 z6_m0_1)
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := (range_split z6_m0_2 z6_m0_3)
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := (range_split z6_m1_0 z6_m1_1)
private theorem z6 : ∀ i, 0 ≤ i → i < 296 → Z 6 i = true := (range_split z6_m2_0 z6_m0_4)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7_c0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7_c1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7_c2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7_c3 : ∀ i, 96 ≤ i → i < 126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 30 96 = true)
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := (range_split z7_c0 z7_c1)
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 126 → Z 7 i = true := (range_split z7_c2 z7_c3)
private theorem z7 : ∀ i, 0 ≤ i → i < 126 → Z 7 i = true := (range_split z7_m0_0 z7_m0_1)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 19 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_593 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
  · exact z7 i (Nat.zero_le i) hi
  · exact z8 i (Nat.zero_le i) hi
  · exact z9 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 7=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→coversP false pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD false dom_593 gM s xsM):False:=by
  have hmin:7≤s:=by have hl:=run_len h;change 8≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_593 roots_593 goal_593 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_593
theorem lowS_593:Lower false dom_593 roots_593 goal_593 10:=S_593.noCircuit
def isoMvS_599:List (Nat×Nat):=[(0x20,2),(0x340,4),(0x120,6),(0x120,1)]
theorem lowS_599:Lower false dom_599 roots_599 goal_599 10:=lower_iso_b isoMvS_599 (by decide +kernel) lowS_593
theorem lowS_624:Lower false dom_624 roots_624 goal_624 11:=lower_slice_b [(0x360,3,8)] (by decide +kernel) lowS_599
def isoMvS_625:List (Nat×Nat):=[(0x210842,1)]
theorem lowS_625:Lower false dom_625 roots_625 goal_625 11:=lower_iso_b isoMvS_625 (by decide +kernel) lowS_624
theorem lowS_627:Lower false dom_627 roots_627 goal_627 12:=lower_slice_b [(0x210842,3,1)] (by decide +kernel) lowS_625
end PEqualNP.Outside.L_meta_64221

theorem PEqualNP.Outside.L_meta_64221 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129159 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_64221.side5_not_rep PEqualNP.Outside.L_meta_64221.lowS_627
