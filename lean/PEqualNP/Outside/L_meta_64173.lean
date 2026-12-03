import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_64173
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

def dom_21 : Nat := 0x18003
def goal_21 : Nat := 0x8002
def roots_21 : List Nat := [0x3, 0x18000, 0x8001, 0x10002]
def dom_24 : Nat := 0x5000a
def goal_24 : Nat := 0x40002
def roots_24 : List Nat := [0xa, 0x50000, 0x10002, 0x40008]
def dom_42 : Nat := 0x63000
def goal_42 : Nat := 0x41000
def roots_42 : List Nat := [0x3000, 0x60000, 0x21000, 0x42000]
def dom_98 : Nat := 0x340d
def goal_98 : Nat := 0x1400
def roots_98 : List Nat := [0xd, 0x3400, 0x401, 0x1004, 0x2008]
def dom_101 : Nat := 0x5415
def goal_101 : Nat := 0x1400
def roots_101 : List Nat := [0x15, 0x5400, 0x401, 0x1004, 0x4010]
def dom_337 : Nat := 0x5ac0b
def goal_337 : Nat := 0x48c02
def roots_337 : List Nat := [0xb, 0x2c00, 0x58000, 0x8401, 0x10802, 0x42008]
def dom_338 : Nat := 0x6b40d
def goal_338 : Nat := 0x49400
def roots_338 : List Nat := [0xd, 0x3400, 0x68000, 0x8401, 0x21004, 0x42008]
def dom_339 : Nat := 0x7380e
def goal_339 : Nat := 0x41802
def roots_339 : List Nat := [0xe, 0x3800, 0x70000, 0x10802, 0x21004, 0x42008]
def dom_340 : Nat := 0x9cc13
def goal_340 : Nat := 0x8c02
def roots_340 : List Nat := [0x13, 0x4c00, 0x98000, 0x8401, 0x10802, 0x84010]
def dom_341 : Nat := 0xad415
def goal_341 : Nat := 0x9400
def roots_341 : List Nat := [0x15, 0x5400, 0xa8000, 0x8401, 0x21004, 0x84010]
def dom_342 : Nat := 0xb5816
def goal_342 : Nat := 0x1802
def roots_342 : List Nat := [0x16, 0x5800, 0xb0000, 0x10802, 0x21004, 0x84010]
def dom_396 : Nat := 0x1304c13
def goal_396 : Nat := 0x1100c02
def roots_396 : List Nat := [0x13, 0x4c00, 0x1300000, 0x100401, 0x200802, 0x1004010]
def dom_428 : Nat := 0xb5800b
def goal_428 : Nat := 0x148002
def roots_428 : List Nat := [0xb, 0x58000, 0xb00000, 0x108001, 0x210002, 0x840008]
def dom_431 : Nat := 0x1398013
def goal_431 : Nat := 0x1108002
def roots_431 : List Nat := [0x13, 0x98000, 0x1300000, 0x108001, 0x210002, 0x1080010]
def dom_434 : Nat := 0x19c8019
def goal_434 : Nat := 0x1148000
def roots_434 : List Nat := [0x19, 0xc8000, 0x1900000, 0x108001, 0x840008, 0x1080010]
def dom_505 : Nat := 0xbdc17
def goal_505 : Nat := 0x9c02
def roots_505 : List Nat := [0x17, 0x5c00, 0xb8000, 0x8401, 0x10802, 0x21004, 0x84010]
def dom_585 : Nat := 0x19ce419
def goal_585 : Nat := 0x1148400
def roots_585 : List Nat := [0x19, 0x6400, 0xc8000, 0x1900000, 0x108401, 0x842008, 0x1084010]
def dom_635 : Nat := 0x1bdec1b
def goal_635 : Nat := 0x1148c02
def roots_635 : List Nat := [0x1b, 0x6c00, 0xd8000, 0x1b00000, 0x108401, 0x210802, 0x842008, 0x1084010]
def dom_640 : Nat := 0x1bdef60
def goal_640 : Nat := 0x1148c40
def roots_640 : List Nat := [0x360, 0x6c00, 0xd8000, 0x1b00000, 0x108420, 0x210840, 0x842100, 0x1084200]
def dom_660 : Nat := 0x1bdef7b
def goal_660 : Nat := 0x1148c42
def roots_660 : List Nat := [0x1b, 0x360, 0x6c00, 0xd8000, 0x1b00000, 0x108421, 0x210842, 0x842108, 0x1084210]
abbrev dom_663 : Nat := mask256
abbrev goal_663 : Nat := 18127938
abbrev roots_663 : List Nat := xs10
theorem lowS_21:Lower false dom_21 roots_21 goal_21 3:=lower_ess_b [(0x3,16,1),(0x18000,0,15),(0x8001,16,15),(0x10002,0,1)] (by decide +kernel)
def isoMvS_24:List (Nat×Nat):=[(0x8001,2),(0x8001,3)]
theorem lowS_24:Lower false dom_24 roots_24 goal_24 3:=lower_iso_b isoMvS_24 (by decide +kernel) lowS_21
def isoMvS_42:List (Nat×Nat):=[(0x18003,2),(0x3,4),(0x3,6),(0x3,8),(0x3,10),(0x3,12),(0x8001,1)]
theorem lowS_42:Lower false dom_42 roots_42 goal_42 3:=lower_iso_b isoMvS_42 (by decide +kernel) lowS_21
theorem lowS_98:Lower false dom_98 roots_98 goal_98 2:=lower_ess_b [(0x3400,0,10),(0x401,13,10),(0x1004,13,12)] (by decide +kernel)
def isoMvS_101:List (Nat×Nat):=[(0x2008,1)]
theorem lowS_101:Lower false dom_101 roots_101 goal_101 2:=lower_iso_b isoMvS_101 (by decide +kernel) lowS_98
namespace S_337
def pG:List (Nat×Nat):=[(16,1),(0,10),(0,15),(13,10),(0,1),(16,18),(3,1),(3,18),(13,11),(13,18),(16,11),(16,15),(0,11),(0,18),(3,10),(3,11),(3,15),(13,1),(13,15),(16,10)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_337.map (·&&&dom_337)
def gM:=goal_337&&&dom_337
def NN:Nat→Nat
|2=>0x6
|3=>0x1c
|4=>0x2b
|5=>0x11
|6=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<4 then (if a<3 then (if a==2 then (if b<1 then (if b==0 then 0x412bbb940c5c35 else 0) else (if b<2 then (if b==1 then 0x446dc0541c2589 else 0) else (if b==2 then 0x46466014557c21 else 0))) else 0) else (if a==3 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x40a16034020c37 else 0) else (if b<2 then (if b==1 then 0x41206d340c574f else 0) else (if b==2 then 0x444cc7f444cc01 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x844daab45a0751 else 0) else (if b==4 then 0x84e7b278463aaf else 0)) else (if b<6 then (if b==5 then 0x85ceae1854aacb else 0) else (if b==6 then 0x8673b63860a963 else 0)))) else (if b<10 then (if b<8 then (if b==7 then 0xbd8c07f8a3e90f else 0) else (if b<9 then (if b==8 then 0xbee0037bdf487d else 0) else (if b==9 then 0xbfb5ee1bf5fd5b else 0))) else (if b<12 then (if b<11 then (if b==10 then 0xc34fe65c2ecade else 0) else (if b==11 then 0xc447ecdc35deb1 else 0)) else (if b<13 then (if b==12 then 0xd709741c5368ad else 0) else (if b==13 then 0xd83276bd78d6e9 else 0))))) else 0)) else (if a<5 then (if a==4 then (if b<11 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x33dd5702e2988 else 0) else (if b==1 then 0x3d7dd30353d5b else 0)) else (if b<3 then (if b==2 then 0x4bed8d043ad77 else 0) else (if b<4 then (if b==3 then 0x563e0f04fac0f else 0) else (if b==4 then 0x3c7c32b092ebbb else 0)))) else (if b<8 then (if b<6 then (if b==5 then 0x3dd02e33ce4b29 else 0) else (if b<7 then (if b==6 then 0x42401114020751 else 0) else (if b==7 then 0x44ab843444cc7f else 0))) else (if b<9 then (if b==8 then 0x55f99ed489f84e else 0) else (if b<10 then (if b==9 then 0x5722a17567d995 else 0) else (if b==10 then 0x8442b298442aab else 0))))) else (if b<16 then (if b<13 then (if b<12 then (if b==11 then 0x84e7bab84e7b27 else 0) else (if b==12 then 0x85ceae185466eb else 0)) else (if b<14 then (if b==13 then 0x862d6a585ceb65 else 0) else (if b<15 then (if b==14 then 0x893a6f688b2957 else 0) else (if b==15 then 0xbd4f87f8a216b0 else 0)))) else (if b<19 then (if b<17 then (if b==16 then 0xbf10ee3bebad5d else 0) else (if b<18 then (if b==17 then 0xbfb59fbbf918af else 0) else (if b==18 then 0xc33cf2bc33cead else 0))) else (if b<20 then (if b==19 then 0xc60080dc4909fd else 0) else (if b<21 then (if b==20 then 0xd664743ca347b9 else 0) else (if b==21 then 0xfd81f29 else 0)))))) else 0) else (if a<6 then (if a==5 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x332dd50332d57 else 0) else (if b==1 then 0x3d7e5703d7dd3 else 0)) else (if b<3 then (if b==2 then 0x4bee1104bed8d else 0) else (if b==3 then 0x3c3fb2b07a2c03 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x4924a6544f0ab9 else 0) else (if b==5 then 0x7c721d555549ef else 0)) else (if b<7 then (if b==6 then 0x84a16ed8442b29 else 0) else (if b<8 then (if b==7 then 0xbf109fd88956f8 else 0) else (if b==8 then 0xc33cf2b else 0))))) else 0) else (if a==6 then (if b==0 then 0x332dd5 else 0) else 0))))
def dB (a b:Nat):Nat:=(if a==0 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x580000000b else 0) else (if b<2 then (if b==1 then 0x10802058000 else 0) else (if b==2 then 0x84010010802 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x8580000840b else 0) else (if b==4 then 0x85804058802 else 0)) else (if b<6 then (if b==5 then 0x10806048403 else 0) else (if b==6 then 0x85814042c08 else 0)))) else (if b<11 then (if b<9 then (if b<8 then (if b==7 then 0x9080204840b else 0) else (if b==8 then 0x80004040000 else 0)) else (if b<10 then (if b==9 then 0x80016000002 else 0) else (if b==10 then 0x84014002c02 else 0))) else (if b<13 then (if b<12 then (if b==11 then 0x581604200b else 0) else (if b==12 then 0x90000042c0b else 0)) else (if b<14 then (if b==13 then 0x94812000802 else 0) else (if b==14 then 0x4a40b else 0))))) else 0)
def sP (k:Nat):Nat:=(if k<51 then (if k<25 then (if k<12 then (if k<6 then (if k<3 then (if k<1 then (if k==0 then 0x1a0e6 else 0) else (if k<2 then (if k==1 then 0x50509 else 0) else (if k==2 then 0x43168 else 0))) else (if k<4 then (if k==3 then 0xa1a3 else 0) else (if k<5 then (if k==4 then 0x1810e else 0) else (if k==5 then 0x8107 else 0)))) else (if k<9 then (if k<7 then (if k==6 then 0x3050f else 0) else (if k<8 then (if k==7 then 0x18510 else 0) else (if k==8 then 0x1c911 else 0))) else (if k<10 then (if k==9 then 0x1810c else 0) else (if k<11 then (if k==10 then 0x1850c else 0) else (if k==11 then 0x1d113 else 0))))) else (if k<18 then (if k<15 then (if k<13 then (if k==12 then 0x58505 else 0) else (if k<14 then (if k==13 then 0x30505 else 0) else (if k==14 then 0x18505 else 0))) else (if k<16 then (if k==15 then 0x18515 else 0) else (if k<17 then (if k==16 then 0x30d16 else 0) else (if k==17 then 0x3050c else 0)))) else (if k<21 then (if k<19 then (if k==18 then 0xb0d16 else 0) else (if k<20 then (if k==19 then 0x1dd0c else 0) else (if k==20 then 0x3050c else 0))) else (if k<23 then (if k<22 then (if k==21 then 0x1850c else 0) else (if k==22 then 0x30518 else 0)) else (if k<24 then (if k==23 then 0x21b24 else 0) else (if k==24 then 0x1e847 else 0)))))) else (if k<38 then (if k<31 then (if k<28 then (if k<26 then (if k==25 then 0x60c4c else 0) else (if k<27 then (if k==26 then 0x22d18 else 0) else (if k==27 then 0x20c4c else 0))) else (if k<29 then (if k==28 then 0x2044d else 0) else (if k<30 then (if k==29 then 0x3044e else 0) else (if k==30 then 0x1851b else 0)))) else (if k<34 then (if k<32 then (if k==31 then 0x3051c else 0) else (if k<33 then (if k==32 then 0xe91c else 0) else (if k==33 then 0xa08a3 else 0))) else (if k<36 then (if k<35 then (if k==34 then 0x11483 else 0) else (if k==35 then 0x29161 else 0)) else (if k<37 then (if k==36 then 0x21822 else 0) else (if k==37 then 0x18445 else 0))))) else (if k<44 then (if k<41 then (if k<39 then (if k==38 then 0x8aa4 else 0) else (if k<40 then (if k==39 then 0x15883 else 0) else (if k==40 then 0x610c3 else 0))) else (if k<42 then (if k==41 then 0x21822 else 0) else (if k<43 then (if k==42 then 0x20c56 else 0) else (if k==43 then 0xb8996 else 0)))) else (if k<47 then (if k<45 then (if k==44 then 0x13083 else 0) else (if k<46 then (if k==45 then 0x610c1 else 0) else (if k==46 then 0x20c22 else 0))) else (if k<49 then (if k<48 then (if k==47 then 0x8058 else 0) else (if k==48 then 0x1a203 else 0)) else (if k<50 then (if k==49 then 0x16184 else 0) else (if k==50 then 0x13060 else 0))))))) else (if k<76 then (if k<63 then (if k<57 then (if k<54 then (if k<52 then (if k==51 then 0x20c08 else 0) else (if k<53 then (if k==52 then 0x3050c else 0) else (if k==53 then 0x8b64 else 0))) else (if k<55 then (if k==54 then 0x17083 else 0) else (if k<56 then (if k==55 then 0xe10c1 else 0) else (if k==56 then 0x18642 else 0)))) else (if k<60 then (if k<58 then (if k==57 then 0x8105 else 0) else (if k<59 then (if k==58 then 0x20a3 else 0) else (if k==59 then 0x414c1 else 0))) else (if k<61 then (if k==60 then 0x114c1 else 0) else (if k<62 then (if k==61 then 0x18408 else 0) else (if k==62 then 0x18516 else 0))))) else (if k<69 then (if k<66 then (if k<64 then (if k==63 then 0x2056 else 0) else (if k<65 then (if k==64 then 0x430a3 else 0) else (if k==65 then 0x290c1 else 0))) else (if k<67 then (if k==66 then 0x20c28 else 0) else (if k<68 then (if k==67 then 0x8116 else 0) else (if k==68 then 0x2183 else 0)))) else (if k<72 then (if k<70 then (if k==69 then 0xc9061 else 0) else (if k<71 then (if k==70 then 0x39060 else 0) else (if k==71 then 0x20402 else 0))) else (if k<74 then (if k<73 then (if k==72 then 0x3044f else 0) else (if k==73 then 0x90a04 else 0)) else (if k<75 then (if k==74 then 0x13083 else 0) else (if k==75 then 0x61060 else 0)))))) else (if k<89 then (if k<82 then (if k<79 then (if k<77 then (if k==76 then 0x20c22 else 0) else (if k<78 then (if k==77 then 0x18453 else 0) else (if k==78 then 0xa0a6 else 0))) else (if k<80 then (if k==79 then 0x458a3 else 0) else (if k<81 then (if k==80 then 0xd8c20 else 0) else (if k==81 then 0x1dc28 else 0)))) else (if k<85 then (if k<83 then (if k==82 then 0xc905 else 0) else (if k<84 then (if k==83 then 0x11483 else 0) else (if k==84 then 0x20c20 else 0))) else (if k<87 then (if k<86 then (if k==85 then 0x8045 else 0) else (if k==86 then 0x11486 else 0)) else (if k<88 then (if k==87 then 0x20c20 else 0) else (if k==88 then 0x18056 else 0))))) else (if k<95 then (if k<92 then (if k<90 then (if k==89 then 0x130a4 else 0) else (if k<91 then (if k==90 then 0x20c20 else 0) else (if k==91 then 0x1844c else 0))) else (if k<93 then (if k==92 then 0x11486 else 0) else (if k<94 then (if k==93 then 0x29061 else 0) else (if k==94 then 0x8056 else 0)))) else (if k<98 then (if k<96 then (if k==95 then 0x16c83 else 0) else (if k<97 then (if k==96 then 0x20ee1 else 0) else (if k==97 then 0x8045 else 0))) else (if k<100 then (if k<99 then (if k==98 then 0x408a3 else 0) else (if k==99 then 0x20c20 else 0)) else (if k<101 then (if k==100 then 0x8105 else 0) else (if k==101 then 0x14083 else 0))))))))
def sO (a b:Nat):Nat:=(if a<4 then (if a<3 then (if a==2 then (if b<1 then (if b==0 then 0x18c066003 else 0) else (if b==1 then 0x3cc186093 else 0)) else 0) else (if a==3 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x6902c8124 else 0) else (if b==1 then 0x9904481e4 else 0)) else (if b<3 then (if b==2 then 0xc905c82a4 else 0) else (if b<4 then (if b==3 then 0xf90748364 else 0) else (if b==4 then 0x12908c8424 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x1590a484e4 else 0) else (if b==6 then 0x1890bc85a4 else 0)) else (if b<8 then (if b==7 then 0x1b90d48664 else 0) else (if b<9 then (if b==8 then 0x1e90ec8724 else 0) else (if b==9 then 0x7e4 else 0))))) else 0)) else (if a<5 then (if a==4 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x23150ea825 else 0) else (if b<2 then (if b==1 then 0x26d52ca915 else 0) else (if b==2 then 0x2a954aaa05 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x2e5568aaf5 else 0) else (if b==4 then 0x99186abe5 else 0)) else (if b<6 then (if b==5 then 0x34959aac85 else 0) else (if b==6 then 0x3855b8ad75 else 0)))) else (if b<11 then (if b<9 then (if b<8 then (if b==7 then 0x3ad46c8e65 else 0) else (if b==8 then 0x3d547c8f05 else 0)) else (if b<10 then (if b==9 then 0x4115feafa5 else 0) else (if b==10 then 0x44d61cb095 else 0))) else (if b<13 then (if b<12 then (if b==11 then 0x48963ab185 else 0) else (if b==12 then 0x4c5658b275 else 0)) else (if b<14 then (if b==13 then 0x501676b365 else 0) else (if b==14 then 0x1455 else 0))))) else 0) else (if a<6 then (if a==5 then (if b<3 then (if b<1 then (if b==0 then 0x2456a0d4a6 else 0) else (if b<2 then (if b==1 then 0x571936b566 else 0) else (if b==2 then 0x5b9ad0d626 else 0))) else (if b<4 then (if b==3 then 0x601af4d746 else 0) else (if b<5 then (if b==4 then 0x631b0cce65 else 0) else (if b==5 then 0x258b926 else 0)))) else 0) else (if a==6 then (if b==0 then 0x1506 else 0) else 0))))
def wAt:=mkWire dB 29 25 0x1ffffff
def SS:=mkSS wAt sP sO 5 13
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 7 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_337 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_21 3 s (0,roots_21.map (·&&&dom_21)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_337 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_21 h
def ori (zs:List Nat):=zs
theorem ori_ok {v ys} (h:RunD false dom_337 gM v ys):RunD false dom_337 gM v (ori ys):=h
def Z (s:Nat):=barP dom_337 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 28 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 28 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c1 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_c0 z4_c1)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_337 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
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
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD false dom_337 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_337 roots_337 goal_337 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_337
theorem lowS_337:Lower false dom_337 roots_337 goal_337 7:=S_337.noCircuit
namespace S_338
def pG:List (Nat×Nat):=[(0,10),(0,15),(13,10),(13,12),(17,18),(2,12),(3,18),(13,18),(17,12),(17,15),(0,12),(0,18),(2,10),(2,15),(2,18),(3,10),(3,12),(3,15),(13,15),(17,10)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_338.map (·&&&dom_338)
def gM:=goal_338&&&dom_338
def NN:Nat→Nat
|2=>0x1
|3=>0x1
|4=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<3 then (if a==2 then (if b==0 then 0x24e975 else 0) else 0) else (if a<4 then (if a==3 then (if b==0 then 0x2f5b4 else 0) else 0) else (if a==4 then (if b==0 then 0x401d37a else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<2 then (if b<1 then (if b==0 then 0x680000000d else 0) else (if b==1 then 0x10802068000 else 0)) else (if b<3 then (if b==2 then 0x84010021004 else 0) else (if b==3 then 0xd2008043408 else 0))) else 0)
def sP (k:Nat):Nat:=(if k<1 then (if k==0 then 0x7f3 else 0) else (if k<2 then (if k==1 then 0x2b4 else 0) else (if k==2 then 0x563 else 0)))
def sO (a b:Nat):Nat:=(if a<3 then (if a==2 then (if b==0 then 0x3 else 0) else 0) else (if a<4 then (if a==3 then (if b==0 then 0x34 else 0) else 0) else (if a==4 then (if b==0 then 0x75 else 0) else 0)))
def wAt:=mkWire dB 8 25 0x1ffffff
def SS:=mkSS wAt sP sO 3 7
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 2 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_338 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_42 3 s (0,roots_42.map (·&&&dom_42)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_338 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_42 h
def symsG:List (List (Nat×Nat)):=[[(0x4,1),(0x400,5),(0x1000,6),(0x2000,4)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_338==dom_338)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_338 gM v ys):RunD false dom_338 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_338 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s:Nat) (hs:s≤4):∀ i<NN s,bar dom_338 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
def RootZ (zs:List Nat) (s:Nat):Bool:=decide (s+1<zs.length)||cutRoot s zs||found SS NN idx s (ori zs)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootAnyChecked:xsM.sublists.all (fun zs=>!(coversP false pG zs)||span (RootZ zs) 5 0)=true:=by decide +kernel
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤4) (h:RunD false dom_338 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_338 roots_338 goal_338 5:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_338
theorem lowS_338:Lower false dom_338 roots_338 goal_338 5:=S_338.noCircuit
namespace S_339
def pG:List (Nat×Nat):=[(16,1),(2,12),(3,18),(2,1),(13,12),(16,18),(3,1),(13,11),(13,18),(16,11),(17,12),(17,18),(2,11),(2,18),(3,11),(3,12),(13,1),(16,12),(17,1),(17,11)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffff
def xsM:=roots_339.map (·&&&dom_339)
def gM:=goal_339&&&dom_339
def NN:Nat→Nat
|3=>0x4
|4=>0x6
|5=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<4 then (if a==3 then (if b<1 then (if b==0 then 0xdc57cc522e8cbf else 0) else (if b==1 then 0xe0d65e7dfe6fb3 else 0)) else 0) else (if a<5 then (if a==4 then (if b<1 then (if b==0 then 0x20c033b1fd0d07 else 0) else (if b<2 then (if b==1 then 0x2178ef920f4f2d else 0) else (if b==2 then 0xde771edd9c3cd9 else 0))) else 0) else (if a==5 then (if b==0 then 0x1e60f41 else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<3 then (if b<1 then (if b==0 then 0x700000000e else 0) else (if b<2 then (if b==1 then 0x21004070000 else 0) else (if b==2 then 0x84010021004 else 0))) else (if b<4 then (if b==3 then 0xe100404200e else 0) else (if b<5 then (if b==4 then 0x8000002100e else 0) else (if b==5 then 0xe2008043808 else 0)))) else 0)
def sP (k:Nat):Nat:=(if k<6 then (if k<3 then (if k<1 then (if k==0 then 0x7641 else 0) else (if k<2 then (if k==1 then 0x9831 else 0) else (if k==2 then 0x7a40 else 0))) else (if k<4 then (if k==3 then 0xba30 else 0) else (if k<5 then (if k==4 then 0x5410 else 0) else (if k==5 then 0x3107 else 0)))) else (if k<9 then (if k<7 then (if k==6 then 0x31b5 else 0) else (if k<8 then (if k==7 then 0x1258 else 0) else (if k==8 then 0x2643 else 0))) else (if k<11 then (if k<10 then (if k==9 then 0x4310 else 0) else (if k==10 then 0x4309 else 0)) else (if k<12 then (if k==11 then 0x102a else 0) else (if k==12 then 0x2543 else 0)))))
def sO (a b:Nat):Nat:=(if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x8411004 else 0) else (if b==1 then 0xc4 else 0)) else 0) else (if a<5 then (if a==4 then (if b<1 then (if b==0 then 0x1a555505 else 0) else (if b==1 then 0x295915f5 else 0)) else 0) else (if a==5 then (if b==0 then 0x2e6 else 0) else 0)))
def wAt:=mkWire dB 12 25 0x1ffffff
def SS:=mkSS wAt sP sO 4 10
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_339 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_24 3 s (0,roots_24.map (·&&&dom_24)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_339 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_24 h
def ori (zs:List Nat):=zs
theorem ori_ok {v ys} (h:RunD false dom_339 gM v ys):RunD false dom_339 gM v (ori ys):=h
def Z (s:Nat):=barP dom_339 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s:Nat) (hs:s≤5):∀ i<NN s,bar dom_339 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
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
theorem noRunFull (s:Nat) (hs:s≤5) (h:RunD false dom_339 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_339 roots_339 goal_339 6:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_339
theorem lowS_339:Lower false dom_339 roots_339 goal_339 6:=S_339.noCircuit
def isoMvS_340:List (Nat×Nat):=[(0x1,13),(0x2,17),(0x1000a,1),(0x800,4),(0x800,1),(0x1,14),(0x4,17)]
theorem lowS_340:Lower false dom_340 roots_340 goal_340 5:=lower_iso_b isoMvS_340 (by decide +kernel) lowS_338
namespace S_341
def pG:List (Nat×Nat):=[(0,10),(0,15),(14,10),(14,12),(2,12),(17,12),(17,15),(19,15),(0,12),(2,10),(2,15),(4,10),(4,12),(4,15),(14,15),(17,10),(19,10),(19,12)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3ffff
def xsM:=roots_341.map (·&&&dom_341)
def gM:=goal_341&&&dom_341
def NN:Nat→Nat
|2=>0x1
|3=>0x1
|_=>0
def HT:Nat→Nat→Nat
|2,0=>0x1027ea4
|3,0=>0xc0891b
|_,_=>0
def dB (a b:Nat):Nat:=(if a==0 then (if b<2 then (if b<1 then (if b==0 then 0xa800000015 else 0) else (if b==1 then 0x108020a8000 else 0)) else (if b<3 then (if b==2 then 0x108020021004 else 0) else (if b==3 then 0xa9004 else 0))) else 0)
def sP:Nat→Nat
|0=>0x399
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
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_341 gM s ys:=by simp [mkCut] at h
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_101 2 s (0,roots_101.map (·&&&dom_101)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_341 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_101 h
def ori (zs:List Nat):=zs
theorem ori_ok {v ys} (h:RunD false dom_341 gM v ys):RunD false dom_341 gM v (ori ys):=h
def Z (s:Nat):=barP dom_341 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s:Nat) (hs:s≤3):∀ i<NN s,bar dom_341 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
def RootZ (zs:List Nat) (s:Nat):Bool:=decide (s+1<zs.length)||cutRoot s zs||found SS NN idx s (ori zs)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootAnyChecked:xsM.sublists.all (fun zs=>!(coversP false pG zs)||span (RootZ zs) 4 0)=true:=by decide +kernel
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤3) (h:RunD false dom_341 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_341 roots_341 goal_341 4:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_341
theorem lowS_341:Lower false dom_341 roots_341 goal_341 4:=S_341.noCircuit
def isoMvS_342:List (Nat×Nat):=[(0x401,1),(0x15,15),(0x1,16)]
theorem lowS_342:Lower false dom_342 roots_342 goal_342 4:=lower_iso_b isoMvS_342 (by decide +kernel) lowS_341
def isoMvS_396:List (Nat×Nat):=[(0x2008,1),(0x8000,2),(0x50000,3),(0x8000,5),(0x10000,6),(0x10000,2),(0x40000,5),(0x40000,6)]
theorem lowS_396:Lower false dom_396 roots_396 goal_396 7:=lower_iso_b isoMvS_396 (by decide +kernel) lowS_337
def isoMvS_428:List (Nat×Nat):=[(0x1,16),(0x2,17),(0x1,2),(0x8,14),(0x1800,3),(0x2000,6),(0x800,9),(0x800,1),(0x6,11),(0x8,18),(0x4,20),(0x4,21)]
theorem lowS_428:Lower false dom_428 roots_428 goal_428 6:=lower_iso_b isoMvS_428 (by decide +kernel) lowS_339
def isoMvS_431:List (Nat×Nat):=[(0x1,16),(0x2,17),(0x1,2),(0x8,1),(0x8,14),(0x1800,3),(0x2000,6),(0x800,9),(0x2,11),(0x4,1),(0x4,19),(0x1000,10),(0x1004,11),(0x1000,12)]
theorem lowS_431:Lower false dom_431 roots_431 goal_431 6:=lower_iso_b isoMvS_431 (by decide +kernel) lowS_339
def isoMvS_434:List (Nat×Nat):=[(0x4,2),(0x404,1),(0x1400,4),(0x2000,6),(0x400,10),(0x20400,5),(0x1000,9),(0x1000,6),(0x40000,5),(0x20000,7),(0x20000,1)]
theorem lowS_434:Lower false dom_434 roots_434 goal_434 5:=lower_iso_b isoMvS_434 (by decide +kernel) lowS_338
namespace S_505
def pG:List (Nat×Nat):=[(16,1),(0,10),(0,15),(14,10),(0,1),(14,12),(2,1),(2,12),(4,1),(14,11),(16,11),(16,15),(17,12),(17,15),(19,15),(0,11),(0,12),(2,10),(2,11),(2,15),(4,10),(4,11),(4,12),(4,15),(14,1),(14,15),(16,10),(16,12),(17,1),(17,10),(17,11),(19,1),(19,10),(19,11),(19,12)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x7ffffffff
def xsM:=roots_505.map (·&&&dom_505)
def gM:=goal_505&&&dom_505
def NN:Nat→Nat
|3=>0x4
|4=>0x10
|5=>0xb
|6=>0x2
|_=>0
def HT (a b:Nat):Nat:=(if a<5 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x3bd62dd01c7756 else 0) else (if b==1 then 0xf151e676c70e71 else 0)) else 0) else (if a==4 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x3fae2f005c758 else 0) else (if b==1 then 0x349e0d52d84939 else 0)) else (if b<3 then (if b==2 then 0x6ec1fbd678ae85 else 0) else (if b==3 then 0x7f1e8186f50ac8 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x87603fd84dc35c else 0) else (if b==5 then 0xba80f81af9408a else 0)) else (if b<7 then (if b==6 then 0xec6bc53bae377f else 0) else (if b==7 then 0xfd7efdcec6be7b else 0)))) else 0)) else (if a<6 then (if a==5 then (if b<3 then (if b<1 then (if b==0 then 0x69dbfd169dbda9 else 0) else (if b<2 then (if b==1 then 0x6d56fbf6d103a6 else 0) else (if b==2 then 0x7a7f21d79b8737 else 0))) else (if b<4 then (if b==3 then 0x7dcc8ae7aef132 else 0) else (if b<5 then (if b==4 then 0x7ff63707e2372f else 0) else (if b==5 then 0xaaf4a8f else 0)))) else 0) else (if a==6 then (if b==0 then 0x79841346870dab else 0) else 0)))
def dB (a b:Nat):Nat:=(if a==0 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0xb800000017 else 0) else (if b==1 then 0x108020b8000 else 0)) else (if b<3 then (if b==2 then 0x42008010802 else 0) else (if b<4 then (if b==3 then 0x1082e084010 else 0) else (if b==4 then 0x171004031806 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x10800029417 else 0) else (if b==6 then 0x17300c021017 else 0)) else (if b<8 then (if b==7 then 0x172008029405 else 0) else (if b<9 then (if b==8 then 0x178020005c17 else 0) else (if b==9 then 0x10b8200bdc00 else 0))))) else 0)
def sP (k:Nat):Nat:=(if k<21 then (if k<10 then (if k<5 then (if k<2 then (if k<1 then (if k==0 then 0x4a0e1 else 0) else (if k==1 then 0x4a8e1 else 0)) else (if k<3 then (if k==2 then 0x61161 else 0) else (if k<4 then (if k==3 then 0x4b0e1 else 0) else (if k==4 then 0x40c20 else 0)))) else (if k<7 then (if k<6 then (if k==5 then 0x18409 else 0) else (if k==6 then 0x185a4 else 0)) else (if k<8 then (if k==7 then 0x24a7 else 0) else (if k<9 then (if k==8 then 0x4b861 else 0) else (if k==9 then 0x22c20 else 0))))) else (if k<15 then (if k<12 then (if k<11 then (if k==10 then 0x21c25 else 0) else (if k==11 then 0x3844c else 0)) else (if k<13 then (if k==12 then 0xbc44 else 0) else (if k<14 then (if k==13 then 0x79070 else 0) else (if k==14 then 0x61061 else 0)))) else (if k<18 then (if k<16 then (if k==15 then 0x18411 else 0) else (if k<17 then (if k==16 then 0x185a9 else 0) else (if k==17 then 0x83c87 else 0))) else (if k<19 then (if k==18 then 0x91483 else 0) else (if k<20 then (if k==19 then 0x290e1 else 0) else (if k==20 then 0x29c32 else 0)))))) else (if k<32 then (if k<26 then (if k<23 then (if k<22 then (if k==21 then 0x38409 else 0) else (if k==22 then 0x38525 else 0)) else (if k<24 then (if k==23 then 0xa4c5 else 0) else (if k<25 then (if k==24 then 0x11487 else 0) else (if k==25 then 0x21c20 else 0)))) else (if k<29 then (if k<27 then (if k==26 then 0x8045 else 0) else (if k<28 then (if k==27 then 0x3c83 else 0) else (if k==28 then 0x61061 else 0))) else (if k<30 then (if k==29 then 0x20c02 else 0) else (if k<31 then (if k==30 then 0x8a65 else 0) else (if k==31 then 0x29070 else 0))))) else (if k<37 then (if k<34 then (if k<33 then (if k==32 then 0x21c22 else 0) else (if k==33 then 0x8c5 else 0)) else (if k<35 then (if k==34 then 0x41061 else 0) else (if k<36 then (if k==35 then 0x18402 else 0) else (if k==36 then 0x3cc4 else 0)))) else (if k<40 then (if k<38 then (if k==37 then 0x29061 else 0) else (if k<39 then (if k==38 then 0x38c31 else 0) else (if k==39 then 0x8a4 else 0))) else (if k<41 then (if k==40 then 0x29061 else 0) else (if k<42 then (if k==41 then 0x18402 else 0) else (if k==42 then 0x118a4 else 0)))))))
def sO (a b:Nat):Nat:=(if a<5 then (if a<4 then (if a==3 then (if b<1 then (if b==0 then 0x84044004 else 0) else (if b==1 then 0xc4 else 0)) else 0) else (if a==4 then (if b<3 then (if b<1 then (if b==0 then 0x1a5155105 else 0) else (if b<2 then (if b==1 then 0x2952451f5 else 0) else (if b==2 then 0x3853352e5 else 0))) else (if b<4 then (if b==3 then 0x4754253d5 else 0) else (if b<5 then (if b==4 then 0x5555144c5 else 0) else (if b==5 then 0x5a5 else 0)))) else 0)) else (if a<6 then (if a==5 then (if b<2 then (if b<1 then (if b==0 then 0x6a56465f5 else 0) else (if b==1 then 0x7b67566f6 else 0)) else (if b<3 then (if b==2 then 0x8d6876816 else 0) else (if b==3 then 0x996936 else 0))) else 0) else (if a==6 then (if b==0 then 0xa579f6 else 0) else 0)))
def wAt:=mkWire dB 20 25 0x1ffffff
def SS:=mkSS wAt sP sO 5 12
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 6 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP (k:Nat):Nat:=(if k<2 then (if k<1 then (if k==0 then 0x121291 else 0) else (if k==1 then 0x2a5209 else 0)) else (if k<3 then (if k==2 then 0x111181 else 0) else (if k==3 then 0x289181 else 0)))
def oO (a b:Nat):Nat:=(if a<5 then (if a==4 then (if b<3 then (if b==0 then 0x100 else 0) else (if b<4 then (if b==3 then 0x22 else 0) else (if b==4 then 0x2100 else 0))) else 0) else (if a==5 then (if b==0 then 0x1c4061 else 0) else 0))
def PO:=mkPO wAt oP oO 12 5 31 7
def pmB (a b:Nat):Nat:=(if a<5 then (if a==4 then (if b<4 then (if b==0 then 0x8 else 0) else (if b<6 then (if b==4 then 0x8 else 0) else (if b==6 then 0x10 else 0))) else 0) else (if a<6 then (if a==5 then (if b<3 then (if b<1 then (if b==0 then 0x6 else 0) else (if b==1 then 0x1 else 0)) else (if b<5 then (if b==3 then 0x8 else 0) else (if b==5 then 0x4 else 0))) else 0) else (if a==6 then (if b==0 then 0x7 else 0) else 0)))
def PM (s j:Nat):=fld (pmB s (j/2)) 3 (j%2)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_341 4 roots_341 ops++addP pm 1 dom_340 5 roots_340 ops++addP pm 2 dom_342 4 roots_342 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_505 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_341 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_340 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_342 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_340 5 s (0,roots_340.map (·&&&dom_340)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_505 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_340 h
def symsG:List (List (Nat×Nat)):=[[(0x1,16),(0x2,14),(0x14,15),(0x400,1)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_505==dom_505)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_505 gM v ys):RunD false dom_505 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_505 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_505 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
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
theorem noRunAny (zs:List Nat) (hzs:zs∈xsM.sublists) (hcov:coversP false pG zs=true) (s:Nat) (hs:s≤6) (h:RunD false dom_505 gM s zs):False:=by
  have hall:=List.all_eq_true.1 rootAnyChecked zs hzs
  rw [hcov] at hall;simp only [Bool.not_true,Bool.false_or] at hall
  have hsp:=span_ok hall s (Nat.zero_le s) (by omega)
  unfold RootZ at hsp;simp only [Bool.or_eq_true,decide_eq_true_eq] at hsp
  rcases hsp with (hlt|hcut)|hf
  · have hl:=run_len h;omega
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_505 roots_505 goal_505 7:=lower_of_search_any (pairs:=pG) (by decide +kernel) noRunAny
end S_505
theorem lowS_505:Lower false dom_505 roots_505 goal_505 7:=S_505.noCircuit
def isoMvS_585:List (Nat×Nat):=[(0x1,14),(0x402,2),(0x6,3),(0x2,18),(0x4,4),(0x10004,5),(0x4,6),(0x804,7),(0x4,11),(0x400,10),(0x1,17),(0x800,4),(0x1,22),(0x2,14),(0x8000,1),(0x8000,8),(0x1,24),(0x1,15)]
theorem lowS_585:Lower false dom_585 roots_585 goal_585 7:=lower_iso_b isoMvS_585 (by decide +kernel) lowS_505
namespace S_635
def pG:List (Nat×Nat):=[(16,1),(0,10),(0,15),(0,20),(13,10),(0,1),(16,18),(21,24),(3,1),(3,18),(4,1),(4,24),(13,11),(13,18),(14,10),(14,11),(14,24),(16,11),(16,15),(19,15),(19,18),(19,24),(21,1),(21,11),(21,20),(23,18),(23,20),(23,24),(0,11),(0,18),(0,24),(3,10),(3,11),(3,15),(3,20),(3,24),(4,10),(4,11),(4,15),(4,18),(4,20),(13,1),(13,15),(13,20),(13,24),(14,1),(14,15),(14,18),(14,20),(16,10),(16,20),(16,24),(19,1),(19,10),(19,11),(19,20),(21,10),(21,15),(21,18),(23,1)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffffffffffffff
def xsM:=roots_635.map (·&&&dom_635)
def gM:=goal_635&&&dom_635
def NN:Nat→Nat
|3=>0xa
|4=>0x48
|5=>0xf7
|6=>0x128
|7=>0x7d
|8=>0x13
|9=>0x1
|_=>0
def HT (a b:Nat):Nat:=(if a<6 then (if a<4 then (if a==3 then (if b<2 then (if b<1 then (if b==0 then 0x169b4840500de5 else 0) else (if b==1 then 0x25367362014dbe else 0)) else (if b<3 then (if b==2 then 0x3036a782f92273 else 0) else (if b<4 then (if b==3 then 0x602980153a8841 else 0) else (if b==4 then 0xab5adc99d2f26d else 0)))) else 0) else (if a<5 then (if a==4 then (if b<18 then (if b<9 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x4165ef0381968 else 0) else (if b==1 then 0xe5feca04badf4 else 0)) else (if b<3 then (if b==2 then 0x169fe1c164ea79 else 0) else (if b==3 then 0x1afeadc1734c20 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x1e7e3c41b56708 else 0) else (if b==5 then 0x224e44d1fa158c else 0)) else (if b<7 then (if b==6 then 0x2acc3ce262f273 else 0) else (if b<8 then (if b==7 then 0x301862c2f6fff8 else 0) else (if b==8 then 0x325fe4031c1cb7 else 0))))) else (if b<13 then (if b<11 then (if b<10 then (if b==9 then 0x3dbe66b392c893 else 0) else (if b==10 then 0x3eed8ae3e197b5 else 0)) else (if b<12 then (if b==11 then 0x42bc26541d4d3b else 0) else (if b==12 then 0x442e401439035e else 0))) else (if b<15 then (if b<14 then (if b==13 then 0x4a4208a4987280 else 0) else (if b==14 then 0x4a941e84a61089 else 0)) else (if b<16 then (if b==15 then 0x4d9ec924b05414 else 0) else (if b<17 then (if b==16 then 0x57fb73f55fce99 else 0) else (if b==17 then 0x5a7ad9a59c8770 else 0)))))) else (if b<27 then (if b<22 then (if b<20 then (if b<19 then (if b==18 then 0x661ecbd5facc3e else 0) else (if b==19 then 0x6656fb56647085 else 0)) else (if b<21 then (if b==20 then 0x6c827bb6a94a05 else 0) else (if b==21 then 0x70ac5346fdf904 else 0))) else (if b<24 then (if b<23 then (if b==22 then 0x7635edf75b96e9 else 0) else (if b==23 then 0x7c4139f7912c1f else 0)) else (if b<25 then (if b==24 then 0x897c7d77e0c5e9 else 0) else (if b<26 then (if b==25 then 0x8dfd72989e470f else 0) else (if b==26 then 0x92ebd1a90c33c5 else 0))))) else (if b<31 then (if b<29 then (if b<28 then (if b==27 then 0x9d2f26d934d0d2 else 0) else (if b==28 then 0xa9562849d2f561 else 0)) else (if b<30 then (if b==29 then 0xac7495ca98b24a else 0) else (if b==30 then 0xb1a3033b0baa32 else 0))) else (if b<33 then (if b<32 then (if b==31 then 0xb728dbcb516ea4 else 0) else (if b==32 then 0xc302f0ebd24c2a else 0)) else (if b<34 then (if b==33 then 0xc8fa3c4c3aaa1b else 0) else (if b<35 then (if b==34 then 0xe121c34d277126 else 0) else (if b==35 then 0xe896c99e20ceeb else 0))))))) else 0) else (if a==5 then (if b<62 then (if b<31 then (if b<15 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0xc873c00b4972 else 0) else (if b<2 then (if b==1 then 0x153f4700e84e7 else 0) else (if b==2 then 0x2791f901f3c9e else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x32409102831c9 else 0) else (if b==4 then 0x38ec860365d62 else 0)) else (if b<6 then (if b==5 then 0x4b4ed2048bb22 else 0) else (if b==6 then 0x4e776804d961e else 0)))) else (if b<11 then (if b<9 then (if b<8 then (if b==7 then 0x5a38c3054756f else 0) else (if b==8 then 0x74c9ec074ab2b else 0)) else (if b<10 then (if b==9 then 0x81166d080ef13 else 0) else (if b==10 then 0xb69b5708c0ebc else 0))) else (if b<13 then (if b<12 then (if b==11 then 0xc32f540c3082f else 0) else (if b==12 then 0xdad2c20d80e13 else 0)) else (if b<14 then (if b==13 then 0xe5d0ba0dc2e00 else 0) else (if b==14 then 0x10ea9fd0eed891 else 0))))) else (if b<23 then (if b<19 then (if b<17 then (if b<16 then (if b==15 then 0x129b18511cc2ee else 0) else (if b==16 then 0x1496f1a1385ec1 else 0)) else (if b<18 then (if b==17 then 0x1635b5116060b6 else 0) else (if b==18 then 0x164ed6d164ea79 else 0))) else (if b<21 then (if b<20 then (if b==19 then 0x16cc8d41666bda else 0) else (if b==20 then 0x1969389188c4cf else 0)) else (if b<22 then (if b==21 then 0x1ae2ed619de4cf else 0) else (if b==22 then 0x1c484a11c23a26 else 0)))) else (if b<27 then (if b<25 then (if b<24 then (if b==23 then 0x1cfce371c7d140 else 0) else (if b==24 then 0x1e601871dd9878 else 0)) else (if b<26 then (if b==25 then 0x1fd5f7b1f30f15 else 0) else (if b==26 then 0x20bef742082f15 else 0))) else (if b<29 then (if b<28 then (if b==27 then 0x21261c2211be63 else 0) else (if b==28 then 0x234251a22b6d0f else 0)) else (if b<30 then (if b==29 then 0x24b682f247179c else 0) else (if b==30 then 0x25e66092594168 else 0)))))) else (if b<46 then (if b<38 then (if b<34 then (if b<32 then (if b==31 then 0x26d5d3b26113c4 else 0) else (if b<33 then (if b==32 then 0x2849dd8283b52a else 0) else (if b==33 then 0x29ffc4029e5e57 else 0))) else (if b<36 then (if b<35 then (if b==34 then 0x2a1d7132a1d41f else 0) else (if b==35 then 0x2a68a272a2e87b else 0)) else (if b<37 then (if b==36 then 0x2bcde9b2a81215 else 0) else (if b==37 then 0x2cbfc312c6bf9a else 0)))) else (if b<42 then (if b<40 then (if b<39 then (if b==38 then 0x2eef87c2e020c4 else 0) else (if b==39 then 0x315c31e2efc7c6 else 0)) else (if b<41 then (if b==40 then 0x34d63e7321c648 else 0) else (if b==41 then 0x355673c3556448 else 0))) else (if b<44 then (if b<43 then (if b==42 then 0x36caab63566a9a else 0) else (if b==43 then 0x37f468937301f7 else 0)) else (if b<45 then (if b==44 then 0x3910c8d381daf0 else 0) else (if b==45 then 0x3a4eb793962b0e else 0))))) else (if b<54 then (if b<50 then (if b<48 then (if b<47 then (if b==46 then 0x3aa30393a7aaa2 else 0) else (if b==47 then 0x3bccaa23acb401 else 0)) else (if b<49 then (if b==48 then 0x3dfdbaf3d5631f else 0) else (if b==49 then 0x3eeb40a3ed1ca8 else 0))) else (if b<52 then (if b<51 then (if b==50 then 0x40907c54001c94 else 0) else (if b==51 then 0x41d502f41d4d3b else 0)) else (if b<53 then (if b==52 then 0x4285dd641e0246 else 0) else (if b==53 then 0x449bb37435bd11 else 0)))) else (if b<58 then (if b<56 then (if b<55 then (if b==54 then 0x44d2c0644b49c9 else 0) else (if b==55 then 0x4562b0944d2efa else 0)) else (if b<57 then (if b==56 then 0x467324c46731ea else 0) else (if b==57 then 0x47ce7b547b7701 else 0))) else (if b<60 then (if b<59 then (if b==58 then 0x4973178491ef34 else 0) else (if b==59 then 0x4aba25b4a3b757 else 0)) else (if b<61 then (if b==60 then 0x4d17c304bac1e4 else 0) else (if b==61 then 0x4e1a71d4d17c92 else 0))))))) else (if b<93 then (if b<77 then (if b<69 then (if b<65 then (if b<63 then (if b==62 then 0x521749f4e373fa else 0) else (if b<64 then (if b==63 then 0x536561c5365328 else 0) else (if b==64 then 0x548e9d1537d489 else 0))) else (if b<67 then (if b<66 then (if b==65 then 0x558f782558f48e else 0) else (if b==66 then 0x5a62f7556c49ba else 0)) else (if b<68 then (if b==67 then 0x5cbcd855aa4227 else 0) else (if b==68 then 0x5d5fb185cce38d else 0)))) else (if b<73 then (if b<71 then (if b<70 then (if b==69 then 0x5f21e725e22c55 else 0) else (if b==70 then 0x60e929c5f448f2 else 0)) else (if b<72 then (if b==71 then 0x621928c613f199 else 0) else (if b==72 then 0x62b556762aaa17 else 0))) else (if b<75 then (if b<74 then (if b==73 then 0x64d4b7d630f6af else 0) else (if b==74 then 0x6616a5065d3b04 else 0)) else (if b<76 then (if b==75 then 0x677b4f4662d409 else 0) else (if b==76 then 0x68617bd68492bb else 0))))) else (if b<85 then (if b<81 then (if b<79 then (if b<78 then (if b==77 then 0x688989b686181f else 0) else (if b==78 then 0x6a2c6b969a8370 else 0)) else (if b<80 then (if b==79 then 0x6e72bcd6c5fdd8 else 0) else (if b==80 then 0x71b35e970441e8 else 0))) else (if b<83 then (if b<82 then (if b==81 then 0x730124a71b38dd else 0) else (if b==82 then 0x786d50175e93bf else 0)) else (if b<84 then (if b==83 then 0x79abbf678aa8d3 else 0) else (if b==84 then 0x7c512547abae4b else 0)))) else (if b<89 then (if b<87 then (if b<86 then (if b==85 then 0x7d11ea67c51548 else 0) else (if b==86 then 0x80f8cd87ecc226 else 0)) else (if b<88 then (if b==87 then 0x87596fb8713603 else 0) else (if b==88 then 0x889888a8777c2c else 0))) else (if b<91 then (if b<90 then (if b==89 then 0x8969ac788ee787 else 0) else (if b==90 then 0x8a5b2b88a38a79 else 0)) else (if b<92 then (if b==91 then 0x8b969438aa9ca5 else 0) else (if b==92 then 0x8c3eb618c1ac8c else 0)))))) else (if b<108 then (if b<100 then (if b<96 then (if b<94 then (if b==93 then 0x90f55be9051519 else 0) else (if b<95 then (if b==94 then 0x91ec96691323c3 else 0) else (if b==95 then 0x98545d792839ce else 0))) else (if b<98 then (if b<97 then (if b==96 then 0x9abf83f99e4c3c else 0) else (if b==97 then 0x9df65ad9cdf40b else 0)) else (if b<99 then (if b==98 then 0x9f0f9a49efe310 else 0) else (if b==99 then 0xa157676a046319 else 0)))) else (if b<104 then (if b<102 then (if b<101 then (if b==100 then 0xa38dfcea26c72c else 0) else (if b==101 then 0xaa437f0a5eb916 else 0)) else (if b<103 then (if b==102 then 0xb1a3327b1a3033 else 0) else (if b==103 then 0xb2e9c9bb1cb3fd else 0))) else (if b<106 then (if b<105 then (if b==104 then 0xb3ee14fb2eee6e else 0) else (if b==105 then 0xb55df7ab47af30 else 0)) else (if b<107 then (if b==106 then 0xb90a2fab759b72 else 0) else (if b==107 then 0xba770a2ba14bb9 else 0))))) else (if b<116 then (if b<112 then (if b<110 then (if b<109 then (if b==108 then 0xbdb0e7abab4398 else 0) else (if b==109 then 0xc01bb4abe437b5 else 0)) else (if b<111 then (if b==110 then 0xc0e8722c07f35f else 0) else (if b==111 then 0xc7dd7a6c69ef6d else 0))) else (if b<114 then (if b<113 then (if b==112 then 0xc7f5907c7dda9a else 0) else (if b==113 then 0xc9d37fec81cec9 else 0)) else (if b<115 then (if b==114 then 0xccd5ed7cc48d73 else 0) else (if b==115 then 0xce38a76cd67dc8 else 0)))) else (if b<120 then (if b<118 then (if b<117 then (if b==116 then 0xcf0003dcee3893 else 0) else (if b==117 then 0xd27741ad277126 else 0)) else (if b<119 then (if b==118 then 0xd722e95d62d640 else 0) else (if b==119 then 0xda1c8bcd9920b7 else 0))) else (if b<122 then (if b<121 then (if b==120 then 0xe1bc815dcccd83 else 0) else (if b==121 then 0xe813e7ce394ca0 else 0)) else (if b<123 then (if b==122 then 0xfbd1b79ee279fe else 0) else (if b==123 then 0xfbf00aa else 0)))))))) else 0))) else (if a<8 then (if a<7 then (if a==6 then (if b<74 then (if b<37 then (if b<18 then (if b<9 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x4574300047aa else 0) else (if b==1 then 0x8285b0059d6f else 0)) else (if b<3 then (if b==2 then 0x13bb660082b4f else 0) else (if b==3 then 0x3427e301a3ad6 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x4167d603b5b10 else 0) else (if b==5 then 0x4598c004237d6 else 0)) else (if b<7 then (if b==6 then 0x4cdaa404947e3 else 0) else (if b<8 then (if b==7 then 0x52c66b04d676e else 0) else (if b==8 then 0x6e27df05a79ab else 0))))) else (if b<13 then (if b<11 then (if b<10 then (if b==9 then 0x858b7007a9321 else 0) else (if b==10 then 0xa54c96093e40c else 0)) else (if b<12 then (if b==11 then 0xb0180b0aa9e77 else 0) else (if b==12 then 0xc9f0840b5914a else 0))) else (if b<15 then (if b<14 then (if b==13 then 0xd0c6590cd8dd8 else 0) else (if b==14 then 0xddd28c0db48b2 else 0)) else (if b<16 then (if b==15 then 0xe881240dec32e else 0) else (if b<17 then (if b==16 then 0xfa714e0eeeb39 else 0) else (if b==17 then 0x112d7010fc7f4a else 0)))))) else (if b<27 then (if b<22 then (if b<20 then (if b<19 then (if b==18 then 0x165e9f411eb5b7 else 0) else (if b==19 then 0x177f946177f652 else 0)) else (if b<21 then (if b==20 then 0x17d584317d554f else 0) else (if b==21 then 0x1969389190103d else 0))) else (if b<24 then (if b<23 then (if b==22 then 0x19878ba196967d else 0) else (if b==23 then 0x1bbb6da1a2c4a7 else 0)) else (if b<25 then (if b==24 then 0x1eed05f1c94aeb else 0) else (if b<26 then (if b==25 then 0x202f4b71fe2490 else 0) else (if b==26 then 0x20e694420b3b17 else 0))))) else (if b<32 then (if b<29 then (if b<28 then (if b==27 then 0x2197a1d20e6c38 else 0) else (if b==28 then 0x22711222270e2e else 0)) else (if b<30 then (if b==29 then 0x23dcb8d23dc899 else 0) else (if b<31 then (if b==30 then 0x245532d244e4e3 else 0) else (if b==31 then 0x24ac3c824ac27e else 0)))) else (if b<34 then (if b<33 then (if b==32 then 0x25e6609253faba else 0) else (if b==33 then 0x26c4d4125e68fd else 0)) else (if b<35 then (if b==34 then 0x278b38a271ac3e else 0) else (if b<36 then (if b==35 then 0x29978f4278b67e else 0) else (if b==36 then 0x29a336429a3070 else 0))))))) else (if b<55 then (if b<46 then (if b<41 then (if b<39 then (if b<38 then (if b==37 then 0x2a95aa92a6b018 else 0) else (if b==38 then 0x2b3c29e2b3bfaa else 0)) else (if b<40 then (if b==39 then 0x2e7d9d02dd40de else 0) else (if b==40 then 0x2f21a752efac2c else 0))) else (if b<43 then (if b<42 then (if b==41 then 0x302c0332f27b7f else 0) else (if b==42 then 0x30a86b230766f7 else 0)) else (if b<44 then (if b==43 then 0x312964831294fe else 0) else (if b<45 then (if b==44 then 0x324373e31b651d else 0) else (if b==45 then 0x34ee0fc346e09b else 0))))) else (if b<50 then (if b<48 then (if b<47 then (if b==46 then 0x34fe74e34ee3f0 else 0) else (if b==47 then 0x38110f3366276a else 0)) else (if b<49 then (if b==48 then 0x3a8169939e682d else 0) else (if b==49 then 0x3da9cad3d2a7c7 else 0))) else (if b<52 then (if b<51 then (if b==50 then 0x40592033e727d0 else 0) else (if b==51 then 0x4100b534098be3 else 0)) else (if b<53 then (if b==52 then 0x42a20ea41ad7f8 else 0) else (if b<54 then (if b==53 then 0x42d520b42d4f17 else 0) else (if b==54 then 0x44337eb44129ef else 0)))))) else (if b<64 then (if b<59 then (if b<57 then (if b<56 then (if b==55 then 0x44ebe0044da681 else 0) else (if b==56 then 0x46734d4463cab6 else 0)) else (if b<58 then (if b==57 then 0x490b551490ae2c else 0) else (if b==58 then 0x4b31c58490b845 else 0))) else (if b<61 then (if b<60 then (if b==59 then 0x4d7ddd34d17f1a else 0) else (if b==60 then 0x4eae32f4db23d1 else 0)) else (if b<62 then (if b==61 then 0x4ecc8604ecc56c else 0) else (if b<63 then (if b==62 then 0x521a6064ff78b4 else 0) else (if b==63 then 0x52eb59852cd35b else 0))))) else (if b<69 then (if b<66 then (if b<65 then (if b==64 then 0x552714252eb88c else 0) else (if b==65 then 0x5585d355527436 else 0)) else (if b<67 then (if b==66 then 0x55cff9b5586029 else 0) else (if b<68 then (if b==67 then 0x56dc6cf565c66e else 0) else (if b==68 then 0x57367b156dc9c3 else 0)))) else (if b<71 then (if b<70 then (if b==69 then 0x5850d3d5830d60 else 0) else (if b==70 then 0x59fac295982d60 else 0)) else (if b<72 then (if b==71 then 0x5c219d15bd4e00 else 0) else (if b<73 then (if b==72 then 0x5e04a185cf77cc else 0) else (if b==73 then 0x5f7a80c5eab816 else 0)))))))) else (if b<111 then (if b<92 then (if b<83 then (if b<78 then (if b<76 then (if b<75 then (if b==74 then 0x637f0096123774 else 0) else (if b==75 then 0x6621dbe646c831 else 0)) else (if b<77 then (if b==76 then 0x6861aa76649380 else 0) else (if b==77 then 0x690abb768e889f else 0))) else (if b<80 then (if b<79 then (if b==78 then 0x69d310c6940024 else 0) else (if b==79 then 0x6a990276a7522a else 0)) else (if b<81 then (if b==80 then 0x6d0fd4a6a9931b else 0) else (if b<82 then (if b==81 then 0x6fa06b06de0fd0 else 0) else (if b==82 then 0x71c67a76fa09a4 else 0))))) else (if b<87 then (if b<85 then (if b<84 then (if b==83 then 0x7715a097715715 else 0) else (if b==84 then 0x79438aa782df8e else 0)) else (if b<86 then (if b==85 then 0x7a6fc9279de716 else 0) else (if b==86 then 0x7b1c7117a91769 else 0))) else (if b<89 then (if b<88 then (if b==87 then 0x7be91fc7be8f08 else 0) else (if b==88 then 0x7e3e35f7d263cb else 0)) else (if b<90 then (if b==89 then 0x7ee5d9f7eb70dd else 0) else (if b<91 then (if b==90 then 0x7ff68b17f18266 else 0) else (if b==91 then 0x81175028035056 else 0)))))) else (if b<101 then (if b<96 then (if b<94 then (if b<93 then (if b==92 then 0x835f6c3835f3cf else 0) else (if b==93 then 0x83fbb19838a8d0 else 0)) else (if b<95 then (if b==94 then 0x84c5ff3844cdf7 else 0) else (if b==95 then 0x8617a7b850739a else 0))) else (if b<98 then (if b<97 then (if b==96 then 0x88d054a865ae04 else 0) else (if b==97 then 0x8a6d48d89eb1a6 else 0)) else (if b<99 then (if b==98 then 0x8ad206d8ab2f1b else 0) else (if b<100 then (if b==99 then 0x8b2e5f78ad2361 else 0) else (if b==100 then 0x8ce3aa38b50a75 else 0))))) else (if b<106 then (if b<103 then (if b<102 then (if b==101 then 0x8f300528e0a1d2 else 0) else (if b==102 then 0x8ff9e3f8f7f3ce else 0)) else (if b<104 then (if b==103 then 0x90d4dfe905df0f else 0) else (if b<105 then (if b==104 then 0x922a3d891460fe else 0) else (if b==105 then 0x92a4abe9248909 else 0)))) else (if b<108 then (if b<107 then (if b==106 then 0x96384c79321d1a else 0) else (if b==107 then 0x970073c969bd75 else 0)) else (if b<109 then (if b==108 then 0x995303f9823818 else 0) else (if b<110 then (if b==109 then 0x99db4e3997c8f0 else 0) else (if b==110 then 0x9a1775c99e22ef else 0))))))) else (if b<129 then (if b<120 then (if b<115 then (if b<113 then (if b<112 then (if b==111 then 0x9b31e7d9a574f3 else 0) else (if b==112 then 0x9cfce589b72c0b else 0)) else (if b<114 then (if b==113 then 0xa1505489ec6703 else 0) else (if b==114 then 0xa395968a2a0176 else 0))) else (if b<117 then (if b<116 then (if b==115 then 0xa54dc96a54d9a2 else 0) else (if b==116 then 0xa63db24a623d3b else 0)) else (if b<118 then (if b==117 then 0xa89843aa71fd85 else 0) else (if b<119 then (if b==118 then 0xade7ca2ad3e04d else 0) else (if b==119 then 0xb0c763caf16eb4 else 0))))) else (if b<124 then (if b<122 then (if b<121 then (if b==120 then 0xb157e7ab138dd3 else 0) else (if b==121 then 0xb18266eb15816e else 0)) else (if b<123 then (if b==122 then 0xb1cb6efb1cb3fb else 0) else (if b==123 then 0xb28194fb24c4e2 else 0))) else (if b<126 then (if b<125 then (if b==124 then 0xb462008b3cff12 else 0) else (if b==125 then 0xb47b224b47af30 else 0)) else (if b<127 then (if b==126 then 0xb611cf1b493091 else 0) else (if b<128 then (if b==127 then 0xb80a986b6b8986 else 0) else (if b==128 then 0xbbc4d63bb6aec3 else 0)))))) else (if b<138 then (if b<133 then (if b<131 then (if b<130 then (if b==129 then 0xbe16b15bc45ac6 else 0) else (if b==130 then 0xc09d569c04c3cd else 0)) else (if b<132 then (if b==131 then 0xc110aeac0fdd67 else 0) else (if b==132 then 0xc3968f5c110dde else 0))) else (if b<135 then (if b<134 then (if b==133 then 0xc583f3bc54d552 else 0) else (if b==134 then 0xc71a6c4c67628f else 0)) else (if b<136 then (if b==135 then 0xc7a656ec71a9b8 else 0) else (if b<137 then (if b==136 then 0xc849bcac8498d6 else 0) else (if b==137 then 0xc9fa352c93182f else 0))))) else (if b<143 then (if b<140 then (if b<139 then (if b==138 then 0xcccc1fbca480b9 else 0) else (if b==139 then 0xcf887d5cd77093 else 0)) else (if b<141 then (if b==140 then 0xcf91abccf917c8 else 0) else (if b<142 then (if b==141 then 0xdee0482d8b00bc else 0) else (if b==142 then 0xe1d2362e1881c8 else 0)))) else (if b<145 then (if b<144 then (if b==143 then 0xe983f17e72f662 else 0) else (if b==144 then 0xec46bd4ec468e0 else 0)) else (if b<146 then (if b==145 then 0xf3929e0ec638b1 else 0) else (if b<147 then (if b==146 then 0xf3bbc39f3bb945 else 0) else (if b==147 then 0xff15753f8d06de else 0))))))))) else 0) else (if a==7 then (if b<31 then (if b<15 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0x1a803001a50f else 0) else (if b<2 then (if b==1 then 0xb566f00b537b else 0) else (if b==2 then 0x13b78a00cf2e6 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x714d56061ab20 else 0) else (if b==4 then 0x7ee45b07ee167 else 0)) else (if b<6 then (if b==5 then 0x8c57d208c54de else 0) else (if b==6 then 0x99ebe308d60c0 else 0)))) else (if b<11 then (if b<9 then (if b<8 then (if b==7 then 0xaac20509ec94a else 0) else (if b==8 then 0xb9cf4c0b9cc58 else 0)) else (if b<10 then (if b==9 then 0xd83fe20c70a8c else 0) else (if b==10 then 0xf3ee020e867ed else 0))) else (if b<13 then (if b<12 then (if b==11 then 0x118326b0f5fbfe else 0) else (if b==12 then 0x176fd61135e553 else 0)) else (if b<14 then (if b==13 then 0x1901331190103d else 0) else (if b==14 then 0x1e84d13191f56e else 0))))) else (if b<23 then (if b<19 then (if b<17 then (if b<16 then (if b==15 then 0x212f6d11f7a144 else 0) else (if b==16 then 0x218bb7a218b886 else 0)) else (if b<18 then (if b==17 then 0x22a394e2283d62 else 0) else (if b==18 then 0x2443f3222a3c42 else 0))) else (if b<21 then (if b<20 then (if b==19 then 0x28fe52424ac568 else 0) else (if b==20 then 0x2c0814228fe818 else 0)) else (if b<22 then (if b==21 then 0x2e8a3c62d5c509 else 0) else (if b==22 then 0x3074dc02ebf833 else 0)))) else (if b<27 then (if b<25 then (if b<24 then (if b==23 then 0x313607031297e8 else 0) else (if b==24 then 0x33601d63136364 else 0)) else (if b<26 then (if b==25 then 0x346497e33604ca else 0) else (if b==26 then 0x37a8da734c822c else 0))) else (if b<29 then (if b<28 then (if b==27 then 0x3cf2bba38839aa else 0) else (if b==28 then 0x41c1e1f4168717 else 0)) else (if b<30 then (if b==29 then 0x456f71343bb067 else 0) else (if b==30 then 0x490a0df46734d2 else 0)))))) else (if b<47 then (if b<39 then (if b<35 then (if b<33 then (if b<32 then (if b==31 then 0x4d17f184b6a504 else 0) else (if b==32 then 0x4ff78b24f6528a else 0)) else (if b<34 then (if b==33 then 0x50ade064ff7ba6 else 0) else (if b==34 then 0x55b8bc1543e1a8 else 0))) else (if b<37 then (if b<36 then (if b==35 then 0x59f121a5603285 else 0) else (if b==36 then 0x5e102465b1e366 else 0)) else (if b<38 then (if b==37 then 0x5ea24295ea2135 else 0) else (if b==38 then 0x608b4c9608b1d5 else 0)))) else (if b<43 then (if b<41 then (if b<40 then (if b==39 then 0x6861aa565e1034 else 0) else (if b==40 then 0x6947bf56947901 else 0)) else (if b<42 then (if b==41 then 0x6fd08c46ba354a else 0) else (if b==42 then 0x77e0a2777a7194 else 0))) else (if b<45 then (if b<44 then (if b==43 then 0x810b9887d87ec1 else 0) else (if b==44 then 0x882dff68617d65 else 0)) else (if b<46 then (if b==45 then 0x8e8d63f8a1b170 else 0) else (if b==46 then 0x929c8d891f9570 else 0))))) else (if b<55 then (if b<51 then (if b<49 then (if b<48 then (if b==47 then 0x93bd82a93bd536 else 0) else (if b==48 then 0x94137279413433 else 0)) else (if b<50 then (if b==49 then 0xa7a81c39593f3c else 0) else (if b==50 then 0xab2bf92aa52b81 else 0))) else (if b<53 then (if b<52 then (if b==51 then 0xb9e7b91ab2c286 else 0) else (if b==52 then 0xbbc4d61bac0fa2 else 0)) else (if b<54 then (if b==53 then 0xbe0e947bbc5055 else 0) else (if b==54 then 0xbedffcebe5b96e else 0)))) else (if b<59 then (if b<57 then (if b<56 then (if b==55 then 0xbf130efbf12dfb else 0) else (if b==56 then 0xc968461c27a99a else 0)) else (if b<58 then (if b==57 then 0xca577acc968755 else 0) else (if b==58 then 0xcb0a744cb0a450 else 0))) else (if b<61 then (if b<60 then (if b==59 then 0xd06fbf5cd957e5 else 0) else (if b==60 then 0xe1d2654e1d2360 else 0)) else (if b<62 then (if b==61 then 0xf65d217f3747a3 else 0) else (if b==62 then 0xf7af217 else 0))))))) else 0)) else (if a<9 then (if a==8 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x24ac566244421c else 0) else (if b==1 then 0x59f121831297e6 else 0)) else (if b<3 then (if b==2 then 0x5e1024459f150c else 0) else (if b<4 then (if b==3 then 0x8513fa45e10538 else 0) else (if b==4 then 0x88ae9708617d63 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x9ac2bf7955d452 else 0) else (if b==6 then 0x9e469c69d6d5b5 else 0)) else (if b<8 then (if b==7 then 0xbda65fb9e46cba else 0) else (if b<9 then (if b==8 then 0xfeb768cc0b0219 else 0) else (if b==9 then 0xfeb7980 else 0))))) else 0) else (if a==9 then (if b==0 then 0x244421a else 0) else 0))))
def dB (a b:Nat):Nat:=(if a<2 then (if a<1 then (if a==0 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0xd80000001b else 0) else (if b==1 then 0x36000000d8000 else 0)) else (if b<3 then (if b==2 then 0x421004108401 else 0) else (if b==3 then 0x2108020842008 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x15bd814148c03 else 0) else (if b==5 then 0x2908062dec02 else 0)) else (if b<7 then (if b==6 then 0x218d8242d8802 else 0) else (if b==7 then 0x2211806846c08 else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x21b0005b10802 else 0) else (if b==9 then 0x2201005108403 else 0)) else (if b<11 then (if b==10 then 0x90005846c0a else 0) else (if b==11 then 0x8d805086c10 else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x200000410841b else 0) else (if b==13 then 0x129483710841b else 0)) else (if b<15 then (if b==14 then 0x108403718c41b else 0) else (if b==15 then 0x800050c4012 else 0))))) else 0) else (if a==1 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x2200005086c1b else 0) else (if b==1 then 0x200d80494a409 else 0)) else (if b<3 then (if b==2 then 0x200100508401b else 0) else (if b==3 then 0x81801b16c02 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x368000494ec09 else 0) else (if b==5 then 0x21b8020000802 else 0)) else (if b<7 then (if b==6 then 0x109d815b42008 else 0) else (if b==7 then 0x21080718c411 else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x91004006c0a else 0) else (if b==9 then 0x63180794a40b else 0)) else (if b<11 then (if b==10 then 0x108d8360d8802 else 0) else (if b==11 then 0x8100494ec1b else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x9d804846c0a else 0) else (if b==13 then 0x7b180708401a else 0)) else (if b<15 then (if b==14 then 0x3601005084013 else 0) else (if b==15 then 0x368d811184012 else 0))))) else 0)) else (if a<3 then (if a==2 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x37bc031148401 else 0) else (if b==1 then 0x231d83718ec11 else 0)) else (if b<3 then (if b==2 then 0x42d804842009 else 0) else (if b==3 then 0x25bd8242d881b else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x108581104001b else 0) else (if b==5 then 0x1801b18c1b else 0)) else (if b<7 then (if b==6 then 0x252d824042002 else 0) else (if b==7 then 0x21d83610ec01 else 0)))) else (if b<12 then (if b<10 then (if b<9 then (if b==8 then 0x631836006c1b else 0) else (if b==9 then 0x42103708c012 else 0)) else (if b<11 then (if b==10 then 0xd825048000 else 0) else (if b==11 then 0x2109820ada81b else 0))) else (if b<14 then (if b<13 then (if b==12 then 0x729481b else 0) else (if b==13 then 0x361000400000a else 0)) else (if b<15 then (if b==14 then 0x1084016100002 else 0) else (if b==15 then 0x21080238c6c1b else 0))))) else 0) else (if a==3 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x1d804000001 else 0) else (if b==1 then 0x208d800008002 else 0)) else (if b<3 then (if b==2 then 0x2080001000c00 else 0) else (if b<4 then (if b==3 then 0x8000684a00a else 0) else (if b==4 then 0x3684037250802 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x25b9024a5281b else 0) else (if b==6 then 0x3631806000012 else 0)) else (if b<8 then (if b==7 then 0x36ad814a56c0a else 0) else (if b<9 then (if b==8 then 0x3621037b4a409 else 0) else (if b==9 then 0x1b5280a else 0))))) else 0)))
def sP (k:Nat):Nat:=(if k<620 then (if k<310 then (if k<155 then (if k<77 then (if k<38 then (if k<19 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then (if k==0 then 0x61c488 else 0) else (if k==1 then 0x61c508 else 0)) else (if k<3 then (if k==2 then 0x63460b else 0) else (if k==3 then 0x203c702 else 0))) else (if k<6 then (if k<5 then (if k==4 then 0x204888e else 0) else (if k==5 then 0x204870c else 0)) else (if k<7 then (if k==6 then 0x2638202 else 0) else (if k<8 then (if k==7 then 0x2050884 else 0) else (if k==8 then 0x2048702 else 0))))) else (if k<14 then (if k<11 then (if k<10 then (if k==9 then 0x2058215 else 0) else (if k==10 then 0xe30c17 else 0)) else (if k<12 then (if k==11 then 0x3238203 else 0) else (if k<13 then (if k==12 then 0x1810811 else 0) else (if k==13 then 0x240c8e else 0)))) else (if k<16 then (if k<15 then (if k==14 then 0x2068302 else 0) else (if k==15 then 0x386c101 else 0)) else (if k<17 then (if k==16 then 0x3a08090 else 0) else (if k<18 then (if k==17 then 0x1610812 else 0) else (if k==18 then 0x2e0cb0c else 0)))))) else (if k<28 then (if k<23 then (if k<21 then (if k<20 then (if k==19 then 0x678604 else 0) else (if k==20 then 0x1a3021f else 0)) else (if k<22 then (if k==21 then 0x1c30203 else 0) else (if k==22 then 0x1604820 else 0))) else (if k<25 then (if k<24 then (if k==23 then 0x20cf0c else 0) else (if k==24 then 0x4218604 else 0)) else (if k<26 then (if k==25 then 0x2464702 else 0) else (if k<27 then (if k==26 then 0x4410110 else 0) else (if k==27 then 0x1810823 else 0))))) else (if k<33 then (if k<30 then (if k<29 then (if k==28 then 0x40c69d else 0) else (if k==29 then 0x2051184 else 0)) else (if k<31 then (if k==30 then 0x4a18202 else 0) else (if k<32 then (if k==31 then 0x18613a6 else 0) else (if k==32 then 0x85c187 else 0)))) else (if k<35 then (if k<34 then (if k==33 then 0x40d20c else 0) else (if k==34 then 0x2059418 else 0)) else (if k<36 then (if k==35 then 0xe30217 else 0) else (if k<37 then (if k==36 then 0x1810ba9 else 0) else (if k==37 then 0x2a8807 else 0))))))) else (if k<57 then (if k<47 then (if k<42 then (if k<40 then (if k<39 then (if k==38 then 0x2b1584 else 0) else (if k==39 then 0x521c60b else 0)) else (if k<41 then (if k==40 then 0xe30581 else 0) else (if k==41 then 0x4838210 else 0))) else (if k<44 then (if k<43 then (if k==42 then 0x854811 else 0) else (if k==43 then 0x80cb05 else 0)) else (if k<45 then (if k==44 then 0x61d68c else 0) else (if k<46 then (if k==45 then 0x5c6c601 else 0) else (if k==46 then 0x1cbc110 else 0))))) else (if k<52 then (if k<49 then (if k<48 then (if k==47 then 0x808807 else 0) else (if k==48 then 0x604118e else 0)) else (if k<50 then (if k==49 then 0x58ac284 else 0) else (if k<51 then (if k==50 then 0x2488101 else 0) else (if k==51 then 0x1860090 else 0)))) else (if k<54 then (if k<53 then (if k==52 then 0x8c5086 else 0) else (if k==53 then 0x20c38e else 0)) else (if k<55 then (if k==54 then 0x61c608 else 0) else (if k<56 then (if k==55 then 0x2ca0618 else 0) else (if k==56 then 0x4618103 else 0)))))) else (if k<67 then (if k<62 then (if k<59 then (if k<58 then (if k==57 then 0x1c08812 else 0) else (if k==58 then 0x240924 else 0)) else (if k<60 then (if k==59 then 0x20c8902 else 0) else (if k<61 then (if k==60 then 0x2c6d982 else 0) else (if k==61 then 0x1c31790 else 0)))) else (if k<64 then (if k<63 then (if k==62 then 0x6608187 else 0) else (if k==63 then 0x6840e0e else 0)) else (if k<65 then (if k==64 then 0x659a84 else 0) else (if k<66 then (if k==65 then 0x4a38202 else 0) else (if k==66 then 0x1c08090 else 0))))) else (if k<72 then (if k<69 then (if k<68 then (if k==67 then 0x1810812 else 0) else (if k==68 then 0x6e0cb36 else 0)) else (if k<70 then (if k==69 then 0x61c484 else 0) else (if k<71 then (if k==70 then 0x4238202 else 0) else (if k==71 then 0x7030210 else 0)))) else (if k<74 then (if k<73 then (if k==72 then 0x804187 else 0) else (if k==73 then 0x72a4f0c else 0)) else (if k<75 then (if k==74 then 0x61c604 else 0) else (if k<76 then (if k==75 then 0x7438202 else 0) else (if k==76 then 0x36ec610 else 0)))))))) else (if k<116 then (if k<96 then (if k<86 then (if k<81 then (if k<79 then (if k<78 then (if k==77 then 0x404196 else 0) else (if k==78 then 0x4c304 else 0)) else (if k<80 then (if k==79 then 0x2048702 else 0) else (if k==80 then 0x386c601 else 0))) else (if k<83 then (if k<82 then (if k==81 then 0x1c10110 else 0) else (if k==82 then 0xa0883c else 0)) else (if k<84 then (if k==83 then 0x44090e else 0) else (if k<85 then (if k==84 then 0x7a90704 else 0) else (if k==85 then 0x4618202 else 0))))) else (if k<91 then (if k<88 then (if k<87 then (if k==86 then 0x1c10110 else 0) else (if k==87 then 0x8a883e else 0)) else (if k<89 then (if k==88 then 0x30fd62b else 0) else (if k<90 then (if k==89 then 0x20b870c else 0) else (if k==90 then 0x1e58302 else 0)))) else (if k<93 then (if k<92 then (if k==91 then 0x1861c90 else 0) else (if k==92 then 0x404187 else 0)) else (if k<94 then (if k==93 then 0x24c318 else 0) else (if k<95 then (if k==94 then 0x61c60b else 0) else (if k==95 then 0x2c6c604 else 0)))))) else (if k<106 then (if k<101 then (if k<98 then (if k<97 then (if k==96 then 0xa04010 else 0) else (if k==97 then 0x18620c0 else 0)) else (if k<99 then (if k==98 then 0x440b0e else 0) else (if k<100 then (if k==99 then 0x8438298 else 0) else (if k==100 then 0x3008083 else 0)))) else (if k<103 then (if k<102 then (if k==101 then 0x241006 else 0) else (if k==102 then 0x5c74604 else 0)) else (if k<104 then (if k==103 then 0x3008090 else 0) else (if k<105 then (if k==104 then 0x242186 else 0) else (if k==105 then 0x4910202 else 0))))) else (if k<111 then (if k<108 then (if k<107 then (if k==106 then 0x1914c10 else 0) else (if k==107 then 0x20c38e else 0)) else (if k<109 then (if k==108 then 0x3874c02 else 0) else (if k<110 then (if k==109 then 0x3008090 else 0) else (if k==110 then 0x24170e else 0)))) else (if k<113 then (if k<112 then (if k==111 then 0xe30c1f else 0) else (if k==112 then 0x3054083 else 0)) else (if k<114 then (if k==113 then 0x80c38c else 0) else (if k<115 then (if k==114 then 0x2c7630c else 0) else (if k==115 then 0x3a30203 else 0))))))) else (if k<135 then (if k<125 then (if k<120 then (if k<118 then (if k<117 then (if k==116 then 0x20e396 else 0) else (if k==117 then 0x5c88618 else 0)) else (if k<119 then (if k==118 then 0x808083 else 0) else (if k==119 then 0x304101d else 0))) else (if k<122 then (if k<121 then (if k==120 then 0xe39d8c else 0) else (if k==121 then 0xa10083 else 0)) else (if k<123 then (if k==122 then 0x30b15c8 else 0) else (if k<124 then (if k==123 then 0x2c1850c else 0) else (if k==124 then 0x1914203 else 0))))) else (if k<130 then (if k<127 then (if k<126 then (if k==125 then 0xc3b5 else 0) else (if k==126 then 0xf24604 else 0)) else (if k<128 then (if k==127 then 0x808003 else 0) else (if k<129 then (if k==128 then 0x440b28 else 0) else (if k==129 then 0x2c6d985 else 0)))) else (if k<132 then (if k<131 then (if k==130 then 0x1430203 else 0) else (if k==131 then 0x680cb1d else 0)) else (if k<133 then (if k==132 then 0xed4704 else 0) else (if k<134 then (if k==133 then 0x808083 else 0) else (if k==134 then 0x240e22 else 0)))))) else (if k<145 then (if k<140 then (if k<137 then (if k<136 then (if k==135 then 0x2070302 else 0) else (if k==136 then 0x18625ca else 0)) else (if k<138 then (if k==137 then 0x20c386 else 0) else (if k<139 then (if k==138 then 0xe3024c else 0) else (if k==139 then 0x3008083 else 0)))) else (if k<142 then (if k<141 then (if k==140 then 0x440b22 else 0) else (if k==141 then 0x48a0704 else 0)) else (if k<143 then (if k==142 then 0x6608010 else 0) else (if k<144 then (if k==143 then 0x964170e else 0) else (if k==144 then 0xe74604 else 0))))) else (if k<150 then (if k<147 then (if k<146 then (if k==145 then 0x6610103 else 0) else (if k==146 then 0x44120e else 0)) else (if k<148 then (if k==147 then 0x2c94304 else 0) else (if k<149 then (if k==148 then 0x1c30210 else 0) else (if k==149 then 0x40c3b6 else 0)))) else (if k<152 then (if k<151 then (if k==150 then 0x9a58e84 else 0) else (if k==151 then 0x8a10110 else 0)) else (if k<153 then (if k==152 then 0x4120e else 0) else (if k<154 then (if k==153 then 0x386c101 else 0) else (if k==154 then 0x1860090 else 0))))))))) else (if k<232 then (if k<193 then (if k<174 then (if k<164 then (if k<159 then (if k<157 then (if k<156 then (if k==155 then 0x24039b else 0) else (if k==156 then 0xe30584 else 0)) else (if k<158 then (if k==157 then 0x9c60103 else 0) else (if k==158 then 0x544038e else 0))) else (if k<161 then (if k<160 then (if k==159 then 0x2c18202 else 0) else (if k==160 then 0x9e10103 else 0)) else (if k<162 then (if k==161 then 0x24038e else 0) else (if k<163 then (if k==162 then 0x3c3021f else 0) else (if k==163 then 0x6608003 else 0))))) else (if k<169 then (if k<166 then (if k<165 then (if k==164 then 0x5440b22 else 0) else (if k==165 then 0x5612801 else 0)) else (if k<167 then (if k==166 then 0x1c1012c else 0) else (if k<168 then (if k==167 then 0x440e24 else 0) else (if k==168 then 0x2c19998 else 0)))) else (if k<171 then (if k<170 then (if k==169 then 0x1810090 else 0) else (if k==170 then 0x544120e else 0)) else (if k<172 then (if k==171 then 0x4038202 else 0) else (if k<173 then (if k==172 then 0x9c60083 else 0) else (if k==173 then 0xa0b1585 else 0)))))) else (if k<183 then (if k<178 then (if k<176 then (if k<175 then (if k==174 then 0xe38202 else 0) else (if k==175 then 0x9e100bd else 0)) else (if k<177 then (if k==176 then 0x2b1585 else 0) else (if k==177 then 0xe6e88c else 0))) else (if k<180 then (if k<179 then (if k==178 then 0x6610103 else 0) else (if k==179 then 0x240b1d else 0)) else (if k<181 then (if k==180 then 0xa418618 else 0) else (if k<182 then (if k==181 then 0x1860083 else 0) else (if k==182 then 0x20d006 else 0))))) else (if k<188 then (if k<185 then (if k<184 then (if k==183 then 0x8618618 else 0) else (if k==184 then 0x1860083 else 0)) else (if k<186 then (if k==185 then 0x40ce1d else 0) else (if k<187 then (if k==186 then 0x2c76284 else 0) else (if k==187 then 0xa08090 else 0)))) else (if k<190 then (if k<189 then (if k==188 then 0x5440e1b else 0) else (if k==189 then 0x5618201 else 0)) else (if k<191 then (if k==190 then 0x1810083 else 0) else (if k<192 then (if k==191 then 0x240e06 else 0) else (if k==192 then 0x4074604 else 0))))))) else (if k<212 then (if k<202 then (if k<197 then (if k<195 then (if k<194 then (if k==193 then 0x1860083 else 0) else (if k==194 then 0x440b06 else 0)) else (if k<196 then (if k==195 then 0x483a984 else 0) else (if k==196 then 0x1810090 else 0))) else (if k<199 then (if k<198 then (if k==197 then 0xd735 else 0) else (if k==198 then 0x2ca0604 else 0)) else (if k<200 then (if k==199 then 0x1c60103 else 0) else (if k<201 then (if k==200 then 0x40082e else 0) else (if k==201 then 0x20b8718 else 0))))) else (if k<207 then (if k<204 then (if k<203 then (if k==202 then 0x1c14202 else 0) else (if k==203 then 0x4041c3 else 0)) else (if k<205 then (if k==204 then 0x20f8318 else 0) else (if k<206 then (if k==205 then 0x4410101 else 0) else (if k==206 then 0x808819 else 0)))) else (if k<209 then (if k<208 then (if k==207 then 0x2090718 else 0) else (if k==208 then 0x1c10101 else 0)) else (if k<210 then (if k==209 then 0x20081c else 0) else (if k<211 then (if k==210 then 0x5950284 else 0) else (if k==211 then 0x3688601 else 0)))))) else (if k<222 then (if k<217 then (if k<214 then (if k<213 then (if k==212 then 0x8081ae else 0) else (if k==213 then 0x6e8705 else 0)) else (if k<215 then (if k==214 then 0x3a30201 else 0) else (if k<216 then (if k==215 then 0x40419e else 0) else (if k==216 then 0x20b8d98 else 0)))) else (if k<219 then (if k<218 then (if k==217 then 0xc14255 else 0) else (if k==218 then 0x5401ab else 0)) else (if k<220 then (if k==219 then 0x2059a84 else 0) else (if k<221 then (if k==220 then 0x2c88c02 else 0) else (if k==221 then 0x3008010 else 0))))) else (if k<227 then (if k<224 then (if k<223 then (if k==222 then 0x840b22 else 0) else (if k==223 then 0x2d58e8c else 0)) else (if k<225 then (if k==224 then 0xa610103 else 0) else (if k<226 then (if k==225 then 0xa040b1d else 0) else (if k==226 then 0xe38234 else 0)))) else (if k<229 then (if k<228 then (if k==227 then 0x3a30203 else 0) else (if k==228 then 0xe696 else 0)) else (if k<230 then (if k==229 then 0xae18604 else 0) else (if k<231 then (if k==230 then 0x87c083 else 0) else (if k==231 then 0x40d20c else 0)))))))) else (if k<271 then (if k<251 then (if k<241 then (if k<236 then (if k<234 then (if k<233 then (if k==232 then 0x5c38298 else 0) else (if k==233 then 0x3010110 else 0)) else (if k<235 then (if k==234 then 0x3040b1d else 0) else (if k==235 then 0xe3864e else 0))) else (if k<238 then (if k<237 then (if k==236 then 0xc10103 else 0) else (if k==237 then 0x441199 else 0)) else (if k<239 then (if k==238 then 0x4864704 else 0) else (if k<240 then (if k==239 then 0x193c210 else 0) else (if k==240 then 0x20c38e else 0))))) else (if k<246 then (if k<243 then (if k<242 then (if k==241 then 0xea0c02 else 0) else (if k==242 then 0x87c090 else 0)) else (if k<244 then (if k==243 then 0x2a438c else 0) else (if k<245 then (if k==244 then 0xe3021f else 0) else (if k==245 then 0x6630c10 else 0)))) else (if k<248 then (if k<247 then (if k==246 then 0x40cb06 else 0) else (if k==247 then 0x2058318 else 0)) else (if k<249 then (if k==248 then 0x1c10126 else 0) else (if k<250 then (if k==249 then 0x42c24 else 0) else (if k==250 then 0x56100aa else 0)))))) else (if k<261 then (if k<256 then (if k<253 then (if k<252 then (if k==251 then 0x30080ac else 0) else (if k==252 then 0x3040e22 else 0)) else (if k<254 then (if k==253 then 0x2c18645 else 0) else (if k<255 then (if k==254 then 0x540083 else 0) else (if k==255 then 0x441722 else 0)))) else (if k<258 then (if k<257 then (if k==256 then 0x2c88298 else 0) else (if k==257 then 0x809510 else 0)) else (if k<259 then (if k==258 then 0x80d20e else 0) else (if k<260 then (if k==259 then 0x209070c else 0) else (if k==260 then 0x1c30200 else 0))))) else (if k<266 then (if k<263 then (if k<262 then (if k==261 then 0x400824 else 0) else (if k==262 then 0x7a1c704 else 0)) else (if k<264 then (if k==263 then 0x1c10159 else 0) else (if k<265 then (if k==264 then 0x568807 else 0) else (if k==265 then 0x201c704 else 0)))) else (if k<268 then (if k<267 then (if k==266 then 0x1c14202 else 0) else (if k==267 then 0x8081bc else 0)) else (if k<269 then (if k==268 then 0x2135006 else 0) else (if k<270 then (if k==269 then 0xa10a81 else 0) else (if k==270 then 0x1810187 else 0))))))) else (if k<290 then (if k<280 then (if k<275 then (if k<273 then (if k<272 then (if k==271 then 0x658ebb else 0) else (if k==272 then 0xc30c01 else 0)) else (if k<274 then (if k==273 then 0x406d87 else 0) else (if k==274 then 0x2064704 else 0))) else (if k<277 then (if k<276 then (if k==275 then 0x1c12e02 else 0) else (if k==276 then 0x364807 else 0)) else (if k<278 then (if k==277 then 0x58ac284 else 0) else (if k<279 then (if k==278 then 0xa100da else 0) else (if k==279 then 0x40162b else 0))))) else (if k<285 then (if k<282 then (if k<281 then (if k==280 then 0x2058d84 else 0) else (if k==281 then 0x1d38202 else 0)) else (if k<283 then (if k==282 then 0x804824 else 0) else (if k<284 then (if k==283 then 0x521ce8c else 0) else (if k==284 then 0x3838202 else 0)))) else (if k<287 then (if k<286 then (if k==285 then 0x808010 else 0) else (if k==286 then 0x840e0e else 0)) else (if k<288 then (if k==287 then 0xe38618 else 0) else (if k<289 then (if k==288 then 0x1c10110 else 0) else (if k==289 then 0x441024 else 0)))))) else (if k<300 then (if k<295 then (if k<292 then (if k<291 then (if k==290 then 0x2058718 else 0) else (if k==291 then 0x1c60100 else 0)) else (if k<293 then (if k==292 then 0x940816 else 0) else (if k<294 then (if k==293 then 0x659a8c else 0) else (if k==294 then 0x6a10100 else 0)))) else (if k<297 then (if k<296 then (if k==295 then 0x404816 else 0) else (if k==296 then 0x2070d84 else 0)) else (if k<298 then (if k==297 then 0x1c11a00 else 0) else (if k<299 then (if k==298 then 0x404187 else 0) else (if k==299 then 0x2058d98 else 0))))) else (if k<305 then (if k<302 then (if k<301 then (if k==300 then 0x3614202 else 0) else (if k==301 then 0x804816 else 0)) else (if k<303 then (if k==302 then 0x208030c else 0) else (if k<304 then (if k==303 then 0x5c38202 else 0) else (if k==304 then 0x300481c else 0)))) else (if k<307 then (if k<306 then (if k==305 then 0x61d40c else 0) else (if k==306 then 0x3a60101 else 0)) else (if k<308 then (if k==307 then 0x808824 else 0) else (if k<309 then (if k==308 then 0x2091a8e else 0) else (if k==309 then 0x1c60101 else 0)))))))))) else (if k<465 then (if k<387 then (if k<348 then (if k<329 then (if k<319 then (if k<314 then (if k<312 then (if k<311 then (if k==310 then 0x80881c else 0) else (if k==311 then 0x2070705 else 0)) else (if k<313 then (if k==312 then 0xba14201 else 0) else (if k==313 then 0x8081ab else 0))) else (if k<316 then (if k<315 then (if k==314 then 0x2080b1d else 0) else (if k==315 then 0x1c14c02 else 0)) else (if k<317 then (if k==316 then 0x404816 else 0) else (if k<318 then (if k==317 then 0x2048c86 else 0) else (if k==318 then 0xd44601 else 0))))) else (if k<324 then (if k<321 then (if k<320 then (if k==319 then 0x80819c else 0) else (if k==320 then 0x217920e else 0)) else (if k<322 then (if k==321 then 0x1c10100 else 0) else (if k<323 then (if k==322 then 0x98485f else 0) else (if k==323 then 0x61c30c else 0)))) else (if k<326 then (if k<325 then (if k==324 then 0x1c30259 else 0) else (if k==325 then 0x968187 else 0)) else (if k<327 then (if k==326 then 0x61c70c else 0) else (if k<328 then (if k==327 then 0x1c30262 else 0) else (if k==328 then 0x808187 else 0)))))) else (if k<338 then (if k<333 then (if k<331 then (if k<330 then (if k==329 then 0x2059a85 else 0) else (if k==330 then 0x36cc101 else 0)) else (if k<332 then (if k==331 then 0xa004807 else 0) else (if k==332 then 0x7aac304 else 0))) else (if k<335 then (if k<334 then (if k==333 then 0x1c60202 else 0) else (if k==334 then 0x680482e else 0)) else (if k<336 then (if k==335 then 0x61da84 else 0) else (if k<337 then (if k==336 then 0x3238202 else 0) else (if k==337 then 0x808010 else 0))))) else (if k<343 then (if k<340 then (if k<339 then (if k==338 then 0x240c8e else 0) else (if k==339 then 0x48a0202 else 0)) else (if k<341 then (if k==340 then 0xc10110 else 0) else (if k<342 then (if k==341 then 0x898820 else 0) else (if k==342 then 0x4018645 else 0)))) else (if k<345 then (if k<344 then (if k==343 then 0x1810083 else 0) else (if k==344 then 0x40c3b6 else 0)) else (if k<346 then (if k==345 then 0x2c88c04 else 0) else (if k<347 then (if k==346 then 0xc10110 else 0) else (if k==347 then 0x841223 else 0))))))) else (if k<367 then (if k<357 then (if k<352 then (if k<350 then (if k<349 then (if k==348 then 0x659a8c else 0) else (if k==349 then 0x6a30200 else 0)) else (if k<351 then (if k==350 then 0x9600196 else 0) else (if k==351 then 0x58ac284 else 0))) else (if k<354 then (if k<353 then (if k==352 then 0xa60a81 else 0) else (if k==353 then 0x808187 else 0)) else (if k<355 then (if k==354 then 0x2064705 else 0) else (if k<356 then (if k==355 then 0x44cc101 else 0) else (if k==356 then 0x4a8824 else 0))))) else (if k<362 then (if k<359 then (if k<358 then (if k==357 then 0x6b8704 else 0) else (if k==358 then 0x1c30200 else 0)) else (if k<360 then (if k==359 then 0x300482e else 0) else (if k<361 then (if k==360 then 0x201ce8c else 0) else (if k==361 then 0x6a38604 else 0)))) else (if k<364 then (if k<363 then (if k==362 then 0x800807 else 0) else (if k==363 then 0x77c70c else 0)) else (if k<365 then (if k==364 then 0xcbc101 else 0) else (if k<366 then (if k==365 then 0x404807 else 0) else (if k==366 then 0x20b8eb3 else 0)))))) else (if k<377 then (if k<372 then (if k<369 then (if k<368 then (if k==367 then 0xc10101 else 0) else (if k==368 then 0xa10823 else 0)) else (if k<370 then (if k==369 then 0x659a8c else 0) else (if k<371 then (if k==370 then 0x36cc601 else 0) else (if k==371 then 0x540187 else 0)))) else (if k<374 then (if k<373 then (if k==372 then 0x2090704 else 0) else (if k==373 then 0x3660101 else 0)) else (if k<375 then (if k==374 then 0x40481c else 0) else (if k<376 then (if k==375 then 0x2071222 else 0) else (if k==376 then 0x9214200 else 0))))) else (if k<382 then (if k<379 then (if k<378 then (if k==377 then 0x2001ab else 0) else (if k==378 then 0x7aac304 else 0)) else (if k<380 then (if k==379 then 0x36ec601 else 0) else (if k<381 then (if k==380 then 0x800187 else 0) else (if k==381 then 0x58af185 else 0)))) else (if k<384 then (if k<383 then (if k==382 then 0x1c60202 else 0) else (if k==383 then 0x540816 else 0)) else (if k<385 then (if k==384 then 0x2058e84 else 0) else (if k<386 then (if k==385 then 0x5614250 else 0) else (if k==386 then 0x3185fac else 0)))))))) else (if k<426 then (if k<406 then (if k<396 then (if k<391 then (if k<389 then (if k<388 then (if k==387 then 0x61c30c else 0) else (if k==388 then 0x6a10101 else 0)) else (if k<390 then (if k==389 then 0x2a8820 else 0) else (if k==390 then 0x6ad104 else 0))) else (if k<393 then (if k<392 then (if k==391 then 0x4460101 else 0) else (if k==392 then 0x400824 else 0)) else (if k<394 then (if k==393 then 0x2190304 else 0) else (if k<395 then (if k==394 then 0x2c88202 else 0) else (if k==395 then 0x404820 else 0))))) else (if k<401 then (if k<398 then (if k<397 then (if k==396 then 0x20b8e98 else 0) else (if k==397 then 0x4818101 else 0)) else (if k<399 then (if k==398 then 0x4a8812 else 0) else (if k<400 then (if k==399 then 0x7eb0384 else 0) else (if k==400 then 0xc10100 else 0)))) else (if k<403 then (if k<402 then (if k==401 then 0x580823 else 0) else (if k==402 then 0x2090704 else 0)) else (if k<404 then (if k==403 then 0x1c30200 else 0) else (if k<405 then (if k==404 then 0x940816 else 0) else (if k==405 then 0x58ae285 else 0)))))) else (if k<416 then (if k<411 then (if k<408 then (if k<407 then (if k==406 then 0x1c30250 else 0) else (if k==407 then 0x404807 else 0)) else (if k<409 then (if k==408 then 0x670d85 else 0) else (if k<410 then (if k==409 then 0xc10101 else 0) else (if k==410 then 0x200825 else 0)))) else (if k<413 then (if k<412 then (if k==411 then 0x20b8d82 else 0) else (if k==412 then 0x3610101 else 0)) else (if k<414 then (if k==413 then 0x200824 else 0) else (if k<415 then (if k==414 then 0x8394284 else 0) else (if k==415 then 0x12d4604 else 0))))) else (if k<421 then (if k<418 then (if k<417 then (if k==416 then 0x404187 else 0) else (if k==417 then 0x7a1c318 else 0)) else (if k<419 then (if k==418 then 0xc10101 else 0) else (if k<420 then (if k==419 then 0x804821 else 0) else (if k==420 then 0x2090e8c else 0)))) else (if k<423 then (if k<422 then (if k==421 then 0x5614080 else 0) else (if k==422 then 0x405640 else 0)) else (if k<424 then (if k==423 then 0x2090718 else 0) else (if k<425 then (if k==424 then 0xc14202 else 0) else (if k==425 then 0x404823 else 0))))))) else (if k<445 then (if k<435 then (if k<430 then (if k<428 then (if k<427 then (if k==426 then 0x20b8d85 else 0) else (if k==427 then 0x3888101 else 0)) else (if k<429 then (if k==428 then 0x404010 else 0) else (if k==429 then 0x240e22 else 0))) else (if k<432 then (if k<431 then (if k==430 then 0xe88618 else 0) else (if k==431 then 0x3010110 else 0)) else (if k<433 then (if k==432 then 0x240b1b else 0) else (if k<434 then (if k==433 then 0xf98604 else 0) else (if k==434 then 0x3008083 else 0))))) else (if k<440 then (if k<437 then (if k<436 then (if k==435 then 0x2403c4 else 0) else (if k==436 then 0x3874202 else 0)) else (if k<438 then (if k==437 then 0x3010110 else 0) else (if k<439 then (if k==438 then 0x240e0e else 0) else (if k==439 then 0xe30267 else 0)))) else (if k<442 then (if k<441 then (if k==440 then 0x80a803 else 0) else (if k==441 then 0x24170e else 0)) else (if k<443 then (if k==442 then 0x2c74c02 else 0) else (if k<444 then (if k==443 then 0x1604010 else 0) else (if k==444 then 0x20c38c else 0)))))) else (if k<455 then (if k<450 then (if k<447 then (if k<446 then (if k==445 then 0xe74234 else 0) else (if k==446 then 0xa08083 else 0)) else (if k<448 then (if k==447 then 0x240e22 else 0) else (if k<449 then (if k==448 then 0xf74604 else 0) else (if k==449 then 0x80a803 else 0)))) else (if k<452 then (if k<451 then (if k==450 then 0x240b22 else 0) else (if k==451 then 0xbe18c02 else 0)) else (if k<453 then (if k==452 then 0xa2c090 else 0) else (if k<454 then (if k==453 then 0x20c38c else 0) else (if k==454 then 0x56cc298 else 0))))) else (if k<460 then (if k<457 then (if k<456 then (if k==455 then 0x80402c else 0) else (if k==456 then 0x4b342b else 0)) else (if k<458 then (if k==457 then 0xae74284 else 0) else (if k<459 then (if k==458 then 0x405503 else 0) else (if k==459 then 0xd722 else 0)))) else (if k<462 then (if k<461 then (if k==460 then 0x5c88601 else 0) else (if k==461 then 0x1860090 else 0)) else (if k<463 then (if k==462 then 0x61c346 else 0) else (if k<464 then (if k==463 then 0xa60101 else 0) else (if k==464 then 0x540ce0e else 0))))))))) else (if k<542 then (if k<503 then (if k<484 then (if k<474 then (if k<469 then (if k<467 then (if k<466 then (if k==465 then 0xc12801 else 0) else (if k==466 then 0x8081ab else 0)) else (if k<468 then (if k==467 then 0x2058318 else 0) else (if k==468 then 0x3010100 else 0))) else (if k<471 then (if k<470 then (if k==469 then 0x440b06 else 0) else (if k==470 then 0x2c74284 else 0)) else (if k<472 then (if k==471 then 0x8081a0 else 0) else (if k<473 then (if k==472 then 0x2c6ce85 else 0) else (if k==473 then 0x9c60083 else 0))))) else (if k<479 then (if k<476 then (if k<475 then (if k==474 then 0x6ac305 else 0) else (if k==475 then 0xa10100 else 0)) else (if k<477 then (if k==476 then 0xa04170e else 0) else (if k<478 then (if k==477 then 0x1c14202 else 0) else (if k==478 then 0x8041a0 else 0)))) else (if k<481 then (if k<480 then (if k==479 then 0xe7630c else 0) else (if k==480 then 0xa10103 else 0)) else (if k<482 then (if k==481 then 0x77920e else 0) else (if k<483 then (if k==482 then 0xb3c201 else 0) else (if k==483 then 0xd586 else 0)))))) else (if k<493 then (if k<488 then (if k<486 then (if k<485 then (if k==484 then 0x1c32704 else 0) else (if k==485 then 0x404187 else 0)) else (if k<487 then (if k==486 then 0xe74298 else 0) else (if k==487 then 0xa10110 else 0))) else (if k<490 then (if k<489 then (if k==488 then 0x201da8e else 0) else (if k==489 then 0xa10100 else 0)) else (if k<491 then (if k==490 then 0x20ef8e else 0) else (if k<492 then (if k==491 then 0xc28618 else 0) else (if k==492 then 0x200187 else 0))))) else (if k<498 then (if k<495 then (if k<494 then (if k==493 then 0xea0202 else 0) else (if k==494 then 0xa08090 else 0)) else (if k<496 then (if k==495 then 0x61cdb3 else 0) else (if k<497 then (if k==496 then 0x6630200 else 0) else (if k==497 then 0xcb06 else 0)))) else (if k<500 then (if k<499 then (if k==498 then 0x2c18202 else 0) else (if k==499 then 0x201310 else 0)) else (if k<501 then (if k==500 then 0x5ccc282 else 0) else (if k<502 then (if k==501 then 0x18100ac else 0) else (if k==502 then 0x61ce8a else 0))))))) else (if k<522 then (if k<512 then (if k<507 then (if k<505 then (if k<504 then (if k==503 then 0xc10150 else 0) else (if k==504 then 0x498807 else 0)) else (if k<506 then (if k==505 then 0x1c14c04 else 0) else (if k==506 then 0x8001ae else 0))) else (if k<509 then (if k<508 then (if k==507 then 0x2c18645 else 0) else (if k==508 then 0x808083 else 0)) else (if k<510 then (if k==509 then 0x2070318 else 0) else (if k<511 then (if k==510 then 0xa10080 else 0) else (if k==511 then 0xa1a562b else 0))))) else (if k<517 then (if k<514 then (if k<513 then (if k==512 then 0xc32284 else 0) else (if k==513 then 0x808187 else 0)) else (if k<515 then (if k==514 then 0x2cd4e85 else 0) else (if k<516 then (if k==515 then 0x540083 else 0) else (if k==516 then 0x20b8304 else 0)))) else (if k<519 then (if k<518 then (if k==517 then 0xa10100 else 0) else (if k==518 then 0x40b22 else 0)) else (if k<520 then (if k==519 then 0xcec604 else 0) else (if k<521 then (if k==520 then 0x808196 else 0) else (if k==521 then 0x2c18298 else 0)))))) else (if k<532 then (if k<527 then (if k<524 then (if k<523 then (if k==522 then 0x808090 else 0) else (if k==523 then 0x691405 else 0)) else (if k<525 then (if k==524 then 0x3a14202 else 0) else (if k<526 then (if k==525 then 0xcb6a else 0) else (if k==526 then 0x5c38604 else 0)))) else (if k<529 then (if k<528 then (if k==527 then 0x1860083 else 0) else (if k==528 then 0xc39d else 0)) else (if k<530 then (if k==529 then 0x3a30c01 else 0) else (if k<531 then (if k==530 then 0x1810187 else 0) else (if k==531 then 0x61da8e else 0))))) else (if k<537 then (if k<534 then (if k<533 then (if k==532 then 0x1c30200 else 0) else (if k==533 then 0x540c3b5 else 0)) else (if k<535 then (if k==534 then 0xc10101 else 0) else (if k<536 then (if k==535 then 0x5400187 else 0) else (if k==536 then 0x2c18202 else 0)))) else (if k<539 then (if k<538 then (if k==537 then 0x1810003 else 0) else (if k==538 then 0x40b06 else 0)) else (if k<540 then (if k==539 then 0x5614201 else 0) else (if k<541 then (if k==540 then 0x20166b else 0) else (if k==541 then 0xe89982 else 0)))))))) else (if k<581 then (if k<561 then (if k<551 then (if k<546 then (if k<544 then (if k<543 then (if k==542 then 0x3008090 else 0) else (if k==543 then 0x201c333 else 0)) else (if k<545 then (if k==544 then 0x194c200 else 0) else (if k==545 then 0xcb06 else 0))) else (if k<548 then (if k<547 then (if k==546 then 0x2c38202 else 0) else (if k==547 then 0x3008090 else 0)) else (if k<549 then (if k==548 then 0x201c345 else 0) else (if k<550 then (if k==549 then 0x6610101 else 0) else (if k==550 then 0xa04039d else 0))))) else (if k<556 then (if k<553 then (if k<552 then (if k==551 then 0xe38202 else 0) else (if k==552 then 0x540010 else 0)) else (if k<554 then (if k==553 then 0x201c704 else 0) else (if k<555 then (if k==554 then 0x4430200 else 0) else (if k==555 then 0x3010196 else 0)))) else (if k<558 then (if k<557 then (if k==556 then 0x65830c else 0) else (if k==557 then 0x1860200 else 0)) else (if k<559 then (if k==558 then 0x20cb06 else 0) else (if k<560 then (if k==559 then 0x5c14c02 else 0) else (if k==560 then 0x40402c else 0)))))) else (if k<571 then (if k<566 then (if k<563 then (if k<562 then (if k==561 then 0x58b8298 else 0) else (if k==562 then 0x8a10101 else 0)) else (if k<564 then (if k==563 then 0x24039d else 0) else (if k<565 then (if k==564 then 0x4414c04 else 0) else (if k==565 then 0x5641ab else 0)))) else (if k<568 then (if k<567 then (if k==566 then 0x2c18284 else 0) else (if k==567 then 0x80b603 else 0)) else (if k<569 then (if k==568 then 0x658305 else 0) else (if k<570 then (if k==569 then 0x6614101 else 0) else (if k==570 then 0xd222 else 0))))) else (if k<576 then (if k<573 then (if k<572 then (if k==571 then 0xc100aa else 0) else (if k==572 then 0x30041ab else 0)) else (if k<574 then (if k==573 then 0xe74605 else 0) else (if k<575 then (if k==574 then 0x1814203 else 0) else (if k==575 then 0x61da8e else 0)))) else (if k<578 then (if k<577 then (if k==576 then 0xa12801 else 0) else (if k==577 then 0x20162b else 0)) else (if k<579 then (if k==578 then 0x5614250 else 0) else (if k<580 then (if k==579 then 0x80402c else 0) else (if k==580 then 0x61d40c else 0))))))) else (if k<600 then (if k<590 then (if k<585 then (if k<583 then (if k<582 then (if k==581 then 0x1c14202 else 0) else (if k==582 then 0x4001a0 else 0)) else (if k<584 then (if k==583 then 0x4038284 else 0) else (if k==584 then 0x80a803 else 0))) else (if k<587 then (if k<586 then (if k==585 then 0x690705 else 0) else (if k==586 then 0xa60101 else 0)) else (if k<588 then (if k==587 then 0x20c3b6 else 0) else (if k<589 then (if k==588 then 0x4874202 else 0) else (if k==589 then 0x404010 else 0))))) else (if k<595 then (if k<592 then (if k<591 then (if k==590 then 0x2090e84 else 0) else (if k==591 then 0xa60101 else 0)) else (if k<593 then (if k==592 then 0x20c3b5 else 0) else (if k<594 then (if k==593 then 0x3614c02 else 0) else (if k==594 then 0x80419c else 0)))) else (if k<597 then (if k<596 then (if k==595 then 0x3818618 else 0) else (if k==596 then 0xa08083 else 0)) else (if k<598 then (if k==597 then 0x671222 else 0) else (if k<599 then (if k==598 then 0xa10100 else 0) else (if k==599 then 0xa040b0e else 0)))))) else (if k<610 then (if k<605 then (if k<602 then (if k<601 then (if k==600 then 0x1c14202 else 0) else (if k==601 then 0xa004807 else 0)) else (if k<603 then (if k==602 then 0x5c18604 else 0) else (if k<604 then (if k==603 then 0x808003 else 0) else (if k==604 then 0xda40b06 else 0)))) else (if k<607 then (if k<606 then (if k==605 then 0xa100d9 else 0) else (if k==606 then 0xd80d586 else 0)) else (if k<608 then (if k==607 then 0xc14201 else 0) else (if k<609 then (if k==608 then 0x30101ab else 0) else (if k==609 then 0x2c18605 else 0))))) else (if k<615 then (if k<612 then (if k<611 then (if k==610 then 0x3008083 else 0) else (if k==611 then 0x201c353 else 0)) else (if k<613 then (if k==612 then 0x80a801 else 0) else (if k<614 then (if k==613 then 0x2403b5 else 0) else (if k==614 then 0xe88c02 else 0)))) else (if k<617 then (if k<616 then (if k==615 then 0x404010 else 0) else (if k==616 then 0x201d118 else 0)) else (if k<618 then (if k==617 then 0x3a30201 else 0) else (if k<619 then (if k==618 then 0x20c3d6 else 0) else (if k==619 then 0x3b4c202 else 0))))))))))) else (if k<930 then (if k<775 then (if k<697 then (if k<658 then (if k<639 then (if k<629 then (if k<624 then (if k<622 then (if k<621 then (if k==620 then 0x808807 else 0) else (if k==621 then 0x2c38298 else 0)) else (if k<623 then (if k==622 then 0x808083 else 0) else (if k==623 then 0x201ce98 else 0))) else (if k<626 then (if k<625 then (if k==624 then 0xa10101 else 0) else (if k==625 then 0x24121d else 0)) else (if k<627 then (if k==626 then 0x6a14202 else 0) else (if k<628 then (if k==627 then 0x2001a0 else 0) else (if k==628 then 0xe8998c else 0))))) else (if k<634 then (if k<631 then (if k<630 then (if k==629 then 0x3008083 else 0) else (if k==630 then 0x691105 else 0)) else (if k<632 then (if k==631 then 0xa60101 else 0) else (if k<633 then (if k==632 then 0x40e106 else 0) else (if k==633 then 0x2c88284 else 0)))) else (if k<636 then (if k<635 then (if k==634 then 0x8081a0 else 0) else (if k==635 then 0x2c6d105 else 0)) else (if k<637 then (if k==636 then 0x804003 else 0) else (if k<638 then (if k==637 then 0x6ae205 else 0) else (if k==638 then 0x6630201 else 0)))))) else (if k<648 then (if k<643 then (if k<641 then (if k<640 then (if k==639 then 0xa00c39d else 0) else (if k==640 then 0xe38604 else 0)) else (if k<642 then (if k==641 then 0x940003 else 0) else (if k==642 then 0x61c70c else 0))) else (if k<645 then (if k<644 then (if k==643 then 0x7630080 else 0) else (if k==644 then 0x20c3a2 else 0)) else (if k<646 then (if k==645 then 0x4414c02 else 0) else (if k<647 then (if k==646 then 0x800807 else 0) else (if k==647 then 0x2c1864e else 0))))) else (if k<653 then (if k<650 then (if k<649 then (if k==648 then 0x1860083 else 0) else (if k==649 then 0x61c33b else 0)) else (if k<651 then (if k==650 then 0x1914201 else 0) else (if k<652 then (if k==651 then 0xc00c39d else 0) else (if k==652 then 0x1c10100 else 0)))) else (if k<655 then (if k<654 then (if k==653 then 0x804807 else 0) else (if k==654 then 0xe75d8c else 0)) else (if k<656 then (if k==655 then 0x1860083 else 0) else (if k<657 then (if k==656 then 0xd206 else 0) else (if k==657 then 0xc30c01 else 0))))))) else (if k<677 then (if k<667 then (if k<662 then (if k<660 then (if k<659 then (if k==658 then 0x8001a4 else 0) else (if k==659 then 0x405830c else 0)) else (if k<661 then (if k==660 then 0x203003 else 0) else (if k==661 then 0x58ac284 else 0))) else (if k<664 then (if k<663 then (if k==662 then 0x4414201 else 0) else (if k==663 then 0xd59b else 0)) else (if k<665 then (if k==664 then 0x3610101 else 0) else (if k<666 then (if k==665 then 0x2a8807 else 0) else (if k==666 then 0xe18c02 else 0))))) else (if k<672 then (if k<669 then (if k<668 then (if k==667 then 0x1860083 else 0) else (if k==668 then 0x40386 else 0)) else (if k<670 then (if k==669 then 0xc30c01 else 0) else (if k<671 then (if k==670 then 0x580807 else 0) else (if k==671 then 0x4838284 else 0)))) else (if k<674 then (if k<673 then (if k==672 then 0xa12803 else 0) else (if k==673 then 0x61c70c else 0)) else (if k<675 then (if k==674 then 0x8080aa else 0) else (if k<676 then (if k==675 then 0x20c39d else 0) else (if k==676 then 0xe74604 else 0)))))) else (if k<687 then (if k<682 then (if k<679 then (if k<678 then (if k==677 then 0x804010 else 0) else (if k==678 then 0x201ce8c else 0)) else (if k<680 then (if k==679 then 0x1c60101 else 0) else (if k<681 then (if k==680 then 0x200807 else 0) else (if k==681 then 0xe38c02 else 0)))) else (if k<684 then (if k<683 then (if k==682 then 0xa08090 else 0) else (if k==683 then 0xd71b else 0)) else (if k<685 then (if k==684 then 0x3614101 else 0) else (if k<686 then (if k==685 then 0x4041ae else 0) else (if k==686 then 0xf74284 else 0))))) else (if k<692 then (if k<689 then (if k<688 then (if k==687 then 0x940083 else 0) else (if k==688 then 0x61da8c else 0)) else (if k<690 then (if k==689 then 0x4430c01 else 0) else (if k<691 then (if k==690 then 0x200187 else 0) else (if k==691 then 0xe88618 else 0)))) else (if k<694 then (if k<693 then (if k==692 then 0x808083 else 0) else (if k==693 then 0x690d85 else 0)) else (if k<695 then (if k==694 then 0x9c60101 else 0) else (if k<696 then (if k==695 then 0x240386 else 0) else (if k==696 then 0x3a32984 else 0)))))))) else (if k<736 then (if k<716 then (if k<706 then (if k<701 then (if k<699 then (if k<698 then (if k==697 then 0x404187 else 0) else (if k==698 then 0xe1a784 else 0)) else (if k<700 then (if k==699 then 0x404010 else 0) else (if k==700 then 0x201da84 else 0))) else (if k<703 then (if k<702 then (if k==701 then 0x1860201 else 0) else (if k==702 then 0x20c39d else 0)) else (if k<704 then (if k==703 then 0x4818202 else 0) else (if k<705 then (if k==704 then 0x40481c else 0) else (if k==705 then 0xe6c284 else 0))))) else (if k<711 then (if k<708 then (if k<707 then (if k==706 then 0x405510 else 0) else (if k==707 then 0x680304 else 0)) else (if k<709 then (if k==708 then 0xa60101 else 0) else (if k<710 then (if k==709 then 0x20d20e else 0) else (if k==710 then 0xc10150 else 0)))) else (if k<713 then (if k<712 then (if k==711 then 0x9601e87 else 0) else (if k==712 then 0x5618284 else 0)) else (if k<714 then (if k==713 then 0x808083 else 0) else (if k<715 then (if k==714 then 0x691a85 else 0) else (if k==715 then 0xa60101 else 0)))))) else (if k<726 then (if k<721 then (if k<718 then (if k<717 then (if k==716 then 0x24038e else 0) else (if k==717 then 0x4430298 else 0)) else (if k<719 then (if k==718 then 0x808187 else 0) else (if k<720 then (if k==719 then 0x2c6c298 else 0) else (if k==720 then 0x803003 else 0)))) else (if k<723 then (if k<722 then (if k==721 then 0x61c70c else 0) else (if k==722 then 0x4408080 else 0)) else (if k<724 then (if k==723 then 0x80882e else 0) else (if k<725 then (if k==724 then 0xfb9a85 else 0) else (if k==725 then 0x808083 else 0))))) else (if k<731 then (if k<728 then (if k<727 then (if k==726 then 0x201da85 else 0) else (if k==727 then 0xa10101 else 0)) else (if k<729 then (if k==728 then 0x20e186 else 0) else (if k<730 then (if k==729 then 0x8814c02 else 0) else (if k==730 then 0x404187 else 0)))) else (if k<733 then (if k<732 then (if k==731 then 0x2091104 else 0) else (if k==732 then 0x808080 else 0)) else (if k<734 then (if k==733 then 0xa041222 else 0) else (if k<735 then (if k==734 then 0x1c14202 else 0) else (if k==735 then 0x2001ae else 0))))))) else (if k<755 then (if k<745 then (if k<740 then (if k<738 then (if k<737 then (if k==736 then 0x5c74202 else 0) else (if k==737 then 0x1810090 else 0)) else (if k<739 then (if k==738 then 0xc39b else 0) else (if k==739 then 0x3630201 else 0))) else (if k<742 then (if k<741 then (if k==740 then 0x404187 else 0) else (if k==741 then 0x38b9105 else 0)) else (if k<743 then (if k==742 then 0x1860083 else 0) else (if k<744 then (if k==743 then 0xc38e else 0) else (if k==744 then 0x1c30c01 else 0))))) else (if k<750 then (if k<747 then (if k<746 then (if k==745 then 0x200187 else 0) else (if k==746 then 0x5c88282 else 0)) else (if k<748 then (if k==747 then 0x808090 else 0) else (if k<749 then (if k==748 then 0x201d118 else 0) else (if k==749 then 0xa10101 else 0)))) else (if k<752 then (if k<751 then (if k==750 then 0x241222 else 0) else (if k==751 then 0x3218202 else 0)) else (if k<753 then (if k==752 then 0x404824 else 0) else (if k<754 then (if k==753 then 0x201c318 else 0) else (if k==754 then 0xa6014a else 0)))))) else (if k<765 then (if k<760 then (if k<757 then (if k<756 then (if k==755 then 0x61c733 else 0) else (if k==756 then 0x6a30201 else 0)) else (if k<758 then (if k==757 then 0x200187 else 0) else (if k<759 then (if k==758 then 0xed4604 else 0) else (if k==759 then 0x808083 else 0)))) else (if k<762 then (if k<761 then (if k==760 then 0x20b8e85 else 0) else (if k==761 then 0x1938201 else 0)) else (if k<763 then (if k==762 then 0x40c39d else 0) else (if k<764 then (if k==763 then 0x1d14298 else 0) else (if k==764 then 0x804187 else 0))))) else (if k<770 then (if k<767 then (if k<766 then (if k==765 then 0xe6c605 else 0) else (if k==766 then 0x808083 else 0)) else (if k<768 then (if k==767 then 0x77ce85 else 0) else (if k<769 then (if k==768 then 0x1c30200 else 0) else (if k==769 then 0x20c389 else 0)))) else (if k<772 then (if k<771 then (if k==770 then 0x4818202 else 0) else (if k==771 then 0x404858 else 0)) else (if k<773 then (if k==772 then 0x5c88298 else 0) else (if k<774 then (if k==773 then 0x3008083 else 0) else (if k==774 then 0x4039b else 0))))))))) else (if k<852 then (if k<813 then (if k<794 then (if k<784 then (if k<779 then (if k<777 then (if k<776 then (if k==775 then 0x3660101 else 0) else (if k==776 then 0x808807 else 0)) else (if k<778 then (if k==777 then 0xed6285 else 0) else (if k==778 then 0x808003 else 0))) else (if k<781 then (if k<780 then (if k==779 then 0xde4038e else 0) else (if k==780 then 0xa10100 else 0)) else (if k<782 then (if k==781 then 0x20c3c9 else 0) else (if k<783 then (if k==782 then 0x4414250 else 0) else (if k==783 then 0x2001ab else 0))))) else (if k<789 then (if k<786 then (if k<785 then (if k==784 then 0xe18202 else 0) else (if k==785 then 0x406cbd else 0)) else (if k<787 then (if k==786 then 0x201c304 else 0) else (if k<788 then (if k==787 then 0x1814c01 else 0) else (if k==788 then 0x540c38e else 0)))) else (if k<791 then (if k<790 then (if k==789 then 0x6a38202 else 0) else (if k==790 then 0x52c187 else 0)) else (if k<792 then (if k==791 then 0xe18298 else 0) else (if k<793 then (if k==792 then 0x804003 else 0) else (if k==793 then 0xe0b1585 else 0)))))) else (if k<803 then (if k<798 then (if k<796 then (if k<795 then (if k==794 then 0x8c30200 else 0) else (if k==795 then 0x20c38e else 0)) else (if k<797 then (if k==796 then 0x4838202 else 0) else (if k==797 then 0x404010 else 0))) else (if k<800 then (if k<799 then (if k==798 then 0x2090704 else 0) else (if k==799 then 0x1814201 else 0)) else (if k<801 then (if k==800 then 0x20c3b5 else 0) else (if k<802 then (if k==801 then 0xc12e02 else 0) else (if k==802 then 0x404807 else 0))))) else (if k<808 then (if k<805 then (if k<804 then (if k==803 then 0x486c298 else 0) else (if k==804 then 0x80a583 else 0)) else (if k<806 then (if k==805 then 0x61ce85 else 0) else (if k<807 then (if k==806 then 0x9e60101 else 0) else (if k==807 then 0x40386 else 0)))) else (if k<810 then (if k<809 then (if k==808 then 0x5614201 else 0) else (if k==809 then 0x5420ac else 0)) else (if k<811 then (if k==810 then 0x581c284 else 0) else (if k<812 then (if k==811 then 0x80803f else 0) else (if k==812 then 0x201f70e else 0))))))) else (if k<832 then (if k<822 then (if k<817 then (if k<815 then (if k<814 then (if k==813 then 0x1c14202 else 0) else (if k==814 then 0x20c3b6 else 0)) else (if k<816 then (if k==815 then 0x6a74604 else 0) else (if k==816 then 0x2a8187 else 0))) else (if k<819 then (if k<818 then (if k==817 then 0xe88202 else 0) else (if k==818 then 0x804003 else 0)) else (if k<820 then (if k==819 then 0x201d10c else 0) else (if k<821 then (if k==820 then 0xa60101 else 0) else (if k==821 then 0x24039b else 0))))) else (if k<827 then (if k<824 then (if k<823 then (if k==822 then 0xc30c04 else 0) else (if k==823 then 0xa004807 else 0)) else (if k<825 then (if k==824 then 0xe18c02 else 0) else (if k<826 then (if k==825 then 0x404010 else 0) else (if k==826 then 0x201e204 else 0)))) else (if k<829 then (if k<828 then (if k==827 then 0x8a14250 else 0) else (if k==828 then 0xd586 else 0)) else (if k<830 then (if k==829 then 0xca14201 else 0) else (if k<831 then (if k==830 then 0x20162b else 0) else (if k==831 then 0x2c74202 else 0)))))) else (if k<842 then (if k<837 then (if k<834 then (if k<833 then (if k==832 then 0x808090 else 0) else (if k==833 then 0x201c718 else 0)) else (if k<835 then (if k==834 then 0xa10101 else 0) else (if k<836 then (if k==835 then 0x40d71b else 0) else (if k==836 then 0xdc38284 else 0)))) else (if k<839 then (if k<838 then (if k==837 then 0x4041a4 else 0) else (if k==838 then 0x4838284 else 0)) else (if k<840 then (if k==839 then 0x540090 else 0) else (if k<841 then (if k==840 then 0x201ce84 else 0) else (if k==841 then 0x1860201 else 0))))) else (if k<847 then (if k<844 then (if k<843 then (if k==842 then 0xc3a2 else 0) else (if k==843 then 0x5614201 else 0)) else (if k<845 then (if k==844 then 0x405fac else 0) else (if k<846 then (if k==845 then 0xe6e885 else 0) else (if k==846 then 0x808083 else 0)))) else (if k<849 then (if k<848 then (if k==847 then 0x2071706 else 0) else (if k==848 then 0xa60101 else 0)) else (if k<850 then (if k==849 then 0x40d70e else 0) else (if k<851 then (if k==850 then 0x2c74284 else 0) else (if k==851 then 0x4001c2 else 0)))))))) else (if k<891 then (if k<871 then (if k<861 then (if k<856 then (if k<854 then (if k<853 then (if k==852 then 0xea0704 else 0) else (if k==853 then 0x1860090 else 0)) else (if k<855 then (if k==854 then 0xc39b else 0) else (if k==855 then 0x3630c01 else 0))) else (if k<858 then (if k<857 then (if k==856 then 0x404187 else 0) else (if k==857 then 0x5cd4284 else 0)) else (if k<859 then (if k==858 then 0x808003 else 0) else (if k<860 then (if k==859 then 0x659405 else 0) else (if k==860 then 0x808080 else 0))))) else (if k<866 then (if k<863 then (if k<862 then (if k==861 then 0x242f86 else 0) else (if k==862 then 0x3a14202 else 0)) else (if k<864 then (if k==863 then 0x200816 else 0) else (if k<865 then (if k==864 then 0x5c88202 else 0) else (if k==865 then 0x804010 else 0)))) else (if k<868 then (if k<867 then (if k==866 then 0x58ad985 else 0) else (if k==867 then 0x6614100 else 0)) else (if k<869 then (if k==868 then 0x40d70e else 0) else (if k<870 then (if k==869 then 0x1ccc284 else 0) else (if k==870 then 0x4041a4 else 0)))))) else (if k<881 then (if k<876 then (if k<873 then (if k<872 then (if k==871 then 0xe1a898 else 0) else (if k==872 then 0x808090 else 0)) else (if k<874 then (if k==873 then 0x40c86 else 0) else (if k<875 then (if k==874 then 0xc10101 else 0) else (if k==875 then 0x200819 else 0)))) else (if k<878 then (if k<877 then (if k==876 then 0x5714284 else 0) else (if k==877 then 0x1c1012c else 0)) else (if k<879 then (if k==878 then 0x400824 else 0) else (if k<880 then (if k==879 then 0x2090704 else 0) else (if k==880 then 0x1c30200 else 0))))) else (if k<886 then (if k<883 then (if k<882 then (if k==881 then 0xc3ee else 0) else (if k==882 then 0x1c30201 else 0)) else (if k<884 then (if k==883 then 0xa0a8807 else 0) else (if k<885 then (if k==884 then 0xe38202 else 0) else (if k==885 then 0xa10103 else 0)))) else (if k<888 then (if k<887 then (if k==886 then 0x690745 else 0) else (if k==887 then 0xa08080 else 0)) else (if k<889 then (if k==888 then 0x20ce1b else 0) else (if k<890 then (if k==889 then 0x3630298 else 0) else (if k==890 then 0x9600187 else 0))))))) else (if k<910 then (if k<900 then (if k<895 then (if k<893 then (if k<892 then (if k==891 then 0xe18202 else 0) else (if k==892 then 0x9c60110 else 0)) else (if k<894 then (if k==893 then 0x61c705 else 0) else (if k==894 then 0xb3c202 else 0))) else (if k<897 then (if k<896 then (if k==895 then 0x20c38e else 0) else (if k==896 then 0x1c30c04 else 0)) else (if k<898 then (if k==897 then 0x380187 else 0) else (if k<899 then (if k==898 then 0xe18c02 else 0) else (if k==899 then 0x940090 else 0))))) else (if k<905 then (if k<902 then (if k<901 then (if k==900 then 0x61ce8c else 0) else (if k==901 then 0x1c10100 else 0)) else (if k<903 then (if k==902 then 0x1c4807 else 0) else (if k<904 then (if k==903 then 0x2c74202 else 0) else (if k==904 then 0x808090 else 0)))) else (if k<907 then (if k<906 then (if k==905 then 0x2064305 else 0) else (if k==906 then 0x3170101 else 0)) else (if k<908 then (if k==907 then 0x440386 else 0) else (if k<909 then (if k==908 then 0x4838284 else 0) else (if k==909 then 0x808010 else 0)))))) else (if k<920 then (if k<915 then (if k<912 then (if k<911 then (if k==910 then 0x2090705 else 0) else (if k==911 then 0xa10080 else 0)) else (if k<913 then (if k==912 then 0x2b15d3 else 0) else (if k<914 then (if k==913 then 0x3614202 else 0) else (if k==914 then 0x800196 else 0)))) else (if k<917 then (if k<916 then (if k==915 then 0xea070c else 0) else (if k==916 then 0xa10103 else 0)) else (if k<918 then (if k==917 then 0x690753 else 0) else (if k<919 then (if k==918 then 0xa60201 else 0) else (if k==919 then 0x20162b else 0))))) else (if k<925 then (if k<922 then (if k<921 then (if k==920 then 0x5614c04 else 0) else (if k==921 then 0xa600ac else 0)) else (if k<923 then (if k==922 then 0x6ac333 else 0) else (if k<924 then (if k==923 then 0x1c14c02 else 0) else (if k==924 then 0x4001ae else 0)))) else (if k<927 then (if k<926 then (if k==925 then 0x5c38298 else 0) else (if k==926 then 0x1810003 else 0)) else (if k<928 then (if k==927 then 0x61c733 else 0) else (if k<929 then (if k==928 then 0xa60202 else 0) else (if k==929 then 0xd20e else 0)))))))))) else (if k<1085 then (if k<1007 then (if k<968 then (if k<949 then (if k<939 then (if k<934 then (if k<932 then (if k<931 then (if k==930 then 0xe38202 else 0) else (if k==931 then 0x801310 else 0)) else (if k<933 then (if k==932 then 0xe38645 else 0) else (if k==933 then 0x404003 else 0))) else (if k<936 then (if k<935 then (if k==934 then 0x20b8704 else 0) else (if k==935 then 0xa60101 else 0)) else (if k<937 then (if k==936 then 0x40d71b else 0) else (if k<938 then (if k==937 then 0x2c74284 else 0) else (if k==938 then 0x808010 else 0))))) else (if k<944 then (if k<941 then (if k<940 then (if k==939 then 0x2058e85 else 0) else (if k==940 then 0x808080 else 0)) else (if k<942 then (if k==941 then 0x40b22 else 0) else (if k<943 then (if k==942 then 0x1c32984 else 0) else (if k==943 then 0xa004187 else 0)))) else (if k<946 then (if k<945 then (if k==944 then 0x5c88282 else 0) else (if k==945 then 0x807003 else 0)) else (if k<947 then (if k==946 then 0x61ce8c else 0) else (if k<948 then (if k==947 then 0xa08080 else 0) else (if k==948 then 0x1c162e else 0)))))) else (if k<958 then (if k<953 then (if k<951 then (if k<950 then (if k==949 then 0xb38201 else 0) else (if k==950 then 0x80962b else 0)) else (if k<952 then (if k==951 then 0x658d85 else 0) else (if k==952 then 0xa10100 else 0))) else (if k<955 then (if k<954 then (if k==953 then 0x40cb1b else 0) else (if k==954 then 0x1c16704 else 0)) else (if k<956 then (if k==955 then 0xa0041a4 else 0) else (if k<957 then (if k==956 then 0xe18604 else 0) else (if k==957 then 0xa60110 else 0))))) else (if k<963 then (if k<960 then (if k<959 then (if k==958 then 0xcb0e else 0) else (if k==959 then 0x1c14c02 else 0)) else (if k<961 then (if k==960 then 0x404196 else 0) else (if k<962 then (if k==961 then 0x386c284 else 0) else (if k==962 then 0x3008083 else 0)))) else (if k<965 then (if k<964 then (if k==963 then 0x690e85 else 0) else (if k==964 then 0x3010101 else 0)) else (if k<966 then (if k==965 then 0x40386 else 0) else (if k<967 then (if k==966 then 0x3010101 else 0) else (if k==967 then 0x240386 else 0))))))) else (if k<987 then (if k<977 then (if k<972 then (if k<970 then (if k<969 then (if k==968 then 0xc14202 else 0) else (if k==969 then 0x200824 else 0)) else (if k<971 then (if k==970 then 0xc14202 else 0) else (if k==971 then 0x200824 else 0))) else (if k<974 then (if k<973 then (if k==972 then 0xe14202 else 0) else (if k==973 then 0x4074ac else 0)) else (if k<975 then (if k==974 then 0x3674284 else 0) else (if k<976 then (if k==975 then 0x404187 else 0) else (if k==976 then 0xd4c284 else 0))))) else (if k<982 then (if k<979 then (if k<978 then (if k==977 then 0x2001a4 else 0) else (if k==978 then 0x5c88282 else 0)) else (if k<980 then (if k==979 then 0x3008083 else 0) else (if k<981 then (if k==980 then 0x6b8305 else 0) else (if k==981 then 0x3008080 else 0)))) else (if k<984 then (if k<983 then (if k==982 then 0x6b8305 else 0) else (if k==983 then 0xa10101 else 0)) else (if k<985 then (if k==984 then 0xd222 else 0) else (if k<986 then (if k==985 then 0xa10101 else 0) else (if k==986 then 0xd222 else 0)))))) else (if k<997 then (if k<992 then (if k<989 then (if k<988 then (if k==987 then 0x6630201 else 0) else (if k==988 then 0x20c386 else 0)) else (if k<990 then (if k==989 then 0xa60202 else 0) else (if k<991 then (if k==990 then 0xd206 else 0) else (if k==991 then 0xc10101 else 0)))) else (if k<994 then (if k<993 then (if k==992 then 0x98807 else 0) else (if k==993 then 0xa10101 else 0)) else (if k<995 then (if k==994 then 0x20e106 else 0) else (if k<996 then (if k==995 then 0xc14250 else 0) else (if k==996 then 0x2001ab else 0))))) else (if k<1002 then (if k<999 then (if k<998 then (if k==997 then 0xc14250 else 0) else (if k==998 then 0x2001ab else 0)) else (if k<1000 then (if k==999 then 0xc32284 else 0) else (if k<1001 then (if k==1000 then 0x404187 else 0) else (if k==1001 then 0x6a74284 else 0)))) else (if k<1004 then (if k<1003 then (if k==1002 then 0x200187 else 0) else (if k==1003 then 0x4414202 else 0)) else (if k<1005 then (if k==1004 then 0x200807 else 0) else (if k<1006 then (if k==1005 then 0xcec604 else 0) else (if k==1006 then 0x404187 else 0)))))))) else (if k<1046 then (if k<1026 then (if k<1016 then (if k<1011 then (if k<1009 then (if k<1008 then (if k==1007 then 0xc14c04 else 0) else (if k==1008 then 0x404807 else 0)) else (if k<1010 then (if k==1009 then 0xd474284 else 0) else (if k==1010 then 0x200187 else 0))) else (if k<1013 then (if k<1012 then (if k==1011 then 0x4818604 else 0) else (if k==1012 then 0x808083 else 0)) else (if k<1014 then (if k==1013 then 0xe88298 else 0) else (if k<1015 then (if k==1014 then 0x2a8003 else 0) else (if k==1015 then 0xe18202 else 0))))) else (if k<1021 then (if k<1018 then (if k<1017 then (if k==1016 then 0x804003 else 0) else (if k==1017 then 0x201c30c else 0)) else (if k<1019 then (if k==1018 then 0xa610080 else 0) else (if k<1020 then (if k==1019 then 0x61c30c else 0) else (if k==1020 then 0x808080 else 0)))) else (if k<1023 then (if k<1022 then (if k==1021 then 0x4038e else 0) else (if k==1022 then 0x4430201 else 0)) else (if k<1024 then (if k==1023 then 0x404187 else 0) else (if k<1025 then (if k==1024 then 0xe6c298 else 0) else (if k==1025 then 0x404003 else 0)))))) else (if k<1036 then (if k<1031 then (if k<1028 then (if k<1027 then (if k==1026 then 0xe6c298 else 0) else (if k==1027 then 0x404003 else 0)) else (if k<1029 then (if k==1028 then 0xe1a704 else 0) else (if k<1030 then (if k==1029 then 0xa10090 else 0) else (if k==1030 then 0x69030c else 0)))) else (if k<1033 then (if k<1032 then (if k==1031 then 0xa10080 else 0) else (if k==1032 then 0x69030c else 0)) else (if k<1034 then (if k==1033 then 0x8080d9 else 0) else (if k<1035 then (if k==1034 then 0x61c305 else 0) else (if k==1035 then 0x808060 else 0))))) else (if k<1041 then (if k<1038 then (if k<1037 then (if k==1036 then 0x658305 else 0) else (if k==1037 then 0xa10101 else 0)) else (if k<1039 then (if k==1038 then 0xd20e else 0) else (if k<1040 then (if k==1039 then 0xa10101 else 0) else (if k==1040 then 0x20d20e else 0)))) else (if k<1043 then (if k<1042 then (if k==1041 then 0xb38202 else 0) else (if k==1042 then 0x20d206 else 0)) else (if k<1044 then (if k==1043 then 0xb3cc02 else 0) else (if k<1045 then (if k==1044 then 0xc386 else 0) else (if k==1045 then 0x1c14202 else 0))))))) else (if k<1065 then (if k<1055 then (if k<1050 then (if k<1048 then (if k<1047 then (if k==1046 then 0xc3ee else 0) else (if k==1047 then 0xa10101 else 0)) else (if k<1049 then (if k==1048 then 0x4038e else 0) else (if k==1049 then 0x1814201 else 0))) else (if k<1052 then (if k<1051 then (if k==1050 then 0xc00c3a2 else 0) else (if k==1051 then 0xa10080 else 0)) else (if k<1053 then (if k==1052 then 0x20d586 else 0) else (if k<1054 then (if k==1053 then 0xc14202 else 0) else (if k==1054 then 0x20019c else 0))))) else (if k<1060 then (if k<1057 then (if k<1056 then (if k==1055 then 0xc14202 else 0) else (if k==1056 then 0x40419c else 0)) else (if k<1058 then (if k==1057 then 0x2c18298 else 0) else (if k<1059 then (if k==1058 then 0x404003 else 0) else (if k==1059 then 0x2c18298 else 0)))) else (if k<1062 then (if k<1061 then (if k==1060 then 0x540083 else 0) else (if k==1061 then 0xe18298 else 0)) else (if k<1063 then (if k==1062 then 0x404003 else 0) else (if k<1064 then (if k==1063 then 0xf10284 else 0) else (if k==1064 then 0x808083 else 0)))))) else (if k<1075 then (if k<1070 then (if k<1067 then (if k<1066 then (if k==1065 then 0xe38298 else 0) else (if k==1066 then 0x540083 else 0)) else (if k<1068 then (if k==1067 then 0xe74284 else 0) else (if k<1069 then (if k==1068 then 0x808083 else 0) else (if k==1069 then 0x38b8305 else 0)))) else (if k<1072 then (if k<1071 then (if k==1070 then 0x804003 else 0) else (if k==1071 then 0x61c70c else 0)) else (if k<1073 then (if k==1072 then 0xa10100 else 0) else (if k<1074 then (if k==1073 then 0x61d40e else 0) else (if k==1074 then 0x80a801 else 0))))) else (if k<1080 then (if k<1077 then (if k<1076 then (if k==1075 then 0x680305 else 0) else (if k==1076 then 0xa10100 else 0)) else (if k<1078 then (if k==1077 then 0x61c733 else 0) else (if k<1079 then (if k==1078 then 0x1c10100 else 0) else (if k==1079 then 0x400807 else 0)))) else (if k<1082 then (if k<1081 then (if k==1080 then 0x1d14284 else 0) else (if k==1081 then 0x200187 else 0)) else (if k<1083 then (if k==1082 then 0x4414202 else 0) else (if k<1084 then (if k==1083 then 0x2001ae else 0) else (if k==1084 then 0x58ac284 else 0))))))))) else (if k<1163 then (if k<1124 then (if k<1104 then (if k<1094 then (if k<1089 then (if k<1087 then (if k<1086 then (if k==1085 then 0xa60101 else 0) else (if k==1086 then 0x61c351 else 0)) else (if k<1088 then (if k==1087 then 0x1c14202 else 0) else (if k==1088 then 0x4001a4 else 0))) else (if k<1091 then (if k<1090 then (if k==1089 then 0x4838284 else 0) else (if k==1090 then 0x804003 else 0)) else (if k<1092 then (if k==1091 then 0xe38605 else 0) else (if k<1093 then (if k==1092 then 0x52c003 else 0) else (if k==1093 then 0xe18284 else 0))))) else (if k<1099 then (if k<1096 then (if k<1095 then (if k==1094 then 0x808003 else 0) else (if k==1095 then 0x201c705 else 0)) else (if k<1097 then (if k==1096 then 0x1810080 else 0) else (if k<1098 then (if k==1097 then 0xc00d706 else 0) else (if k==1098 then 0xa60101 else 0)))) else (if k<1101 then (if k<1100 then (if k==1099 then 0xc386 else 0) else (if k==1100 then 0xa614202 else 0)) else (if k<1102 then (if k==1101 then 0xc00c38e else 0) else (if k<1103 then (if k==1102 then 0xa10101 else 0) else (if k==1103 then 0x40c39d else 0)))))) else (if k<1114 then (if k<1109 then (if k<1106 then (if k<1105 then (if k==1104 then 0x1c14c04 else 0) else (if k==1105 then 0x400187 else 0)) else (if k<1107 then (if k==1106 then 0x1c14c04 else 0) else (if k<1108 then (if k==1107 then 0xa004187 else 0) else (if k==1108 then 0xe18202 else 0)))) else (if k<1111 then (if k<1110 then (if k==1109 then 0xa004010 else 0) else (if k==1110 then 0xe18202 else 0)) else (if k<1112 then (if k==1111 then 0x808090 else 0) else (if k<1113 then (if k==1112 then 0xe6c298 else 0) else (if k==1113 then 0x1810003 else 0))))) else (if k<1119 then (if k<1116 then (if k<1115 then (if k==1114 then 0x20c38e else 0) else (if k==1115 then 0xc14202 else 0)) else (if k<1117 then (if k==1116 then 0x2001a0 else 0) else (if k<1118 then (if k==1117 then 0xc14202 else 0) else (if k==1118 then 0x2001a0 else 0)))) else (if k<1121 then (if k<1120 then (if k==1119 then 0x1c14202 else 0) else (if k==1120 then 0xa0041ae else 0)) else (if k<1122 then (if k==1121 then 0xc14202 else 0) else (if k<1123 then (if k==1122 then 0x800807 else 0) else (if k==1123 then 0xe38605 else 0))))))) else (if k<1143 then (if k<1133 then (if k<1128 then (if k<1126 then (if k<1125 then (if k==1124 then 0x540083 else 0) else (if k==1125 then 0xe88284 else 0)) else (if k<1127 then (if k==1126 then 0x404003 else 0) else (if k==1127 then 0x581c284 else 0))) else (if k<1130 then (if k<1129 then (if k==1128 then 0x808070 else 0) else (if k==1129 then 0xe382ce else 0)) else (if k<1131 then (if k==1130 then 0x203003 else 0) else (if k<1132 then (if k==1131 then 0xe18202 else 0) else (if k==1132 then 0x404010 else 0))))) else (if k<1138 then (if k<1135 then (if k<1134 then (if k==1133 then 0x581c284 else 0) else (if k==1134 then 0x80a872 else 0)) else (if k<1136 then (if k==1135 then 0xe1a285 else 0) else (if k<1137 then (if k==1136 then 0x404003 else 0) else (if k==1137 then 0x581c284 else 0)))) else (if k<1140 then (if k<1139 then (if k==1138 then 0x80403f else 0) else (if k==1139 then 0x5619985 else 0)) else (if k<1141 then (if k==1140 then 0x808003 else 0) else (if k<1142 then (if k==1141 then 0x6b8705 else 0) else (if k==1142 then 0xa60101 else 0)))))) else (if k<1153 then (if k<1148 then (if k<1145 then (if k<1144 then (if k==1143 then 0xc39d else 0) else (if k==1144 then 0xa60101 else 0)) else (if k<1146 then (if k==1145 then 0x40c39d else 0) else (if k<1147 then (if k==1146 then 0x6a38284 else 0) else (if k==1147 then 0x400187 else 0)))) else (if k<1150 then (if k<1149 then (if k==1148 then 0x6a38284 else 0) else (if k==1149 then 0x200187 else 0)) else (if k<1151 then (if k==1150 then 0xd14284 else 0) else (if k<1152 then (if k==1151 then 0x2001ab else 0) else (if k==1152 then 0xd4c284 else 0))))) else (if k<1158 then (if k<1155 then (if k<1154 then (if k==1153 then 0x2001ab else 0) else (if k==1154 then 0x5688284 else 0)) else (if k<1156 then (if k==1155 then 0x3010083 else 0) else (if k<1157 then (if k==1156 then 0x6ac305 else 0) else (if k==1157 then 0x3010080 else 0)))) else (if k<1160 then (if k<1159 then (if k==1158 then 0x6ac305 else 0) else (if k==1159 then 0xa08080 else 0)) else (if k<1161 then (if k==1160 then 0x61d133 else 0) else (if k<1162 then (if k==1161 then 0xa60101 else 0) else (if k==1162 then 0x61c333 else 0)))))))) else (if k<1202 then (if k<1182 then (if k<1172 then (if k<1167 then (if k<1165 then (if k<1164 then (if k==1163 then 0xc60101 else 0) else (if k==1164 then 0x200807 else 0)) else (if k<1166 then (if k==1165 then 0xe18c02 else 0) else (if k==1166 then 0x808010 else 0))) else (if k<1169 then (if k<1168 then (if k==1167 then 0x658705 else 0) else (if k==1168 then 0xa60101 else 0)) else (if k<1170 then (if k==1169 then 0x61c345 else 0) else (if k<1171 then (if k==1170 then 0xa10101 else 0) else (if k==1171 then 0x61ceb3 else 0))))) else (if k<1177 then (if k<1174 then (if k<1173 then (if k==1172 then 0xa10150 else 0) else (if k==1173 then 0xc38e else 0)) else (if k<1175 then (if k==1174 then 0xa10150 else 0) else (if k<1176 then (if k==1175 then 0x20c38e else 0) else (if k==1176 then 0x8a14202 else 0)))) else (if k<1179 then (if k<1178 then (if k==1177 then 0x20c39d else 0) else (if k==1178 then 0x3a14202 else 0)) else (if k<1180 then (if k==1179 then 0x2001a4 else 0) else (if k<1181 then (if k==1180 then 0x3a14202 else 0) else (if k==1181 then 0x2001a4 else 0)))))) else (if k<1192 then (if k<1187 then (if k<1184 then (if k<1183 then (if k==1182 then 0xd18604 else 0) else (if k==1183 then 0x404187 else 0)) else (if k<1185 then (if k==1184 then 0xe18298 else 0) else (if k<1186 then (if k==1185 then 0x404010 else 0) else (if k==1186 then 0xe18298 else 0)))) else (if k<1189 then (if k<1188 then (if k==1187 then 0x804010 else 0) else (if k==1188 then 0x56182ce else 0)) else (if k<1190 then (if k==1189 then 0x3008083 else 0) else (if k<1191 then (if k==1190 then 0xe1a985 else 0) else (if k==1191 then 0x1810083 else 0))))) else (if k<1197 then (if k<1194 then (if k<1193 then (if k==1192 then 0xc39d else 0) else (if k==1193 then 0x3a30201 else 0)) else (if k<1195 then (if k==1194 then 0x2a8187 else 0) else (if k<1196 then (if k==1195 then 0xc10150 else 0) else (if k==1196 then 0x404187 else 0)))) else (if k<1199 then (if k<1198 then (if k==1197 then 0xc16718 else 0) else (if k==1198 then 0x404187 else 0)) else (if k<1200 then (if k==1199 then 0xc16784 else 0) else (if k<1201 then (if k==1200 then 0x180187 else 0) else (if k==1201 then 0xa10101 else 0))))))) else (if k<1221 then (if k<1211 then (if k<1206 then (if k<1204 then (if k<1203 then (if k==1202 then 0xc386 else 0) else (if k==1203 then 0xc14202 else 0)) else (if k<1205 then (if k==1204 then 0x200196 else 0) else (if k==1205 then 0x5618284 else 0))) else (if k<1208 then (if k<1207 then (if k==1206 then 0x3008083 else 0) else (if k==1207 then 0x61c305 else 0)) else (if k<1209 then (if k==1208 then 0x3008080 else 0) else (if k<1210 then (if k==1209 then 0x61c305 else 0) else (if k==1210 then 0xa10101 else 0))))) else (if k<1216 then (if k<1213 then (if k<1212 then (if k==1211 then 0xc39d else 0) else (if k==1212 then 0xa10101 else 0)) else (if k<1214 then (if k==1213 then 0xc39d else 0) else (if k<1215 then (if k==1214 then 0xa10101 else 0) else (if k==1215 then 0x61c333 else 0)))) else (if k<1218 then (if k<1217 then (if k==1216 then 0x808080 else 0) else (if k==1217 then 0x40386 else 0)) else (if k<1219 then (if k==1218 then 0xa10101 else 0) else (if k<1220 then (if k==1219 then 0x61c345 else 0) else (if k==1220 then 0x808080 else 0)))))) else (if k<1231 then (if k<1226 then (if k<1223 then (if k<1222 then (if k==1221 then 0x201c305 else 0) else (if k==1222 then 0x808080 else 0)) else (if k<1224 then (if k==1223 then 0xe1a985 else 0) else (if k<1225 then (if k==1224 then 0x404003 else 0) else (if k==1225 then 0xe88284 else 0)))) else (if k<1228 then (if k<1227 then (if k==1226 then 0x808083 else 0) else (if k==1227 then 0xe18298 else 0)) else (if k<1229 then (if k==1228 then 0x404003 else 0) else (if k<1230 then (if k==1229 then 0xc14c04 else 0) else (if k==1230 then 0x200187 else 0))))) else (if k<1236 then (if k<1233 then (if k<1232 then (if k==1231 then 0x1c14202 else 0) else (if k==1232 then 0x200187 else 0)) else (if k<1234 then (if k==1233 then 0xb38202 else 0) else (if k<1235 then (if k==1234 then 0x20c386 else 0) else (if k==1235 then 0xa10150 else 0)))) else (if k<1238 then (if k<1237 then (if k==1236 then 0xc386 else 0) else (if k==1237 then 0x80a801 else 0)) else (if k<1239 then (if k==1238 then 0x61c305 else 0) else (if k<1240 then (if k==1239 then 0x808080 else 0) else (if k==1240 then 0x61c305 else 0))))))))))))
def sO (a b:Nat):Nat:=(if a<6 then (if a<4 then (if a==3 then (if b<2 then (if b<1 then (if b==0 then 0x21000880004 else 0) else (if b==1 then 0x510020800c4 else 0)) else (if b<3 then (if b==2 then 0x81003880184 else 0) else (if b==3 then 0x244 else 0))) else 0) else (if a<5 then (if a==4 then (if b<12 then (if b<6 then (if b<3 then (if b<1 then (if b==0 then 0xc9405aa0285 else 0) else (if b<2 then (if b==1 then 0x1054078a0375 else 0) else (if b==2 then 0x1414096a0465 else 0))) else (if b<4 then (if b==3 then 0x17d40b4a0555 else 0) else (if b<5 then (if b==4 then 0x1b940d2a0645 else 0) else (if b==5 then 0x1f540f0a0735 else 0)))) else (if b<9 then (if b<7 then (if b==6 then 0x231410ea0825 else 0) else (if b<8 then (if b==7 then 0x26d412ca0915 else 0) else (if b==8 then 0x2a9414aa0a05 else 0))) else (if b<10 then (if b==9 then 0x2e54168a0af5 else 0) else (if b<11 then (if b==10 then 0x3214186a0be5 else 0) else (if b==11 then 0x35d41a4a0cd5 else 0))))) else (if b<18 then (if b<15 then (if b<13 then (if b==12 then 0x39941c2a0dc5 else 0) else (if b<14 then (if b==13 then 0x3d541e0a0eb5 else 0) else (if b==14 then 0x41141fea0fa5 else 0))) else (if b<16 then (if b==15 then 0x44d421ca1095 else 0) else (if b<17 then (if b==16 then 0x489423aa1185 else 0) else (if b==17 then 0x4c54258a1275 else 0)))) else (if b<21 then (if b<19 then (if b==18 then 0x4ed404081365 else 0) else (if b<20 then (if b==19 then 0x529428aa1405 else 0) else (if b==20 then 0x56542a8a14f5 else 0))) else (if b<22 then (if b==21 then 0x5a142c6a15e5 else 0) else (if b<23 then (if b==22 then 0x5dd42e4a16d5 else 0) else (if b==23 then 0x6194302a17c5 else 0)))))) else 0) else (if a==5 then (if b<41 then (if b<20 then (if b<10 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x65d8322c18b6 else 0) else (if b==1 then 0x6a58346c19d6 else 0)) else (if b<3 then (if b==2 then 0x6ed836ac1af6 else 0) else (if b<4 then (if b==3 then 0x735838ec1c16 else 0) else (if b==4 then 0x77d83b2c1d36 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x7c583d6c1e56 else 0) else (if b==6 then 0x80d83fac1f76 else 0)) else (if b<8 then (if b==7 then 0x855841ec2096 else 0) else (if b<9 then (if b==8 then 0x89d8442c21b6 else 0) else (if b==9 then 0x8e58466c22d6 else 0))))) else (if b<15 then (if b<12 then (if b<11 then (if b==10 then 0x92d848ac23f6 else 0) else (if b==11 then 0x97584aec2516 else 0)) else (if b<13 then (if b==12 then 0x9a584c6c03c5 else 0) else (if b<14 then (if b==13 then 0x9ed84eac26f6 else 0) else (if b==14 then 0xa35850ec2816 else 0)))) else (if b<17 then (if b<16 then (if b==15 then 0xa7d8532c2936 else 0) else (if b==16 then 0xac58556c2a56 else 0)) else (if b<18 then (if b==17 then 0xb0d857ac2b76 else 0) else (if b<19 then (if b==18 then 0xb55859ec2c96 else 0) else (if b==19 then 0xb9d85c2c2db6 else 0)))))) else (if b<30 then (if b<25 then (if b<22 then (if b<21 then (if b==20 then 0xbe585e6c2ed6 else 0) else (if b==21 then 0xc2d860ac2ff6 else 0)) else (if b<23 then (if b==22 then 0xc75462ec3116 else 0) else (if b<24 then (if b==23 then 0xcb98650c3226 else 0) else (if b==24 then 0xd018674c3346 else 0)))) else (if b<27 then (if b<26 then (if b==25 then 0xd498698c3466 else 0) else (if b==26 then 0xd9186bcc3586 else 0)) else (if b<28 then (if b==27 then 0xdd586e0a36a6 else 0) else (if b<29 then (if b==28 then 0xe1d8702c37b6 else 0) else (if b==29 then 0xe658726c38d6 else 0))))) else (if b<35 then (if b<32 then (if b<31 then (if b==30 then 0xead874ac39f6 else 0) else (if b==31 then 0xef5876ec3b16 else 0)) else (if b<33 then (if b==32 then 0xf3d8792c3c36 else 0) else (if b<34 then (if b==33 then 0xf8587b6c3d56 else 0) else (if b==34 then 0xfb587cec0965 else 0)))) else (if b<38 then (if b<36 then (if b==35 then 0xffd87f2c3f36 else 0) else (if b<37 then (if b==36 then 0x10418816a4056 else 0) else (if b==37 then 0x10898838c4166 else 0))) else (if b<39 then (if b==38 then 0x10d1885cc4286 else 0) else (if b<40 then (if b==39 then 0x11198880c43a6 else 0) else (if b==40 then 0x116188a4c44c6 else 0))))))) else (if b<62 then (if b<51 then (if b<46 then (if b<43 then (if b<42 then (if b==41 then 0x11a988c8c45e6 else 0) else (if b==42 then 0x11ed88eac4705 else 0)) else (if b<44 then (if b==43 then 0x1231890ea4816 else 0) else (if b<45 then (if b==44 then 0x12798930c4926 else 0) else (if b==45 then 0x12c18954c4a46 else 0)))) else (if b<48 then (if b<47 then (if b==46 then 0x13098978c4b66 else 0) else (if b==47 then 0x1351899cc4c86 else 0)) else (if b<49 then (if b==48 then 0x139989c0c4da6 else 0) else (if b<50 then (if b==49 then 0x13e189e4c4ec6 else 0) else (if b==50 then 0x14298a08c4fe6 else 0))))) else (if b<56 then (if b<53 then (if b<52 then (if b==51 then 0x14718a2cc5106 else 0) else (if b==52 then 0x14b98a50c5226 else 0)) else (if b<54 then (if b==53 then 0x15014a74c5346 else 0) else (if b<55 then (if b==54 then 0x15458a96c5456 else 0) else (if b==55 then 0x158d8abac5576 else 0)))) else (if b<59 then (if b<57 then (if b==56 then 0x15d18adea5696 else 0) else (if b<58 then (if b==57 then 0x16198b00c57a6 else 0) else (if b==58 then 0x16618b24c58c6 else 0))) else (if b<60 then (if b==59 then 0x16a98b48c59e6 else 0) else (if b<61 then (if b==60 then 0x16f18b6cc5b06 else 0) else (if b==61 then 0x17398b90c5c26 else 0)))))) else (if b<72 then (if b<67 then (if b<64 then (if b<63 then (if b==62 then 0x17818bb4c5d46 else 0) else (if b==63 then 0x17c98bd8c5e66 else 0)) else (if b<65 then (if b==64 then 0x18118bfcc5f86 else 0) else (if b<66 then (if b==65 then 0x18598c20c60a6 else 0) else (if b==66 then 0x18a18c44c61c6 else 0)))) else (if b<69 then (if b<68 then (if b==67 then 0x18e98c68c62e6 else 0) else (if b==68 then 0x19198c80c1545 else 0)) else (if b<70 then (if b==69 then 0x19618ca4c64c6 else 0) else (if b<71 then (if b==70 then 0x19a98cc8c65e6 else 0) else (if b==71 then 0x19f18cecc6706 else 0))))) else (if b<77 then (if b<74 then (if b<73 then (if b==72 then 0x1a398d10c6826 else 0) else (if b==73 then 0x1a818d34c6946 else 0)) else (if b<75 then (if b==74 then 0x1ac58d58a6a66 else 0) else (if b<76 then (if b==75 then 0x1b0d8d7ac6b76 else 0) else (if b==76 then 0x1b558d9ec6c96 else 0)))) else (if b<80 then (if b<78 then (if b==77 then 0x1b9d8dc2c6db6 else 0) else (if b<79 then (if b==78 then 0x1bcd8ddac1775 else 0) else (if b==79 then 0x1c158dfec6f96 else 0))) else (if b<81 then (if b==80 then 0x1c5d8e22c70b6 else 0) else (if b<82 then (if b==81 then 0x1ca58e46c71d6 else 0) else (if b==82 then 0x72f6 else 0)))))))) else 0))) else (if a<8 then (if a<7 then (if a==6 then (if b<49 then (if b<24 then (if b<12 then (if b<6 then (if b<3 then (if b<1 then (if b==0 then 0x1d0dce78e7357 else 0) else (if b<2 then (if b==1 then 0x1d5dcea0e74a6 else 0) else (if b==2 then 0x1db1cecae75e7 else 0))) else (if b<4 then (if b==3 then 0x1e05cef4e7737 else 0) else (if b<5 then (if b==4 then 0x1e59cf1ee7887 else 0) else (if b==5 then 0x1eadcf48e79d7 else 0)))) else (if b<9 then (if b<7 then (if b==6 then 0x1f01cf72e7b27 else 0) else (if b<8 then (if b==7 then 0x1f55cf9ce7c77 else 0) else (if b==8 then 0x1fa9cfc6e7dc7 else 0))) else (if b<10 then (if b==9 then 0x1ffdcff0e7f17 else 0) else (if b<11 then (if b==10 then 0x2051d01ae8067 else 0) else (if b==11 then 0x20a5d044e81b7 else 0))))) else (if b<18 then (if b<15 then (if b<13 then (if b==12 then 0x20f5906ec8307 else 0) else (if b<14 then (if b==13 then 0x2141d094c8437 else 0) else (if b==14 then 0x2179c4f6c8577 else 0))) else (if b<16 then (if b==15 then 0x21c9d0d6e8656 else 0) else (if b<17 then (if b==16 then 0x221d9100e8797 else 0) else (if b==17 then 0x226d9128e88d7 else 0)))) else (if b<21 then (if b<19 then (if b==18 then 0x22b99150c8a17 else 0) else (if b<20 then (if b==19 then 0x2305d176c8b47 else 0) else (if b==20 then 0x2359d19ee8c87 else 0))) else (if b<22 then (if b==21 then 0xbcd91c8e8dd7 else 0) else (if b<23 then (if b==22 then 0x23e5d1e4e8eb7 else 0) else (if b==23 then 0x2435d20ce9006 else 0)))))) else (if b<36 then (if b<30 then (if b<27 then (if b<25 then (if b==24 then 0x2485d234e9146 else 0) else (if b<26 then (if b==25 then 0x24d5d25ec9287 else 0) else (if b==26 then 0x2529d286e93c7 else 0))) else (if b<28 then (if b==27 then 0x257dd2b0e9517 else 0) else (if b<29 then (if b==28 then 0x25d1d2dae9667 else 0) else (if b==29 then 0x2625d304e97b7 else 0)))) else (if b<33 then (if b<31 then (if b==30 then 0x2675d32ec9907 else 0) else (if b<32 then (if b==31 then 0x26c9d356e9a47 else 0) else (if b==32 then 0x271dd380e9b97 else 0))) else (if b<34 then (if b==33 then 0x2771d3aae9ce7 else 0) else (if b<35 then (if b==34 then 0x27c5d3d4e9e37 else 0) else (if b==35 then 0x2815d3fec9f87 else 0))))) else (if b<42 then (if b<39 then (if b<37 then (if b==36 then 0x2869d426ea0c7 else 0) else (if b<38 then (if b==37 then 0x28bdd450ea217 else 0) else (if b==38 then 0x290dd47aca367 else 0))) else (if b<40 then (if b==39 then 0x2961d4a2ea4a7 else 0) else (if b<41 then (if b==40 then 0x29b594ccea5f7 else 0) else (if b==41 then 0x2a05d4f4ea737 else 0)))) else (if b<45 then (if b<43 then (if b==42 then 0x2a55d51eca887 else 0) else (if b<44 then (if b==43 then 0x2aa59544ea9c6 else 0) else (if b==44 then 0x2af5d56ceaaf7 else 0))) else (if b<47 then (if b<46 then (if b==45 then 0x2b45d594eac46 else 0) else (if b==46 then 0x2b99d5beead87 else 0)) else (if b<48 then (if b==47 then 0x2bedd5e8eaed7 else 0) else (if b==48 then 0x2c41d612eb027 else 0))))))) else (if b<74 then (if b<61 then (if b<55 then (if b<52 then (if b<50 then (if b==49 then 0x2c95d63ceb177 else 0) else (if b<51 then (if b==50 then 0x2ce9d666eb2c7 else 0) else (if b==51 then 0x2d39d690cb417 else 0))) else (if b<53 then (if b==52 then 0x2d8dd6b8eb557 else 0) else (if b<54 then (if b==53 then 0x2dddd6e0eb6a6 else 0) else (if b==54 then 0x2e2dd70acb7e7 else 0)))) else (if b<58 then (if b<56 then (if b==55 then 0x2e7dd732cb927 else 0) else (if b<57 then (if b==56 then 0x2ed1d75aeba67 else 0) else (if b==57 then 0x2f25d784ebbb7 else 0))) else (if b<59 then (if b==58 then 0x2f75d7acebd06 else 0) else (if b<60 then (if b==59 then 0x2fc9d7d6ebe47 else 0) else (if b==60 then 0x301dd800ebf97 else 0))))) else (if b<67 then (if b<64 then (if b<62 then (if b==61 then 0x306dd82acc0e7 else 0) else (if b<63 then (if b==62 then 0x30c1d852ec227 else 0) else (if b==63 then 0x3115d87cec377 else 0))) else (if b<65 then (if b==64 then 0x3169d8a6ec4c7 else 0) else (if b<66 then (if b==65 then 0x31bd98d0ec617 else 0) else (if b==66 then 0x320dd8f8ec757 else 0)))) else (if b<70 then (if b<68 then (if b==67 then 0x3261d922ec8a7 else 0) else (if b<69 then (if b==68 then 0x32b5d94cec9f7 else 0) else (if b==69 then 0x3309d976ecb47 else 0))) else (if b<72 then (if b<71 then (if b==70 then 0x335dd9a0ecc97 else 0) else (if b==71 then 0x33b1d9caecde7 else 0)) else (if b<73 then (if b==72 then 0x3405d9f4ecf37 else 0) else (if b==73 then 0x3459da1eed087 else 0)))))) else (if b<86 then (if b<80 then (if b<77 then (if b<75 then (if b==74 then 0x34adda48ed1d7 else 0) else (if b<76 then (if b==75 then 0x3501da72ed327 else 0) else (if b==76 then 0x35559a9ced477 else 0))) else (if b<78 then (if b==77 then 0x35a5dac4ed5b7 else 0) else (if b<79 then (if b==78 then 0x35f9daeeed707 else 0) else (if b==79 then 0x364ddb18ed857 else 0)))) else (if b<83 then (if b<81 then (if b==80 then 0x369ddb42cd9a7 else 0) else (if b<82 then (if b==81 then 0x36e99b6aadae7 else 0) else (if b==82 then 0x3739db8eedc07 else 0))) else (if b<84 then (if b==83 then 0x3771ccbccdd57 else 0) else (if b<85 then (if b==84 then 0x37c5dbd4ede37 else 0) else (if b==85 then 0x3819dbfeedf87 else 0))))) else (if b<92 then (if b<89 then (if b<87 then (if b==86 then 0x386d9c28ee0d7 else 0) else (if b<88 then (if b==87 then 0x38bd9c50ee217 else 0) else (if b==88 then 0x390ddc78ee357 else 0))) else (if b<90 then (if b==89 then 0x39619ca2ee4a7 else 0) else (if b<91 then (if b==90 then 0x39b19ccaee5e7 else 0) else (if b==91 then 0x3a01dcf2ee727 else 0)))) else (if b<95 then (if b<93 then (if b==92 then 0x3a55dd1cee877 else 0) else (if b<94 then (if b==93 then 0x3aa5dd46ce9c7 else 0) else (if b==94 then 0x3af9dd6eeeb07 else 0))) else (if b<97 then (if b<96 then (if b==95 then 0x3b4ddd98eec57 else 0) else (if b==96 then 0x3b9dddc0eeda6 else 0)) else (if b<98 then (if b==97 then 0x3bedddeaceee7 else 0) else (if b==98 then 0x1e12ef027 else 0)))))))) else 0) else (if a==7 then (if b<21 then (if b<10 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x3c7dde2f0f107 else 0) else (if b==1 then 0x3cda1e5d0f268 else 0)) else (if b<3 then (if b==2 then 0x3d35de8cef3e8 else 0) else (if b<4 then (if b==3 then 0x3d8e1eb8ef548 else 0) else (if b==4 then 0x3dee1ee70f6b8 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x3e4a1f16ef838 else 0) else (if b==6 then 0x3eaa1f450f9a8 else 0)) else (if b<8 then (if b==7 then 0x3f0a1f750fb28 else 0) else (if b<9 then (if b==8 then 0x215ddfa30fca7 else 0) else (if b==9 then 0x3fa21fc2efd98 else 0))))) else (if b<15 then (if b<12 then (if b<11 then (if b==10 then 0x3ff9dfeeeff07 else 0) else (if b==11 then 0x4055e01b10058 else 0)) else (if b<13 then (if b==12 then 0x40b22049101c8 else 0) else (if b<14 then (if b==13 then 0x410e207710347 else 0) else (if b==14 then 0x416e20a7104b8 else 0)))) else (if b<18 then (if b<16 then (if b==15 then 0x41cde0d710638 else 0) else (if b<17 then (if b==16 then 0x42262104f07a8 else 0) else (if b==17 then 0x4286213310918 else 0))) else (if b<19 then (if b==18 then 0x42e5e16310a98 else 0) else (if b<20 then (if b==19 then 0x4342219110c08 else 0) else (if b==20 then 0x439a21bd10d86 else 0)))))) else (if b<31 then (if b<26 then (if b<23 then (if b<22 then (if b==21 then 0x43f1a1e910ee6 else 0) else (if b==22 then 0x4446221311027 else 0)) else (if b<24 then (if b==23 then 0x449e2240f1197 else 0) else (if b<25 then (if b==24 then 0x44fde26f112f8 else 0) else (if b==25 then 0x4556229cf1468 else 0)))) else (if b<28 then (if b<27 then (if b==26 then 0x45ade2cad15d8 else 0) else (if b==27 then 0x460a22f511728 else 0)) else (if b<29 then (if b==28 then 0x46662323118a7 else 0) else (if b<30 then (if b==29 then 0x46c6235311a18 else 0) else (if b==30 then 0x4726238311b98 else 0))))) else (if b<36 then (if b<33 then (if b<32 then (if b==31 then 0x477e23b0f1d17 else 0) else (if b==32 then 0x47da23dd11e77 else 0)) else (if b<34 then (if b==33 then 0x4835e40cf1fe8 else 0) else (if b<35 then (if b==34 then 0x4892243912148 else 0) else (if b==35 then 0x48e5e464f22c6 else 0)))) else (if b<39 then (if b<37 then (if b==36 then 0x4941e49112408 else 0) else (if b<38 then (if b==37 then 0x499de4bf12578 else 0) else (if b==38 then 0x49f9e4ed126e8 else 0))) else (if b<40 then (if b==39 then 0x4a56251b12858 else 0) else (if b<41 then (if b==40 then 0x4aaa2546f29d6 else 0) else (if b==41 then 0x257512b28 else 0))))))) else 0)) else (if a<9 then (if a==8 then (if b<3 then (if b<1 then (if b==0 then 0x4b49e596f2c29 else 0) else (if b<2 then (if b==1 then 0x4ba1e5c112d97 else 0) else (if b==2 then 0x4c01e5ef32ef8 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x4c62662113079 else 0) else (if b==4 then 0x4cc6665313218 else 0)) else (if b<6 then (if b==5 then 0x4d2e2685333a8 else 0) else (if b==6 then 0x13539 else 0)))) else 0) else (if a==9 then (if b==0 then 0x135c8 else 0) else 0))))
def wAt:=mkWire dB 115 25 0x1ffffff
def SS:=mkSS wAt sP sO 7 17
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/2)) 28 (i%2)
def idxH (s h:Nat):=bsr (hAt s) h 10 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP (k:Nat):Nat:=(if k<171 then (if k<85 then (if k<42 then (if k<21 then (if k<10 then (if k<5 then (if k<2 then (if k<1 then (if k==0 then 0xa0d0e01 else 0) else (if k==1 then 0x32054840 else 0)) else (if k<3 then (if k==2 then 0xe010c11 else 0) else (if k<4 then (if k==3 then 0x48400a0d else 0) else (if k==4 then 0xc113211 else 0)))) else (if k<7 then (if k<6 then (if k==5 then 0xa0d0e01 else 0) else (if k==6 then 0x32114840 else 0)) else (if k<8 then (if k==7 then 0xe010c49 else 0) else (if k<9 then (if k==8 then 0x48400a0d else 0) else (if k==9 then 0x32110c05 else 0))))) else (if k<15 then (if k<12 then (if k<11 then (if k==10 then 0xc010a0d else 0) else (if k==11 then 0xe110415 else 0)) else (if k<13 then (if k==12 then 0x4150e11 else 0) else (if k<14 then (if k==13 then 0xc110801 else 0) else (if k==14 then 0xa0d0e05 else 0)))) else (if k<18 then (if k<16 then (if k==15 then 0x1c110c05 else 0) else (if k<17 then (if k==16 then 0xa0d0e01 else 0) else (if k==17 then 0xc114811 else 0))) else (if k<19 then (if k==18 then 0x6150c11 else 0) else (if k<20 then (if k==19 then 0x8010e05 else 0) else (if k==20 then 0x1c110c05 else 0)))))) else (if k<31 then (if k<26 then (if k<23 then (if k<22 then (if k==21 then 0xe010615 else 0) else (if k==22 then 0xc610801 else 0)) else (if k<24 then (if k==23 then 0xe610615 else 0) else (if k<25 then (if k==24 then 0xe610801 else 0) else (if k==25 then 0x38050415 else 0)))) else (if k<28 then (if k<27 then (if k==26 then 0xa090c01 else 0) else (if k==27 then 0xe610801 else 0)) else (if k<29 then (if k==28 then 0xa090c01 else 0) else (if k<30 then (if k==29 then 0xe113a05 else 0) else (if k==30 then 0xa0d0e01 else 0))))) else (if k<36 then (if k<33 then (if k<32 then (if k==31 then 0xc114840 else 0) else (if k==32 then 0xc050e01 else 0)) else (if k<34 then (if k==33 then 0x8010615 else 0) else (if k<35 then (if k==34 then 0xa0d0801 else 0) else (if k==35 then 0xe110c61 else 0)))) else (if k<39 then (if k<37 then (if k==36 then 0xe050c11 else 0) else (if k<38 then (if k==37 then 0xa0d0801 else 0) else (if k==38 then 0xc110801 else 0))) else (if k<40 then (if k==39 then 0xa0d4405 else 0) else (if k<41 then (if k==40 then 0xa0d0801 else 0) else (if k==41 then 0x20050e05 else 0))))))) else (if k<63 then (if k<52 then (if k<47 then (if k<44 then (if k<43 then (if k==42 then 0xb400201 else 0) else (if k==43 then 0x6190e09 else 0)) else (if k<45 then (if k==44 then 0x6150c11 else 0) else (if k<46 then (if k==45 then 0xe610801 else 0) else (if k==46 then 0x66000a11 else 0)))) else (if k<49 then (if k<48 then (if k==47 then 0x6190e09 else 0) else (if k==48 then 0x6150c01 else 0)) else (if k<50 then (if k==49 then 0xe053a11 else 0) else (if k<51 then (if k==50 then 0xa0d0801 else 0) else (if k==51 then 0xe610c61 else 0))))) else (if k<57 then (if k<54 then (if k<53 then (if k==52 then 0xc610801 else 0) else (if k==53 then 0xe050615 else 0)) else (if k<55 then (if k==54 then 0xc050800 else 0) else (if k<56 then (if k==55 then 0x6150f81 else 0) else (if k==56 then 0xc050e11 else 0)))) else (if k<60 then (if k<58 then (if k==57 then 0x6150801 else 0) else (if k<59 then (if k==58 then 0xa0d0e01 else 0) else (if k==59 then 0xc054840 else 0))) else (if k<61 then (if k==60 then 0xc050e01 else 0) else (if k<62 then (if k==61 then 0x20900615 else 0) else (if k==62 then 0xa0d0e01 else 0)))))) else (if k<74 then (if k<68 then (if k<65 then (if k<64 then (if k==63 then 0x1c110c05 else 0) else (if k==64 then 0xe050a0d else 0)) else (if k<66 then (if k==65 then 0xc110801 else 0) else (if k<67 then (if k==66 then 0xe090a11 else 0) else (if k==67 then 0x6196604 else 0)))) else (if k<71 then (if k<69 then (if k==68 then 0xb400201 else 0) else (if k<70 then (if k==69 then 0xe110c05 else 0) else (if k==70 then 0xc050e11 else 0))) else (if k<72 then (if k==71 then 0xa090615 else 0) else (if k<73 then (if k==72 then 0x2010c05 else 0) else (if k==73 then 0x6150e01 else 0))))) else (if k<79 then (if k<76 then (if k<75 then (if k==74 then 0x6150c11 else 0) else (if k==75 then 0x8010e01 else 0)) else (if k<77 then (if k==76 then 0xe050a0d else 0) else (if k<78 then (if k==77 then 0x2c010c11 else 0) else (if k==78 then 0x2010c0d else 0)))) else (if k<82 then (if k<80 then (if k==79 then 0xb405805 else 0) else (if k<81 then (if k==80 then 0xa0d0e01 else 0) else (if k==81 then 0x32054840 else 0))) else (if k<83 then (if k==82 then 0xa050e09 else 0) else (if k<84 then (if k==83 then 0x6190201 else 0) else (if k==84 then 0x6150c11 else 0)))))))) else (if k<128 then (if k<106 then (if k<95 then (if k<90 then (if k<87 then (if k<86 then (if k==85 then 0x44010e01 else 0) else (if k==86 then 0xc110801 else 0)) else (if k<88 then (if k==87 then 0xa090a0d else 0) else (if k<89 then (if k==88 then 0xa0d0801 else 0) else (if k==89 then 0xe050c61 else 0)))) else (if k<92 then (if k<91 then (if k==90 then 0xa090c01 else 0) else (if k==91 then 0x3e113a30 else 0)) else (if k<93 then (if k==92 then 0x6150c11 else 0) else (if k<94 then (if k==93 then 0x2010e05 else 0) else (if k==94 then 0x8010a11 else 0))))) else (if k<100 then (if k<97 then (if k<96 then (if k==95 then 0x6190e09 else 0) else (if k==96 then 0x18010a09 else 0)) else (if k<98 then (if k==97 then 0x8010801 else 0) else (if k<99 then (if k==98 then 0xc050e61 else 0) else (if k==99 then 0xe050a0d else 0)))) else (if k<103 then (if k<101 then (if k==100 then 0xc010801 else 0) else (if k<102 then (if k==101 then 0xe053a11 else 0) else (if k==102 then 0xc050e11 else 0))) else (if k<104 then (if k==103 then 0xa090615 else 0) else (if k<105 then (if k==104 then 0xc011801 else 0) else (if k==105 then 0x1c010c05 else 0)))))) else (if k<117 then (if k<111 then (if k<108 then (if k<107 then (if k==106 then 0x8000615 else 0) else (if k==107 then 0xf810c05 else 0)) else (if k<109 then (if k==108 then 0xa090801 else 0) else (if k<110 then (if k==109 then 0x8051805 else 0) else (if k==110 then 0xd390a0d else 0)))) else (if k<114 then (if k<112 then (if k==111 then 0x20050a0d else 0) else (if k<113 then (if k==112 then 0xc0d0e05 else 0) else (if k==113 then 0xa110e11 else 0))) else (if k<115 then (if k==114 then 0xc050e11 else 0) else (if k<116 then (if k==115 then 0x2010801 else 0) else (if k==116 then 0xa090a05 else 0))))) else (if k<122 then (if k<119 then (if k<118 then (if k==117 then 0xe050c11 else 0) else (if k==118 then 0x8010a0d else 0)) else (if k<120 then (if k==119 then 0xa0d0e05 else 0) else (if k<121 then (if k==120 then 0xc110e01 else 0) else (if k==121 then 0xa094405 else 0)))) else (if k<125 then (if k<123 then (if k==122 then 0xe110c05 else 0) else (if k<124 then (if k==123 then 0xa090c01 else 0) else (if k==124 then 0xa090801 else 0))) else (if k<126 then (if k==125 then 0x1c010c05 else 0) else (if k<127 then (if k==126 then 0xb400201 else 0) else (if k==127 then 0xa090e05 else 0))))))) else (if k<149 then (if k<138 then (if k<133 then (if k<130 then (if k<129 then (if k==128 then 0xa0d0e05 else 0) else (if k==129 then 0xa0d0e05 else 0)) else (if k<131 then (if k==130 then 0xc050c05 else 0) else (if k<132 then (if k==131 then 0x6150201 else 0) else (if k==132 then 0xe110801 else 0)))) else (if k<135 then (if k<134 then (if k==133 then 0xa110619 else 0) else (if k==134 then 0xe056600 else 0)) else (if k<136 then (if k==135 then 0x2c150e05 else 0) else (if k<137 then (if k==136 then 0x2019a00 else 0) else (if k==137 then 0xe090b40 else 0))))) else (if k<143 then (if k<140 then (if k<139 then (if k==138 then 0x1c010c05 else 0) else (if k==139 then 0xe090a09 else 0)) else (if k<141 then (if k==140 then 0x2010619 else 0) else (if k<142 then (if k==141 then 0x2010c05 else 0) else (if k==142 then 0xc050f41 else 0)))) else (if k<146 then (if k<144 then (if k==143 then 0xe010201 else 0) else (if k<145 then (if k==144 then 0xc610801 else 0) else (if k==145 then 0xc013605 else 0))) else (if k<147 then (if k==146 then 0xe010615 else 0) else (if k<148 then (if k==147 then 0xc610801 else 0) else (if k==148 then 0x8010e61 else 0)))))) else (if k<160 then (if k<154 then (if k<151 then (if k<150 then (if k==149 then 0xe610a09 else 0) else (if k==150 then 0xc050a0d else 0)) else (if k<152 then (if k==151 then 0xe110e05 else 0) else (if k<153 then (if k==152 then 0x2010415 else 0) else (if k==153 then 0x66000a11 else 0)))) else (if k<157 then (if k<155 then (if k==154 then 0xc110e09 else 0) else (if k<156 then (if k==155 then 0x8010615 else 0) else (if k==156 then 0x6150c01 else 0))) else (if k<158 then (if k==157 then 0xc110801 else 0) else (if k<159 then (if k==158 then 0x8010e01 else 0) else (if k==159 then 0xe110801 else 0))))) else (if k<165 then (if k<162 then (if k<161 then (if k==160 then 0xc115c05 else 0) else (if k==161 then 0x2c010e05 else 0)) else (if k<163 then (if k==162 then 0xe050c11 else 0) else (if k<164 then (if k==163 then 0xc054401 else 0) else (if k==164 then 0xa090201 else 0)))) else (if k<168 then (if k<166 then (if k==165 then 0x18110a09 else 0) else (if k<167 then (if k==166 then 0x8010c11 else 0) else (if k==167 then 0xa0d0c11 else 0))) else (if k<169 then (if k==168 then 0x18110a09 else 0) else (if k<170 then (if k==169 then 0xe010801 else 0) else (if k==170 then 0x8010415 else 0))))))))) else (if k<256 then (if k<213 then (if k<192 then (if k<181 then (if k<176 then (if k<173 then (if k<172 then (if k==171 then 0x6150c01 else 0) else (if k==172 then 0xa0d3a11 else 0)) else (if k<174 then (if k==173 then 0xa090801 else 0) else (if k<175 then (if k==174 then 0xc010a0d else 0) else (if k==175 then 0x8010415 else 0)))) else (if k<178 then (if k<177 then (if k==176 then 0xc050a0d else 0) else (if k==177 then 0xe110c11 else 0)) else (if k<179 then (if k==178 then 0x8014401 else 0) else (if k<180 then (if k==179 then 0x4150c11 else 0) else (if k==180 then 0xe010c01 else 0))))) else (if k<186 then (if k<183 then (if k<182 then (if k==181 then 0x8053a11 else 0) else (if k==182 then 0x9c010a0d else 0)) else (if k<184 then (if k==183 then 0xe090a11 else 0) else (if k<185 then (if k==184 then 0x8016604 else 0) else (if k==185 then 0xc610e05 else 0)))) else (if k<189 then (if k<187 then (if k==186 then 0x6150c11 else 0) else (if k<188 then (if k==187 then 0xc050e11 else 0) else (if k==188 then 0x1c151c01 else 0))) else (if k<190 then (if k==189 then 0x6150c11 else 0) else (if k<191 then (if k==190 then 0x2010e01 else 0) else (if k==191 then 0xc050e11 else 0)))))) else (if k<202 then (if k<197 then (if k<194 then (if k<193 then (if k==192 then 0xa090c01 else 0) else (if k==193 then 0xe113a11 else 0)) else (if k<195 then (if k==194 then 0x5c010c11 else 0) else (if k<196 then (if k==195 then 0xa090801 else 0) else (if k==196 then 0xe110c05 else 0)))) else (if k<199 then (if k<198 then (if k==197 then 0xa0d0c11 else 0) else (if k==198 then 0xc110e01 else 0)) else (if k<200 then (if k==199 then 0x8010615 else 0) else (if k<201 then (if k==200 then 0x20610a0d else 0) else (if k==201 then 0xc050801 else 0))))) else (if k<207 then (if k<204 then (if k<203 then (if k==202 then 0xc010a11 else 0) else (if k==203 then 0x3a050a09 else 0)) else (if k<205 then (if k==204 then 0xe110c01 else 0) else (if k<206 then (if k==205 then 0x8050a0d else 0) else (if k==206 then 0xc010a09 else 0)))) else (if k<210 then (if k<208 then (if k==207 then 0xe110c11 else 0) else (if k<209 then (if k==208 then 0x8010801 else 0) else (if k==209 then 0x6150c61 else 0))) else (if k<211 then (if k==210 then 0xc050a0d else 0) else (if k<212 then (if k==211 then 0xe012039 else 0) else (if k==212 then 0xc050a0d else 0))))))) else (if k<234 then (if k<223 then (if k<218 then (if k<215 then (if k<214 then (if k==213 then 0xc610801 else 0) else (if k==214 then 0x8010e01 else 0)) else (if k<216 then (if k==215 then 0x30050a0d else 0) else (if k<217 then (if k==216 then 0x2010c0d else 0) else (if k==217 then 0x2015805 else 0)))) else (if k<220 then (if k<219 then (if k==218 then 0xb400c11 else 0) else (if k==219 then 0xc110a09 else 0)) else (if k<221 then (if k==220 then 0xe090615 else 0) else (if k<222 then (if k==221 then 0x2010a05 else 0) else (if k==222 then 0xe110c01 else 0))))) else (if k<228 then (if k<225 then (if k<224 then (if k==223 then 0xa0d3a11 else 0) else (if k==224 then 0xe010c05 else 0)) else (if k<226 then (if k==225 then 0xa090801 else 0) else (if k<227 then (if k==226 then 0x8010c11 else 0) else (if k==227 then 0xc050e11 else 0)))) else (if k<231 then (if k<229 then (if k==228 then 0x2c110e05 else 0) else (if k<230 then (if k==229 then 0xc050c01 else 0) else (if k==230 then 0x6151c11 else 0))) else (if k<232 then (if k==231 then 0xc610801 else 0) else (if k<233 then (if k==232 then 0xc010a09 else 0) else (if k==233 then 0x3a050e11 else 0)))))) else (if k<245 then (if k<239 then (if k<236 then (if k<235 then (if k==234 then 0x8050e05 else 0) else (if k==235 then 0x8000d39 else 0)) else (if k<237 then (if k==236 then 0xa0d0f81 else 0) else (if k<238 then (if k==237 then 0x6190e09 else 0) else (if k==238 then 0xe110a11 else 0)))) else (if k<242 then (if k<240 then (if k==239 then 0xa110c05 else 0) else (if k<241 then (if k==240 then 0xa0d0e01 else 0) else (if k==241 then 0xe094840 else 0))) else (if k<243 then (if k==242 then 0x6190a05 else 0) else (if k<244 then (if k==243 then 0xc050e01 else 0) else (if k==244 then 0xc010615 else 0))))) else (if k<250 then (if k<247 then (if k<246 then (if k==245 then 0x2010a09 else 0) else (if k==246 then 0xc050a0d else 0)) else (if k<248 then (if k==247 then 0xa0d2001 else 0) else (if k<249 then (if k==248 then 0xc010e05 else 0) else (if k==249 then 0x6190e09 else 0)))) else (if k<253 then (if k<251 then (if k==250 then 0xe090a01 else 0) else (if k<252 then (if k==251 then 0x8010619 else 0) else (if k==252 then 0x8010a11 else 0))) else (if k<254 then (if k==253 then 0xe010e09 else 0) else (if k<255 then (if k==254 then 0x8010c05 else 0) else (if k==255 then 0x20050a0d else 0)))))))) else (if k<299 then (if k<277 then (if k<266 then (if k<261 then (if k<258 then (if k<257 then (if k==256 then 0xc050c05 else 0) else (if k==257 then 0xa090a05 else 0)) else (if k<259 then (if k==258 then 0xe110801 else 0) else (if k<260 then (if k==259 then 0xc010c61 else 0) else (if k==260 then 0xa0d0e05 else 0)))) else (if k<263 then (if k<262 then (if k==261 then 0x6150c11 else 0) else (if k==262 then 0xc0d0e05 else 0)) else (if k<264 then (if k==263 then 0x58110e11 else 0) else (if k<265 then (if k==264 then 0xe050c01 else 0) else (if k==265 then 0xc053a11 else 0))))) else (if k<271 then (if k<268 then (if k<267 then (if k==266 then 0x8010e05 else 0) else (if k==267 then 0xa0d0801 else 0)) else (if k<269 then (if k==268 then 0xe010a0d else 0) else (if k<270 then (if k==269 then 0x58010c0d else 0) else (if k==270 then 0x3a110c01 else 0)))) else (if k<274 then (if k<272 then (if k==271 then 0xe110c11 else 0) else (if k<273 then (if k==272 then 0xe110801 else 0) else (if k==273 then 0xc110e01 else 0))) else (if k<275 then (if k==274 then 0xe010c11 else 0) else (if k<276 then (if k==275 then 0xe010801 else 0) else (if k==276 then 0x20050a0d else 0)))))) else (if k<288 then (if k<282 then (if k<279 then (if k<278 then (if k==277 then 0x2c110e05 else 0) else (if k==278 then 0x2010e09 else 0)) else (if k<280 then (if k==279 then 0xc110a0d else 0) else (if k<281 then (if k==280 then 0x18110a09 else 0) else (if k==281 then 0x8010a0d else 0)))) else (if k<285 then (if k<283 then (if k==282 then 0x4150e01 else 0) else (if k<284 then (if k==283 then 0xc110801 else 0) else (if k==284 then 0xb400201 else 0))) else (if k<286 then (if k==285 then 0xa090a0d else 0) else (if k<287 then (if k==286 then 0x6150c05 else 0) else (if k==287 then 0xa090c11 else 0))))) else (if k<293 then (if k<290 then (if k<289 then (if k==288 then 0xc610801 else 0) else (if k==289 then 0xa0d0805 else 0)) else (if k<291 then (if k==290 then 0xe010a09 else 0) else (if k<292 then (if k==291 then 0x66000a11 else 0) else (if k==292 then 0xe010c05 else 0)))) else (if k<296 then (if k<294 then (if k==293 then 0x30050801 else 0) else (if k<295 then (if k==294 then 0xc050a0d else 0) else (if k==295 then 0xc110a09 else 0))) else (if k<297 then (if k==296 then 0xe610801 else 0) else (if k<298 then (if k==297 then 0x8010e05 else 0) else (if k==298 then 0xd810800 else 0))))))) else (if k<320 then (if k<309 then (if k<304 then (if k<301 then (if k<300 then (if k==299 then 0x8010c05 else 0) else (if k==300 then 0xc010201 else 0)) else (if k<302 then (if k==301 then 0x5c010e11 else 0) else (if k<303 then (if k==302 then 0xa090c05 else 0) else (if k==303 then 0x1c110c05 else 0)))) else (if k<306 then (if k<305 then (if k==304 then 0xc050a11 else 0) else (if k==305 then 0xa050c05 else 0)) else (if k<307 then (if k==306 then 0x6190e09 else 0) else (if k<308 then (if k==307 then 0xc050e01 else 0) else (if k==308 then 0xc050a09 else 0))))) else (if k<314 then (if k<311 then (if k<310 then (if k==309 then 0x66040a11 else 0) else (if k==310 then 0x4150e11 else 0)) else (if k<312 then (if k==311 then 0xc050801 else 0) else (if k<313 then (if k==312 then 0xa0d0201 else 0) else (if k==313 then 0x2c010e05 else 0)))) else (if k<317 then (if k<315 then (if k==314 then 0xe110c05 else 0) else (if k<316 then (if k==315 then 0x2010a0d else 0) else (if k==316 then 0xc110201 else 0))) else (if k<318 then (if k==317 then 0x58110c0d else 0) else (if k<319 then (if k==318 then 0x58150c0d else 0) else (if k==319 then 0xa050201 else 0)))))) else (if k<331 then (if k<325 then (if k<322 then (if k<321 then (if k==320 then 0x58050c0d else 0) else (if k==321 then 0xe090a11 else 0)) else (if k<323 then (if k==322 then 0xc050e11 else 0) else (if k<324 then (if k==323 then 0xc010801 else 0) else (if k==324 then 0x1c010c05 else 0)))) else (if k<328 then (if k<326 then (if k==325 then 0xa050e09 else 0) else (if k<327 then (if k==326 then 0xa010e09 else 0) else (if k==327 then 0xc110e09 else 0))) else (if k<329 then (if k==328 then 0x8010e09 else 0) else (if k<330 then (if k==329 then 0xc110a11 else 0) else (if k==330 then 0x8010a11 else 0))))) else (if k<336 then (if k<333 then (if k<332 then (if k==331 then 0xe050c05 else 0) else (if k==332 then 0xa050801 else 0)) else (if k<334 then (if k==333 then 0x2010c05 else 0) else (if k<335 then (if k==334 then 0xe010c01 else 0) else (if k==335 then 0x18010a09 else 0)))) else (if k<339 then (if k<337 then (if k==336 then 0xa090c01 else 0) else (if k<338 then (if k==337 then 0x9410201 else 0) else (if k==338 then 0xe090e05 else 0))) else (if k<340 then (if k==339 then 0xc010801 else 0) else (if k<341 then (if k==340 then 0xc110a0d else 0) else (if k==341 then 0x2010c05 else 0))))))))))
def oO (a b:Nat):Nat:=(if a<6 then (if a<5 then (if a==4 then (if b<13 then (if b<10 then (if b==4 then 0x14000 else 0) else (if b==10 then 0x550000000 else 0)) else (if b<18 then (if b==13 then 0xa5 else 0) else (if b==18 then 0x3d4000 else 0))) else 0) else (if a==5 then (if b<50 then (if b<26 then (if b<9 then (if b<6 then (if b<4 then (if b==0 then 0x1440000000 else 0) else (if b==4 then 0x184 else 0)) else (if b<7 then (if b==6 then 0x710000 else 0) else (if b==7 then 0x2040000000 else 0))) else (if b<19 then (if b<12 then (if b==9 then 0xa10244 else 0) else (if b==12 then 0x2c4 else 0)) else (if b<22 then (if b==19 then 0xd10304 else 0) else (if b<24 then (if b==22 then 0x384 else 0) else (if b==24 then 0x10103c4 else 0))))) else (if b<34 then (if b<32 then (if b<27 then (if b==26 then 0x1110000 else 0) else (if b==27 then 0x1210000 else 0)) else (if b<33 then (if b==32 then 0x4c4 else 0) else (if b==33 then 0x1410000 else 0))) else (if b<41 then (if b<40 then (if b==34 then 0x5840000544 else 0) else (if b==40 then 0x1710000 else 0)) else (if b<44 then (if b==41 then 0x604 else 0) else (if b<45 then (if b==44 then 0x6440000000 else 0) else (if b==45 then 0x1a10000 else 0)))))) else (if b<67 then (if b<57 then (if b<54 then (if b<53 then (if b==50 then 0x1b10000 else 0) else (if b==53 then 0x7440000704 else 0)) else (if b<55 then (if b==54 then 0x1f10784 else 0) else (if b==55 then 0x8040000000 else 0))) else (if b<61 then (if b<58 then (if b==57 then 0x844 else 0) else (if b==58 then 0x8c42210000 else 0)) else (if b<62 then (if b==61 then 0x9040000000 else 0) else (if b<66 then (if b==62 then 0x2c4 else 0) else (if b==66 then 0x9840000944 else 0))))) else (if b<74 then (if b<69 then (if b<68 then (if b==67 then 0x9c40000000 else 0) else (if b==68 then 0xa04 else 0)) else (if b<71 then (if b==69 then 0x2910000 else 0) else (if b==71 then 0xa84 else 0))) else (if b<78 then (if b<75 then (if b==74 then 0x810000 else 0) else (if b==75 then 0x2c10ac4 else 0)) else (if b<79 then (if b==78 then 0xb44 else 0) else (if b<80 then (if b==79 then 0xb840000000 else 0) else (if b==80 then 0xbc40000000 else 0))))))) else 0)) else (if a<7 then (if a==6 then (if b<49 then (if b<23 then (if b<11 then (if b<6 then (if b<2 then (if b<1 then (if b==0 then 0x30ccc03 else 0) else (if b==1 then 0xc63 else 0)) else (if b<3 then (if b==2 then 0xcc30000c93 else 0) else (if b<5 then (if b==3 then 0x33cc000 else 0) else (if b==5 then 0xd83354cd23 else 0)))) else (if b<8 then (if b<7 then (if b==6 then 0xdb3 else 0) else (if b==7 then 0x384cde3 else 0)) else (if b<9 then (if b==8 then 0x390c000 else 0) else (if b<10 then (if b==9 then 0xe730000000 else 0) else (if b==10 then 0xea30000000 else 0))))) else (if b<16 then (if b<13 then (if b<12 then (if b==11 then 0xf033b4c000 else 0) else (if b==12 then 0xf633ccc000 else 0)) else (if b<14 then (if b==13 then 0x3e4c000 else 0) else (if b<15 then (if b==14 then 0x3f0c000 else 0) else (if b==15 then 0xff3 else 0)))) else (if b<20 then (if b<17 then (if b==16 then 0x10230000000 else 0) else (if b<19 then (if b==17 then 0x10530000000 else 0) else (if b==19 then 0x420c000 else 0))) else (if b<21 then (if b==20 then 0x10b30000000 else 0) else (if b<22 then (if b==21 then 0x111300010e3 else 0) else (if b==22 then 0x11430000000 else 0)))))) else (if b<35 then (if b<28 then (if b<25 then (if b<24 then (if b==23 then 0x1173 else 0) else (if b==24 then 0x11d300011a3 else 0)) else (if b<26 then (if b==25 then 0x48cd203 else 0) else (if b<27 then (if b==26 then 0x1293498c000 else 0) else (if b==27 then 0x10534b0c000 else 0)))) else (if b<32 then (if b<30 then (if b==28 then 0x132300012f3 else 0) else (if b==30 then 0x13534d4c000 else 0)) else (if b<33 then (if b==32 then 0x1383 else 0) else (if b<34 then (if b==33 then 0x13e34ecc000 else 0) else (if b==34 then 0x510d413 else 0))))) else (if b<41 then (if b<37 then (if b<36 then (if b==35 then 0x51cc000 else 0) else (if b==36 then 0x534d4a3 else 0)) else (if b<38 then (if b==37 then 0x1503 else 0) else (if b<40 then (if b==38 then 0x54cc000 else 0) else (if b==40 then 0x15930001563 else 0)))) else (if b<45 then (if b<42 then (if b==41 then 0x14730000000 else 0) else (if b<43 then (if b==42 then 0x570c000 else 0) else (if b==43 then 0x162300015f3 else 0))) else (if b<46 then (if b==45 then 0x1683594d653 else 0) else (if b<47 then (if b==46 then 0x16b30000000 else 0) else (if b==47 then 0x3d8c000 else 0))))))) else (if b<75 then (if b<61 then (if b<55 then (if b<51 then (if b<50 then (if b==49 then 0x5b8c000 else 0) else (if b==50 then 0x1713594c000 else 0)) else (if b<53 then (if b==51 then 0x17735d0c000 else 0) else (if b<54 then (if b==53 then 0x17d35e8d7a3 else 0) else (if b==54 then 0x1803600c000 else 0)))) else (if b<57 then (if b<56 then (if b==55 then 0x618d833 else 0) else (if b==56 then 0x18c34d4d893 else 0)) else (if b<58 then (if b==57 then 0x192363cc000 else 0) else (if b<59 then (if b==58 then 0x19830001953 else 0) else (if b==59 then 0x19b3 else 0))))) else (if b<69 then (if b<65 then (if b<62 then (if b==61 then 0x1a13684d9e3 else 0) else (if b==62 then 0x690c000 else 0)) else (if b<67 then (if b==65 then 0x1a730000000 else 0) else (if b<68 then (if b==67 then 0x1ad30001aa3 else 0) else (if b==68 then 0x6c0c000 else 0)))) else (if b<72 then (if b<70 then (if b==69 then 0x1b330000000 else 0) else (if b<71 then (if b==70 then 0x684db63 else 0) else (if b==71 then 0x1b930000000 else 0))) else (if b<73 then (if b==72 then 0x15f30000000 else 0) else (if b<74 then (if b==73 then 0x1bf30001bc3 else 0) else (if b==74 then 0x708c000 else 0)))))) else (if b<88 then (if b<80 then (if b<77 then (if b<76 then (if b==75 then 0x1c530000000 else 0) else (if b==76 then 0x1ce372cdc83 else 0)) else (if b<78 then (if b==77 then 0x1d43744c000 else 0) else (if b<79 then (if b==78 then 0x17430001d73 else 0) else (if b==79 then 0x774dda3 else 0)))) else (if b<85 then (if b<81 then (if b==80 then 0x1e03780c000 else 0) else (if b<83 then (if b==81 then 0x1e63798de33 else 0) else (if b==83 then 0x498c000 else 0))) else (if b<86 then (if b==85 then 0x618c000 else 0) else (if b<87 then (if b==86 then 0x1ef37b0de93 else 0) else (if b==87 then 0x1e630000000 else 0))))) else (if b<93 then (if b<90 then (if b<89 then (if b==88 then 0x7c8de63 else 0) else (if b==89 then 0x1f530000000 else 0)) else (if b<91 then (if b==90 then 0xe437e0c000 else 0) else (if b<92 then (if b==91 then 0x1fb30000000 else 0) else (if b==92 then 0x804dfe3 else 0)))) else (if b<96 then (if b<94 then (if b==93 then 0x207381ce043 else 0) else (if b<95 then (if b==94 then 0x20a3 else 0) else (if b==95 then 0x834c000 else 0))) else (if b<97 then (if b==96 then 0x840d443 else 0) else (if b<98 then (if b==97 then 0x84cc000 else 0) else (if b==98 then 0x1263 else 0)))))))) else 0) else (if a<8 then (if a==7 then (if b<21 then (if b<10 then (if b<5 then (if b<2 then (if b<1 then (if b==0 then 0x21820002162 else 0) else (if b==1 then 0x21c2868a182 else 0)) else (if b<3 then (if b==2 then 0x22028788000 else 0) else (if b<4 then (if b==3 then 0x2242888a202 else 0) else (if b==4 then 0x22828988000 else 0)))) else (if b<7 then (if b<6 then (if b==5 then 0x8b0a2a2 else 0) else (if b==6 then 0x22e20000000 else 0)) else (if b<8 then (if b==7 then 0x8c8a302 else 0) else (if b<9 then (if b==8 then 0x23828d8a342 else 0) else (if b==9 then 0x8e88000 else 0))))) else (if b<15 then (if b<12 then (if b<11 then (if b==10 then 0x24028f8a3c2 else 0) else (if b==11 then 0x2442908a402 else 0)) else (if b<13 then (if b==12 then 0x918a442 else 0) else (if b<14 then (if b==13 then 0x2482 else 0) else (if b==14 then 0x24c200024a2 else 0)))) else (if b<18 then (if b<16 then (if b==15 then 0x250200024e2 else 0) else (if b<17 then (if b==16 then 0x948a502 else 0) else (if b==17 then 0x25629508000 else 0))) else (if b<19 then (if b==18 then 0x25c2968a582 else 0) else (if b<20 then (if b==19 then 0x260200025e2 else 0) else (if b==20 then 0x21e2988a4c2 else 0)))))) else (if b<31 then (if b<26 then (if b<23 then (if b<22 then (if b==21 then 0x26620002642 else 0) else (if b==22 then 0x26a29a0a662 else 0)) else (if b<24 then (if b==23 then 0x9b0a4c2 else 0) else (if b<25 then (if b==24 then 0x26e20000000 else 0) else (if b==25 then 0x9c08000 else 0)))) else (if b<28 then (if b<27 then (if b==26 then 0x27229a0a402 else 0) else (if b==27 then 0x27629d08000 else 0)) else (if b<29 then (if b==28 then 0x27a29e0a682 else 0) else (if b<30 then (if b==29 then 0x27c20000000 else 0) else (if b==30 then 0x2822a00a7e2 else 0))))) else (if b<36 then (if b<33 then (if b<32 then (if b==31 then 0xa18a842 else 0) else (if b==32 then 0x28a20002882 else 0)) else (if b<34 then (if b==33 then 0x2902a38a8c2 else 0) else (if b<35 then (if b==34 then 0x2942a488000 else 0) else (if b==35 then 0x2962858a162 else 0)))) else (if b<39 then (if b<37 then (if b==36 then 0x29a20002982 else 0) else (if b<38 then (if b==37 then 0x29c20000000 else 0) else (if b==38 then 0x2322a788000 else 0))) else (if b<40 then (if b==39 then 0x2322 else 0) else (if b<41 then (if b==40 then 0xa80aa02 else 0) else (if b==41 then 0xa888000 else 0))))))) else 0) else (if a==8 then (if b<3 then (if b<1 then (if b==0 then 0x2a51a904000 else 0) else (if b<2 then (if b==1 then 0x2a71a986a61 else 0) else (if b==2 then 0x2a810002a71 else 0))) else (if b<4 then (if b==3 then 0xaa04000 else 0) else (if b<5 then (if b==4 then 0xa986a91 else 0) else (if b==5 then 0x2ab10002aa1 else 0)))) else 0))))
def PO:=mkPO wAt oP oO 16 7 127 14
def pmB (a b:Nat):Nat:=(if a<7 then (if a<5 then (if a==4 then (if b<19 then (if b<16 then (if b==6 then 0x40 else 0) else (if b==16 then 0x1 else 0)) else (if b<27 then (if b==19 then 0x40 else 0) else (if b==27 then 0x40 else 0))) else 0) else (if a<6 then (if a==5 then (if b<75 then (if b<36 then (if b<14 then (if b<9 then (if b<6 then (if b==1 then 0x2 else 0) else (if b==6 then 0x3 else 0)) else (if b<11 then (if b==9 then 0x40 else 0) else (if b<13 then (if b==11 then 0x40 else 0) else (if b==13 then 0x40 else 0)))) else (if b<28 then (if b<18 then (if b==14 then 0x1 else 0) else (if b==18 then 0x1 else 0)) else (if b<29 then (if b==28 then 0x80 else 0) else (if b<33 then (if b==29 then 0x2 else 0) else (if b==33 then 0x2 else 0))))) else (if b<51 then (if b<41 then (if b<39 then (if b==36 then 0x81 else 0) else (if b==39 then 0x40 else 0)) else (if b<48 then (if b==41 then 0x1 else 0) else (if b<50 then (if b==48 then 0x1 else 0) else (if b==50 then 0xa else 0)))) else (if b<61 then (if b<52 then (if b==51 then 0xc else 0) else (if b<60 then (if b==52 then 0x1 else 0) else (if b==60 then 0x100 else 0))) else (if b<67 then (if b==61 then 0x40 else 0) else (if b<68 then (if b==67 then 0x1 else 0) else (if b==68 then 0x1 else 0)))))) else (if b<100 then (if b<85 then (if b<80 then (if b<79 then (if b==75 then 0x80 else 0) else (if b==79 then 0x80 else 0)) else (if b<81 then (if b==80 then 0x40 else 0) else (if b<83 then (if b==81 then 0x42 else 0) else (if b==83 then 0x40 else 0)))) else (if b<92 then (if b<87 then (if b==85 then 0x100 else 0) else (if b<88 then (if b==87 then 0x80 else 0) else (if b==88 then 0x2 else 0))) else (if b<93 then (if b==92 then 0x80 else 0) else (if b<99 then (if b==93 then 0x1 else 0) else (if b==99 then 0x3 else 0))))) else (if b<111 then (if b<102 then (if b<101 then (if b==100 then 0x1 else 0) else (if b==101 then 0x80 else 0)) else (if b<104 then (if b==102 then 0x1 else 0) else (if b<106 then (if b==104 then 0x4 else 0) else (if b==106 then 0x40 else 0)))) else (if b<117 then (if b<112 then (if b==111 then 0x40 else 0) else (if b<113 then (if b==112 then 0x40 else 0) else (if b==113 then 0x1 else 0))) else (if b<119 then (if b==117 then 0x2 else 0) else (if b<121 then (if b==119 then 0x40 else 0) else (if b==121 then 0x4 else 0))))))) else 0) else (if a==6 then (if b<75 then (if b<37 then (if b<17 then (if b<8 then (if b<4 then (if b<1 then (if b==0 then 0x81 else 0) else (if b<3 then (if b==1 then 0x240 else 0) else (if b==3 then 0x1 else 0))) else (if b<5 then (if b==4 then 0x6 else 0) else (if b<7 then (if b==5 then 0x1 else 0) else (if b==7 then 0x100 else 0)))) else (if b<11 then (if b<9 then (if b==8 then 0x42 else 0) else (if b<10 then (if b==9 then 0x1 else 0) else (if b==10 then 0x380 else 0))) else (if b<14 then (if b<12 then (if b==11 then 0x4 else 0) else (if b==12 then 0xa0 else 0)) else (if b<16 then (if b==14 then 0x100 else 0) else (if b==16 then 0x5 else 0))))) else (if b<25 then (if b<20 then (if b<18 then (if b==17 then 0x44 else 0) else (if b<19 then (if b==18 then 0x180 else 0) else (if b==19 then 0x3 else 0))) else (if b<21 then (if b==20 then 0xa else 0) else (if b<22 then (if b==21 then 0x1c0 else 0) else (if b==22 then 0x140 else 0)))) else (if b<31 then (if b<26 then (if b==25 then 0xd else 0) else (if b<29 then (if b==26 then 0x180 else 0) else (if b==29 then 0x3 else 0))) else (if b<34 then (if b<32 then (if b==31 then 0x104 else 0) else (if b==32 then 0x3c0 else 0)) else (if b<36 then (if b==34 then 0x304 else 0) else (if b==36 then 0x2 else 0)))))) else (if b<54 then (if b<43 then (if b<40 then (if b<38 then (if b==37 then 0x42 else 0) else (if b<39 then (if b==38 then 0x1 else 0) else (if b==39 then 0xc0 else 0))) else (if b<41 then (if b==40 then 0x2 else 0) else (if b<42 then (if b==41 then 0x104 else 0) else (if b==42 then 0x2 else 0)))) else (if b<48 then (if b<45 then (if b==43 then 0x4 else 0) else (if b<46 then (if b==45 then 0xc0 else 0) else (if b==46 then 0x1 else 0))) else (if b<51 then (if b<50 then (if b==48 then 0x1 else 0) else (if b==50 then 0x83 else 0)) else (if b<53 then (if b==51 then 0x41 else 0) else (if b==53 then 0x7 else 0))))) else (if b<64 then (if b<60 then (if b<55 then (if b==54 then 0x41 else 0) else (if b<57 then (if b==55 then 0x40 else 0) else (if b==57 then 0xc0 else 0))) else (if b<62 then (if b<61 then (if b==60 then 0x1 else 0) else (if b==61 then 0x3 else 0)) else (if b<63 then (if b==62 then 0x100 else 0) else (if b==63 then 0x80 else 0)))) else (if b<68 then (if b<65 then (if b==64 then 0x2c0 else 0) else (if b<67 then (if b==65 then 0xc0 else 0) else (if b==67 then 0xc0 else 0))) else (if b<71 then (if b<70 then (if b==68 then 0x41 else 0) else (if b==70 then 0x8 else 0)) else (if b<74 then (if b==71 then 0x1 else 0) else (if b==74 then 0x4 else 0))))))) else (if b<114 then (if b<91 then (if b<82 then (if b<79 then (if b<76 then (if b==75 then 0x40 else 0) else (if b<77 then (if b==76 then 0x1 else 0) else (if b==77 then 0x105 else 0))) else (if b<80 then (if b==79 then 0x40 else 0) else (if b<81 then (if b==80 then 0x81 else 0) else (if b==81 then 0x80 else 0)))) else (if b<85 then (if b<83 then (if b==82 then 0x81 else 0) else (if b<84 then (if b==83 then 0x1a else 0) else (if b==84 then 0x44 else 0))) else (if b<87 then (if b<86 then (if b==85 then 0x1 else 0) else (if b==86 then 0x102 else 0)) else (if b<88 then (if b==87 then 0xa else 0) else (if b==88 then 0x202 else 0))))) else (if b<104 then (if b<98 then (if b<92 then (if b==91 then 0xc0 else 0) else (if b<93 then (if b==92 then 0x43 else 0) else (if b==93 then 0x80 else 0))) else (if b<101 then (if b<100 then (if b==98 then 0x2c0 else 0) else (if b==100 then 0x40 else 0)) else (if b<102 then (if b==101 then 0x200 else 0) else (if b==102 then 0x80 else 0)))) else (if b<109 then (if b<105 then (if b==104 then 0x40 else 0) else (if b<107 then (if b==105 then 0x41 else 0) else (if b==107 then 0x100 else 0))) else (if b<111 then (if b<110 then (if b==109 then 0x88 else 0) else (if b==110 then 0x200 else 0)) else (if b<113 then (if b==111 then 0x40 else 0) else (if b==113 then 0x80 else 0)))))) else (if b<131 then (if b<120 then (if b<117 then (if b<115 then (if b==114 then 0x42 else 0) else (if b<116 then (if b==115 then 0x2 else 0) else (if b==116 then 0x42 else 0))) else (if b<118 then (if b==117 then 0x2 else 0) else (if b<119 then (if b==118 then 0x101 else 0) else (if b==119 then 0x4 else 0)))) else (if b<125 then (if b<121 then (if b==120 then 0x40 else 0) else (if b<122 then (if b==121 then 0x302 else 0) else (if b==122 then 0x15b else 0))) else (if b<129 then (if b<128 then (if b==125 then 0x3 else 0) else (if b==128 then 0x8 else 0)) else (if b<130 then (if b==129 then 0x81 else 0) else (if b==130 then 0x5 else 0))))) else (if b<139 then (if b<135 then (if b<132 then (if b==131 then 0x340 else 0) else (if b<134 then (if b==132 then 0x104 else 0) else (if b==134 then 0x100 else 0))) else (if b<137 then (if b<136 then (if b==135 then 0x100 else 0) else (if b==136 then 0x3 else 0)) else (if b<138 then (if b==137 then 0x80 else 0) else (if b==138 then 0x106 else 0)))) else (if b<143 then (if b<140 then (if b==139 then 0xc0 else 0) else (if b<141 then (if b==140 then 0x105 else 0) else (if b==141 then 0x1 else 0))) else (if b<146 then (if b<144 then (if b==143 then 0x2 else 0) else (if b==144 then 0x41 else 0)) else (if b<147 then (if b==146 then 0x3 else 0) else (if b==147 then 0x3 else 0)))))))) else 0))) else (if a<8 then (if a==7 then (if b<30 then (if b<14 then (if b<7 then (if b<3 then (if b<1 then (if b==0 then 0xb else 0) else (if b<2 then (if b==1 then 0x10d else 0) else (if b==2 then 0x42 else 0))) else (if b<5 then (if b<4 then (if b==3 then 0x1c0 else 0) else (if b==4 then 0x83 else 0)) else (if b<6 then (if b==5 then 0x43 else 0) else (if b==6 then 0x80 else 0)))) else (if b<10 then (if b<8 then (if b==7 then 0x86 else 0) else (if b<9 then (if b==8 then 0xf else 0) else (if b==9 then 0x4 else 0))) else (if b<12 then (if b<11 then (if b==10 then 0x45 else 0) else (if b==11 then 0x4 else 0)) else (if b<13 then (if b==12 then 0x47 else 0) else (if b==13 then 0xf else 0))))) else (if b<21 then (if b<17 then (if b<15 then (if b==14 then 0x7 else 0) else (if b<16 then (if b==15 then 0x1cf else 0) else (if b==16 then 0x43 else 0))) else (if b<19 then (if b<18 then (if b==17 then 0x1c8 else 0) else (if b==18 then 0x104 else 0)) else (if b<20 then (if b==19 then 0x2c0 else 0) else (if b==20 then 0x200 else 0)))) else (if b<26 then (if b<23 then (if b<22 then (if b==21 then 0x8 else 0) else (if b==22 then 0x14c else 0)) else (if b<24 then (if b==23 then 0xc0 else 0) else (if b==24 then 0x2c3 else 0))) else (if b<28 then (if b<27 then (if b==26 then 0x201 else 0) else (if b==27 then 0x81 else 0)) else (if b<29 then (if b==28 then 0x5e else 0) else (if b==29 then 0x100 else 0)))))) else (if b<46 then (if b<38 then (if b<33 then (if b<31 then (if b==30 then 0x11f else 0) else (if b<32 then (if b==31 then 0x3c3 else 0) else (if b==32 then 0x7c0 else 0))) else (if b<35 then (if b<34 then (if b==33 then 0x307 else 0) else (if b==34 then 0x3c4 else 0)) else (if b<37 then (if b==35 then 0x7 else 0) else (if b==37 then 0xf else 0)))) else (if b<42 then (if b<40 then (if b<39 then (if b==38 then 0xf else 0) else (if b==39 then 0x7c1 else 0)) else (if b<41 then (if b==40 then 0xb else 0) else (if b==41 then 0x102 else 0))) else (if b<44 then (if b<43 then (if b==42 then 0x4e else 0) else (if b==43 then 0x3 else 0)) else (if b<45 then (if b==44 then 0x80 else 0) else (if b==45 then 0x84 else 0))))) else (if b<53 then (if b<49 then (if b<47 then (if b==46 then 0x1c4 else 0) else (if b<48 then (if b==47 then 0x3 else 0) else (if b==48 then 0xf else 0))) else (if b<51 then (if b<50 then (if b==49 then 0x10c else 0) else (if b==50 then 0x1c7 else 0)) else (if b<52 then (if b==51 then 0x100 else 0) else (if b==52 then 0x2c4 else 0)))) else (if b<57 then (if b<55 then (if b<54 then (if b==53 then 0x7c7 else 0) else (if b==54 then 0x8 else 0)) else (if b<56 then (if b==55 then 0x7 else 0) else (if b==56 then 0xc0 else 0))) else (if b<60 then (if b<58 then (if b==57 then 0x40 else 0) else (if b==58 then 0x10f else 0)) else (if b<62 then (if b==60 then 0x18b else 0) else (if b==62 then 0x8 else 0))))))) else 0) else (if a<9 then (if a==8 then (if b<4 then (if b<2 then (if b<1 then (if b==0 then 0x3c0 else 0) else (if b==1 then 0x3cf else 0)) else (if b<3 then (if b==2 then 0x3c7 else 0) else (if b==3 then 0x107 else 0))) else (if b<6 then (if b<5 then (if b==4 then 0x30f else 0) else (if b==5 then 0x10f else 0)) else (if b<7 then (if b==6 then 0x3c7 else 0) else (if b<8 then (if b==7 then 0x7c0 else 0) else (if b==8 then 0x3c8 else 0))))) else 0) else (if a==9 then (if b==0 then 0xf else 0) else 0))))
def PM (s j:Nat):=fld (pmB s (j/2)) 6 (j%2)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_396 7 roots_396 ops++addP pm 1 dom_337 7 roots_337 ops++addP pm 2 dom_585 7 roots_585 ops++addP pm 3 dom_428 6 roots_428 ops++addP pm 4 dom_431 6 roots_431 ops++addP pm 5 dom_434 5 roots_434 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD false dom_635 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_396 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_337 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_585 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_428 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_431 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_434 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_396 7 s (0,roots_396.map (·&&&dom_396)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD false dom_635 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_396 h
def symsG:List (List (Nat×Nat)):=[[(0x2008,1),(0x18000,5),(0x40000,6),(0x80000,4)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_635==dom_635)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD false dom_635 gM v ys):RunD false dom_635 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_635 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_c2 : ∀ i, 64 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 64 = true)
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := (range_split z4_c0 z4_c1)
private theorem z4 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := (range_split z4_m0_0 z4_c2)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_c7 : ∀ i, 224 ≤ i → i < 247 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 224 = true)
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split z5_c0 z5_c1)
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := (range_split z5_c2 z5_c3)
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := (range_split z5_c4 z5_c5)
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 247 → Z 5 i = true := (range_split z5_c6 z5_c7)
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := (range_split z5_m0_0 z5_m0_1)
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 247 → Z 5 i = true := (range_split z5_m0_2 z5_m0_3)
private theorem z5 : ∀ i, 0 ≤ i → i < 247 → Z 5 i = true := (range_split z5_m1_0 z5_m1_1)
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
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7_c3 : ∀ i, 96 ≤ i → i < 125 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 29 96 = true)
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := (range_split z7_c0 z7_c1)
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 125 → Z 7 i = true := (range_split z7_c2 z7_c3)
private theorem z7 : ∀ i, 0 ≤ i → i < 125 → Z 7 i = true := (range_split z7_m0_0 z7_m0_1)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 19 0 = true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_635 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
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
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD false dom_635 gM s xsM):False:=by
  have hmin:7≤s:=by have hl:=run_len h;change 8≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower false dom_635 roots_635 goal_635 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_635
theorem lowS_635:Lower false dom_635 roots_635 goal_635 10:=S_635.noCircuit
def isoMvS_640:List (Nat×Nat):=[(0x1,2),(0x1a,4),(0x9,6),(0x9,1)]
theorem lowS_640:Lower false dom_640 roots_640 goal_640 10:=lower_iso_b isoMvS_640 (by decide +kernel) lowS_635
theorem lowS_660:Lower false dom_660 roots_660 goal_660 11:=lower_slice_b [(0x1b,16,1)] (by decide +kernel) lowS_640
theorem lowS_663:Lower false dom_663 roots_663 goal_663 12:=lower_slice_b [(0x421084,13,12)] (by decide +kernel) lowS_660
end PEqualNP.Outside.L_meta_64173

theorem PEqualNP.Outside.L_meta_64173 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127938 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_64173.side5_not_rep PEqualNP.Outside.L_meta_64173.lowS_663
