import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_94820__k10_aux

namespace Donor_aux
namespace Value75404
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 256 - 1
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
theorem avail_mono {d:Nat} {bank:List Nat} {w:Nat} (h : Avail false d bank w) :
    Avail true d bank w:=by
  rcases h with h | h | ⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · contradiction
theorem reach_up {d:Nat} {roots:List Nat} {p bank} (h:NatReach false d roots p bank) :
    NatReach true d roots p bank:=by
  induction p generalizing bank with
  | zero=>exact h
  | succ p ih =>
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=h
    have hop' : allowedB true op = true:=by
      rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩ <;> first | decide | contradiction
    exact ⟨b,a,c,op,hop',rfl,ih hrb,avail_mono ha,avail_mono hc⟩
theorem lower_down {d:Nat} {roots:List Nat} {T L:Nat} (h : Lower true d roots T L) :
    Lower false d roots T L:=fun p bank hr ha=>h p bank (reach_up hr) (avail_mono ha)
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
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
  cases b <;> simp [kept,List.countP_cons] <;> split <;> omega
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
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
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
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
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
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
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
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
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
theorem lower_slice {u:Bool} {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB u dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower u dSub rootsSub TSub L) :
    Lower u d roots T (L + singles.length):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by
      rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail u dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff u _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail u dSub next TSub:=avail_of_eq (by
    rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essOK,pairOK,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_count {u:Bool} {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower u d roots T (singles.length - 1):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essOK,pairOK,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
def stepOp (u:Bool) (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB u g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availB u d st.2 om then st
    else if availB u d st.2 g.2.1&&availB u d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (u:Bool) (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp u d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem avail_of_availB_pool {u:Bool} {d:Nat} (hd : d&&&mask256 = d)
    {bank pool:List Nat} (hsup : ∀ v ∈ pool,Avail u d bank v) {w:Nat}
    (hb : availB u d pool w = true) : Avail u d bank w:=by
  rcases (availB_iff u d pool w).1 hb with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl hc
  · exact avail_of_eq he (hsup v hv)
  · have hneg:=avail_neg hd (hsup v hv)
    have he' : negD d v&&&d = w&&&d:=by
      rw [← negD_mask,he,negD_invol hd,Nat.and_assoc,Nat.and_self]
    exact avail_of_eq he' hneg
theorem stepOp_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach u d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail u d bank v) :
    ∃ bank',NatReach u d roots (stepOp u d st g).1 bank' ∧ ∀ v ∈ (stepOp u d st g).2,Avail u d bank' v:=by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availB_pool hd hsup hab.1
        have hb:=avail_of_availB_pool hd hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩)
        · exact avail_cons _ _ (hsup v hv)
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots:List Nat}
    (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach u d roots st.1 bank → (∀ v ∈ st.2,Avail u d bank v) →
      ∃ bank',NatReach u d roots (runOps u d st ops).1 bank' ∧ ∀ v ∈ (runOps u d st ops).2,Avail u d bank' v:=by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound hd st g hr hsup
    exact ih (stepOp u d st g) bank1 hr1 hsup1
def checkPool (u:Bool) (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availB u dSub st.2)
theorem checkPool_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach u dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail u dSub bank v)
    (hchk : checkPool u dSub LSub s st ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail u dSub bank w:=fun w hw =>
    avail_of_availB_pool hdSub hsb (List.all_eq_true.1 hall w hw)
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
theorem cpcs {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPool u dSub LSub s (stepOp u dSub (runOps u dSub (0,rootsSub) ops) g) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub,Avail u dSub rootsSub v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
  obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound hv.1.1.1 ops (0,rootsSub) rootsSub rfl hsup0
  obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound hv.1.1.1 _ g hr1 hsup1
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
theorem checkRootSub_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (hchk : checkPool u dSub LSub s (0,rootsSub) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub) rootsSub rfl (fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)) hchk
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
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2,hp.2] at heq; contradiction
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
def value6 (a b c d e f:Bool):Nat :=
  let x:=b.toNat + c.toNat
  let y:=(!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m:Bool,
    value6 (a&&g) (b&&h) (c&&i) (d&&j) (e&&l) (f&&m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m:Bool,
    value6 (a||g) (b||h) (c||i) (d||j) (e||l) (f||m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem score_bound {d y s ws} (h : RunD false d y s ws) (hl : ws.length = s + 1)
    (v:Nat → Nat) (hand : ∀ a b,v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b,v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | two op ka kb hop _ _ _ h ih =>
    have hh:=run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih':=ih (by simp [kept]; omega)
    rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩
    · simp only [opD,beq_self_eq_true,ite_true,kept,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hand]; exact ih'
    · simp only [opD,beq_self_eq_true,ite_true,ite_false,kept,Bool.false_eq_true,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hor]; exact ih'
    · contradiction
    · contradiction
def eval6 (a b c d e f v:Nat):=value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem eval6_bound {dm y s ws} (h : RunD false dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f:Nat)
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
def sumBelow (v:Nat → Nat):List Nat → Nat → Bool
  | [],n=>n != 0
  | w :: ws,n=>decide (v w < n)&&sumBelow v ws (n - v w)
theorem sumBelow_iff (v:Nat → Nat) (ws:List Nat) (n:Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n:=by
  induction ws generalizing n with
  | nil=>simp [sumBelow]
  | cons w ws ih=>rw [sumBelow,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]; omega
def scoreCheck (dm y s:Nat) (ws:List Nat) (code:Nat):Bool :=
  let a:=code&&&255
  let b:=(code >>> 8)&&&255
  let c:=(code >>> 16)&&&255
  let d:=(code >>> 24)&&&255
  let e:=(code >>> 32)&&&255
  let f:=(code >>> 40)&&&255
  dm.testBit a&&dm.testBit b&&dm.testBit c&&dm.testBit d&&dm.testBit e&&dm.testBit f &&
    ws.length==s + 1&&sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem scoreCheck_no {dm y s ws} (h : RunD false dm y s ws) (code:Nat) :
    scoreCheck dm y s ws code = false:=by
  unfold scoreCheck
  by_cases hok : dm.testBit (code&&&255) = true ∧ dm.testBit ((code >>> 8)&&&255) = true ∧
      dm.testBit ((code >>> 16)&&&255) = true ∧ dm.testBit ((code >>> 24)&&&255) = true ∧
      dm.testBit ((code >>> 32)&&&255) = true ∧ dm.testBit ((code >>> 40)&&&255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha,hb,hc,hd,he,hf,hl⟩:=hok
    simp only [ha,hb,hc,hd,he,hf,hl,beq_self_eq_true,Bool.true_and]
    by_contra hbad
    have hsum:=(sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht:=Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1,ht.1.1.1.1.1.1.2,ht.1.1.1.1.1.2,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2⟩
def scr (u:Bool) (dm y s:Nat) (pool:List Nat) (zs:List Nat):Bool :=
  !u&&zs.length==s + 1&&pool.any (scoreCheck dm y s zs)
theorem scr_no {u:Bool} {dm y s:Nat} (pool:List Nat) {zs:List Nat}
    (h : RunD u dm y s zs) : scr u dm y s pool zs = false:=by
  cases u with
  | true=>simp [scr]
  | false =>
    unfold scr; simp only [Bool.not_false,Bool.true_and]
    rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
    intro x _; rw [scoreCheck_no h x]; simp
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
  (T >>> (w * i))&&&(if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let x:=(((w&&&4294967295)^^^seed) * 2654435761 +
            (((w >>> 32)&&&4294967295)^^^seed) * 2246822519 +
            (((w >>> 64)&&&4294967295)^^^seed) * 3266489917 +
            (((w >>> 96)&&&4294967295)^^^seed) * 668265263 +
            (((w >>> 128)&&&4294967295)^^^seed) * 374761393 +
            (((w >>> 160)&&&4294967295)^^^seed) * 1274126177 +
            (((w >>> 192)&&&4294967295)^^^seed) * 2869860233 +
            (((w >>> 224)&&&4294967295)^^^seed) * 1640531527)&&&4294967295
  let y:=((x^^^(x >>> 16)) * 2246822519)&&&4294967295
  ((y^^^(y >>> 13)) * 3266489917)&&&4294967295
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&4294967295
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
def bar (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(scr u dm Y s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
    | p :: ps =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          !((p :: ps).any fun e=>checkPool u e.1 e.2.1 s (stepOp u e.1 e.2.2 g) zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {u:Bool} {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&roots.all (fun r=>!r.testBit 0) &&
             !(isConstB d T)&&(roots.map (·&&&d)).Nodup &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → unorientedCov pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD u d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower u d roots T L:=by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hinit
  obtain ⟨⟨⟨⟨⟨⟨hd,hd0⟩,hT0⟩,hR0⟩,hncb⟩,hnd_xs⟩,hpairs⟩:=hinit
  have hnd_xs' : (roots.map (·&&&d)).Nodup:=by simpa using hnd_xs
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=unorientedCov_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem barP_eq (u:Bool) (dm Y mp:Nat) (SD S N htAt idxH ori seed pool mkPools s i) :
    barP u dm Y mp SD S N htAt idxH ori seed pool mkPools s i =
      bar u dm Y mp SD S N htAt idxH ori seed pool
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool u e.1 e.2.1 (s' - 1) (stepOp u e.1 e.2.2 g) zs) s i:=by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {u:Bool} {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed pool mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD u dm (T&&&dm) v ys → RunD u dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD u dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar u dm (T&&&dm) mp SD S N htAt idxH ori seed pool mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD u dm (T&&&dm) s (S s i):=by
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
        coversP u pairs zs&&!(scr u dm (T&&&dm) s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD u dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,scr_no pool hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq u hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD u (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr u dm (T&&&dm) s pool zs')&&!(mkCut (s + 1) i g zs') &&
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
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 256)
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
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 256)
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
theorem countP_not_lt {gs:List Gate} {g : Gate} (hg : g ∈ gs) (hn : isNotGate g = true) :
    gs.countP (fun x=>!isNotGate x) + 1 ≤ gs.length:=by
  induction gs with
  | nil=>simp at hg
  | cons x xs ih =>
    rw [List.countP_cons,List.length_cons]
    rcases List.mem_cons.1 hg with rfl | hxs
    · simp only [hn,Bool.not_true,Bool.false_eq_true,ite_false]
      have:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=xs); omega
    · have:=ih hxs; cases hb : !isNotGate x <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] <;> omega

end Value75404

namespace Value75404

private def takeFalse (t w : Nat) : Nat := t ^^^ (t &&& w)

private theorem takeFalse_bit (t w i : Nat) :
    (takeFalse t w).testBit i = (t.testBit i && !w.testBit i) := by
  rw [takeFalse, Nat.testBit_xor, Nat.testBit_and]
  cases t.testBit i <;> cases w.testBit i <;> rfl

private def mixes (p n : Nat) : List Nat → Bool
  | [] => (p != 0) && (n != 0)
  | w :: ws => (p != 0) && (n != 0) &&
      (mixes (p &&& w) (n &&& w) ws || mixes (takeFalse p w) (takeFalse n w) ws)

private theorem nonzero_bit {t : Nat} (hz : t ≠ 0) : ∃ i, t.testBit i = true := by
  by_contra! h
  apply hz
  apply Nat.eq_of_testBit_eq
  intro i
  cases htest : t.testBit i
  · simp [htest]
  · exact (h i htest).elim

private theorem mixes_correct (ws : List Nat) (p n : Nat) (h : mixes p n ws = true) :
    ∃ i j, p.testBit i = true ∧ n.testBit j = true ∧ ∀ w ∈ ws, w.testBit i = w.testBit j := by
  induction ws generalizing p n with
  | nil =>
    simp [mixes] at h
    obtain ⟨i, hi⟩ := nonzero_bit h.1
    obtain ⟨j, hj⟩ := nonzero_bit h.2
    exact ⟨i, j, hi, hj, by simp⟩
  | cons w ws ih =>
    simp only [mixes, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with left | right
    · obtain ⟨i, j, pi, nj, rest⟩ := ih _ _ left
      simp only [Nat.testBit_and, Bool.and_eq_true] at pi nj
      refine ⟨i, j, pi.1, nj.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact pi.2.trans nj.2.symm
      · exact rest x hx
    · obtain ⟨i, j, pi, nj, rest⟩ := ih _ _ right
      simp only [takeFalse_bit, Bool.and_eq_true, Bool.not_eq_true'] at pi nj
      refine ⟨i, j, pi.1, nj.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact pi.2.trans nj.2.symm
      · exact rest x hx

private theorem unmixed_of_run {d g s : Nat} {ws : List Nat} (hd : d &&& mask256 = d)
    (hg : g &&& d = g) (run : RunD true d g s ws) :
    mixes g (negD d g) ws = false := by
  cases h : mixes g (negD d g) ws
  · rfl
  · obtain ⟨i, j, pi, nj, eq⟩ := mixes_correct ws g (negD d g) h
    have di : d.testBit i = true := by
      have he := congrArg (fun t => Nat.testBit t i) hg
      simpa only [Nat.testBit_and, pi, Bool.true_and] using he
    have hj : (g.testBit j ^^ mask256.testBit j) = true ∧ d.testBit j = true := by
      simpa only [negD, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] using nj
    have xj : mask256.testBit j = true := by
      have he := congrArg (fun t => Nat.testBit t j) hd
      simpa only [Nat.testBit_and, hj.2, Bool.true_and] using he
    have gj : g.testBit j = false := by
      have e := hj.1
      rw [xj] at e
      simpa using e
    have he := runD_bits hd run i j di hj.2 eq
    rw [pi, gj] at he
    contradiction

def domain : Nat := 18446744073709551615
def target : Nat := 18446744060735127552
def roots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def separators : List (Nat × Nat) := [(16, 17), (32, 34), (24, 28), (20, 28), (1, 17), (2, 34)]

private theorem initial : (domain&&&mask256==domain)&&domain.testBit 0&&!(target.testBit 0)&&
    roots.all (fun r=>!r.testBit 0) && !(isConstB domain target) &&
    (roots.map (·&&&domain)).Nodup &&
    separators.all (fun p=>domain.testBit p.1&&domain.testBit p.2&&
      !(target&&&domain).testBit p.1&&(target&&&domain).testBit p.2) = true := by decide +kernel

private theorem missing : ∀ zs ∈ (roots.map (·&&&domain)).sublists,
    zs ≠ roots.map (·&&&domain) → unorientedCov separators zs = false := by decide +kernel

end Value75404

namespace Value75404

private def rawBlock : Nat → Nat → List (List Nat)
  | 3, 0 => [[18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744072277852160], [17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18432388630846177024, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18374966859414961920, 18446475848706886668, 18446744072277852160], [18062524867779689130, 18445899635894321148, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744072277852160], [17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744072277852160], [18229723555127947504, 18374966859414961920, 18446462603027742720, 18446744072277852160], [17361641481138401520, 18374966859414961920, 18446463479201071308, 18446744072277852160]]
  | 4, 0 => [[12297829382473034410, 17361641481138401520, 18446462603027742720, 18446743854649507584, 18446744069414584320], [6149046044221361356, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6125175870115086080, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744072277852160], [3689348814455570432, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297866911897275596, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297679264776069666, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687776709887044, 18446744069414584320], [6148820867675914240, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71776338121261056, 12297829382473034410, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18229723555195321596, 18374966859163299840, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744072277852160], [12297829382473034410, 18229723554993208572, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17216923604892647424, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18374966859414961920, 18445899635641872624, 18446462603027742720, 18446744069414584320], [17216961134316923562, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320]]
  | 4, 1 => [[12297829382473034410, 17365019232398536944, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18445899635877805824, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320, 18446744072277895850], [3472328299461538032, 12297829382473034410, 18374966859414961920, 18446687779573137408, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [3689292524041469952, 12297829382473034410, 18229723554993205488, 18374966859414961920, 18446744069414584320], [6148820867675914240, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348816746228394, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787390436101386480, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 17940367279069396220, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687778141538440, 18446744069414584320], [12297829382473034410, 17307597460963651632, 18432388630850633676, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17940367279069396220, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18374966859414961920, 18446475848706886668, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446463479201071104, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320]]
  | 4, 2 => [[14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297679264776069666, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395257822281728, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [2863311530, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361654726817545468, 18374742559042843392, 18446462603027742720, 18446744069414584320], [2459565878785256106, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [2459565878785256106, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446687779573189836, 18446744072277895850, 18446744073709486080], [18062524867779689130, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630837264128, 18446687779573137408, 18446744069414584320], [17216961134316923562, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [14757395258967641292, 18085032171453214960, 18422817605466914560, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481122672640, 18432388630850633676, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18422817605466914560, 18446462603027742720, 18446744072277852160], [868082074056920076, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160]]
  | 4, 3 => [[12297829382473034410, 17361641481138401520, 18374967735588290304, 18446462603027742720, 18446744069414584320], [2459565878785256106, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374967941746720764, 18446462603027742720, 18446744069414584320], [12297791853048758272, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630838050572, 18446462603027742720, 18446744069414584320], [17216961134316923562, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630837264332, 18446462603027742720, 18446744069414584320], [3689292524041469952, 12297829382473034410, 17361641481138401520, 18432388630837264128, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966910954569484, 18446462603027742720, 18446744069414584320], [1081724841310031616, 12297829382473034410, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18229723554993205488, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297829382473034410, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17365863657329651964, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 4, 4 => [[17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320, 18446744072277895850], [2863311530, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18229723555127949560, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481306831610, 18374966859426103210, 18446462603027742720, 18446744069414584320], [68399463033471216, 12297829382473034410, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361658025352429564, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446743854666153984, 18446744069414584320], [57421771435671756, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [15987159430212157440, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17294086455919964160, 18445899635894321148, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17294102948594384640, 18229723555195321596, 18446462603027742720, 18446744069414584320], [17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [18229723555127949560, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297829382473034410, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17510262536618963712, 18229723555195321596, 18446462603027742720, 18446744069414584320]]
  | 4, 5 => [[12297829382473034410, 17361641481138401520, 18413248332429852620, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446462603027742720, 18446518895732466210, 18446744069414584320], [12297829382473034410, 17941488780929988860, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361654726817545468, 18374967735588290508, 18446462603027742720, 18446744069414584320], [4919281870686178508, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [14757395258394978986, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3674993375305596672, 12297829382473034410, 17361641481138401520, 18446687779573137408, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297641735351828480, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [3689348813882916864, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 18229723554993205488, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630846177160, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446740762289700864, 18446744069414584320]]
  | 4, 6 => [[17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320, 18446744072277895850], [12297829382473034410, 18374966859414961920, 18446462603027742720, 18446740762037121264, 18446744069414584320], [6148820867675914240, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297904441321516782, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18432388630846177160, 18446462603027742720, 18446744069414584320, 18446744072277895850], [3472328299461538032, 12297829382473034410, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18379189035606212364, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361429550272098352, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18374966859414961920, 18446463479201071308, 18446744069414584320], [12297829382473034410, 17294087486712115440, 18432388630850633676, 18446462603027742720, 18446744069414584320], [8608405508309975040, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085089346892005376, 12297829382473034410, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18378344610675097344, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320]]
  | 4, 7 => [[12297641735351828480, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [13527462202737033216, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18413248332429852620, 18446462603027742720, 18446744069414584320], [225179408723694, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18062524867779689130, 18432388630850633676, 18446462603027742720, 18446744069414584320], [17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297829382473034410, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18378345435309604812, 18446462603027742720, 18446744069414584320], [3674993375305596672, 12297829382473034410, 18229723554993205488, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361654726817542384, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17216923606038006988, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 18229723554993991932, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297829382473034410, 17365032426538859772, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 4, 8 => [[2863311530, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 17361641481138401520, 18414373957459050380, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744072277852160], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446475848706883584, 18446744069414584320], [14757395258967641292, 18085032171453214960, 18374966859414961920, 18446462603027742720, 18446744072277852160], [225176545447116, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297641735351828480, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 18062524867779689130, 18442521884633399280, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320, 18446744072277895850], [6148895926524379136, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297904441321516782, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641532678009084, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 0 => [[12297829382473034410, 17361641481138401520, 18374966859414961920, 18445899635894321148, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757451334060670924, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148909172203540560, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297904441321516782, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1080880403494997760, 12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297679264776069666, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [922126094231669964, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297922840961417130, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395259776105724, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462601596108800, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446727516610560000, 18446744069414584320], [71776123356119040, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [225176545447116, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446463479201071308, 18446744069414584320], [12297829382473034410, 14757395258954271744, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 1 => [[12297829382473034410, 14757395258967641292, 17365863605790044400, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17216961134316923562, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277895850], [2863311530, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [70932776479359228, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545447116, 6148820867675914240, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 17578661995559780352, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073456906480], [12297829382473034410, 14757183328101338124, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138339840, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687778714209484, 18446744069414584320], [12297829382473034410, 14757395255531667456, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 17361641481138401520, 17510262536618963712, 18446462603027742720, 18446744069414584320], [8102099357864587376, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18389322297992282112, 18446462603027742720, 18446744069414584320]]
  | 5, 2 => [[57421771435671756, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [6148895926524396612, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [8574984534393648896, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [2459565878785256106, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57646071807790284, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [281251638476748, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395258967641292, 17361641481306831610, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14973571339666640844, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [723401731075648170, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082077290777804, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4919281870686178508, 12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297652773417781770, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17294086455919964160, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71777214293606640, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297641735351872170, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 3 => [[4957412933946328268, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18378344610675883788, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18216212550151634124, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255733783564, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382472990720, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687775278235648, 18446744069414584320], [3689348814691381296, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18420003542893920160, 18446462603027742720, 18446744069414584320], [4294901760, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446687779573189836, 18446744069414584320], [12297829382473034410, 13892690936171643084, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1084258154755919628, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082073854803968, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446650248717314730, 18446744069414584320], [57421771435671756, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545394688, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 4 => [[14757395258967641292, 17361641481138401520, 18374966859414961920, 18422818334185269930, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14699974363705298124, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [6149102336926023680, 12297641735351828480, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859163299840, 18446462603027742720, 18446744069414584320], [3689348813882916864, 9838263506551089834, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [278159262022908, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545447116, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446687779573189836, 18446744069414584320], [225179981368524, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374702976624234240, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757448241684217084, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 15987159432502824140, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395259826621644, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 5 => [[3689292524041469952, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [12297829382473034410, 14757395255531719884, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838338564826909900, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446687779573189836, 18446744069414584320, 18446744073709486080], [12297829382473034410, 17216923606038006988, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374742559042843392, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18422818335611355050, 18432388630850633676, 18446462603027742720, 18446744069414584320], [2863311530, 57421771435671756, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6125175870115086080, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [13245679143948, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [11574427654260697770, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545447116, 12297829382473034410, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 6 => [[2863311530, 14757395258967641292, 17361641481138401520, 18374966859426103210, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9857404096456984780, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481306831610, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914326164296960, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814741897216, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294086455919964160, 18442521884633399280, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361376567555522560, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14974412466062085324, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294087486712115440, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 14757395258967641292, 17361641481138401520, 18422817605466914560, 18446462603027742720, 18446744069414584320], [71776995251257548, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689292524041469952, 12297829382473034410, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446744069414584320], [2863311530, 14757395258967641292, 17361641481138401520, 18374966856562791680, 18446462603027742720, 18446744069414584320]]
  | 5, 7 => [[12297829382473034410, 14757395258967641292, 17361641478443520080, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432388630837264128, 18446462603027742720, 18446744069414584320], [14757395257822316680, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446742978476179200, 18446744069414584320], [225176545447116, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297829382473034410, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085102592570167040, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297791853048793224, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [868294004923223244, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446740762289765628, 18446744069414584320], [868082074056920076, 12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6124988953138320640, 12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320]]
  | 5, 8 => [[12297641735351828480, 17216923606038006988, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [1080880407521591040, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [56294136348672, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787390436101386480, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395257822316680, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [47851479048563370, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12659530246579202730, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297917687000660730, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3472328299461538032, 12297829382473034410, 14757395255531667456, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 225176545447116, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6125175870115086080, 12297641735351828480, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320, 18446744073692839680]]
  | 5, 9 => [[13527612320434006698, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361429550272098352, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361377598347673840, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787213827046133840, 12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462600164474880, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 17510262536618963712, 18446462603027742720, 18446744069414584320], [2863311530, 14757395259540303598, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5497853135693827148, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17072280789786094828, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085086035472220160, 12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12249977906287782570, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481122672640, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3674993375305596672, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [1085099281151364108, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 10 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374967890207113200, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18389322302270537472, 18446462603027742720, 18446744069414584320], [2863311530, 3689348813882916864, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6149102336926023680, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446475848706886668, 18446744069414584320], [12297829382473034410, 14757395255545037004, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18374966859414961920, 18442521884381737200, 18446462603027742720, 18446744069414584320], [12297829382473034410, 15982393049595305420, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395256676992068, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4919281870686178508, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18085043208171727530, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297641735351828480, 14757395258967641292, 18085032171453214960, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5832250510525092080, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 11 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446742978492825600, 18446744069414584320], [4042322160, 12297829382473034410, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229670572478745804, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446743854666219468, 18446744069414584320], [2863267840, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4278255360, 12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320], [225176545447116, 12297679264776069666, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6845575888801652480, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 17365019232399323388, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [12297829382473034410, 13889326430589865164, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297818344407081120, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18379188984066604800, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160]]
  | 5, 12 => [[14757395258967641292, 17361641481138401520, 18062524867779689130, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71777214294589440, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1431633920, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 13527612320434006698, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [187649984473770, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814738567936, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 17578661999602102512, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432388629994982604, 18446462603027742720, 18446744069414584320], [225176545447116, 12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085086039514480640, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [868082074056920076, 12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [10127624197330734220, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2459565878785256106, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 13 => [[3689348813882916864, 12297829382473034410, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720], [6148895926524396612, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12321755120565660330, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 18085043209519168250, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 15914838024376868060, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395256676992068, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3472328299461538032, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [280379743338240, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [12297829382473034410, 15987159432502824140, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395258967641292, 17361641478443520080, 18374966859414961920, 18446462603027742720, 18446744069414584320], [876173328588, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 6148820867675914240, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446518897164091392, 18446744069414584320], [6148820867675914240, 12297641735351828480, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [3689348814455579170, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 14 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18422817605466914560, 18446462603027742720, 18446744069414584320], [225176545447116, 12297829382473034410, 17361429550272098352, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277895850, 18446744073709486080], [12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446727516357980400, 18446744069414584320], [12297829382473034410, 14757395259823292364, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414896640, 18446462603027742720, 18446744069414584320], [225176545447116, 12297904441321516782, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320, 18446744072277895850], [12297829382473034410, 14757395258967641292, 17294102948594384640, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967588864, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914691236495360, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [281470681743360, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277895850], [225176545447116, 12297829382473034410, 17361641481138401520, 18374742559042843392, 18446462603027742720, 18446744069414584320], [3674993375305596672, 12297829382473034410, 14757395255531667456, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395259540303598, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 15 => [[6148820867675914240, 9838338564826909900, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814455579170, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [14355442855575552, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255531667456, 17361641481138401520, 18432388630837264128, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18085032171453214960, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838263506551089834, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757170958595522764, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297791853048793224, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229723554386857164, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374686483949813760, 18432388630850633676, 18446462603027742720, 18446744069414584320], [3377751260921868, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361657973812822000, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771422302208, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71776119077928960, 12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320]]
  | 5, 16 => [[12297829382473034410, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446687779573137408, 18446744069414584320], [6148820867675914240, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [217020518463700992, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432332555757604044, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18442521884617670400, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18378344610675883788, 18446462603027742720, 18446744069414584320], [67555029245030640, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297828652328593920, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17207390840222969548, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17307597460963651632, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297641735351828480, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [67555025218437360, 12297829382473034410, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320], [14757395255531667456, 17216961134316923562, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14771750482783227084, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258765525184, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 17 => [[264917625139440, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320], [1085102592571146240, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277852160], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744070846218240], [868082074056920076, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [768438411859724970, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 17307597460963651632, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859426103210, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14770906264011328764, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18413248040372076424, 18446462603027742720, 18446744069414584320], [868082074056920076, 6148820867675914240, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573137408, 18446744069414584320]]
  | 5, 18 => [[12297829382473034410, 17361641481138401520, 17361654726817545468, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17940362863843014904, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432388626559008768, 18446462603027742720, 18446744069414584320], [57421771435671756, 6148820867675914240, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 868082074056920076, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297642465496268970, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14703351238792891404, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18082228416801733360, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966856562791680, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446518892869189632, 18446744069414584320], [12297829382473034410, 17294086455919964160, 17361641481138401520, 18432388630850633676, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229723550950883328, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545447116, 12297829382473034410, 17361641481138401520, 18374967735588290508, 18446462603027742720, 18446744069414584320], [12297923206033615530, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744072277852160]]
  | 5, 19 => [[5787390436101386480, 12297641735351828480, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421774858276044, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 0 => [[12297829382473034410, 14699973487531969536, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71777214277877760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1080880403494997760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462598732840960, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255531667456, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [225176545447116, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838263505978427528, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [723401728380766730, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4919131752989213764, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446650250148948650, 18446744069414584320], [2459565876494606882, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641477096079360, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [47851476196393130, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689292520605548544, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757170082422194176, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 1 => [[12297829382473034410, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320], [4294901760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3674993371882992384, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [67555025218437360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4278255360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [280375465148160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [264913582878960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17216961135462248174, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966855136706560, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6124988953138320640, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 13889313184910721216, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 2 => [[3689348813882916864, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3435973836, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829379609722880, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446727516610621680, 18446744069414584320], [225176545447116, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255531667456, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18422818335611355050, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18442521884633399280, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294086455919964160, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073692839680], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709486080], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073456906480], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072850558156]]
  | 6, 3 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [281470681743360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [12249977906276641280, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374686483949813760, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085086035472220160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [11574427654092267680, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361376567555522560, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085102592318504960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787213827046133840, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914689804861440, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [187647121205930, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446742978492890880, 18446744069414584320]]
  | 6, 4 => [[4042322160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71776119077928960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [3472328296227680304, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18085043209519168250, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320]]
  | 7, 0 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 3, 0 => [556075194339200833, 800952595595733085, 923874002091522549, 1915492319876255553, 4034795487410065989, 5576314608619355103, 6050777145536404893, 6207414499813527361, 6223652156252000065, 6961887113398328821, 9345539885996871489, 16589445712897360773]
  | 4, 0 => [41705484271877631, 70003641409515193, 91843205289544161, 226206184383784149, 273421179572825785, 508393963377933515, 550918303727358825, 809193915448304853, 999865061494011591, 1004843863310409803, 1113119430795377663, 1345781204613718761, 2281699341197877067, 2359136671785755861, 2692751982100887935, 2851663136415857663]
  | 4, 1 => [2852833686802709503, 2897261653146254335, 2920231160705184011, 3108869520844224615, 3123137135069622313, 3359341469891227079, 3410961214431110177, 4034584304685464575, 4097209845778287073, 4201436427335999307, 4209962895799615357, 4210183851218077155, 4359008738763200545, 4424400597463157201, 4577892251675704319, 4595423879830807913]
  | 4, 2 => [4692218394644260053, 4841631773381209939, 4956492381100385493, 5034816507995463499, 5158817424168323915, 5470246577289608191, 5533621190564035583, 5728753125626317019, 5803665152709119819, 5826686239602162687, 6155939257147243519, 6231503795061570559, 6263424804755582649, 6395152106337557939, 6522151284221390521, 6656816377434334585]
  | 4, 3 => [6761802651184446463, 6804150101010070527, 6881132145655922291, 6922438681032860885, 7013803976587354851, 7195333918443486207, 7231402289228058915, 7312384357872364999, 7571331543271088867, 7687270497965808215, 7761701145350934819, 7808741983888318283, 8233635871340149759, 8467437954161556299, 8685378881406162977, 8874622426360494923]
  | 4, 4 => [9055962315433154303, 9182344689598472931, 9210988599876699287, 9421725477285798561, 9452200494626959287, 9683935578947285579, 9725246041504398335, 9994680257265476281, 10048098145901451007, 10160023848455775445, 10168834882068295779, 10236070236452076643, 10534542496187008947, 10602423277813386615, 10707705173215853567, 10950502596712781923]
  | 4, 5 => [10993025615910310179, 11158608921046691103, 11203870708000117579, 11364343501644963511, 11395318681507049145, 11441030638113963007, 11455098829261814783, 11762675752276110791, 11812041016183205561, 12016453945743647777, 12130483100726863061, 12477217769227199849, 12497461203239642325, 12615573506305080319, 12625406998450038343, 12887898536227945471]
  | 4, 6 => [12901137752610281215, 13159763308511434783, 13340599557712893985, 13370187397512608767, 13923095267114386383, 13941834368610936021, 13962347299481833159, 14317377915811362919, 14407580955577492195, 14408479283264636387, 14436702856239375889, 14453190372255764771, 14690868252976096469, 14852973930335199575, 15040181002727373823, 15350431933125816361]
  | 4, 7 => [15436217833517950165, 15446888950347801813, 15488990699705247081, 15514351812113964827, 15522364753996979835, 15741862231166258099, 15822481184253158115, 15961245930521530659, 16056285095759494143, 16115034818583367971, 16197833426517405127, 16234747815906294783, 16311009791381581497, 16322309440574700363, 16490841961003230421, 16505202362931191627]
  | 4, 8 => [16586270820552522571, 16639220789311027793, 17070249822213570403, 17180001761271535249, 17228502230569892863, 17491318993820561081, 17599711010103340729, 17635290429654246613, 17668122224680995243, 17718477633293882187, 17772487019905426645, 17992750350643249671, 18217721648828234571]
  | 5, 0 => [78265612735267719, 158808031824461831, 377618687130629253, 422938186543659963, 484261743842289207, 573356661975815535, 615744023329634055, 638501281974255623, 653055502217907735, 725963907832279341, 753229066004017947, 782329417381429511, 788416205569550935, 852627004457105159, 905926965992689455, 1037337532907201387]
  | 5, 1 => [1108900426489446663, 1161149903327868679, 1208530573924068269, 1208530575625535751, 1264226382993888183, 1336437545877094873, 1358604008535695309, 1365755090728212971, 1391444069168879063, 1402222355445706439, 1466785065404547127, 1502368896132086575, 1521906849157787499, 1599206057329867719, 1690560800264689047, 1702028332447494123]
  | 5, 2 => [1718352079925927815, 1764415146223876097, 1890365985176369751, 1915136514133110635, 2030833220917278471, 2049277708184279047, 2226985266568486421, 2278830490843172871, 2504650679337599239, 2548029907319273223, 2555737403911970765, 2628594319756856359, 2677304546009066527, 2912589656039278779, 3133880998317510151, 3173788863019335943]
  | 5, 3 => [3174348804934450951, 3219417321162226583, 3255933626699083231, 3258040771164893399, 3362358875015868103, 3429459024806232949, 3496168795117514731, 3525142527696534467, 3553243698874527079, 3600197634607483367, 3776981861486669063, 4003114909089273031, 4054965355823621459, 4096203924531087759, 4164713495010319111, 4169502306722768211]
  | 5, 4 => [4218718403798274055, 4273762460429697287, 4387088201076153299, 4411482832712047133, 4450336612438218759, 4548369570995496275, 4562944979753772557, 4607649369602752439, 4679112257083243891, 4794860753080694535, 4959578107341803783, 5208018284198235671, 5303205978868919663, 5587738263880352629, 5621164482793522037, 5718190992230236423]
  | 5, 5 => [5822314689062922839, 5950643540631470343, 6102746383361229273, 6119375076860770055, 6147071419530229207, 6163063275622351111, 6231503795061570559, 6254934541172124935, 6413269701609133637, 6426933912079625479, 6509481229635888653, 6519692990775749933, 6526253210364858967, 6548157195711899591, 6598504662823584007, 6718750182141059875]
  | 5, 6 => [6749810217450482733, 6889524615782420771, 6902165543247123207, 6907444918525425691, 6954538057303821403, 6976333705616285205, 6993642107341734517, 7196020403209954643, 7217451443018400487, 7312006803275054111, 7342445354182820103, 7376067745112899847, 7378083411844350837, 7379779986026306311, 7450574814132311347, 7458169960820677383]
  | 5, 7 => [7464344234691747879, 7542726252521653995, 7594977422737898859, 7597322963402049287, 7626225050255252359, 7664469107176484207, 7668457267145550627, 7761701145350934819, 7808741983888318283, 7827095169287116231, 7843984849866941189, 7906230809652508423, 8034344193023000839, 8037339345071392575, 8136096393037497315, 8275037272139149231]
  | 5, 8 => [8309644743365051253, 8330077154295492111, 8338861112804823639, 8396145980237538643, 8467437954161556299, 8506020815856622103, 8524389056987796035, 8557482943526453511, 8587258616054792455, 8592163818352931351, 8815900235755588723, 8893531638379561223, 8921320999071608099, 8959450123561560007, 9021582295685954077, 9064380562422375647]
  | 5, 9 => [9092434988692652295, 9151401861714788615, 9205991260814461029, 9242140728149422023, 9352348813607293191, 9369090583841963079, 9473320992542814509, 9519248962197286151, 9601884461440863397, 9680352115635548295, 9765623976926652199, 9887435019016642871, 9900831899194736903, 9901376339032879159, 9993445792700748375, 10023554624970844103]
  | 5, 10 => [10041467506649628695, 10130202256870678043, 10137563579425031915, 10190325581875818347, 10287377548351400535, 10289272027531299567, 10291716450488610055, 10328423898170800359, 10395262213307425287, 10403439798816176591, 10420684739288381191, 10456091445662802191, 10461456737710620935, 10464352393172829045, 10568485641434987031, 10707705173215853567]
  | 5, 11 => [10732641299197575431, 10753810647686085351, 10848663187537550815, 10872322475362872621, 10913548951697443887, 11104102387715228533, 11105870791585081775, 11140275422671536079, 11145070878343524951, 11278110798135806319, 11441030638113963007, 11493252884495057159, 11689917566627737815, 11722465851154183893, 11732553244201238791, 11812041016183205561]
  | 5, 12 => [12001367021128995087, 12026552694030387031, 12038864409828901127, 12038864411530346759, 12041678004878984053, 12042956123760878931, 12055189960179564807, 12071842231621674579, 12089936003011365051, 12090654387639725931, 12185021803635094999, 12291192898718670797, 12331142050520132183, 12393600190530151309, 12423872485851913799, 12488870778199851271]
  | 5, 13 => [12499619536743306547, 12517031937822027817, 12640025971724632327, 12647015020826744741, 12775695049573663223, 12780668746492115407, 12824554237741914647, 12864503749288972887, 12891199481768016687, 12943258357860057351, 12947174149029716007, 13024805426565847815, 13140212738843525593, 13245681103794860011, 13359769400666167837, 13392825679279067753]
  | 5, 14 => [13406983779977117959, 13467076190094927303, 13586274985420491151, 13724206650859239239, 13742855950105067527, 13834530354458355719, 13895642181124950083, 13972331630224440111, 14000822024542191439, 14033375907316512999, 14081028912361811819, 14141699554133820277, 14154147818079644127, 14156308119171717895, 14271455004481890099, 14490193165736643749]
  | 5, 15 => [14500484936814183285, 14550909664338791721, 14585462959244436819, 14597727730046381931, 14670021949771333895, 14709640526913323271, 14888405363919088903, 14975824466850518381, 15041900976415464927, 15148953004290622423, 15151831869192866759, 15175470794313688403, 15227444206491791575, 15318052655200317447, 15371243207620945235, 15414816358454783151]
  | 5, 16 => [15650287290738585451, 15667620811111449049, 15704725870304421203, 15727046631374140887, 15784644547312337159, 15822481184253158115, 15857440239851559447, 15916465529674191799, 15936437606136390005, 15952724767791456007, 15953704840392798151, 16063837457017897933, 16245654210266122719, 16259948649279251795, 16322408834930360583, 16351306390597172139]
  | 5, 17 => [16575641235114842647, 16590010733350661995, 16597605573057267813, 16730105323123740871, 16787425344981982087, 16787425344982020397, 16787425346155049261, 16828338875157496903, 16938050466281906439, 16966898164848970183, 17015505250073717805, 17139963819846082071, 17202049844637079231, 17206334769892320141, 17255344131571686355, 17392176031821721579]
  | 5, 18 => [17419201399384812911, 17538335950211889263, 17553935079253667819, 17559472340899562445, 17599768787982479047, 17639827633711094535, 17672709824188165831, 17683019182632390407, 17723864993443912455, 17796417940800204779, 17838732202725802583, 17891733847717534187, 18001493439532340251, 18183120384668975367, 18201212450497708917, 18201212452287234933]
  | 5, 19 => [18286297629614567453, 18403423811087513351]
  | 6, 0 => [153008819225331019, 384413139950689571, 427936377433761315, 722002501949864339, 770004358716516683, 852627004457105159, 1022083998017047083, 1158111021163323161, 1208530575625535751, 1634129686876436855, 1712319012524171569, 1842025459091353265, 2387272216927617779, 2511232366095906233, 3082203875149995299, 3168607241958910283]
  | 6, 1 => [3258040771164893399, 3972889108678827299, 4005434896997458467, 4164713495010319111, 4425734953944865171, 4689615312341890595, 5430975783732436259, 5585096440366954019, 5587738263880352629, 6026807366878685587, 6235152665777532157, 6954711471770036991, 7217732604026566547, 7664469107176484207, 7673072719788768291, 8315207372208240651]
  | 6, 2 => [8808427596208463139, 8959450123561560007, 10169264378537516799, 10776007206349816263, 11035924230075112739, 11406542017272069443, 11822605506618793727, 12038864411530346759, 12090654387639725931, 12244290224223245753, 12615967673766043843, 12767174354965664499, 12788223284500809363, 12788223284515912083, 12788223284600424803, 12788223285334701407]
  | 6, 3 => [12788223285769179961, 12804849430540901667, 12994904673680979367, 13043391646945890083, 13286237941723707283, 13654442274429066531, 13895955602605202723, 13972331630224440111, 14058229076915300291, 14567765096742863603, 14730265745871133987, 15028820340403077747, 15151289080521743651, 15171871922871222201, 15175470794313688403, 16250492717867104915]
  | 6, 4 => [16323358477079734675, 16345486969740738489, 16726400362366491939, 16787425344981982087, 17181733563977064915, 17269921076672580415, 18201212450497708917, 18231134614296520737, 18392327248521270639]
  | 7, 0 => [12038864411530346759]
  | _, _ => []

end Value75404

namespace Value75404

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 3 => 12
  | 4 => 141
  | 5 => 306
  | 6 => 73
  | 7 => 1
  | _ => 0

private def readState (d i : Nat) : List Nat := (rawBlock d (i / 16)).getD (i % 16) []

private def keyAt (d i : Nat) : Nat := (keyBlock d (i / 16)).getD (i % 16) 0

private def lookup (d : Nat) (ws : List Nat) : Nat :=
  bsr (keyAt d) (key (ordered ws)) 10 0 (count d)

private def tracked (d : Nat) (ws : List Nat) : Bool :=
  let i := lookup d ws
  decide (i < count d) && (readState d i == ordered ws)

private theorem tracked_index {d : Nat} {ws : List Nat} (yes : tracked d ws = true) :
    ∃ i < count d, readState d i = ordered ws := by
  simp only [tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  exact ⟨lookup d ws, yes.1, yes.2⟩

private def goal : Nat := target &&& domain

private def blocks (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => !(ws == [goal])
  | r + 1 =>
    !(nextD true domain (r + 2 - ws.length) ws
      (fun _ child => !(mixes goal (negD domain goal) child) && !(tracked r child)))

private theorem insert_perm (x : Nat) (ws : List Nat) : (insertOrdered x ws).Perm (x :: ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertOrdered
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem ordered_perm (ws : List Nat) : ws.Perm (ordered ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (List.Perm.cons y ih).trans (insert_perm y (ordered ys)).symm

private theorem no_run_table
    (certificate : ∀ d i, i < count d → blocks d (readState d i) = true) :
    ∀ d i, i < count d → RunD true domain goal d (readState d i) → False := by
  intro d
  induction d with
  | zero =>
    intro i hi run
    have equal := zero_done run rfl
    have checked := certificate 0 i hi
    simp [blocks, equal] at checked
  | succ d ih =>
    intro i hi run
    have checked := certificate (d + 1) i hi
    simp only [blocks, Bool.not_eq_true'] at checked
    have step := nextD_complete run d rfl (readState (d + 1) i) (List.Perm.refl _)
      (fun _ child => !(mixes goal (negD domain goal) child) && !(tracked d child)) (by
        intro _ child hchild
        have noMix := unmixed_of_run (by decide) (by decide) hchild
        have noTrack : tracked d child = false := by
          cases hb : tracked d child
          · rfl
          · obtain ⟨j, hj, eq⟩ := tracked_index hb
            have formed := Run.perm (ordered_perm child) hchild
            exact (ih j hj (eq.symm ▸ formed)).elim
        simp [noMix, noTrack])
    exact Bool.noConfusion (step.symm.trans checked)

end Value75404

namespace Value75404

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_0 :
    ∀ k, 0 ≤ k → k < 12 → blocks 3 (readState 3 k) = true :=
  span_ok (show span (fun k => blocks 3 (readState 3 k)) 12 0 = true from by decide +kernel)

private theorem all_3 :
    ∀ k, 0 ≤ k → k < 12 → blocks 3 (readState 3 k) = true :=
  span_3_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_16 :
    ∀ k, 16 ≤ k → k < 32 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 16 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_32 :
    ∀ k, 32 ≤ k → k < 48 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 32 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_48 :
    ∀ k, 48 ≤ k → k < 64 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 48 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_64 :
    ∀ k, 64 ≤ k → k < 80 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 64 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_80 :
    ∀ k, 80 ≤ k → k < 96 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 80 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_96 :
    ∀ k, 96 ≤ k → k < 112 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 96 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_112 :
    ∀ k, 112 ≤ k → k < 128 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 112 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_128 :
    ∀ k, 128 ≤ k → k < 141 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 13 128 = true from by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 141 → blocks 4 (readState 4 k) = true :=
  range_split span_4_0 (range_split span_4_16 (range_split span_4_32 (range_split span_4_48 (range_split span_4_64 (range_split span_4_80 (range_split span_4_96 (range_split span_4_112 (span_4_128))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_16 :
    ∀ k, 16 ≤ k → k < 32 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 16 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_32 :
    ∀ k, 32 ≤ k → k < 48 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 32 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_48 :
    ∀ k, 48 ≤ k → k < 64 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 48 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_64 :
    ∀ k, 64 ≤ k → k < 80 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 64 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_80 :
    ∀ k, 80 ≤ k → k < 96 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 80 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_96 :
    ∀ k, 96 ≤ k → k < 112 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 96 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_112 :
    ∀ k, 112 ≤ k → k < 128 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 112 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_128 :
    ∀ k, 128 ≤ k → k < 144 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 128 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_144 :
    ∀ k, 144 ≤ k → k < 160 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 144 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_160 :
    ∀ k, 160 ≤ k → k < 176 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 160 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_176 :
    ∀ k, 176 ≤ k → k < 192 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 176 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_192 :
    ∀ k, 192 ≤ k → k < 208 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 192 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_208 :
    ∀ k, 208 ≤ k → k < 224 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 208 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_224 :
    ∀ k, 224 ≤ k → k < 240 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 224 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_240 :
    ∀ k, 240 ≤ k → k < 256 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 240 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_256 :
    ∀ k, 256 ≤ k → k < 272 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 256 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_272 :
    ∀ k, 272 ≤ k → k < 288 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 272 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_288 :
    ∀ k, 288 ≤ k → k < 304 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 288 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_304 :
    ∀ k, 304 ≤ k → k < 306 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 2 304 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 306 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (range_split span_5_112 (range_split span_5_128 (range_split span_5_144 (range_split span_5_160 (range_split span_5_176 (range_split span_5_192 (range_split span_5_208 (range_split span_5_224 (range_split span_5_240 (range_split span_5_256 (range_split span_5_272 (range_split span_5_288 (span_5_304)))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_16 :
    ∀ k, 16 ≤ k → k < 32 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 16 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_32 :
    ∀ k, 32 ≤ k → k < 48 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 32 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_48 :
    ∀ k, 48 ≤ k → k < 64 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 48 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_64 :
    ∀ k, 64 ≤ k → k < 73 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 9 64 = true from by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 73 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (range_split span_6_32 (range_split span_6_48 (span_6_64))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_0 :
    ∀ k, 0 ≤ k → k < 1 → blocks 7 (readState 7 k) = true :=
  span_ok (show span (fun k => blocks 7 (readState 7 k)) 1 0 = true from by decide +kernel)

private theorem all_7 :
    ∀ k, 0 ≤ k → k < 1 → blocks 7 (readState 7 k) = true :=
  span_7_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 8 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 8) + 8 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · exact all_3 i (Nat.zero_le i) hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi

end Value75404

namespace Value75404
set_option maxRecDepth 40000 in
private theorem listedRoots : ∀ s : Fin 8, 5 ≤ s.val →
    tracked s.val (roots.map (·&&&domain)) = true := by decide +kernel

theorem binary_lower : Lower true domain roots target 8 := by
  apply lower_of_search initial missing
  intro s bound run
  have low := run_len run
  have sz : (roots.map (·&&&domain)).length = 6 := by decide
  rw [sz] at low
  have s4 : 5 ≤ s := by omega
  obtain ⟨i, hi, eq⟩ := tracked_index (listedRoots ⟨s, by omega⟩ s4)
  exact no_run_table allStates s i hi (eq.symm ▸ Run.perm (ordered_perm _) run)

end Value75404

namespace Value75404Slice

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Preserves (S : Finset Nat) (x y : List Bool) : Prop :=
  ∀ i ∈ S, x.getD i false = true → y.getD i false = true

private theorem same_wire (w : List Bool) (next : Bool) (i : Nat) (h : i ≠ w.length) :
    (w ++ [next]).getD i false = w.getD i false := by
  by_cases before : i < w.length
  · exact List.getD_append _ _ _ _ before
  · rw [List.getD_eq_default, List.getD_eq_default]
    · omega
    · simp
      omega

private theorem new_wire (w : List Bool) (next : Bool) :
    (w ++ [next]).getD w.length false = next := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem gate_mono (g : Gate) (good : g.op = .and ∨ g.op = .or) (x y : List Bool)
    (cmp : ∀ i ∈ g.inputs, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
      g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases good with h | h
  · simp only [h, GateOp.eval, List.all_eq_true, List.mem_map]
    intro yes _ hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact cmp i hi (yes _ ⟨i, hi, rfl⟩)
  · simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
    rintro ⟨_, ⟨i, hi, rfl⟩, value⟩
    exact ⟨_, ⟨i, hi, rfl⟩, cmp i hi value⟩

theorem slice (gs : List Gate) (n : Nat) (F : Finset Nat)
    (good : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∃ B : Finset Nat, B.card ≤ F.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n → Preserves B x y →
        Preserves F (gs.foldl gateStep x) (gs.foldl gateStep y) := by
  induction gs generalizing n with
  | nil => exact ⟨F, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    have gg := good g (by simp)
    obtain ⟨S, upper, mono⟩ := ih (n + 1) (fun t ht => good t (List.mem_cons_of_mem _ ht))
    have after (w : List Bool) (h : w.length = n) : (gateStep w g).length = n + 1 := by
      simp [gateStep, h]
    have old (w : List Bool) (h : w.length = n) (i : Nat) (hne : i ≠ n) :
        (gateStep w g).getD i false = w.getD i false :=
      same_wire w _ i (h.symm ▸ hne)
    by_cases active : n ∈ S
    · let B := S.erase n ∪ g.inputs.toFinset
      refine ⟨B, ?_, ?_⟩
      · have erased := Finset.card_erase_add_one active
        have joined := Finset.card_union_le (S.erase n) g.inputs.toFinset
        have num := List.toFinset_card_le g.inputs
        change B.card ≤ F.card + gs.length + 1
        dsimp [B]
        omega
      · intro x y hx hy cmp
        change Preserves F (gs.foldl gateStep (gateStep x g)) (gs.foldl gateStep (gateStep y g))
        apply mono _ _ (after x hx) (after y hy)
        intro i hi
        by_cases en : i = n
        · subst i
          have atX : (gateStep x g).getD n false =
              g.op.eval (g.inputs.map fun i => x.getD i false) := hx ▸ new_wire x _
          have atY : (gateStep y g).getD n false =
              g.op.eval (g.inputs.map fun i => y.getD i false) := hy ▸ new_wire y _
          rw [atX, atY]
          exact gate_mono g gg.1 x y (fun j hj => cmp j (Finset.mem_union_right _ (by simpa using hj)))
        · rw [old x hx _ en, old y hy _ en]
          exact cmp i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨en, hi⟩))
    · refine ⟨S, by simp only [List.length_cons]; omega, ?_⟩
      intro x y hx hy cmp
      change Preserves F (gs.foldl gateStep (gateStep x g)) (gs.foldl gateStep (gateStep y g))
      apply mono _ _ (after x hx) (after y hy)
      intro i hi
      have hn : i ≠ n := fun e => active (e ▸ hi)
      rw [old x hx _ hn, old y hy _ hn]
      exact cmp i hi

end Value75404Slice

namespace Value75404

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fn (x : Fin 6 → Bool) : Bool := (12974424063 : Nat).testBit (tableIndex x)

private def point (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

private theorem raw_rows : ∀ r : Fin 64,
    roots.map (·.testBit r.val) = List.ofFn (point r.val) := by decide +kernel

private theorem target_eval : ∀ r : Fin 64,
    (12974424063 : Nat).testBit r.val = fn (point r.val) := by decide +kernel

private theorem on_domain : ∀ r : Fin 64, domain.testBit r.val = true := by decide +kernel

private theorem one_not (C : Circuit) (fan : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fn x) :
    ∃ g ∈ C.gates, isNotGate g = true := by
  by_contra! no
  have good : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g inC
    obtain ⟨op, len⟩ := fan g inC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
    refine ⟨?_, len⟩
    rcases op with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (no g inC (by simp [isNotGate, h])).elim
  obtain ⟨B, _, preserves⟩ := Value75404Slice.slice C.gates 6 {C.output} good
  let low := List.ofFn (fun _ : Fin 6 => false)
  let high := List.ofFn (fun _ : Fin 6 => true)
  have ll : low.length = 6 := by simp [low]
  have lh : high.length = 6 := by simp [high]
  have low_off (i : Nat) : low.getD i false = false := by
    simp only [low, List.ofFn_const, List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]
  have h := preserves low high ll lh (by
    intro i _ hz
    rw [low_off] at hz
    contradiction) C.output (by simp)
  change C.eval low = true → C.eval high = true at h
  have a : fn (fun _ => false) = true := by decide
  have b : fn (fun _ => true) = false := by decide
  have h1 : C.eval low = true := (computes _).trans a
  have h2 : C.eval high = false := (computes _).trans b
  have bad := h h1
  rw [h2] at bad
  contradiction

theorem lower_from_binary (required : Lower true domain roots target 8) :
    ∀ bound : Nat, HasCircuitSize 6 fn bound → 9 ≤ bound := by
  rintro bound ⟨C, fan, size, computes⟩
  obtain ⟨g, ing, has⟩ := one_not C fan computes
  have start : ∀ v ∈ roots, Avail true mask256 roots v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, paid, reach, supply⟩ :=
    execN_reach true C.gates roots fan (fun h => Bool.noConfusion h)
      0 roots roots rfl start
  let out := (execN C.gates roots).getD C.output 0
  have outmask : out &&& domain = 12974424063 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    by_cases inside : r < 64
    · rw [on_domain ⟨r, inside⟩, Bool.and_true]
      have he := execN_bit C.gates roots r (by omega) (fun h hg => (fan h hg).1)
      have e := congrArg (fun w => w.getD C.output false) he
      rw [raw_rows ⟨r, inside⟩] at e
      have fetch : ((execN C.gates roots).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with
        | none => simp
        | some v => rfl
      rw [fetch] at e
      exact e.trans ((computes (point r)).trans (target_eval ⟨r, inside⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (by decide : domain < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (by omega))
      have ht : (12974424063 : Nat).testBit r = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (by decide : (12974424063 : Nat) < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hd, ht, Bool.and_false]
  have available : Avail true mask256 bank out := by
    by_cases valid : C.output < (execN C.gates roots).length
    · exact supply _ (getD_mem valid)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  let inv := negD mask256 out
  have whole : mask256 &&& mask256 = mask256 := by decide
  have dom : domain &&& mask256 = domain := by decide
  have inverted : Avail true mask256 bank inv := avail_neg whole available
  have invmask : inv &&& domain = target := by
    change (out ^^^ mask256) &&& mask256 &&& domain = target
    rw [Nat.and_assoc, Nat.and_comm mask256 domain, dom]
    change negD domain out = target
    rw [← negD_mask domain out, outmask]
    decide
  have bit0 : inv.testBit 0 = false := by
    have c := congrArg (fun z => Nat.testBit z 0) invmask
    simpa only [Nat.testBit_and, (by decide : domain.testBit 0 = true), Bool.and_true, (by decide : target.testBit 0 = false)] using c
  have masked : (inv &&& mask256) &&& domain = target := by
    rwa [Nat.and_assoc, Nat.and_comm mask256 domain, dom]
  have nontriv : ¬ IsConst domain (inv &&& mask256) := by
    unfold IsConst
    rw [masked]
    decide
  have nontrivWide : ¬ IsConst mask256 inv := fun h => nontriv (by
    rcases h with h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by rw [h, Nat.and_comm, dom]))
  obtain ⟨q, fs, qle, _, orig, formula⟩ :=
    reach_to_run whole (by decide) bit0 (by decide) nontrivWide reach inverted
  have haveRoots : ∀ v ∈ fs, Avail true domain roots v := by
    intro v hv
    obtain ⟨raw, hm, rfl⟩ := List.mem_map.mp (orig _ hv)
    exact Or.inr (Or.inl ⟨raw, hm, by rw [Nat.and_assoc, Nat.and_comm mask256 domain, dom]⟩)
  obtain ⟨q', next, hReach, hAvail, costs⟩ :=
    contraction dom dom nontriv formula (show NatReach true domain roots 0 roots from rfl) haveRoots
  have same : (inv &&& mask256) &&& domain = target &&& domain :=
    masked.trans (by decide)
  have necessary := required q' next hReach (avail_of_eq same hAvail)
  have explicitNot := countP_not_lt ing has
  change C.gates.length ≤ bound at size
  omega

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩], 14⟩

theorem upper : HasCircuitSize 6 fn 9 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
end Value75404

end Donor_aux

theorem Donor : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12974424063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12974424063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨Donor_aux.Value75404.upper, Donor_aux.Value75404.lower_from_binary Donor_aux.Value75404.binary_lower⟩
end PEqualNP.Outside.V_meta_94820__k10_aux
namespace PEqualNP.Outside.V_meta_94820__k10_aux

namespace ValueRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Sum.inr i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_core {n n' : ℕ} (C : Circuit) (hfan : FanInTwo C) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) (f' : (Fin n' → Bool) → Bool)
    (he : ∀ y : Fin n' → Bool,
      C.eval (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) = f' y)
    (hnc : ∃ y y', f' y ≠ f' y') :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates ≤ nonNotCount C.gates ∧
      ∀ y : Fin n' → Bool, C'.eval (List.ofFn y) = f' y := by
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n' → Bool,
      Stat.val (wiresFrom (elim n' C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false)) = f' y := by
    intro y
    rw [hsem y C.output, ← he y]
    rfl
  cases hst : (elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr j =>
    refine ⟨⟨(elim n' C.gates (List.ofFn s0, [])).2, j⟩, clean_fan n' _ j hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n' C.gates (List.ofFn s0, [])
    · simpa [nonNotCount] using elim_nonNotCount n' C.gates (List.ofFn s0, [])
    · intro y
      have h := hval y
      rw [hst] at h
      exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n) (b : Bool)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p b) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl b else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl b := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p b := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p b) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict

open CircuitProof Restrict

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partition_count (gs : List Gate) :
    opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNotGate g.op <;>
      simp [opCount, nonNotCount, List.countP_cons, h] at ih ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasCircuitSize_restrict {n m t : ℕ} {f : (Fin n → Bool) → Bool}
    (has : HasCircuitSize n f t) (p : Fin n) (b : Bool)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (pin : Fin n → Stat) (valid : ∀ i, Stat.Valid m (pin i))
    (sub : (Fin m → Bool) → Bool)
    (map : ∀ y, f (Function.update (fun i => Stat.val (List.ofFn y) (pin i)) p b) = sub y)
    (nonconst : ∃ y y', sub y ≠ sub y') :
    ∃ u, u + 1 ≤ t ∧ HasCircuitSize m sub u := by
  obtain ⟨C, fan, size, correct⟩ := has
  obtain ⟨y, y', different⟩ := nonconst
  have nc : ∃ x x' : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update x' p b) := by
    refine ⟨(fun i => Stat.val (List.ofFn y) (pin i)), (fun i => Stat.val (List.ofFn y') (pin i)), ?_⟩
    rw [map y, map y']
    exact different
  obtain ⟨D, fd, nd, bd, correctD⟩ := restrict_drop C fan p b f correct hdep nc
  have evalD : ∀ z : Fin m → Bool, D.eval (List.ofFn fun i =>
      Stat.val (List.ofFn z) (pin i)) = sub z := by
    intro z
    rw [correctD, map]
  obtain ⟨E, fe, ne, be, evalE⟩ :=
    restrict_core D fd pin valid sub evalD ⟨y, y', different⟩
  refine ⟨E.size, ?_, ⟨E, fe, le_rfl, evalE⟩⟩
  have he := partition_count E.gates
  have hc := partition_count C.gates
  change E.gates.length + 1 ≤ t
  change C.gates.length ≤ t at size
  omega

end ValueRestriction
end PEqualNP.Outside.V_meta_94820__k10_aux

namespace PEqualNP.Outside.V_meta_94820__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ValueRestriction.CircuitProof

def f7 (x : Fin 7 → Bool) := (1230913253380789525 * 2^64 + 1230913253380789559 : ℕ).testBit (tableIndex x)
def f6 (x : Fin 6 → Bool) := (12974424063 : ℕ).testBit (tableIndex x)
def pin : Fin 7 → Stat := ![Sum.inr 5, Sum.inr 4, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inl false, Sum.inr 1]
theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 10 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, f7 (Function.update x 5 true) ≠ f7 (Function.update x 5 false) :=
    ⟨fun j => (1 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 6 (pin j) := by
    intro j
    fin_cases j <;> norm_num [pin,Stat.Valid]
  have cofactor : ∀ y : Fin 6 → Bool,
      f7 (Function.update (fun j => Stat.val (List.ofFn y) (pin j)) 5 false) = f6 y := by
    decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, f6 x ≠ f6 y :=
    ⟨fun _ => true, fun _ => false, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 5 false dep pin valid _ cofactor nc
  have floor := PEqualNP.Outside.V_meta_94820__k10_aux.Donor.2 u hs
  omega

def upperCircuit : Circuit := ⟨[
  ⟨.and,[3,4]⟩,
  ⟨.or,[2,7]⟩,
  ⟨.and,[1,8]⟩,
  ⟨.or,[0,9]⟩,
  ⟨.or,[5,6]⟩,
  ⟨.or,[4,11]⟩,
  ⟨.or,[3,12]⟩,
  ⟨.or,[1,13]⟩,
  ⟨.and,[10,14]⟩,
  ⟨.not,[15]⟩],16⟩
theorem upper : HasCircuitSize 7 f7 10 := by
  refine ⟨upperCircuit, ?_, by decide, by decide +kernel⟩
  simp [upperCircuit,FanInTwo]
end PEqualNP.Outside.V_meta_94820__k10_aux
theorem PEqualNP.Outside.V_meta_94820__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1230913253380789525 * 2^64 + 1230913253380789559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1230913253380789525 * 2^64 + 1230913253380789559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_94820__k10_aux.upper, PEqualNP.Outside.V_meta_94820__k10_aux.lower⟩
