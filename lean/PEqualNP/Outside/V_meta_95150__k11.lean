import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_95150__k11_aux

namespace Donor_aux

namespace Value71286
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

end Value71286

namespace Value71286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem projected_avail {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {bank : List Nat} {w : Nat} (hav : Avail u mask256 bank w) :
    Avail u d (bank.map (· &&& d)) w := by
  have restrict (v : Nat) : v &&& mask256 &&& d = v &&& d := by
    rw [Nat.and_assoc, Nat.and_comm mask256 d, hd]
  have mask (v : Nat) : v &&& d &&& d = v &&& d := by
    rw [Nat.and_assoc, Nat.and_self]
  rcases hav with (empty | full) | ⟨v, inBank, eq⟩ | ⟨signed, v, inBank, eq⟩
  · exact Or.inl (Or.inl (by rw [← restrict, empty, Nat.zero_and]))
  · exact Or.inl (Or.inr (by rw [← restrict, full, Nat.and_comm, hd]))
  · refine Or.inr (Or.inl ⟨v &&& d, List.mem_map.mpr ⟨v, inBank, rfl⟩, ?_⟩)
    rw [mask, ← restrict v, eq, restrict]
  · refine Or.inr (Or.inr ⟨signed, v &&& d, List.mem_map.mpr ⟨v, inBank, rfl⟩, ?_⟩)
    rw [mask, ← restrict v, eq, negD, Nat.and_assoc, Nat.and_comm mask256 d, hd]
    rfl

theorem projected_reach {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {roots : List Nat} {p : Nat} {bank : List Nat} (reach : NatReach u mask256 roots p bank) :
    NatReach u d (roots.map (· &&& d)) p (bank.map (· &&& d)) := by
  induction p generalizing bank with
  | zero =>
    have eq : bank = roots := reach
    subst bank
    rfl
  | succ p ih =>
    obtain ⟨old, a, b, op, allowed, rfl, rec, ha, hb⟩ := reach
    refine ⟨old.map (· &&& d), a, b, op, allowed, ?_, ih rec,
      projected_avail hd ha, projected_avail hd hb⟩
    rw [List.map_cons, opD_and_sub hd hd]

theorem projected_circuit {u : Bool} {d : Nat} (hd : d &&& mask256 = d)
    {n k : Nat} {A : (Fin n → Bool) → Bool} {sample : Fin k → Fin n → Bool}
    (kfinite : k ≤ 256) {raw : List Nat} {want : Nat}
    (inside : ∀ i, d.testBit i = true ↔ i < k)
    (raw_rows : ∀ i : Fin k, raw.map (·.testBit i.val) = List.ofFn (sample i))
    (truth_rows : ∀ i : Fin k, want.testBit i.val = A (sample i))
    (want_mask : want &&& d = want) {C : Circuit} (fan : FanInTwo C) (rep : ∀ x, C.eval (List.ofFn x) = A x)
    (noNot : u = false → ∀ g ∈ C.gates, isNotGate g = false) :
    ∃ p bank, p ≤ C.gates.countP (fun g => !isNotGate g) ∧
      NatReach u d (raw.map (· &&& d)) p bank ∧ Avail u d bank want := by
  have start : ∀ v ∈ raw, Avail u mask256 raw v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, cost, reach, supply⟩ :=
    execN_reach u C.gates raw fan noNot 0 raw raw rfl start
  let out := (execN C.gates raw).getD C.output 0
  have out_eq : out &&& d = want := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · rw [(inside _).2 hi, Bool.and_true]
      have he := execN_bit C.gates raw i (by omega) (fun g hg => (fan g hg).1)
      have read := congrArg (fun w => w.getD C.output false) he
      rw [raw_rows ⟨i, hi⟩] at read
      have get_eq : ((execN C.gates raw).map (·.testBit i)).getD C.output false = out.testBit i := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates raw)[C.output]? with
        | none => simp
        | some v => rfl
      rw [get_eq] at read
      exact read.trans ((rep (sample ⟨i, hi⟩)).trans (truth_rows ⟨i, hi⟩).symm)
    · have outside : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((inside _).1 e)).elim
      have off := congrArg (fun x : Nat => x.testBit i) want_mask
      simpa only [Nat.testBit_and, outside, Bool.and_false] using off
  have available : Avail u mask256 bank out := by
    by_cases valid : C.output < (execN C.gates raw).length
    · exact supply _ (getD_mem valid)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  exact ⟨p, bank.map (· &&& d), by simpa using cost, projected_reach hd reach,
    avail_of_eq (out_eq.trans want_mask.symm) (projected_avail hd available)⟩

theorem normalized_run {u : Bool} {d : Nat} (hd : d &&& mask256 = d) (hd0 : d.testBit 0 = true)
    {raw : List Nat} {p : Nat} {bank : List Nat} {want : Nat}
    (nc : ¬ IsConst d want) (reach : NatReach u d raw p bank) (avail : Avail u d bank want) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws, w ∈ raw.map (nrmD u d)) ∧ RunD u d (nrmD u d want) s ws := by
  have start := avail_nrm_mem hd hd0 avail nc
  have nontrivial : ∀ w ∈ [nrmD u d want], w ≠ 0 ∧ w ≠ d := by
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact (nrmD_const_iff hd u want).mpr nc
  obtain ⟨s, ws, hcost, unique, nt, members, run⟩ := reach_to_run_aux hd hd0 reach
    (List.nodup_singleton _) nontrivial (fun w hw => List.mem_singleton.mp hw ▸ start) Run.done
  exact ⟨s, ws, by omega, unique, nt, members, run⟩

theorem subset_perm_sublist {roots ws : List Nat} (root_unique : roots.Nodup)
    (unique : ws.Nodup) (sub : ∀ w ∈ ws, w ∈ roots) :
    ∃ zs ∈ roots.sublists, ws.Perm zs := by
  let zs := roots.filter (fun x => decide (x ∈ ws))
  refine ⟨zs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  refine (List.perm_ext_iff_of_nodup unique (root_unique.filter _)).mpr ?_
  intro x
  simp only [zs, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hx => ⟨sub x hx, hx⟩, fun h => h.2⟩

end Value71286

namespace Value71286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

end Value71286

namespace OneInvert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def AO (g : Gate) := g.op = .and ∨ g.op = .or

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Below (w z : List Bool) := ∀ i, w.getD i false = true → z.getD i false = true

lemma append_below {w z : List Bool} {x y : Bool} (len : w.length = z.length)
    (ord : Below w z) (xy : x = true → y = true) : Below (w ++ [x]) (z ++ [y]) := by
  intro i yes
  by_cases small : i < w.length
  · rw [List.getD_append _ _ _ _ small] at yes
    rw [List.getD_append _ _ _ _ (len ▸ small)]
    exact ord _ yes
  · rw [List.getD_append_right _ _ _ _ (by omega)] at yes ⊢
    rw [← len]
    by_cases e : i = w.length
    · simpa [e] using xy (by simpa [e] using yes)
    · have h : 1 ≤ i-w.length := by omega
      rw [List.getD_eq_default _ _ (by simpa using h)] at yes
      contradiction

lemma scan_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma scan_below (gs : List Gate) (ao : ∀ g ∈ gs, AO g) {w z : List Bool}
    (len : w.length = z.length) (ord : Below w z) : Below (gs.foldl step w) (gs.foldl step z) := by
  induction gs generalizing w z with
  | nil => exact ord
  | cons g tail ih =>
    apply ih (fun h hh => ao h (List.mem_cons_of_mem g hh))
    · simp [step,len]
    apply append_below len ord
    rcases ao g List.mem_cons_self with op|op
    · simp only [op,GateOp.eval,List.all_eq_true,List.mem_map]
      intro h _ ⟨i,hi,ei⟩
      exact ei ▸ ord i (h _ ⟨i,hi,rfl⟩)
    · simp only [op,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,ord i h⟩

lemma ofFn_below {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i = true → y i = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hn : i<n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using
      h ⟨i,hn⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using hi)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hn)] at hi
    contradiction

theorem reversed_prefix {n : ℕ} (pre post : List Gate) (g : Gate) (out : ℕ)
    (op : g.op = .not) (pAO : ∀ h ∈ pre, AO h) (sAO : ∀ h ∈ post, AO h)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false)
    (eval : ∀ x, (Circuit.mk (pre ++ g :: post) out).eval (List.ofFn x) = f x) :
    ∃ i : ℕ, ∀ x, (Circuit.mk pre i).eval (List.ofFn x) = !(f x) := by
  let W (x : Fin n → Bool) := pre.foldl step (List.ofFn x)
  let Z (x : Fin n → Bool) := !((g.inputs.map fun j => (W x).getD j false).headD false)
  let F (x : Fin n → Bool) (z : Bool) := (post.foldl step (W x ++ [z])).getD out false
  have orig (x) : F x (Z x) = f x := by
    have e := eval x
    change ((pre ++ g :: post).foldl step (List.ofFn x)).getD out false = f x at e
    simpa only [F,Z,W,List.foldl_append,List.foldl_cons,step,op,GateOp.eval] using e
  have comp {x y : Fin n → Bool} {u v : Bool} (xy : ∀ j, x j = true → y j = true)
      (uv : u=true → v=true) : F x u = true → F y v = true := by
    have len : (W x).length = (W y).length := by simp [W,scan_len]
    apply scan_below post sAO (by simp [len]) (append_below len
      (scan_below pre pAO (by simp) (ofFn_below xy)) uv) out
  have atLo : F (fun _ => false) true = true := comp (fun _ h => h) (fun _ => rfl) ((orig _).trans low)
  have atHi : F (fun _ => true) false = false := by
    cases hh : F (fun _ => true) false
    · rfl
    · have bad := comp (x:=fun _ => true) (y:=fun _ => true) (u:=false) (v:=Z (fun _ => true))
          (fun _ h => h) (fun h => Bool.noConfusion h) hh
      rw [orig,high] at bad
      contradiction
  have same (x : Fin n → Bool) (z : Bool) : F x z = z := by
    cases z with
    | true => exact comp (fun _ h => Bool.noConfusion h) (fun h => h) atLo
    | false =>
      cases he : F x false
      · rfl
      · have bad := comp (y:=fun _ => true) (v:=false) (fun _ _ => rfl) (fun h => h) he
        rw [atHi] at bad
        contradiction
  have eq (x) : Z x = f x := (same x _).symm.trans (orig x)
  cases gi : g.inputs with
  | nil =>
    have bad := eq (fun _ => true)
    simp [Z,gi,high] at bad
  | cons i rest =>
    refine ⟨i,fun x => ?_⟩
    have h := congrArg Bool.not (eq x)
    change (W x).getD i false = !(f x)
    simpa [Z,gi] using h
def isNeg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
lemma isNeg_iff (g : Gate) : isNeg g = true ↔ g.op = .not := by
  cases g with | mk op ins => cases op <;> simp [isNeg]
lemma split_one (gs : List Gate) (cnt : gs.countP isNeg = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ g.op = .not ∧
      (∀ h ∈ pre, h.op ≠ .not) ∧ ∀ h ∈ post, h.op ≠ .not := by
  induction gs with
  | nil => simp at cnt
  | cons h tail ih =>
    have hh := cnt
    rw [List.countP_cons] at hh
    by_cases hn : h.op = .not
    · have z : tail.countP isNeg = 0 := by simpa [isNeg_iff,hn] using hh
      refine ⟨[],h,tail,rfl,hn,by simp,?_⟩
      intro x hx hxop
      have lt : 0 < tail.countP isNeg := List.countP_pos_iff.mpr ⟨x,hx,(isNeg_iff x).mpr hxop⟩
      omega
    · obtain ⟨pre,g,post,rfl,op,before,after⟩ := ih (by simpa [isNeg_iff,hn] using hh)
      exact ⟨h::pre,g,post,rfl,op,List.forall_mem_cons.mpr ⟨hn,before⟩,after⟩

theorem one_not_reduce {n : ℕ} (D : Circuit) (fan : FanInTwo D) (cnt : D.gates.countP isNeg = 1)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (ev : ∀ x, D.eval (List.ofFn x) = f x) :
    ∃ Q : Circuit, Q.size + 1 ≤ D.size ∧ (∀ g ∈ Q.gates, AO g ∧ g.inputs.length ≤ 2) ∧
      ∀ x, Q.eval (List.ofFn x) = !(f x) := by
  obtain ⟨gs,out⟩ := D
  obtain ⟨pre,g,post,rfl,op,before,after⟩ := split_one gs cnt
  have legal (h : Gate) (hm : h ∈ pre ++ g :: post) (hn : h.op ≠ .not) : AO h ∧ h.inputs.length ≤ 2 := by
    obtain ⟨ops,arity⟩ := fan h hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
    exact ⟨ops.elim Or.inl (fun hh => hh.elim Or.inr (fun e => (hn e).elim)),arity⟩
  have lp (h : Gate) (m : h ∈ pre) := legal h (List.mem_append_left _ m) (before _ m)
  have lr (h : Gate) (m : h ∈ post) := legal h (List.mem_append_right _ (List.mem_cons_of_mem g m)) (after _ m)
  obtain ⟨i,hi⟩ := reversed_prefix pre post g out op (fun h m => (lp h m).1)
    (fun h m => (lr h m).1) f low high ev
  refine ⟨⟨pre,i⟩,?_,lp,hi⟩
  simp [Circuit.size]
end OneInvert

namespace Value71286.Free

private def rawBlock : Nat → Nat → List (List Nat)
  | 5, 0 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462598749552640, 18446744069414584320], [12297904441321516782, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297679264776069666, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [922126094231669964, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6196671613727866880, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361640450346250240, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757432788391882478, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14771750701823216844, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757245141270676548, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17216961134316923562, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4919131755279862988, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757183328101338124, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687778714209484, 18446744069414584320], [57646071807790284, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [723401731075648170, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082077290777804, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 1 => [[12297652773417781770, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [11574438692158220970, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71777214293606640, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [4957412933946328268, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18216212550151634124, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382472990720, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814691381296, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [281470681795788, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446650248717314730, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859163299840, 18446462603027742720, 18446744069414584320], [3746713415867891712, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [225179981368524, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14699973487545339084, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757448241684217084, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6144129543616877892, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4294967040, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720]]
  | 5, 2 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462602168762368, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462601596108800, 18446744069414584320], [3684563667122271010, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12288259087233755784, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14178673876263027908, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838338564826909900, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6147507294877799760, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17197820544983690922, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [13527593556008217258, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085102528146640640, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914326164296960, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814741897216, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294086455935693040, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1084258154755919628, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14974412466062085324, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446742978476179200, 18446744069414584320]]
  | 5, 3 => [[9982943851654580874, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914690950186052, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1152640029898506240, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [12297829379620864170, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382304604320, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395257822316680, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297917687000660730, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [48038393173158570, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2497847057451721386, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446726485818470400, 18446744069414584320], [11719107999768421026, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18229723554993205488, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12295014589755599520, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12249977906287782570, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14902075604643794638, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255545037004, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 4 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027808000, 18446744069414584320], [3689348595698578176, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18085043208171727530, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446649520004508160, 18446744069414584320], [281470681787050, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [12297829383899119530, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [281470681805040, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744069414584320], [3688504376926679856, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914691152302160, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 13889326430589865164, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17348130476094714048, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18379188984066604800, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17339123139398922400, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18062524867779689130, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446479155831767040], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744073441177600]]
  | 5, 5 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414646000], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446742974197923840], [187649984473770, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14738254668489084040, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [10127624197330734220, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2459565878785256106, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12321755120565660330, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 15914838024376868060, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3472328299461538032, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [280379743338240, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 15987159432502824140, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348814455579170, 12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1152657617521213440, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720], [9838263505978427528, 17216961135462248174, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17365863670213570800, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 6 => [[12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446727516357980400, 18446744069414584320], [12297829382473034410, 14757395259823292364, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294102948594384640, 17361641481138401520, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967588864, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914691236495360, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14754017507706719424, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18229723554386857164, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757394382794312704, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [14757395258967641292, 17361641481138401520, 18374966859414961920, 18422724877122972330, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17361641481138401520, 18374966859414961920, 18432332555757604044, 18446462603027742720, 18446744069414584320], [12297828652328593920, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17207390840222969548, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 17216961134889585868, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258765525184, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1083695196212432650, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [264917625139440, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 5, 7 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446686903399861248, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462602775101440, 18446744069414584320], [768438411859724970, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838301035402668714, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [13455272147882261178, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829381900372104, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787213829741015280, 12297829382473034410, 14757395258967641292, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12659524727630441130, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 18085043209350738160, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12587190073825341102, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 0 => [[12297829382473034410, 14699973487531969536, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71777214277877760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1080880403494997760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462598732840960, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395255531667456, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [9838263505978427528, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [723401728380766730, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4919131752989213764, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446650250148948650, 18446744069414584320], [2459565876494606882, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641477096079360, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [47851476196393130, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689292520605548544, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757170082422194176, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4294901760, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3674993371882992384, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 1 => [[67555025218437360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [4278255360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297641735351828480, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [280375465148160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [264913582878960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17216961135462248174, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [57421771435671756, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966855136706560, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6124988953138320640, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 13889313184910721216, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3689348813882916864, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3435973836, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18229723555195321596, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829379609722880, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446727516610621680, 18446744069414584320], [225176545447116, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 2 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18422818335611355050, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18442521884633399280, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17294086455919964160, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073692839680], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709486080], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073456906480], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072850558156], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744072277895850], [281470681743360, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446687779573189836, 18446744069414584320], [12249977906276641280, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374686483949813760, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148820867675914240, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085086035472220160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [11574427654092267680, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | 6, 3 => [[12297829382473034410, 14757395258967641292, 17361376567555522560, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [1085102592318504960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [5787213827046133840, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [6148914689804861440, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [187647121205930, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446742978492890880, 18446744069414584320], [4042322160, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [2863311530, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [71776119077928960, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [3472328296227680304, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [868082074056920076, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18085043209519168250, 18374966859414961920, 18446462603027742720, 18446744069414584320], [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18432388630850633676, 18446462603027742720, 18446744069414584320]]
  | 7, 0 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 5, 0 => [250462550856810759, 422938186543659963, 573356661975815535, 615744023329634055, 666720041229773399, 841432373637886007, 888274709071301797, 971109323283087623, 1135827255524686287, 1161149903327868679, 1319450217331177223, 1402222355445706439, 1502368896132086575, 2030833220917278471, 2504650679337599239, 2548029907319273223]
  | 5, 1 => [2628594319756856359, 3118729167477784839, 3133880998317510151, 3174348804934450951, 3255933626699083231, 3429459024806232949, 3525142527696534467, 3557444900599951299, 4096203924531087759, 4450336612438218759, 4715683883149060695, 4794860753080694535, 5081259714065187079, 5208018284198235671, 5439771500240618281, 5441512969115819863]
  | 5, 2 => [5537807550447796487, 5556153955904176391, 5645290144915221865, 5767974704170793837, 6058962085015735375, 6119375076860770055, 6139823387869422469, 6211201953771494151, 6256598404800889095, 6390635721389102535, 6993642107341734517, 7196020403209954643, 7197512335573631239, 7295535860398580051, 7342445354182820103, 7597322963402049287]
  | 5, 3 => [7675504300112216743, 7910297366043750441, 8243334616214301271, 8498496997831482119, 8507804769478719189, 8524389056987796035, 8592163818352931351, 8654713832290894087, 8753214232215726343, 8838045854761365767, 8948259090475917295, 9151401861714788615, 9675391260901014741, 9900831899194736903, 9916869012713252485, 10291716450488610055]
  | 5, 4 => [10384058741938384391, 10426356080321193555, 10456091445662802191, 10538925250421989127, 10614498497416874517, 10787461445440569351, 10871710813178867975, 11128042282280144067, 11206365336825853061, 11493252884495057159, 11614920011180540279, 11732553244201238791, 11782470803519156503, 12001367021128995087, 12038776656758554887, 12038864409114390791]
  | 5, 5 => [12038864411530310135, 12038864411530346759, 12038864639163613447, 12055189960179564807, 12077940924131683907, 12423872485851913799, 12488870778199851271, 12640025971724632327, 12775695049573663223, 12824554237741914647, 12864503749288972887, 12943258357860057351, 13392825679279067753, 13447760994672601687, 13545185781862860719, 13686566848716062983]
  | 5, 6 => [13724206650859239239, 13742855950105067527, 14033375907316512999, 14081028912361811819, 14141699554133820277, 14313260821332266923, 15041900976415464927, 15159931023359812459, 15525178115294531591, 15727046631374140887, 15936437606136390005, 15952724767791456007, 16263716134494912775, 16351306390597172139, 16387515969310144837, 16575641235114842647]
  | 5, 7 => [16656490607475981575, 16683971908922687751, 16938050466281906439, 17126936481460502791, 17237207511664323799, 17652760213992281453, 17652935168867326487, 18001665008514285831, 18007574011740668167, 18057073443042609275]
  | 6, 0 => [153008819225331019, 384413139950689571, 427936377433761315, 722002501949864339, 770004358716516683, 1022083998017047083, 1158111021163323161, 1634129686876436855, 1712319012524171569, 1842025459091353265, 2387272216927617779, 2511232366095906233, 3082203875149995299, 3168607241958910283, 3972889108678827299, 4005434896997458467]
  | 6, 1 => [4425734953944865171, 4689615312341890595, 5430975783732436259, 5585096440366954019, 6026807366878685587, 6235152665777532157, 6954711471770036991, 7217732604026566547, 7673072719788768291, 8315207372208240651, 8808427596208463139, 10169264378537516799, 10776007206349816263, 11035924230075112739, 11406542017272069443, 11822605506618793727]
  | 6, 2 => [12038864411530346759, 12244290224223245753, 12615967673766043843, 12767174354965664499, 12788223284500809363, 12788223284515912083, 12788223284600424803, 12788223285334701407, 12788223285769179961, 12804849430540901667, 12994904673680979367, 13043391646945890083, 13286237941723707283, 13654442274429066531, 13895955602605202723, 14058229076915300291]
  | 6, 3 => [14567765096742863603, 14730265745871133987, 15028820340403077747, 15151289080521743651, 15171871922871222201, 16250492717867104915, 16323358477079734675, 16345486969740738489, 16726400362366491939, 17181733563977064915, 17269921076672580415, 18231134614296520737, 18392327248521270639]
  | 7, 0 => [12038864411530346759]
  | _, _ => []

end Value71286.Free

namespace Value71286.Free

open Value71286

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 5 => 122
  | 6 => 61
  | 7 => 1
  | _ => 0

private def readState (d i : Nat) : List Nat := (rawBlock d (i / 16)).getD (i % 16) []

private def keyAt (d i : Nat) : Nat := (keyBlock d (i / 16)).getD (i % 16) 0

private def lookup (d : Nat) (ws : List Nat) : Nat :=
  bsr (keyAt d) (key (ordered ws)) 12 0 (count d)

private def tracked (d : Nat) (ws : List Nat) : Bool :=
  let i := lookup d ws
  decide (i < count d) && (readState d i == ordered ws)

private theorem tracked_index {d : Nat} {ws : List Nat} (yes : tracked d ws = true) :
    ∃ i < count d, readState d i = ordered ws := by
  simp only [tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  exact ⟨lookup d ws, yes.1, yes.2⟩

def domain : Nat := 18446744073709551615
def rawTarget : Nat := 2194988273663
def goal : Nat := 18446741878721277952
def rawRoots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def mode : Bool := true
def cap : Nat := 7

def seedRoots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def fullPairs : List (Nat × Nat) := [(0, 12), (0, 13), (0, 14), (0, 15), (0, 23), (0, 28), (0, 29), (0, 30), (0, 31), (0, 41), (0, 42), (0, 43), (0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0, 50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0, 60), (0, 61), (0, 62), (0, 63), (1, 12), (1, 13), (1, 14), (1, 15), (1, 23), (1, 28), (1, 29), (1, 30), (1, 31), (1, 41), (1, 42), (1, 43), (1, 44), (1, 45), (1, 46), (1, 47), (1, 48), (1, 49), (1, 50), (1, 51), (1, 52), (1, 53), (1, 54), (1, 55), (1, 56), (1, 57), (1, 58), (1, 59), (1, 60), (1, 61), (1, 62), (1, 63), (2, 12), (2, 13), (2, 14), (2, 15), (2, 23), (2, 28), (2, 29), (2, 30), (2, 31), (2, 41), (2, 42), (2, 43), (2, 44), (2, 45), (2, 46), (2, 47), (2, 48), (2, 49), (2, 50), (2, 51), (2, 52), (2, 53), (2, 54), (2, 55), (2, 56), (2, 57), (2, 58), (2, 59), (2, 60), (2, 61), (2, 62), (2, 63), (3, 12), (3, 13), (3, 14), (3, 15), (3, 23), (3, 28), (3, 29), (3, 30), (3, 31), (3, 41), (3, 42), (3, 43), (3, 44), (3, 45), (3, 46), (3, 47), (3, 48), (3, 49), (3, 50), (3, 51), (3, 52), (3, 53), (3, 54), (3, 55), (3, 56), (3, 57), (3, 58), (3, 59), (3, 60), (3, 61), (3, 62), (3, 63), (4, 12), (4, 13), (4, 14), (4, 15), (4, 23), (4, 28), (4, 29), (4, 30), (4, 31), (4, 41), (4, 42), (4, 43), (4, 44), (4, 45), (4, 46), (4, 47), (4, 48), (4, 49), (4, 50), (4, 51), (4, 52), (4, 53), (4, 54), (4, 55), (4, 56), (4, 57), (4, 58), (4, 59), (4, 60), (4, 61), (4, 62), (4, 63), (5, 12), (5, 13), (5, 14), (5, 15), (5, 23), (5, 28), (5, 29), (5, 30), (5, 31), (5, 41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 46), (5, 47), (5, 48), (5, 49), (5, 50), (5, 51), (5, 52), (5, 53), (5, 54), (5, 55), (5, 56), (5, 57), (5, 58), (5, 59), (5, 60), (5, 61), (5, 62), (5, 63), (6, 12), (6, 13), (6, 14), (6, 15), (6, 23), (6, 28), (6, 29), (6, 30), (6, 31), (6, 41), (6, 42), (6, 43), (6, 44), (6, 45), (6, 46), (6, 47), (6, 48), (6, 49), (6, 50), (6, 51), (6, 52), (6, 53), (6, 54), (6, 55), (6, 56), (6, 57), (6, 58), (6, 59), (6, 60), (6, 61), (6, 62), (6, 63), (7, 12), (7, 13), (7, 14), (7, 15), (7, 23), (7, 28), (7, 29), (7, 30), (7, 31), (7, 41), (7, 42), (7, 43), (7, 44), (7, 45), (7, 46), (7, 47), (7, 48), (7, 49), (7, 50), (7, 51), (7, 52), (7, 53), (7, 54), (7, 55), (7, 56), (7, 57), (7, 58), (7, 59), (7, 60), (7, 61), (7, 62), (7, 63), (8, 12), (8, 13), (8, 14), (8, 15), (8, 23), (8, 28), (8, 29), (8, 30), (8, 31), (8, 41), (8, 42), (8, 43), (8, 44), (8, 45), (8, 46), (8, 47), (8, 48), (8, 49), (8, 50), (8, 51), (8, 52), (8, 53), (8, 54), (8, 55), (8, 56), (8, 57), (8, 58), (8, 59), (8, 60), (8, 61), (8, 62), (8, 63), (9, 12), (9, 13), (9, 14), (9, 15), (9, 23), (9, 28), (9, 29), (9, 30), (9, 31), (9, 41), (9, 42), (9, 43), (9, 44), (9, 45), (9, 46), (9, 47), (9, 48), (9, 49), (9, 50), (9, 51), (9, 52), (9, 53), (9, 54), (9, 55), (9, 56), (9, 57), (9, 58), (9, 59), (9, 60), (9, 61), (9, 62), (9, 63), (10, 12), (10, 13), (10, 14), (10, 15), (10, 23), (10, 28), (10, 29), (10, 30), (10, 31), (10, 41), (10, 42), (10, 43), (10, 44), (10, 45), (10, 46), (10, 47), (10, 48), (10, 49), (10, 50), (10, 51), (10, 52), (10, 53), (10, 54), (10, 55), (10, 56), (10, 57), (10, 58), (10, 59), (10, 60), (10, 61), (10, 62), (10, 63), (11, 12), (11, 13), (11, 14), (11, 15), (11, 23), (11, 28), (11, 29), (11, 30), (11, 31), (11, 41), (11, 42), (11, 43), (11, 44), (11, 45), (11, 46), (11, 47), (11, 48), (11, 49), (11, 50), (11, 51), (11, 52), (11, 53), (11, 54), (11, 55), (11, 56), (11, 57), (11, 58), (11, 59), (11, 60), (11, 61), (11, 62), (11, 63), (16, 12), (16, 13), (16, 14), (16, 15), (16, 23), (16, 28), (16, 29), (16, 30), (16, 31), (16, 41), (16, 42), (16, 43), (16, 44), (16, 45), (16, 46), (16, 47), (16, 48), (16, 49), (16, 50), (16, 51), (16, 52), (16, 53), (16, 54), (16, 55), (16, 56), (16, 57), (16, 58), (16, 59), (16, 60), (16, 61), (16, 62), (16, 63), (17, 12), (17, 13), (17, 14), (17, 15), (17, 23), (17, 28), (17, 29), (17, 30), (17, 31), (17, 41), (17, 42), (17, 43), (17, 44), (17, 45), (17, 46), (17, 47), (17, 48), (17, 49), (17, 50), (17, 51), (17, 52), (17, 53), (17, 54), (17, 55), (17, 56), (17, 57), (17, 58), (17, 59), (17, 60), (17, 61), (17, 62), (17, 63), (18, 12), (18, 13), (18, 14), (18, 15), (18, 23), (18, 28), (18, 29), (18, 30), (18, 31), (18, 41), (18, 42), (18, 43), (18, 44), (18, 45), (18, 46), (18, 47), (18, 48), (18, 49), (18, 50), (18, 51), (18, 52), (18, 53), (18, 54), (18, 55), (18, 56), (18, 57), (18, 58), (18, 59), (18, 60), (18, 61), (18, 62), (18, 63), (19, 12), (19, 13), (19, 14), (19, 15), (19, 23), (19, 28), (19, 29), (19, 30), (19, 31), (19, 41), (19, 42), (19, 43), (19, 44), (19, 45), (19, 46), (19, 47), (19, 48), (19, 49), (19, 50), (19, 51), (19, 52), (19, 53), (19, 54), (19, 55), (19, 56), (19, 57), (19, 58), (19, 59), (19, 60), (19, 61), (19, 62), (19, 63), (20, 12), (20, 13), (20, 14), (20, 15), (20, 23), (20, 28), (20, 29), (20, 30), (20, 31), (20, 41), (20, 42), (20, 43), (20, 44), (20, 45), (20, 46), (20, 47), (20, 48), (20, 49), (20, 50), (20, 51), (20, 52), (20, 53), (20, 54), (20, 55), (20, 56), (20, 57), (20, 58), (20, 59), (20, 60), (20, 61), (20, 62), (20, 63), (21, 12), (21, 13), (21, 14), (21, 15), (21, 23), (21, 28), (21, 29), (21, 30), (21, 31), (21, 41), (21, 42), (21, 43), (21, 44), (21, 45), (21, 46), (21, 47), (21, 48), (21, 49), (21, 50), (21, 51), (21, 52), (21, 53), (21, 54), (21, 55), (21, 56), (21, 57), (21, 58), (21, 59), (21, 60), (21, 61), (21, 62), (21, 63), (22, 12), (22, 13), (22, 14), (22, 15), (22, 23), (22, 28), (22, 29), (22, 30), (22, 31), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 46), (22, 47), (22, 48), (22, 49), (22, 50), (22, 51), (22, 52), (22, 53), (22, 54), (22, 55), (22, 56), (22, 57), (22, 58), (22, 59), (22, 60), (22, 61), (22, 62), (22, 63), (24, 12), (24, 13), (24, 14), (24, 15), (24, 23), (24, 28), (24, 29), (24, 30), (24, 31), (24, 41), (24, 42), (24, 43), (24, 44), (24, 45), (24, 46), (24, 47), (24, 48), (24, 49), (24, 50), (24, 51), (24, 52), (24, 53), (24, 54), (24, 55), (24, 56), (24, 57), (24, 58), (24, 59), (24, 60), (24, 61), (24, 62), (24, 63), (25, 12), (25, 13), (25, 14), (25, 15), (25, 23), (25, 28), (25, 29), (25, 30), (25, 31), (25, 41), (25, 42), (25, 43), (25, 44), (25, 45), (25, 46), (25, 47), (25, 48), (25, 49), (25, 50), (25, 51), (25, 52), (25, 53), (25, 54), (25, 55), (25, 56), (25, 57), (25, 58), (25, 59), (25, 60), (25, 61), (25, 62), (25, 63), (26, 12), (26, 13), (26, 14), (26, 15), (26, 23), (26, 28), (26, 29), (26, 30), (26, 31), (26, 41), (26, 42), (26, 43), (26, 44), (26, 45), (26, 46), (26, 47), (26, 48), (26, 49), (26, 50), (26, 51), (26, 52), (26, 53), (26, 54), (26, 55), (26, 56), (26, 57), (26, 58), (26, 59), (26, 60), (26, 61), (26, 62), (26, 63), (27, 12), (27, 13), (27, 14), (27, 15), (27, 23), (27, 28), (27, 29), (27, 30), (27, 31), (27, 41), (27, 42), (27, 43), (27, 44), (27, 45), (27, 46), (27, 47), (27, 48), (27, 49), (27, 50), (27, 51), (27, 52), (27, 53), (27, 54), (27, 55), (27, 56), (27, 57), (27, 58), (27, 59), (27, 60), (27, 61), (27, 62), (27, 63), (32, 12), (32, 13), (32, 14), (32, 15), (32, 23), (32, 28), (32, 29), (32, 30), (32, 31), (32, 41), (32, 42), (32, 43), (32, 44), (32, 45), (32, 46), (32, 47), (32, 48), (32, 49), (32, 50), (32, 51), (32, 52), (32, 53), (32, 54), (32, 55), (32, 56), (32, 57), (32, 58), (32, 59), (32, 60), (32, 61), (32, 62), (32, 63), (33, 12), (33, 13), (33, 14), (33, 15), (33, 23), (33, 28), (33, 29), (33, 30), (33, 31), (33, 41), (33, 42), (33, 43), (33, 44), (33, 45), (33, 46), (33, 47), (33, 48), (33, 49), (33, 50), (33, 51), (33, 52), (33, 53), (33, 54), (33, 55), (33, 56), (33, 57), (33, 58), (33, 59), (33, 60), (33, 61), (33, 62), (33, 63), (34, 12), (34, 13), (34, 14), (34, 15), (34, 23), (34, 28), (34, 29), (34, 30), (34, 31), (34, 41), (34, 42), (34, 43), (34, 44), (34, 45), (34, 46), (34, 47), (34, 48), (34, 49), (34, 50), (34, 51), (34, 52), (34, 53), (34, 54), (34, 55), (34, 56), (34, 57), (34, 58), (34, 59), (34, 60), (34, 61), (34, 62), (34, 63), (35, 12), (35, 13), (35, 14), (35, 15), (35, 23), (35, 28), (35, 29), (35, 30), (35, 31), (35, 41), (35, 42), (35, 43), (35, 44), (35, 45), (35, 46), (35, 47), (35, 48), (35, 49), (35, 50), (35, 51), (35, 52), (35, 53), (35, 54), (35, 55), (35, 56), (35, 57), (35, 58), (35, 59), (35, 60), (35, 61), (35, 62), (35, 63), (36, 12), (36, 13), (36, 14), (36, 15), (36, 23), (36, 28), (36, 29), (36, 30), (36, 31), (36, 41), (36, 42), (36, 43), (36, 44), (36, 45), (36, 46), (36, 47), (36, 48), (36, 49), (36, 50), (36, 51), (36, 52), (36, 53), (36, 54), (36, 55), (36, 56), (36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36, 62), (36, 63), (37, 12), (37, 13), (37, 14), (37, 15), (37, 23), (37, 28), (37, 29), (37, 30), (37, 31), (37, 41), (37, 42), (37, 43), (37, 44), (37, 45), (37, 46), (37, 47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37, 53), (37, 54), (37, 55), (37, 56), (37, 57), (37, 58), (37, 59), (37, 60), (37, 61), (37, 62), (37, 63), (38, 12), (38, 13), (38, 14), (38, 15), (38, 23), (38, 28), (38, 29), (38, 30), (38, 31), (38, 41), (38, 42), (38, 43), (38, 44), (38, 45), (38, 46), (38, 47), (38, 48), (38, 49), (38, 50), (38, 51), (38, 52), (38, 53), (38, 54), (38, 55), (38, 56), (38, 57), (38, 58), (38, 59), (38, 60), (38, 61), (38, 62), (38, 63), (39, 12), (39, 13), (39, 14), (39, 15), (39, 23), (39, 28), (39, 29), (39, 30), (39, 31), (39, 41), (39, 42), (39, 43), (39, 44), (39, 45), (39, 46), (39, 47), (39, 48), (39, 49), (39, 50), (39, 51), (39, 52), (39, 53), (39, 54), (39, 55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 61), (39, 62), (39, 63), (40, 12), (40, 13), (40, 14), (40, 15), (40, 23), (40, 28), (40, 29), (40, 30), (40, 31), (40, 41), (40, 42), (40, 43), (40, 44), (40, 45), (40, 46), (40, 47), (40, 48), (40, 49), (40, 50), (40, 51), (40, 52), (40, 53), (40, 54), (40, 55), (40, 56), (40, 57), (40, 58), (40, 59), (40, 60), (40, 61), (40, 62), (40, 63)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_first : ∀ r ∈ fullPairs.map Prod.fst, domain.testBit r = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_second : ∀ r ∈ fullPairs.map Prod.snd, domain.testBit r = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : fullPairs.all (fun p => domain.testBit p.1 && domain.testBit p.2 &&
    !goal.testBit p.1 && goal.testBit p.2) = true := by decide

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (fullPairs.map Prod.fst) w, projBit (fullPairs.map Prod.snd) w)

private def flaggedNext (s : Nat) (ws : List Nat) : Bool :=
  nextD_cov mode domain (maskP fullPairs.length) (s + 2 - ws.length) (ws.map decorate)
    (fun _ child => !(tracked s (child.map Prod.fst)))

private theorem flagged_eq (s : Nat) (ws : List Nat) :
    flaggedNext s ws =
      nextD mode domain (s + 2 - ws.length) ws
        (fun _ child => coversP mode fullPairs child && !(tracked s child)) := by
  unfold flaggedNext decorate
  rw [nextD_cov_eq]
  rw [nextD_decor_eq mode (by decide) fullPairs pair_first pair_second]
  simp only [coversD_eq, List.map_map, Function.comp_def, show (fun x : Nat => x) = id from rfl, List.map_id]

private def blocks (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => !(ws == [goal])
  | r + 1 => !(flaggedNext r ws)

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
    ∀ d i, i < count d → RunD mode domain goal d (readState d i) → False := by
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
    simp only [blocks, Bool.not_eq_true', flagged_eq] at checked
    have step := nextD_complete run d rfl (readState (d + 1) i) (List.Perm.refl _)
      (fun _ child => coversP mode fullPairs child && !(tracked d child)) (by
        intro _ child hchild
        have covers := coversP_ok (u := mode) (d := domain) (T := goal)
          (by decide) fullPairs (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
          (show RunD mode domain (goal &&& domain) d child from by
            simpa only [(by decide : goal &&& domain = goal)] using hchild)
        have noTrack : tracked d child = false := by
          cases hb : tracked d child
          · rfl
          · obtain ⟨j, hj, eq⟩ := tracked_index hb
            have formed := Run.perm (ordered_perm child) hchild
            exact (ih j hj (eq.symm ▸ formed)).elim
        simp [covers, noTrack])
    exact Bool.noConfusion (step.symm.trans checked)

end Value71286.Free

namespace Value71286.Free

open Value71286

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
    ∀ k, 112 ≤ k → k < 122 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 10 112 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 122 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (span_5_112)))))))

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
    ∀ k, 48 ≤ k → k < 61 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 13 48 = true from by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 61 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (range_split span_6_32 (span_6_48)))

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
  · simp [count] at hi
  · simp [count] at hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi

end Value71286.Free

namespace Value71286.Free

open Value71286

private def goodStart (s : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ s + 1) && coversP mode fullPairs xs

private theorem validRaw : ((rawRoots.map (· &&& domain)).map (nrmD mode domain)).all
    (fun w => w == 0 || w == domain || decide (w ∈ seedRoots)) = true := by decide +kernel

private theorem good_seeds : ((List.range (cap + 1)).all fun d =>
    seedRoots.sublists.all fun xs => !goodStart d xs || tracked d xs) = true := by decide +kernel

theorem excludes : Lower mode domain (rawRoots.map (· &&& domain)) rawTarget (cap + 1) := by
  intro p bank reach supply
  by_contra! small
  have dom : domain &&& mask256 = domain := by decide
  have dom0 : domain.testBit 0 = true := by decide
  have nc : ¬ IsConst domain rawTarget := by unfold IsConst; decide
  obtain ⟨s, ws, cost, unique, nontrivial, members, run⟩ := normalized_run dom dom0 nc reach supply
  have inside (w : Nat) (hw : w ∈ ws) : w ∈ seedRoots := by
    have code := List.all_eq_true.mp validRaw w (members _ hw)
    have nt := nontrivial _ hw
    simpa [nt.1, nt.2] using code
  obtain ⟨zs, sub, perm⟩ := subset_perm_sublist (by decide : seedRoots.Nodup) unique inside
  rw [show nrmD mode domain rawTarget = goal from by decide] at run
  have run' := Run.perm perm run
  have sz := run_len run'
  have cov := coversP_ok (u := mode) (T := goal) dom fullPairs
    (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
    (show RunD mode domain (goal &&& domain) s zs from by
      simpa only [(by decide : goal &&& domain = goal)] using run')
  have sLt : s < cap + 1 := by omega
  have course := List.all_eq_true.mp good_seeds s (List.mem_range.mpr sLt)
  have checked := List.all_eq_true.mp course zs sub
  have htrack : tracked s zs = true := by simpa [goodStart, sz, cov] using checked
  obtain ⟨i, hi, state⟩ := tracked_index htrack
  exact no_run_table allStates s i hi (state.symm ▸ Run.perm (ordered_perm zs) run')

end Value71286.Free

namespace Value71286.Mono

private def rawBlock : Nat → Nat → List (List Nat)
  | 4, 0 => [[350, 624, 930, 1084, 1984], [372, 632, 930, 1054, 1984], [342, 632, 930, 1084, 1984], [94, 624, 930, 1340, 1984], [94, 368, 930, 1596, 1984], [112, 862, 930, 1084, 1984], [94, 112, 802, 1084, 1984], [94, 112, 930, 1852, 1984], [94, 892, 930, 1072, 1984], [90, 884, 930, 1084, 1984], [94, 372, 930, 1592, 1984], [350, 632, 930, 1076, 1984], [94, 884, 930, 1080, 1984], [94, 112, 930, 1084, 1856], [372, 602, 930, 1084, 1984], [94, 888, 930, 1076, 1984]]
  | 4, 1 => [[94, 372, 632, 1084, 1922], [94, 632, 930, 1332, 1984], [94, 880, 930, 1084, 1984], [94, 892, 930, 1084, 2000], [82, 892, 930, 1084, 1984], [90, 372, 930, 1596, 1984], [368, 606, 930, 1084, 1984], [372, 606, 930, 1080, 1984], [94, 892, 946, 1084, 1984], [86, 632, 930, 1340, 1984], [86, 888, 930, 1084, 1984]]
  | 5, 0 => [[372, 634, 930, 1084, 1984, 2014], [84, 350, 632, 930, 1084, 1984], [94, 308, 632, 930, 1340, 1984], [94, 624, 892, 930, 1084, 1984], [94, 372, 632, 802, 1084, 1984], [94, 884, 930, 1084, 1984, 2040], [94, 340, 632, 898, 1084, 1984], [94, 372, 930, 1080, 1660, 1984], [86, 320, 632, 930, 1084, 1984], [94, 372, 930, 1596, 1984, 2040], [340, 350, 632, 930, 1084, 1984], [94, 368, 576, 930, 1084, 1984], [94, 624, 930, 1084, 1404, 1984], [94, 112, 632, 930, 1340, 1984], [350, 632, 930, 1014, 1084, 1984], [94, 372, 930, 1018, 1596, 1984]]
  | 5, 1 => [[94, 112, 888, 930, 1084, 1984], [94, 374, 632, 930, 1084, 1986], [94, 374, 632, 930, 1084, 1984], [86, 382, 632, 930, 1084, 1984], [94, 112, 894, 930, 1084, 1984], [94, 112, 800, 930, 1084, 1984], [86, 632, 930, 1084, 1404, 1984], [30, 372, 632, 930, 1084, 1984], [30, 372, 632, 930, 1084, 1920], [80, 94, 892, 930, 1084, 1984], [94, 372, 632, 930, 1052, 1984], [372, 632, 930, 1086, 1984, 2014], [372, 606, 632, 930, 1084, 1984], [94, 372, 632, 930, 1852, 1984], [94, 372, 576, 930, 1080, 1984], [94, 372, 632, 1084, 1982, 1986]]
  | 5, 2 => [[94, 372, 600, 898, 1084, 1984], [94, 632, 930, 1084, 1396, 1984], [94, 112, 930, 1084, 1916, 1984], [94, 372, 632, 930, 1598, 1984], [94, 372, 568, 930, 1084, 1984], [94, 372, 568, 930, 1084, 1920], [350, 632, 930, 1084, 1984, 2036], [94, 372, 634, 930, 1084, 1986], [94, 372, 634, 930, 1084, 1984], [94, 308, 632, 930, 1084, 1984], [94, 308, 632, 930, 1084, 1920], [94, 372, 632, 930, 1044, 1984], [606, 632, 884, 930, 1084, 1984], [84, 94, 888, 930, 1084, 1984], [372, 632, 1084, 1118, 1954, 1984], [94, 368, 892, 930, 1084, 1984]]
  | 5, 3 => [[94, 632, 930, 1396, 1982, 1984], [94, 340, 600, 930, 1084, 1984], [52, 350, 632, 930, 1084, 1984], [94, 632, 930, 1014, 1340, 1984], [94, 112, 372, 930, 1596, 1984], [94, 382, 624, 930, 1084, 1984], [86, 632, 892, 930, 1084, 1984], [94, 884, 930, 1018, 1084, 1984], [94, 372, 632, 898, 1084, 1984], [94, 372, 632, 898, 1084, 1986], [86, 372, 624, 930, 1084, 1984], [94, 368, 888, 930, 1084, 1984], [372, 600, 606, 930, 1084, 1984], [48, 94, 892, 930, 1084, 1984], [350, 372, 888, 930, 1084, 1984], [94, 624, 884, 930, 1084, 1984]]
  | 5, 4 => [[94, 892, 930, 1010, 1084, 1984], [84, 94, 632, 930, 1340, 1984], [90, 372, 892, 930, 1084, 1984], [94, 632, 884, 930, 1084, 1984], [30, 372, 632, 930, 1024, 1984], [94, 112, 884, 930, 1084, 1984], [94, 372, 592, 930, 1084, 1984], [372, 632, 930, 1084, 1630, 1984], [94, 336, 632, 930, 1084, 1984], [94, 372, 930, 1656, 1982, 1984], [26, 372, 632, 930, 1084, 1984], [374, 632, 930, 1084, 1984, 2014], [94, 304, 632, 930, 1084, 1984], [94, 372, 568, 930, 1024, 1984], [94, 372, 632, 930, 1084, 1920], [94, 372, 632, 930, 1084, 2000]]
  | 5, 5 => [[94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1986], [94, 372, 632, 930, 1084, 1856], [112, 350, 632, 930, 1084, 1984], [30, 372, 632, 930, 1086, 1984], [94, 308, 632, 930, 1024, 1984], [94, 372, 888, 930, 1340, 1984], [86, 374, 632, 930, 1084, 1984], [94, 368, 632, 930, 1084, 1984], [94, 632, 930, 1340, 1984, 2036], [90, 368, 632, 930, 1084, 1984], [30, 308, 632, 930, 1084, 1984], [372, 632, 930, 1052, 1118, 1984], [94, 372, 930, 1084, 1656, 1984], [94, 372, 632, 930, 1076, 1984], [94, 632, 886, 930, 1084, 1984]]
  | 5, 6 => [[94, 368, 638, 930, 1084, 1984], [94, 372, 890, 930, 1084, 1984], [94, 372, 1084, 1656, 1954, 1984], [632, 930, 1084, 1118, 1396, 1984], [94, 382, 632, 930, 1076, 1984], [94, 372, 930, 1080, 1656, 1984], [94, 288, 632, 930, 1076, 1984], [94, 372, 632, 898, 1052, 1984], [94, 372, 600, 930, 1084, 1984], [350, 372, 632, 930, 1084, 1984], [372, 632, 930, 1084, 1374, 1984], [2, 94, 372, 632, 1084, 1920], [94, 288, 624, 930, 1084, 1984], [372, 632, 862, 930, 1084, 1984], [94, 632, 930, 1076, 1396, 1984], [94, 320, 632, 930, 1076, 1984]]
  | 5, 7 => [[94, 372, 632, 930, 1340, 1984], [94, 632, 930, 1084, 1908, 1984], [94, 372, 632, 930, 1086, 1986], [94, 372, 632, 930, 1086, 1984], [94, 632, 892, 930, 1076, 1984], [94, 372, 638, 930, 1080, 1984], [90, 372, 634, 930, 1084, 1984], [372, 606, 930, 1018, 1084, 1984], [94, 372, 888, 930, 1084, 1984], [94, 892, 930, 1084, 1984, 2032], [94, 372, 624, 930, 1076, 1984], [94, 372, 632, 930, 1048, 1984], [112, 372, 606, 930, 1084, 1984], [56, 94, 372, 930, 1596, 1984], [94, 372, 930, 1084, 1912, 1984], [94, 632, 930, 1076, 1404, 1984]]
  | 5, 8 => [[90, 372, 544, 930, 1084, 1984], [94, 372, 632, 946, 1084, 1984], [94, 340, 632, 930, 1084, 1984], [94, 930, 1084, 1396, 1656, 1984], [94, 368, 930, 1084, 1660, 1984], [94, 372, 624, 930, 1084, 1984], [56, 94, 884, 930, 1084, 1984], [94, 632, 1084, 1396, 1954, 1984], [86, 372, 632, 930, 1084, 1984], [82, 372, 632, 930, 1084, 1984], [94, 374, 634, 930, 1084, 1984], [88, 372, 606, 930, 1084, 1984], [30, 372, 568, 930, 1084, 1984], [94, 112, 892, 930, 1084, 1984], [94, 372, 632, 1084, 1954, 2014], [94, 372, 632, 1084, 1954, 1984]]
  | 5, 9 => [[94, 372, 568, 930, 1596, 1984], [94, 372, 632, 1084, 1920, 1954], [94, 632, 884, 930, 1596, 1984], [94, 372, 600, 930, 1052, 1984], [90, 372, 632, 930, 1084, 1984], [52, 94, 888, 930, 1084, 1984], [372, 632, 930, 1084, 1118, 1984], [94, 320, 624, 930, 1084, 1984], [94, 372, 544, 930, 1080, 1984], [90, 372, 638, 930, 1084, 1984], [56, 372, 606, 930, 1084, 1984], [372, 632, 930, 1118, 1982, 1984], [94, 372, 632, 930, 1342, 1984], [94, 368, 544, 930, 1084, 1984], [88, 94, 884, 930, 1084, 1984], [94, 372, 632, 930, 1080, 1984]]
  | 5, 10 => [[94, 374, 632, 930, 1086, 1984], [94, 372, 892, 930, 1080, 1984], [94, 112, 832, 930, 1084, 1984], [2, 340, 632, 930, 1084, 1984], [372, 606, 930, 1084, 1984, 2040], [90, 372, 576, 930, 1084, 1984], [94, 888, 930, 1014, 1084, 1984], [52, 94, 632, 930, 1340, 1984], [94, 888, 930, 1084, 1984, 2036], [94, 340, 632, 930, 1052, 1984], [90, 372, 930, 1084, 1660, 1984], [22, 372, 632, 930, 1084, 1984], [86, 288, 632, 930, 1084, 1984], [94, 372, 632, 930, 1072, 1984], [372, 930, 1084, 1118, 1656, 1984], [88, 94, 372, 930, 1596, 1984]]
  | 5, 11 => [[2, 372, 632, 930, 1052, 1984], [94, 372, 632, 898, 1024, 1084], [94, 308, 568, 930, 1084, 1984], [94, 368, 632, 930, 1080, 1984], [94, 372, 632, 930, 1596, 1984], [94, 372, 560, 930, 1084, 1984], [2, 372, 600, 930, 1084, 1984], [94, 372, 634, 930, 1086, 1984]]
  | 6, 0 => [[94, 372, 632, 930, 954, 1084, 1984], [94, 372, 632, 930, 1150, 1982, 1984], [94, 372, 632, 930, 1084, 1920, 1982], [94, 372, 632, 930, 1084, 1920, 1984], [94, 372, 632, 930, 1010, 1084, 1984], [94, 288, 372, 632, 930, 1084, 1984], [34, 94, 372, 632, 930, 1084, 1984], [88, 94, 372, 892, 930, 1084, 1984], [94, 632, 892, 930, 1084, 1984, 2036], [94, 372, 632, 930, 1084, 1404, 1984], [60, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 888, 930, 1084, 1984], [84, 94, 288, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1150, 1984], [24, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 894, 930, 1084, 1984]]
  | 6, 1 => [[94, 372, 632, 800, 930, 1084, 1984], [2, 94, 372, 632, 930, 1084, 1986], [2, 94, 372, 632, 930, 1084, 1984], [2, 372, 632, 930, 1084, 1984, 2014], [94, 372, 374, 632, 930, 1084, 1984], [94, 372, 632, 1024, 1084, 1954, 1984], [88, 94, 372, 576, 930, 1084, 1984], [94, 374, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1344, 1984], [94, 372, 608, 632, 930, 1084, 1984], [372, 632, 930, 1024, 1084, 1118, 1984], [94, 112, 372, 930, 1084, 1660, 1984], [94, 126, 372, 632, 930, 1084, 1984], [2, 94, 372, 632, 896, 1084, 1984], [94, 372, 632, 930, 1080, 1084, 1984], [94, 372, 632, 930, 1014, 1084, 1984]]
  | 6, 2 => [[94, 372, 632, 930, 1660, 1982, 1984], [52, 94, 320, 632, 930, 1084, 1984], [94, 112, 372, 632, 930, 1084, 1984], [30, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1982, 1984], [94, 372, 632, 930, 1052, 1984], [372, 606, 632, 930, 1084, 1984], [372, 632, 638, 930, 1084, 1984, 2014], [56, 94, 372, 930, 1084, 1660, 1984], [94, 372, 632, 898, 930, 1084, 1984], [94, 632, 930, 1084, 1396, 1984], [94, 372, 632, 884, 930, 1084, 1984], [94, 372, 632, 930, 994, 1084, 1984], [94, 340, 632, 930, 1084, 1984, 2014], [94, 372, 632, 636, 930, 1084, 1984], [94, 372, 568, 930, 1084, 1984]]
  | 6, 3 => [[94, 372, 930, 1024, 1084, 1656, 1984], [94, 372, 892, 930, 1084, 1984, 2040], [94, 372, 632, 1084, 1982, 1984, 2018], [94, 372, 634, 930, 1084, 1984], [2, 94, 372, 632, 1084, 1982, 1984], [94, 632, 930, 1014, 1084, 1404, 1984], [94, 308, 632, 930, 1084, 1984], [48, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 958, 1084, 1984], [94, 288, 372, 632, 930, 1340, 1984], [52, 94, 288, 632, 930, 1084, 1984], [94, 256, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1016, 1084, 1984], [94, 382, 632, 930, 1014, 1084, 1984], [94, 372, 632, 930, 1084, 1406, 1984], [94, 632, 930, 1024, 1084, 1396, 1984]]
  | 6, 4 => [[372, 576, 606, 632, 930, 1084, 1984], [94, 372, 632, 896, 930, 1024, 1084], [94, 372, 632, 928, 930, 1084, 1984], [94, 372, 632, 930, 1052, 1984, 2014], [94, 320, 632, 930, 1084, 1984, 2036], [94, 372, 632, 638, 930, 1084, 1984], [94, 372, 632, 898, 1084, 1984], [94, 372, 632, 930, 950, 1084, 1984], [94, 372, 930, 1018, 1084, 1660, 1984], [94, 372, 638, 930, 1084, 1984, 2040], [94, 372, 568, 930, 1084, 1982, 1984], [94, 632, 884, 930, 1084, 1984], [94, 372, 638, 930, 1018, 1084, 1984], [86, 94, 372, 632, 930, 1084, 1984], [2, 94, 374, 632, 930, 1084, 1984], [94, 632, 930, 1084, 1404, 1984, 2036]]
  | 6, 5 => [[94, 372, 632, 930, 1084, 1660, 1984], [94, 372, 632, 930, 1404, 1982, 1984], [94, 308, 632, 930, 1084, 1982, 1984], [94, 372, 632, 930, 1024, 1084, 1984], [94, 372, 632, 930, 1024, 1084, 2014], [94, 372, 632, 930, 1084, 1920], [94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1986], [94, 372, 380, 632, 930, 1084, 1984], [2, 88, 372, 632, 930, 1084, 1984], [94, 544, 632, 884, 930, 1084, 1984], [372, 382, 632, 930, 1084, 1984, 2014], [56, 94, 372, 576, 930, 1084, 1984], [94, 368, 632, 930, 1084, 1984], [2, 84, 372, 632, 930, 1084, 1984], [64, 94, 372, 632, 930, 1084, 1984]]
  | 6, 6 => [[320, 350, 372, 632, 930, 1084, 1984], [94, 372, 576, 632, 930, 1084, 1984], [52, 94, 372, 632, 930, 1024, 1984], [2, 94, 372, 634, 930, 1084, 1984], [94, 372, 930, 1084, 1656, 1984], [94, 372, 568, 632, 930, 1084, 1984], [94, 372, 544, 632, 930, 1596, 1984], [94, 372, 632, 930, 1076, 1984], [30, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1600, 1984], [94, 368, 632, 930, 1018, 1084, 1984], [32, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1954, 1984], [94, 372, 632, 930, 1084, 1340, 1984], [94, 372, 624, 930, 1084, 1984, 2036], [88, 94, 372, 930, 1084, 1660, 1984]]
  | 6, 7 => [[52, 94, 382, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1086, 1984], [56, 94, 372, 638, 930, 1084, 1984], [94, 372, 632, 930, 1084, 2014, 2018], [94, 372, 624, 930, 1014, 1084, 1984], [94, 368, 632, 930, 1084, 1984, 2040], [52, 94, 632, 930, 1084, 1404, 1984], [94, 372, 632, 930, 960, 1084, 1984], [94, 372, 632, 930, 990, 1084, 1984], [94, 112, 382, 632, 930, 1084, 1984], [94, 372, 606, 632, 930, 1084, 1984], [84, 94, 320, 632, 930, 1084, 1984], [94, 372, 632, 930, 1024, 1982, 1984], [94, 372, 632, 832, 930, 1084, 1984], [94, 372, 632, 930, 1018, 1084, 1984], [94, 288, 632, 930, 1084, 1984, 2036]]
  | 6, 8 => [[94, 372, 600, 930, 1084, 1984], [88, 94, 372, 544, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1984, 1986], [94, 372, 632, 930, 1084, 1984, 2004], [94, 372, 632, 930, 1084, 1984, 2008], [94, 372, 632, 930, 1084, 1984, 2012], [94, 372, 632, 930, 1084, 1984, 2014], [94, 372, 632, 930, 1084, 1984, 2016], [94, 372, 632, 930, 1084, 1984, 2018], [94, 372, 632, 930, 1084, 1984, 2032], [94, 372, 632, 930, 1084, 1984, 2036], [94, 372, 632, 930, 1084, 1984, 2038], [94, 372, 632, 930, 1084, 1984, 2040], [94, 372, 632, 930, 1084, 1984, 2042], [94, 372, 632, 930, 1084, 1984, 2044], [94, 372, 632, 930, 1084, 1984, 2046]]
  | 6, 9 => [[350, 372, 632, 930, 1084, 1984], [94, 372, 624, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1916, 1984], [88, 94, 372, 632, 930, 1084, 1984], [94, 372, 512, 632, 930, 1084, 1984], [94, 372, 632, 930, 1340, 1984], [94, 372, 632, 930, 1084, 1662, 1984], [84, 94, 372, 632, 930, 1084, 1984], [88, 94, 372, 638, 930, 1084, 1984], [94, 372, 632, 930, 1086, 1984], [94, 320, 372, 888, 930, 1084, 1984], [94, 308, 372, 632, 930, 1084, 1984], [94, 372, 888, 930, 1084, 1984], [90, 94, 372, 632, 930, 1084, 1984], [94, 320, 632, 930, 1014, 1084, 1984], [94, 372, 544, 930, 1084, 1984, 2040]]
  | 6, 10 => [[94, 112, 632, 892, 930, 1084, 1984], [94, 372, 632, 930, 1056, 1084, 1984], [94, 372, 544, 930, 1018, 1084, 1984], [94, 112, 372, 576, 930, 1084, 1984], [94, 340, 632, 930, 1084, 1984], [94, 372, 576, 930, 1018, 1084, 1984], [94, 372, 624, 930, 1084, 1984], [86, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1076, 1084, 1984], [94, 350, 372, 632, 930, 1084, 1984], [94, 372, 600, 632, 930, 1084, 1984], [94, 372, 382, 632, 930, 1084, 1984], [94, 320, 372, 632, 930, 1084, 1984], [80, 94, 372, 632, 930, 1084, 1984], [94, 112, 892, 930, 1084, 1984], [94, 116, 372, 632, 930, 1084, 1984]]
  | 6, 11 => [[52, 94, 632, 892, 930, 1084, 1984], [94, 372, 632, 1084, 1954, 1984], [94, 288, 372, 888, 930, 1084, 1984], [94, 372, 632, 930, 1022, 1084, 1984], [94, 290, 372, 632, 930, 1084, 1984], [94, 372, 600, 930, 1084, 1984, 2014], [90, 372, 632, 930, 1084, 1984], [52, 94, 372, 632, 930, 1084, 1984], [92, 94, 372, 632, 930, 1084, 1984], [372, 632, 930, 1084, 1118, 1984], [20, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 896, 930, 1084, 1984], [94, 372, 632, 930, 1076, 1984, 2036], [94, 372, 632, 930, 1084, 1148, 1984], [94, 372, 576, 930, 1084, 1984, 2040], [84, 94, 632, 930, 1084, 1404, 1984]]
  | 6, 12 => [[84, 94, 382, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1596, 1984], [94, 372, 632, 930, 1084, 1118, 1984], [30, 372, 632, 930, 1084, 1982, 1984], [94, 632, 892, 930, 1014, 1084, 1984], [94, 372, 546, 632, 930, 1084, 1984], [94, 372, 632, 930, 1080, 1984, 2040], [372, 632, 930, 1084, 1150, 1984, 2014], [94, 372, 632, 930, 1012, 1084, 1984], [2, 94, 372, 632, 930, 1086, 1984], [94, 372, 632, 930, 1084, 1656, 1984], [56, 94, 372, 632, 930, 1024, 1984], [94, 372, 892, 930, 1018, 1084, 1984], [28, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1080, 1984], [56, 94, 372, 892, 930, 1084, 1984]]
  | 6, 13 => [[94, 372, 544, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1088, 1984], [2, 28, 372, 632, 930, 1084, 1984], [66, 94, 372, 632, 930, 1084, 1984], [94, 576, 632, 884, 930, 1084, 1984], [94, 372, 632, 634, 930, 1084, 1984], [94, 120, 372, 632, 930, 1084, 1984], [94, 372, 930, 1084, 1660, 1984, 2040], [94, 112, 320, 632, 930, 1084, 1984], [94, 288, 632, 930, 1014, 1084, 1984], [94, 112, 372, 638, 930, 1084, 1984], [86, 372, 632, 930, 1014, 1084, 1984], [94, 112, 372, 544, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1980, 1984], [56, 94, 372, 632, 930, 1084, 1984], [94, 112, 372, 892, 930, 1084, 1984]]
  | 6, 14 => [[94, 112, 288, 632, 930, 1084, 1984], [90, 372, 632, 930, 1018, 1084, 1984], [28, 94, 372, 632, 930, 1024, 1984], [56, 94, 372, 544, 930, 1084, 1984], [94, 372, 632, 892, 930, 1084, 1984], [94, 372, 632, 930, 1596, 1984], [94, 372, 632, 930, 1084, 1396, 1984], [94, 340, 372, 632, 930, 1084, 1984], [94, 352, 372, 632, 930, 1084, 1984], [94, 372, 632, 898, 1084, 1984, 2014], [94, 112, 632, 930, 1084, 1404, 1984], [94, 372, 632, 930, 1052, 1084, 1984], [84, 94, 632, 892, 930, 1084, 1984], [94, 368, 372, 632, 930, 1084, 1984], [94, 382, 632, 930, 1084, 1984, 2036]]
  | 7, 0 => [[94, 288, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1404, 1984], [94, 372, 632, 930, 1084, 1150, 1984], [2, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1014, 1084, 1984], [94, 112, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1982, 1984], [94, 372, 632, 638, 930, 1084, 1984], [94, 372, 632, 930, 1084, 1660, 1984], [94, 372, 632, 930, 1024, 1084, 1984], [94, 372, 632, 930, 1084, 1984], [64, 94, 372, 632, 930, 1084, 1984], [94, 372, 576, 632, 930, 1084, 1984], [32, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1018, 1084, 1984], [94, 372, 632, 930, 1084, 1984, 2014]]
  | 7, 1 => [[94, 372, 632, 930, 1084, 1984, 2018], [94, 372, 632, 930, 1084, 1984, 2036], [94, 372, 632, 930, 1084, 1984, 2040], [94, 372, 632, 930, 1084, 1984, 2044], [88, 94, 372, 632, 930, 1084, 1984], [84, 94, 372, 632, 930, 1084, 1984], [94, 372, 382, 632, 930, 1084, 1984], [94, 320, 372, 632, 930, 1084, 1984], [94, 372, 632, 930, 1022, 1084, 1984], [52, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 896, 930, 1084, 1984], [28, 94, 372, 632, 930, 1084, 1984], [94, 372, 544, 632, 930, 1084, 1984], [56, 94, 372, 632, 930, 1084, 1984], [94, 372, 632, 892, 930, 1084, 1984]]
  | 8, 0 => [[94, 372, 632, 930, 1084, 1984]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 4, 0 => [359381923351146781, 1135413933505867205, 1850939552384121965, 2004524342765251357, 2380003363076733213, 2710238644337062749, 3162015091762861725, 3473196533366969117, 4769480858273759805, 5927723214349671493, 6621334779479220157, 6791378921553916701, 7609686260068424637, 9927650305187549853, 11428046046667972197, 12207831997677817629]
  | 4, 1 => [12292319264886488233, 13350568683349869853, 14394484388420902173, 14506853802109620857, 14546593742266609253, 14767466418524160069, 15740529641922717533, 16139002234433261893, 16154776578380665721, 16311064553147175533, 16780468535750869613]
  | 5, 0 => [24318837575256311, 45728468477321397, 211063635411140669, 245777831966352117, 589341109464558077, 744852733936247709, 796167224460498109, 870226785929353173, 1008902461049834769, 1111935885805010845, 1281982754628979637, 1331392109234585153, 1354547428018341109, 1417329600657699689, 1488206119190871895, 1784731599379414839]
  | 5, 1 => [1886733583261393769, 1995223317563891069, 1995223317563891071, 2370280354825626927, 2444192267754939903, 2498271949943660769, 3002953314652074469, 3114138314017275325, 3114138314017275389, 3126618737605969109, 3242969067040567965, 3285276616653889111, 3288114118764655509, 3357546222259591805, 3417987785349577881, 3424308517562606587]
  | 5, 2 => [3465745969868086333, 3492876675840487061, 3601555969816659189, 3714801686566782759, 3783383587607471165, 3783383587607471229, 3965527772064270573, 4092610938173421637, 4092610938173421639, 4208493736040799037, 4208493736040799101, 4270970881002738549, 4363271189899765589, 4457370077117121717, 4535330860185488877, 4580141942283061237]
  | 5, 3 => [4609357025564638111, 4685397577481661949, 4813770858040940245, 5216111358891755863, 5219739321352805917, 5371054122974340319, 5602508338194641957, 5655510477867496247, 5736774533049491229, 5736774533049491231, 5791262471969514717, 5851161932752693865, 5939502256642915237, 6011023387644279797, 6134019460775757181, 6318475751129114653]
  | 5, 4 => [6383363467557866167, 6395446250322533557, 6419280235449250349, 6462795659168392533, 6683500374080113113, 6688411511954523677, 6802402110098844085, 6919970927575768549, 6980887199823953609, 7007215545708012927, 7045381110191130337, 7304027180125276943, 7305134215243567913, 7352745647670308953, 7354976322889250109, 7354976322889250157]
  | 5, 5 => [7354976322889250173, 7354976322889250175, 7354976322889250301, 7371066081273385257, 7468823878954120551, 7777855796103640921, 7824380305492944253, 7892934583287414967, 7910515860176940393, 8031525667777662701, 8134386165266784181, 8187780346662319101, 8309018406977479813, 8311481140601645597, 8382978136851420629, 8436975208925236063]
  | 5, 6 => [8467974544670486527, 8559445021406774087, 8939629350319614741, 9049015719781393157, 9086796792669445023, 9579597915803043753, 9717055822818036225, 9848781788898169341, 10466193568974181853, 10600853544009105533, 10917401028205422821, 10980850218941215229, 11026744641182357953, 11273084988986939013, 11293949842668910109, 11306461860028999713]
  | 5, 7 => [11352406423518904445, 11487736877099799701, 11709661887826095397, 11709661887826095399, 11710481216772163285, 11718899418005736999, 11723833703099977131, 11764914366441401615, 11821810406122598525, 11841105109166201197, 11935385450049176573, 11952340196914258545, 11993438816658115317, 12089172609048535333, 12308911241231303965, 12321951656631080693]
  | 5, 8 => [12576699210660414633, 12619815939314881005, 12710662165948442205, 12818916880568766301, 12863388919649159413, 12963387264011347029, 13027980574255923493, 13076841749125519477, 13252687588612774069, 13620017860365418809, 13699441373928411253, 13841598045428904989, 14106345578253645565, 14148410324119460085, 14189683275360638179, 14189683275360638205]
  | 5, 9 => [14235267460057710141, 14432361584448801189, 14457655860427705173, 14578200824822859965, 14663701495724982177, 14829252499025839317, 14914831128835081189, 15023630834202431457, 15181921877692418809, 15221160180218524215, 15306988964203161277, 15328755851276334935, 15707091988455749671, 15843581725050161889, 15947921376429492741, 16064347452762940625]
  | 5, 10 => [16087281826336597333, 16210269001797068957, 16260921092601332801, 16389775074931704585, 16429818339488855285, 16511253668554385417, 16744265446374116183, 16767328672231251157, 16814106943438413037, 16822669421797120317, 16860061071999874221, 16885513804129851381, 16911823443329796977, 17092349266725111209, 17402783236215611605, 17416593567031210501]
  | 5, 11 => [17436837122703120841, 17530151104809689861, 17608181156086275197, 17647888804012801429, 17806860195339489149, 18010443917675422485, 18027435722494269513, 18184669446946128029]
  | 6, 0 => [87002455521247443, 157256340934782029, 307112832230993343, 307112832230993345, 379091633144680923, 410637720353782905, 434157245954673259, 450398078600097645, 480000929975120821, 563315139969272085, 677752269212712181, 705785842370141961, 780882603183488665, 920570604276463167, 1149406990664598177, 1261818222385361055]
  | 6, 1 => [1315897904574086017, 1491183515549544777, 1491183515549544779, 1674221106318144003, 1733834272842128103, 1867006144727581217, 1922295818281055305, 1995223317563891071, 2076673572107772929, 2189640334578457985, 2193426285639517937, 2225098710364321269, 2432721849903104615, 2460835862794075209, 2493780961873413489, 2675210222308245567]
  | 6, 2 => [2848574673911942335, 2936781848351651801, 3028303387232480873, 3114138314017275325, 3148439965029337855, 3242969067040567965, 3288114118764655509, 3305124585073011159, 3323621850392620365, 3374328990867233899, 3492876675840487061, 3507322416270117821, 3645216199255484619, 3719817134896232063, 3754472755861869973, 3783383587607471165]
  | 6, 3 => [3801473721149361017, 3833062557395155645, 3859909409246693519, 4092610938173421639, 4113447505095970623, 4178113676752749191, 4208493736040799037, 4357202403818412393, 4381836094999643319, 4408067820983441273, 4526187885562615289, 4548195740009868569, 4673571642920368049, 4763948650577567933, 4918000704906117439, 5098679696002369081]
  | 6, 4 => [5166298329734998617, 5195473228602232265, 5200268283243811329, 5298955535013868863, 5503707980053831577, 5728652305618713503, 5736774533049491229, 6058740981259755135, 6071708290446819495, 6216532453021904495, 6301714279658367679, 6462795659168392533, 6597192412073468053, 6722713418315004399, 6850936520874903881, 6994223658130780405]
  | 6, 5 => [7017768911789852693, 7134553915172284351, 7250304849892063167, 7349125207834909065, 7349125207834909079, 7354976322889250109, 7354976322889250173, 7354976322889250175, 7363370268944633501, 7400166558479260301, 7406345996653546993, 7449166906895791495, 7787169109309364201, 7910515860176940393, 7930604014263024841, 8005807537207747737]
  | 6, 6 => [8027836292371011737, 8033316337313293345, 8057251583751962617, 8282780534010543425, 8311481140601645597, 8317676207973618505, 8334284814058539713, 8382978136851420629, 8411424076972853703, 8531127343928353537, 8588210496467217791, 8770154625765202809, 8773805653016516683, 8787329651666636373, 8838643614369587469, 9018409768124824557]
  | 6, 7 => [9081083089598806631, 9144585115973823359, 9184692267336819287, 9259162271192847101, 9285079263895703031, 9285381783981331045, 9294041535541994589, 9528915888881863625, 9529269518584572375, 9548074718299323123, 9566411164480305855, 9611446502503575865, 9705095722456927283, 9884363214295695009, 10236168427897445011, 10321869309428848697]
  | 6, 8 => [10466193568974181853, 10490761128002664297, 10529842394243180675, 10529842394243180693, 10529842394243180697, 10529842394243180701, 10529842394243180703, 10529842394243180705, 10529842394243180707, 10529842394243180721, 10529842394243180725, 10529842394243180727, 10529842394243180729, 10529842394243180731, 10529842394243180733, 10529842394243180735]
  | 6, 9 => [10600853544009105533, 10693847849586959505, 11015199012419511061, 11102299494684931297, 11179798924161744481, 11352406423518904445, 11372454476726698047, 11471739635101774013, 11658331874700154487, 11709661887826095399, 11774770832277769945, 11787568248951542565, 11821810406122598525, 11964049562522772307, 11999704827020091523, 12085541955669369329]
  | 6, 10 => [12263076800059313401, 12350857756626177577, 12485649678387146827, 12488443554190571329, 12710662165948442205, 12955597568600429995, 12963387264011347029, 13252687588612774069, 13379566829993765533, 13410374188055947271, 13555970565775085481, 13683299819425810975, 13834124759702012377, 13901270710037167753, 14148410324119460085, 14156125451823838181]
  | 6, 11 => [14156256768161815325, 14189683275360638205, 14390547710829982073, 14531002067375840887, 14564846704249446067, 14621224534772404479, 14663701495724982177, 14710619085701312029, 14906277249369719829, 14914831128835081189, 14920500193970823549, 14932846172438093409, 14950213839741776269, 15012629113049169429, 15022364831884394449, 15086855492817558653]
  | 6, 12 => [15163872491983377159, 15241783423487216981, 15255307422137332575, 15299248035513713471, 15309974862106581823, 15436226093225845699, 15544313658033833693, 15556220397449791159, 15559357511040720093, 15583242024322251169, 15727140041663547369, 15733950844128953813, 15737083520710820823, 16057942601616767701, 16064347452762940625, 16276375365674326349]
  | 6, 13 => [16329145015317852353, 16525987545187666177, 16604117899583575473, 16672305161079882123, 16771764058262702801, 16827766980852047379, 16839531435206407569, 16873790938172562237, 16937198610517451725, 17022961861381413667, 17118458803053725951, 17136074352324498327, 17172538485242450913, 17240498473802044117, 17247309276267450561, 17349334055514793717]
  | 6, 14 => [17407146500730730797, 17540279854030696807, 17571301033755268545, 17665447873297306825, 17734382746338069141, 17806860195339489149, 17982057399716653245, 17996780511248264965, 17996785504332258873, 18060035832614657727, 18106217958517004473, 18234911075955265333, 18238904815753235901, 18376662145487988073, 18437198425419444647]
  | 7, 0 => [410637720353782905, 563315139969272085, 920570604276463167, 1491183515549544779, 2675210222308245567, 3028303387232480873, 3148439965029337855, 5728652305618713503, 7017768911789852693, 7349125207834909065, 7354976322889250173, 8005807537207747737, 8033316337313293345, 8770154625765202809, 10236168427897445011, 10529842394243180703]
  | 7, 1 => [10529842394243180707, 10529842394243180725, 10529842394243180729, 10529842394243180733, 11102299494684931297, 11471739635101774013, 13683299819425810975, 13834124759702012377, 14531002067375840887, 14710619085701312029, 14932846172438093409, 16057942601616767701, 16329145015317852353, 17247309276267450561, 17734382746338069141]
  | 8, 0 => [7354976322889250173]
  | _, _ => []

end Value71286.Mono

namespace Value71286.Mono

open Value71286

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 4 => 27
  | 5 => 184
  | 6 => 239
  | 7 => 31
  | 8 => 1
  | _ => 0

private def readState (d i : Nat) : List Nat := (rawBlock d (i / 16)).getD (i % 16) []

private def keyAt (d i : Nat) : Nat := (keyBlock d (i / 16)).getD (i % 16) 0

private def lookup (d : Nat) (ws : List Nat) : Nat :=
  bsr (keyAt d) (key (ordered ws)) 12 0 (count d)

private def tracked (d : Nat) (ws : List Nat) : Bool :=
  let i := lookup d ws
  decide (i < count d) && (readState d i == ordered ws)

private theorem tracked_index {d : Nat} {ws : List Nat} (yes : tracked d ws = true) :
    ∃ i < count d, readState d i = ordered ws := by
  simp only [tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  exact ⟨lookup d ws, yes.1, yes.2⟩

def domain : Nat := 2047
def rawTarget : Nat := 1810
def goal : Nat := 1810
def rawRoots : List Nat := [372, 632, 94, 930, 1084, 1984]
def mode : Bool := false
def cap : Nat := 8

def seedRoots : List Nat := [94, 372, 632, 930, 1084, 1984]

private def fullPairs : List (Nat × Nat) := [(0, 1), (0, 4), (0, 8), (0, 9), (0, 10), (2, 1), (2, 4), (2, 8), (2, 9), (2, 10), (3, 1), (3, 4), (3, 8), (3, 9), (3, 10), (5, 1), (5, 4), (5, 8), (5, 9), (5, 10), (6, 1), (6, 4), (6, 8), (6, 9), (6, 10), (7, 1), (7, 4), (7, 8), (7, 9), (7, 10)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_first : ∀ r ∈ fullPairs.map Prod.fst, domain.testBit r = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pair_second : ∀ r ∈ fullPairs.map Prod.snd, domain.testBit r = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : fullPairs.all (fun p => domain.testBit p.1 && domain.testBit p.2 &&
    !goal.testBit p.1 && goal.testBit p.2) = true := by decide

private def decorate (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (fullPairs.map Prod.fst) w, projBit (fullPairs.map Prod.snd) w)

private def flaggedNext (s : Nat) (ws : List Nat) : Bool :=
  nextD_cov mode domain (maskP fullPairs.length) (s + 2 - ws.length) (ws.map decorate)
    (fun _ child => !(tracked s (child.map Prod.fst)))

private theorem flagged_eq (s : Nat) (ws : List Nat) :
    flaggedNext s ws =
      nextD mode domain (s + 2 - ws.length) ws
        (fun _ child => coversP mode fullPairs child && !(tracked s child)) := by
  unfold flaggedNext decorate
  rw [nextD_cov_eq]
  rw [nextD_decor_eq mode (by decide) fullPairs pair_first pair_second]
  simp only [coversD_eq, List.map_map, Function.comp_def, show (fun x : Nat => x) = id from rfl, List.map_id]

private def blocks (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => !(ws == [goal])
  | r + 1 => !(flaggedNext r ws)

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
    ∀ d i, i < count d → RunD mode domain goal d (readState d i) → False := by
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
    simp only [blocks, Bool.not_eq_true', flagged_eq] at checked
    have step := nextD_complete run d rfl (readState (d + 1) i) (List.Perm.refl _)
      (fun _ child => coversP mode fullPairs child && !(tracked d child)) (by
        intro _ child hchild
        have covers := coversP_ok (u := mode) (d := domain) (T := goal)
          (by decide) fullPairs (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
          (show RunD mode domain (goal &&& domain) d child from by
            simpa only [(by decide : goal &&& domain = goal)] using hchild)
        have noTrack : tracked d child = false := by
          cases hb : tracked d child
          · rfl
          · obtain ⟨j, hj, eq⟩ := tracked_index hb
            have formed := Run.perm (ordered_perm child) hchild
            exact (ih j hj (eq.symm ▸ formed)).elim
        simp [covers, noTrack])
    exact Bool.noConfusion (step.symm.trans checked)

end Value71286.Mono

namespace Value71286.Mono

open Value71286

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_16 :
    ∀ k, 16 ≤ k → k < 27 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 11 16 = true from by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 27 → blocks 4 (readState 4 k) = true :=
  range_split span_4_0 (span_4_16)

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
    ∀ k, 176 ≤ k → k < 184 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 8 176 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 184 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (range_split span_5_112 (range_split span_5_128 (range_split span_5_144 (range_split span_5_160 (span_5_176)))))))))))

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
    ∀ k, 64 ≤ k → k < 80 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 64 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_80 :
    ∀ k, 80 ≤ k → k < 96 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 80 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_96 :
    ∀ k, 96 ≤ k → k < 112 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 96 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_112 :
    ∀ k, 112 ≤ k → k < 128 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 112 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_128 :
    ∀ k, 128 ≤ k → k < 144 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 128 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_144 :
    ∀ k, 144 ≤ k → k < 160 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 144 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_160 :
    ∀ k, 160 ≤ k → k < 176 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 160 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_176 :
    ∀ k, 176 ≤ k → k < 192 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 176 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_192 :
    ∀ k, 192 ≤ k → k < 208 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 192 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_208 :
    ∀ k, 208 ≤ k → k < 224 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 16 208 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_6_224 :
    ∀ k, 224 ≤ k → k < 239 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 15 224 = true from by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 239 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (range_split span_6_32 (range_split span_6_48 (range_split span_6_64 (range_split span_6_80 (range_split span_6_96 (range_split span_6_112 (range_split span_6_128 (range_split span_6_144 (range_split span_6_160 (range_split span_6_176 (range_split span_6_192 (range_split span_6_208 (span_6_224))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 7 (readState 7 k) = true :=
  span_ok (show span (fun k => blocks 7 (readState 7 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_7_16 :
    ∀ k, 16 ≤ k → k < 31 → blocks 7 (readState 7 k) = true :=
  span_ok (show span (fun k => blocks 7 (readState 7 k)) 15 16 = true from by decide +kernel)

private theorem all_7 :
    ∀ k, 0 ≤ k → k < 31 → blocks 7 (readState 7 k) = true :=
  range_split span_7_0 (span_7_16)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_8_0 :
    ∀ k, 0 ≤ k → k < 1 → blocks 8 (readState 8 k) = true :=
  span_ok (show span (fun k => blocks 8 (readState 8 k)) 1 0 = true from by decide +kernel)

private theorem all_8 :
    ∀ k, 0 ≤ k → k < 1 → blocks 8 (readState 8 k) = true :=
  span_8_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 9 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 9) + 9 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi
  · exact all_8 i (Nat.zero_le i) hi

end Value71286.Mono

namespace Value71286.Mono

open Value71286

private def goodStart (s : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ s + 1) && coversP mode fullPairs xs

private theorem validRaw : ((rawRoots.map (· &&& domain)).map (nrmD mode domain)).all
    (fun w => w == 0 || w == domain || decide (w ∈ seedRoots)) = true := by decide +kernel

private theorem good_seeds : ((List.range (cap + 1)).all fun d =>
    seedRoots.sublists.all fun xs => !goodStart d xs || tracked d xs) = true := by decide +kernel

theorem excludes : Lower mode domain (rawRoots.map (· &&& domain)) rawTarget (cap + 1) := by
  intro p bank reach supply
  by_contra! small
  have dom : domain &&& mask256 = domain := by decide
  have dom0 : domain.testBit 0 = true := by decide
  have nc : ¬ IsConst domain rawTarget := by unfold IsConst; decide
  obtain ⟨s, ws, cost, unique, nontrivial, members, run⟩ := normalized_run dom dom0 nc reach supply
  have inside (w : Nat) (hw : w ∈ ws) : w ∈ seedRoots := by
    have code := List.all_eq_true.mp validRaw w (members _ hw)
    have nt := nontrivial _ hw
    simpa [nt.1, nt.2] using code
  obtain ⟨zs, sub, perm⟩ := subset_perm_sublist (by decide : seedRoots.Nodup) unique inside
  rw [show nrmD mode domain rawTarget = goal from by decide] at run
  have run' := Run.perm perm run
  have sz := run_len run'
  have cov := coversP_ok (u := mode) (T := goal) dom fullPairs
    (by simpa only [(by decide : goal &&& domain = goal)] using pairs_valid)
    (show RunD mode domain (goal &&& domain) s zs from by
      simpa only [(by decide : goal &&& domain = goal)] using run')
  have sLt : s < cap + 1 := by omega
  have course := List.all_eq_true.mp good_seeds s (List.mem_range.mpr sLt)
  have checked := List.all_eq_true.mp course zs sub
  have htrack : tracked s zs = true := by simpa [goodStart, sz, cov] using checked
  obtain ⟨i, hi, state⟩ := tracked_index htrack
  exact no_run_table allStates s i hi (state.symm ▸ Run.perm (ordered_perm zs) run')

end Value71286.Mono

namespace Value71286
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fn (x : Fin 6 → Bool) : Bool := (2194988273663 : Nat).testBit (tableIndex x)

namespace Free
def row (i : Fin 64) (j : Fin 6) := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).getD i.val 0 |>.testBit j.val
set_option maxRecDepth 12000 in
lemma rows : ∀ i : Fin 64, rawRoots.map (·.testBit i.val) = List.ofFn (row i) := by decide +kernel
set_option maxRecDepth 12000 in
lemma truth : ∀ i : Fin 64, rawTarget.testBit i.val = fn (row i) := by decide +kernel
lemma inside (i : ℕ) : domain.testBit i = true ↔ i < 64 := by
  by_cases h : i < 64
  · exact iff_of_true ((by decide +kernel : ∀ j : Fin 64, domain.testBit j.val = true) ⟨i,h⟩) h
  · have hz : domain.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : domain < 2^64) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [h,hz]
theorem lower (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x) = fn x)
    (nn : mode = false → ∀ g ∈ C.gates, isNotGate g = false) :
    8 ≤ C.gates.countP (fun g => !isNotGate g) := by
  obtain ⟨p,bank,cost,reach,av⟩ := projected_circuit (u:=mode) (by decide : domain &&& mask256 = domain) (by decide)
    inside rows truth (by decide) fan ev nn
  exact le_trans (excludes p bank reach av) cost
end Free

namespace Mono
def row (i : Fin 11) (j : Fin 6) := ([0, 12, 21, 22, 23, 27, 39, 40, 41, 42, 48] : List Nat).getD i.val 0 |>.testBit j.val
set_option maxRecDepth 12000 in
lemma rows : ∀ i : Fin 11, rawRoots.map (·.testBit i.val) = List.ofFn (row i) := by decide +kernel
set_option maxRecDepth 12000 in
lemma truth : ∀ i : Fin 11, rawTarget.testBit i.val = (fun x => !(fn x)) (row i) := by decide +kernel
lemma inside (i : ℕ) : domain.testBit i = true ↔ i < 11 := by
  by_cases h : i < 11
  · exact iff_of_true ((by decide +kernel : ∀ j : Fin 11, domain.testBit j.val = true) ⟨i,h⟩) h
  · have hz : domain.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : domain < 2^11) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [h,hz]
theorem lower (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x) = (fun x => !(fn x)) x)
    (nn : mode = false → ∀ g ∈ C.gates, isNotGate g = false) :
    9 ≤ C.gates.countP (fun g => !isNotGate g) := by
  obtain ⟨p,bank,cost,reach,av⟩ := projected_circuit (u:=mode) (by decide : domain &&& mask256 = domain) (by decide)
    inside rows truth (by decide) fan ev nn
  exact le_trans (excludes p bank reach av) cost
end Mono

lemma length_sum (gs : List Gate) : gs.countP isNotGate + gs.countP (fun g => !isNotGate g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases hn : isNotGate g <;> simp [List.countP_cons,hn] <;> omega
lemma same_inv : OneInvert.isNeg = isNotGate := by
  funext g
  cases g with | mk op inputs => cases op <;> rfl
theorem lower (s : Nat) (h : HasCircuitSize 6 fn s) : 10 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := h
  have nnpos : 0 < C.gates.countP isNotGate := by
    by_contra! no
    have none := List.countP_eq_zero.mp (show C.gates.countP isNotGate = 0 by omega)
    have ao (g : Gate) (hg : g ∈ C.gates) : OneInvert.AO g := by
      obtain ⟨ops,_⟩ := fan g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
      rcases ops with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (none g hg (by simp [isNotGate,e])).elim
    have comp := OneInvert.scan_below C.gates ao (by simp)
      (OneInvert.ofFn_below (x:=fun _ : Fin 6 => false) (y:=fun _ => true) (fun _ _ => rfl)) C.output
    change C.eval (List.ofFn (fun _ : Fin 6 => false)) = true → C.eval (List.ofFn (fun _ : Fin 6 => true)) = true at comp
    have bad := comp ((ev _).trans (by decide : fn (fun _ => false) = true))
    rw [ev, (by decide : fn (fun _ => true) = false)] at bad
    contradiction
  by_cases one : C.gates.countP isNotGate = 1
  · obtain ⟨Q,cost,ao,eval⟩ := OneInvert.one_not_reduce C fan (by rw [same_inv]; exact one) fn (by decide) (by decide) ev
    have qfan : FanInTwo Q := by
      intro g hg
      obtain ⟨ops,len⟩ := ao g hg
      exact ⟨by rcases ops with e|e <;> simp [e],len⟩
    have m := Mono.lower Q qfan eval (fun _ g hg => by
      rcases (ao g hg).1 with e|e <;> simp [isNotGate,e])
    have l := List.countP_le_length (p:=fun g => !isNotGate g) (l:=Q.gates)
    change Q.gates.length+1 ≤ C.gates.length at cost
    change C.gates.length ≤ s at sz
    omega
  · have l := Free.lower C fan ev (fun h => Bool.noConfusion h)
    have total := length_sum C.gates
    change C.gates.length ≤ s at sz
    omega

def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [0,1]⟩, ⟨.and, [2,3]⟩, ⟨.and, [2,6]⟩, ⟨.and, [3,7]⟩, ⟨.or, [4,10]⟩, ⟨.or, [5,9]⟩, ⟨.and, [11,12]⟩, ⟨.or, [8,13]⟩, ⟨.not, [14]⟩], 15⟩
lemma upper : HasCircuitSize 6 fn 10 := ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩
end Value71286
end Donor_aux

theorem Donor : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2194988273663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2194988273663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := ⟨Donor_aux.Value71286.upper, Donor_aux.Value71286.lower⟩
end PEqualNP.Outside.V_meta_95150__k11_aux
namespace PEqualNP.Outside.V_meta_95150__k11_aux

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
end PEqualNP.Outside.V_meta_95150__k11_aux

namespace PEqualNP.Outside.V_meta_95150__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ValueRestriction.CircuitProof

def f7 (x : Fin 7 → Bool) := (6151767004821813119 * 2^64 + 6295882192897669119 : ℕ).testBit (tableIndex x)
def f6 (x : Fin 6 → Bool) := (2194988273663 : ℕ).testBit (tableIndex x)
def pin : Fin 7 → Stat := ![Sum.inl true, Sum.inr 3, Sum.inr 5, Sum.inr 2, Sum.inr 4, Sum.inr 0, Sum.inr 1]
theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 11 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, f7 (Function.update x 0 true) ≠ f7 (Function.update x 0 false) :=
    ⟨fun j => (10 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 6 (pin j) := by
    intro j
    fin_cases j <;> norm_num [pin,Stat.Valid]
  have cofactor : ∀ y : Fin 6 → Bool,
      f7 (Function.update (fun j => Stat.val (List.ofFn y) (pin j)) 0 true) = f6 y := by
    decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, f6 x ≠ f6 y :=
    ⟨fun _ => true, fun _ => false, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 0 true dep pin valid _ cofactor nc
  have floor := PEqualNP.Outside.V_meta_95150__k11_aux.Donor.2 u hs
  omega

def upperCircuit : Circuit := ⟨[
  ⟨.and,[5,6]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.and,[3,8]⟩,
  ⟨.or,[2,9]⟩,
  ⟨.or,[5,6]⟩,
  ⟨.or,[3,11]⟩,
  ⟨.and,[1,12]⟩,
  ⟨.or,[4,13]⟩,
  ⟨.and,[10,14]⟩,
  ⟨.and,[0,15]⟩,
  ⟨.not,[16]⟩],17⟩
theorem upper : HasCircuitSize 7 f7 11 := by
  refine ⟨upperCircuit, ?_, by decide, by decide +kernel⟩
  simp [upperCircuit,FanInTwo]
end PEqualNP.Outside.V_meta_95150__k11_aux
theorem PEqualNP.Outside.V_meta_95150__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6151767004821813119 * 2^64 + 6295882192897669119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6151767004821813119 * 2^64 + 6295882192897669119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_95150__k11_aux.upper, PEqualNP.Outside.V_meta_95150__k11_aux.lower⟩
