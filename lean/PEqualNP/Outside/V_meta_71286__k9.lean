import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary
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

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary

namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary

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

def domain : Nat := 4294967295
def target : Nat := 4274036864
def roots : List Nat := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

private def separators : List (Nat × Nat) := [(6, 7), (5, 7), (3, 7), (5, 13), (6, 22)]

private theorem initial : (domain&&&mask256==domain)&&domain.testBit 0&&!(target.testBit 0)&&
    roots.all (fun r=>!r.testBit 0) && !(isConstB domain target) &&
    (roots.map (·&&&domain)).Nodup &&
    separators.all (fun p=>domain.testBit p.1&&domain.testBit p.2&&
      !(target&&&domain).testBit p.1&&(target&&&domain).testBit p.2) = true := by decide +kernel

private theorem missing : ∀ zs ∈ (roots.map (·&&&domain)).sublists,
    zs ≠ roots.map (·&&&domain) → unorientedCov separators zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary
namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary

private def rawBlock : Nat → Nat → List (List Nat)
  | 2, 0 => [[4006407884, 4042301600, 4278190080], [4008618666, 4039176384, 4278190080], [4006390408, 4042322160, 4278190080]]
  | 3, 0 => [[2863311530, 4244435184, 4290838464, 4294901760], [3469659854, 4042301600, 4278255360, 4294901760], [4008618666, 4042322160, 4278190080, 4291624908], [3435973836, 4008574976, 4042301600, 4278255360], [2861083272, 3435921408, 4042322160, 4278190080], [2863311530, 3435973836, 4042301600, 4278231040], [2930683566, 4042322160, 4290838464, 4294901760], [4006390408, 4042322160, 4278255360, 4294901760], [2863311530, 4042322160, 4241292492, 4293918720], [251662080, 2863311530, 4089508800, 4294901760], [2930683566, 4039176384, 4278255360, 4294901760], [2852170240, 3435973836, 4042301600, 4278190080], [4006407884, 4042322160, 4278255360, 4294942880], [2863311530, 3435954304, 4042322160, 4278231040], [4006407884, 4042301600, 4278255360, 4294901760], [4008618666, 4042322160, 4290838464, 4294901760]]
  | 3, 1 => [[2852170240, 3435956360, 4042322160, 4278190080], [3469659854, 4042322160, 4278255360, 4294942880], [4006407884, 4042322160, 4278190080, 4294945450], [3435973836, 4076008178, 4278255360, 4294942880], [2860558976, 3435973836, 4042322160, 4290772992], [4008618666, 4039176384, 4278255360, 4294901760], [3435973836, 4210096880, 4278255360, 4294942880], [2863311530, 3435973836, 4039176384, 4290772992], [252641280, 3435973836, 4126515360, 4278255360], [2863311530, 3993038336, 4039176384, 4294901760], [2863311530, 3435921408, 4039176384, 4278190080], [2863311530, 4109694196, 4290838464, 4294901760], [3435973836, 4042322160, 4210731690, 4278251520]]
  | 4, 0 => [[252641280, 1431633920, 2694881440, 3435973836, 4278255360], [2863311530, 4006407884, 4042322160, 4278190080, 4294901760], [16711850, 2863311530, 3435956360, 4042322160, 4294901760], [2852170240, 3435973836, 4042301600, 4278255360, 4294901760], [252641280, 2863308960, 3435973836, 4278255360, 4294901760], [2863180456, 3435973836, 4042322160, 4278255360, 4294901760], [1717986918, 3435973836, 4042322160, 4278255360, 4294901760], [2863639210, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042453234, 4278255360, 4294901760], [2852170376, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255496, 4294901760], [65484, 2863311530, 3435973836, 4042322160, 4278190080], [65484, 2863311530, 3435973836, 4042322160, 4278255360], [65484, 2863311530, 3435973836, 4042322160, 4278255564], [2694881440, 3435973836, 4076008178, 4278255360, 4294901760], [3435973836, 4042301600, 4210731690, 4278255360, 4294901760]]
  | 4, 1 => [[2863311530, 3435973836, 4042301680, 4278255360, 4294901760], [2863311530, 3435982540, 4042322160, 4278255360, 4294901760], [581610154, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435970752, 4042322160, 4278251520, 4294901760], [3435973836, 4008618666, 4042322160, 4278255360, 4294901760], [2852170376, 3435973836, 4042322160, 4278255564, 4294901760], [252448524, 1430541636, 3435973836, 4278255360, 4294901760], [1426085188, 3435973836, 4042322160, 4278255564, 4294901760], [2863311530, 3435973836, 4210094320, 4278255360, 4294901760], [2863311530, 3435973824, 4042322160, 4278255360, 4294901760], [16711930, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435986124, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4278102698, 4278255360, 4294901760], [214699212, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435921408, 4042322160, 4278190080, 4291624908], [2863311530, 4006412236, 4042322160, 4278255360, 4294901760]]
  | 4, 2 => [[2863311530, 4042322160, 4244438268, 4290838464, 4294901760], [252702960, 2863311530, 3435973836, 4278255360, 4294901760], [65280, 3435973836, 4008618666, 4042322160, 4278255360], [2863311530, 3435973836, 4042322160, 4278237952, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293787648], [2863311530, 3435973836, 4042322160, 4278255360, 4294574080], [2863311530, 3435973836, 4042322160, 4278255360, 4294909984], [2863311530, 3435973836, 4042322160, 4278255360, 4294901930], [2863311530, 3435973836, 4042322160, 4278255360, 4294901920], [2863311530, 3435973836, 4042322160, 4278255360, 4294901896], [2863311530, 3435973836, 4042322160, 4278255360, 4294901794], [2863311530, 3435973836, 4042322160, 4278255360, 4294901808], [2863311530, 3435973836, 4042322160, 4278255360, 4294901770], [2863311530, 3435973836, 4042322160, 4278255360, 4294901772], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294942890]]
  | 4, 3 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294942880], [2863311530, 3435973836, 4042322160, 4278255360, 4294942720], [2863311530, 3435973836, 4042322160, 4278255360, 4294934656], [2863311530, 3435973836, 4042322160, 4278255360, 4294705152], [2863311530, 3435973836, 4042322160, 4278255360, 4294115328], [2863311530, 3435973836, 4042322160, 4278255360, 4293918720], [2863311530, 3435973836, 4042322160, 4278255360, 4294246400], [2863311530, 3435973836, 4042322160, 4278255360, 4291756032], [2863311530, 3435973836, 4042322160, 4278255360, 4291559424], [2863311530, 3435973836, 4042322160, 4278255360, 4290772992], [2863311530, 3435973836, 4042322160, 4278255360, 4292673536], [2863311530, 3435973836, 4042322160, 4278255360, 4285988864], [2863311530, 3435973836, 4042322160, 4278255360, 4282646528], [2863311530, 3435973836, 4042322160, 4278255360, 4284416000], [2863311530, 3435973836, 4042322160, 4278255360, 4283432960], [2863311530, 3435973836, 4042322160, 4278255360, 4283760640]]
  | 4, 4 => [[1426085120, 3435973836, 4042322160, 4278255360, 4294942880], [1426085120, 3435973836, 4042322160, 4278255360, 4294901930], [2863311530, 3435973836, 4026593280, 4042322160, 4293918720], [1145324612, 2863311530, 4039176384, 4278255360, 4294901760], [2729091754, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 3435956360, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4109432048, 4278255360, 4294901760], [2863311530, 3435972808, 4042322160, 4278255360, 4294901760], [2863311530, 3422604288, 4039176384, 4278255360, 4294901760], [2863311530, 4042322160, 4274847436, 4278255360, 4294901760], [65348, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4042322160, 4286644096, 4294901760], [2863311530, 3435973836, 4042322160, 4278255564, 4294901760], [2863311530, 3435956428, 4042322160, 4278255360, 4294901760], [1431655508, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042301600, 4278255360, 4294942880]]
  | 4, 5 => [[2863311530, 3435973836, 4042301600, 4278255360, 4294901760], [252645130, 2863311530, 3435973836, 4278255360, 4294901760], [16711850, 252643850, 2863311530, 3435973836, 4294901760], [16711714, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435978188, 4042322160, 4278255360, 4294901760], [65278, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435921408, 3435986892, 4042322160, 4278255360], [1154237644, 2863311530, 4042322160, 4278255360, 4294901760], [3435973836, 3941247658, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 4039176384, 4278255360, 4294901760], [2863311530, 3435973836, 4042260480, 4042322160, 4278251520], [3435973836, 4008619694, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 4241292492, 4278255360, 4294901760], [858980352, 2863311530, 4042322160, 4278255564, 4294901760], [859032780, 2863311530, 4042322160, 4278255360, 4294901760], [1426085200, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 4, 6 => [[252643850, 2863311530, 3435956360, 4278255360, 4294901760], [2863308970, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255428, 4294901760], [2863311530, 3435973836, 4042322160, 4278254080, 4294901760], [2863311530, 3435971780, 4042322160, 4278255360, 4294901760], [3435973836, 4008618666, 4042322160, 4278190080, 4278255360], [2863309474, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3993038336, 4042322160, 4291624908, 4294901760], [2863311530, 4042322160, 4241293260, 4278255360, 4294901760], [859032780, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4042323188, 4278255360, 4294901760], [252643850, 2863311530, 3435973836, 4278233600, 4294901760], [16711918, 2863311530, 3435973836, 4042322160, 4294901760], [1430541636, 3435973836, 4039176384, 4278255360, 4294901760], [2863311530, 3204497152, 3435973836, 4042322160, 4294901760], [252641280, 3435973836, 4042322160, 4210731690, 4278255360]]
  | 4, 7 => [[2863308960, 3435970752, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278202368, 4294901760], [2863311530, 4008636142, 4039176384, 4278255360, 4294901760], [3435973836, 4008574976, 4042322160, 4278255360, 4294945450], [2863311530, 3435973836, 4042322160, 4282449728, 4294901760], [1431328080, 3435187392, 4042322160, 4278255360, 4294901760], [1431654480, 3435973836, 4042322160, 4278251520, 4294901760], [825241904, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435974350, 4042322160, 4278255360, 4294901760], [1364283472, 3435973836, 4042322160, 4278255360, 4294901760], [869020620, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 4006407884, 4042322160, 4278255360, 4294901760], [2861083272, 4006407884, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4290838464, 4294901760], [2863311530, 3435986892, 4042322160, 4278190080, 4294901760], [1437226410, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 4, 8 => [[1431655760, 3435973836, 4042322160, 4278255360, 4294901760], [16711850, 2868882090, 3435973836, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4278252800, 4294901760], [858992688, 2863308960, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4210708560, 4278255360, 4294901760], [3233857728, 4008618666, 4042322160, 4278255360, 4294901760], [1599406080, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3300967616, 4042322160, 4278255360, 4294901760], [2863311530, 3435956360, 4042322160, 4278190080, 4278255360], [3435973836, 4008636142, 4042301600, 4278255360, 4294901760], [2863267840, 3435973836, 4042301600, 4278255360, 4294901760], [168430090, 252641280, 3435973836, 4278255360, 4294945450], [65484, 2863311530, 3435986892, 4042322160, 4278255360], [16711728, 2863311530, 3435973836, 4042322160, 4294901760], [214696140, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4243648752, 4278255360, 4294901760]]
  | 4, 9 => [[3435973836, 4042322160, 4210752250, 4278255360, 4294942880], [1145324612, 4006407884, 4042322160, 4278255360, 4294901760], [61680, 2863311530, 3435973836, 4042322160, 4278251520], [33729194, 3435973836, 4042322160, 4278255360, 4294901760], [214748364, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4040224976, 4278255360, 4294901760], [2863311530, 3704413388, 4042322160, 4278255360, 4294901760], [16711850, 2852170240, 3435973836, 4042322160, 4294901760], [2863311530, 3301229764, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278198784, 4294901760], [168471210, 3435973836, 4042322160, 4278255360, 4294901760], [1426085188, 3435973836, 4042322160, 4278255360, 4294901760], [16711920, 858992688, 2863311530, 4042322160, 4294901760], [2863311530, 4042322160, 4241292492, 4278255360, 4294901760], [65484, 2863311530, 3435973836, 4039176384, 4278255360], [2930683566, 4042322160, 4278255360, 4291624908, 4294901760]]
  | 4, 10 => [[65472, 2863311530, 3435973836, 4042322160, 4278255360], [65472, 2863311530, 3435973836, 4042322160, 4290838464], [858927922, 2863311530, 4042322160, 4278255360, 4294901760], [2868882090, 3435973836, 4042322160, 4278190080, 4278255360], [2324343466, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 4008618666, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 4042322160, 4290838464, 4294901760], [572662306, 3435956360, 4042322160, 4278255360, 4294901760], [267390960, 2863311530, 3435973836, 4042322160, 4294901760], [252641280, 2863311530, 3435973836, 4042301600, 4278255360], [2863308960, 3435973836, 4042260480, 4278255360, 4294901760], [2863311530, 4039176384, 4241292492, 4278255360, 4294901760], [178956970, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278251520, 4294901760], [2863311530, 3435973836, 4042322160, 4278251520, 4294945450], [1431677610, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 4, 11 => [[16711920, 2863311530, 3435973836, 4042322160, 4294901760], [2861083272, 3435973836, 4039176384, 4278255360, 4294901760], [2863311530, 4042322160, 4231068720, 4278255360, 4294901760], [1347440720, 4006407884, 4042322160, 4278255360, 4294901760], [13369548, 2930683566, 4042322160, 4278255360, 4294901760], [1357967600, 2863311530, 3435973836, 4278255360, 4294901760], [202116108, 2863311530, 4042322160, 4290838464, 4294901760], [2863311530, 4042322160, 4089508800, 4278255360, 4294901760], [2863311530, 3469659340, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042323440, 4278255360, 4294901760], [4008618666, 4042322160, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4290772992, 4290838464], [1431654480, 3435970752, 4042322160, 4278255360, 4294901760], [16711680, 2863311530, 3435986892, 4042322160, 4294901760], [16711920, 2863308960, 3435973836, 4042322160, 4294901760], [3435973836, 4008636142, 4042322160, 4278255360, 4294942880]]
  | 4, 12 => [[858796848, 1431328080, 4042322160, 4278255360, 4294901760], [65484, 2861083272, 3435973836, 4042322160, 4278255360], [168430090, 3435973836, 4042301600, 4278255360, 4294901760], [16711920, 1431654480, 3435973836, 4042322160, 4294901760], [43690, 4006407884, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 4109694196, 4278255360, 4294901760], [707439274, 3435973836, 4042322160, 4278255360, 4294901760], [2930683566, 3233857728, 4042322160, 4278255360, 4294901760], [16711850, 2863311530, 3435973836, 4042322160, 4294901760], [16711850, 2863311530, 3435973836, 4042322160, 4294901930], [16711850, 2863311530, 3435973836, 4042322160, 4278190080], [3435973836, 4042322160, 4211059370, 4278255360, 4294901760], [2861083272, 3435973836, 4042322160, 4278190080, 4294901760], [2863311530, 3435939020, 4042322160, 4278255360, 4294901760], [1154220236, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3503354096, 4278255360, 4294901760]]
  | 4, 13 => [[2863311016, 3435973836, 4042322160, 4278255360, 4294901760], [858993202, 2863311530, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 4042322160, 4241292492, 4294901760], [1154272460, 2863311530, 4042322160, 4278255360, 4294901760], [16711920, 2863311530, 3435970752, 4042322160, 4294901760], [267390960, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3972852940, 4042322160, 4278255360, 4294901760], [252641280, 2863311530, 3435973836, 4278255360, 4294942880], [2863311530, 3435973836, 4042301600, 4278233600, 4294901760], [858989090, 2863311530, 4042322160, 4278233600, 4294901760], [2863311530, 3435187404, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4290838464, 4294901760], [252645132, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973836, 4042301600, 4278190080, 4278255360], [1431655748, 3435973836, 4042322160, 4278255360, 4294901760], [858992688, 2863311530, 4042322160, 4278251520, 4294901760]]
  | 4, 14 => [[16711680, 2861083272, 3435973836, 4042322160, 4294901760], [2862656160, 3435187392, 4042322160, 4278255360, 4294901760], [3132795562, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 855651072, 2863311530, 3233857728, 4294901760], [858980352, 2863311530, 4039176384, 4278255360, 4294901760], [3435973836, 4042322160, 4126515360, 4278255360, 4294901760], [2130738944, 2863311530, 3435973836, 4042322160, 4294901760], [65280, 3435973836, 4042322160, 4210731690, 4278255360], [1431677610, 2863311530, 3435973836, 4042322160, 4278255360], [1056980736, 2863311530, 3435973836, 4042322160, 4294901760], [16711680, 2863311530, 4006407884, 4042322160, 4294901760], [2728566944, 3435973836, 4042322160, 4278255360, 4294901760], [252643850, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973768, 4042322160, 4278255360, 4294901760], [858989090, 2863311530, 4042301600, 4278255360, 4294901760], [1610547200, 2863311530, 3435973836, 4042322160, 4278255360]]
  | 4, 15 => [[1056977664, 2863311530, 3435973836, 4042322160, 4294901760], [2862787234, 3435973836, 4042322160, 4278255360, 4294901760], [855651072, 2863311530, 3435187392, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4278255552, 4294901760], [821096688, 2863311530, 3435973836, 4278255360, 4294901760], [2862656160, 3435973836, 4042322160, 4278255360, 4294901760], [2862656160, 3435973836, 4042322160, 4278255360, 4293918720], [2863311530, 3435187392, 4042322160, 4290838464, 4294901760], [252579598, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 4042322160, 4241280204, 4278255360, 4294901760], [3435973836, 4004162218, 4042322160, 4278255360, 4294901760], [2862653600, 3435973836, 4042322160, 4278255360, 4294901760], [168430090, 3435973836, 4210731690, 4278255360, 4294901760], [2863311530, 4042322160, 4241292492, 4278190080, 4294901760], [855651072, 2863311530, 4039176384, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278203136, 4294901760]]
  | 4, 16 => [[16711850, 858989090, 2863311530, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4278220544, 4294901760], [1145324612, 2861083272, 4042322160, 4278255360, 4294901760], [2930421418, 3435973836, 4042322160, 4278255360, 4294901760], [1437226410, 2863311530, 3435973836, 4042322160, 4294901760], [855651072, 2863311530, 4042322160, 4290838464, 4294901760], [2863311530, 3301228736, 4042322160, 4278255360, 4294901760], [252702960, 2863311530, 3435973836, 4042322160, 4278255360], [2860558976, 3435973836, 4042322160, 4278255360, 4294901760], [16711840, 2863311530, 3435973836, 4042322160, 4294942880], [16711840, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4261477888, 4294901760], [16711932, 2863311530, 3435973836, 4042322160, 4294901760], [252448524, 2863311530, 3435973836, 4278255360, 4294901760], [252448524, 2863311530, 3435973836, 4278255360, 4291559424], [2863311530, 3435956360, 4042322160, 4278255360, 4294901760]]
  | 4, 17 => [[65520, 2863311530, 3435187392, 4042322160, 4278255360], [858980386, 2863311530, 4042322160, 4278255360, 4294901760], [858980386, 2863311530, 4042322160, 4278255360, 4294901930], [2863311530, 3469659854, 4042322160, 4278255360, 4294901760], [252448524, 2861083272, 3435973836, 4278255360, 4294901760], [2852825770, 3435973836, 4042322160, 4278255360, 4294901760], [65520, 2863311530, 3435973836, 4042322160, 4278255360], [2728569514, 3435973836, 4042322160, 4278255360, 4294901760], [572662306, 4008618666, 4042322160, 4278255360, 4294901760], [1364218192, 3435973836, 4042322160, 4278255360, 4294901760], [858993456, 2863311530, 4042322160, 4278255360, 4294901760], [858796848, 2862656160, 4042322160, 4278255360, 4294901760], [1431590228, 3435973836, 4042322160, 4278255360, 4294901760], [65484, 252448524, 2863311530, 3435973836, 4278255360], [65484, 2863311530, 3435921408, 4042322160, 4278255360], [2863311530, 3435711688, 4042322160, 4278255360, 4294901760]]
  | 4, 18 => [[572695202, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278059008, 4278255360], [2863267840, 3435973836, 4042322160, 4278255360, 4294942880], [2852170240, 3435973836, 4042322160, 4278190080, 4294945450], [252644878, 2863311530, 3435973836, 4278255360, 4294901760], [1431633920, 3435973836, 4042322160, 4278255360, 4294942880], [1347440720, 3469659854, 4042322160, 4278255360, 4294901760], [65484, 1430541636, 3435973836, 4042322160, 4278255360], [2852170240, 2868882090, 3435973836, 4042322160, 4294901760], [572662306, 3435973836, 4042322160, 4278255360, 4294942880], [2863311530, 3301754060, 4042322160, 4278255360, 4294901760], [2930683566, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2968563952, 3435973836, 4278255360, 4294901760], [16776960, 2863311530, 3435973836, 4042322160, 4294901760], [16776960, 2863311530, 3435973836, 4042322160, 4278255360], [16711680, 2863311530, 3435973836, 4039176384, 4294901760]]
  | 4, 19 => [[3469659854, 4042322160, 4278255360, 4294901760, 4294945450], [1430279488, 3435973836, 4042322160, 4290838464, 4294901760], [2863311530, 3435187392, 4026593280, 4278255360, 4294901760], [2863311530, 3422604288, 4042322160, 4290838464, 4294901760], [2862656170, 3435973836, 4042322160, 4278255360, 4294901760], [65520, 1431328080, 3435973836, 4042322160, 4278255360], [251662080, 2863311530, 3435973836, 4039176384, 4294901760], [2852170240, 3435956360, 4042322160, 4278255360, 4294901760], [825307184, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 4008636142, 4042322160, 4290838464, 4294901760], [2863311530, 3435187392, 4042322160, 4278255360, 4294901760], [2863311530, 3435187392, 4042322160, 4278255360, 4293918720], [2863311530, 3435956360, 4042301600, 4278255360, 4294901760], [16711850, 2863311530, 3435973836, 4042301600, 4294901760], [2863311530, 3435973836, 4039176384, 4278255360, 4291559424], [2863311530, 3435973836, 4039176384, 4278255360, 4294901760]]
  | 4, 20 => [[2863311530, 3435921408, 4042322160, 4278255564, 4294901760], [2863311530, 3435970752, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042518768, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255372, 4294901760], [65518, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4042322160, 4278190080, 4294901930], [2863311530, 3435973836, 4042322160, 4278190080, 4278255564], [858980352, 2861083272, 4042322160, 4278255360, 4294901760], [65360, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4039176384, 4290838464, 4294901760], [858989090, 2863311530, 4042322160, 4278255360, 4294901760], [2852170240, 3435973836, 4042322160, 4278255360, 4294901930], [2852170240, 3435973836, 4042322160, 4278255360, 4294942880], [2863311530, 3435973836, 4042322160, 4278252288, 4294901760], [65520, 2862656160, 3435973836, 4042322160, 4278255360], [572697258, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 4, 21 => [[2863311530, 3435957388, 4042322160, 4278255360, 4294901760], [1515870810, 2863311530, 3435973836, 4278255360, 4294901760], [1288457420, 2863311530, 4042322160, 4278255360, 4294901760], [2694881440, 3435973836, 4210096880, 4278255360, 4294901760], [2863311530, 3233857728, 4244435184, 4278255360, 4294901760], [1431328080, 3435973836, 4042322160, 4278255360, 4293918720], [1431328080, 3435973836, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4210731690, 4278190080, 4278255360], [855651072, 2863311530, 3435973836, 4042322160, 4293918720], [1515870810, 3435973836, 4042322160, 4278255360, 4294901760], [252643850, 858989090, 2863311530, 4278255360, 4294901760], [858992688, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322080, 4278255360, 4294901760], [1430541636, 3435973836, 4042322160, 4278255360, 4294901760], [1430541636, 3435973836, 4042322160, 4278255360, 4291559424], [2863311530, 3435973836, 4039176384, 4278190080, 4294901760]]
  | 4, 22 => [[65280, 2863311530, 3435956360, 4042322160, 4278255360], [2868554410, 3435973836, 4042322160, 4278255360, 4294901760], [1431633920, 3435973836, 4042301600, 4278255360, 4294901760], [167815850, 3435973836, 4042322160, 4278255360, 4294901760], [2868882090, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278254592, 4294901760], [43690, 3469659854, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4076007664, 4278255360, 4294901760], [2861083306, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278234880, 4294901760], [2863311530, 3435449540, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255440, 4294901760], [2362215628, 2863311530, 4042322160, 4278255360, 4294901760], [2139029504, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435986892, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322112, 4278255360, 4294901760]]
  | 4, 23 => [[2867767978, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435924684, 4042322160, 4278255360, 4294901760], [80479436, 2863311530, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4210731690, 4278255360, 4294963440], [3435973836, 4042322160, 4210731690, 4278255360, 4294901760], [2863311496, 3435973836, 4042322160, 4278255360, 4294901760], [1145324612, 2863311530, 4042322160, 4290838464, 4294901760], [2863312558, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3435187392, 4278255360, 4294901760], [2863311530, 3435921600, 4042322160, 4278255360, 4294901760], [65532, 2863311530, 3435973836, 4042322160, 4278255360], [858796848, 2863311530, 4042322160, 4278255360, 4294901760], [858796848, 2863311530, 4042322160, 4278255360, 4293918720], [2863311530, 3435973836, 4042322160, 4290838272, 4294901760], [2863311530, 3435970764, 4042322160, 4278255360, 4294901760], [1010580540, 2863311530, 3435973836, 4278255360, 4294901760]]
  | 4, 24 => [[869020620, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 4006399180, 4042322160, 4278255360, 4294901760], [65530, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435974604, 4042322160, 4278255360, 4294901760], [3435956360, 4008618666, 4042322160, 4278255360, 4294901760], [2860558976, 3435973836, 4042322160, 4290838464, 4294901760], [2863312810, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 4006407884, 4042322160, 4278255360, 4294901760], [2694881440, 3469659854, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4290838476, 4294901760], [1717986918, 2863311530, 4042322160, 4278255360, 4294901760], [858796080, 2863311530, 4042322160, 4278255360, 4294901760], [2930682538, 3435973836, 4042322160, 4278255360, 4294901760], [2863308960, 3435973836, 4042322160, 4278251520, 4294901760], [1431326800, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278233600, 4294901760]]
  | 4, 25 => [[2863311530, 3435973836, 4042305712, 4278255360, 4294901760], [2728436384, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278251008, 4294901760], [570469034, 3435973836, 4042322160, 4278255360, 4294901760], [3435973836, 4009732778, 4042322160, 4278255360, 4294901760], [2861083272, 3435973836, 4042322160, 4278255360, 4291559424], [2861083272, 3435973836, 4042322160, 4278255360, 4294901760], [1431633920, 2863308960, 3435973836, 4042322160, 4278255360], [1153713348, 2863311530, 4042322160, 4278255360, 4294901760], [15728880, 2863311530, 3435973836, 4042322160, 4293918720], [2854398634, 3435973836, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4205488810, 4278255360, 4294901760], [858992688, 1431654480, 4042322160, 4278255360, 4294901760], [65520, 858796848, 2863311530, 4042322160, 4278255360], [2852170410, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 3435973836, 4042301600, 4278255360, 4294901760]]
  | 4, 26 => [[2863308960, 3435973836, 4042322160, 4278255360, 4294942880], [2863308960, 3435973836, 4042322160, 4278255360, 4294901760], [808464432, 2930683566, 4042322160, 4278255360, 4294901760], [1430279488, 3435973836, 4042322160, 4278255360, 4294901760], [2864360122, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435184320, 4042322160, 4278255360, 4294901760], [2863573678, 3435973836, 4042322160, 4278255360, 4294901760], [2728567458, 3435973836, 4042322160, 4278255360, 4294901760], [1600061440, 2863311530, 3435973836, 4042322160, 4278255360], [2863311520, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435956360, 4042322160, 4278233600, 4294901760], [2863311530, 3469528780, 4042322160, 4278255360, 4294901760], [1057029888, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3436104910, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255370, 4294901760], [808464432, 4008618666, 4042322160, 4278255360, 4294901760]]
  | 4, 27 => [[16711680, 2863311530, 4042322160, 4241292492, 4294901760], [2863311530, 3435921612, 4042322160, 4278255360, 4294901760], [2863311530, 4039176384, 4244438268, 4278255360, 4294901760], [858988576, 2863311530, 4042322160, 4278255360, 4294901760], [858988576, 2863311530, 4042322160, 4278255360, 4294942880], [202116108, 251662080, 2863311530, 4291624908, 4294901760], [2861083272, 3435921408, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4291624908, 4293918720], [2863311530, 3435954304, 4042322160, 4278255360, 4294901760], [2863311530, 3435954304, 4042322160, 4278255360, 4294942880], [2863311530, 4042322160, 4241292492, 4293984240, 4294901760], [2863311530, 3436170444, 4042322160, 4278255360, 4294901760], [858993442, 2863311530, 4042322160, 4278255360, 4294901760], [2861214346, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3301231820, 4042322160, 4278255360, 4294901760], [4006407884, 4042322160, 4278255360, 4294901760, 4294945450]]
  | 4, 28 => [[2863311530, 3435921544, 4042322160, 4278255360, 4294901930], [2863311530, 3435921544, 4042322160, 4278255360, 4294901760], [2852170400, 3435973836, 4042322160, 4278255360, 4294901760], [2864425642, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278206208, 4294901760], [3435973836, 4042301600, 4210752250, 4278255360, 4294901760], [2863311530, 3435921408, 4042322160, 4290838464, 4294901760], [1431633920, 2863311530, 3435973836, 4042322160, 4278251520], [65280, 2863311530, 3435973836, 4042301600, 4278255360], [572662306, 3435973836, 4042301600, 4278255360, 4294901760], [2863311530, 3435921408, 4039176384, 4278255360, 4294901760], [65280, 2868882090, 3435973836, 4042322160, 4278255360], [2863311530, 4006538958, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3755933696, 4042322160, 4278255360], [2863311530, 3435977948, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042318048, 4278255360, 4294901760]]
  | 4, 29 => [[2863311530, 3435973836, 4041273568, 4278255360, 4294901760], [858980400, 2863311530, 4042322160, 4278255360, 4294901760], [16646398, 2863311530, 3435973836, 4042322160, 4294901760], [1010580540, 2863311530, 4042322160, 4278255360, 4294901760], [168430090, 3435973836, 4042322160, 4278255360, 4294942880], [2863311530, 3435973836, 4042322160, 4278231040, 4294942880], [2863311530, 3435973836, 4042322160, 4278231040, 4294901760], [2863311530, 3435973836, 4039176432, 4278255360, 4294901760], [1431654480, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 0 => [[2863311530, 3435973836, 4008627404, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 4042322160, 4244438268, 4278255360, 4294901760], [808464432, 2863311530, 4008636142, 4042322160, 4278255360, 4294901760], [3435921408, 3435973836, 4008618666, 4042322160, 4278255360, 4294901760], [1431633920, 2863267840, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435970752, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4278255360, 4293984240, 4294901760], [805318656, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [16515324, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4194368000, 4278255360, 4294901760], [50332416, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [50528256, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [3840, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65484, 2863311530, 3435973836, 4042322160, 4278255360], [252641280, 1431633920, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 2863333290, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 1 => [[43690, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [858989090, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [3435973836, 4008618666, 4042322160, 4278255360, 4294901760], [1347440720, 1431633920, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3422617344, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 251662080, 2863311530, 3435973836, 4278255360, 4294901760], [872349696, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [855651072, 2863311530, 3233857728, 4042322160, 4278255360, 4294901760], [2863311530, 3221274624, 3435973836, 4042322160, 4278255360, 4294901760], [168430090, 2694881440, 3435973836, 4042322160, 4278255360, 4294901760], [83887360, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4042326000, 4278255360, 4294901760], [2861083272, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042301600, 4042322160, 4278255360, 4294901760], [13369344, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233870064, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 2 => [[855703296, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202165452, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858992688, 2863311530, 4042322160, 4278255360, 4294901760, 4294963440], [214699212, 2863311530, 4042322160, 4278255360, 4294901760], [808452096, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042260480, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042260480, 4042322160, 4278255360, 4294963440], [5242960, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [285217024, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [61680, 252641280, 2863311530, 3435973836, 4278255360, 4294901760], [16711920, 2863311530, 3435973836, 4042322160, 4294901760, 4294963440], [1886417008, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [251658240, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2290649224, 2863311530, 3435921408, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294901930], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 3 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294942880], [2863311530, 3435973836, 4042322160, 4278255360, 4293918720], [2863311530, 3435973836, 4042322160, 4278255360, 4291559424], [2863311530, 3435973836, 4042322160, 4278255360, 4283760640], [2829625512, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2290657962, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3422604492, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4031836240, 4042322160, 4278255360, 4294901760], [2290649224, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3439119612, 4042322160, 4278255360, 4294901760], [1145324612, 2863311530, 3233857728, 4042322160, 4278255360, 4294901760], [1600061440, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [570434048, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2155905152, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [855638016, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [15790320, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 4 => [[2863311530, 3435973836, 3772834016, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255564, 4294901760], [2863311530, 3435973836, 4042301600, 4278255360, 4294901760], [2863268010, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4241292492, 4278255360, 4294901760], [2863311530, 3435973836, 4029739056, 4042322160, 4278255360, 4294901760], [13369548, 858980352, 2863311530, 4042322160, 4278255360, 4294901760], [1600061440, 2694881440, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 4042322160, 4244438268, 4278255360, 4291624908, 4294901760], [1154237644, 2863311530, 4042322160, 4278255360, 4294901760], [168430090, 2863311530, 3435973836, 4042260480, 4278255360, 4294901760], [707406378, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [252645120, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1347481840, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202113024, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [821047536, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 5 => [[1431654480, 3435973836, 4042322160, 4278255360, 4294901760, 4294963440], [3435973836, 4008636142, 4042322160, 4278255360, 4294901760, 4294945450], [572662306, 2863311530, 4008636142, 4042322160, 4278255360, 4294901760], [61680, 65280, 2863311530, 3435973836, 4042322160, 4278255360], [65280, 2863311530, 3435973836, 4042322160, 4278190080, 4294901760], [2863311530, 3435973836, 4042322160, 4243651824, 4278255360, 4294901760], [52428, 858980352, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435921408, 4042322160, 4278255360, 4291624908, 4294901760], [2852170240, 3435973836, 4042322160, 4278255360, 4289396650, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4282711876, 4294901760], [2863311530, 3422604288, 4042322160, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4281401136, 4294901760], [858980352, 2863311530, 3435921408, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4042322160, 4042977530, 4278255360, 4294901760], [2728567458, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [12336, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 6 => [[2863311530, 3435973836, 4042322160, 4278255360, 4283760640, 4294901760], [52428, 2863311530, 3435921408, 4042322160, 4278255360, 4294901760], [808464432, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2862656160, 3435973836, 4042322160, 4278255360, 4293984240, 4294901760], [43690, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 2863311530, 3435973836, 4042322160, 4278255360, 4294945450], [2863311530, 3233857728, 3422604288, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4076925696, 4278255360, 4294901760], [855651072, 2863311530, 3435973836, 4042322160, 4278190080, 4294901760], [808464432, 2863311530, 3233857728, 3435973836, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 2863267840, 3435973836, 4042322160, 4278255360, 4294901760], [61680, 252641280, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 3439316172, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 1431633920, 2863311530, 3435973836, 4042322160, 4278255360]]
  | 5, 7 => [[2863311530, 3431517320, 3435973836, 4042322160, 4278255360, 4294901760], [3084, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1431328080, 3435973836, 4042322160, 4278255360, 4293984240, 4294901760], [2863311530, 3435973836, 4026597120, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3132799674, 3435973836, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 3233857728, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 1431633920, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2868554490, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4278255600, 4294901760], [15728880, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3301229764, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 3435973836, 4042322160, 4291624908, 4294901760], [2852126720, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [61166, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 8 => [[13056, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 4006407884, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042260480, 4278255360, 4294901760, 4294963440], [2852170410, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [808464432, 855651072, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3435986172, 4042322160, 4278255360, 4294901760], [2694881440, 2863311530, 3435973836, 4210752250, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4290838464, 4294901760], [572697258, 3435921408, 3435973836, 4042322160, 4278255360, 4294901760], [1431655680, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3705461980, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4279173120, 4294901760], [2863311530, 3435973836, 4042322160, 4278233600, 4294901760, 4294945450], [2863311530, 3435973836, 3439263744, 4042322160, 4278255360, 4294901760], [572662306, 1347440720, 3435973836, 4042322160, 4278255360, 4294901760], [2852170240, 2863311530, 3435973836, 4042322160, 4289396650, 4294901760]]
  | 5, 9 => [[15728640, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1145359564, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210752250, 4278255360, 4294901760], [1347420160, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293853166, 4294901760], [808513776, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863276578, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [655370, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4283825920, 4294901760], [2863311530, 3233857728, 4008636142, 4042322160, 4278255360, 4294901760], [1145307136, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2358021260, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2868882090, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3993038336, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4043243520, 4278255360, 4294901760], [1145324612, 2290649224, 2863311530, 4042322160, 4278255360, 4294901760]]
  | 5, 10 => [[855651072, 2863311530, 4042322160, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4283498320, 4294901760], [84213760, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4279041804, 4294901760], [202116108, 2863311530, 4042322160, 4278255360, 4291624908, 4294901760], [52428, 2863311530, 3435973836, 4042322160, 4278190080, 4278255360], [2863308960, 3435973836, 4042322160, 4278255360, 4294901760, 4294963440], [1077952576, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2947481600, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4043305200, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4092850416, 4278255360, 4294901760], [2852192000, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43520, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 2863311530, 3435973836, 4042322160, 4278255360, 4294967040], [65280, 2863311530, 3435973836, 4042322160, 4278255360, 4294945450]]
  | 5, 11 => [[16711680, 2863311530, 3435973836, 4042322160, 4294901760, 4294967040], [2863311530, 3435973836, 4042322160, 4177066232, 4278255360, 4294901760], [2863311530, 3301229764, 4042322160, 4278255360, 4294901760], [168430090, 1347440720, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278190080, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278190080, 4278255360, 4294967040], [2863311530, 3435973836, 4042322160, 4278190080, 4278255360, 4294945450], [168471210, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 572662306, 3435973836, 4042322160, 4278255360, 4294901760], [572662306, 2863311530, 3435921408, 4042322160, 4278255360, 4294901760], [1145324612, 1426085120, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 4042322160, 4241292492, 4278255360, 4294901760], [572662306, 2694881440, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [1431633920, 2694881440, 3435973836, 4042322160, 4278255360, 4294901760], [168430090, 2863311530, 3469659854, 4042322160, 4278255360, 4294901760]]
  | 5, 12 => [[2863311530, 3427060804, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293984240, 4294901760], [858796848, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65450, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2867768046, 3435973836, 4042322160, 4278255360, 4294901760], [21760, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3721190860, 4042322160, 4278255360, 4294901760], [2295105740, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042272816, 4042322160, 4278255360, 4294901760], [16711680, 2863311530, 3435973836, 4026593280, 4042322160, 4294901760], [2863311530, 3149594624, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4279238400, 4294901760], [64764, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042301600, 4278255360, 4294901760, 4294945450], [2863311530, 3435973836, 4042322160, 4278251520, 4294901760], [8738, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 13 => [[65484, 2863311530, 3435973836, 4042322160, 4278255360, 4291624908], [65484, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 3422604288, 4042322160, 4278255360, 4294901760], [16711920, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294951104], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294953984], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294954188], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294962926], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294963200], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294963440], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294966010], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294966524], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967040], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967210], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967244], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967280]]
  | 5, 14 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294936712], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294942880], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294945280], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294919236], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294922320], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294923520], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294901930], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294901964], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294902000], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294904330], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294904844], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294905600], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294910498], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294914096], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294914816]]
  | 5, 15 => [[2863311530, 3435973836, 4042322160, 4043108604, 4278255360, 4294901760], [2863311530, 2863332090, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435921612, 3435973836, 4042322160, 4278255360, 4294901760], [1430541636, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 2290649224, 3435973836, 4042322160, 4278255360, 4294901760], [1145324612, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [2290649224, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [808464432, 2863311530, 3435921408, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3435986892, 4042322160, 4278255360, 4294901760], [167774720, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 3435973836, 4042322160, 4278255360, 4294901760], [1430541636, 3435973836, 4042322160, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293980400, 4294901760], [2863311530, 3422604288, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 3435973836, 4244438268, 4278255360, 4294901760], [8913032, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 16 => [[2863311530, 3435973836, 4026593520, 4042322160, 4278255360, 4294901760], [11141290, 1426085120, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291559424, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291559424, 4291624908], [2863311530, 3435973836, 4042322160, 4244438268, 4278255360, 4294901760], [2863311530, 3435973836, 3722300620, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294945450, 4294963440], [17476, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1357926640, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294639610, 4294901760], [5570560, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [16711850, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858980352, 2290649224, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4008618666, 4042322160, 4278255360, 4294901760], [1431633920, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [252641280, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 17 => [[252641280, 2863311530, 3435973836, 4042322160, 4278255360, 4294945450], [2863311530, 3137387264, 3435973836, 4042322160, 4278255360, 4294901760], [572662306, 1145324612, 2863311530, 4042322160, 4278255360, 4294901760], [1426085120, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2290649224, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 3435921408, 4042322160, 4278255360, 4294901760], [168471210, 3435973836, 4042260480, 4042322160, 4278255360, 4294901760], [572662306, 858980352, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 2863329006, 3435973836, 4042322160, 4278255360, 4294901760], [16711850, 2863311530, 3435973836, 4042322160, 4294901760], [2863267840, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [168430090, 2863311530, 3301229764, 4042322160, 4278255360, 4294901760], [16384250, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210749680, 4278255360, 4294901760], [2863311530, 3233857728, 3435973836, 4042322160, 4290838464, 4294901760], [1431651396, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 18 => [[2863311530, 3435973836, 4042322160, 4227922944, 4278255360, 4294901760], [1347440720, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3722248192, 4042322160, 4278255360, 4294901760], [538976288, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 2863267840, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3438202094, 4042322160, 4278255360, 4294901760], [2863311530, 4008636142, 4042322160, 4278255360, 4291624908, 4294901760], [2290649224, 2863311530, 4008636142, 4042322160, 4278255360, 4294901760], [2863311530, 2947198890, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [2852170240, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [252643850, 2863311530, 3435973836, 4278255360, 4294901760, 4294945450], [252448524, 2863311530, 3435973836, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291624908, 4294901760], [2290666700, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4126474240, 4278255360, 4294901760]]
  | 5, 19 => [[2863311530, 3435973836, 4042322160, 4042325244, 4278255360, 4294901760], [572662306, 1145324612, 3435973836, 4042322160, 4278255360, 4294901760], [252641280, 2694881440, 2863311530, 3435973836, 4278255360, 4294901760], [572697258, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 16711680, 2863311530, 3435973836, 4042322160, 4294901760], [65280, 16711680, 2863311530, 3435973836, 4042322160, 4278255360], [15728880, 2863311530, 3435973836, 4042322160, 4293984240, 4294901760], [252448524, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1056980736, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291624704, 4294901760], [858989090, 2863311530, 4042322160, 4278255360, 4294901760, 4294945450], [252643850, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [11141290, 1426085120, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 3435973836, 4042322160, 4210752250, 4278255360, 4294901760], [15728880, 251662080, 2863311530, 3435973836, 4042322160, 4294901760], [1426063360, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 20 => [[2863311530, 3435973836, 4042322160, 4126535920, 4278255360, 4294901760], [2863311530, 3435973836, 4039176384, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4280483618, 4294901760], [11141290, 2863311530, 3435973836, 4042322160, 4289396650, 4294901760], [2863311530, 3435187392, 4042322160, 4278255360, 4293984240, 4294901760], [1056980736, 2863311530, 3435973836, 4042322160, 4294901760], [2694902000, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4092654576, 4278255360, 4294901760], [16711680, 855651072, 2863311530, 3435973836, 4042322160, 4294901760], [202116108, 2863311530, 3435973836, 4026593280, 4278255360, 4294901760], [2863311530, 3435924492, 3435973836, 4042322160, 4278255360, 4294901760], [252643850, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4205509290, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278190080, 4294901760, 4294967040], [65520, 2863311530, 3435973836, 4042322160, 4278255360, 4293984240], [65520, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 21 => [[4456516, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1431633920, 2863311530, 3435973836, 4042322160, 4278190080, 4278255360], [808464432, 1145324612, 2863311530, 4042322160, 4278255360, 4294901760], [13369548, 855651072, 2863311530, 3435973836, 4042322160, 4294901760], [11141290, 16711680, 2863311530, 3435973836, 4042322160, 4294901760], [2863311530, 3435973836, 4042322160, 4042324730, 4278255360, 4294901760], [2694884010, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [16711680, 2863311530, 3435973836, 4042322160, 4291624908, 4294901760], [2863311530, 3435973836, 4042260480, 4042322160, 4278190080, 4278255360], [1061093376, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 168430090, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 1145324612, 2863311530, 4042322160, 4278255360, 4294901760], [52224, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3149638314, 3435973836, 4042322160, 4278255360, 4294901760], [855651072, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4281532416, 4294901760]]
  | 5, 22 => [[2863311530, 3368601800, 3435973836, 4042322160, 4278255360, 4294901760], [2852170240, 2863311530, 3435973836, 4042322160, 4278190080, 4294901760], [2863311530, 3435921408, 3435973836, 4042322160, 4278190080, 4278255360], [1431654480, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2862656160, 3435973836, 4042322160, 4278255360, 4294901760], [61680, 2863311530, 3435973836, 4042322160, 4278255360, 4294963440], [61680, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278211840, 4278255360, 4294901760], [1280068684, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 4042322160, 4244438268, 4278255360, 4294901760], [1145324612, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278203136, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291611852, 4294901760], [2863311530, 3435973836, 4042322160, 4244373504, 4278255360, 4294901760], [808464432, 2863311530, 3422604288, 4042322160, 4278255360, 4294901760], [2863311530, 3435938884, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 23 => [[572653568, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 2863311530, 3435921612, 4042322160, 4278255360, 4294901760], [572662306, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [204, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4244435184, 4278255360, 4294901760], [252448524, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973836, 4008574976, 4042322160, 4278255360, 4294901760], [2863311530, 3435956360, 4042322160, 4278255360, 4294901760], [1996519168, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2868838400, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2930683566, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435970752, 4042322160, 4278255360, 4294901760, 4294963440], [2863311530, 2947525290, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3469659854, 4042322160, 4278255360, 4294901760], [11141120, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 3435973836, 4026593280, 4278255360, 4294901760]]
  | 5, 24 => [[2863311530, 3435973836, 4042322160, 4278255360, 4278255530, 4294901760], [11184810, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2228258, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65520, 2863311530, 3435973836, 4042322160, 4278255360], [168430090, 2863311530, 3435973836, 4210752250, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4026593280, 4042322160, 4294901760], [64250, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4244425932, 4278255360, 4294901760], [202116108, 2930683566, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 202116108, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3237003504, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 3435973836, 4042322160, 4278255360, 4289396650, 4294901760], [252641280, 2863311530, 3435973836, 4278255360, 4294901760, 4294963440], [2863311530, 3435973836, 4042322160, 4110480640, 4278255360, 4294901760], [168430090, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [2863311530, 3435973836, 4042322160, 4278255360, 4281597696, 4294901760]]
  | 5, 25 => [[1431633920, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1431633920, 2863311530, 3435973836, 4042322160, 4278255360, 4294963440], [2863311530, 3233808384, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 2863311530, 3435973836, 4042322160, 4278255360, 4294942880], [2694881440, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4278255564, 4294901760], [572662306, 2290649224, 3435973836, 4042322160, 4278255360, 4294901760], [2930683566, 3435973836, 4042322160, 4278255360, 4294901760], [52428, 858980352, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210731690, 4278255360, 4294901760], [52428, 2863311530, 3435973836, 4042322160, 4278255360, 4294954188], [52428, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 1431633920, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435921408, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435921408, 3435973836, 4042322160, 4278255360, 4294954188], [2863311530, 3435973836, 4042322160, 4278242304, 4278255360, 4294901760]]
  | 5, 26 => [[842150450, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278193920, 4278255360, 4294901760], [61680, 2863311530, 3435973836, 4042260480, 4278255360, 4294901760], [2852825610, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4076008178, 4278255360, 4294901760], [2863311530, 3435187392, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4039176384, 4278255360, 4294901760], [2863311360, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435970752, 4042322160, 4278255360, 4294901760], [857879330, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293918720, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293918720, 4293984240], [52428, 2863311530, 3435973836, 4042322160, 4278255564, 4294901760], [1145324612, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 3435921408, 4042322160, 4278255360, 4294901760], [43690, 1426085120, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 27 => [[1154237644, 2852170240, 2863311530, 4042322160, 4278255360, 4294901760], [2863267840, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863267840, 2863311530, 3435973836, 4042322160, 4278255360, 4294945450], [168430090, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [983040, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [808464432, 858980352, 2863311530, 4042322160, 4278255360, 4294901760], [858989090, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3469659854, 4042322160, 4278255360, 4294901760], [16711850, 2863311530, 3435973836, 4042322160, 4294901760, 4294945450], [214699212, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 3233857728, 4042322160, 4278255360, 4294901760], [11141290, 2863311530, 3435973836, 4042322160, 4278190080, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4288741280, 4294901760], [2863311530, 3435973836, 4026593280, 4042322160, 4278255360, 4294901760], [65280, 2863311530, 3435921408, 3435973836, 4042322160, 4278255360], [2852170240, 2863311530, 4006407884, 4042322160, 4278255360, 4294901760]]
  | 5, 28 => [[572697258, 3435973836, 4042322160, 4278255360, 4294901760], [168427520, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 808464432, 2863311530, 4042322160, 4278255360, 4294901760], [16711680, 2852170240, 2863311530, 3435973836, 4042322160, 4294901760], [15728880, 16711680, 2863311530, 3435973836, 4042322160, 4294901760], [1431328080, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [1342197760, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [3145776, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 855651072, 2863311530, 3435973836, 4042322160, 4294901760], [252644364, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858992688, 2863311530, 4042322160, 4278255360, 4294901760], [2861083272, 3435973836, 4042322160, 4278255360, 4291624908, 4294901760], [1430541636, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4278910730, 4294901760], [2324335242, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 29 => [[2868882090, 3435973836, 4042322160, 4278255360, 4294901760], [1154237644, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [572662306, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [67372036, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 855651072, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4289331200, 4294901760], [2290614272, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [2570, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [855651072, 2863311530, 3422604288, 3435973836, 4042322160, 4294901760], [2863270410, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 4008636142, 4042322160, 4278255360, 4294901760], [2863311530, 3435986892, 4042322160, 4278255360, 4294901760], [2863311530, 3148528554, 3435973836, 4042322160, 4278255360, 4294901760], [170, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210096880, 4278255360, 4294901760]]
  | 5, 30 => [[1426128640, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293984000, 4294901760], [2862656160, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [134744072, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4289396650, 4294901760], [16711680, 2863311530, 3435973836, 4042322160, 4278190080, 4278255360], [2863311530, 3435973836, 4026593280, 4278255360, 4293984240, 4294901760], [3435973836, 4042322160, 4210731690, 4278255360, 4294901760], [252317450, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [3342336, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3472936704, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3707821312, 4042322160, 4278255360, 4294901760], [2863311530, 3435973632, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4291624908, 4293984240, 4294901760], [15728880, 251662080, 2863311530, 3435973836, 4278255360, 4294901760], [858992688, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 31 => [[168430090, 1347440720, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278124286, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4289374890, 4294901760], [2863311530, 3423390732, 3435973836, 4042322160, 4278255360, 4294901760], [251723520, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1056980736, 2863311530, 3233857728, 3435973836, 4042322160, 4294901760], [1414812756, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4109694196, 4278255360, 4294901760], [16711680, 2868882090, 3435973836, 4042322160, 4278255360, 4294901760], [858796848, 2863311530, 4042322160, 4278255360, 4294901760], [2863311530, 3435921408, 4042322160, 4278255360, 4294901760, 4294954188], [2863311530, 3435973836, 4004179626, 4042322160, 4278255360, 4294901760], [214699212, 2863311530, 4026593280, 4042322160, 4278255360, 4294901760], [2694881440, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 3435973836, 4042322160, 4210752250, 4278255360, 4294901760], [2694840320, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 32 => [[268369920, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863302792, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435956360, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 2694881440, 2863311530, 3435973836, 4278255360, 4294901760], [49344, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [16711920, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 1426085120, 3435973836, 4042322160, 4278255360, 4294901760], [13421772, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4290838464, 4294901760], [20560, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4006407884, 4042322160, 4278255360, 4294901760], [2863311530, 4026593280, 4042322160, 4241292492, 4278255360, 4294901760], [2684395520, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4092788736, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4289396480, 4294901760], [61680, 2863311530, 3435973836, 4042322160, 4278190080, 4278255360]]
  | 5, 33 => [[34952, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278233600, 4294901760], [858796848, 2863311530, 4042322160, 4278255360, 4293984240, 4294901760], [168430090, 252641280, 2863311530, 3435973836, 4278255360, 4294901760], [202116108, 2728567458, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233857728, 3435973836, 4244438268, 4278255360, 4294901760], [2281736192, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [65280, 2863311530, 3435986892, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3233857728, 3435973836, 4278255360, 4294901760], [52428, 65280, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4037079200, 4042322160, 4278255360, 4294901760], [269488144, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 3435973836, 4042322160, 4210752250, 4278255360, 4294901760], [858993408, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2861083272, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 2694881440, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 34 => [[2863311530, 3435973836, 3486502092, 4042322160, 4278255360, 4294901760], [3435973836, 4042322160, 4210752250, 4278255360, 4294901760, 4294945450], [2700124400, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278251520, 4278255360, 4294901760], [2863311530, 3234644172, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042309824, 4042322160, 4278255360, 4294901760], [252641280, 2863311530, 3435973836, 4042260480, 4042322160, 4278255360], [2863311530, 3435973836, 4042322160, 4278203136, 4278255360, 4294901760], [2852170410, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435187392, 3435973836, 4042322160, 4278255360, 4294901760], [2863308960, 3435973836, 4042322160, 4278255360, 4294901760], [16711680, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4042322160, 4291624908, 4294901760], [2292877482, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2854398498, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278190080, 4291624908, 4294901760]]
  | 5, 35 => [[2863311530, 3435973836, 4042322160, 4126209520, 4278255360, 4294901760], [2728567458, 3435973836, 4042322160, 4278255360, 4294901760], [286326784, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3233860812, 3435973836, 4042322160, 4278255360, 4294901760], [12583104, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3503345872, 4042322160, 4278255360, 4294901760], [1600061440, 2863311530, 3435973836, 4042322160, 4278255360], [2863311530, 3435973836, 4039176384, 4278255360, 4291624908, 4294901760], [43690, 2863267840, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 2863311530, 3435973836, 4042260480, 4278255360, 4294901760], [2863311530, 3435973836, 3486449664, 4042322160, 4278255360, 4294901760], [61440, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435956360, 4042322160, 4278255360, 4294901760, 4294945450], [2863311530, 3435921612, 4042322160, 4278255360, 4294901760], [52428, 2863311530, 3435973836, 4042322160, 4278203136, 4294901760]]
  | 5, 36 => [[65280, 2863311530, 3435973836, 4042260480, 4042322160, 4278255360], [2863311530, 3435973836, 3974950124, 4042322160, 4278255360, 4294901760], [10485920, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4026531840, 4042322160, 4278255360, 4294901760], [581575338, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [33686018, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3422604288, 3435973836, 4042322160, 4291624908, 4294901760], [11141290, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [11141290, 2863311530, 3435973836, 4042322160, 4278255360, 4294901930], [11141290, 2863311530, 3435973836, 4042322160, 4278255360, 4283760640], [168471210, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3435982574, 4042322160, 4278255360, 4294901760], [3435973836, 4042260480, 4042322160, 4210731690, 4278255360, 4294901760], [2863311530, 3435973836, 3941264106, 4042322160, 4278255360, 4294901760], [855651072, 2863311530, 3435973836, 4042322160, 4293984240, 4294901760], [2863311530, 2964369584, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 37 => [[2863311530, 3435973836, 4026593280, 4042322160, 4293984240, 4294901760], [808464432, 2863311530, 4042322160, 4244438268, 4278255360, 4294901760], [16711680, 2852170410, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 2936057600, 3435973836, 4042322160, 4278255360, 4294901760], [201329664, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210688000, 4278255360, 4294901760], [1431328080, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [240, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 808464432, 2863311530, 3435973836, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4287168392, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294770684, 4294901760], [2863311530, 3435973836, 4042322160, 4278251520, 4294901760, 4294963440], [1593859840, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1145324612, 2863311530, 4042322160, 4278255360, 4291624908, 4294901760], [1347440720, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4026593280, 4042322160, 4278190080, 4294901760]]
  | 5, 38 => [[235802126, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [15597806, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3422552064, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 3486306252, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042260720, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042281040, 4042322160, 4278255360, 4294901760], [2863308960, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1442775040, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [15728880, 2863311530, 3435973836, 4042322160, 4278190080, 4294901760], [16711884, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 4042322160, 4278255360, 4294901760, 4294954188], [178916010, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 4042322160, 4278255360, 4291624908, 4294901760], [2863311530, 3435973836, 4042322160, 4278233600, 4278255360, 4294901760], [1426085120, 2852170240, 2863311530, 3435973836, 4042322160, 4294901760], [786444, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 5, 39 => [[1140868096, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2695536810, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042321920, 4042322160, 4278255360, 4294901760], [15728880, 2863311530, 3435973836, 4026593280, 4278255360, 4294901760], [11141290, 2852170240, 3435973836, 4042322160, 4278255360, 4294901760], [2852170240, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2004287488, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [41120, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1431654480, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 6, 0 => [[2863311530, 3435973836, 4042260480, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [808464432, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [43690, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [251662080, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [13369548, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [858980352, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [202116108, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [15728880, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4210752250, 4278255360, 4294901760], [65280, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278190080, 4278255360, 4294901760], [2863311530, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4293984240, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294954188], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294963440]]
  | 6, 1 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967040], [2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294945450], [2863311530, 3233857728, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3422604288, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4244438268, 4278255360, 4294901760], [252641280, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1426085120, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2290649224, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1347440720, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4291624908, 4294901760], [855651072, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [61680, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [1431633920, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2694881440, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [52428, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435921408, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 6, 2 => [[1145324612, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863267840, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [168430090, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4026593280, 4042322160, 4278255360, 4294901760], [572662306, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2863311530, 3435973836, 4042322160, 4278255360, 4289396650, 4294901760], [16711680, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [11141290, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760], [2852170240, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | 7, 0 => [[2863311530, 3435973836, 4042322160, 4278255360, 4294901760]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 2, 0 => [2072143994319464433, 7998349266822037959, 8230389828367829861]
  | 3, 0 => [250299436629646851, 383666882807329759, 527521334317224463, 1171276038594386245, 1172233585580245737, 3356880647671555663, 3610026201733357167, 4368597051349186633, 4410838488277258071, 5460767261953743483, 6957888057115963935, 9512287352500934829, 9616850114266694581, 11457181010690636227, 12273771416201578437, 12408476632273804803]
  | 3, 1 => [12491362227745409817, 12850768279246422191, 14747459359629601471, 14757481487472782887, 15008283823860414749, 15342235438209387091, 16272246845760713653, 16457481427931493295, 16511636049992677805, 16988461920598369619, 17151934504619599699, 17367622107946642407, 18022535183263980039]
  | 4, 0 => [35263957974740385, 45806924598249643, 80098918091053669, 106007667474861361, 145236093165204089, 151083698912430937, 192297656475479159, 209261282148164523, 356959813669232697, 403213963804139513, 420773205161425027, 433080033850830967, 433080033850871671, 433080033850871739, 490909127236389683, 509373027086670531]
  | 4, 1 => [527321998963528619, 600247061117241771, 705207107658720171, 775037622731222975, 858606626445738411, 888570583598290317, 896912772119702121, 966912543014366465, 973328870219719595, 974202247222332607, 984650984736410769, 1041430389432865707, 1102266389796543891, 1177438927973319083, 1181244912374644659, 1201606650020193963]
  | 4, 2 => [1234063421715854771, 1268722084912942203, 1327115691980102219, 1353353360533174187, 1391486444748743595, 1391486444749530027, 1391486444749718411, 1391486444749726465, 1391486444749726475, 1391486444749726499, 1391486444749726601, 1391486444749726619, 1391486444749726625, 1391486444749726631, 1391486444749726635, 1391486444749751041]
  | 4, 3 => [1391486444749751051, 1391486444749751211, 1391486444749759275, 1391486444749923243, 1391486444749988779, 1391486444750185387, 1391486444750381995, 1391486444750775211, 1391486444750971819, 1391486444751233963, 1391486444751954859, 1391486444758639531, 1391486444759884715, 1391486444760212395, 1391486444760671147, 1391486444760867755]
  | 4, 4 => [1417202741532296257, 1417202741532337227, 1432457987085534987, 1587317072987567715, 1673491191525731243, 1699078609279614733, 1725281683341379499, 1756706116285499319, 1776629566471132879, 1844294457396062499, 1897872355851556271, 1932901370672847147, 1934131638727429487, 1947503275291834283, 1979827109315675477, 1982513341903083483]
  | 4, 5 => [1982513341903124347, 1999966995302130801, 2020155775925603667, 2022169213560799673, 2023287009167147179, 2040404801957087557, 2046240237644253219, 2184639627709098411, 2189452094979981739, 2209094747134282267, 2313582985174427403, 2345020749619144119, 2386442886286528711, 2505149287063290547, 2515437284086596011, 2540432596250768817]
  | 4, 6 => [2613063648063546901, 2854460897936668075, 2904844878315731095, 2931892870281989291, 2939946366125124563, 3022802247611068331, 3035335716967217395, 3122600315003248059, 3125268637239390243, 3178055168394115703, 3241977996539782287, 3253333530479805041, 3391405306185485749, 3421137332773517877, 3444100084857078563, 3562121337101264771]
  | 4, 7 => [3563184025557748437, 3593815141554757291, 3600598112116708321, 3653597852260171891, 3660908961071442155, 3806902115369928901, 3873569653416695729, 3891492749354131831, 3899228913210354865, 3929945438338843313, 4074222292581811319, 4081370106945178027, 4194114417229904377, 4202323886994562667, 4265935540117744555, 4341811270397673643]
  | 4, 8 => [4358615510697686449, 4392284825761497857, 4472299304404186539, 4475769609116326533, 4543651537135646857, 4656249668669598215, 4731345404069637051, 4745051860425454783, 4811141736503196919, 4828910053064230087, 4833434905730959153, 4846958842580476985, 4854137615522969719, 4938144412951044843, 4963557904863139243, 4974882650747839403]
  | 4, 9 => [5024326646992223171, 5037556161879424709, 5072353979938987179, 5211873668048364459, 5227760731927364011, 5307290462946450635, 5327265642671174571, 5376418848429370915, 5406222719871003603, 5427049627096655019, 5500180913750025131, 5506987835122445253, 5526490686356352351, 5543496266564885283, 5612121687778987719, 5636166665821145119]
  | 4, 10 => [5653877670780782715, 5653877670784977083, 5656813285835587157, 5660708066795655595, 5770528416335143851, 5786547314682172843, 5801343340512473863, 5803717758400784031, 5830753531105286059, 5878367443559724107, 5890862237182618801, 5983123423321860339, 6008353166009312171, 6012705729936318123, 6012705729936356353, 6024290440400151467]
  | 4, 11 => [6093273376229375147, 6176934770677484201, 6263723918283159375, 6300150204182702257, 6405308015885078967, 6508504482391575675, 6518090644029973675, 6537743868739671359, 6652556769196909483, 6705457672353530027, 6789720562570623035, 6799287465534689643, 6810444985561741765, 6860183951152172987, 6869686849370420985, 6891605353092132951]
  | 4, 12 => [6910306615131860117, 6951760864560035117, 6959699531084570139, 7001935839505175689, 7083771152632613291, 7131013151905242587, 7131482643162735531, 7131984898414860091, 7234245431257547521, 7234245431257547691, 7234245431270982401, 7289537069849107859, 7293271407505797369, 7309059088155790251, 7336159903464232363, 7359501175738344363]
  | 4, 13 => [7371041050666153305, 7420508330215951189, 7422471110421980851, 7498178706868027819, 7508692187782053207, 7510282412478488955, 7514076710550799275, 7726450533119116491, 7775044849948780155, 7825982955818303237, 8062544867566822315, 8100311163549866667, 8279988402576390599, 8284434792948971387, 8458739379037924293, 8476268687870647159]
  | 4, 14 => [8499021532039245457, 8524635859058943189, 8555326521099953067, 8665261563062086735, 8714110150203818775, 8732778648600071257, 8761331812640666555, 8805431486222500995, 8859114792583960065, 8909692155683664827, 8941514180237059771, 9076590901390131137, 9122131189778696561, 9143275746309676791, 9150629237331651541, 9198248081834470331]
  | 4, 15 => [9237963228074944443, 9418143705031037171, 9462202826678025319, 9615500954924424811, 9778014491592412283, 9810353397234167233, 9810353397235150273, 9818387613188753279, 9909478919901033349, 9965763568645344035, 9985325763051930027, 9987742418398396353, 10005682947075632753, 10012183232065005091, 10029103836301295639, 10048268912283246507]
  | 4, 16 => [10086220820354322959, 10086401996499798955, 10181251513882423801, 10223725082405961643, 10257203384776766465, 10258952963459100679, 10315125874007099583, 10352245385869415339, 10370708403473845345, 10461014673111213307, 10461014673111237723, 10469176501446654123, 10475021901471096039, 10537818010601290183, 10537818010602273223, 10603673244554588919]
  | 4, 17 => [10725751859093988183, 10731644363611728901, 10731644363611729071, 10732508201994677425, 10753026931123007421, 10781283108154254251, 10814344522253236395, 10853097598518829995, 10871322181936811525, 10900948092615391665, 10932628779379942263, 11179648485917944197, 11241206408155552853, 11278342087081403571, 11309803566545445643, 11312021177170064311]
  | 4, 18 => [11332990860801014003, 11334297647850197419, 11339823024275784001, 11343466644653588043, 11360264970040685701, 11451842559767871809, 11460670739457418667, 11556358756176956505, 11570889259527508667, 11589679541500664019, 11591091590261263275, 11629946269658056271, 11632404927635213091, 11671617965306229691, 11671617965318130875, 11688933367175174315]
  | 4, 19 => [11751545519572062097, 11778575014179419489, 11810145746801790159, 11826268138125166271, 11827938940863259563, 11922499872295937417, 11931528656899983275, 11948707010516673037, 11982485423603521143, 12028719917475932049, 12087810129510468799, 12087810129510534335, 12099080800820856519, 12103774528915019505, 12115911213159599707, 12115911213162942043]
  | 4, 20 => [12121500069792494523, 12143538738656069823, 12154558971172037547, 12156861202262282927, 12167104551444891573, 12212464533461659137, 12212464533477134695, 12235252483021906445, 12294634993745898635, 12386618676124502299, 12409069165378145797, 12412616211405866827, 12412616211405907777, 12467159500664807339, 12514484387181035769, 12706178451239609259]
  | 4, 21 => [12814059852077604075, 12854164397394230113, 12856349820730786219, 12889726647411276225, 12911464023202613439, 12939891394447062449, 12939891394447259057, 12949786485633395091, 13003173496263026619, 13020904204218470555, 13046886788025600255, 13097487973057107575, 13109381737072789371, 13169052138162285509, 13169052138165365701, 13185060771325329755]
  | 4, 22 => [13199331983961791519, 13214226490803364779, 13231678606389430065, 13266766898056012715, 13286474051791823787, 13383776747730789035, 13414418684538383537, 13450054245395342251, 13476117067958723499, 13638471723524002731, 13653361648069018579, 13670219635828287387, 13690296878586298795, 13721985159818472379, 13724936010657392299, 13738311202007666267]
  | 4, 23 => [13772055784686363563, 13820124709928854443, 13970461722750020011, 13980802968174734691, 13980802968174779795, 14088153101880516601, 14125077315787130483, 14183252350331061839, 14301532307923419159, 14309473054451730623, 14330609618286724327, 14389626140426920823, 14389626140427641719, 14425053450529416107, 14436380272178061227, 14526007547337498199]
  | 4, 24 => [14545990421364339371, 14582114895011259307, 14592075046226640017, 14593892654718400171, 14625677074672950111, 14638845964565781537, 14776258090584733355, 14830865579447974337, 14894160563647073467, 14967698644507118959, 14981605491933452753, 15045347070002075255, 15048630164392518571, 15092235048377744577, 15117314459997274801, 15178878149056265387]
  | 4, 25 => [15179159007168528363, 15214818538603820481, 15217011233272817835, 15230834585484534699, 15424217056831422891, 15504693503930064889, 15504693503933145081, 15541770971726268937, 15567378130661377587, 15580956861877009579, 15584572640526607275, 15603202948429569427, 15677657198722007189, 15852673565097651807, 15917113922575541163, 15945746468727499313]
  | 4, 26 => [16008852286853750625, 16008852286853791681, 16046693501595693675, 16046712575271355681, 16074730353749005371, 16092116907415455935, 16201707056623733327, 16218030038682630387, 16372693452498496443, 16385788873240899009, 16396204744010310135, 16405523914853657003, 16411282602410652603, 16472942639454226097, 16511546767246707417, 16529623601664759415]
  | 4, 27 => [16543470804204984243, 16602314587973722027, 16605364159484711843, 16669287344437808999, 16669287344437850055, 16752769767513777335, 16761362537385930781, 16776459962733448559, 16918968802534564351, 16918968802534588767, 16968613947558502835, 17004266693617066923, 17005019011162651909, 17019723011749414603, 17206359442919793579, 17208159270090745363]
  | 4, 28 => [17299410749147314781, 17299410749147314935, 17406103135429094849, 17414810318610834347, 17419339930077717419, 17460709544529823475, 17473697759375188671, 17505709238016500923, 17515914410957444427, 17521844437733463619, 17549354554734555855, 17615950349257723067, 17658556670096198833, 17757858889196283915, 17800317354412436699, 17808669461690342203]
  | 4, 29 => [17849794445552511803, 17853135300791862903, 17905395570903927877, 18053655317297805915, 18110815623141542635, 18259691008710569483, 18259691008710594219, 18318014570454852523, 18322883628995871409]
  | 5, 0 => [18458766707530179, 67153265894312135, 102837949615306893, 129179760099236647, 228273467537850711, 239203209343699871, 259612424099402423, 315415355575056983, 343300414145205747, 405258842803163399, 421495543283092311, 422760430397647447, 427176219913998167, 433080033850871671, 455800087398613335, 594976814123214613]
  | 5, 1 => [699293196598779721, 835935452421038893, 858606626445738411, 860209557501391021, 866190479344067295, 871595564212121347, 906888839478209111, 916275949076926323, 926086396320581599, 999115267837496927, 1011568349350124887, 1040598274214700823, 1044081537918582591, 1063972601839548423, 1067566697867405911, 1109454332860838319]
  | 5, 2 => [1145400163057491799, 1163846110330220483, 1174347510216231731, 1177438927973319083, 1201223325855017559, 1217776364175039719, 1217776364175092759, 1236543573706428007, 1260103870607688023, 1289020600901047095, 1304935047022722807, 1331846101905217415, 1345438295337757271, 1379262873899187691, 1391486444749726465, 1391486444749726635]
  | 5, 3 => [1391486444749751051, 1391486444750185387, 1391486444750971819, 1391486444760867755, 1422690698706513247, 1444395142792628757, 1480427211460319683, 1510773411924238071, 1515432611326861493, 1541239720036256819, 1573735181360014191, 1624802130176862807, 1692130567427001431, 1798461151142903255, 1802783359413283415, 1847105984257044743]
  | 5, 4 => [1917084366073295175, 1934131638727429487, 1982513341903124347, 2065590593686988821, 2071120812218268699, 2112653037486147927, 2115257421474955247, 2142235141032603575, 2155825602948337323, 2184639627709098411, 2214422080281628741, 2278271479491547285, 2288991044661989207, 2295888367356981511, 2305326390593743447, 2368952624734466311]
  | 5, 5 => [2405385756920480885, 2461239057396835049, 2463945626590977447, 2470528736038832967, 2503491390481158743, 2523001968604904471, 2552802137202957715, 2687734962536090799, 2714428340780839463, 2727965591074366363, 2808633889338431663, 2848982172047322295, 2868865871065960239, 2888966717459261661, 2897577980084419245, 2898448834162595911]
  | 5, 6 => [3028320399490466055, 3072289450386715367, 3095994680187820103, 3125721693097540101, 3126606242027162133, 3126606242027200703, 3131877896324752587, 3136486622925701639, 3139905069380064855, 3201709630693189327, 3246116925527805783, 3284310931488452781, 3386397259599010375, 3400213212251363779, 3408406201653038019, 3449538163608203863]
  | 5, 7 => [3462189365214098887, 3480013404987439875, 3484227218662134613, 3502237847047724007, 3540871401376410199, 3548396572989133189, 3618553892862357107, 3619126124497058563, 3646889900928026591, 3799914415307989445, 3837951409318012791, 3841774332989333767, 3904219659247881979, 3906869708195332439, 3955277260324366935, 3959061200212636377]
  | 5, 8 => [3979155955610639191, 4081370106945178027, 4120606789827211463, 4125863825164225045, 4127812087589105339, 4142407906430458931, 4160432225610687805, 4202323886994562667, 4269579963099334623, 4284825724807990615, 4285687027380430483, 4291831941463064839, 4305654354590770349, 4342028579112492263, 4429723169471921687, 4498501747809562213]
  | 5, 9 => [4531220895854783063, 4541577726553485251, 4576743456926147293, 4578548032368306775, 4599953797125602729, 4615604487185477895, 4639432676059325229, 4654983460752599541, 4683126069082451463, 4701870240175333125, 4762716162335468119, 4769344411865707651, 4873179338540141077, 4893711131632410343, 4913304436106872583, 4919418839059924175]
  | 5, 10 => [4942692931194342887, 4983050952593355927, 5046152940658584151, 5104067524976508339, 5131511938923516339, 5207075525139605955, 5233036457505900069, 5238280581455192471, 5262724446971381727, 5308105397944897559, 5324070990285819927, 5344049478057287511, 5353298032005747799, 5367742349968891735, 5367742349968908375, 5367742349968930301]
  | 5, 11 => [5379524828242720855, 5393280443995763791, 5406222719871003603, 5422527401964009669, 5461303166095279879, 5461303166095308807, 5461303166095322541, 5500180913750025131, 5513249475242227021, 5525528802874476681, 5534258326585322833, 5543496266564885283, 5555969973880079559, 5565487645415186249, 5577000474500132541, 5620044552176465135]
  | 5, 12 => [5641957345374614907, 5659819614292158327, 5692255115023810887, 5696113473167856917, 5703302687352130481, 5736702773652082007, 5742677767246993091, 5783935162040284099, 5879581297591830871, 5898212977724358583, 5928716608688244703, 5946637611055050247, 5962564866632141299, 5977587792032304061, 6012705729936318123, 6013605311758017325]
  | 5, 13 => [6032997052227933967, 6032997052231035075, 6074780791709633255, 6093273376229375147, 6113700146437161415, 6113700146437164295, 6113700146437164491, 6113700146437173225, 6113700146437173511, 6113700146437173751, 6113700146437176317, 6113700146437176827, 6113700146437176839, 6113700146437177005, 6113700146437177035, 6113700146437177079]
  | 5, 14 => [6113700146437179791, 6113700146437185959, 6113700146437188359, 6113700146437188525, 6113700146437195075, 6113700146437198167, 6113700146437198855, 6113700146437210541, 6113700146437210571, 6113700146437210615, 6113700146437212941, 6113700146437213451, 6113700146437213703, 6113700146437219109, 6113700146437222711, 6113700146437222919]
  | 5, 15 => [6171041655698875755, 6198692894262948293, 6209927741059927491, 6229611641551839579, 6239623542004442597, 6334933262046734823, 6389041849242208419, 6463297182009755555, 6490466357077728451, 6533660210363167831, 6543302552947821471, 6544365366220030141, 6576436852768205431, 6593249193196155871, 6654761578738915359, 6658724385202279743]
  | 5, 16 => [6677917686748008471, 6699653916048124933, 6745455926013444359, 6745455926014525131, 6753008212915949931, 6770319023593429443, 6809809242336938469, 6847999415917586011, 6853017680247099655, 6855039158644592293, 6881200230538111575, 6883724976549586965, 6890147010897064083, 6897440075818140181, 6933242712893024735, 6990833246417021527]
  | 5, 17 => [6990833246417043709, 7018658424331075295, 7019782400859829621, 7060341679114931543, 7073857615918300479, 7077258937180534503, 7116510618427137255, 7197395316978424769, 7217163353222541233, 7234245431257547521, 7257405946881305055, 7259039214993832397, 7277623743376815845, 7321221230725681175, 7355424950422436831, 7390034037407262299]
  | 5, 18 => [7585672825719735047, 7607912601038831207, 7712134390454557927, 7738988658635105015, 7742061986821986941, 7746302445370046793, 7780633748294318561, 7795916492388460005, 7798383001966090005, 7845192990044531835, 7867205403958971359, 7887005613598992623, 7887226201976885991, 7914904975811278963, 7963162871416745923, 8213203250418435847]
  | 5, 19 => [8249409088740561259, 8265348899110430819, 8265948192772097991, 8295835483548830229, 8311579223687220567, 8311579223690785367, 8323270737831926391, 8348061115892254723, 8352473746192375639, 8400261587015495175, 8424010855276624067, 8433755752442045429, 8528680008055705311, 8548815263561449823, 8558923803735381063, 8595449386292505175]
  | 5, 20 => [8608004212256460823, 8678469723333279143, 8689726166623613757, 8744239139467054599, 8867837028562319739, 8909692155683664827, 8928125621575594247, 9036532309806742295, 9071163161213824855, 9103210152057245779, 9118099967515605507, 9122131189778696561, 9156446825373464621, 9161655602746136327, 9184826493817210359, 9184826493817960967]
  | 5, 21 => [9236328979641408091, 9259833783057594455, 9272253617052146031, 9306895291090496403, 9337699174294595845, 9357077554721399517, 9451829573607770645, 9460747843212571843, 9467331536219506919, 9494118154962299479, 9556829764842329461, 9619950843067954747, 9652545754930261591, 9663866654795844117, 9708758084168276823, 9718115896141070599]
  | 5, 22 => [9757290148993982471, 9759989950864301399, 9765960330128814047, 9766316469260271207, 9810353397234167233, 9823654373215126007, 9823654373215154439, 9911109947912754183, 9948527608425702979, 9976615674286152555, 9981706241247896657, 10048268912283246507, 10079100588399626099, 10108169458607933191, 10249515817544135587, 10278329164282760571]
  | 5, 23 => [10281942767257938519, 10446481436215294807, 10462333562633568197, 10476891591541296067, 10502970420445958167, 10537818010601290183, 10603155037395557607, 10603673244554588919, 10642632223596410711, 10652500606722131935, 10652512284740751729, 10693758249627650907, 10731867513775540757, 10732508201994677425, 10743779205368408663, 10765665751511803887]
  | 5, 24 => [10791285795823847445, 10792969433223154197, 10793563864364925229, 10814344522253236395, 10814561371977456031, 10953320394067294903, 10960352429252253925, 11017278762368805915, 11017329297862762823, 11050367189079325187, 11134655472490955183, 11156569187563589927, 11164661856471506999, 11221281264955274247, 11262200872574658189, 11372921565733056007]
  | 5, 25 => [11385896320025717335, 11385896320025729703, 11440501268007438303, 11448780669687902935, 11448780669687927415, 11519320725515139187, 11531698913696119039, 11629946269658056271, 11633814487665957871, 11643011251414452269, 11737795455708766991, 11737795455708819395, 11768513518470942725, 11853889791451023327, 11853889791451040531, 11868783489812542215]
  | 5, 26 => [12029669407120732477, 12044893558635961863, 12048968250286004759, 12082186886234555381, 12087214959724019365, 12087810129510468799, 12115911213162942043, 12132697308944798807, 12143538738656069823, 12156535502655534637, 12171739880691450119, 12171739880692268791, 12223152075502970199, 12249956730200237659, 12262920833536655563, 12318432357797946591]
  | 5, 27 => [12322232172105461231, 12326303412423912023, 12326303412423934205, 12359707542342345717, 12368729499417537111, 12388554568576475067, 12409069165378145797, 12478006321518487977, 12498697976030384575, 12520571652305334211, 12529710372018132199, 12673969929783868181, 12681445998418157799, 12699554166041685223, 12703288116472480815, 12703784099092541015]
  | 5, 28 => [12706178451239609259, 12745780220772379223, 12766342293638832511, 12774585326867586135, 12907266834779682119, 12939891394447259057, 12995071473510375085, 13004893721852598871, 13019743902046308423, 13054714699311919191, 13084828419087710979, 13097487973057107575, 13121388885565984857, 13169052138162285509, 13199896889661592885, 13223663677676194677]
  | 5, 29 => [13286474051791823787, 13329420481599399875, 13334097269026399021, 13345685096738654235, 13380326118957200111, 13435251422664048903, 13444317254495267415, 13506278196658907359, 13571370574962893813, 13634134886992042799, 13714806583008437237, 13715588701704529225, 13724936010657392299, 13732732448506929941, 13771747513159378965, 13789332067987819031]
  | 5, 30 => [13800405646815223639, 13826545550283435527, 13845455717119685751, 13874318039909287359, 13876665542770591765, 13964587646425577559, 13977822092877674567, 13980802968174779795, 13994499599139977973, 14016200650361236055, 14018424904616938471, 14034252899045389799, 14051079687169012703, 14073943220675717899, 14080484531376309303, 14081397402193434695]
  | 5, 31 => [14081781793446188847, 14120511341582614521, 14131360518563805461, 14199160112804526595, 14213697881184362327, 14221332023098422255, 14261175974652258027, 14263479724303756595, 14323713804365097559, 14389626140426920823, 14404449879938786215, 14408762508596196885, 14418751096026145511, 14421139128721675389, 14507451288808530653, 14550447017012783703]
  | 5, 32 => [14577638442207636055, 14599329916451716415, 14635822194047545799, 14687358545770826231, 14704707515652378903, 14773602195055829255, 14793526343195297197, 14797586328211156931, 14815514778964191431, 14832700492812074599, 14946696041293332419, 14984664554552296535, 14990191590177213015, 15089789945580898055, 15090057092256034311, 15106795929672286471]
  | 5, 33 => [15118668171149081919, 15178878149056265387, 15194172392516238099, 15196842039695662069, 15214418126629729851, 15287553943104881795, 15289705264235000407, 15361349351485797975, 15419690825960420159, 15424194350391811219, 15452973404872566791, 15485381246319141415, 15487824602622542095, 15493332560489896791, 15504693503933145081, 15511002298908458429]
  | 5, 34 => [15623251047756405187, 15651785235011541429, 15668493118744658183, 15683790902151943943, 15702572903475170755, 15718920865328033191, 15747408982645248183, 15859900962385428999, 15917113922575541163, 15933198060778084255, 16008852286853791681, 16090650183403924055, 16140351316214733251, 16160435776439832597, 16195413216615492397, 16200752233854816627]
  | 5, 35 => [16216946292723182871, 16218030038682630387, 16228893798792129111, 16272974410135771587, 16291409776582218007, 16360351807442975351, 16372693452498496443, 16387203580669736291, 16405546334194845663, 16487428244614596063, 16489516781418757799, 16565066414617533671, 16565664953037945431, 16592300754394396905, 16602314587973722027, 16613709725278428099]
  | 5, 36 => [16671822447890007479, 16677571848547114339, 16679288977492472439, 16683174463356083431, 16727279583633170965, 16733943879473542925, 16733994752259085467, 16747666187757414421, 16747666187757414591, 16747666187767506965, 16792259235974629909, 16830607230623686473, 16832516593417375591, 16851188138492156757, 16865738204069958183, 16912326275041593711]
  | 5, 37 => [16931119686741622935, 16937494729745857711, 16976818080710879831, 17007001173717455583, 17040805338846654039, 17086940186020759303, 17109616025193208167, 17132821912793833735, 17136033770962313651, 17191616721456136927, 17205953876258862883, 17222477098287130871, 17227961046298443607, 17246512564916392555, 17284834797551835243, 17320773451228276711]
  | 5, 38 => [17373738888063312889, 17440655200776688857, 17465305909675509727, 17468992762028821699, 17485297088848314391, 17574006542418001655, 17576134965747356279, 17580383962467756631, 17591032953079188999, 17649137096519158723, 17697435913546967455, 17770878655177075221, 17774715315849645799, 17817574504285217031, 17925830974808975703, 17940431254271039235]
  | 5, 39 => [17959968642802140759, 18079991792093530133, 18123191807814610151, 18130228208697055767, 18162010411068644319, 18200210526821160023, 18222479130376890967, 18269437995935044215, 18322883628995871409]
  | 6, 0 => [1217776364175039719, 1391486444749726635, 3095994680187820103, 3126606242027162133, 3246116925527805783, 3408406201653038019, 3540871401376410199, 3619126124497058563, 3841774332989333767, 4576743456926147293, 5367742349968891735, 5461303166095279879, 5565487645415186249, 5659819614292158327, 6113700146437164491, 6113700146437173751]
  | 6, 1 => [6113700146437176839, 6113700146437188525, 6543302552947821471, 6593249193196155871, 6753008212915949931, 6990833246417021527, 7060341679114931543, 7073857615918300479, 7607912601038831207, 7914904975811278963, 9708758084168276823, 9823654373215154439, 11385896320025717335, 11448780669687927415, 11737795455708819395, 11853889791451023327]
  | 6, 2 => [12249956730200237659, 12326303412423912023, 12359707542342345717, 12699554166041685223, 13334097269026399021, 13876665542770591765, 16090650183403924055, 16747666187757414421, 18200210526821160023]
  | 7, 0 => [1391486444749726635]
  | _, _ => []

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary

namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary

private def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrdered x (ordered xs)

private def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def count : Nat → Nat
  | 2 => 3
  | 3 => 29
  | 4 => 473
  | 5 => 633
  | 6 => 41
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

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary
namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_2_0 :
    ∀ k, 0 ≤ k → k < 3 → blocks 2 (readState 2 k) = true :=
  span_ok (show span (fun k => blocks 2 (readState 2 k)) 3 0 = true from by decide +kernel)

private theorem all_2 :
    ∀ k, 0 ≤ k → k < 3 → blocks 2 (readState 2 k) = true :=
  span_2_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_0 :
    ∀ k, 0 ≤ k → k < 16 → blocks 3 (readState 3 k) = true :=
  span_ok (show span (fun k => blocks 3 (readState 3 k)) 16 0 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_3_16 :
    ∀ k, 16 ≤ k → k < 29 → blocks 3 (readState 3 k) = true :=
  span_ok (show span (fun k => blocks 3 (readState 3 k)) 13 16 = true from by decide +kernel)

private theorem all_3 :
    ∀ k, 0 ≤ k → k < 29 → blocks 3 (readState 3 k) = true :=
  range_split span_3_0 (span_3_16)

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
    ∀ k, 128 ≤ k → k < 144 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 128 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_144 :
    ∀ k, 144 ≤ k → k < 160 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 144 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_160 :
    ∀ k, 160 ≤ k → k < 176 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 160 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_176 :
    ∀ k, 176 ≤ k → k < 192 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 176 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_192 :
    ∀ k, 192 ≤ k → k < 208 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 192 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_208 :
    ∀ k, 208 ≤ k → k < 224 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 208 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_224 :
    ∀ k, 224 ≤ k → k < 240 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 224 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_240 :
    ∀ k, 240 ≤ k → k < 256 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 240 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_256 :
    ∀ k, 256 ≤ k → k < 272 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 256 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_272 :
    ∀ k, 272 ≤ k → k < 288 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 272 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_288 :
    ∀ k, 288 ≤ k → k < 304 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 288 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_304 :
    ∀ k, 304 ≤ k → k < 320 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 304 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_320 :
    ∀ k, 320 ≤ k → k < 336 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 320 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_336 :
    ∀ k, 336 ≤ k → k < 352 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 336 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_352 :
    ∀ k, 352 ≤ k → k < 368 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 352 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_368 :
    ∀ k, 368 ≤ k → k < 384 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 368 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_384 :
    ∀ k, 384 ≤ k → k < 400 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 384 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_400 :
    ∀ k, 400 ≤ k → k < 416 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 400 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_416 :
    ∀ k, 416 ≤ k → k < 432 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 416 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_432 :
    ∀ k, 432 ≤ k → k < 448 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 432 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_448 :
    ∀ k, 448 ≤ k → k < 464 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 16 448 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_464 :
    ∀ k, 464 ≤ k → k < 473 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 9 464 = true from by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 473 → blocks 4 (readState 4 k) = true :=
  range_split span_4_0 (range_split span_4_16 (range_split span_4_32 (range_split span_4_48 (range_split span_4_64 (range_split span_4_80 (range_split span_4_96 (range_split span_4_112 (range_split span_4_128 (range_split span_4_144 (range_split span_4_160 (range_split span_4_176 (range_split span_4_192 (range_split span_4_208 (range_split span_4_224 (range_split span_4_240 (range_split span_4_256 (range_split span_4_272 (range_split span_4_288 (range_split span_4_304 (range_split span_4_320 (range_split span_4_336 (range_split span_4_352 (range_split span_4_368 (range_split span_4_384 (range_split span_4_400 (range_split span_4_416 (range_split span_4_432 (range_split span_4_448 (span_4_464)))))))))))))))))))))))))))))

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
    ∀ k, 304 ≤ k → k < 320 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 304 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_320 :
    ∀ k, 320 ≤ k → k < 336 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 320 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_336 :
    ∀ k, 336 ≤ k → k < 352 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 336 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_352 :
    ∀ k, 352 ≤ k → k < 368 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 352 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_368 :
    ∀ k, 368 ≤ k → k < 384 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 368 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_384 :
    ∀ k, 384 ≤ k → k < 400 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 384 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_400 :
    ∀ k, 400 ≤ k → k < 416 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 400 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_416 :
    ∀ k, 416 ≤ k → k < 432 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 416 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_432 :
    ∀ k, 432 ≤ k → k < 448 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 432 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_448 :
    ∀ k, 448 ≤ k → k < 464 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 448 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_464 :
    ∀ k, 464 ≤ k → k < 480 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 464 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_480 :
    ∀ k, 480 ≤ k → k < 496 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 480 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_496 :
    ∀ k, 496 ≤ k → k < 512 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 496 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_512 :
    ∀ k, 512 ≤ k → k < 528 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 512 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_528 :
    ∀ k, 528 ≤ k → k < 544 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 528 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_544 :
    ∀ k, 544 ≤ k → k < 560 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 544 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_560 :
    ∀ k, 560 ≤ k → k < 576 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 560 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_576 :
    ∀ k, 576 ≤ k → k < 592 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 576 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_592 :
    ∀ k, 592 ≤ k → k < 608 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 592 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_608 :
    ∀ k, 608 ≤ k → k < 624 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 16 608 = true from by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_624 :
    ∀ k, 624 ≤ k → k < 633 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 9 624 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 633 → blocks 5 (readState 5 k) = true :=
  range_split span_5_0 (range_split span_5_16 (range_split span_5_32 (range_split span_5_48 (range_split span_5_64 (range_split span_5_80 (range_split span_5_96 (range_split span_5_112 (range_split span_5_128 (range_split span_5_144 (range_split span_5_160 (range_split span_5_176 (range_split span_5_192 (range_split span_5_208 (range_split span_5_224 (range_split span_5_240 (range_split span_5_256 (range_split span_5_272 (range_split span_5_288 (range_split span_5_304 (range_split span_5_320 (range_split span_5_336 (range_split span_5_352 (range_split span_5_368 (range_split span_5_384 (range_split span_5_400 (range_split span_5_416 (range_split span_5_432 (range_split span_5_448 (range_split span_5_464 (range_split span_5_480 (range_split span_5_496 (range_split span_5_512 (range_split span_5_528 (range_split span_5_544 (range_split span_5_560 (range_split span_5_576 (range_split span_5_592 (range_split span_5_608 (span_5_624)))))))))))))))))))))))))))))))))))))))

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
    ∀ k, 32 ≤ k → k < 41 → blocks 6 (readState 6 k) = true :=
  span_ok (show span (fun k => blocks 6 (readState 6 k)) 9 32 = true from by decide +kernel)

private theorem all_6 :
    ∀ k, 0 ≤ k → k < 41 → blocks 6 (readState 6 k) = true :=
  range_split span_6_0 (range_split span_6_16 (span_6_32))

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
  · exact all_2 i (Nat.zero_le i) hi
  · exact all_3 i (Nat.zero_le i) hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi
  · exact all_6 i (Nat.zero_le i) hi
  · exact all_7 i (Nat.zero_le i) hi

set_option maxRecDepth 40000 in
private theorem listedRoots : ∀ s : Fin 8, 4 ≤ s.val →
    tracked s.val (roots.map (·&&&domain)) = true := by decide +kernel

theorem eight_binary_gates : Lower true domain roots target 8 := by
  apply lower_of_search initial missing
  intro s bound run
  have low := run_len run
  have sz : (roots.map (·&&&domain)).length = 5 := by decide
  rw [sz] at low
  have s4 : 4 ≤ s := by omega
  obtain ⟨i, hi, eq⟩ := tracked_index (listedRoots ⟨s, by omega⟩ s4)
  exact no_run_table allStates s i hi (eq.symm ▸ Run.perm (ordered_perm _) run)

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary
namespace PEqualNP.Outside.V_meta_71286__k9_aux.CircuitSlice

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

end PEqualNP.Outside.V_meta_71286__k9_aux.CircuitSlice

namespace PEqualNP.Outside.V_meta_71286__k9_aux.Binary

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fn (x : Fin 5 → Bool) : Bool := (20930431 : Nat).testBit (tableIndex x)

private def point (r : Nat) : Fin 5 → Bool := fun i => r.testBit i.val

private theorem raw_rows : ∀ r : Fin 32,
    roots.map (·.testBit r.val) = List.ofFn (point r.val) := by decide +kernel

private theorem target_eval : ∀ r : Fin 32,
    (20930431 : Nat).testBit r.val = fn (point r.val) := by decide +kernel

private theorem on_domain : ∀ r : Fin 32, domain.testBit r.val = true := by decide +kernel

private theorem one_not (C : Circuit) (fan : FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = fn x) :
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
  obtain ⟨B, _, preserves⟩ := PEqualNP.Outside.V_meta_71286__k9_aux.CircuitSlice.slice C.gates 5 {C.output} good
  let low := List.ofFn (fun _ : Fin 5 => false)
  let high := List.ofFn (fun _ : Fin 5 => true)
  have ll : low.length = 5 := by simp [low]
  have lh : high.length = 5 := by simp [high]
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
    ∀ bound : Nat, HasCircuitSize 5 fn bound → 9 ≤ bound := by
  rintro bound ⟨C, fan, size, computes⟩
  obtain ⟨g, ing, has⟩ := one_not C fan computes
  have start : ∀ v ∈ roots, Avail true mask256 roots v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, paid, reach, supply⟩ :=
    execN_reach true C.gates roots fan (fun h => Bool.noConfusion h)
      0 roots roots rfl start
  let out := (execN C.gates roots).getD C.output 0
  have outmask : out &&& domain = 20930431 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    by_cases inside : r < 32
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
        exact lt_of_lt_of_le (by decide : domain < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
      have ht : (20930431 : Nat).testBit r = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (by decide : (20930431 : Nat) < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega))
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

def witness : Circuit :=
   ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem upper : HasCircuitSize 5 fn 9 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_71286__k9_aux.Binary

theorem PEqualNP.Outside.V_meta_71286__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (20930431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (20930431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_71286__k9_aux.Binary.upper, PEqualNP.Outside.V_meta_71286__k9_aux.Binary.lower_from_binary PEqualNP.Outside.V_meta_71286__k9_aux.Binary.eight_binary_gates⟩
