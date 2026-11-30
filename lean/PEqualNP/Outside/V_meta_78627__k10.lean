import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78627__k10_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

theorem Run.done {d y : Nat} : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {d y : Nat} {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {d y : Nat} {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {d y : Nat} {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {d y : Nat} {P : ∀ t ws, RunD d y t ws → Prop}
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
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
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
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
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
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [mask256 / (2 ^ 1 + 1) * 2 ^ 1,
   mask256 / (2 ^ 2 + 1) * 2 ^ 2,
   mask256 / (2 ^ 4 + 1) * 2 ^ 4,
   mask256 / (2 ^ 8 + 1) * 2 ^ 8,
   mask256 / (2 ^ 16 + 1) * 2 ^ 16,
   mask256 / (2 ^ 32 + 1) * 2 ^ 32,
   mask256 / (2 ^ 64 + 1) * 2 ^ 64,
   mask256 / (2 ^ 128 + 1) * 2 ^ 128]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def goalT : Nat := 17215830820326006912

def dom_d35_2 : Nat := 1145324612
def roots_d35_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd35_2_pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (18, 22), (18, 26)]
def Sd35_2_r1sG : List Nat := [6, 6, 10, 10, 18, 18]
def Sd35_2_r2sG : List Nat := [14, 22, 14, 26, 22, 26]
def Sd35_2_mpG : Nat := 2 ^ 6 - 1
def Sd35_2_pool6G : List Nat := []
def Sd35_2_xsM : List Nat := roots_d35_2.map (· &&& dom_d35_2)
def Sd35_2_goalM : Nat := goalT &&& dom_d35_2
def Sd35_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd35_2_dictT : Nat → List Nat
  | 0 => [1077952576, 1140868096, 1145307136]
  | _ => []
def Sd35_2_wireAt (i : Nat) : Nat := (Sd35_2_dictT (i / 64)).getD (i % 64) 0
def Sd35_2_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd35_2_SS (s j : Nat) : List Nat := ((Sd35_2_stT s (j / 64)).getD (j % 64) []).map Sd35_2_wireAt
def Sd35_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_2_SS s j).map (fun w => (w, projBit Sd35_2_r1sG w, projBit Sd35_2_r2sG w))
theorem Sd35_2_SD_eq (s j : Nat) :
    Sd35_2_SD s j = (Sd35_2_SS s j).map (fun w => (w, projBit Sd35_2_r1sG w, projBit Sd35_2_r2sG w)) := rfl
def Sd35_2_htT : Nat → Nat → List Nat
  | 2, 0 => [941833392]
  | 3, 0 => [941833392]
  | _, _ => []
def Sd35_2_htAt (s i : Nat) : Nat := (Sd35_2_htT s (i / 64)).getD (i % 64) 0
def Sd35_2_idxH (s h : Nat) : Nat := bsr (Sd35_2_htAt s) h 20 0 (Sd35_2_NN s)
def Sd35_2_idx (s : Nat) (zs : List Nat) : Nat := Sd35_2_idxH s (hk 0 zs)
def Sd35_2_CN : Nat → Nat
  | _ => 0
def Sd35_2_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd35_2_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd35_2_chAt (s i : Nat) : Nat := (Sd35_2_chT s (i / 64)).getD (i % 64) 0
def Sd35_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd35_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_2_cidxH (s h : Nat) : Nat := bsr (Sd35_2_chAt s) h 20 0 (Sd35_2_CN s)
def Sd35_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd35_2_cidxH s h
  decide (i < Sd35_2_CN s) && (Sd35_2_chAt s i == h) && Sd35_2_checkCutByIdx s ws (Sd35_2_cvAt s i)
def Sd35_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_2_cutHitH s (hk 0 ws) ws
theorem Sd35_2_cutHitH_sound {u ys} (h : Sd35_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_2 Sd35_2_goalM u ys := by
  unfold Sd35_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd35_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_2_cutHit_sound {u ys} (h : Sd35_2_cutHit u ys = true) : ¬ RunD dom_d35_2 Sd35_2_goalM u ys := Sd35_2_cutHitH_sound h
def Sd35_2_ori (zs : List Nat) : List Nat := zs
theorem Sd35_2_ori_ok {u ys} (h : RunD dom_d35_2 Sd35_2_goalM u ys) : RunD dom_d35_2 Sd35_2_goalM u (Sd35_2_ori ys) := h
def Sd35_2_Z (s : Nat) := bar dom_d35_2 Sd35_2_goalM Sd35_2_pairsG Sd35_2_r1sG Sd35_2_r2sG Sd35_2_mpG Sd35_2_SD Sd35_2_SS Sd35_2_NN Sd35_2_htAt Sd35_2_idxH Sd35_2_ori 0 Sd35_2_pool6G Sd35_2_cutHitH s
theorem Sd35_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_2_Z 0 i = true := by omega
theorem Sd35_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd35_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd35_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_2_Z 3) 1 0 = true)
theorem Sd35_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_2_NN s, Sd35_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_2_z3 i (Nat.zero_le i) hi
def Sd35_2_RootG (s : Nat) : Bool :=
  scr dom_d35_2 Sd35_2_goalM s Sd35_2_pool6G Sd35_2_xsM || Sd35_2_cutHit s (Sd35_2_ori Sd35_2_xsM) || found Sd35_2_SS Sd35_2_NN Sd35_2_idx s (Sd35_2_ori Sd35_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_2_rootChecked : span Sd35_2_RootG 2 2 = true := by decide +kernel
theorem Sd35_2_proper_failG : ∀ zs ∈ Sd35_2_xsM.sublists, zs ≠ Sd35_2_xsM → unorientedCov Sd35_2_pairsG zs = false := by decide +kernel
theorem Sd35_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_2 Sd35_2_goalM s Sd35_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_2_rootChecked s hmin (by omega)
  unfold Sd35_2_RootG at hr
  rw [scr_no Sd35_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_2_cutHit_sound hcut (Sd35_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_2_SD_eq (by decide +kernel) Sd35_2_ori_ok Sd35_2_cutHitH_sound Sd35_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_2_ori_ok h))
theorem Sd35_2_noCircuit : Lower dom_d35_2 roots_d35_2 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d35_2 goalT := by
    have h0 : isConstB dom_d35_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd35_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd35_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd35_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd35_2_xsM
  · subst heq; exact Sd35_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd35_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd35_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d35_2 : Lower dom_d35_2 roots_d35_2 goalT 4 := Sd35_2_noCircuit

def dom_d3_2 : Nat := 4919131752989213764
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919131751843889152, 6, 38)] (by decide +kernel) (by decide +kernel) low_d35_2

def dom_d26_2 : Nat := 876173328588
def roots_d26_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def Sd26_2_pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (6, 7), (6, 38), (34, 35), (34, 38)]
def Sd26_2_r1sG : List Nat := [3, 3, 6, 6, 34, 34]
def Sd26_2_r2sG : List Nat := [7, 35, 7, 38, 35, 38]
def Sd26_2_mpG : Nat := 2 ^ 6 - 1
def Sd26_2_pool6G : List Nat := []
def Sd26_2_xsM : List Nat := roots_d26_2.map (· &&& dom_d26_2)
def Sd26_2_goalM : Nat := goalT &&& dom_d26_2
def Sd26_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd26_2_dictT : Nat → List Nat
  | 0 => [584115552392, 824633721024, 876173328384]
  | _ => []
def Sd26_2_wireAt (i : Nat) : Nat := (Sd26_2_dictT (i / 64)).getD (i % 64) 0
def Sd26_2_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd26_2_SS (s j : Nat) : List Nat := ((Sd26_2_stT s (j / 64)).getD (j % 64) []).map Sd26_2_wireAt
def Sd26_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd26_2_SS s j).map (fun w => (w, projBit Sd26_2_r1sG w, projBit Sd26_2_r2sG w))
theorem Sd26_2_SD_eq (s j : Nat) :
    Sd26_2_SD s j = (Sd26_2_SS s j).map (fun w => (w, projBit Sd26_2_r1sG w, projBit Sd26_2_r2sG w)) := rfl
def Sd26_2_htT : Nat → Nat → List Nat
  | 2, 0 => [2980835200]
  | 3, 0 => [2980835200]
  | _, _ => []
def Sd26_2_htAt (s i : Nat) : Nat := (Sd26_2_htT s (i / 64)).getD (i % 64) 0
def Sd26_2_idxH (s h : Nat) : Nat := bsr (Sd26_2_htAt s) h 20 0 (Sd26_2_NN s)
def Sd26_2_idx (s : Nat) (zs : List Nat) : Nat := Sd26_2_idxH s (hk 0 zs)
def Sd26_2_CN : Nat → Nat
  | _ => 0
def Sd26_2_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd26_2_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd26_2_chAt (s i : Nat) : Nat := (Sd26_2_chT s (i / 64)).getD (i % 64) 0
def Sd26_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd26_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd26_2_cidxH (s h : Nat) : Nat := bsr (Sd26_2_chAt s) h 20 0 (Sd26_2_CN s)
def Sd26_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd26_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd26_2_cidxH s h
  decide (i < Sd26_2_CN s) && (Sd26_2_chAt s i == h) && Sd26_2_checkCutByIdx s ws (Sd26_2_cvAt s i)
def Sd26_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd26_2_cutHitH s (hk 0 ws) ws
theorem Sd26_2_cutHitH_sound {u ys} (h : Sd26_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d26_2 Sd26_2_goalM u ys := by
  unfold Sd26_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd26_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd26_2_cutHit_sound {u ys} (h : Sd26_2_cutHit u ys = true) : ¬ RunD dom_d26_2 Sd26_2_goalM u ys := Sd26_2_cutHitH_sound h
def Sd26_2_ori (zs : List Nat) : List Nat := zs
theorem Sd26_2_ori_ok {u ys} (h : RunD dom_d26_2 Sd26_2_goalM u ys) : RunD dom_d26_2 Sd26_2_goalM u (Sd26_2_ori ys) := h
def Sd26_2_Z (s : Nat) := bar dom_d26_2 Sd26_2_goalM Sd26_2_pairsG Sd26_2_r1sG Sd26_2_r2sG Sd26_2_mpG Sd26_2_SD Sd26_2_SS Sd26_2_NN Sd26_2_htAt Sd26_2_idxH Sd26_2_ori 0 Sd26_2_pool6G Sd26_2_cutHitH s
theorem Sd26_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd26_2_Z 0 i = true := by omega
theorem Sd26_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd26_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd26_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd26_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd26_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd26_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd26_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd26_2_Z 3) 1 0 = true)
theorem Sd26_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd26_2_NN s, Sd26_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd26_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd26_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd26_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd26_2_z3 i (Nat.zero_le i) hi
def Sd26_2_RootG (s : Nat) : Bool :=
  scr dom_d26_2 Sd26_2_goalM s Sd26_2_pool6G Sd26_2_xsM || Sd26_2_cutHit s (Sd26_2_ori Sd26_2_xsM) || found Sd26_2_SS Sd26_2_NN Sd26_2_idx s (Sd26_2_ori Sd26_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd26_2_rootChecked : span Sd26_2_RootG 2 2 = true := by decide +kernel
theorem Sd26_2_proper_failG : ∀ zs ∈ Sd26_2_xsM.sublists, zs ≠ Sd26_2_xsM → unorientedCov Sd26_2_pairsG zs = false := by decide +kernel
theorem Sd26_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d26_2 Sd26_2_goalM s Sd26_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd26_2_rootChecked s hmin (by omega)
  unfold Sd26_2_RootG at hr
  rw [scr_no Sd26_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd26_2_cutHit_sound hcut (Sd26_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd26_2_SD_eq (by decide +kernel) Sd26_2_ori_ok Sd26_2_cutHitH_sound Sd26_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd26_2_ori_ok h))
theorem Sd26_2_noCircuit : Lower dom_d26_2 roots_d26_2 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d26_2 goalT := by
    have h0 : isConstB dom_d26_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd26_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd26_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd26_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd26_2_xsM
  · subst heq; exact Sd26_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd26_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd26_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d26_2 : Lower dom_d26_2 roots_d26_2 goalT 4 := Sd26_2_noCircuit

def dom_d10_2 : Nat := 57421771435671756
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(57420895262343168, 6, 22)] (by decide +kernel) (by decide +kernel) low_d26_2

def dom_d18_2 : Nat := 225176545447116
def roots_d18_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d18_2 : Lower dom_d18_2 roots_d18_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(224300372118528, 6, 14)] (by decide +kernel) (by decide +kernel) low_d26_2

def dom_d34_2 : Nat := 3435973836
def roots_d34_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d34_2 : Lower dom_d34_2 roots_d34_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2290649224, 6, 7)] (by decide +kernel) (by decide +kernel) low_d35_2

def dom_d2_2 : Nat := 14757395258967641292
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd2_2_pairsG : List (Nat × Nat) := [(3, 7), (3, 35), (6, 7), (6, 14), (6, 22), (6, 38), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (34, 35), (34, 38), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58)]
def Sd2_2_r1sG : List Nat := [3, 3, 6, 6, 6, 6, 10, 10, 11, 11, 11, 18, 18, 19, 19, 19, 34, 34, 42, 42, 42, 50, 50, 50]
def Sd2_2_r2sG : List Nat := [7, 35, 7, 14, 22, 38, 14, 26, 15, 27, 43, 22, 26, 23, 27, 51, 35, 38, 43, 46, 58, 51, 54, 58]
def Sd2_2_mpG : Nat := 2 ^ 24 - 1
def Sd2_2_pool6G : List Nat := []
def Sd2_2_xsM : List Nat := roots_d2_2.map (· &&& dom_d2_2)
def Sd2_2_goalM : Nat := goalT &&& dom_d2_2
def Sd2_2_NN : Nat → Nat
  | 3 => 8
  | 4 => 30
  | 5 => 64
  | 6 => 17
  | 7 => 1
  | _ => 0
def Sd2_2_dictT : Nat → List Nat
  | 0 => [14468034567611140232, 14699973487531969536, 14757170082422194176, 14757395258765525184, 9838263505978427528, 14754017507706719232, 14757382013288497344, 14757395255531667456, 14468034567615318152, 14468034567615334600, 14757395258761330816, 14754017507706719424, 14757382013288497152, 14757381738410590336, 14757395258765508736, 14754017232828812416, 13889313184910721216, 14754017507702525056, 14699973539071577100, 13871298511519137920, 13889313183832768640, 14757170133961801740, 13889312360277000192, 9838263506045799564, 13889313184898138112, 13889313184910671872, 14757382013288480896, 14757395255599039492, 14757395257822316680, 14757394382794312704, 14468034292737427592, 13889242541288620160, 14757395258765524992, 14753792382700879872, 14738254668489084040, 14757395258954271744, 14757395258967641088, 52428, 225176545447116, 868082074056920076, 14757394966909865096, 14757395258967588864, 14757395258967623816, 3377751260921868, 14756269341880667336, 3435973836, 57421771435671756, 14757320200119158920, 4919131752989213764, 14757395255733783564, 9838263505843683456, 14757395258967638208, 202116108, 14468034564246732800, 876173328588, 14757183328101338124, 19140590478557252, 289360691352306692, 14757395258966854848, 13369548, 14757395258900269256, 13245679143948, 14703351238792891404, 14757395207428033728]
  | 1 => [75058848482372, 10127624197330734220, 14757390843741259976, 14757395258963184776, 1145324612, 14699960293392433152]
  | _ => []
def Sd2_2_wireAt (i : Nat) : Nat := (Sd2_2_dictT (i / 64)).getD (i % 64) 0
def Sd2_2_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 6, 7], [8, 1, 2, 3], [9, 1, 2, 10], [4, 11, 12, 7], [4, 11, 13, 7], [9, 1, 2, 14], [4, 15, 6, 7]]
  | 4, 0 => [[4, 16, 17, 2, 7], [4, 16, 18, 2, 7], [4, 19, 11, 2, 7], [4, 16, 5, 2, 7], [4, 20, 1, 2, 3], [4, 16, 1, 21, 7], [4, 22, 1, 6, 7], [4, 16, 1, 2, 10], [23, 16, 1, 2, 7], [4, 24, 1, 2, 3], [4, 25, 1, 2, 3], [4, 16, 1, 26, 7], [4, 24, 11, 2, 7], [4, 16, 1, 2, 14], [4, 16, 15, 2, 7], [16, 0, 1, 2, 7], [19, 9, 1, 2, 7], [4, 16, 1, 2, 27], [16, 8, 1, 2, 7], [20, 9, 1, 2, 7], [4, 16, 1, 12, 7], [4, 16, 1, 13, 7], [4, 25, 1, 6, 7], [9, 1, 2, 28, 3], [4, 11, 6, 29, 7], [4, 22, 11, 2, 7], [16, 30, 1, 2, 7], [4, 31, 1, 6, 7], [4, 16, 1, 2, 32], [31, 9, 1, 2, 7]]
  | 5, 0 => [[4, 16, 1, 33, 11, 7], [4, 16, 34, 2, 7, 35], [4, 16, 1, 2, 7, 36], [37, 4, 16, 1, 2, 7], [38, 39, 4, 1, 7], [4, 16, 1, 2, 3, 35], [4, 16, 11, 2, 7, 35], [4, 16, 1, 2, 40, 7], [4, 16, 1, 2, 3, 41], [4, 1, 11, 2, 6, 7], [4, 16, 1, 2, 7, 42], [16, 9, 1, 2, 7, 28], [4, 16, 1, 6, 29, 7], [43, 4, 16, 1, 2, 7], [4, 16, 1, 44, 2, 7], [4, 22, 16, 1, 2, 7], [45, 46, 4, 16, 2], [4, 9, 1, 2, 7, 3], [4, 16, 1, 2, 35, 41], [4, 16, 1, 47, 7, 41], [16, 9, 1, 34, 2, 7], [45, 48, 16, 1, 2], [4, 16, 1, 2, 7, 49], [46, 48, 16, 2, 7], [50, 16, 1, 2, 7, 3], [4, 16, 1, 2, 7, 51], [52, 4, 16, 1, 2, 7], [4, 16, 53, 9, 1, 2], [4, 16, 1, 6, 7, 41], [4, 19, 16, 1, 2, 7], [45, 39, 4, 1, 2], [54, 4, 16, 1, 2, 7], [4, 16, 1, 2, 55, 7], [4, 20, 16, 1, 2, 7], [46, 39, 4, 2, 7], [39, 48, 1, 2, 7], [56, 4, 16, 1, 2, 7], [39, 4, 16, 1, 2, 7], [57, 4, 16, 1, 2, 7], [45, 38, 4, 16, 1], [4, 16, 1, 2, 7, 58], [4, 24, 16, 1, 2, 7], [59, 4, 16, 1, 2, 7], [38, 46, 4, 16, 7], [4, 16, 1, 2, 7, 60], [4, 25, 16, 1, 2, 7], [61, 4, 16, 1, 2, 7], [4, 16, 1, 47, 6, 7], [4, 16, 1, 2, 28, 3], [4, 16, 1, 62, 2, 7], [4, 16, 1, 2, 63, 7], [16, 9, 1, 2, 47, 7], [16, 1, 34, 2, 47, 7], [64, 4, 16, 1, 2, 7], [38, 48, 16, 1, 7], [39, 4, 1, 2, 7], [4, 65, 16, 1, 2, 7], [4, 16, 11, 2, 29, 7], [4, 16, 1, 2, 66, 7], [4, 16, 1, 2, 7, 67], [68, 4, 16, 1, 2, 7], [4, 16, 34, 11, 2, 7], [4, 31, 16, 1, 2, 7], [4, 16, 69, 2, 6, 7]]
  | 6, 0 => [[4, 16, 1, 2, 47, 7], [38, 4, 16, 1, 7], [4, 16, 1, 2, 6, 7], [4, 16, 1, 2, 7, 28], [4, 16, 1, 2, 29, 7], [4, 16, 1, 2, 7, 3], [4, 16, 9, 1, 2, 7], [4, 16, 1, 34, 2, 7], [45, 4, 16, 1, 2], [46, 4, 16, 2, 7], [4, 16, 1, 11, 2, 7], [48, 16, 1, 2, 7], [4, 16, 1, 2, 7, 35], [4, 16, 1, 2, 7, 41], [39, 4, 16, 1, 2, 7], [4, 16, 1, 2, 7], [39, 4, 1, 2, 7]]
  | 7, 0 => [[4, 16, 1, 2, 7]]
  | _, _ => []
def Sd2_2_SS (s j : Nat) : List Nat := ((Sd2_2_stT s (j / 64)).getD (j % 64) []).map Sd2_2_wireAt
def Sd2_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w))
theorem Sd2_2_SD_eq (s j : Nat) :
    Sd2_2_SD s j = (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w)) := rfl
def Sd2_2_htT : Nat → Nat → List Nat
  | 3, 0 => [151343192, 394160526, 407452320, 817616483, 1234453047, 1347438060, 1567043258, 1717801492]
  | 4, 0 => [174645719, 298094830, 556628916, 638142957, 658486899, 716041851, 839753011, 938112548, 1339564826, 1449368647, 1526143242, 1569353431, 1607203176, 1687539323, 1961783923, 2014613491, 2141568621, 2230202303, 2270722619, 2401261133, 2939888817, 3052873830, 3145431110, 3442328700, 3628971231, 3673266968, 3837498890, 3961031522, 4008531665, 4084517888]
  | 5, 0 => [11373127, 31815811, 213267584, 224977478, 242203039, 359421796, 517256325, 521698141, 554342249, 580195944, 925623065, 1010631703, 1039439705, 1058517800, 1071952908, 1083735442, 1248439870, 1274499289, 1375463194, 1402938595, 1486652041, 1525824201, 1677550381, 1713438208, 1713900366, 1859736611, 1948979549, 2138697529, 2173630117, 2262064686, 2418627087, 2475998861, 2481069002, 2521757198, 2606241094, 2883625425, 3041269428, 3056599962, 3062937833, 3179369111, 3203540206, 3312638946, 3356578811, 3366983118, 3371795397, 3389413541, 3420386958, 3490165829, 3562824765, 3567646794, 3611528938, 3613652195, 3625607000, 3635874175, 3644367449, 3671106413, 3755493870, 3872953662, 3928136022, 4022481660, 4089248329, 4196679632, 4205013953, 4209965568]
  | 6, 0 => [53687415, 136881141, 824378937, 1745634219, 1897928587, 2016077601, 2209699752, 2221654557, 2313305189, 2500919196, 2707095071, 2778303527, 2837198546, 3032118999, 3056599962, 3565784515, 3671106413]
  | 7, 0 => [3565784515]
  | _, _ => []
def Sd2_2_htAt (s i : Nat) : Nat := (Sd2_2_htT s (i / 64)).getD (i % 64) 0
def Sd2_2_idxH (s h : Nat) : Nat := bsr (Sd2_2_htAt s) h 20 0 (Sd2_2_NN s)
def Sd2_2_idx (s : Nat) (zs : List Nat) : Nat := Sd2_2_idxH s (hk 0 zs)
def Sd2_2_CN : Nat → Nat
  | 3 => 10
  | 4 => 73
  | 5 => 99
  | 6 => 14
  | _ => 0
def Sd2_2_chT : Nat → Nat → List Nat
  | 3, 0 => [661754225, 1361834241, 1397164966, 2474716470, 2645749245, 2870886782, 3414257509, 3866273224, 3917198357, 4265594494]
  | 4, 0 => [12680774, 205536044, 314841923, 365482222, 436756158, 515387148, 567998334, 579800401, 603767439, 620639867, 626891005, 645911237, 659746770, 659755771, 787479967, 789677235, 908743572, 923030965, 966097381, 969833613, 1027223446, 1090520016, 1273485221, 1276741698, 1332090773, 1482330306, 1485501360, 1606951475, 1641147397, 1649753787, 1654489895, 1772547622, 1801871928, 1837665154, 1894088639, 2035921162, 2262824580, 2295714243, 2359647132, 2412220857, 2423755427, 2457526271, 2522028968, 2559581829, 2585966904, 2728056874, 2771734581, 2780889255, 2788892110, 2871464618, 2918553317, 2964517442, 2975191121, 3038130740, 3041562022, 3145452460, 3238576470, 3258507330, 3292894938, 3380519475, 3442395880, 3453883017, 3565784515, 3621864128]
  | 4, 1 => [3767472093, 3898553748, 3938048463, 3957724015, 4005655030, 4015920318, 4099179658, 4141022117, 4287482226]
  | 5, 0 => [53687415, 127884832, 136881141, 146907986, 152157772, 193033769, 228174713, 233656149, 535146167, 544916037, 548652269, 561962254, 617390066, 670222447, 689090279, 723405197, 729980993, 730703588, 798363065, 807886509, 812310519, 824378937, 853850634, 862872548, 870062571, 952527441, 1068121261, 1074977822, 1151884932, 1163375176, 1196710434, 1344487444, 1416483810, 1464983509, 1477378999, 1521410776, 1550998160, 1570060411, 1634989162, 1721361430, 1745634219, 1781338176, 1849689574, 1897928587, 1996398944, 2016077601, 2030355309, 2061517756, 2079954768, 2157221280, 2159758107, 2179676630, 2209699752, 2221654557, 2274045871, 2313305189, 2479487138, 2500919196, 2548931741, 2642525033, 2656403850, 2657851944, 2662995959, 2707095071]
  | 5, 1 => [2778303527, 2780645779, 2780665301, 2837198546, 2837325986, 2947196767, 2974012854, 2980565722, 3010995337, 3026748288, 3032118999, 3130589356, 3171735509, 3241375025, 3263607280, 3270922737, 3282113171, 3465624428, 3494782292, 3554664740, 3563935532, 3565784515, 3595072173, 3632077584, 3677998314, 3763819819, 3781411518, 3786241960, 3820793035, 3886466726, 3889429599, 3954818124, 3962171973, 4117656627, 4235847303]
  | 6, 0 => [730703588, 1163375176, 1196710434, 1464983509, 1521410776, 1570060411, 1721361430, 1781338176, 1849689574, 2157221280, 2274045871, 2548931741, 3241375025, 3962171973]
  | _, _ => []
def Sd2_2_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0), (0, 0), (2, 0), (1078477313, 0), (877150721, 0), (340525568, 0), (1, 0), (1, 0), (3, 0), (608961024, 0)]
  | 4, 0 => [(823553, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (295170, 0), (3, 0), (790787, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (3, 0), (2, 0), (3, 0), (786688, 0), (2, 0), (3, 0), (528641, 0), (540929, 0), (786688, 0), (1, 0), (0, 0), (0, 0), (3, 0), (807168, 0), (2, 0), (0, 0), (0, 0), (0, 0), (823552, 0), (2, 0), (0, 0), (2, 0), (528641, 0), (3, 0), (528642, 0), (1, 0), (807168, 0), (2, 0), (0, 0), (3, 0), (0, 0), (807168, 0), (528643, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (823554, 0), (2, 0), (1, 0), (823553, 0), (1, 0), (3, 0), (262403, 0), (2, 0), (1, 0), (528641, 0), (0, 0), (823552, 0)]
  | 4, 1 => [(3, 0), (2, 0), (0, 0), (3, 0), (823553, 0), (540929, 0), (823552, 0), (0, 0), (1, 0)]
  | 5, 0 => [(0, 0), (3, 0), (2, 0), (0, 0), (528641, 0), (1, 0), (3, 0), (1, 0), (1, 0), (2, 0), (3, 0), (0, 0), (807168, 0), (0, 0), (3, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (823552, 0), (2, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0), (2, 0), (3, 0), (1, 0), (0, 0), (2, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (2, 0), (2, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 0), (0, 0), (1, 0), (2, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (0, 0), (1, 0), (0, 0), (3, 0), (1, 0)]
  | 5, 1 => [(0, 0), (0, 0), (3, 0), (1, 0), (3, 0), (1, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (823553, 0), (1, 0), (3, 0), (0, 0), (1, 0), (2, 0), (2, 0), (3, 0), (1, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (3, 0), (2, 0), (1, 0), (0, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)]
  | 6, 0 => [(2, 0), (3, 0), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0), (2, 0), (3, 0), (1, 0)]
  | _, _ => []
def Sd2_2_chAt (s i : Nat) : Nat := (Sd2_2_chT s (i / 64)).getD (i % 64) 0
def Sd2_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd2_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_2_cidxH (s h : Nat) : Nat := bsr (Sd2_2_chAt s) h 20 0 (Sd2_2_CN s)
def Sd2_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 5 s ws hint
  | 1 => checkCutEntry dom_d10_2 roots_d10_2 5 s ws hint
  | 2 => checkCutEntry dom_d18_2 roots_d18_2 5 s ws hint
  | 3 => checkCutEntry dom_d34_2 roots_d34_2 5 s ws hint
  | _ => false
def Sd2_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd2_2_cidxH s h
  decide (i < Sd2_2_CN s) && (Sd2_2_chAt s i == h) && Sd2_2_checkCutByIdx s ws (Sd2_2_cvAt s i)
def Sd2_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_2_cutHitH s (hk 0 ws) ws
theorem Sd2_2_cutHitH_sound {u ys} (h : Sd2_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := by
  unfold Sd2_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd2_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_2 _ hc
  · contradiction
theorem Sd2_2_cutHit_sound {u ys} (h : Sd2_2_cutHit u ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := Sd2_2_cutHitH_sound h
def Sd2_2_ori (zs : List Nat) : List Nat := zs
theorem Sd2_2_ori_ok {u ys} (h : RunD dom_d2_2 Sd2_2_goalM u ys) : RunD dom_d2_2 Sd2_2_goalM u (Sd2_2_ori ys) := h
def Sd2_2_Z (s : Nat) := bar dom_d2_2 Sd2_2_goalM Sd2_2_pairsG Sd2_2_r1sG Sd2_2_r2sG Sd2_2_mpG Sd2_2_SD Sd2_2_SS Sd2_2_NN Sd2_2_htAt Sd2_2_idxH Sd2_2_ori 0 Sd2_2_pool6G Sd2_2_cutHitH s
theorem Sd2_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 0 i = true := by omega
theorem Sd2_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 1 i = true := by omega
theorem Sd2_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z3 : ∀ i, 0 ≤ i → i < 8 → Sd2_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd2_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z4_1 : ∀ i, 16 ≤ i → i < 16 + 14 → Sd2_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 4) 14 16 = true)
theorem Sd2_2_z4 : ∀ i, 0 ≤ i → i < 30 → Sd2_2_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd2_2_z4_0 i (by omega) (by omega) else Sd2_2_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd2_2_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z5_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd2_2_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z5_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd2_2_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z5_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd2_2_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 5) 16 48 = true)
theorem Sd2_2_z5 : ∀ i, 0 ≤ i → i < 64 → Sd2_2_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd2_2_z5_0 i (by omega) (by omega) else if h1 : i < 32 then Sd2_2_z5_1 i (by omega) (by omega) else if h2 : i < 48 then Sd2_2_z5_2 i (by omega) (by omega) else Sd2_2_z5_3 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z6_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd2_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z6_1 : ∀ i, 16 ≤ i → i < 16 + 1 → Sd2_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 6) 1 16 = true)
theorem Sd2_2_z6 : ∀ i, 0 ≤ i → i < 17 → Sd2_2_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd2_2_z6_0 i (by omega) (by omega) else Sd2_2_z6_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z7 : ∀ i, 0 ≤ i → i < 1 → Sd2_2_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 7) 1 0 = true)
theorem Sd2_2_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd2_2_NN s, Sd2_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z7 i (Nat.zero_le i) hi
def Sd2_2_RootG (s : Nat) : Bool :=
  scr dom_d2_2 Sd2_2_goalM s Sd2_2_pool6G Sd2_2_xsM || Sd2_2_cutHit s (Sd2_2_ori Sd2_2_xsM) || found Sd2_2_SS Sd2_2_NN Sd2_2_idx s (Sd2_2_ori Sd2_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_rootChecked : span Sd2_2_RootG 4 4 = true := by decide +kernel
theorem Sd2_2_proper_failG : ∀ zs ∈ Sd2_2_xsM.sublists, zs ≠ Sd2_2_xsM → unorientedCov Sd2_2_pairsG zs = false := by decide +kernel
theorem Sd2_2_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d2_2 Sd2_2_goalM s Sd2_2_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_2_rootChecked s hmin (by omega)
  unfold Sd2_2_RootG at hr
  rw [scr_no Sd2_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_2_cutHit_sound hcut (Sd2_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_2_SD_eq (by decide +kernel) Sd2_2_ori_ok Sd2_2_cutHitH_sound Sd2_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_2_ori_ok h))
theorem Sd2_2_noCircuit : Lower dom_d2_2 roots_d2_2 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d2_2 goalT := by
    have h0 : isConstB dom_d2_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd2_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd2_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd2_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd2_2_xsM
  · subst heq; exact Sd2_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd2_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd2_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 := Sd2_2_noCircuit

def dom_d28_4 : Nat := 1030792151280
def roots_d28_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def Sd28_4_pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (6, 7), (6, 38), (36, 37), (36, 38)]
def Sd28_4_r1sG : List Nat := [5, 5, 6, 6, 36, 36]
def Sd28_4_r2sG : List Nat := [7, 37, 7, 38, 37, 38]
def Sd28_4_mpG : Nat := 2 ^ 6 - 1
def Sd28_4_pool6G : List Nat := []
def Sd28_4_xsM : List Nat := roots_d28_4.map (· &&& dom_d28_4)
def Sd28_4_goalM : Nat := goalT &&& dom_d28_4
def Sd28_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd28_4_dictT : Nat → List Nat
  | 0 => [687194767520, 824633721024, 1030792151040]
  | _ => []
def Sd28_4_wireAt (i : Nat) : Nat := (Sd28_4_dictT (i / 64)).getD (i % 64) 0
def Sd28_4_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd28_4_SS (s j : Nat) : List Nat := ((Sd28_4_stT s (j / 64)).getD (j % 64) []).map Sd28_4_wireAt
def Sd28_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd28_4_SS s j).map (fun w => (w, projBit Sd28_4_r1sG w, projBit Sd28_4_r2sG w))
theorem Sd28_4_SD_eq (s j : Nat) :
    Sd28_4_SD s j = (Sd28_4_SS s j).map (fun w => (w, projBit Sd28_4_r1sG w, projBit Sd28_4_r2sG w)) := rfl
def Sd28_4_htT : Nat → Nat → List Nat
  | 2, 0 => [2848132349]
  | 3, 0 => [2848132349]
  | _, _ => []
def Sd28_4_htAt (s i : Nat) : Nat := (Sd28_4_htT s (i / 64)).getD (i % 64) 0
def Sd28_4_idxH (s h : Nat) : Nat := bsr (Sd28_4_htAt s) h 20 0 (Sd28_4_NN s)
def Sd28_4_idx (s : Nat) (zs : List Nat) : Nat := Sd28_4_idxH s (hk 0 zs)
def Sd28_4_CN : Nat → Nat
  | _ => 0
def Sd28_4_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd28_4_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd28_4_chAt (s i : Nat) : Nat := (Sd28_4_chT s (i / 64)).getD (i % 64) 0
def Sd28_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd28_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd28_4_cidxH (s h : Nat) : Nat := bsr (Sd28_4_chAt s) h 20 0 (Sd28_4_CN s)
def Sd28_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd28_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd28_4_cidxH s h
  decide (i < Sd28_4_CN s) && (Sd28_4_chAt s i == h) && Sd28_4_checkCutByIdx s ws (Sd28_4_cvAt s i)
def Sd28_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd28_4_cutHitH s (hk 0 ws) ws
theorem Sd28_4_cutHitH_sound {u ys} (h : Sd28_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d28_4 Sd28_4_goalM u ys := by
  unfold Sd28_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd28_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd28_4_cutHit_sound {u ys} (h : Sd28_4_cutHit u ys = true) : ¬ RunD dom_d28_4 Sd28_4_goalM u ys := Sd28_4_cutHitH_sound h
def Sd28_4_ori (zs : List Nat) : List Nat := zs
theorem Sd28_4_ori_ok {u ys} (h : RunD dom_d28_4 Sd28_4_goalM u ys) : RunD dom_d28_4 Sd28_4_goalM u (Sd28_4_ori ys) := h
def Sd28_4_Z (s : Nat) := bar dom_d28_4 Sd28_4_goalM Sd28_4_pairsG Sd28_4_r1sG Sd28_4_r2sG Sd28_4_mpG Sd28_4_SD Sd28_4_SS Sd28_4_NN Sd28_4_htAt Sd28_4_idxH Sd28_4_ori 0 Sd28_4_pool6G Sd28_4_cutHitH s
theorem Sd28_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd28_4_Z 0 i = true := by omega
theorem Sd28_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd28_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd28_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd28_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd28_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd28_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd28_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd28_4_Z 3) 1 0 = true)
theorem Sd28_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd28_4_NN s, Sd28_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd28_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd28_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd28_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd28_4_z3 i (Nat.zero_le i) hi
def Sd28_4_RootG (s : Nat) : Bool :=
  scr dom_d28_4 Sd28_4_goalM s Sd28_4_pool6G Sd28_4_xsM || Sd28_4_cutHit s (Sd28_4_ori Sd28_4_xsM) || found Sd28_4_SS Sd28_4_NN Sd28_4_idx s (Sd28_4_ori Sd28_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd28_4_rootChecked : span Sd28_4_RootG 2 2 = true := by decide +kernel
theorem Sd28_4_proper_failG : ∀ zs ∈ Sd28_4_xsM.sublists, zs ≠ Sd28_4_xsM → unorientedCov Sd28_4_pairsG zs = false := by decide +kernel
theorem Sd28_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d28_4 Sd28_4_goalM s Sd28_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd28_4_rootChecked s hmin (by omega)
  unfold Sd28_4_RootG at hr
  rw [scr_no Sd28_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd28_4_cutHit_sound hcut (Sd28_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd28_4_SD_eq (by decide +kernel) Sd28_4_ori_ok Sd28_4_cutHitH_sound Sd28_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd28_4_ori_ok h))
theorem Sd28_4_noCircuit : Lower dom_d28_4 roots_d28_4 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d28_4 goalT := by
    have h0 : isConstB dom_d28_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd28_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd28_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd28_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd28_4_xsM
  · subst heq; exact Sd28_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd28_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd28_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d28_4 : Lower dom_d28_4 roots_d28_4 goalT 4 := Sd28_4_noCircuit

def dom_d20_4 : Nat := 264913582878960
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(263882790727680, 5, 13)] (by decide +kernel) (by decide +kernel) low_d28_4

def dom_d24_0 : Nat := 1095216660735
def roots_d24_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

theorem low_d24_0 : Lower dom_d24_0 roots_d24_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(876173328588, 5, 7)] (by decide +kernel) (by decide +kernel) low_d26_2

def dom_d52_4 : Nat := 61680
def roots_d52_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def Sd52_4_pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 14), (12, 13), (12, 14)]
def Sd52_4_r1sG : List Nat := [5, 5, 6, 6, 12, 12]
def Sd52_4_r2sG : List Nat := [7, 13, 7, 14, 13, 14]
def Sd52_4_mpG : Nat := 2 ^ 6 - 1
def Sd52_4_pool6G : List Nat := []
def Sd52_4_xsM : List Nat := roots_d52_4.map (· &&& dom_d52_4)
def Sd52_4_goalM : Nat := goalT &&& dom_d52_4
def Sd52_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd52_4_dictT : Nat → List Nat
  | 0 => [41120, 49344, 61440]
  | _ => []
def Sd52_4_wireAt (i : Nat) : Nat := (Sd52_4_dictT (i / 64)).getD (i % 64) 0
def Sd52_4_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd52_4_SS (s j : Nat) : List Nat := ((Sd52_4_stT s (j / 64)).getD (j % 64) []).map Sd52_4_wireAt
def Sd52_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd52_4_SS s j).map (fun w => (w, projBit Sd52_4_r1sG w, projBit Sd52_4_r2sG w))
theorem Sd52_4_SD_eq (s j : Nat) :
    Sd52_4_SD s j = (Sd52_4_SS s j).map (fun w => (w, projBit Sd52_4_r1sG w, projBit Sd52_4_r2sG w)) := rfl
def Sd52_4_htT : Nat → Nat → List Nat
  | 2, 0 => [2810729024]
  | 3, 0 => [2810729024]
  | _, _ => []
def Sd52_4_htAt (s i : Nat) : Nat := (Sd52_4_htT s (i / 64)).getD (i % 64) 0
def Sd52_4_idxH (s h : Nat) : Nat := bsr (Sd52_4_htAt s) h 20 0 (Sd52_4_NN s)
def Sd52_4_idx (s : Nat) (zs : List Nat) : Nat := Sd52_4_idxH s (hk 0 zs)
def Sd52_4_CN : Nat → Nat
  | _ => 0
def Sd52_4_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd52_4_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd52_4_chAt (s i : Nat) : Nat := (Sd52_4_chT s (i / 64)).getD (i % 64) 0
def Sd52_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd52_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd52_4_cidxH (s h : Nat) : Nat := bsr (Sd52_4_chAt s) h 20 0 (Sd52_4_CN s)
def Sd52_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd52_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd52_4_cidxH s h
  decide (i < Sd52_4_CN s) && (Sd52_4_chAt s i == h) && Sd52_4_checkCutByIdx s ws (Sd52_4_cvAt s i)
def Sd52_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd52_4_cutHitH s (hk 0 ws) ws
theorem Sd52_4_cutHitH_sound {u ys} (h : Sd52_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d52_4 Sd52_4_goalM u ys := by
  unfold Sd52_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd52_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd52_4_cutHit_sound {u ys} (h : Sd52_4_cutHit u ys = true) : ¬ RunD dom_d52_4 Sd52_4_goalM u ys := Sd52_4_cutHitH_sound h
def Sd52_4_ori (zs : List Nat) : List Nat := zs
theorem Sd52_4_ori_ok {u ys} (h : RunD dom_d52_4 Sd52_4_goalM u ys) : RunD dom_d52_4 Sd52_4_goalM u (Sd52_4_ori ys) := h
def Sd52_4_Z (s : Nat) := bar dom_d52_4 Sd52_4_goalM Sd52_4_pairsG Sd52_4_r1sG Sd52_4_r2sG Sd52_4_mpG Sd52_4_SD Sd52_4_SS Sd52_4_NN Sd52_4_htAt Sd52_4_idxH Sd52_4_ori 0 Sd52_4_pool6G Sd52_4_cutHitH s
theorem Sd52_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd52_4_Z 0 i = true := by omega
theorem Sd52_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd52_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd52_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd52_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd52_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd52_4_Z 3) 1 0 = true)
theorem Sd52_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd52_4_NN s, Sd52_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd52_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_4_z3 i (Nat.zero_le i) hi
def Sd52_4_RootG (s : Nat) : Bool :=
  scr dom_d52_4 Sd52_4_goalM s Sd52_4_pool6G Sd52_4_xsM || Sd52_4_cutHit s (Sd52_4_ori Sd52_4_xsM) || found Sd52_4_SS Sd52_4_NN Sd52_4_idx s (Sd52_4_ori Sd52_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_4_rootChecked : span Sd52_4_RootG 2 2 = true := by decide +kernel
theorem Sd52_4_proper_failG : ∀ zs ∈ Sd52_4_xsM.sublists, zs ≠ Sd52_4_xsM → unorientedCov Sd52_4_pairsG zs = false := by decide +kernel
theorem Sd52_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d52_4 Sd52_4_goalM s Sd52_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd52_4_rootChecked s hmin (by omega)
  unfold Sd52_4_RootG at hr
  rw [scr_no Sd52_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd52_4_cutHit_sound hcut (Sd52_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd52_4_SD_eq (by decide +kernel) Sd52_4_ori_ok Sd52_4_cutHitH_sound Sd52_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd52_4_ori_ok h))
theorem Sd52_4_noCircuit : Lower dom_d52_4 roots_d52_4 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d52_4 goalT := by
    have h0 : isConstB dom_d52_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd52_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd52_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd52_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd52_4_xsM
  · subst heq; exact Sd52_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd52_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd52_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d52_4 : Lower dom_d52_4 roots_d52_4 goalT 4 := Sd52_4_noCircuit

def dom_d48_0 : Nat := 65535
def roots_d48_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

theorem low_d48_0 : Lower dom_d48_0 roots_d48_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(61680, 3, 7)] (by decide +kernel) (by decide +kernel) low_d52_4

def dom_d16_0 : Nat := 281470681808895
def roots_d16_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd16_0_pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 35), (5, 7), (5, 13), (5, 37), (6, 7), (6, 14), (6, 38), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (12, 13), (12, 14), (32, 33), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def Sd16_0_r1sG : List Nat := [1, 3, 3, 5, 5, 5, 6, 6, 6, 9, 9, 10, 11, 11, 12, 12, 32, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def Sd16_0_r2sG : List Nat := [33, 7, 35, 7, 13, 37, 7, 14, 38, 13, 41, 14, 15, 43, 13, 14, 33, 35, 38, 37, 38, 41, 43, 46, 45, 46]
def Sd16_0_mpG : Nat := 2 ^ 26 - 1
def Sd16_0_pool6G : List Nat := []
def Sd16_0_xsM : List Nat := roots_d16_0.map (· &&& dom_d16_0)
def Sd16_0_goalM : Nat := goalT &&& dom_d16_0
def Sd16_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd16_0_dictT : Nat → List Nat
  | 0 => [93823560602965, 225176545447116, 264913582878960, 280375465148160, 281470681743360, 187647121205930]
  | _ => []
def Sd16_0_wireAt (i : Nat) : Nat := (Sd16_0_dictT (i / 64)).getD (i % 64) 0
def Sd16_0_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4], [0, 5, 1, 2, 3, 4]]
  | 6, 0 => [[5, 1, 2, 3, 4]]
  | _, _ => []
def Sd16_0_SS (s j : Nat) : List Nat := ((Sd16_0_stT s (j / 64)).getD (j % 64) []).map Sd16_0_wireAt
def Sd16_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w))
theorem Sd16_0_SD_eq (s j : Nat) :
    Sd16_0_SD s j = (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w)) := rfl
def Sd16_0_htT : Nat → Nat → List Nat
  | 5, 0 => [93316197, 3503380406]
  | 6, 0 => [995585657]
  | _, _ => []
def Sd16_0_htAt (s i : Nat) : Nat := (Sd16_0_htT s (i / 64)).getD (i % 64) 0
def Sd16_0_idxH (s h : Nat) : Nat := bsr (Sd16_0_htAt s) h 20 0 (Sd16_0_NN s)
def Sd16_0_idx (s : Nat) (zs : List Nat) : Nat := Sd16_0_idxH s (hk 0 zs)
def Sd16_0_CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def Sd16_0_chT : Nat → Nat → List Nat
  | 4, 0 => [995585657]
  | 5, 0 => [90271005, 92817356, 200292718, 350121220, 351902236, 528904886, 682991042, 744939073, 995585657, 1002921013, 1007210531, 1013817507, 1061334156, 1468721701, 1730255984, 1808412400, 2078186930, 2134398626, 2169631934, 2553705025, 2732275108, 2814266998, 3165293140, 3411473670, 3468812757, 3548046709, 3648368004, 3677371551, 3724370655, 3795143441, 3913768525, 3961105564]
  | _, _ => []
def Sd16_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 0)]
  | 5, 0 => [(1, 0), (1, 0), (1, 0), (0, 0), (3, 0), (3, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (3, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (1, 0), (0, 0), (3, 0), (1, 0), (2, 0), (2, 0), (2, 0), (0, 0)]
  | _, _ => []
def Sd16_0_chAt (s i : Nat) : Nat := (Sd16_0_chT s (i / 64)).getD (i % 64) 0
def Sd16_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd16_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_0_cidxH (s h : Nat) : Nat := bsr (Sd16_0_chAt s) h 20 0 (Sd16_0_CN s)
def Sd16_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d18_2 roots_d18_2 5 s ws hint
  | 1 => checkCutEntry dom_d20_4 roots_d20_4 5 s ws hint
  | 2 => checkCutEntry dom_d24_0 roots_d24_0 5 s ws hint
  | 3 => checkCutEntry dom_d48_0 roots_d48_0 5 s ws hint
  | _ => false
def Sd16_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd16_0_cidxH s h
  decide (i < Sd16_0_CN s) && (Sd16_0_chAt s i == h) && Sd16_0_checkCutByIdx s ws (Sd16_0_cvAt s i)
def Sd16_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd16_0_cutHitH s (hk 0 ws) ws
theorem Sd16_0_cutHitH_sound {u ys} (h : Sd16_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d16_0 Sd16_0_goalM u ys := by
  unfold Sd16_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd16_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_0 _ hc
  · contradiction
theorem Sd16_0_cutHit_sound {u ys} (h : Sd16_0_cutHit u ys = true) : ¬ RunD dom_d16_0 Sd16_0_goalM u ys := Sd16_0_cutHitH_sound h
def Sd16_0_ori (zs : List Nat) : List Nat := zs
theorem Sd16_0_ori_ok {u ys} (h : RunD dom_d16_0 Sd16_0_goalM u ys) : RunD dom_d16_0 Sd16_0_goalM u (Sd16_0_ori ys) := h
def Sd16_0_Z (s : Nat) := bar dom_d16_0 Sd16_0_goalM Sd16_0_pairsG Sd16_0_r1sG Sd16_0_r2sG Sd16_0_mpG Sd16_0_SD Sd16_0_SS Sd16_0_NN Sd16_0_htAt Sd16_0_idxH Sd16_0_ori 0 Sd16_0_pool6G Sd16_0_cutHitH s
theorem Sd16_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 0 i = true := by omega
theorem Sd16_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 1 i = true := by omega
theorem Sd16_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 2 i = true := by omega
theorem Sd16_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 3 i = true := by omega
theorem Sd16_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd16_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd16_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 6) 1 0 = true)
theorem Sd16_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd16_0_NN s, Sd16_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z6 i (Nat.zero_le i) hi
def Sd16_0_RootG (s : Nat) : Bool :=
  scr dom_d16_0 Sd16_0_goalM s Sd16_0_pool6G Sd16_0_xsM || Sd16_0_cutHit s (Sd16_0_ori Sd16_0_xsM) || found Sd16_0_SS Sd16_0_NN Sd16_0_idx s (Sd16_0_ori Sd16_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_rootChecked : span Sd16_0_RootG 3 4 = true := by decide +kernel
theorem Sd16_0_proper_failG : ∀ zs ∈ Sd16_0_xsM.sublists, zs ≠ Sd16_0_xsM → unorientedCov Sd16_0_pairsG zs = false := by decide +kernel
theorem Sd16_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d16_0 Sd16_0_goalM s Sd16_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_0_rootChecked s hmin (by omega)
  unfold Sd16_0_RootG at hr
  rw [scr_no Sd16_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_0_cutHit_sound hcut (Sd16_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_0_SD_eq (by decide +kernel) Sd16_0_ori_ok Sd16_0_cutHitH_sound Sd16_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_0_ori_ok h))
theorem Sd16_0_noCircuit : Lower dom_d16_0 roots_d16_0 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d16_0 goalT := by
    have h0 : isConstB dom_d16_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd16_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd16_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd16_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd16_0_xsM
  · subst heq; exact Sd16_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd16_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd16_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d16_0 : Lower dom_d16_0 roots_d16_0 goalT 7 := Sd16_0_noCircuit

def dom_d33_0 : Nat := 1431655765
def roots_d33_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d33_0 : Lower dom_d33_0 roots_d33_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1145324612, 12, 14)] (by decide +kernel) (by decide +kernel) low_d35_2

def dom_d36_4 : Nat := 4042322160
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4042260480, 6, 22)] (by decide +kernel) (by decide +kernel) low_d52_4

def dom_d33_1 : Nat := 2863311530
def roots_d33_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd33_1_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 13), (9, 13), (9, 25), (11, 15), (11, 27), (17, 25), (19, 23), (19, 27), (21, 23), (21, 29)]
def Sd33_1_r1sG : List Nat := [3, 5, 5, 9, 9, 11, 11, 17, 19, 19, 21, 21]
def Sd33_1_r2sG : List Nat := [7, 7, 13, 13, 25, 15, 27, 25, 23, 27, 23, 29]
def Sd33_1_mpG : Nat := 2 ^ 12 - 1
def Sd33_1_pool6G : List Nat := []
def Sd33_1_xsM : List Nat := roots_d33_1.map (· &&& dom_d33_1)
def Sd33_1_goalM : Nat := goalT &&& dom_d33_1
def Sd33_1_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd33_1_dictT : Nat → List Nat
  | 0 => [2290649224, 2694881440, 2852170240, 2863267840]
  | _ => []
def Sd33_1_wireAt (i : Nat) : Nat := (Sd33_1_dictT (i / 64)).getD (i % 64) 0
def Sd33_1_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd33_1_SS (s j : Nat) : List Nat := ((Sd33_1_stT s (j / 64)).getD (j % 64) []).map Sd33_1_wireAt
def Sd33_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_1_SS s j).map (fun w => (w, projBit Sd33_1_r1sG w, projBit Sd33_1_r2sG w))
theorem Sd33_1_SD_eq (s j : Nat) :
    Sd33_1_SD s j = (Sd33_1_SS s j).map (fun w => (w, projBit Sd33_1_r1sG w, projBit Sd33_1_r2sG w)) := rfl
def Sd33_1_htT : Nat → Nat → List Nat
  | 3, 0 => [2315605827]
  | _, _ => []
def Sd33_1_htAt (s i : Nat) : Nat := (Sd33_1_htT s (i / 64)).getD (i % 64) 0
def Sd33_1_idxH (s h : Nat) : Nat := bsr (Sd33_1_htAt s) h 20 0 (Sd33_1_NN s)
def Sd33_1_idx (s : Nat) (zs : List Nat) : Nat := Sd33_1_idxH s (hk 0 zs)
def Sd33_1_CN : Nat → Nat
  | _ => 0
def Sd33_1_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd33_1_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd33_1_chAt (s i : Nat) : Nat := (Sd33_1_chT s (i / 64)).getD (i % 64) 0
def Sd33_1_cvAt (s i : Nat) : Nat :=
  let e := (Sd33_1_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_1_cidxH (s h : Nat) : Nat := bsr (Sd33_1_chAt s) h 20 0 (Sd33_1_CN s)
def Sd33_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd33_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd33_1_cidxH s h
  decide (i < Sd33_1_CN s) && (Sd33_1_chAt s i == h) && Sd33_1_checkCutByIdx s ws (Sd33_1_cvAt s i)
def Sd33_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_1_cutHitH s (hk 0 ws) ws
theorem Sd33_1_cutHitH_sound {u ys} (h : Sd33_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_1 Sd33_1_goalM u ys := by
  unfold Sd33_1_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd33_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd33_1_cutHit_sound {u ys} (h : Sd33_1_cutHit u ys = true) : ¬ RunD dom_d33_1 Sd33_1_goalM u ys := Sd33_1_cutHitH_sound h
def Sd33_1_ori (zs : List Nat) : List Nat := zs
theorem Sd33_1_ori_ok {u ys} (h : RunD dom_d33_1 Sd33_1_goalM u ys) : RunD dom_d33_1 Sd33_1_goalM u (Sd33_1_ori ys) := h
def Sd33_1_Z (s : Nat) := bar dom_d33_1 Sd33_1_goalM Sd33_1_pairsG Sd33_1_r1sG Sd33_1_r2sG Sd33_1_mpG Sd33_1_SD Sd33_1_SS Sd33_1_NN Sd33_1_htAt Sd33_1_idxH Sd33_1_ori 0 Sd33_1_pool6G Sd33_1_cutHitH s
theorem Sd33_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 0 i = true := by omega
theorem Sd33_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 1 i = true := by omega
theorem Sd33_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd33_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd33_1_Z 3) 1 0 = true)
theorem Sd33_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd33_1_NN s, Sd33_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z3 i (Nat.zero_le i) hi
def Sd33_1_RootG (s : Nat) : Bool :=
  scr dom_d33_1 Sd33_1_goalM s Sd33_1_pool6G Sd33_1_xsM || Sd33_1_cutHit s (Sd33_1_ori Sd33_1_xsM) || found Sd33_1_SS Sd33_1_NN Sd33_1_idx s (Sd33_1_ori Sd33_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_1_rootChecked : span Sd33_1_RootG 1 3 = true := by decide +kernel
theorem Sd33_1_proper_failG : ∀ zs ∈ Sd33_1_xsM.sublists, zs ≠ Sd33_1_xsM → unorientedCov Sd33_1_pairsG zs = false := by decide +kernel
theorem Sd33_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d33_1 Sd33_1_goalM s Sd33_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_1_rootChecked s hmin (by omega)
  unfold Sd33_1_RootG at hr
  rw [scr_no Sd33_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_1_cutHit_sound hcut (Sd33_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_1_SD_eq (by decide +kernel) Sd33_1_ori_ok Sd33_1_cutHitH_sound Sd33_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_1_ori_ok h))
theorem Sd33_1_noCircuit : Lower dom_d33_1 roots_d33_1 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d33_1 goalT := by
    have h0 : isConstB dom_d33_1 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd33_1_xsM ∧ ws.Perm zs := by
    refine ⟨Sd33_1_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd33_1_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd33_1_xsM
  · subst heq; exact Sd33_1_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd33_1_pairsG (by decide +kernel) hrun'
    have hbad := Sd33_1_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d33_1 : Lower dom_d33_1 roots_d33_1 goalT 4 := Sd33_1_noCircuit

def dom_d48_16 : Nat := 4294901760
def roots_d48_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def Sd48_16_pairsG : List (Nat × Nat) := [(17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (24, 26), (28, 29), (28, 30)]
def Sd48_16_r1sG : List Nat := [17, 18, 18, 19, 19, 20, 21, 21, 24, 24, 28, 28]
def Sd48_16_r2sG : List Nat := [25, 22, 26, 23, 27, 22, 23, 29, 25, 26, 29, 30]
def Sd48_16_mpG : Nat := 2 ^ 12 - 1
def Sd48_16_pool6G : List Nat := []
def Sd48_16_xsM : List Nat := roots_d48_16.map (· &&& dom_d48_16)
def Sd48_16_goalM : Nat := goalT &&& dom_d48_16
def Sd48_16_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd48_16_dictT : Nat → List Nat
  | 0 => [2863267840, 3435921408, 4042260480, 4278190080]
  | _ => []
def Sd48_16_wireAt (i : Nat) : Nat := (Sd48_16_dictT (i / 64)).getD (i % 64) 0
def Sd48_16_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd48_16_SS (s j : Nat) : List Nat := ((Sd48_16_stT s (j / 64)).getD (j % 64) []).map Sd48_16_wireAt
def Sd48_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd48_16_SS s j).map (fun w => (w, projBit Sd48_16_r1sG w, projBit Sd48_16_r2sG w))
theorem Sd48_16_SD_eq (s j : Nat) :
    Sd48_16_SD s j = (Sd48_16_SS s j).map (fun w => (w, projBit Sd48_16_r1sG w, projBit Sd48_16_r2sG w)) := rfl
def Sd48_16_htT : Nat → Nat → List Nat
  | 3, 0 => [3924227914]
  | _, _ => []
def Sd48_16_htAt (s i : Nat) : Nat := (Sd48_16_htT s (i / 64)).getD (i % 64) 0
def Sd48_16_idxH (s h : Nat) : Nat := bsr (Sd48_16_htAt s) h 20 0 (Sd48_16_NN s)
def Sd48_16_idx (s : Nat) (zs : List Nat) : Nat := Sd48_16_idxH s (hk 0 zs)
def Sd48_16_CN : Nat → Nat
  | _ => 0
def Sd48_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd48_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd48_16_chAt (s i : Nat) : Nat := (Sd48_16_chT s (i / 64)).getD (i % 64) 0
def Sd48_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd48_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd48_16_cidxH (s h : Nat) : Nat := bsr (Sd48_16_chAt s) h 20 0 (Sd48_16_CN s)
def Sd48_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd48_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd48_16_cidxH s h
  decide (i < Sd48_16_CN s) && (Sd48_16_chAt s i == h) && Sd48_16_checkCutByIdx s ws (Sd48_16_cvAt s i)
def Sd48_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd48_16_cutHitH s (hk 0 ws) ws
theorem Sd48_16_cutHitH_sound {u ys} (h : Sd48_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d48_16 Sd48_16_goalM u ys := by
  unfold Sd48_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd48_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd48_16_cutHit_sound {u ys} (h : Sd48_16_cutHit u ys = true) : ¬ RunD dom_d48_16 Sd48_16_goalM u ys := Sd48_16_cutHitH_sound h
def Sd48_16_ori (zs : List Nat) : List Nat := zs
theorem Sd48_16_ori_ok {u ys} (h : RunD dom_d48_16 Sd48_16_goalM u ys) : RunD dom_d48_16 Sd48_16_goalM u (Sd48_16_ori ys) := h
def Sd48_16_Z (s : Nat) := bar dom_d48_16 Sd48_16_goalM Sd48_16_pairsG Sd48_16_r1sG Sd48_16_r2sG Sd48_16_mpG Sd48_16_SD Sd48_16_SS Sd48_16_NN Sd48_16_htAt Sd48_16_idxH Sd48_16_ori 0 Sd48_16_pool6G Sd48_16_cutHitH s
theorem Sd48_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd48_16_Z 0 i = true := by omega
theorem Sd48_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd48_16_Z 1 i = true := by omega
theorem Sd48_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd48_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd48_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 3) 1 0 = true)
theorem Sd48_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd48_16_NN s, Sd48_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd48_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z3 i (Nat.zero_le i) hi
def Sd48_16_RootG (s : Nat) : Bool :=
  scr dom_d48_16 Sd48_16_goalM s Sd48_16_pool6G Sd48_16_xsM || Sd48_16_cutHit s (Sd48_16_ori Sd48_16_xsM) || found Sd48_16_SS Sd48_16_NN Sd48_16_idx s (Sd48_16_ori Sd48_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_rootChecked : span Sd48_16_RootG 1 3 = true := by decide +kernel
theorem Sd48_16_proper_failG : ∀ zs ∈ Sd48_16_xsM.sublists, zs ≠ Sd48_16_xsM → unorientedCov Sd48_16_pairsG zs = false := by decide +kernel
theorem Sd48_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d48_16 Sd48_16_goalM s Sd48_16_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd48_16_rootChecked s hmin (by omega)
  unfold Sd48_16_RootG at hr
  rw [scr_no Sd48_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd48_16_cutHit_sound hcut (Sd48_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd48_16_SD_eq (by decide +kernel) Sd48_16_ori_ok Sd48_16_cutHitH_sound Sd48_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd48_16_ori_ok h))
theorem Sd48_16_noCircuit : Lower dom_d48_16 roots_d48_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d48_16 goalT := by
    have h0 : isConstB dom_d48_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd48_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd48_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd48_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd48_16_xsM
  · subst heq; exact Sd48_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd48_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd48_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d48_16 : Lower dom_d48_16 roots_d48_16 goalT 4 := Sd48_16_noCircuit

def dom_d32_0 : Nat := 4294967295
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd32_0_pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (9, 13), (9, 25), (10, 14), (10, 26), (11, 15), (11, 27), (12, 13), (12, 14), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (24, 26), (28, 29), (28, 30)]
def Sd32_0_r1sG : List Nat := [3, 5, 5, 6, 6, 6, 9, 9, 10, 10, 11, 11, 12, 12, 17, 18, 18, 19, 19, 20, 21, 21, 24, 24, 28, 28]
def Sd32_0_r2sG : List Nat := [7, 7, 13, 7, 14, 22, 13, 25, 14, 26, 15, 27, 13, 14, 25, 22, 26, 23, 27, 22, 23, 29, 25, 26, 29, 30]
def Sd32_0_mpG : Nat := 2 ^ 26 - 1
def Sd32_0_pool6G : List Nat := []
def Sd32_0_xsM : List Nat := roots_d32_0.map (· &&& dom_d32_0)
def Sd32_0_goalM : Nat := goalT &&& dom_d32_0
def Sd32_0_NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 32
  | 6 => 13
  | 7 => 1
  | _ => 0
def Sd32_0_dictT : Nat → List Nat
  | 0 => [2863311530, 3435973836, 4290838464, 4294963200, 4004179626, 4042322160, 4294901760, 3422604288, 3233857728, 4278255360, 4026593280, 4278233600, 4037079200, 13369548, 3431517320, 16711935, 252645135, 65535, 858993459, 15728880, 3221274624, 1061109567, 1431655765, 872363007, 4042321920, 268374015, 3435973632, 4042301600, 3435956360, 4289396650, 4294967040, 4294945450]
  | _ => []
def Sd32_0_wireAt (i : Nat) : Nat := (Sd32_0_dictT (i / 64)).getD (i % 64) 0
def Sd32_0_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 2, 6]]
  | 4, 0 => [[0, 7, 5, 2, 6], [0, 8, 1, 9, 3], [8, 4, 5, 9, 6], [0, 1, 10, 2, 6]]
  | 5, 0 => [[0, 1, 5, 11, 9, 6], [0, 1, 12, 5, 9, 6], [13, 0, 1, 5, 9, 6], [0, 14, 1, 5, 9, 6], [15, 16, 0, 1, 6], [17, 18, 0, 5, 9], [19, 0, 1, 5, 9, 6], [0, 20, 1, 5, 9, 6], [7, 1, 4, 5, 9, 6], [21, 0, 1, 5, 9, 6], [16, 22, 1, 9, 6], [0, 8, 7, 5, 9, 6], [23, 0, 1, 5, 9, 6], [15, 18, 0, 5, 6], [0, 1, 5, 9, 2, 6], [17, 15, 0, 1, 5], [18, 22, 5, 9, 6], [0, 1, 24, 5, 9, 6], [0, 1, 5, 9, 3], [17, 22, 1, 5, 9], [25, 0, 1, 5, 9, 6], [1, 4, 5, 9, 6], [16, 18, 0, 9, 6], [15, 0, 1, 5, 9, 6], [0, 1, 10, 5, 9, 3], [15, 22, 1, 5, 6], [15, 0, 1, 5, 6], [17, 16, 0, 1, 9], [0, 26, 1, 5, 9, 6], [0, 1, 27, 5, 9, 6], [0, 28, 1, 5, 9, 6], [0, 8, 1, 10, 9, 6]]
  | 6, 0 => [[0, 1, 5, 9, 29, 6], [22, 1, 5, 9, 6], [0, 1, 5, 9, 6], [0, 1, 10, 5, 9, 6], [16, 0, 1, 9, 6], [18, 0, 5, 9, 6], [0, 7, 1, 5, 9, 6], [0, 1, 5, 9, 6, 30], [17, 0, 1, 5, 9], [0, 1, 5, 9, 6, 31], [0, 8, 1, 5, 9, 6], [15, 0, 1, 5, 9, 6], [15, 0, 1, 5, 6]]
  | 7, 0 => [[0, 1, 5, 9, 6]]
  | _, _ => []
def Sd32_0_SS (s j : Nat) : List Nat := ((Sd32_0_stT s (j / 64)).getD (j % 64) []).map Sd32_0_wireAt
def Sd32_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w))
theorem Sd32_0_SD_eq (s j : Nat) :
    Sd32_0_SD s j = (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w)) := rfl
def Sd32_0_htT : Nat → Nat → List Nat
  | 3, 0 => [100569654, 692716793]
  | 4, 0 => [222472150, 1319808625, 1911955764, 3054164074]
  | 5, 0 => [89393658, 152004888, 312344133, 320429093, 622190487, 666484705, 772248648, 881233543, 948721314, 1205982781, 1332162832, 1441711121, 1556126829, 1580076592, 1603543983, 2140525960, 2290048937, 2639000575, 2794472796, 2850498305, 3112353830, 3117741545, 3443116528, 3471778582, 3726022879, 3764090192, 3935317490, 4003565896, 4111500012, 4129827005, 4204630323, 4273403045]
  | 6, 0 => [165854141, 350322539, 521549837, 1453099920, 1503390130, 2461276235, 2647496902, 2865467376, 3021725603, 3113123974, 3286321862, 3471778582, 3935317490]
  | 7, 0 => [521549837]
  | _, _ => []
def Sd32_0_htAt (s i : Nat) : Nat := (Sd32_0_htT s (i / 64)).getD (i % 64) 0
def Sd32_0_idxH (s h : Nat) : Nat := bsr (Sd32_0_htAt s) h 20 0 (Sd32_0_NN s)
def Sd32_0_idx (s : Nat) (zs : List Nat) : Nat := Sd32_0_idxH s (hk 0 zs)
def Sd32_0_CN : Nat → Nat
  | 4 => 29
  | 5 => 91
  | 6 => 18
  | _ => 0
def Sd32_0_chT : Nat → Nat → List Nat
  | 4, 0 => [107001303, 370433140, 521549837, 938803868, 1152987266, 1292665863, 1351328497, 1505098878, 1577012081, 1790612587, 1845070353, 1915864944, 2050546127, 2072162184, 2480329311, 2714995007, 2794472796, 2812799737, 3067988664, 3117741545, 3235064073, 3459902624, 3541372557, 3550551676, 3764010182, 3875418302, 3975084449, 4092141840, 4158637218]
  | 5, 0 => [70192078, 89183039, 122873583, 151875252, 165854141, 224001034, 293588891, 350322539, 506062303, 521549837, 540000086, 564683275, 629950478, 633203798, 687800621, 701856517, 741695889, 749183684, 816912326, 884001679, 908278017, 991844891, 1063510738, 1099481573, 1138956435, 1235562306, 1332389128, 1336504617, 1387920228, 1404684579, 1433109999, 1436880502, 1441074952, 1447859030, 1453099920, 1503390130, 1520687821, 1546964243, 1549166381, 1602495343, 1660362806, 1701494770, 1708720998, 2047132097, 2071089773, 2089058549, 2096881147, 2100168077, 2136866745, 2221481828, 2259698385, 2278302140, 2413120135, 2427696971, 2461276235, 2469138426, 2538174909, 2560420055, 2569720929, 2647496902, 2673825936, 2677979977, 2710332819, 2811168788]
  | 5, 1 => [2865467376, 2878691418, 2892875051, 2997991966, 3021725603, 3076714671, 3080307033, 3113123974, 3131452084, 3219436451, 3245648564, 3286321862, 3294214643, 3313182549, 3384986400, 3461530874, 3473487652, 3543845941, 3547276815, 3587678926, 3595243818, 3639664937, 3798533194, 3818889254, 4050399052, 4072907673, 4133357917]
  | 6, 0 => [151875252, 224001034, 506062303, 540000086, 564683275, 629950478, 741695889, 884001679, 1447859030, 1660362806, 2136866745, 2413120135, 2538174909, 2811168788, 3076714671, 3587678926, 3798533194, 3818889254]
  | _, _ => []
def Sd32_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 0), (1, 0), (0, 0), (2, 0), (790785, 0), (3, 0), (5, 0), (790785, 0), (4, 0), (2, 0), (528641, 0), (528641, 0), (823554, 0), (528641, 0), (823554, 0), (524544, 0), (823554, 0), (0, 0), (0, 0), (528641, 0), (819459, 0), (1, 0), (790786, 0), (528641, 0), (4, 0), (823554, 0), (5, 0), (823554, 0), (3, 0)]
  | 5, 0 => [(4, 0), (790785, 0), (4, 0), (2, 0), (0, 0), (0, 0), (4, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (2, 0), (819459, 0), (5, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (1, 0), (2, 0), (2, 0), (3, 0), (1, 0), (2, 0), (1, 0), (1, 0), (5, 0), (528641, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (2, 0), (4, 0), (2, 0), (3, 0), (0, 0), (3, 0), (4, 0), (0, 0), (2, 0), (0, 0), (3, 0), (1, 0), (823554, 0), (4, 0), (0, 0), (0, 0), (0, 0), (1, 0), (790786, 0), (1, 0), (0, 0), (0, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0)]
  | 5, 1 => [(3, 0), (0, 0), (4, 0), (3, 0), (3, 0), (0, 0), (1, 0), (0, 0), (2, 0), (1, 0), (3, 0), (1, 0), (0, 0), (1, 0), (262400, 0), (3, 0), (524544, 0), (1, 0), (5, 0), (3, 0), (540931, 0), (0, 0), (2, 0), (1, 0), (5, 0), (3, 0), (5, 0)]
  | 6, 0 => [(2, 0), (1, 0), (3, 0), (0, 0), (0, 0), (1, 0), (2, 0), (0, 0), (2, 0), (3, 0), (1, 0), (0, 0), (1, 0), (2, 0), (0, 0), (3, 0), (3, 0), (1, 0)]
  | _, _ => []
def Sd32_0_chAt (s i : Nat) : Nat := (Sd32_0_chT s (i / 64)).getD (i % 64) 0
def Sd32_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd32_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd32_0_cidxH (s h : Nat) : Nat := bsr (Sd32_0_chAt s) h 20 0 (Sd32_0_CN s)
def Sd32_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d33_0 roots_d33_0 5 s ws hint
  | 1 => checkCutEntry dom_d34_2 roots_d34_2 5 s ws hint
  | 2 => checkCutEntry dom_d36_4 roots_d36_4 5 s ws hint
  | 3 => checkCutEntry dom_d48_0 roots_d48_0 5 s ws hint
  | 4 => checkCutEntry dom_d33_1 roots_d33_1 4 s ws hint
  | 5 => checkCutEntry dom_d48_16 roots_d48_16 4 s ws hint
  | _ => false
def Sd32_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd32_0_cidxH s h
  decide (i < Sd32_0_CN s) && (Sd32_0_chAt s i == h) && Sd32_0_checkCutByIdx s ws (Sd32_0_cvAt s i)
def Sd32_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd32_0_cutHitH s (hk 0 ws) ws
theorem Sd32_0_cutHitH_sound {u ys} (h : Sd32_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d32_0 Sd32_0_goalM u ys := by
  unfold Sd32_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd32_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_16 _ hc
  · contradiction
theorem Sd32_0_cutHit_sound {u ys} (h : Sd32_0_cutHit u ys = true) : ¬ RunD dom_d32_0 Sd32_0_goalM u ys := Sd32_0_cutHitH_sound h
def Sd32_0_ori (zs : List Nat) : List Nat := zs
theorem Sd32_0_ori_ok {u ys} (h : RunD dom_d32_0 Sd32_0_goalM u ys) : RunD dom_d32_0 Sd32_0_goalM u (Sd32_0_ori ys) := h
def Sd32_0_Z (s : Nat) := bar dom_d32_0 Sd32_0_goalM Sd32_0_pairsG Sd32_0_r1sG Sd32_0_r2sG Sd32_0_mpG Sd32_0_SD Sd32_0_SS Sd32_0_NN Sd32_0_htAt Sd32_0_idxH Sd32_0_ori 0 Sd32_0_pool6G Sd32_0_cutHitH s
theorem Sd32_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 0 i = true := by omega
theorem Sd32_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 1 i = true := by omega
theorem Sd32_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z3 : ∀ i, 0 ≤ i → i < 2 → Sd32_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z4 : ∀ i, 0 ≤ i → i < 4 → Sd32_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 16 = true)
theorem Sd32_0_z5 : ∀ i, 0 ≤ i → i < 32 → Sd32_0_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z5_0 i (by omega) (by omega) else Sd32_0_z5_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6 : ∀ i, 0 ≤ i → i < 13 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 1 0 = true)
theorem Sd32_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd32_0_NN s, Sd32_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd32_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z7 i (Nat.zero_le i) hi
def Sd32_0_RootG (s : Nat) : Bool :=
  scr dom_d32_0 Sd32_0_goalM s Sd32_0_pool6G Sd32_0_xsM || Sd32_0_cutHit s (Sd32_0_ori Sd32_0_xsM) || found Sd32_0_SS Sd32_0_NN Sd32_0_idx s (Sd32_0_ori Sd32_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_rootChecked : span Sd32_0_RootG 4 4 = true := by decide +kernel
theorem Sd32_0_proper_failG : ∀ zs ∈ Sd32_0_xsM.sublists, zs ≠ Sd32_0_xsM → unorientedCov Sd32_0_pairsG zs = false := by decide +kernel
theorem Sd32_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d32_0 Sd32_0_goalM s Sd32_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd32_0_rootChecked s hmin (by omega)
  unfold Sd32_0_RootG at hr
  rw [scr_no Sd32_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd32_0_cutHit_sound hcut (Sd32_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd32_0_SD_eq (by decide +kernel) Sd32_0_ori_ok Sd32_0_cutHitH_sound Sd32_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd32_0_ori_ok h))
theorem Sd32_0_noCircuit : Lower dom_d32_0 roots_d32_0 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d32_0 goalT := by
    have h0 : isConstB dom_d32_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd32_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd32_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd32_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd32_0_xsM
  · subst heq; exact Sd32_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd32_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd32_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 8 := Sd32_0_noCircuit

def dom_d1_0 : Nat := 6148914691236517205
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919131752989213764, 12, 14)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d8_0 : Nat := 71777214294589695
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(57421771435671756, 5, 7)] (by decide +kernel) (by decide +kernel) low_d10_2

def dom_d12_4 : Nat := 67555025218437360
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(67553994426286080, 6, 22)] (by decide +kernel) (by decide +kernel) low_d28_4

def dom_d4_4 : Nat := 17361641481138401520
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17294086455919964160, 5, 13)] (by decide +kernel) (by decide +kernel) low_d12_4

def dom_d12_8 : Nat := 1080880403494997760
def roots_d12_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd12_8_pairsG : List (Nat × Nat) := [(9, 25), (9, 41), (10, 26), (11, 27), (11, 43), (24, 25), (24, 26), (40, 41), (42, 43), (42, 58), (56, 57), (56, 58)]
def Sd12_8_r1sG : List Nat := [9, 9, 10, 11, 11, 24, 24, 40, 42, 42, 56, 56]
def Sd12_8_r2sG : List Nat := [25, 41, 26, 27, 43, 25, 26, 41, 43, 58, 57, 58]
def Sd12_8_mpG : Nat := 2 ^ 12 - 1
def Sd12_8_pool6G : List Nat := []
def Sd12_8_xsM : List Nat := roots_d12_8.map (· &&& dom_d12_8)
def Sd12_8_goalM : Nat := goalT &&& dom_d12_8
def Sd12_8_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd12_8_dictT : Nat → List Nat
  | 0 => [720586935663331840, 864704322795998208, 1080863910820577280, 1080880403243335680]
  | _ => []
def Sd12_8_wireAt (i : Nat) : Nat := (Sd12_8_dictT (i / 64)).getD (i % 64) 0
def Sd12_8_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd12_8_SS (s j : Nat) : List Nat := ((Sd12_8_stT s (j / 64)).getD (j % 64) []).map Sd12_8_wireAt
def Sd12_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_8_SS s j).map (fun w => (w, projBit Sd12_8_r1sG w, projBit Sd12_8_r2sG w))
theorem Sd12_8_SD_eq (s j : Nat) :
    Sd12_8_SD s j = (Sd12_8_SS s j).map (fun w => (w, projBit Sd12_8_r1sG w, projBit Sd12_8_r2sG w)) := rfl
def Sd12_8_htT : Nat → Nat → List Nat
  | 3, 0 => [1705733148]
  | _, _ => []
def Sd12_8_htAt (s i : Nat) : Nat := (Sd12_8_htT s (i / 64)).getD (i % 64) 0
def Sd12_8_idxH (s h : Nat) : Nat := bsr (Sd12_8_htAt s) h 20 0 (Sd12_8_NN s)
def Sd12_8_idx (s : Nat) (zs : List Nat) : Nat := Sd12_8_idxH s (hk 0 zs)
def Sd12_8_CN : Nat → Nat
  | _ => 0
def Sd12_8_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd12_8_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd12_8_chAt (s i : Nat) : Nat := (Sd12_8_chT s (i / 64)).getD (i % 64) 0
def Sd12_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd12_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_8_cidxH (s h : Nat) : Nat := bsr (Sd12_8_chAt s) h 20 0 (Sd12_8_CN s)
def Sd12_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd12_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd12_8_cidxH s h
  decide (i < Sd12_8_CN s) && (Sd12_8_chAt s i == h) && Sd12_8_checkCutByIdx s ws (Sd12_8_cvAt s i)
def Sd12_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_8_cutHitH s (hk 0 ws) ws
theorem Sd12_8_cutHitH_sound {u ys} (h : Sd12_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_8 Sd12_8_goalM u ys := by
  unfold Sd12_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd12_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd12_8_cutHit_sound {u ys} (h : Sd12_8_cutHit u ys = true) : ¬ RunD dom_d12_8 Sd12_8_goalM u ys := Sd12_8_cutHitH_sound h
def Sd12_8_ori (zs : List Nat) : List Nat := zs
theorem Sd12_8_ori_ok {u ys} (h : RunD dom_d12_8 Sd12_8_goalM u ys) : RunD dom_d12_8 Sd12_8_goalM u (Sd12_8_ori ys) := h
def Sd12_8_Z (s : Nat) := bar dom_d12_8 Sd12_8_goalM Sd12_8_pairsG Sd12_8_r1sG Sd12_8_r2sG Sd12_8_mpG Sd12_8_SD Sd12_8_SS Sd12_8_NN Sd12_8_htAt Sd12_8_idxH Sd12_8_ori 0 Sd12_8_pool6G Sd12_8_cutHitH s
theorem Sd12_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 0 i = true := by omega
theorem Sd12_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 1 i = true := by omega
theorem Sd12_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd12_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd12_8_Z 3) 1 0 = true)
theorem Sd12_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd12_8_NN s, Sd12_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z3 i (Nat.zero_le i) hi
def Sd12_8_RootG (s : Nat) : Bool :=
  scr dom_d12_8 Sd12_8_goalM s Sd12_8_pool6G Sd12_8_xsM || Sd12_8_cutHit s (Sd12_8_ori Sd12_8_xsM) || found Sd12_8_SS Sd12_8_NN Sd12_8_idx s (Sd12_8_ori Sd12_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_rootChecked : span Sd12_8_RootG 1 3 = true := by decide +kernel
theorem Sd12_8_proper_failG : ∀ zs ∈ Sd12_8_xsM.sublists, zs ≠ Sd12_8_xsM → unorientedCov Sd12_8_pairsG zs = false := by decide +kernel
theorem Sd12_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d12_8 Sd12_8_goalM s Sd12_8_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_8_rootChecked s hmin (by omega)
  unfold Sd12_8_RootG at hr
  rw [scr_no Sd12_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_8_cutHit_sound hcut (Sd12_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_8_SD_eq (by decide +kernel) Sd12_8_ori_ok Sd12_8_cutHitH_sound Sd12_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_8_ori_ok h))
theorem Sd12_8_noCircuit : Lower dom_d12_8 roots_d12_8 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d12_8 goalT := by
    have h0 : isConstB dom_d12_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd12_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd12_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd12_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd12_8_xsM
  · subst heq; exact Sd12_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd12_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd12_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d12_8 : Lower dom_d12_8 roots_d12_8 goalT 4 := Sd12_8_noCircuit

def dom_d4_0 : Nat := 1085102592571150095
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1080880403494997760, 17, 25)] (by decide +kernel) (by decide +kernel) low_d12_8

def dom_d1_1 : Nat := 12297829382473034410
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(12297829379609722880, 1, 33)] (by decide +kernel) (by decide +kernel) low_d33_1

def dom_d8_8 : Nat := 18374966859414961920
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17294086455919964160, 9, 13)] (by decide +kernel) (by decide +kernel) low_d12_8

def dom_d20_16 : Nat := 1085086035472220160
def roots_d20_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd20_16_pairsG : List (Nat × Nat) := [(17, 25), (17, 49), (18, 26), (19, 27), (19, 51), (24, 25), (24, 26), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def Sd20_16_r1sG : List Nat := [17, 17, 18, 19, 19, 24, 24, 48, 50, 50, 56, 56]
def Sd20_16_r2sG : List Nat := [25, 49, 26, 27, 51, 25, 26, 49, 51, 58, 57, 58]
def Sd20_16_mpG : Nat := 2 ^ 12 - 1
def Sd20_16_pool6G : List Nat := []
def Sd20_16_xsM : List Nat := roots_d20_16.map (· &&& dom_d20_16)
def Sd20_16_goalM : Nat := goalT &&& dom_d20_16
def Sd20_16_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd20_16_dictT : Nat → List Nat
  | 0 => [723390690314813440, 868068828377776128, 1080863910820577280, 1085086035219578880]
  | _ => []
def Sd20_16_wireAt (i : Nat) : Nat := (Sd20_16_dictT (i / 64)).getD (i % 64) 0
def Sd20_16_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd20_16_SS (s j : Nat) : List Nat := ((Sd20_16_stT s (j / 64)).getD (j % 64) []).map Sd20_16_wireAt
def Sd20_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd20_16_SS s j).map (fun w => (w, projBit Sd20_16_r1sG w, projBit Sd20_16_r2sG w))
theorem Sd20_16_SD_eq (s j : Nat) :
    Sd20_16_SD s j = (Sd20_16_SS s j).map (fun w => (w, projBit Sd20_16_r1sG w, projBit Sd20_16_r2sG w)) := rfl
def Sd20_16_htT : Nat → Nat → List Nat
  | 3, 0 => [1281452186]
  | _, _ => []
def Sd20_16_htAt (s i : Nat) : Nat := (Sd20_16_htT s (i / 64)).getD (i % 64) 0
def Sd20_16_idxH (s h : Nat) : Nat := bsr (Sd20_16_htAt s) h 20 0 (Sd20_16_NN s)
def Sd20_16_idx (s : Nat) (zs : List Nat) : Nat := Sd20_16_idxH s (hk 0 zs)
def Sd20_16_CN : Nat → Nat
  | _ => 0
def Sd20_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd20_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd20_16_chAt (s i : Nat) : Nat := (Sd20_16_chT s (i / 64)).getD (i % 64) 0
def Sd20_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd20_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd20_16_cidxH (s h : Nat) : Nat := bsr (Sd20_16_chAt s) h 20 0 (Sd20_16_CN s)
def Sd20_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd20_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd20_16_cidxH s h
  decide (i < Sd20_16_CN s) && (Sd20_16_chAt s i == h) && Sd20_16_checkCutByIdx s ws (Sd20_16_cvAt s i)
def Sd20_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd20_16_cutHitH s (hk 0 ws) ws
theorem Sd20_16_cutHitH_sound {u ys} (h : Sd20_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d20_16 Sd20_16_goalM u ys := by
  unfold Sd20_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd20_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd20_16_cutHit_sound {u ys} (h : Sd20_16_cutHit u ys = true) : ¬ RunD dom_d20_16 Sd20_16_goalM u ys := Sd20_16_cutHitH_sound h
def Sd20_16_ori (zs : List Nat) : List Nat := zs
theorem Sd20_16_ori_ok {u ys} (h : RunD dom_d20_16 Sd20_16_goalM u ys) : RunD dom_d20_16 Sd20_16_goalM u (Sd20_16_ori ys) := h
def Sd20_16_Z (s : Nat) := bar dom_d20_16 Sd20_16_goalM Sd20_16_pairsG Sd20_16_r1sG Sd20_16_r2sG Sd20_16_mpG Sd20_16_SD Sd20_16_SS Sd20_16_NN Sd20_16_htAt Sd20_16_idxH Sd20_16_ori 0 Sd20_16_pool6G Sd20_16_cutHitH s
theorem Sd20_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 0 i = true := by omega
theorem Sd20_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 1 i = true := by omega
theorem Sd20_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd20_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd20_16_Z 3) 1 0 = true)
theorem Sd20_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd20_16_NN s, Sd20_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd20_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z3 i (Nat.zero_le i) hi
def Sd20_16_RootG (s : Nat) : Bool :=
  scr dom_d20_16 Sd20_16_goalM s Sd20_16_pool6G Sd20_16_xsM || Sd20_16_cutHit s (Sd20_16_ori Sd20_16_xsM) || found Sd20_16_SS Sd20_16_NN Sd20_16_idx s (Sd20_16_ori Sd20_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_16_rootChecked : span Sd20_16_RootG 1 3 = true := by decide +kernel
theorem Sd20_16_proper_failG : ∀ zs ∈ Sd20_16_xsM.sublists, zs ≠ Sd20_16_xsM → unorientedCov Sd20_16_pairsG zs = false := by decide +kernel
theorem Sd20_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d20_16 Sd20_16_goalM s Sd20_16_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd20_16_rootChecked s hmin (by omega)
  unfold Sd20_16_RootG at hr
  rw [scr_no Sd20_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd20_16_cutHit_sound hcut (Sd20_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd20_16_SD_eq (by decide +kernel) Sd20_16_ori_ok Sd20_16_cutHitH_sound Sd20_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd20_16_ori_ok h))
theorem Sd20_16_noCircuit : Lower dom_d20_16 roots_d20_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d20_16 goalT := by
    have h0 : isConstB dom_d20_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd20_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd20_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd20_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd20_16_xsM
  · subst heq; exact Sd20_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd20_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd20_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d20_16 : Lower dom_d20_16 roots_d20_16 goalT 4 := Sd20_16_noCircuit

def dom_d16_16 : Nat := 18446462603027742720
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17361376567555522560, 18, 22)] (by decide +kernel) (by decide +kernel) low_d20_16

def dom_63 : Nat := 18446744073709551615
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def S63_pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 35), (5, 7), (5, 13), (5, 37), (6, 7), (6, 14), (6, 22), (6, 38), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 25), (17, 49), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (24, 26), (28, 29), (28, 30), (32, 33), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def S63_r1sG : List Nat := [1, 3, 3, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 17, 17, 18, 18, 19, 19, 19, 20, 21, 21, 21, 24, 24, 28, 28, 32, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def S63_r2sG : List Nat := [33, 7, 35, 7, 13, 37, 7, 14, 22, 38, 13, 25, 41, 14, 26, 15, 27, 43, 13, 14, 25, 49, 22, 26, 23, 27, 51, 22, 23, 29, 53, 25, 26, 29, 30, 33, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def S63_mpG : Nat := 2 ^ 56 - 1
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goalT &&& dom_63
def S63_NN : Nat → Nat
  | 5 => 13
  | 6 => 75
  | 7 => 102
  | 8 => 16
  | 9 => 1
  | _ => 0
def S63_dictT : Nat → List Nat
  | 0 => [12249977906276641280, 14757395258967641292, 17361641481138401520, 18422818335611355050, 18446727173013237920, 18446744069414584320, 12297829382294118400, 18374966859414961920, 18446462603027742720, 18446744073620093610, 12297829382473034410, 17207386390636849856, 18446639212082995360, 18446744073692815360, 14757382013288497344, 17149964670740785664, 18446650250148945920, 18446744073441177600, 9836011671804479616, 17215835218375274218, 12273903644374837845, 14699960293392433152, 18432388579311026112, 17197816146937178794, 18446744072837185536, 9838254675525664896, 17216956720235866858, 17361553176610775200, 18446727516610621680, 71777214294589695, 11574427654092267680, 18085043209519168250, 104861626556255, 281470681808895, 1085102592571150095, 18446726485818470400, 6148914691236517205, 14754017507706719424, 12297817657212313600, 17339123139398922400, 18374950366740541440, 18446687728033582272, 23925738098196565, 18446650250148948650, 17587891081215, 3692726566002832191, 17294086455919964160, 18442521884633399280, 3689362060421054271, 18085042135777344000, 18446744073709547520, 18446463333172183210, 281406257299440, 268374015, 18446742978492890880, 18446744070840669440, 18422801799987261600, 71777149870080240, 67555025218437360, 18442428082547632800, 18374862405810298880, 17361640450346250240, 18062524867779689130, 12659530246663417775]
  | 1 => [18446649520004508160, 12297828652328593920, 18446479160126672655, 5787213827046133840, 18446743708637331370, 18379189048491114255, 18420003542893920160, 6124988953138320640, 18374873400926579200, 1095216660735, 47851476196393130, 93823560602965]
  | _ => []
def S63_wireAt (i : Nat) : Nat := (S63_dictT (i / 64)).getD (i % 64) 0
def S63_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4, 5], [6, 1, 2, 7, 8, 9], [10, 11, 2, 7, 8, 5], [10, 1, 2, 7, 12, 13], [10, 14, 15, 2, 8, 5], [0, 14, 2, 3, 8, 5], [10, 1, 2, 7, 16, 17], [18, 19, 2, 7, 8, 5], [20, 1, 2, 8, 5], [10, 21, 2, 22, 8, 5], [14, 23, 2, 7, 8, 5], [10, 14, 2, 7, 8, 24], [25, 26, 2, 7, 8, 5]]
  | 6, 0 => [[10, 1, 27, 7, 28, 5], [29, 30, 1, 31, 8, 5], [32, 10, 1, 2, 7, 5], [33, 0, 1, 2, 3, 5], [34, 10, 1, 7, 35, 5], [33, 29, 36, 1, 2, 5], [0, 1, 2, 3, 8, 28, 5], [29, 10, 37, 2, 8, 5], [38, 10, 1, 2, 7, 35, 5], [0, 1, 39, 2, 3, 8, 5], [36, 1, 2, 40, 8, 5], [10, 37, 2, 7, 8, 41, 5], [29, 10, 1, 2, 7, 12, 5], [34, 0, 1, 3, 8, 5], [18, 10, 37, 2, 7, 8, 5], [0, 10, 14, 2, 7, 8, 5], [29, 34, 36, 1, 8, 5], [36, 10, 37, 2, 7, 8, 5], [10, 21, 14, 2, 7, 8, 5], [42, 0, 1, 2, 8, 5], [10, 37, 2, 7, 8, 43, 5], [34, 10, 1, 7, 12, 5], [36, 10, 1, 2, 7, 35, 5], [44, 10, 1, 2, 7, 5], [45, 10, 37, 2, 7, 8, 5], [6, 10, 1, 2, 7, 8, 17], [33, 10, 1, 2, 7, 17], [36, 37, 2, 7, 8, 5], [36, 10, 1, 46, 47, 8, 5], [29, 10, 14, 2, 7, 8, 5], [10, 14, 26, 2, 7, 8, 5], [10, 1, 46, 47, 8, 43, 5], [29, 10, 1, 2, 12, 5], [36, 1, 2, 7, 35, 5], [48, 10, 2, 7, 8, 5], [10, 1, 2, 49, 7, 8, 5], [34, 10, 1, 7, 8, 17], [10, 1, 2, 7, 8, 17, 50], [29, 10, 1, 2, 51, 5], [52, 10, 1, 2, 7, 5], [10, 1, 2, 7, 3, 4, 5], [36, 1, 46, 47, 8, 5], [45, 10, 2, 7, 8, 5], [34, 0, 1, 2, 3, 8, 5], [10, 1, 2, 40, 43, 5], [29, 10, 14, 2, 8, 5], [33, 29, 34, 10, 1, 5], [53, 10, 1, 2, 7, 8], [10, 1, 2, 7, 8, 17, 9], [30, 1, 31, 7, 8, 54, 5], [53, 10, 1, 2, 7, 8, 17], [10, 1, 2, 7, 4, 5], [36, 1, 2, 7, 8, 55], [10, 1, 2, 7, 56, 8, 5], [33, 30, 1, 31, 7, 5], [29, 30, 1, 31, 7, 8, 5], [10, 14, 2, 7, 22, 8, 5], [10, 37, 19, 2, 7, 8, 5], [57, 10, 1, 2, 8, 5], [36, 10, 1, 2, 7, 8, 17], [58, 10, 1, 7, 8, 28, 5], [10, 1, 2, 7, 59, 8, 5], [36, 10, 14, 2, 7, 8, 5], [10, 1, 2, 60, 7, 12, 5]]
  | 6, 1 => [[48, 10, 14, 2, 7, 8, 5], [33, 10, 37, 2, 7, 5], [10, 1, 2, 7, 8, 43, 17], [10, 1, 61, 7, 28, 5], [25, 10, 14, 2, 7, 8, 5], [10, 14, 2, 7, 3, 8, 5], [36, 1, 2, 7, 8, 17], [36, 14, 2, 7, 8, 5], [33, 34, 36, 1, 7, 5], [33, 10, 1, 46, 47, 5], [36, 10, 1, 2, 40, 8, 5]]
  | 7, 0 => [[10, 1, 2, 62, 7, 8, 5], [29, 10, 1, 2, 47, 8, 5], [10, 1, 2, 7, 8, 35, 5], [29, 10, 1, 2, 7, 8, 28, 5], [33, 10, 1, 46, 2, 7, 5], [34, 10, 1, 7, 8, 54, 5], [34, 10, 1, 2, 7, 3, 8, 5], [36, 1, 2, 7, 3, 8, 5], [34, 36, 1, 2, 7, 8, 5], [10, 1, 2, 7, 43, 28, 5], [10, 1, 2, 7, 8, 17], [10, 63, 1, 2, 7, 8, 5], [10, 14, 2, 7, 8, 5], [33, 34, 10, 1, 7, 5], [29, 34, 10, 1, 7, 8, 5], [29, 10, 1, 2, 31, 8, 5], [29, 30, 10, 1, 2, 8, 5], [36, 10, 1, 2, 7, 47, 8, 5], [29, 10, 1, 2, 8, 54, 5], [34, 10, 1, 46, 7, 8, 5], [10, 1, 2, 7, 47, 8, 43, 5], [10, 1, 27, 2, 7, 8, 43, 5], [10, 1, 2, 7, 8, 64, 5], [33, 29, 10, 1, 2, 5], [65, 10, 1, 2, 7, 8, 54, 5], [34, 10, 1, 7, 8, 66, 5], [10, 1, 2, 7, 8, 12, 5], [10, 1, 2, 40, 8, 5], [36, 1, 2, 7, 47, 8, 5], [29, 10, 1, 2, 8, 28, 5], [67, 36, 1, 2, 7, 8, 5], [10, 1, 2, 7, 8, 68, 5], [36, 10, 1, 2, 7, 8, 54, 5], [10, 1, 61, 2, 7, 8, 5], [34, 0, 10, 1, 2, 7, 8, 5], [34, 10, 1, 7, 69, 8, 5], [33, 36, 10, 1, 2, 7, 5], [29, 34, 10, 1, 8, 5], [29, 36, 10, 1, 2, 7, 8, 5], [36, 1, 2, 31, 7, 8, 5], [58, 29, 10, 1, 2, 8, 5], [29, 10, 1, 2, 7, 8, 43, 5], [36, 10, 1, 2, 7, 8, 28, 5], [30, 1, 31, 7, 8, 5], [36, 10, 1, 46, 2, 7, 8, 5], [10, 1, 2, 7, 70, 8, 5], [34, 10, 1, 2, 7, 8, 54, 5], [10, 1, 27, 2, 7, 8, 5], [36, 1, 2, 7, 8, 54, 5], [67, 10, 1, 2, 7, 8, 5], [10, 1, 46, 2, 7, 8, 43, 5], [33, 10, 1, 2, 7, 3, 5], [33, 34, 10, 1, 2, 7, 5], [34, 36, 10, 1, 7, 8, 5], [29, 34, 10, 1, 2, 7, 8, 5], [34, 10, 63, 1, 7, 8, 5], [33, 36, 1, 2, 7, 5], [71, 36, 1, 2, 7, 8, 5], [29, 36, 1, 2, 7, 8, 5], [10, 37, 2, 7, 8, 5], [34, 10, 1, 7, 8, 43, 5], [10, 1, 61, 2, 7, 8, 54, 5], [10, 1, 2, 7, 3, 8, 28, 5], [10, 1, 2, 7, 28, 54, 5]]
  | 7, 1 => [[36, 1, 2, 7, 8, 28, 5], [10, 1, 39, 2, 7, 3, 8, 5], [36, 1, 46, 2, 7, 8, 5], [10, 1, 2, 7, 35, 5], [29, 36, 10, 1, 2, 8, 5], [34, 10, 1, 7, 3, 8, 5], [34, 36, 1, 7, 8, 5], [29, 10, 1, 2, 8, 43, 5], [10, 1, 46, 47, 8, 5], [10, 1, 2, 72, 7, 8, 43, 5], [42, 10, 1, 2, 7, 8, 5], [33, 10, 1, 2, 7, 47, 5], [0, 1, 2, 3, 8, 5], [10, 1, 39, 2, 7, 8, 5], [29, 10, 1, 2, 3, 8, 5], [29, 34, 10, 1, 2, 8, 5], [33, 0, 10, 1, 2, 7, 5], [10, 1, 2, 31, 7, 8, 54, 5], [29, 36, 1, 2, 8, 5], [30, 10, 1, 2, 7, 8, 54, 5], [73, 10, 1, 2, 7, 8, 5], [33, 10, 1, 2, 31, 7, 5], [29, 10, 1, 2, 31, 7, 8, 5], [0, 10, 1, 2, 7, 8, 28, 5], [33, 30, 10, 1, 2, 7, 5], [10, 1, 2, 7, 8, 66, 5], [29, 30, 10, 1, 2, 7, 8, 5], [58, 10, 1, 2, 7, 8, 5], [10, 1, 2, 7, 12, 5], [34, 36, 10, 1, 2, 7, 8, 5], [34, 0, 10, 1, 7, 8, 5], [74, 29, 10, 1, 2, 8, 5], [10, 1, 2, 7, 69, 8, 5], [34, 10, 1, 2, 7, 8, 43, 5], [33, 29, 10, 1, 2, 7, 5], [36, 1, 2, 7, 8, 43, 5], [34, 30, 10, 1, 7, 8, 5], [75, 10, 1, 2, 7, 8, 5]]
  | 8, 0 => [[36, 10, 1, 2, 7, 8, 5], [10, 1, 2, 7, 8, 43, 5], [10, 1, 2, 7, 3, 8, 5], [34, 10, 1, 2, 7, 8, 5], [36, 1, 2, 7, 8, 5], [10, 1, 2, 7, 47, 8, 5], [0, 10, 1, 2, 7, 8, 5], [10, 1, 2, 31, 7, 8, 5], [30, 10, 1, 2, 7, 8, 5], [10, 1, 2, 7, 8, 54, 5], [33, 10, 1, 2, 7, 5], [29, 10, 1, 2, 7, 8, 5], [10, 1, 2, 7, 8, 28, 5], [10, 1, 46, 2, 7, 8, 5], [34, 10, 1, 7, 8, 5], [29, 10, 1, 2, 8, 5]]
  | 9, 0 => [[10, 1, 2, 7, 8, 5]]
  | _, _ => []
def S63_SS (s j : Nat) : List Nat := ((S63_stT s (j / 64)).getD (j % 64) []).map S63_wireAt
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w))
theorem S63_SD_eq (s j : Nat) :
    S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_htT : Nat → Nat → List Nat
  | 5, 0 => [142720952, 212449615, 304522557, 583799451, 1305696077, 1878514244, 2697772101, 3285935545, 3416562848, 3437363711, 3698369306, 4161062235, 4212854030]
  | 6, 0 => [4271165, 47397069, 49472946, 90700369, 148081814, 293783273, 357912528, 394850128, 431667134, 452404778, 495017105, 688624764, 692408816, 694641809, 796797410, 876437855, 897724713, 987483182, 1001382594, 1098573799, 1167923791, 1277635456, 1308765366, 1451244874, 1498721216, 1529858079, 1593327466, 1606722474, 1619984649, 1653824152, 1760141731, 1800425258, 1845685954, 1928004658, 1930093258, 2099433745, 2197268906, 2221380719, 2222676896, 2225064678, 2238244445, 2239223941, 2357410660, 2452957913, 2635477880, 2807101290, 2808827725, 2872460478, 2892120247, 2967483676, 2998532589, 3008684486, 3052223569, 3145459433, 3170372427, 3189087227, 3285776179, 3343436015, 3344739558, 3357952458, 3394203374, 3396367598, 3399734344, 3449542989]
  | 6, 1 => [3483654976, 3517825486, 3538393067, 3716859585, 3836545207, 3974037737, 3977191750, 4018973636, 4020700071, 4150326953, 4170745109]
  | 7, 0 => [50052587, 72469658, 74249342, 133222436, 221617510, 248348166, 253514110, 275120850, 298450009, 343865399, 407728596, 438864287, 449510482, 451236917, 469951717, 470900934, 549261492, 665102712, 816398664, 825558950, 845543321, 861181253, 944330344, 1019287415, 1032385858, 1171385761, 1203802984, 1220521247, 1284342004, 1286499574, 1327265189, 1387410708, 1409031718, 1443105202, 1450881524, 1609367474, 1611920469, 1623228855, 1630635269, 1682773280, 1762331961, 1811075878, 1879132628, 1984773557, 1986242502, 1996653248, 2006664270, 2025484078, 2028271010, 2052769331, 2166683111, 2186223862, 2209553021, 2215861909, 2228267821, 2228404597, 2231159761, 2239706999, 2249874561, 2332226616, 2396302518, 2425815321, 2453436021, 2490878343]
  | 7, 1 => [2498371920, 2547928271, 2605481794, 2653508800, 2783912407, 2790165302, 2835101201, 2964353016, 2964728083, 3112261532, 3194097292, 3195445016, 3200068795, 3318368312, 3358215800, 3381544959, 3383591276, 3390987541, 3403151699, 3469348099, 3589746374, 3593876292, 3612591092, 3650803435, 3672236850, 3676812747, 3690951650, 3699708449, 3783062442, 3974178013, 3987532716, 4100549082, 4114794460, 4154618622, 4160977573, 4176225362, 4276178290, 4278859782]
  | 8, 0 => [426321599, 606762208, 1000624992, 1023954151, 1045560891, 2009846146, 2197992406, 2408277422, 2486637980, 2753775152, 2956663903, 2975378703, 3223876062, 3330985936, 3560605343, 4128655841]
  | 9, 0 => [1771065033]
  | _, _ => []
def S63_htAt (s i : Nat) : Nat := (S63_htT s (i / 64)).getD (i % 64) 0
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 20 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 5 => 71
  | 6 => 692
  | 7 => 731
  | 8 => 27
  | _ => 0
def S63_chT : Nat → Nat → List Nat
  | 5, 0 => [162596092, 171892717, 224391305, 242845760, 262655325, 284543066, 287683605, 389081558, 407728596, 449510482, 489393191, 516882262, 550111822, 635861931, 663875489, 718810019, 899893462, 930359025, 950824945, 1030646023, 1101833030, 1140083489, 1220521247, 1288410038, 1375154685, 1390848559, 1405617521, 1489149495, 1562770343, 1592640425, 1601555414, 1602170410, 1613705118, 1636056585, 1699373644, 1745529177, 1771065033, 1823278583, 1984773557, 2225141892, 2332226616, 2395305034, 2458140700, 2538663269, 2636642467, 2653508800, 2964728083, 2977683910, 3008684486, 3025900874, 3166315799, 3200068795, 3235579712, 3441678174, 3474200208, 3516689570, 3529954483, 3748694675, 3777727711, 3783062442, 3793830311, 3809608769, 3823566234, 3842902322]
  | 5, 1 => [3944482081, 3963109701, 4054199750, 4066505058, 4160053384, 4173485436, 4273674715]
  | 6, 0 => [1446212, 23952258, 49675739, 50052587, 53810238, 54718074, 56218422, 61613215, 67244109, 69826617, 73740713, 74249342, 74637992, 82587594, 88395254, 91433357, 101856861, 104274359, 112638297, 118055788, 118759931, 124086391, 125280878, 125307535, 132517847, 149236110, 159334997, 172193627, 176395402, 186598781, 190945967, 203668093, 209105660, 210970777, 229845458, 260401852, 261020469, 280686245, 284367960, 285260706, 290058786, 291881730, 305018107, 305672270, 328133758, 328825374, 330382478, 348054213, 362580461, 384640077, 386336501, 404602408, 408609120, 412188564, 414883993, 416164982, 426321599, 429425028, 433641069, 438864287, 439847727, 445368575, 450081206, 451969080]
  | 6, 1 => [455898505, 463955860, 467345204, 470805265, 473410365, 487523528, 488977668, 500581845, 505554822, 525157931, 534286367, 537509921, 551321289, 553195891, 557548185, 561898004, 564036063, 581684036, 586697956, 589864837, 591112969, 595654002, 598348601, 599439000, 603239731, 606014796, 606762208, 610366604, 613579793, 620014516, 623855075, 628688794, 631384703, 638105031, 638842621, 646509709, 663204765, 665554655, 681279379, 681433535, 686349520, 688291595, 701059089, 716132312, 720461937, 737406415, 749097406, 749807686, 751219874, 761291380, 763276437, 768006032, 768042604, 770592104, 773444102, 776192961, 779724424, 789967575, 792099307, 821202194, 834655969, 842286617, 851576455, 858792105]
  | 6, 2 => [873052433, 879191571, 883838331, 889770696, 892903319, 904380363, 920328135, 929387336, 931171808, 938566028, 940906175, 945545757, 947916806, 949347923, 949687876, 951296327, 957819663, 966090821, 971343352, 986295680, 991928570, 1000298789, 1000624992, 1009280326, 1009835431, 1010026174, 1014935785, 1021579517, 1023954151, 1044940985, 1045560891, 1048016049, 1052151297, 1056275079, 1067459013, 1081811387, 1086722871, 1093933183, 1096219252, 1098669378, 1104674381, 1123301543, 1124513899, 1128244031, 1133973809, 1137600127, 1152347437, 1155695056, 1156892346, 1163506191, 1165083429, 1169323792, 1169592908, 1172385256, 1172581051, 1178025886, 1180208393, 1180833705, 1200445825, 1202284966, 1203369362, 1203802984, 1211885415, 1212409797]
  | 6, 3 => [1220521247, 1221975387, 1222353202, 1243715637, 1246549946, 1254580139, 1259848212, 1267912392, 1269807132, 1270259955, 1275498071, 1279101847, 1285897887, 1288959785, 1307577864, 1314566027, 1317152099, 1317245767, 1331326935, 1351157260, 1384864826, 1390438715, 1402357341, 1405352100, 1410239887, 1417511508, 1432220601, 1437545580, 1443105202, 1444467596, 1446515537, 1454149888, 1459759582, 1482200742, 1489205975, 1491895790, 1492776108, 1503780985, 1508100271, 1510954673, 1531953753, 1532510446, 1535854386, 1540484148, 1560251553, 1561786575, 1571067495, 1574922217, 1576829675, 1585115734, 1598588491, 1601391646, 1610944241, 1612042266, 1618797147, 1635109352, 1645370091, 1647448620, 1651486439, 1652908721, 1654711573, 1657039865, 1663841426, 1672411342]
  | 6, 4 => [1695315968, 1698821751, 1711237678, 1711732757, 1717720165, 1719979003, 1735532589, 1735563933, 1741967116, 1742958274, 1749810400, 1755241078, 1761920067, 1762587269, 1765180784, 1769893445, 1770428813, 1771065033, 1772393359, 1772927312, 1773657003, 1774087741, 1781041766, 1798833321, 1799786847, 1806408207, 1808249550, 1811614713, 1823757625, 1834467769, 1841154693, 1852685689, 1854137859, 1855938837, 1857125269, 1857733636, 1860539625, 1864943948, 1868926691, 1868981373, 1872996749, 1873041988, 1878809822, 1883068759, 1894072816, 1897559674, 1900145746, 1902321511, 1906397918, 1912117427, 1912271057, 1912473069, 1916864009, 1925686770, 1928913776, 1936094194, 1938542375, 1939229321, 1939697394, 1940334557, 1960774388, 1967649499, 1970695662, 1973611975]
  | 6, 5 => [1982062234, 1988345747, 1996394083, 1996653248, 1999638483, 2000329852, 2009431385, 2009846146, 2013718884, 2017690415, 2023483350, 2025484078, 2026721541, 2032426553, 2036033642, 2039002349, 2048555272, 2052769331, 2071092584, 2075071309, 2092261049, 2102965014, 2104461642, 2106038639, 2115900593, 2133831415, 2146461086, 2148591083, 2149182849, 2159117602, 2191462420, 2194278933, 2197264597, 2197992406, 2209576938, 2210361772, 2235792512, 2239050792, 2249761658, 2253336454, 2255090746, 2266010140, 2291038420, 2317669679, 2323291576, 2325548969, 2329873337, 2338991894, 2343645836, 2354098237, 2357792894, 2373334106, 2381280298, 2382311867, 2386221320, 2389401854, 2393718710, 2406120117, 2408277422, 2408655489, 2410294471, 2415305750, 2415487734, 2423870759]
  | 6, 6 => [2424834917, 2429353608, 2432378985, 2437131506, 2438319008, 2442822984, 2459365289, 2465836610, 2483086000, 2485102370, 2486637980, 2494555667, 2501863703, 2505498216, 2524525408, 2529525448, 2530261920, 2536337553, 2537661934, 2538921338, 2571007729, 2574345023, 2574712718, 2585562344, 2591399745, 2592263213, 2603054092, 2605478534, 2606477809, 2617652579, 2618759617, 2639210665, 2647446480, 2647957707, 2653508800, 2656692994, 2670029068, 2672653014, 2673332276, 2674379449, 2685404203, 2694795102, 2698927153, 2704617723, 2721921642, 2731861041, 2741706427, 2745721641, 2751865629, 2753775152, 2754042267, 2759153989, 2765319404, 2768589965, 2776516583, 2780442150, 2781637269, 2786199406, 2797512290, 2807749984, 2812027725, 2816414470, 2817193124, 2819779196]
  | 6, 7 => [2821019152, 2848881217, 2849681647, 2857083486, 2861561082, 2878465776, 2892289913, 2902984403, 2910595408, 2912843393, 2927233016, 2929176804, 2932627759, 2936677454, 2949761083, 2951124619, 2956663903, 2957262354, 2965211141, 2969439005, 2975378703, 2976649317, 2979265795, 2979318995, 2989382979, 3008766217, 3010061557, 3012622401, 3021089506, 3021945955, 3035951560, 3044722861, 3047799563, 3055057792, 3055513281, 3057558300, 3068096017, 3073378479, 3074373853, 3076400827, 3080436173, 3084221929, 3090800194, 3095871158, 3100109237, 3119297704, 3125947725, 3134935636, 3137534513, 3142665988, 3150385978, 3156864797, 3161980195, 3164629907, 3166952712, 3168555991, 3180134376, 3194097292, 3200646226, 3203298022, 3223876062, 3230336583, 3230383748, 3234084826]
  | 6, 8 => [3242429947, 3254925828, 3273952003, 3278420802, 3286857729, 3288777718, 3290721189, 3297931501, 3300413778, 3302263209, 3303371185, 3304160290, 3307348318, 3309035304, 3314936735, 3317278144, 3318368312, 3323832575, 3325049239, 3328288939, 3330985936, 3338286124, 3344498683, 3350817190, 3358947909, 3365249943, 3369081747, 3369260345, 3369730844, 3370070825, 3372055687, 3374883663, 3389069650, 3390515501, 3393988593, 3398546842, 3413915938, 3426830434, 3440803924, 3440999633, 3443188090, 3443663779, 3445994820, 3446026334, 3452484146, 3463144861, 3465399792, 3465918505, 3501313248, 3514816164, 3525889666, 3535163922, 3536540286, 3536978166, 3549222230, 3552953490, 3560605343, 3572376626, 3572656433, 3574074235, 3574944438, 3576857759, 3580174953, 3581537885]
  | 6, 9 => [3581578636, 3583983256, 3584717156, 3593659238, 3604242211, 3604581758, 3619086583, 3622928026, 3623587879, 3628180907, 3629213686, 3629985775, 3632571847, 3636218919, 3641200466, 3649227003, 3667215576, 3669033881, 3676812747, 3699000858, 3699708449, 3704543977, 3717183903, 3720771848, 3759202234, 3767161361, 3777178193, 3779501534, 3783062442, 3785037645, 3793479393, 3801234845, 3818672852, 3821468265, 3825577003, 3825754790, 3844190663, 3844491496, 3846371387, 3847171850, 3849474490, 3853411796, 3857822470, 3868422034, 3872010744, 3892147519, 3892797919, 3893664645, 3900406549, 3902820069, 3918802076, 3926344454, 3932255851, 3947628819, 3955585010, 3957512961, 3963737975, 3979756411, 3987729467, 3996770966, 3997366896, 4007700271, 4016019249, 4018933996]
  | 6, 10 => [4019568269, 4021185653, 4021843555, 4023674905, 4026703113, 4037481487, 4038466087, 4048031051, 4049396479, 4053333005, 4081613645, 4088189441, 4088288909, 4092462640, 4106319829, 4114761577, 4114794460, 4121766926, 4121827955, 4128138631, 4128655841, 4129971327, 4135279592, 4139105362, 4141081590, 4146184531, 4148086823, 4151389984, 4156833051, 4162061562, 4164129853, 4169189076, 4169557607, 4171115011, 4174693980, 4178122550, 4178939847, 4193313527, 4207916089, 4209989815, 4213429703, 4218537507, 4221688733, 4255456684, 4256103508, 4268732244, 4273689502, 4276564357, 4280237774, 4285247911, 4288273173, 4288673717]
  | 7, 0 => [15888078, 18728759, 24345992, 26987789, 34602878, 49675739, 52938053, 65368694, 67244109, 69641537, 88395254, 96499916, 103209105, 113815425, 114507636, 117467257, 122949384, 124343378, 124623562, 126167642, 126929450, 128157958, 141664184, 147532341, 151487117, 153618667, 158349091, 172627977, 173093857, 178220035, 193707883, 200137197, 201596587, 203668093, 211091698, 215129451, 215635783, 217503319, 220999209, 223107883, 229876540, 230076003, 232912927, 240332310, 244418457, 248591340, 260615918, 276011657, 277489197, 278497755, 279926553, 283100237, 285329909, 285658567, 308987726, 310474733, 312489638, 313866053, 315075710, 330594466, 336452658, 337612765, 340022801, 343115720]
  | 7, 1 => [343235239, 358287111, 362501798, 377404445, 379245788, 379542745, 384640077, 385836974, 386118541, 390161543, 390210111, 393476373, 394274821, 396076392, 402871904, 403275711, 409447700, 412239550, 414813216, 414980270, 418208776, 420975927, 424478644, 426321599, 426935075, 428076891, 431054440, 441537935, 443281396, 450093946, 463144675, 471495465, 478111246, 479014191, 482470484, 487350565, 488829669, 490915342, 497088699, 497271417, 499068537, 514769598, 514949316, 517555025, 522774654, 525360726, 541395125, 545634927, 557203820, 558573377, 564724284, 569642208, 582193466, 586331024, 601135212, 603721284, 604198573, 605690343, 609054823, 612583922, 613560727, 616185558, 616857948, 616970667]
  | 7, 2 => [619829518, 620927907, 625424283, 630547737, 635439193, 646851788, 650595334, 652073927, 663915210, 668548608, 681950388, 691921285, 703151383, 708025897, 714914046, 715739208, 718449076, 718810019, 726890824, 748523678, 757818551, 761758381, 767238478, 786823227, 789939176, 804331818, 806173161, 809840366, 813268335, 816937499, 823585453, 828313034, 833817980, 834875075, 847027834, 851053507, 852061470, 853248972, 868272384, 870858456, 884778126, 884839139, 900215609, 903553939, 908107285, 912375589, 928789132, 929714025, 933803643, 957591132, 958163381, 959058457, 961911855, 969497584, 974825154, 975772094, 983358746, 997642556, 1012715665, 1014616834, 1015735837, 1021852466, 1023954151, 1031478842]
  | 7, 3 => [1033689581, 1033870469, 1052192659, 1062346486, 1063533988, 1070744300, 1071161135, 1082999814, 1085919224, 1089875935, 1090346121, 1092462007, 1092977392, 1095525193, 1098253483, 1112231027, 1118308862, 1122845711, 1124562954, 1137379112, 1137692706, 1140707044, 1141894546, 1151156702, 1152051298, 1161947208, 1180662008, 1187880016, 1190392278, 1202635067, 1206215191, 1218645832, 1239406105, 1243974597, 1251184909, 1259161172, 1261880480, 1262735264, 1294879721, 1294941322, 1322335155, 1325525372, 1334153338, 1338373294, 1340959366, 1346543029, 1352465118, 1352633507, 1354391435, 1354873725, 1360114564, 1364368836, 1365534265, 1371257717, 1379368199, 1382362581, 1383023963, 1388763899, 1389632404, 1393609448, 1395339695, 1401868478, 1407844216, 1427429930]
  | 7, 4 => [1427552365, 1429159367, 1432254474, 1441243350, 1442694525, 1445483168, 1448069240, 1450262265, 1472488264, 1483025981, 1485250011, 1488780579, 1510954673, 1514439297, 1519454901, 1520055138, 1521855409, 1528258592, 1534832044, 1535810388, 1536269241, 1540198349, 1550616279, 1576910159, 1581718115, 1583485955, 1589472327, 1592536356, 1600971750, 1609973490, 1614170946, 1615576190, 1620467707, 1629447767, 1634170245, 1637837381, 1638977165, 1645047693, 1645370091, 1661166540, 1668376852, 1675102575, 1675632868, 1677688647, 1680914525, 1689983592, 1693310997, 1704341071, 1711850515, 1716197939, 1730325760, 1738219807, 1738762539, 1739527098, 1742958274, 1749735786, 1751130614, 1761133838, 1765888648, 1767039705, 1771065033, 1771671555, 1780513070, 1787195175]
  | 7, 5 => [1792361078, 1793770971, 1794850562, 1799160330, 1811278886, 1811450945, 1811614713, 1821171618, 1821825746, 1823757625, 1825861206, 1830215474, 1849469109, 1856073477, 1865555733, 1872131529, 1877945126, 1881308118, 1887574376, 1893999280, 1897137144, 1902321511, 1904221764, 1910766369, 1919375931, 1920515616, 1928694828, 1937325348, 1939811129, 1940161594, 1947506779, 1949047555, 1952023987, 1956578983, 1960953679, 1966068865, 1967649499, 1973630727, 1983335111, 1985055000, 1987306590, 1991719495, 1994501532, 2000304972, 2027408113, 2038808727, 2046560246, 2046791657, 2056831077, 2059573237, 2059657480, 2062115976, 2068014985, 2071760816, 2072297464, 2073738936, 2082145540, 2084196869, 2102911669, 2109982659, 2127947388, 2132692905, 2133678589, 2139268701]
  | 7, 6 => [2149333731, 2152590925, 2159117602, 2164671740, 2165470981, 2166944755, 2167452491, 2171358936, 2174942141, 2178057987, 2186198390, 2197591606, 2204938662, 2214674407, 2237428356, 2243153073, 2244959043, 2245739145, 2249936261, 2260412278, 2273265420, 2275952164, 2276189554, 2292430556, 2294545285, 2294872160, 2304629153, 2327958312, 2333939146, 2335581656, 2342157452, 2349565052, 2351409028, 2354296456, 2354816463, 2360872252, 2370120827, 2370791114, 2374247687, 2378145622, 2385582279, 2389345568, 2392962487, 2399752362, 2408911438, 2423657251, 2428583123, 2430518178, 2434517857, 2436773519, 2449464583, 2458518902, 2461877769, 2471695679, 2476765180, 2485206928, 2497434036, 2505337808, 2506813668, 2508909637, 2513148670, 2516148836, 2521810172, 2522908468]
  | 7, 7 => [2532645337, 2543066831, 2543089336, 2545139331, 2553935229, 2560545895, 2566746071, 2568804925, 2571007729, 2580829503, 2583875054, 2592134084, 2592938026, 2602793815, 2609369611, 2613740824, 2616019511, 2632091740, 2637928286, 2641459846, 2647058535, 2648396504, 2649464131, 2654268847, 2673298970, 2673332276, 2688138309, 2689563681, 2693589279, 2709903689, 2712226195, 2716479485, 2717180769, 2725419093, 2734995253, 2736788389, 2744118921, 2745978087, 2747186680, 2748569720, 2749118788, 2754248888, 2764646195, 2764692887, 2773378635, 2782724905, 2800393640, 2827522603, 2829904740, 2835204795, 2835786127, 2838372199, 2840817037, 2842415107, 2845638918, 2859182731, 2859531837, 2859669955, 2871756069, 2876624966, 2879886431, 2893125511, 2913565353, 2919773772]
  | 7, 8 => [2926572200, 2929701865, 2936677454, 2937915982, 2939523096, 2946098892, 2947271944, 2950921383, 2956027683, 2965211141, 2974448756, 2975378703, 2978189127, 2979932588, 2992556265, 3013190246, 3016226736, 3018812808, 3026557957, 3038619116, 3051420790, 3052700123, 3066303716, 3086574724, 3087452063, 3101375476, 3107012809, 3108029196, 3109856121, 3110781222, 3114556957, 3120300120, 3123850369, 3126062242, 3131060681, 3132387962, 3140678685, 3143591679, 3144108142, 3152457259, 3167241419, 3170981641, 3176046161, 3180702525, 3187268626, 3190570578, 3212177318, 3214159816, 3215139070, 3223767524, 3239802575, 3247096683, 3256188807, 3259157415, 3268703423, 3286597328, 3301745324, 3312725660, 3313651732, 3313850307, 3324626751, 3325355837, 3327628307, 3328974565]
  | 7, 9 => [3336347258, 3346881942, 3349919527, 3358947909, 3364037617, 3367683578, 3371766161, 3375357959, 3394803433, 3398197853, 3402306076, 3403213399, 3410089520, 3412675592, 3413689416, 3414707816, 3433418679, 3436004751, 3444758477, 3447303675, 3455025419, 3457058047, 3457611491, 3462657175, 3470454835, 3471098923, 3489008055, 3500875593, 3501996567, 3507573594, 3508068916, 3514149390, 3524204752, 3527322551, 3531031326, 3545811492, 3546239625, 3552183877, 3555798568, 3556986070, 3569767049, 3573889843, 3575242902, 3578026079, 3582949693, 3597909014, 3611928631, 3618015036, 3619801404, 3623735848, 3642156495, 3649227003, 3657588691, 3657858408, 3659245183, 3666494330, 3669425974, 3681844988, 3696958248, 3704543977, 3712281583, 3719177586, 3732688949, 3735949249]
  | 7, 10 => [3743089661, 3747380501, 3757913309, 3759202234, 3762468893, 3766172339, 3790642141, 3793234709, 3799386456, 3812699329, 3840829451, 3842840819, 3848821861, 3861088451, 3868298763, 3869530199, 3871595267, 3878754116, 3884733739, 3887789567, 3901931700, 3903448539, 3917970025, 3920218824, 3921185335, 3925260859, 3929462602, 3931964952, 3939374022, 3939449009, 3944514494, 3946867599, 3947890757, 3949661352, 3950848854, 3951462330, 3958088822, 3958627657, 3964331104, 3965231323, 3966121234, 3968198325, 3972990511, 3975408637, 3976457355, 3983111160, 3986720701, 3994597251, 4003086421, 4006322470, 4007823160, 4012808975, 4021658590, 4029262470, 4032476054, 4046558883, 4054817913, 4057779313, 4069083868, 4069284843, 4074520856, 4096673217, 4100206648, 4106782444]
  | 7, 11 => [4107966623, 4131289463, 4138732439, 4138872679, 4151945898, 4176462573, 4186763079, 4192012643, 4197817732, 4205028044, 4205975172, 4206586181, 4213429703, 4215027929, 4224689972, 4232988678, 4259055772, 4260668064, 4262059028, 4271257167, 4273689502, 4274960332, 4276564357, 4279382864, 4280647257, 4284819477, 4287223053]
  | 8, 0 => [377404445, 396658080, 425134097, 898597999, 1056098608, 1149982786, 1156558582, 1188648817, 1311835166, 1560379217, 1655218167, 1771065033, 2415487734, 2699134869, 3020376302, 3075069194, 3125256504, 3156022320, 3232317810, 3292250213, 3339244966, 3857892104, 3937681460, 3994207565, 4180529561, 4183115633, 4271315634]
  | _, _ => []
def S63_cvT : Nat → Nat → List (Nat × Nat)
  | 5, 0 => [(889721345, 0), (5, 0), (545024, 0), (807168, 0), (830305227520, 0), (1162641921, 0), (1684454249216, 0), (847468303104, 0), (1162363392, 0), (807168, 0), (540929, 0), (1360040450, 0), (9, 0), (933367386880, 0), (5, 0), (1, 0), (807168, 0), (1085701, 0), (1162363392, 0), (541590017, 0), (545024, 0), (9, 0), (1376539136, 0), (1359778305, 0), (790789, 0), (4, 0), (1, 0), (823560, 0), (847468335872, 0), (1359778305, 0), (1162641921, 0), (790788, 0), (807168, 0), (9, 0), (819458, 0), (1162641921, 0), (0, 0), (810287617, 0), (272892416, 0), (843874817, 0), (545024, 0), (823557, 0), (9, 0), (9, 0), (807168, 0), (893927936, 0), (558383616, 0), (790789, 0), (6, 0), (573697, 0), (819457, 0), (541590016, 0), (8, 0), (790789, 0), (823560, 0), (7, 0), (1359778306, 0), (790789, 0), (1207506576128, 0), (893649408, 0), (819458, 0), (1, 0), (1105200190210, 0), (1359778305, 0)]
  | 5, 1 => [(790788, 0), (1162641921, 0), (790789, 0), (4, 0), (932091831040, 0), (524545, 0), (573697, 0)]
  | 6, 0 => [(0, 0), (558383616, 0), (786689, 0), (4, 0), (810287618, 0), (843874818, 0), (573697, 0), (57600, 0), (819457, 0), (41217, 0), (5, 0), (819457, 0), (1393594882, 0), (9, 0), (3, 0), (8449, 0), (272892416, 0), (893911554, 0), (41217, 0), (843862528, 0), (1360040450, 0), (1359778306, 0), (545024, 0), (3, 0), (524545, 0), (573697, 0), (8462850, 0), (1162641922, 0), (893649408, 0), (1162641921, 0), (843874817, 0), (893649408, 0), (541590016, 0), (4, 0), (819457, 0), (1359778306, 0), (6, 0), (893927936, 0), (41217, 0), (8, 0), (810287618, 0), (1162363392, 0), (541590016, 0), (2, 0), (7, 0), (807168, 0), (4, 0), (1393594882, 0), (1, 0), (5, 0), (541590018, 0), (9, 0), (8449, 0), (8430080, 0), (6, 0), (893649408, 0), (8448, 0), (9, 0), (1112543746, 0), (5, 0), (1359778306, 0), (1162641922, 0), (4, 0), (57602, 0)]
  | 6, 1 => [(9, 0), (4, 0), (1359483392, 0), (9, 0), (5, 0), (4, 0), (819457, 0), (9, 0), (1376539136, 0), (893927936, 0), (1376522754, 0), (1359778306, 0), (272892416, 0), (3, 0), (1162613250, 0), (2, 0), (7, 0), (1162641922, 0), (41217, 0), (9, 0), (541590017, 0), (558383616, 0), (5, 0), (1376539136, 0), (4, 0), (1376539136, 0), (790784, 0), (541590017, 0), (1162609154, 0), (1162347010, 0), (1376834050, 0), (272892416, 0), (843874817, 0), (1393594882, 0), (541590018, 0), (1085701, 0), (2, 0), (24832, 0), (93098496, 0), (9, 0), (893411840, 0), (5, 0), (5, 0), (4, 0), (1129353730, 0), (1162347010, 0), (7, 0), (786689, 0), (7, 0), (1393594882, 0), (8430082, 0), (893927936, 0), (620814850, 0), (893927936, 0), (7, 0), (810287618, 0), (0, 0), (0, 0), (893649408, 0), (786689, 0), (4, 0), (893649408, 0), (1, 0), (1162641922, 0)]
  | 6, 2 => [(1162347010, 0), (790788, 0), (0, 0), (1393594882, 0), (843874818, 0), (7, 0), (893649408, 0), (6, 0), (843874818, 0), (1359778305, 0), (790789, 0), (1359483392, 0), (1, 0), (893649408, 0), (4, 0), (1360040450, 0), (1359778305, 0), (2, 0), (823557, 0), (1359778306, 0), (810287618, 0), (8, 0), (528640, 0), (524545, 0), (1376539136, 0), (3, 0), (2, 0), (625213952, 0), (24832, 0), (1085701, 0), (8448, 0), (6, 0), (1162641921, 0), (1162347010, 0), (5, 0), (558383616, 0), (5, 0), (540929, 0), (4, 0), (4, 0), (1376539136, 0), (6, 0), (9, 0), (810287618, 0), (4, 0), (819457, 0), (6, 0), (541590016, 0), (6, 0), (6, 0), (5, 0), (823557, 0), (2, 0), (5, 0), (7, 0), (8, 0), (823557, 0), (1, 0), (8, 0), (3, 0), (2, 0), (33025, 0), (5, 0), (1162363392, 0)]
  | 6, 3 => [(819457, 0), (819457, 0), (1, 0), (4, 0), (92803584, 0), (819458, 0), (819457, 0), (4, 0), (272892416, 0), (823553, 0), (4, 0), (819457, 0), (33025, 0), (1, 0), (1162641922, 0), (541590016, 0), (541590016, 0), (7, 0), (8446466, 0), (790789, 0), (6, 0), (4, 0), (541590018, 0), (810287618, 0), (893649408, 0), (3, 0), (540929, 0), (4, 0), (819457, 0), (2, 0), (2, 0), (528641, 0), (1359778306, 0), (790788, 0), (9, 0), (5, 0), (3, 0), (5, 0), (8, 0), (5, 0), (1079022082, 0), (524545, 0), (1, 0), (6, 0), (541590018, 0), (8, 0), (843874817, 0), (1162347010, 0), (5, 0), (5, 0), (57601, 0), (4, 0), (573697, 0), (4, 0), (843874818, 0), (540929, 0), (3, 0), (4, 0), (3, 0), (57601, 0), (893649408, 0), (819458, 0), (8450, 0), (893927936, 0)]
  | 6, 4 => [(5, 0), (1360040450, 0), (1162347010, 0), (1162363392, 0), (545024, 0), (33025, 0), (1162609154, 0), (541590017, 0), (5, 0), (83927552, 0), (1359778306, 0), (25223680, 0), (1162363392, 0), (790789, 0), (9, 0), (1, 0), (1, 0), (0, 0), (1376539136, 0), (624976384, 0), (1162641921, 0), (272892416, 0), (1162641922, 0), (8, 0), (1085701, 0), (810287617, 0), (3, 0), (1, 0), (8449, 0), (1360040450, 0), (93065728, 0), (541590017, 0), (810287618, 0), (541590016, 0), (1161863682, 0), (5, 0), (1085701, 0), (573697, 0), (272892416, 0), (1162363392, 0), (1359778306, 0), (4, 0), (4, 0), (4, 0), (893927936, 0), (893649408, 0), (893649408, 0), (807168, 0), (823557, 0), (620765698, 0), (7, 0), (5, 0), (1376539136, 0), (4, 0), (1162641921, 0), (5, 0), (893927936, 0), (5, 0), (7, 0), (823557, 0), (88105472, 0), (1162363392, 0), (540929, 0), (0, 0)]
  | 6, 5 => [(1, 0), (1162347010, 0), (893927936, 0), (3, 0), (7, 0), (893428226, 0), (5, 0), (545024, 0), (6, 0), (1360040450, 0), (1346912768, 0), (524545, 0), (5, 0), (893927936, 0), (8, 0), (893927936, 0), (1359778305, 0), (352330240, 0), (1162641922, 0), (5, 0), (843874818, 0), (4, 0), (7, 0), (554193408, 0), (9, 0), (540932, 0), (0, 0), (1376539136, 0), (786689, 0), (524545, 0), (8, 0), (1162641922, 0), (7, 0), (524544, 0), (0, 0), (3, 0), (57601, 0), (5, 0), (558383616, 0), (352330240, 0), (2, 0), (827068928, 0), (827068928, 0), (1162347010, 0), (42000896, 0), (6, 0), (1162363392, 0), (3, 0), (558383616, 0), (893911554, 0), (810287617, 0), (3, 0), (620765698, 0), (843874818, 0), (1359778306, 0), (524545, 0), (0, 0), (573697, 0), (3, 0), (524545, 0), (1359745536, 0), (6, 0), (1, 0), (24832, 0)]
  | 6, 6 => [(4, 0), (3, 0), (819457, 0), (1162347010, 0), (3, 0), (893927936, 0), (0, 0), (5, 0), (93065730, 0), (541590016, 0), (262400, 0), (819458, 0), (4, 0), (843874818, 0), (1376539136, 0), (4, 0), (1359778306, 0), (1360040450, 0), (893927936, 0), (1346912768, 0), (545024, 0), (1162363392, 0), (1376539136, 0), (541590016, 0), (819457, 0), (790785, 0), (541590018, 0), (1393594882, 0), (41217, 0), (810287618, 0), (3, 0), (0, 0), (3, 0), (819457, 0), (4, 0), (3, 0), (4, 0), (1360040450, 0), (1376539136, 0), (42017282, 0), (272892416, 0), (4, 0), (2, 0), (5, 0), (5, 0), (1376784898, 0), (573697, 0), (2, 0), (57601, 0), (823552, 0), (558383616, 0), (540932, 0), (4, 0), (807168, 0), (893927936, 0), (573697, 0), (541590016, 0), (843874818, 0), (1, 0), (2, 0), (810287618, 0), (7, 0), (1162363392, 0), (1162363392, 0)]
  | 6, 7 => [(41217, 0), (558383616, 0), (4, 0), (3, 0), (807168, 0), (819458, 0), (823557, 0), (1162347010, 0), (1162347010, 0), (272892416, 0), (25207296, 0), (1162363392, 0), (4, 0), (5, 0), (1360040450, 0), (1, 0), (57600, 0), (7, 0), (620765696, 0), (5, 0), (41216, 0), (1359778305, 0), (3, 0), (4, 0), (541590016, 0), (6, 0), (5, 0), (3, 0), (8, 0), (893915648, 0), (790789, 0), (5, 0), (5, 0), (3, 0), (545024, 0), (3, 0), (893649408, 0), (3, 0), (3, 0), (57601, 0), (4, 0), (541590016, 0), (843874818, 0), (1, 0), (7, 0), (790789, 0), (893649408, 0), (9, 0), (1162641922, 0), (1376539136, 0), (5, 0), (7, 0), (893649408, 0), (541590018, 0), (9, 0), (893649408, 0), (541590016, 0), (7, 0), (1162347010, 0), (893649408, 0), (807168, 0), (33025, 0), (3, 0), (541590018, 0)]
  | 6, 8 => [(58794498, 0), (893911552, 0), (5, 0), (7, 0), (8, 0), (272892416, 0), (823557, 0), (819457, 0), (1, 0), (8, 0), (2, 0), (5, 0), (1393594882, 0), (1162641921, 0), (8, 0), (790789, 0), (6, 0), (1162347010, 0), (88121858, 0), (1162641921, 0), (540928, 0), (4, 0), (8449, 0), (540929, 0), (3, 0), (1359778304, 0), (6, 0), (573697, 0), (541590018, 0), (540929, 0), (1102082, 0), (5, 0), (57601, 0), (786689, 0), (3, 0), (1360040450, 0), (5, 0), (1, 0), (2, 0), (93377026, 0), (0, 0), (1393594882, 0), (0, 0), (272892416, 0), (1, 0), (3, 0), (7, 0), (5, 0), (4, 0), (2, 0), (5, 0), (8446464, 0), (540932, 0), (49409, 0), (807168, 0), (541590018, 0), (24832, 0), (893649408, 0), (3, 0), (3, 0), (73986, 0), (3, 0), (540929, 0), (1359778306, 0)]
  | 6, 9 => [(893927936, 0), (1359778304, 0), (1162641922, 0), (57602, 0), (1376539136, 0), (625213952, 0), (2, 0), (0, 0), (5, 0), (843874817, 0), (4, 0), (1376539136, 0), (1376539136, 0), (4, 0), (1, 0), (4, 0), (893649408, 0), (8449, 0), (893411840, 0), (843874818, 0), (4, 0), (4, 0), (1359778306, 0), (1393594882, 0), (57601, 0), (8449, 0), (9, 0), (3, 0), (3, 0), (5, 0), (545024, 0), (819457, 0), (819457, 0), (0, 0), (4, 0), (558383616, 0), (3, 0), (810287617, 0), (42000898, 0), (4, 0), (1, 0), (1359778305, 0), (4, 0), (7, 0), (1360040450, 0), (5, 0), (558383616, 0), (893428225, 0), (1359778306, 0), (1162641922, 0), (790785, 0), (352363008, 0), (4, 0), (1359745536, 0), (1085701, 0), (893927936, 0), (8449, 0), (0, 0), (1162363392, 0), (3, 0), (5, 0), (893927936, 0), (1360040450, 0), (1393594882, 0)]
  | 6, 10 => [(0, 0), (558383616, 0), (790789, 0), (1, 0), (1, 0), (6, 0), (1162641922, 0), (9, 0), (9, 0), (4, 0), (1162363392, 0), (1162363392, 0), (790789, 0), (541590018, 0), (823557, 0), (893927936, 0), (624976384, 0), (5, 0), (573697, 0), (541590016, 0), (41216, 0), (807168, 0), (827101696, 0), (8413696, 0), (573697, 0), (810287618, 0), (819457, 0), (272892416, 0), (93327874, 0), (1360040450, 0), (0, 0), (7, 0), (1393594882, 0), (3, 0), (819457, 0), (810287617, 0), (272892416, 0), (3, 0), (541590018, 0), (3, 0), (893927936, 0), (8, 0), (1162641922, 0), (1347191298, 0), (5, 0), (558383616, 0), (3, 0), (786689, 0), (5, 0), (1360040450, 0), (8449, 0), (3, 0)]
  | 7, 0 => [(57600, 0), (4, 0), (1052930, 0), (1102082, 0), (41216, 0), (3, 0), (41216, 0), (57602, 0), (4, 0), (524544, 0), (3, 0), (8450, 0), (823552, 0), (262400, 0), (1, 0), (823554, 0), (57600, 0), (545024, 0), (4, 0), (786690, 0), (545024, 0), (790786, 0), (41216, 0), (1052930, 0), (41218, 0), (524544, 0), (790785, 0), (528642, 0), (8450, 0), (1085698, 0), (24832, 0), (528642, 0), (57601, 0), (3, 0), (4, 0), (823554, 0), (8448, 0), (5, 0), (528642, 0), (7, 0), (73986, 0), (41216, 0), (807168, 0), (4, 0), (5, 0), (57602, 0), (4, 0), (1052930, 0), (8, 0), (524546, 0), (266496, 0), (807168, 0), (819458, 0), (528640, 0), (24832, 0), (8448, 0), (524544, 0), (1085698, 0), (524544, 0), (8448, 0), (528642, 0), (0, 0), (540928, 0), (1, 0)]
  | 7, 1 => [(41218, 0), (262400, 0), (8448, 0), (57600, 0), (5, 0), (528640, 0), (5, 0), (262400, 0), (528640, 0), (807168, 0), (540928, 0), (8450, 0), (1, 0), (790784, 0), (24832, 0), (786690, 0), (24832, 0), (1, 0), (524546, 0), (266496, 0), (790786, 0), (819458, 0), (8448, 0), (8448, 0), (528640, 0), (5, 0), (8448, 0), (41218, 0), (24832, 0), (1, 0), (8450, 0), (1085698, 0), (57601, 0), (3, 0), (807168, 0), (5, 0), (5, 0), (790784, 0), (1085698, 0), (540928, 0), (57600, 0), (24832, 0), (41218, 0), (524544, 0), (266496, 0), (266496, 0), (790786, 0), (1102082, 0), (819457, 0), (4, 0), (41218, 0), (24832, 0), (528640, 0), (8450, 0), (262400, 0), (262400, 0), (819458, 0), (57602, 0), (4, 0), (790786, 0), (528642, 0), (823553, 0), (57602, 0), (7, 0)]
  | 7, 2 => [(24832, 0), (2, 0), (823552, 0), (1052930, 0), (823553, 0), (807168, 0), (41218, 0), (823552, 0), (823554, 0), (4, 0), (1102082, 0), (524546, 0), (5, 0), (3, 0), (3, 0), (8450, 0), (5, 0), (1, 0), (24832, 0), (73986, 0), (7, 0), (41216, 0), (57602, 0), (41217, 0), (528640, 0), (786689, 0), (3, 0), (528642, 0), (24832, 0), (1, 0), (786689, 0), (57600, 0), (41218, 0), (8448, 0), (41216, 0), (807168, 0), (786690, 0), (3, 0), (823552, 0), (823552, 0), (528640, 0), (73986, 0), (8449, 0), (57602, 0), (24832, 0), (545024, 0), (1, 0), (8448, 0), (41217, 0), (5, 0), (540928, 0), (1102082, 0), (540928, 0), (4, 0), (266496, 0), (5, 0), (1102082, 0), (819457, 0), (8450, 0), (528641, 0), (1085698, 0), (5, 0), (24832, 0), (1, 0)]
  | 7, 3 => [(3, 0), (528641, 0), (266496, 0), (528642, 0), (3, 0), (8449, 0), (57600, 0), (57602, 0), (823552, 0), (41216, 0), (2, 0), (41216, 0), (524545, 0), (807168, 0), (3, 0), (524545, 0), (5, 0), (819458, 0), (5, 0), (823554, 0), (41216, 0), (524546, 0), (3, 0), (545024, 0), (1085698, 0), (73986, 0), (57602, 0), (41216, 0), (0, 0), (540928, 0), (41216, 0), (57602, 0), (8, 0), (7, 0), (1, 0), (819458, 0), (24832, 0), (5, 0), (545024, 0), (41216, 0), (3, 0), (786690, 0), (3, 0), (807168, 0), (807168, 0), (524546, 0), (41218, 0), (0, 0), (8448, 0), (57601, 0), (1, 0), (4, 0), (3, 0), (3, 0), (1, 0), (41218, 0), (2, 0), (545024, 0), (790784, 0), (4, 0), (545024, 0), (57602, 0), (1102082, 0), (823554, 0)]
  | 7, 4 => [(3, 0), (1085698, 0), (24832, 0), (2, 0), (73986, 0), (540928, 0), (540928, 0), (3, 0), (3, 0), (524544, 0), (1, 0), (41218, 0), (5, 0), (8448, 0), (8449, 0), (5, 0), (1, 0), (5, 0), (790784, 0), (528642, 0), (819458, 0), (2, 0), (823554, 0), (524544, 0), (57601, 0), (524544, 0), (1, 0), (2, 0), (57601, 0), (4, 0), (524546, 0), (786690, 0), (3, 0), (57602, 0), (4, 0), (7, 0), (1, 0), (790785, 0), (3, 0), (5, 0), (41217, 0), (24832, 0), (8450, 0), (24832, 0), (1, 0), (8449, 0), (266496, 0), (5, 0), (4, 0), (3, 0), (8448, 0), (8450, 0), (786690, 0), (5, 0), (3, 0), (5, 0), (0, 0), (3, 0), (41218, 0), (5, 0), (0, 0), (262400, 0), (8448, 0), (266496, 0)]
  | 7, 5 => [(1, 0), (266496, 0), (1052930, 0), (545024, 0), (8450, 0), (4, 0), (1, 0), (57602, 0), (4, 0), (3, 0), (528642, 0), (1, 0), (1, 0), (1052930, 0), (262400, 0), (262400, 0), (1085698, 0), (1102082, 0), (8448, 0), (545024, 0), (819458, 0), (5, 0), (524546, 0), (790784, 0), (3, 0), (57602, 0), (528640, 0), (819457, 0), (57600, 0), (5, 0), (8449, 0), (528642, 0), (24832, 0), (819457, 0), (790784, 0), (1102082, 0), (4, 0), (8448, 0), (8, 0), (819458, 0), (524544, 0), (1052930, 0), (8450, 0), (41216, 0), (524546, 0), (823552, 0), (1, 0), (4, 0), (57602, 0), (1, 0), (3, 0), (524546, 0), (790784, 0), (1, 0), (3, 0), (1085698, 0), (524544, 0), (73986, 0), (57602, 0), (1, 0), (1, 0), (823552, 0), (8448, 0), (823552, 0)]
  | 7, 6 => [(790786, 0), (1, 0), (3, 0), (790784, 0), (5, 0), (41217, 0), (41216, 0), (1102082, 0), (1052930, 0), (524544, 0), (41217, 0), (266496, 0), (4, 0), (41218, 0), (524545, 0), (41216, 0), (1, 0), (41216, 0), (790786, 0), (41216, 0), (41218, 0), (262400, 0), (528641, 0), (266496, 0), (1102082, 0), (8450, 0), (528640, 0), (24832, 0), (57602, 0), (57600, 0), (57600, 0), (8448, 0), (1085698, 0), (41216, 0), (528640, 0), (41216, 0), (8, 0), (262400, 0), (73986, 0), (24832, 0), (790786, 0), (2, 0), (57602, 0), (8448, 0), (41218, 0), (7, 0), (5, 0), (8450, 0), (1, 0), (4, 0), (1, 0), (819458, 0), (528640, 0), (0, 0), (5, 0), (24832, 0), (73986, 0), (823554, 0), (8448, 0), (807168, 0), (8450, 0), (57602, 0), (790785, 0), (1102082, 0)]
  | 7, 7 => [(1, 0), (2, 0), (823552, 0), (41217, 0), (790784, 0), (4, 0), (8449, 0), (790786, 0), (5, 0), (3, 0), (5, 0), (41218, 0), (8448, 0), (807168, 0), (807168, 0), (8450, 0), (540928, 0), (0, 0), (823552, 0), (1085698, 0), (5, 0), (1052930, 0), (8450, 0), (823553, 0), (823553, 0), (5, 0), (41218, 0), (57601, 0), (1052930, 0), (540928, 0), (3, 0), (540928, 0), (786690, 0), (5, 0), (57601, 0), (528642, 0), (823554, 0), (57600, 0), (1, 0), (819458, 0), (1, 0), (57601, 0), (1085698, 0), (41216, 0), (790784, 0), (57602, 0), (73986, 0), (0, 0), (1052930, 0), (3, 0), (8448, 0), (8448, 0), (57600, 0), (786689, 0), (24832, 0), (0, 0), (41216, 0), (3, 0), (819458, 0), (5, 0), (41218, 0), (1085698, 0), (3, 0), (790786, 0)]
  | 7, 8 => [(8450, 0), (5, 0), (4, 0), (545024, 0), (24832, 0), (24832, 0), (4, 0), (2, 0), (1, 0), (4, 0), (57602, 0), (41216, 0), (41218, 0), (24832, 0), (8, 0), (807168, 0), (790784, 0), (790784, 0), (528642, 0), (3, 0), (24832, 0), (528641, 0), (545024, 0), (5, 0), (790786, 0), (41218, 0), (1052930, 0), (807168, 0), (819457, 0), (41218, 0), (7, 0), (540928, 0), (3, 0), (524544, 0), (524545, 0), (8450, 0), (41218, 0), (0, 0), (786690, 0), (819458, 0), (528640, 0), (0, 0), (786689, 0), (4, 0), (262400, 0), (24832, 0), (8448, 0), (4, 0), (540928, 0), (790786, 0), (5, 0), (41218, 0), (57602, 0), (823554, 0), (8450, 0), (3, 0), (5, 0), (8448, 0), (1085698, 0), (545024, 0), (807168, 0), (5, 0), (8449, 0), (0, 0)]
  | 7, 9 => [(266496, 0), (8449, 0), (24832, 0), (3, 0), (545024, 0), (5, 0), (41216, 0), (8450, 0), (823554, 0), (1, 0), (4, 0), (790786, 0), (528640, 0), (528640, 0), (41216, 0), (262400, 0), (24832, 0), (24832, 0), (24832, 0), (786690, 0), (8448, 0), (819458, 0), (8448, 0), (5, 0), (41217, 0), (545024, 0), (0, 0), (790786, 0), (524544, 0), (41216, 0), (1, 0), (41216, 0), (41218, 0), (1, 0), (823553, 0), (8450, 0), (57602, 0), (524544, 0), (1052930, 0), (3, 0), (5, 0), (5, 0), (3, 0), (823554, 0), (786690, 0), (524544, 0), (5, 0), (7, 0), (57601, 0), (5, 0), (2, 0), (4, 0), (528642, 0), (3, 0), (524544, 0), (524546, 0), (57602, 0), (823552, 0), (540928, 0), (4, 0), (266496, 0), (786689, 0), (1, 0), (524546, 0)]
  | 7, 10 => [(5, 0), (57602, 0), (4, 0), (4, 0), (266496, 0), (786690, 0), (262400, 0), (528642, 0), (5, 0), (2, 0), (262400, 0), (57601, 0), (8450, 0), (5, 0), (1, 0), (266496, 0), (524546, 0), (2, 0), (57600, 0), (41218, 0), (790785, 0), (41216, 0), (41216, 0), (807168, 0), (790785, 0), (41217, 0), (528641, 0), (8448, 0), (1, 0), (5, 0), (41217, 0), (8449, 0), (262400, 0), (790786, 0), (3, 0), (528640, 0), (4, 0), (1, 0), (0, 0), (262400, 0), (8449, 0), (5, 0), (41218, 0), (819457, 0), (528642, 0), (1, 0), (5, 0), (8450, 0), (1102082, 0), (8448, 0), (524545, 0), (41216, 0), (524544, 0), (1052930, 0), (2, 0), (6, 0), (524546, 0), (823552, 0), (786690, 0), (8, 0), (3, 0), (823554, 0), (8448, 0), (8448, 0)]
  | 7, 11 => [(823552, 0), (7, 0), (1102082, 0), (8450, 0), (807168, 0), (545024, 0), (790784, 0), (540928, 0), (5, 0), (41217, 0), (73986, 0), (1, 0), (4, 0), (823552, 0), (57602, 0), (823554, 0), (540928, 0), (57600, 0), (8450, 0), (823554, 0), (3, 0), (1, 0), (4, 0), (41216, 0), (790784, 0), (786690, 0), (790784, 0)]
  | 8, 0 => [(1, 0), (1, 0), (2, 0), (2, 0), (0, 0), (0, 0), (0, 0), (2, 0), (2, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (2, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (2, 0), (2, 0), (0, 0), (2, 0), (0, 0), (0, 0), (2, 0)]
  | _, _ => []
def S63_chAt (s i : Nat) : Nat := (S63_chT s (i / 64)).getD (i % 64) 0
def S63_cvAt (s i : Nat) : Nat :=
  let e := (S63_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 20 0 (S63_CN s)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 1 => checkCutEntry dom_d16_0 roots_d16_0 7 s ws hint
  | 2 => checkCutEntry dom_d32_0 roots_d32_0 8 s ws hint
  | 3 => checkCutEntry dom_d1_0 roots_d1_0 6 s ws hint
  | 4 => checkCutEntry dom_d8_0 roots_d8_0 6 s ws hint
  | 5 => checkCutEntry dom_d4_4 roots_d4_4 6 s ws hint
  | 6 => checkCutEntry dom_d4_0 roots_d4_0 5 s ws hint
  | 7 => checkCutEntry dom_d1_1 roots_d1_1 5 s ws hint
  | 8 => checkCutEntry dom_d8_8 roots_d8_8 5 s ws hint
  | 9 => checkCutEntry dom_d16_16 roots_d16_16 5 s ws hint
  | _ => false
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  decide (i < S63_CN s) && (S63_chAt s i == h) && S63_checkCutByIdx s ws (S63_cvAt s i)
def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws
theorem S63_cutHitH_sound {u ys} (h : S63_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · contradiction
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h
def S63_ori (zs : List Nat) : List Nat := zs
theorem S63_ori_ok {u ys} (h : RunD dom_63 S63_goalM u ys) : RunD dom_63 S63_goalM u (S63_ori ys) := h
def S63_Z (s : Nat) := bar dom_63 S63_goalM S63_pairsG S63_r1sG S63_r2sG S63_mpG S63_SD S63_SS S63_NN S63_htAt S63_idxH S63_ori 0 S63_pool6G S63_cutHitH s
theorem S63_z0 : ∀ i, 0 ≤ i → i < 0 → S63_Z 0 i = true := by omega
theorem S63_z1 : ∀ i, 0 ≤ i → i < 0 → S63_Z 1 i = true := by omega
theorem S63_z2 : ∀ i, 0 ≤ i → i < 0 → S63_Z 2 i = true := by omega
theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
theorem S63_z4 : ∀ i, 0 ≤ i → i < 0 → S63_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z5 : ∀ i, 0 ≤ i → i < 13 → S63_Z 5 i = true :=
  span_ok (by decide +kernel : span (S63_Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_0 : ∀ i, 0 ≤ i → i < 0 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_1 : ∀ i, 16 ≤ i → i < 16 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_2 : ∀ i, 32 ≤ i → i < 32 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_3 : ∀ i, 48 ≤ i → i < 48 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_4 : ∀ i, 64 ≤ i → i < 64 + 11 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 11 64 = true)
theorem S63_z6 : ∀ i, 0 ≤ i → i < 75 → S63_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z6_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z6_1 i (by omega) (by omega) else if h2 : i < 48 then S63_z6_2 i (by omega) (by omega) else if h3 : i < 64 then S63_z6_3 i (by omega) (by omega) else S63_z6_4 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_0 : ∀ i, 0 ≤ i → i < 0 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_1 : ∀ i, 16 ≤ i → i < 16 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_2 : ∀ i, 32 ≤ i → i < 32 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_3 : ∀ i, 48 ≤ i → i < 48 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_4 : ∀ i, 64 ≤ i → i < 64 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_5 : ∀ i, 80 ≤ i → i < 80 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_6 : ∀ i, 96 ≤ i → i < 96 + 6 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 6 96 = true)
theorem S63_z7 : ∀ i, 0 ≤ i → i < 102 → S63_Z 7 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z7_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z7_1 i (by omega) (by omega) else if h2 : i < 48 then S63_z7_2 i (by omega) (by omega) else if h3 : i < 64 then S63_z7_3 i (by omega) (by omega) else if h4 : i < 80 then S63_z7_4 i (by omega) (by omega) else if h5 : i < 96 then S63_z7_5 i (by omega) (by omega) else S63_z7_6 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8 : ∀ i, 0 ≤ i → i < 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z9 : ∀ i, 0 ≤ i → i < 1 → S63_Z 9 i = true :=
  span_ok (by decide +kernel : span (S63_Z 9) 1 0 = true)
theorem S63_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S63_NN s, S63_Z s i = true := by
  interval_cases s
  · exact fun i hi => S63_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z9 i (Nat.zero_le i) hi
def S63_RootG (s : Nat) : Bool :=
  scr dom_63 S63_goalM s S63_pool6G S63_xsM || S63_cutHit s (S63_ori S63_xsM) || found S63_SS S63_NN S63_idx s (S63_ori S63_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_rootChecked : span S63_RootG 5 5 = true := by decide +kernel
theorem S63_proper_failG : ∀ zs ∈ S63_xsM.sublists, zs ≠ S63_xsM → unorientedCov S63_pairsG zs = false := by decide +kernel
theorem S63_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 S63_goalM s S63_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok S63_rootChecked s hmin (by omega)
  unfold S63_RootG at hr
  rw [scr_no S63_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S63_cutHit_sound hcut (S63_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S63_SD_eq (by decide +kernel) S63_ori_ok S63_cutHitH_sound S63_checked s hs _ hf.1 (Run.perm hf.2 (S63_ori_ok h))
theorem S63_noCircuit : Lower dom_63 roots_63 goalT 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goalT := by
    have h0 : isConstB dom_63 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S63_xsM ∧ ws.Perm zs := by
    refine ⟨S63_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S63_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S63_xsM
  · subst heq; exact S63_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S63_pairsG (by decide +kernel) hrun'
    have hbad := S63_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_63 : Lower dom_63 roots_63 goalT 10 := S63_noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hT6 : ∀ r : Fin 64, goalT.testBit r.val = (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalT 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78627__k10_aux

theorem PEqualNP.Outside.V_meta_78627__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820326006912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78627__k10_aux.upper, PEqualNP.Outside.V_meta_78627__k10_aux.lower⟩
