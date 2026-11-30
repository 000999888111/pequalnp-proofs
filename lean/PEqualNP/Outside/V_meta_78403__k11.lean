import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78403__k11_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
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

def goalT : Nat := 18368187167637301416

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

def dom_d37_4 : Nat := 1347440720
def roots_d37_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd37_4_pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (12, 14), (12, 28), (20, 22), (20, 28)]
def Sd37_4_r1sG : List Nat := [6, 6, 12, 12, 20, 20]
def Sd37_4_r2sG : List Nat := [14, 22, 14, 28, 22, 28]
def Sd37_4_mpG : Nat := 2 ^ 6 - 1
def Sd37_4_pool6G : List Nat := []
def Sd37_4_xsM : List Nat := roots_d37_4.map (· &&& dom_d37_4)
def Sd37_4_goalM : Nat := goalT &&& dom_d37_4
def Sd37_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd37_4_dictT : Nat → List Nat
  | 0 => [1077952576, 1342197760, 1347420160]
  | _ => []
def Sd37_4_wireAt (i : Nat) : Nat := (Sd37_4_dictT (i / 64)).getD (i % 64) 0
def Sd37_4_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd37_4_SS (s j : Nat) : List Nat := ((Sd37_4_stT s (j / 64)).getD (j % 64) []).map Sd37_4_wireAt
def Sd37_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd37_4_SS s j).map (fun w => (w, projBit Sd37_4_r1sG w, projBit Sd37_4_r2sG w))
theorem Sd37_4_SD_eq (s j : Nat) :
    Sd37_4_SD s j = (Sd37_4_SS s j).map (fun w => (w, projBit Sd37_4_r1sG w, projBit Sd37_4_r2sG w)) := rfl
def Sd37_4_htT : Nat → Nat → List Nat
  | 2, 0 => [1883514664]
  | 3, 0 => [1883514664]
  | _, _ => []
def Sd37_4_htAt (s i : Nat) : Nat := (Sd37_4_htT s (i / 64)).getD (i % 64) 0
def Sd37_4_idxH (s h : Nat) : Nat := bsr (Sd37_4_htAt s) h 20 0 (Sd37_4_NN s)
def Sd37_4_idx (s : Nat) (zs : List Nat) : Nat := Sd37_4_idxH s (hk 0 zs)
def Sd37_4_CN : Nat → Nat
  | _ => 0
def Sd37_4_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd37_4_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd37_4_chAt (s i : Nat) : Nat := (Sd37_4_chT s (i / 64)).getD (i % 64) 0
def Sd37_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd37_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd37_4_cidxH (s h : Nat) : Nat := bsr (Sd37_4_chAt s) h 20 0 (Sd37_4_CN s)
def Sd37_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd37_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd37_4_cidxH s h
  decide (i < Sd37_4_CN s) && (Sd37_4_chAt s i == h) && Sd37_4_checkCutByIdx s ws (Sd37_4_cvAt s i)
def Sd37_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd37_4_cutHitH s (hk 0 ws) ws
theorem Sd37_4_cutHitH_sound {u ys} (h : Sd37_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d37_4 Sd37_4_goalM u ys := by
  unfold Sd37_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd37_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd37_4_cutHit_sound {u ys} (h : Sd37_4_cutHit u ys = true) : ¬ RunD dom_d37_4 Sd37_4_goalM u ys := Sd37_4_cutHitH_sound h
def Sd37_4_ori (zs : List Nat) : List Nat := zs
theorem Sd37_4_ori_ok {u ys} (h : RunD dom_d37_4 Sd37_4_goalM u ys) : RunD dom_d37_4 Sd37_4_goalM u (Sd37_4_ori ys) := h
def Sd37_4_Z (s : Nat) := bar dom_d37_4 Sd37_4_goalM Sd37_4_pairsG Sd37_4_r1sG Sd37_4_r2sG Sd37_4_mpG Sd37_4_SD Sd37_4_SS Sd37_4_NN Sd37_4_htAt Sd37_4_idxH Sd37_4_ori 0 Sd37_4_pool6G Sd37_4_cutHitH s
theorem Sd37_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd37_4_Z 0 i = true := by omega
theorem Sd37_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd37_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd37_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd37_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd37_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd37_4_Z 3) 1 0 = true)
theorem Sd37_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd37_4_NN s, Sd37_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd37_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_4_z3 i (Nat.zero_le i) hi
def Sd37_4_RootG (s : Nat) : Bool :=
  scr dom_d37_4 Sd37_4_goalM s Sd37_4_pool6G Sd37_4_xsM || Sd37_4_cutHit s (Sd37_4_ori Sd37_4_xsM) || found Sd37_4_SS Sd37_4_NN Sd37_4_idx s (Sd37_4_ori Sd37_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_4_rootChecked : span Sd37_4_RootG 2 2 = true := by decide +kernel
theorem Sd37_4_proper_failG : ∀ zs ∈ Sd37_4_xsM.sublists, zs ≠ Sd37_4_xsM → unorientedCov Sd37_4_pairsG zs = false := by decide +kernel
theorem Sd37_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d37_4 Sd37_4_goalM s Sd37_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd37_4_rootChecked s hmin (by omega)
  unfold Sd37_4_RootG at hr
  rw [scr_no Sd37_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd37_4_cutHit_sound hcut (Sd37_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd37_4_SD_eq (by decide +kernel) Sd37_4_ori_ok Sd37_4_cutHitH_sound Sd37_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd37_4_ori_ok h))
theorem Sd37_4_noCircuit : Lower dom_d37_4 roots_d37_4 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d37_4 goalT := by
    have h0 : isConstB dom_d37_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd37_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd37_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd37_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd37_4_xsM
  · subst heq; exact Sd37_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd37_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd37_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d37_4 : Lower dom_d37_4 roots_d37_4 goalT 4 := Sd37_4_noCircuit

def dom_d41_8 : Nat := 1426085120
def roots_d41_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd41_8_pairsG : List (Nat × Nat) := [(10, 14), (10, 26), (12, 14), (12, 28), (24, 26), (24, 28)]
def Sd41_8_r1sG : List Nat := [10, 10, 12, 12, 24, 24]
def Sd41_8_r2sG : List Nat := [14, 26, 14, 28, 26, 28]
def Sd41_8_mpG : Nat := 2 ^ 6 - 1
def Sd41_8_pool6G : List Nat := []
def Sd41_8_xsM : List Nat := roots_d41_8.map (· &&& dom_d41_8)
def Sd41_8_goalM : Nat := goalT &&& dom_d41_8
def Sd41_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd41_8_dictT : Nat → List Nat
  | 0 => [1140868096, 1342197760, 1426063360]
  | _ => []
def Sd41_8_wireAt (i : Nat) : Nat := (Sd41_8_dictT (i / 64)).getD (i % 64) 0
def Sd41_8_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd41_8_SS (s j : Nat) : List Nat := ((Sd41_8_stT s (j / 64)).getD (j % 64) []).map Sd41_8_wireAt
def Sd41_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd41_8_SS s j).map (fun w => (w, projBit Sd41_8_r1sG w, projBit Sd41_8_r2sG w))
theorem Sd41_8_SD_eq (s j : Nat) :
    Sd41_8_SD s j = (Sd41_8_SS s j).map (fun w => (w, projBit Sd41_8_r1sG w, projBit Sd41_8_r2sG w)) := rfl
def Sd41_8_htT : Nat → Nat → List Nat
  | 2, 0 => [3910596297]
  | 3, 0 => [3910596297]
  | _, _ => []
def Sd41_8_htAt (s i : Nat) : Nat := (Sd41_8_htT s (i / 64)).getD (i % 64) 0
def Sd41_8_idxH (s h : Nat) : Nat := bsr (Sd41_8_htAt s) h 20 0 (Sd41_8_NN s)
def Sd41_8_idx (s : Nat) (zs : List Nat) : Nat := Sd41_8_idxH s (hk 0 zs)
def Sd41_8_CN : Nat → Nat
  | _ => 0
def Sd41_8_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd41_8_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd41_8_chAt (s i : Nat) : Nat := (Sd41_8_chT s (i / 64)).getD (i % 64) 0
def Sd41_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd41_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd41_8_cidxH (s h : Nat) : Nat := bsr (Sd41_8_chAt s) h 20 0 (Sd41_8_CN s)
def Sd41_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd41_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd41_8_cidxH s h
  decide (i < Sd41_8_CN s) && (Sd41_8_chAt s i == h) && Sd41_8_checkCutByIdx s ws (Sd41_8_cvAt s i)
def Sd41_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd41_8_cutHitH s (hk 0 ws) ws
theorem Sd41_8_cutHitH_sound {u ys} (h : Sd41_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d41_8 Sd41_8_goalM u ys := by
  unfold Sd41_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd41_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd41_8_cutHit_sound {u ys} (h : Sd41_8_cutHit u ys = true) : ¬ RunD dom_d41_8 Sd41_8_goalM u ys := Sd41_8_cutHitH_sound h
def Sd41_8_ori (zs : List Nat) : List Nat := zs
theorem Sd41_8_ori_ok {u ys} (h : RunD dom_d41_8 Sd41_8_goalM u ys) : RunD dom_d41_8 Sd41_8_goalM u (Sd41_8_ori ys) := h
def Sd41_8_Z (s : Nat) := bar dom_d41_8 Sd41_8_goalM Sd41_8_pairsG Sd41_8_r1sG Sd41_8_r2sG Sd41_8_mpG Sd41_8_SD Sd41_8_SS Sd41_8_NN Sd41_8_htAt Sd41_8_idxH Sd41_8_ori 0 Sd41_8_pool6G Sd41_8_cutHitH s
theorem Sd41_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd41_8_Z 0 i = true := by omega
theorem Sd41_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd41_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd41_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd41_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd41_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd41_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd41_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd41_8_Z 3) 1 0 = true)
theorem Sd41_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd41_8_NN s, Sd41_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd41_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_8_z3 i (Nat.zero_le i) hi
def Sd41_8_RootG (s : Nat) : Bool :=
  scr dom_d41_8 Sd41_8_goalM s Sd41_8_pool6G Sd41_8_xsM || Sd41_8_cutHit s (Sd41_8_ori Sd41_8_xsM) || found Sd41_8_SS Sd41_8_NN Sd41_8_idx s (Sd41_8_ori Sd41_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd41_8_rootChecked : span Sd41_8_RootG 2 2 = true := by decide +kernel
theorem Sd41_8_proper_failG : ∀ zs ∈ Sd41_8_xsM.sublists, zs ≠ Sd41_8_xsM → unorientedCov Sd41_8_pairsG zs = false := by decide +kernel
theorem Sd41_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d41_8 Sd41_8_goalM s Sd41_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd41_8_rootChecked s hmin (by omega)
  unfold Sd41_8_RootG at hr
  rw [scr_no Sd41_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd41_8_cutHit_sound hcut (Sd41_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd41_8_SD_eq (by decide +kernel) Sd41_8_ori_ok Sd41_8_cutHitH_sound Sd41_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd41_8_ori_ok h))
theorem Sd41_8_noCircuit : Lower dom_d41_8 roots_d41_8 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d41_8 goalT := by
    have h0 : isConstB dom_d41_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd41_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd41_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd41_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd41_8_xsM
  · subst heq; exact Sd41_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd41_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd41_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d41_8 : Lower dom_d41_8 roots_d41_8 goalT 4 := Sd41_8_noCircuit

def dom_d49_16 : Nat := 1431633920
def roots_d49_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def Sd49_16_pairsG : List (Nat × Nat) := [(18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def Sd49_16_r1sG : List Nat := [18, 18, 20, 20, 24, 24]
def Sd49_16_r2sG : List Nat := [22, 26, 22, 28, 26, 28]
def Sd49_16_mpG : Nat := 2 ^ 6 - 1
def Sd49_16_pool6G : List Nat := []
def Sd49_16_xsM : List Nat := roots_d49_16.map (· &&& dom_d49_16)
def Sd49_16_goalM : Nat := goalT &&& dom_d49_16
def Sd49_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd49_16_dictT : Nat → List Nat
  | 0 => [1145307136, 1347420160, 1426063360]
  | _ => []
def Sd49_16_wireAt (i : Nat) : Nat := (Sd49_16_dictT (i / 64)).getD (i % 64) 0
def Sd49_16_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd49_16_SS (s j : Nat) : List Nat := ((Sd49_16_stT s (j / 64)).getD (j % 64) []).map Sd49_16_wireAt
def Sd49_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd49_16_SS s j).map (fun w => (w, projBit Sd49_16_r1sG w, projBit Sd49_16_r2sG w))
theorem Sd49_16_SD_eq (s j : Nat) :
    Sd49_16_SD s j = (Sd49_16_SS s j).map (fun w => (w, projBit Sd49_16_r1sG w, projBit Sd49_16_r2sG w)) := rfl
def Sd49_16_htT : Nat → Nat → List Nat
  | 2, 0 => [2715951541]
  | 3, 0 => [2715951541]
  | _, _ => []
def Sd49_16_htAt (s i : Nat) : Nat := (Sd49_16_htT s (i / 64)).getD (i % 64) 0
def Sd49_16_idxH (s h : Nat) : Nat := bsr (Sd49_16_htAt s) h 20 0 (Sd49_16_NN s)
def Sd49_16_idx (s : Nat) (zs : List Nat) : Nat := Sd49_16_idxH s (hk 0 zs)
def Sd49_16_CN : Nat → Nat
  | _ => 0
def Sd49_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd49_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd49_16_chAt (s i : Nat) : Nat := (Sd49_16_chT s (i / 64)).getD (i % 64) 0
def Sd49_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd49_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd49_16_cidxH (s h : Nat) : Nat := bsr (Sd49_16_chAt s) h 20 0 (Sd49_16_CN s)
def Sd49_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd49_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd49_16_cidxH s h
  decide (i < Sd49_16_CN s) && (Sd49_16_chAt s i == h) && Sd49_16_checkCutByIdx s ws (Sd49_16_cvAt s i)
def Sd49_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd49_16_cutHitH s (hk 0 ws) ws
theorem Sd49_16_cutHitH_sound {u ys} (h : Sd49_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d49_16 Sd49_16_goalM u ys := by
  unfold Sd49_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd49_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd49_16_cutHit_sound {u ys} (h : Sd49_16_cutHit u ys = true) : ¬ RunD dom_d49_16 Sd49_16_goalM u ys := Sd49_16_cutHitH_sound h
def Sd49_16_ori (zs : List Nat) : List Nat := zs
theorem Sd49_16_ori_ok {u ys} (h : RunD dom_d49_16 Sd49_16_goalM u ys) : RunD dom_d49_16 Sd49_16_goalM u (Sd49_16_ori ys) := h
def Sd49_16_Z (s : Nat) := bar dom_d49_16 Sd49_16_goalM Sd49_16_pairsG Sd49_16_r1sG Sd49_16_r2sG Sd49_16_mpG Sd49_16_SD Sd49_16_SS Sd49_16_NN Sd49_16_htAt Sd49_16_idxH Sd49_16_ori 0 Sd49_16_pool6G Sd49_16_cutHitH s
theorem Sd49_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd49_16_Z 0 i = true := by omega
theorem Sd49_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd49_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd49_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd49_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd49_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd49_16_Z 3) 1 0 = true)
theorem Sd49_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd49_16_NN s, Sd49_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd49_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_16_z3 i (Nat.zero_le i) hi
def Sd49_16_RootG (s : Nat) : Bool :=
  scr dom_d49_16 Sd49_16_goalM s Sd49_16_pool6G Sd49_16_xsM || Sd49_16_cutHit s (Sd49_16_ori Sd49_16_xsM) || found Sd49_16_SS Sd49_16_NN Sd49_16_idx s (Sd49_16_ori Sd49_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_16_rootChecked : span Sd49_16_RootG 2 2 = true := by decide +kernel
theorem Sd49_16_proper_failG : ∀ zs ∈ Sd49_16_xsM.sublists, zs ≠ Sd49_16_xsM → unorientedCov Sd49_16_pairsG zs = false := by decide +kernel
theorem Sd49_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d49_16 Sd49_16_goalM s Sd49_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd49_16_rootChecked s hmin (by omega)
  unfold Sd49_16_RootG at hr
  rw [scr_no Sd49_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd49_16_cutHit_sound hcut (Sd49_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd49_16_SD_eq (by decide +kernel) Sd49_16_ori_ok Sd49_16_cutHitH_sound Sd49_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd49_16_ori_ok h))
theorem Sd49_16_noCircuit : Lower dom_d49_16 roots_d49_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d49_16 goalT := by
    have h0 : isConstB dom_d49_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd49_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd49_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd49_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd49_16_xsM
  · subst heq; exact Sd49_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd49_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd49_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d49_16 : Lower dom_d49_16 roots_d49_16 goalT 4 := Sd49_16_noCircuit

def dom_d33_0 : Nat := 1431655765
def roots_d33_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd33_0_pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (12, 28), (18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def Sd33_0_r1sG : List Nat := [6, 6, 10, 10, 12, 12, 18, 18, 20, 20, 24, 24]
def Sd33_0_r2sG : List Nat := [14, 22, 14, 26, 14, 28, 22, 26, 22, 28, 26, 28]
def Sd33_0_mpG : Nat := 2 ^ 12 - 1
def Sd33_0_pool6G : List Nat := []
def Sd33_0_xsM : List Nat := roots_d33_0.map (· &&& dom_d33_0)
def Sd33_0_goalM : Nat := goalT &&& dom_d33_0
def Sd33_0_NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def Sd33_0_dictT : Nat → List Nat
  | 0 => [1145324612, 1342197760, 1347420160, 1426063360, 1077952576, 1145307136, 1426085120, 1140868096, 1347440720, 1431633920, 21845, 84215045, 89458005, 1077936128, 286331153, 5592405, 5570645, 353703189, 290787669, 286348629, 84235605, 1140850688, 1342177280, 1073758208]
  | _ => []
def Sd33_0_wireAt (i : Nat) : Nat := (Sd33_0_dictT (i / 64)).getD (i % 64) 0
def Sd33_0_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 2, 6], [7, 5, 8, 3], [4, 7, 1, 9]]
  | 4, 0 => [[0, 1, 8, 3, 9], [10, 11, 0, 6], [12, 0, 8, 6, 9], [13, 0, 8, 6, 9], [10, 14, 8, 6], [15, 0, 8, 6, 9], [5, 0, 2, 8, 6], [10, 16, 0, 8], [4, 5, 8, 6, 9], [4, 7, 8, 6, 9], [17, 0, 8, 6, 9], [11, 14, 6, 9], [18, 0, 8, 6, 9], [4, 0, 2, 6, 9], [5, 0, 8, 3, 6], [0, 2, 8, 3, 6], [7, 5, 8, 6, 9], [19, 0, 8, 6, 9], [7, 0, 1, 8, 9], [16, 11, 0, 9], [20, 0, 8, 6, 9], [21, 0, 8, 6, 9], [0, 22, 8, 6, 9], [7, 0, 8, 3, 9], [16, 14, 8, 9], [23, 0, 8, 6, 9], [4, 0, 1, 6, 9], [0, 1, 2, 6, 9]]
  | 5, 0 => [[4, 0, 8, 6, 9], [5, 0, 8, 6, 9], [0, 2, 8, 6, 9], [7, 0, 8, 6, 9], [10, 0, 8, 6], [0, 1, 8, 6, 9], [0, 8, 3, 6, 9], [11, 0, 6, 9], [14, 8, 6, 9], [0, 8, 6, 9], [16, 0, 8, 9]]
  | 6, 0 => [[0, 8, 6, 9]]
  | _, _ => []
def Sd33_0_SS (s j : Nat) : List Nat := ((Sd33_0_stT s (j / 64)).getD (j % 64) []).map Sd33_0_wireAt
def Sd33_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_0_SS s j).map (fun w => (w, projBit Sd33_0_r1sG w, projBit Sd33_0_r2sG w))
theorem Sd33_0_SD_eq (s j : Nat) :
    Sd33_0_SD s j = (Sd33_0_SS s j).map (fun w => (w, projBit Sd33_0_r1sG w, projBit Sd33_0_r2sG w)) := rfl
def Sd33_0_htT : Nat → Nat → List Nat
  | 3, 0 => [12611073, 2151909681, 2864000002, 3911296435]
  | 4, 0 => [88322324, 609426718, 787026889, 984673621, 1060648214, 1275955154, 1277909581, 1671936539, 2227620932, 2357125355, 2374676623, 2487138905, 2638575466, 2732540708, 2750384608, 2753407289, 2782227538, 2818693408, 3037296335, 3098427230, 3240555581, 3358200871, 3398129238, 3444631029, 3549648726, 3567290173, 3797681041, 4225805905]
  | 5, 0 => [906951930, 1332054113, 1335076794, 1461558536, 1482912310, 2400217127, 2807551821, 2909403001, 3360624497, 3782888593, 3971912822]
  | 6, 0 => [3782888593]
  | _, _ => []
def Sd33_0_htAt (s i : Nat) : Nat := (Sd33_0_htT s (i / 64)).getD (i % 64) 0
def Sd33_0_idxH (s h : Nat) : Nat := bsr (Sd33_0_htAt s) h 20 0 (Sd33_0_NN s)
def Sd33_0_idx (s : Nat) (zs : List Nat) : Nat := Sd33_0_idxH s (hk 0 zs)
def Sd33_0_CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def Sd33_0_chT : Nat → Nat → List Nat
  | 2, 0 => [211033756, 296108844, 686860553, 952810659, 1035012621, 1069268828, 1334621341, 1358011133, 1722443226, 3180148165, 3482196136, 3797914109]
  | 3, 0 => [55296178, 182493450, 247976001, 484011033, 518227236, 667378773, 700841558, 762571804, 824862488, 848443126, 892744050, 896556333, 898183627, 919344987, 987496364, 1006045408, 1028521910, 1424264763, 1478913399, 1479982852, 1482106805, 1513949735, 1560587118, 1615643648, 1846267684, 1999866867, 2159084379, 2219519821, 2347375177, 2583216488, 2913766242, 2951829972, 3070544681, 3368580742, 3716141645, 3760779192, 3782888593, 3860457018, 4075417557, 4213098819, 4235424148]
  | 4, 0 => [66300446, 419847484, 441414203, 589764260, 604913299, 646931473, 743090024, 906951930, 921128949, 972267584, 1002901413, 1013503557, 1332054113, 1335076794, 1346697272, 1400334341, 1461558536, 1473375077, 1478814654, 1482912310, 1499976014, 1526550158, 1640165552, 1756405515, 1967600475, 2163629366, 2299064864, 2339459444, 2400217127, 2658927739, 2800150848, 2807551821, 2904201442, 2909403001, 2930969720, 2976723583, 2988772217, 3160643700, 3173064964, 3194631683, 3360624497, 3384212339, 3696528778, 3740364539, 3746841624, 3761931258, 3782888593, 3816075790, 3884088311, 3971912822, 4121808754]
  | 5, 0 => [646931473, 921128949, 1013503557, 1526550158, 2299064864, 2930969720, 3160643700, 3384212339, 3816075790, 3884088311]
  | _, _ => []
def Sd33_0_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]
  | 3, 0 => [(0, 0), (0, 0), (2, 0), (0, 0), (2, 0), (3, 0), (0, 0), (1, 0), (3, 0), (0, 0), (0, 0), (1, 0), (3, 0), (3, 0), (2, 0), (2, 0), (1, 0), (3, 0), (1, 0), (1, 0), (2, 0), (2, 0), (3, 0), (0, 0), (1, 0), (3, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (2, 0), (0, 0), (2, 0), (0, 0), (0, 0), (2, 0), (1, 0), (1, 0), (0, 0)]
  | 4, 0 => [(0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (3, 0), (0, 0), (2, 0), (1, 0), (2, 0), (2, 0), (0, 0), (1, 0), (1, 0), (2, 0), (0, 0), (0, 0), (3, 0), (3, 0), (3, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (1, 0), (0, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (1, 0), (0, 0), (1, 0), (0, 0), (2, 0), (0, 0)]
  | 5, 0 => [(0, 0), (2, 0), (2, 0), (0, 0), (0, 0), (1, 0), (1, 0), (3, 0), (1, 0), (0, 0)]
  | _, _ => []
def Sd33_0_chAt (s i : Nat) : Nat := (Sd33_0_chT s (i / 64)).getD (i % 64) 0
def Sd33_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd33_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_0_cidxH (s h : Nat) : Nat := bsr (Sd33_0_chAt s) h 20 0 (Sd33_0_CN s)
def Sd33_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_2 roots_d35_2 4 s ws hint
  | 1 => checkCutEntry dom_d37_4 roots_d37_4 4 s ws hint
  | 2 => checkCutEntry dom_d41_8 roots_d41_8 4 s ws hint
  | 3 => checkCutEntry dom_d49_16 roots_d49_16 4 s ws hint
  | _ => false
def Sd33_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd33_0_cidxH s h
  decide (i < Sd33_0_CN s) && (Sd33_0_chAt s i == h) && Sd33_0_checkCutByIdx s ws (Sd33_0_cvAt s i)
def Sd33_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_0_cutHitH s (hk 0 ws) ws
theorem Sd33_0_cutHitH_sound {u ys} (h : Sd33_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_0 Sd33_0_goalM u ys := by
  unfold Sd33_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd33_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_16 _ hc
  · contradiction
theorem Sd33_0_cutHit_sound {u ys} (h : Sd33_0_cutHit u ys = true) : ¬ RunD dom_d33_0 Sd33_0_goalM u ys := Sd33_0_cutHitH_sound h
def Sd33_0_ori (zs : List Nat) : List Nat := zs
theorem Sd33_0_ori_ok {u ys} (h : RunD dom_d33_0 Sd33_0_goalM u ys) : RunD dom_d33_0 Sd33_0_goalM u (Sd33_0_ori ys) := h
def Sd33_0_Z (s : Nat) := bar dom_d33_0 Sd33_0_goalM Sd33_0_pairsG Sd33_0_r1sG Sd33_0_r2sG Sd33_0_mpG Sd33_0_SD Sd33_0_SS Sd33_0_NN Sd33_0_htAt Sd33_0_idxH Sd33_0_ori 0 Sd33_0_pool6G Sd33_0_cutHitH s
theorem Sd33_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 0 i = true := by omega
theorem Sd33_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 1 i = true := by omega
theorem Sd33_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z3 : ∀ i, 0 ≤ i → i < 4 → Sd33_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd33_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z4_1 : ∀ i, 16 ≤ i → i < 16 + 12 → Sd33_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 4) 12 16 = true)
theorem Sd33_0_z4 : ∀ i, 0 ≤ i → i < 28 → Sd33_0_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd33_0_z4_0 i (by omega) (by omega) else Sd33_0_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z5 : ∀ i, 0 ≤ i → i < 11 → Sd33_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 6) 1 0 = true)
theorem Sd33_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_0_NN s, Sd33_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_0_z6 i (Nat.zero_le i) hi
def Sd33_0_RootG (s : Nat) : Bool :=
  scr dom_d33_0 Sd33_0_goalM s Sd33_0_pool6G Sd33_0_xsM || Sd33_0_cutHit s (Sd33_0_ori Sd33_0_xsM) || found Sd33_0_SS Sd33_0_NN Sd33_0_idx s (Sd33_0_ori Sd33_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_rootChecked : span Sd33_0_RootG 4 3 = true := by decide +kernel
theorem Sd33_0_proper_failG : ∀ zs ∈ Sd33_0_xsM.sublists, zs ≠ Sd33_0_xsM → unorientedCov Sd33_0_pairsG zs = false := by decide +kernel
theorem Sd33_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_0 Sd33_0_goalM s Sd33_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_0_rootChecked s hmin (by omega)
  unfold Sd33_0_RootG at hr
  rw [scr_no Sd33_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_0_cutHit_sound hcut (Sd33_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_0_SD_eq (by decide +kernel) Sd33_0_ori_ok Sd33_0_cutHitH_sound Sd33_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_0_ori_ok h))
theorem Sd33_0_noCircuit : Lower dom_d33_0 roots_d33_0 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d33_0 goalT := by
    have h0 : isConstB dom_d33_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd33_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd33_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd33_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd33_0_xsM
  · subst heq; exact Sd33_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd33_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd33_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d33_0 : Lower dom_d33_0 roots_d33_0 goalT 7 := Sd33_0_noCircuit

def dom_d42_8 : Nat := 855651072
def roots_d42_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd42_8_pairsG : List (Nat × Nat) := [(9, 13), (9, 25), (12, 13), (12, 28), (24, 25), (24, 28)]
def Sd42_8_r1sG : List Nat := [9, 9, 12, 12, 24, 24]
def Sd42_8_r2sG : List Nat := [13, 25, 13, 28, 25, 28]
def Sd42_8_mpG : Nat := 2 ^ 6 - 1
def Sd42_8_pool6G : List Nat := []
def Sd42_8_xsM : List Nat := roots_d42_8.map (· &&& dom_d42_8)
def Sd42_8_goalM : Nat := goalT &&& dom_d42_8
def Sd42_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd42_8_dictT : Nat → List Nat
  | 0 => [570434048, 805318656, 855638016]
  | _ => []
def Sd42_8_wireAt (i : Nat) : Nat := (Sd42_8_dictT (i / 64)).getD (i % 64) 0
def Sd42_8_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd42_8_SS (s j : Nat) : List Nat := ((Sd42_8_stT s (j / 64)).getD (j % 64) []).map Sd42_8_wireAt
def Sd42_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd42_8_SS s j).map (fun w => (w, projBit Sd42_8_r1sG w, projBit Sd42_8_r2sG w))
theorem Sd42_8_SD_eq (s j : Nat) :
    Sd42_8_SD s j = (Sd42_8_SS s j).map (fun w => (w, projBit Sd42_8_r1sG w, projBit Sd42_8_r2sG w)) := rfl
def Sd42_8_htT : Nat → Nat → List Nat
  | 2, 0 => [2749980649]
  | 3, 0 => [2749980649]
  | _, _ => []
def Sd42_8_htAt (s i : Nat) : Nat := (Sd42_8_htT s (i / 64)).getD (i % 64) 0
def Sd42_8_idxH (s h : Nat) : Nat := bsr (Sd42_8_htAt s) h 20 0 (Sd42_8_NN s)
def Sd42_8_idx (s : Nat) (zs : List Nat) : Nat := Sd42_8_idxH s (hk 0 zs)
def Sd42_8_CN : Nat → Nat
  | _ => 0
def Sd42_8_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd42_8_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd42_8_chAt (s i : Nat) : Nat := (Sd42_8_chT s (i / 64)).getD (i % 64) 0
def Sd42_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd42_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd42_8_cidxH (s h : Nat) : Nat := bsr (Sd42_8_chAt s) h 20 0 (Sd42_8_CN s)
def Sd42_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd42_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd42_8_cidxH s h
  decide (i < Sd42_8_CN s) && (Sd42_8_chAt s i == h) && Sd42_8_checkCutByIdx s ws (Sd42_8_cvAt s i)
def Sd42_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd42_8_cutHitH s (hk 0 ws) ws
theorem Sd42_8_cutHitH_sound {u ys} (h : Sd42_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d42_8 Sd42_8_goalM u ys := by
  unfold Sd42_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd42_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd42_8_cutHit_sound {u ys} (h : Sd42_8_cutHit u ys = true) : ¬ RunD dom_d42_8 Sd42_8_goalM u ys := Sd42_8_cutHitH_sound h
def Sd42_8_ori (zs : List Nat) : List Nat := zs
theorem Sd42_8_ori_ok {u ys} (h : RunD dom_d42_8 Sd42_8_goalM u ys) : RunD dom_d42_8 Sd42_8_goalM u (Sd42_8_ori ys) := h
def Sd42_8_Z (s : Nat) := bar dom_d42_8 Sd42_8_goalM Sd42_8_pairsG Sd42_8_r1sG Sd42_8_r2sG Sd42_8_mpG Sd42_8_SD Sd42_8_SS Sd42_8_NN Sd42_8_htAt Sd42_8_idxH Sd42_8_ori 0 Sd42_8_pool6G Sd42_8_cutHitH s
theorem Sd42_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd42_8_Z 0 i = true := by omega
theorem Sd42_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd42_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd42_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd42_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd42_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd42_8_Z 3) 1 0 = true)
theorem Sd42_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd42_8_NN s, Sd42_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd42_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_8_z3 i (Nat.zero_le i) hi
def Sd42_8_RootG (s : Nat) : Bool :=
  scr dom_d42_8 Sd42_8_goalM s Sd42_8_pool6G Sd42_8_xsM || Sd42_8_cutHit s (Sd42_8_ori Sd42_8_xsM) || found Sd42_8_SS Sd42_8_NN Sd42_8_idx s (Sd42_8_ori Sd42_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_8_rootChecked : span Sd42_8_RootG 2 2 = true := by decide +kernel
theorem Sd42_8_proper_failG : ∀ zs ∈ Sd42_8_xsM.sublists, zs ≠ Sd42_8_xsM → unorientedCov Sd42_8_pairsG zs = false := by decide +kernel
theorem Sd42_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d42_8 Sd42_8_goalM s Sd42_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd42_8_rootChecked s hmin (by omega)
  unfold Sd42_8_RootG at hr
  rw [scr_no Sd42_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd42_8_cutHit_sound hcut (Sd42_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd42_8_SD_eq (by decide +kernel) Sd42_8_ori_ok Sd42_8_cutHitH_sound Sd42_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd42_8_ori_ok h))
theorem Sd42_8_noCircuit : Lower dom_d42_8 roots_d42_8 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d42_8 goalT := by
    have h0 : isConstB dom_d42_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd42_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd42_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd42_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd42_8_xsM
  · subst heq; exact Sd42_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd42_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd42_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d42_8 : Lower dom_d42_8 roots_d42_8 goalT 4 := Sd42_8_noCircuit

def dom_d44_8 : Nat := 251662080
def roots_d44_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def Sd44_8_pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 26), (24, 25), (24, 26)]
def Sd44_8_r1sG : List Nat := [9, 9, 10, 10, 24, 24]
def Sd44_8_r2sG : List Nat := [11, 25, 11, 26, 25, 26]
def Sd44_8_mpG : Nat := 2 ^ 6 - 1
def Sd44_8_pool6G : List Nat := []
def Sd44_8_xsM : List Nat := roots_d44_8.map (· &&& dom_d44_8)
def Sd44_8_goalM : Nat := goalT &&& dom_d44_8
def Sd44_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd44_8_dictT : Nat → List Nat
  | 0 => [167774720, 201329664, 251658240]
  | _ => []
def Sd44_8_wireAt (i : Nat) : Nat := (Sd44_8_dictT (i / 64)).getD (i % 64) 0
def Sd44_8_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd44_8_SS (s j : Nat) : List Nat := ((Sd44_8_stT s (j / 64)).getD (j % 64) []).map Sd44_8_wireAt
def Sd44_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd44_8_SS s j).map (fun w => (w, projBit Sd44_8_r1sG w, projBit Sd44_8_r2sG w))
theorem Sd44_8_SD_eq (s j : Nat) :
    Sd44_8_SD s j = (Sd44_8_SS s j).map (fun w => (w, projBit Sd44_8_r1sG w, projBit Sd44_8_r2sG w)) := rfl
def Sd44_8_htT : Nat → Nat → List Nat
  | 2, 0 => [3647835087]
  | 3, 0 => [3647835087]
  | _, _ => []
def Sd44_8_htAt (s i : Nat) : Nat := (Sd44_8_htT s (i / 64)).getD (i % 64) 0
def Sd44_8_idxH (s h : Nat) : Nat := bsr (Sd44_8_htAt s) h 20 0 (Sd44_8_NN s)
def Sd44_8_idx (s : Nat) (zs : List Nat) : Nat := Sd44_8_idxH s (hk 0 zs)
def Sd44_8_CN : Nat → Nat
  | _ => 0
def Sd44_8_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd44_8_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd44_8_chAt (s i : Nat) : Nat := (Sd44_8_chT s (i / 64)).getD (i % 64) 0
def Sd44_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd44_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd44_8_cidxH (s h : Nat) : Nat := bsr (Sd44_8_chAt s) h 20 0 (Sd44_8_CN s)
def Sd44_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd44_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd44_8_cidxH s h
  decide (i < Sd44_8_CN s) && (Sd44_8_chAt s i == h) && Sd44_8_checkCutByIdx s ws (Sd44_8_cvAt s i)
def Sd44_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd44_8_cutHitH s (hk 0 ws) ws
theorem Sd44_8_cutHitH_sound {u ys} (h : Sd44_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d44_8 Sd44_8_goalM u ys := by
  unfold Sd44_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd44_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd44_8_cutHit_sound {u ys} (h : Sd44_8_cutHit u ys = true) : ¬ RunD dom_d44_8 Sd44_8_goalM u ys := Sd44_8_cutHitH_sound h
def Sd44_8_ori (zs : List Nat) : List Nat := zs
theorem Sd44_8_ori_ok {u ys} (h : RunD dom_d44_8 Sd44_8_goalM u ys) : RunD dom_d44_8 Sd44_8_goalM u (Sd44_8_ori ys) := h
def Sd44_8_Z (s : Nat) := bar dom_d44_8 Sd44_8_goalM Sd44_8_pairsG Sd44_8_r1sG Sd44_8_r2sG Sd44_8_mpG Sd44_8_SD Sd44_8_SS Sd44_8_NN Sd44_8_htAt Sd44_8_idxH Sd44_8_ori 0 Sd44_8_pool6G Sd44_8_cutHitH s
theorem Sd44_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd44_8_Z 0 i = true := by omega
theorem Sd44_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd44_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd44_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd44_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd44_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd44_8_Z 3) 1 0 = true)
theorem Sd44_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd44_8_NN s, Sd44_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd44_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_8_z3 i (Nat.zero_le i) hi
def Sd44_8_RootG (s : Nat) : Bool :=
  scr dom_d44_8 Sd44_8_goalM s Sd44_8_pool6G Sd44_8_xsM || Sd44_8_cutHit s (Sd44_8_ori Sd44_8_xsM) || found Sd44_8_SS Sd44_8_NN Sd44_8_idx s (Sd44_8_ori Sd44_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_8_rootChecked : span Sd44_8_RootG 2 2 = true := by decide +kernel
theorem Sd44_8_proper_failG : ∀ zs ∈ Sd44_8_xsM.sublists, zs ≠ Sd44_8_xsM → unorientedCov Sd44_8_pairsG zs = false := by decide +kernel
theorem Sd44_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d44_8 Sd44_8_goalM s Sd44_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd44_8_rootChecked s hmin (by omega)
  unfold Sd44_8_RootG at hr
  rw [scr_no Sd44_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd44_8_cutHit_sound hcut (Sd44_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd44_8_SD_eq (by decide +kernel) Sd44_8_ori_ok Sd44_8_cutHitH_sound Sd44_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd44_8_ori_ok h))
theorem Sd44_8_noCircuit : Lower dom_d44_8 roots_d44_8 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d44_8 goalT := by
    have h0 : isConstB dom_d44_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd44_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd44_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd44_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd44_8_xsM
  · subst heq; exact Sd44_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd44_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd44_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d44_8 : Lower dom_d44_8 roots_d44_8 goalT 4 := Sd44_8_noCircuit

def dom_d56_8 : Nat := 65280
def roots_d56_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def Sd56_8_pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def Sd56_8_r1sG : List Nat := [9, 9, 10, 10, 12, 12]
def Sd56_8_r2sG : List Nat := [11, 13, 11, 14, 13, 14]
def Sd56_8_mpG : Nat := 2 ^ 6 - 1
def Sd56_8_pool6G : List Nat := []
def Sd56_8_xsM : List Nat := roots_d56_8.map (· &&& dom_d56_8)
def Sd56_8_goalM : Nat := goalT &&& dom_d56_8
def Sd56_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd56_8_dictT : Nat → List Nat
  | 0 => [43520, 52224, 61440]
  | _ => []
def Sd56_8_wireAt (i : Nat) : Nat := (Sd56_8_dictT (i / 64)).getD (i % 64) 0
def Sd56_8_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd56_8_SS (s j : Nat) : List Nat := ((Sd56_8_stT s (j / 64)).getD (j % 64) []).map Sd56_8_wireAt
def Sd56_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd56_8_SS s j).map (fun w => (w, projBit Sd56_8_r1sG w, projBit Sd56_8_r2sG w))
theorem Sd56_8_SD_eq (s j : Nat) :
    Sd56_8_SD s j = (Sd56_8_SS s j).map (fun w => (w, projBit Sd56_8_r1sG w, projBit Sd56_8_r2sG w)) := rfl
def Sd56_8_htT : Nat → Nat → List Nat
  | 2, 0 => [3628613913]
  | 3, 0 => [3628613913]
  | _, _ => []
def Sd56_8_htAt (s i : Nat) : Nat := (Sd56_8_htT s (i / 64)).getD (i % 64) 0
def Sd56_8_idxH (s h : Nat) : Nat := bsr (Sd56_8_htAt s) h 20 0 (Sd56_8_NN s)
def Sd56_8_idx (s : Nat) (zs : List Nat) : Nat := Sd56_8_idxH s (hk 0 zs)
def Sd56_8_CN : Nat → Nat
  | _ => 0
def Sd56_8_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd56_8_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd56_8_chAt (s i : Nat) : Nat := (Sd56_8_chT s (i / 64)).getD (i % 64) 0
def Sd56_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd56_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd56_8_cidxH (s h : Nat) : Nat := bsr (Sd56_8_chAt s) h 20 0 (Sd56_8_CN s)
def Sd56_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd56_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd56_8_cidxH s h
  decide (i < Sd56_8_CN s) && (Sd56_8_chAt s i == h) && Sd56_8_checkCutByIdx s ws (Sd56_8_cvAt s i)
def Sd56_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd56_8_cutHitH s (hk 0 ws) ws
theorem Sd56_8_cutHitH_sound {u ys} (h : Sd56_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d56_8 Sd56_8_goalM u ys := by
  unfold Sd56_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd56_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd56_8_cutHit_sound {u ys} (h : Sd56_8_cutHit u ys = true) : ¬ RunD dom_d56_8 Sd56_8_goalM u ys := Sd56_8_cutHitH_sound h
def Sd56_8_ori (zs : List Nat) : List Nat := zs
theorem Sd56_8_ori_ok {u ys} (h : RunD dom_d56_8 Sd56_8_goalM u ys) : RunD dom_d56_8 Sd56_8_goalM u (Sd56_8_ori ys) := h
def Sd56_8_Z (s : Nat) := bar dom_d56_8 Sd56_8_goalM Sd56_8_pairsG Sd56_8_r1sG Sd56_8_r2sG Sd56_8_mpG Sd56_8_SD Sd56_8_SS Sd56_8_NN Sd56_8_htAt Sd56_8_idxH Sd56_8_ori 0 Sd56_8_pool6G Sd56_8_cutHitH s
theorem Sd56_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd56_8_Z 0 i = true := by omega
theorem Sd56_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd56_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd56_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd56_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd56_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd56_8_Z 3) 1 0 = true)
theorem Sd56_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd56_8_NN s, Sd56_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd56_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_8_z3 i (Nat.zero_le i) hi
def Sd56_8_RootG (s : Nat) : Bool :=
  scr dom_d56_8 Sd56_8_goalM s Sd56_8_pool6G Sd56_8_xsM || Sd56_8_cutHit s (Sd56_8_ori Sd56_8_xsM) || found Sd56_8_SS Sd56_8_NN Sd56_8_idx s (Sd56_8_ori Sd56_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_8_rootChecked : span Sd56_8_RootG 2 2 = true := by decide +kernel
theorem Sd56_8_proper_failG : ∀ zs ∈ Sd56_8_xsM.sublists, zs ≠ Sd56_8_xsM → unorientedCov Sd56_8_pairsG zs = false := by decide +kernel
theorem Sd56_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d56_8 Sd56_8_goalM s Sd56_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd56_8_rootChecked s hmin (by omega)
  unfold Sd56_8_RootG at hr
  rw [scr_no Sd56_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd56_8_cutHit_sound hcut (Sd56_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd56_8_SD_eq (by decide +kernel) Sd56_8_ori_ok Sd56_8_cutHitH_sound Sd56_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd56_8_ori_ok h))
theorem Sd56_8_noCircuit : Lower dom_d56_8 roots_d56_8 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d56_8 goalT := by
    have h0 : isConstB dom_d56_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd56_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd56_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd56_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd56_8_xsM
  · subst heq; exact Sd56_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd56_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd56_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d56_8 : Lower dom_d56_8 roots_d56_8 goalT 4 := Sd56_8_noCircuit

def dom_d40_8 : Nat := 4278255360
def roots_d40_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd40_8_pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (12, 28), (24, 25), (24, 26), (24, 28)]
def Sd40_8_r1sG : List Nat := [9, 9, 9, 10, 10, 10, 12, 12, 12, 24, 24, 24]
def Sd40_8_r2sG : List Nat := [11, 13, 25, 11, 14, 26, 13, 14, 28, 25, 26, 28]
def Sd40_8_mpG : Nat := 2 ^ 12 - 1
def Sd40_8_pool6G : List Nat := []
def Sd40_8_xsM : List Nat := roots_d40_8.map (· &&& dom_d40_8)
def Sd40_8_goalM : Nat := goalT &&& dom_d40_8
def Sd40_8_NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def Sd40_8_dictT : Nat → List Nat
  | 0 => [3993038336, 4026593280, 4278233600, 4278242304, 4194368000, 4227922944, 4278190080, 2852170240, 4278251520, 3422604288, 13056, 50332416, 3840, 4278251008, 4278254592, 251662080, 855651072, 4278254080, 83887360, 1426085120, 65280, 285217024, 21760, 4261477888]
  | _ => []
def Sd40_8_wireAt (i : Nat) : Nat := (Sd40_8_dictT (i / 64)).getD (i % 64) 0
def Sd40_8_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [0, 4, 5, 6], [7, 5, 3, 8], [9, 4, 2, 8]]
  | 4, 0 => [[7, 9, 1, 2, 3], [7, 0, 1, 5, 6], [10, 7, 9, 1, 6], [7, 9, 4, 5, 6], [11, 7, 9, 1, 6], [12, 7, 9, 1, 6], [7, 9, 1, 3, 8], [7, 9, 1, 6, 13], [7, 9, 1, 6, 14], [15, 16, 7, 6], [9, 0, 1, 4, 6], [7, 9, 1, 6, 17], [18, 7, 9, 1, 6], [15, 19, 9, 6], [20, 15, 7, 9], [21, 7, 9, 1, 6], [7, 1, 5, 6, 3], [9, 1, 4, 6, 2], [22, 7, 9, 1, 6], [7, 9, 1, 23, 6], [16, 19, 1, 6], [20, 16, 7, 1], [7, 9, 5, 6, 8], [7, 9, 1, 2, 8], [7, 9, 4, 6, 8], [9, 0, 1, 6, 2], [7, 0, 1, 6, 3], [20, 19, 9, 1]]
  | 5, 0 => [[7, 9, 0, 1, 6], [15, 7, 9, 6], [7, 9, 1, 6, 2], [7, 9, 1, 6], [16, 7, 1, 6], [7, 9, 1, 6, 8], [19, 9, 1, 6], [20, 7, 9, 1], [7, 9, 1, 6, 3], [7, 9, 1, 5, 6], [7, 9, 1, 4, 6]]
  | 6, 0 => [[7, 9, 1, 6]]
  | _, _ => []
def Sd40_8_SS (s j : Nat) : List Nat := ((Sd40_8_stT s (j / 64)).getD (j % 64) []).map Sd40_8_wireAt
def Sd40_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd40_8_SS s j).map (fun w => (w, projBit Sd40_8_r1sG w, projBit Sd40_8_r2sG w))
theorem Sd40_8_SD_eq (s j : Nat) :
    Sd40_8_SD s j = (Sd40_8_SS s j).map (fun w => (w, projBit Sd40_8_r1sG w, projBit Sd40_8_r2sG w)) := rfl
def Sd40_8_htT : Nat → Nat → List Nat
  | 3, 0 => [340016615, 610754527, 4158467739, 4264487244]
  | 4, 0 => [42566495, 168190230, 186414551, 313304407, 1209030377, 1217052742, 1308852810, 1348308333, 1456921794, 1781261736, 2056106894, 2188410241, 2464508950, 2540396690, 2618939629, 2952711099, 3027049479, 3133068984, 3162586678, 3251029826, 3380188207, 3458731146, 3705835617, 3821922947, 3830257058, 4182351789, 4200753725, 4217866100]
  | 5, 0 => [681992514, 1566290501, 1758954604, 2191110783, 2406082018, 3025240919, 3165216972, 3243759911, 3540851763, 3803255564, 3927677005]
  | 6, 0 => [2191110783]
  | _, _ => []
def Sd40_8_htAt (s i : Nat) : Nat := (Sd40_8_htT s (i / 64)).getD (i % 64) 0
def Sd40_8_idxH (s h : Nat) : Nat := bsr (Sd40_8_htAt s) h 20 0 (Sd40_8_NN s)
def Sd40_8_idx (s : Nat) (zs : List Nat) : Nat := Sd40_8_idxH s (hk 0 zs)
def Sd40_8_CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def Sd40_8_chT : Nat → Nat → List Nat
  | 2, 0 => [485061478, 1034753443, 1122252018, 1323577821, 1323918367, 1466640071, 1814992594, 2463088757, 2802234292, 3201239645, 3498742509, 3834239529]
  | 3, 0 => [32429356, 192159561, 277771471, 310356892, 351624716, 432953473, 554567304, 582121321, 649127580, 688021832, 691347370, 881354070, 989143030, 1168853213, 1169189951, 1177187324, 1317002121, 1372428297, 1409621517, 1481339544, 1764139225, 1782541161, 1974210643, 2005856084, 2028858571, 2191110783, 2232613687, 2504784172, 2697209035, 2702821269, 2913574746, 3199536213, 3307606006, 3394397109, 3587753327, 3590534793, 3717013130, 3732867504, 4120530351, 4173133655, 4228762493]
  | 4, 0 => [52573627, 237061787, 257117184, 349921284, 386878876, 505205749, 668808293, 681992514, 734623027, 749330718, 874437824, 966258413, 1105442122, 1318428959, 1328710255, 1329909039, 1350081376, 1447501323, 1566290501, 1758954604, 2014921704, 2036992205, 2191110783, 2262978849, 2406082018, 2488310215, 2497840584, 2550794489, 2578919583, 2631152814, 2854973884, 3025240919, 3092205478, 3165216972, 3231389187, 3243759911, 3282918236, 3290303207, 3419563010, 3510469666, 3527668814, 3540851763, 3571334838, 3677966054, 3717148422, 3803255564, 3927677005, 4079600264, 4152692066, 4239281875, 4275288647]
  | 5, 0 => [52573627, 237061787, 668808293, 1447501323, 2014921704, 2497840584, 2550794489, 3282918236, 3527668814, 4239281875]
  | _, _ => []
def Sd40_8_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(1, 0), (1, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (2, 0)]
  | 3, 0 => [(1, 0), (2, 0), (1, 0), (3, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (2, 0), (3, 0), (3, 0), (1, 0), (2, 0), (0, 0), (0, 0), (2, 0), (0, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0), (3, 0), (0, 0), (1, 0), (1, 0), (0, 0), (2, 0), (0, 0), (3, 0)]
  | 4, 0 => [(1, 0), (1, 0), (0, 0), (2, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (0, 0), (0, 0), (3, 0), (2, 0), (2, 0), (2, 0), (0, 0), (3, 0), (1, 0), (0, 0), (3, 0), (1, 0), (0, 0), (2, 0), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (0, 0), (0, 0), (1, 0), (3, 0), (0, 0), (0, 0), (1, 0), (2, 0), (0, 0), (1, 0), (1, 0), (2, 0), (0, 0), (1, 0), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0)]
  | 5, 0 => [(1, 0), (1, 0), (0, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)]
  | _, _ => []
def Sd40_8_chAt (s i : Nat) : Nat := (Sd40_8_chT s (i / 64)).getD (i % 64) 0
def Sd40_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd40_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd40_8_cidxH (s h : Nat) : Nat := bsr (Sd40_8_chAt s) h 20 0 (Sd40_8_CN s)
def Sd40_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d41_8 roots_d41_8 4 s ws hint
  | 1 => checkCutEntry dom_d42_8 roots_d42_8 4 s ws hint
  | 2 => checkCutEntry dom_d44_8 roots_d44_8 4 s ws hint
  | 3 => checkCutEntry dom_d56_8 roots_d56_8 4 s ws hint
  | _ => false
def Sd40_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd40_8_cidxH s h
  decide (i < Sd40_8_CN s) && (Sd40_8_chAt s i == h) && Sd40_8_checkCutByIdx s ws (Sd40_8_cvAt s i)
def Sd40_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd40_8_cutHitH s (hk 0 ws) ws
theorem Sd40_8_cutHitH_sound {u ys} (h : Sd40_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d40_8 Sd40_8_goalM u ys := by
  unfold Sd40_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd40_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d42_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d56_8 _ hc
  · contradiction
theorem Sd40_8_cutHit_sound {u ys} (h : Sd40_8_cutHit u ys = true) : ¬ RunD dom_d40_8 Sd40_8_goalM u ys := Sd40_8_cutHitH_sound h
def Sd40_8_ori (zs : List Nat) : List Nat := zs
theorem Sd40_8_ori_ok {u ys} (h : RunD dom_d40_8 Sd40_8_goalM u ys) : RunD dom_d40_8 Sd40_8_goalM u (Sd40_8_ori ys) := h
def Sd40_8_Z (s : Nat) := bar dom_d40_8 Sd40_8_goalM Sd40_8_pairsG Sd40_8_r1sG Sd40_8_r2sG Sd40_8_mpG Sd40_8_SD Sd40_8_SS Sd40_8_NN Sd40_8_htAt Sd40_8_idxH Sd40_8_ori 0 Sd40_8_pool6G Sd40_8_cutHitH s
theorem Sd40_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd40_8_Z 0 i = true := by omega
theorem Sd40_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd40_8_Z 1 i = true := by omega
theorem Sd40_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd40_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_z3 : ∀ i, 0 ≤ i → i < 4 → Sd40_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd40_8_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd40_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd40_8_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_z4_1 : ∀ i, 16 ≤ i → i < 16 + 12 → Sd40_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd40_8_Z 4) 12 16 = true)
theorem Sd40_8_z4 : ∀ i, 0 ≤ i → i < 28 → Sd40_8_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd40_8_z4_0 i (by omega) (by omega) else Sd40_8_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_z5 : ∀ i, 0 ≤ i → i < 11 → Sd40_8_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd40_8_Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_z6 : ∀ i, 0 ≤ i → i < 1 → Sd40_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd40_8_Z 6) 1 0 = true)
theorem Sd40_8_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd40_8_NN s, Sd40_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd40_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd40_8_z6 i (Nat.zero_le i) hi
def Sd40_8_RootG (s : Nat) : Bool :=
  scr dom_d40_8 Sd40_8_goalM s Sd40_8_pool6G Sd40_8_xsM || Sd40_8_cutHit s (Sd40_8_ori Sd40_8_xsM) || found Sd40_8_SS Sd40_8_NN Sd40_8_idx s (Sd40_8_ori Sd40_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd40_8_rootChecked : span Sd40_8_RootG 4 3 = true := by decide +kernel
theorem Sd40_8_proper_failG : ∀ zs ∈ Sd40_8_xsM.sublists, zs ≠ Sd40_8_xsM → unorientedCov Sd40_8_pairsG zs = false := by decide +kernel
theorem Sd40_8_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d40_8 Sd40_8_goalM s Sd40_8_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd40_8_rootChecked s hmin (by omega)
  unfold Sd40_8_RootG at hr
  rw [scr_no Sd40_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd40_8_cutHit_sound hcut (Sd40_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd40_8_SD_eq (by decide +kernel) Sd40_8_ori_ok Sd40_8_cutHitH_sound Sd40_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd40_8_ori_ok h))
theorem Sd40_8_noCircuit : Lower dom_d40_8 roots_d40_8 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d40_8 goalT := by
    have h0 : isConstB dom_d40_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd40_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd40_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd40_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd40_8_xsM
  · subst heq; exact Sd40_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd40_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd40_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d40_8 : Lower dom_d40_8 roots_d40_8 goalT 7 := Sd40_8_noCircuit

def dom_d50_16 : Nat := 858980352
def roots_d50_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def Sd50_16_pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (20, 21), (20, 28), (24, 25), (24, 28)]
def Sd50_16_r1sG : List Nat := [17, 17, 20, 20, 24, 24]
def Sd50_16_r2sG : List Nat := [21, 25, 21, 28, 25, 28]
def Sd50_16_mpG : Nat := 2 ^ 6 - 1
def Sd50_16_pool6G : List Nat := []
def Sd50_16_xsM : List Nat := roots_d50_16.map (· &&& dom_d50_16)
def Sd50_16_goalM : Nat := goalT &&& dom_d50_16
def Sd50_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd50_16_dictT : Nat → List Nat
  | 0 => [572653568, 808452096, 855638016]
  | _ => []
def Sd50_16_wireAt (i : Nat) : Nat := (Sd50_16_dictT (i / 64)).getD (i % 64) 0
def Sd50_16_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd50_16_SS (s j : Nat) : List Nat := ((Sd50_16_stT s (j / 64)).getD (j % 64) []).map Sd50_16_wireAt
def Sd50_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd50_16_SS s j).map (fun w => (w, projBit Sd50_16_r1sG w, projBit Sd50_16_r2sG w))
theorem Sd50_16_SD_eq (s j : Nat) :
    Sd50_16_SD s j = (Sd50_16_SS s j).map (fun w => (w, projBit Sd50_16_r1sG w, projBit Sd50_16_r2sG w)) := rfl
def Sd50_16_htT : Nat → Nat → List Nat
  | 2, 0 => [4216330056]
  | 3, 0 => [4216330056]
  | _, _ => []
def Sd50_16_htAt (s i : Nat) : Nat := (Sd50_16_htT s (i / 64)).getD (i % 64) 0
def Sd50_16_idxH (s h : Nat) : Nat := bsr (Sd50_16_htAt s) h 20 0 (Sd50_16_NN s)
def Sd50_16_idx (s : Nat) (zs : List Nat) : Nat := Sd50_16_idxH s (hk 0 zs)
def Sd50_16_CN : Nat → Nat
  | _ => 0
def Sd50_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd50_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd50_16_chAt (s i : Nat) : Nat := (Sd50_16_chT s (i / 64)).getD (i % 64) 0
def Sd50_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd50_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd50_16_cidxH (s h : Nat) : Nat := bsr (Sd50_16_chAt s) h 20 0 (Sd50_16_CN s)
def Sd50_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd50_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd50_16_cidxH s h
  decide (i < Sd50_16_CN s) && (Sd50_16_chAt s i == h) && Sd50_16_checkCutByIdx s ws (Sd50_16_cvAt s i)
def Sd50_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd50_16_cutHitH s (hk 0 ws) ws
theorem Sd50_16_cutHitH_sound {u ys} (h : Sd50_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d50_16 Sd50_16_goalM u ys := by
  unfold Sd50_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd50_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd50_16_cutHit_sound {u ys} (h : Sd50_16_cutHit u ys = true) : ¬ RunD dom_d50_16 Sd50_16_goalM u ys := Sd50_16_cutHitH_sound h
def Sd50_16_ori (zs : List Nat) : List Nat := zs
theorem Sd50_16_ori_ok {u ys} (h : RunD dom_d50_16 Sd50_16_goalM u ys) : RunD dom_d50_16 Sd50_16_goalM u (Sd50_16_ori ys) := h
def Sd50_16_Z (s : Nat) := bar dom_d50_16 Sd50_16_goalM Sd50_16_pairsG Sd50_16_r1sG Sd50_16_r2sG Sd50_16_mpG Sd50_16_SD Sd50_16_SS Sd50_16_NN Sd50_16_htAt Sd50_16_idxH Sd50_16_ori 0 Sd50_16_pool6G Sd50_16_cutHitH s
theorem Sd50_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd50_16_Z 0 i = true := by omega
theorem Sd50_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd50_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd50_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd50_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd50_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd50_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd50_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd50_16_Z 3) 1 0 = true)
theorem Sd50_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd50_16_NN s, Sd50_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd50_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_16_z3 i (Nat.zero_le i) hi
def Sd50_16_RootG (s : Nat) : Bool :=
  scr dom_d50_16 Sd50_16_goalM s Sd50_16_pool6G Sd50_16_xsM || Sd50_16_cutHit s (Sd50_16_ori Sd50_16_xsM) || found Sd50_16_SS Sd50_16_NN Sd50_16_idx s (Sd50_16_ori Sd50_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd50_16_rootChecked : span Sd50_16_RootG 2 2 = true := by decide +kernel
theorem Sd50_16_proper_failG : ∀ zs ∈ Sd50_16_xsM.sublists, zs ≠ Sd50_16_xsM → unorientedCov Sd50_16_pairsG zs = false := by decide +kernel
theorem Sd50_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d50_16 Sd50_16_goalM s Sd50_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd50_16_rootChecked s hmin (by omega)
  unfold Sd50_16_RootG at hr
  rw [scr_no Sd50_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd50_16_cutHit_sound hcut (Sd50_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd50_16_SD_eq (by decide +kernel) Sd50_16_ori_ok Sd50_16_cutHitH_sound Sd50_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd50_16_ori_ok h))
theorem Sd50_16_noCircuit : Lower dom_d50_16 roots_d50_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d50_16 goalT := by
    have h0 : isConstB dom_d50_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd50_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd50_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd50_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd50_16_xsM
  · subst heq; exact Sd50_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd50_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd50_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d50_16 : Lower dom_d50_16 roots_d50_16 goalT 4 := Sd50_16_noCircuit

def dom_d52_16 : Nat := 252641280
def roots_d52_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def Sd52_16_pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def Sd52_16_r1sG : List Nat := [17, 17, 18, 18, 24, 24]
def Sd52_16_r2sG : List Nat := [19, 25, 19, 26, 25, 26]
def Sd52_16_mpG : Nat := 2 ^ 6 - 1
def Sd52_16_pool6G : List Nat := []
def Sd52_16_xsM : List Nat := roots_d52_16.map (· &&& dom_d52_16)
def Sd52_16_goalM : Nat := goalT &&& dom_d52_16
def Sd52_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd52_16_dictT : Nat → List Nat
  | 0 => [168427520, 202113024, 251658240]
  | _ => []
def Sd52_16_wireAt (i : Nat) : Nat := (Sd52_16_dictT (i / 64)).getD (i % 64) 0
def Sd52_16_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd52_16_SS (s j : Nat) : List Nat := ((Sd52_16_stT s (j / 64)).getD (j % 64) []).map Sd52_16_wireAt
def Sd52_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd52_16_SS s j).map (fun w => (w, projBit Sd52_16_r1sG w, projBit Sd52_16_r2sG w))
theorem Sd52_16_SD_eq (s j : Nat) :
    Sd52_16_SD s j = (Sd52_16_SS s j).map (fun w => (w, projBit Sd52_16_r1sG w, projBit Sd52_16_r2sG w)) := rfl
def Sd52_16_htT : Nat → Nat → List Nat
  | 2, 0 => [3759907935]
  | 3, 0 => [3759907935]
  | _, _ => []
def Sd52_16_htAt (s i : Nat) : Nat := (Sd52_16_htT s (i / 64)).getD (i % 64) 0
def Sd52_16_idxH (s h : Nat) : Nat := bsr (Sd52_16_htAt s) h 20 0 (Sd52_16_NN s)
def Sd52_16_idx (s : Nat) (zs : List Nat) : Nat := Sd52_16_idxH s (hk 0 zs)
def Sd52_16_CN : Nat → Nat
  | _ => 0
def Sd52_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd52_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd52_16_chAt (s i : Nat) : Nat := (Sd52_16_chT s (i / 64)).getD (i % 64) 0
def Sd52_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd52_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd52_16_cidxH (s h : Nat) : Nat := bsr (Sd52_16_chAt s) h 20 0 (Sd52_16_CN s)
def Sd52_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd52_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd52_16_cidxH s h
  decide (i < Sd52_16_CN s) && (Sd52_16_chAt s i == h) && Sd52_16_checkCutByIdx s ws (Sd52_16_cvAt s i)
def Sd52_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd52_16_cutHitH s (hk 0 ws) ws
theorem Sd52_16_cutHitH_sound {u ys} (h : Sd52_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d52_16 Sd52_16_goalM u ys := by
  unfold Sd52_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd52_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd52_16_cutHit_sound {u ys} (h : Sd52_16_cutHit u ys = true) : ¬ RunD dom_d52_16 Sd52_16_goalM u ys := Sd52_16_cutHitH_sound h
def Sd52_16_ori (zs : List Nat) : List Nat := zs
theorem Sd52_16_ori_ok {u ys} (h : RunD dom_d52_16 Sd52_16_goalM u ys) : RunD dom_d52_16 Sd52_16_goalM u (Sd52_16_ori ys) := h
def Sd52_16_Z (s : Nat) := bar dom_d52_16 Sd52_16_goalM Sd52_16_pairsG Sd52_16_r1sG Sd52_16_r2sG Sd52_16_mpG Sd52_16_SD Sd52_16_SS Sd52_16_NN Sd52_16_htAt Sd52_16_idxH Sd52_16_ori 0 Sd52_16_pool6G Sd52_16_cutHitH s
theorem Sd52_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd52_16_Z 0 i = true := by omega
theorem Sd52_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd52_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd52_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd52_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd52_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd52_16_Z 3) 1 0 = true)
theorem Sd52_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd52_16_NN s, Sd52_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd52_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_16_z3 i (Nat.zero_le i) hi
def Sd52_16_RootG (s : Nat) : Bool :=
  scr dom_d52_16 Sd52_16_goalM s Sd52_16_pool6G Sd52_16_xsM || Sd52_16_cutHit s (Sd52_16_ori Sd52_16_xsM) || found Sd52_16_SS Sd52_16_NN Sd52_16_idx s (Sd52_16_ori Sd52_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_16_rootChecked : span Sd52_16_RootG 2 2 = true := by decide +kernel
theorem Sd52_16_proper_failG : ∀ zs ∈ Sd52_16_xsM.sublists, zs ≠ Sd52_16_xsM → unorientedCov Sd52_16_pairsG zs = false := by decide +kernel
theorem Sd52_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d52_16 Sd52_16_goalM s Sd52_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd52_16_rootChecked s hmin (by omega)
  unfold Sd52_16_RootG at hr
  rw [scr_no Sd52_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd52_16_cutHit_sound hcut (Sd52_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd52_16_SD_eq (by decide +kernel) Sd52_16_ori_ok Sd52_16_cutHitH_sound Sd52_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd52_16_ori_ok h))
theorem Sd52_16_noCircuit : Lower dom_d52_16 roots_d52_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d52_16 goalT := by
    have h0 : isConstB dom_d52_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd52_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd52_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd52_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd52_16_xsM
  · subst heq; exact Sd52_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd52_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd52_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d52_16 : Lower dom_d52_16 roots_d52_16 goalT 4 := Sd52_16_noCircuit

def dom_d56_16 : Nat := 16711680
def roots_d56_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def Sd56_16_pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def Sd56_16_r1sG : List Nat := [17, 17, 18, 18, 20, 20]
def Sd56_16_r2sG : List Nat := [19, 21, 19, 22, 21, 22]
def Sd56_16_mpG : Nat := 2 ^ 6 - 1
def Sd56_16_pool6G : List Nat := []
def Sd56_16_xsM : List Nat := roots_d56_16.map (· &&& dom_d56_16)
def Sd56_16_goalM : Nat := goalT &&& dom_d56_16
def Sd56_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd56_16_dictT : Nat → List Nat
  | 0 => [11141120, 13369344, 15728640]
  | _ => []
def Sd56_16_wireAt (i : Nat) : Nat := (Sd56_16_dictT (i / 64)).getD (i % 64) 0
def Sd56_16_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd56_16_SS (s j : Nat) : List Nat := ((Sd56_16_stT s (j / 64)).getD (j % 64) []).map Sd56_16_wireAt
def Sd56_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd56_16_SS s j).map (fun w => (w, projBit Sd56_16_r1sG w, projBit Sd56_16_r2sG w))
theorem Sd56_16_SD_eq (s j : Nat) :
    Sd56_16_SD s j = (Sd56_16_SS s j).map (fun w => (w, projBit Sd56_16_r1sG w, projBit Sd56_16_r2sG w)) := rfl
def Sd56_16_htT : Nat → Nat → List Nat
  | 2, 0 => [446069393]
  | 3, 0 => [446069393]
  | _, _ => []
def Sd56_16_htAt (s i : Nat) : Nat := (Sd56_16_htT s (i / 64)).getD (i % 64) 0
def Sd56_16_idxH (s h : Nat) : Nat := bsr (Sd56_16_htAt s) h 20 0 (Sd56_16_NN s)
def Sd56_16_idx (s : Nat) (zs : List Nat) : Nat := Sd56_16_idxH s (hk 0 zs)
def Sd56_16_CN : Nat → Nat
  | _ => 0
def Sd56_16_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd56_16_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd56_16_chAt (s i : Nat) : Nat := (Sd56_16_chT s (i / 64)).getD (i % 64) 0
def Sd56_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd56_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd56_16_cidxH (s h : Nat) : Nat := bsr (Sd56_16_chAt s) h 20 0 (Sd56_16_CN s)
def Sd56_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd56_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd56_16_cidxH s h
  decide (i < Sd56_16_CN s) && (Sd56_16_chAt s i == h) && Sd56_16_checkCutByIdx s ws (Sd56_16_cvAt s i)
def Sd56_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd56_16_cutHitH s (hk 0 ws) ws
theorem Sd56_16_cutHitH_sound {u ys} (h : Sd56_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d56_16 Sd56_16_goalM u ys := by
  unfold Sd56_16_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd56_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd56_16_cutHit_sound {u ys} (h : Sd56_16_cutHit u ys = true) : ¬ RunD dom_d56_16 Sd56_16_goalM u ys := Sd56_16_cutHitH_sound h
def Sd56_16_ori (zs : List Nat) : List Nat := zs
theorem Sd56_16_ori_ok {u ys} (h : RunD dom_d56_16 Sd56_16_goalM u ys) : RunD dom_d56_16 Sd56_16_goalM u (Sd56_16_ori ys) := h
def Sd56_16_Z (s : Nat) := bar dom_d56_16 Sd56_16_goalM Sd56_16_pairsG Sd56_16_r1sG Sd56_16_r2sG Sd56_16_mpG Sd56_16_SD Sd56_16_SS Sd56_16_NN Sd56_16_htAt Sd56_16_idxH Sd56_16_ori 0 Sd56_16_pool6G Sd56_16_cutHitH s
theorem Sd56_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd56_16_Z 0 i = true := by omega
theorem Sd56_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd56_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd56_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd56_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd56_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd56_16_Z 3) 1 0 = true)
theorem Sd56_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd56_16_NN s, Sd56_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd56_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_16_z3 i (Nat.zero_le i) hi
def Sd56_16_RootG (s : Nat) : Bool :=
  scr dom_d56_16 Sd56_16_goalM s Sd56_16_pool6G Sd56_16_xsM || Sd56_16_cutHit s (Sd56_16_ori Sd56_16_xsM) || found Sd56_16_SS Sd56_16_NN Sd56_16_idx s (Sd56_16_ori Sd56_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_16_rootChecked : span Sd56_16_RootG 2 2 = true := by decide +kernel
theorem Sd56_16_proper_failG : ∀ zs ∈ Sd56_16_xsM.sublists, zs ≠ Sd56_16_xsM → unorientedCov Sd56_16_pairsG zs = false := by decide +kernel
theorem Sd56_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d56_16 Sd56_16_goalM s Sd56_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd56_16_rootChecked s hmin (by omega)
  unfold Sd56_16_RootG at hr
  rw [scr_no Sd56_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd56_16_cutHit_sound hcut (Sd56_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd56_16_SD_eq (by decide +kernel) Sd56_16_ori_ok Sd56_16_cutHitH_sound Sd56_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd56_16_ori_ok h))
theorem Sd56_16_noCircuit : Lower dom_d56_16 roots_d56_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d56_16 goalT := by
    have h0 : isConstB dom_d56_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd56_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd56_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd56_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd56_16_xsM
  · subst heq; exact Sd56_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd56_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd56_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d56_16 : Lower dom_d56_16 roots_d56_16 goalT 4 := Sd56_16_noCircuit

def dom_d48_16 : Nat := 4294901760
def roots_d48_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def Sd48_16_pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def Sd48_16_r1sG : List Nat := [17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def Sd48_16_r2sG : List Nat := [19, 21, 25, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def Sd48_16_mpG : Nat := 2 ^ 12 - 1
def Sd48_16_pool6G : List Nat := []
def Sd48_16_xsM : List Nat := roots_d48_16.map (· &&& dom_d48_16)
def Sd48_16_goalM : Nat := goalT &&& dom_d48_16
def Sd48_16_NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def Sd48_16_dictT : Nat → List Nat
  | 0 => [3435921408, 4210688000, 4289331200, 4293918720, 2863267840, 4244373504, 4291559424, 4008574976, 4042260480, 4278190080, 983040, 50528256, 16711680, 252641280, 5570560, 3342336, 1431633920, 858980352, 4293787648, 286326784, 84213760, 4294574080, 4278059008, 4294705152]
  | _ => []
def Sd48_16_wireAt (i : Nat) : Nat := (Sd48_16_dictT (i / 64)).getD (i % 64) 0
def Sd48_16_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 6, 3], [7, 8, 2, 6], [7, 1, 5, 9]]
  | 4, 0 => [[10, 4, 0, 8, 9], [4, 0, 8, 6, 3], [4, 0, 5, 9, 3], [11, 4, 0, 8, 9], [12, 13, 4, 0], [14, 4, 0, 8, 9], [15, 4, 0, 8, 9], [12, 16, 0, 8], [12, 17, 4, 8], [4, 0, 8, 9, 18], [19, 4, 0, 8, 9], [4, 0, 8, 2, 6], [4, 7, 8, 9, 6], [0, 8, 1, 9, 2], [4, 8, 5, 9, 6], [4, 0, 1, 5, 9], [4, 7, 8, 5, 9], [20, 4, 0, 8, 9], [4, 0, 8, 9, 21], [0, 7, 8, 9, 2], [13, 16, 0, 9], [4, 0, 1, 9, 3], [0, 7, 8, 1, 9], [4, 0, 8, 2, 3], [13, 17, 4, 9], [4, 0, 8, 22, 9], [4, 0, 8, 9, 23], [17, 16, 8, 9]]
  | 5, 0 => [[4, 0, 8, 9, 3], [12, 4, 0, 8], [4, 0, 8, 9, 2], [4, 0, 8, 1, 9], [4, 0, 8, 9, 6], [4, 0, 7, 8, 9], [13, 4, 0, 9], [4, 0, 8, 5, 9], [4, 0, 8, 9], [16, 0, 8, 9], [17, 4, 8, 9]]
  | 6, 0 => [[4, 0, 8, 9]]
  | _, _ => []
def Sd48_16_SS (s j : Nat) : List Nat := ((Sd48_16_stT s (j / 64)).getD (j % 64) []).map Sd48_16_wireAt
def Sd48_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd48_16_SS s j).map (fun w => (w, projBit Sd48_16_r1sG w, projBit Sd48_16_r2sG w))
theorem Sd48_16_SD_eq (s j : Nat) :
    Sd48_16_SD s j = (Sd48_16_SS s j).map (fun w => (w, projBit Sd48_16_r1sG w, projBit Sd48_16_r2sG w)) := rfl
def Sd48_16_htT : Nat → Nat → List Nat
  | 3, 0 => [728484269, 1006504668, 3620617252, 4153313431]
  | 4, 0 => [354366492, 374477354, 786080696, 904753815, 1082317661, 1161621216, 1461040985, 1581841025, 1809926406, 1896830798, 1908764780, 2022980038, 2094566361, 2236349121, 2514369520, 2555676217, 2717023971, 3011498445, 3140370412, 3400193280, 3444164012, 3497400674, 3521286117, 3587162105, 3672249393, 3935126370, 3977552294, 4171772757]
  | 5, 0 => [169540916, 1572111294, 1818043600, 1939136437, 2900326145, 3102980596, 3434434281, 3522783755, 3924227914, 3933957645, 4162043026]
  | 6, 0 => [3924227914]
  | _, _ => []
def Sd48_16_htAt (s i : Nat) : Nat := (Sd48_16_htT s (i / 64)).getD (i % 64) 0
def Sd48_16_idxH (s h : Nat) : Nat := bsr (Sd48_16_htAt s) h 20 0 (Sd48_16_NN s)
def Sd48_16_idx (s : Nat) (zs : List Nat) : Nat := Sd48_16_idxH s (hk 0 zs)
def Sd48_16_CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def Sd48_16_chT : Nat → Nat → List Nat
  | 2, 0 => [582617915, 878092032, 899879368, 1277831528, 1488661701, 1703746563, 1842087956, 1851911416, 2016149123, 2174564368, 2953425624, 3475654124]
  | 3, 0 => [82977049, 267457103, 267852054, 294109765, 316037065, 490098232, 527989372, 657668060, 967539466, 1227179575, 1355788410, 1536884933, 1542537054, 1631487444, 1666912328, 1698232687, 1811265873, 1878016910, 2008667410, 2090482767, 2174805118, 2488231128, 2498708884, 2683064502, 2721363939, 2811125370, 2897983723, 2934640958, 2974277310, 2996526553, 3006227281, 3152047927, 3283450142, 3523293200, 3552018360, 3805457782, 3911693778, 3924227914, 3956310073, 4136509364, 4217061124]
  | 4, 0 => [100595473, 169540916, 329462218, 343273087, 378019111, 430475154, 443915395, 654769663, 721068071, 777276523, 816431779, 1018280755, 1285074479, 1347446157, 1376640096, 1408590067, 1432971559, 1448459093, 1530560647, 1572111294, 1590841901, 1672753602, 1785690758, 1818043600, 1939136437, 1954381146, 1960168791, 1975656325, 1990627196, 2006114730, 2247118962, 2416450342, 2475404318, 2520020613, 2900326145, 3063026170, 3102980596, 3180618454, 3239016455, 3434434281, 3522783755, 3585033810, 3867226623, 3924227914, 3933957645, 3996095980, 4138689260, 4146555492, 4162043026, 4190929354, 4206123993]
  | 5, 0 => [343273087, 378019111, 721068071, 816431779, 1530560647, 1785690758, 2416450342, 3180618454, 4146555492, 4206123993]
  | _, _ => []
def Sd48_16_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(2, 0), (1, 0), (1, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]
  | 3, 0 => [(3, 0), (0, 0), (1, 0), (3, 0), (0, 0), (0, 0), (2, 0), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0), (1, 0), (1, 0), (3, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (1, 0), (3, 0), (2, 0), (2, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (2, 0), (0, 0), (2, 0), (3, 0), (0, 0), (1, 0), (1, 0), (2, 0), (0, 0), (2, 0), (0, 0), (1, 0)]
  | 4, 0 => [(0, 0), (2, 0), (0, 0), (3, 0), (0, 0), (1, 0), (2, 0), (2, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (3, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (2, 0), (2, 0), (2, 0), (1, 0), (3, 0), (0, 0), (2, 0), (0, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (1, 0), (1, 0), (2, 0), (0, 0)]
  | 5, 0 => [(3, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)]
  | _, _ => []
def Sd48_16_chAt (s i : Nat) : Nat := (Sd48_16_chT s (i / 64)).getD (i % 64) 0
def Sd48_16_cvAt (s i : Nat) : Nat :=
  let e := (Sd48_16_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd48_16_cidxH (s h : Nat) : Nat := bsr (Sd48_16_chAt s) h 20 0 (Sd48_16_CN s)
def Sd48_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d49_16 roots_d49_16 4 s ws hint
  | 1 => checkCutEntry dom_d50_16 roots_d50_16 4 s ws hint
  | 2 => checkCutEntry dom_d52_16 roots_d52_16 4 s ws hint
  | 3 => checkCutEntry dom_d56_16 roots_d56_16 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d52_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d56_16 _ hc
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
theorem Sd48_16_z3 : ∀ i, 0 ≤ i → i < 4 → Sd48_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd48_16_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_z4_1 : ∀ i, 16 ≤ i → i < 16 + 12 → Sd48_16_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 4) 12 16 = true)
theorem Sd48_16_z4 : ∀ i, 0 ≤ i → i < 28 → Sd48_16_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd48_16_z4_0 i (by omega) (by omega) else Sd48_16_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_z5 : ∀ i, 0 ≤ i → i < 11 → Sd48_16_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd48_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd48_16_Z 6) 1 0 = true)
theorem Sd48_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd48_16_NN s, Sd48_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd48_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd48_16_z6 i (Nat.zero_le i) hi
def Sd48_16_RootG (s : Nat) : Bool :=
  scr dom_d48_16 Sd48_16_goalM s Sd48_16_pool6G Sd48_16_xsM || Sd48_16_cutHit s (Sd48_16_ori Sd48_16_xsM) || found Sd48_16_SS Sd48_16_NN Sd48_16_idx s (Sd48_16_ori Sd48_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd48_16_rootChecked : span Sd48_16_RootG 4 3 = true := by decide +kernel
theorem Sd48_16_proper_failG : ∀ zs ∈ Sd48_16_xsM.sublists, zs ≠ Sd48_16_xsM → unorientedCov Sd48_16_pairsG zs = false := by decide +kernel
theorem Sd48_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d48_16 Sd48_16_goalM s Sd48_16_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd48_16_rootChecked s hmin (by omega)
  unfold Sd48_16_RootG at hr
  rw [scr_no Sd48_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd48_16_cutHit_sound hcut (Sd48_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd48_16_SD_eq (by decide +kernel) Sd48_16_ori_ok Sd48_16_cutHitH_sound Sd48_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd48_16_ori_ok h))
theorem Sd48_16_noCircuit : Lower dom_d48_16 roots_d48_16 goalT 7 := by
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
theorem low_d48_16 : Lower dom_d48_16 roots_d48_16 goalT 7 := Sd48_16_noCircuit

def dom_d34_2 : Nat := 3435973836
def roots_d34_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d34_2 : Lower dom_d34_2 roots_d34_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2290649224, 2, 3)] (by decide +kernel) (by decide +kernel) low_d35_2

def dom_d36_4 : Nat := 4042322160
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2694881440, 4, 5)] (by decide +kernel) (by decide +kernel) low_d37_4

def dom_d34_0 : Nat := 858993459
def roots_d34_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d34_0 : Lower dom_d34_0 roots_d34_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(855651072, 17, 25)] (by decide +kernel) (by decide +kernel) low_d42_8

def dom_d36_0 : Nat := 252645135
def roots_d36_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d36_0 : Lower dom_d36_0 roots_d36_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(251662080, 17, 25)] (by decide +kernel) (by decide +kernel) low_d44_8

def dom_d40_0 : Nat := 16711935
def roots_d40_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

theorem low_d40_0 : Lower dom_d40_0 roots_d40_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(16711680, 6, 22)] (by decide +kernel) (by decide +kernel) low_d56_16

def dom_d48_0 : Nat := 65535
def roots_d48_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

theorem low_d48_0 : Lower dom_d48_0 roots_d48_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(65280, 6, 14)] (by decide +kernel) (by decide +kernel) low_d56_8

def dom_d32_0 : Nat := 4294967295
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd32_0_pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 14), (6, 22), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (12, 28), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def Sd32_0_r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 9, 9, 9, 10, 10, 10, 12, 12, 12, 17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def Sd32_0_r2sG : List Nat := [3, 5, 3, 5, 7, 14, 22, 11, 13, 25, 11, 14, 26, 13, 14, 28, 19, 21, 25, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def Sd32_0_mpG : Nat := 2 ^ 28 - 1
def Sd32_0_pool6G : List Nat := []
def Sd32_0_xsM : List Nat := roots_d32_0.map (· &&& dom_d32_0)
def Sd32_0_goalM : Nat := goalT &&& dom_d32_0
def Sd32_0_NN : Nat → Nat
  | 3 => 6
  | 4 => 57
  | 5 => 267
  | 6 => 638
  | 7 => 174
  | 8 => 17
  | 9 => 1
  | _ => 0
def Sd32_0_dictT : Nat → List Nat
  | 0 => [3435973836, 4007715040, 4205509290, 4294901760, 4008618666, 4042322160, 4207462600, 4278255360, 4210731690, 3941264106, 4238911656, 4004179626, 2863311530, 4243122408, 4210752250, 4243385580, 4289374890, 3772834016, 4261474304, 3768623264, 4277861114, 4291611852, 4008636142, 4293980400, 3435710664, 4037058720, 65535, 1010580540, 4277074602, 4278190080, 3284386755, 3772817568, 4261476864, 3364407432, 4277010432, 3233857728, 3364391048, 4277071598, 3431499912, 4041269472, 4244438268, 4272619178, 4277857962, 16711935, 4042260480, 4292927712, 4194368000, 4210688000, 4290822336, 3368585352, 4261473792, 3768639648, 4277796864, 4294638330, 4244175096, 4293848814, 4277141504, 1431655765, 4278102698, 3435921408, 3368601800, 4261465088, 4291348680, 4293585642]
  | 1 => [4008574976, 4026593280, 4244373504, 3422604288, 4240490688, 4274782208, 4227922944, 4272597674, 3993038336, 290805077, 4274846208, 1347768405, 4277206768, 4261477888, 858993459, 357897557, 16777215, 842201850, 4244435184, 4278387459, 4205488810, 4277071872, 4278111436, 252645135, 4278120688, 4243651824, 50529027, 22348117, 4244425932, 353719637, 808464432, 4092851187, 3941203968, 16579836, 202116108, 3486502863, 4278059008, 4004162218, 4039164096, 4277202432, 4278519045, 4241292492, 4278979596, 3925928448, 353703189, 67044351, 3925912064, 3941247658, 4173920456, 1162167621, 1364283729, 4281348144, 89478485, 1061109567, 4059107601, 4144959, 4278124286, 3974947040, 4277849088, 4278123258, 4277203184, 15658734, 4277075694, 3937069738]
  | 2 => [4277862138, 4044484881, 4080267264, 4241289216, 3974163680, 51327999, 4279308561, 4092605184, 3452765445, 4241280204, 250482414, 1347442005, 1146438741, 4274847436, 4243648752, 3435184320, 16864597, 235859694, 4274834636, 53678079, 4243639296, 1145328981, 4177053896, 4227858432, 50593791, 3439709445, 3473918976, 3937009664, 16448250, 3486256896, 4278120174, 855257850, 251662080, 2930683566, 100599295, 859045887, 2947525290, 3473919759, 926365495, 4080268083, 2947526575, 855651072, 290787669, 268374015, 3486449664, 4279176975, 4092801843, 3486453519, 4241227776, 53674803, 872363007, 5592405, 858980352, 252641280, 2947481600, 3221274624, 4194304000, 3233808384, 3149638314, 842150450, 235802126, 3149642683, 4092850416, 4004118528]
  | 3 => [252706815, 84215045, 4026531840, 3472936704, 2947198890, 301928959, 3148528554, 3149594624, 4205445120, 286331153, 522133279, 3355443, 3132799674, 3758153728, 986895, 89458005, 4076925696, 3355494400, 4281545523, 3993020928, 4227910656, 4194347520, 4294769916, 50532111, 3368550400, 3422552064, 4092788736, 3486306252, 286392319, 4243587072, 3137387264, 51315471, 286348629, 3772776448, 2880154539, 84279295, 84235605, 4092654576, 2964369584, 2936057600, 3992977408, 2358021260, 3486502092, 4227919872, 50541363]
  | _ => []
def Sd32_0_wireAt (i : Nat) : Nat := (Sd32_0_dictT (i / 64)).getD (i % 64) 0
def Sd32_0_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 6, 7], [0, 1, 8, 7], [9, 10, 7, 3], [11, 5, 6, 3], [12, 13, 7, 3]]
  | 4, 0 => [[14, 15, 7, 16, 3], [12, 0, 17, 18, 3], [0, 19, 20, 7, 3], [11, 5, 14, 21, 3], [0, 22, 8, 7, 23], [12, 24, 25, 7, 3], [26, 27, 12, 7], [12, 0, 5, 28, 29], [26, 12, 30, 7], [12, 0, 31, 32, 3], [12, 33, 5, 34, 7], [12, 35, 10, 7, 3], [36, 5, 37, 7, 3], [12, 38, 39, 7, 3], [9, 40, 41, 7, 3], [12, 0, 5, 42, 29], [43, 27, 12, 3], [43, 12, 30, 3], [12, 0, 1, 44, 7], [12, 40, 7, 45, 3], [0, 5, 46, 47, 16], [12, 40, 7, 48, 3], [12, 49, 5, 50, 3], [12, 15, 7, 23, 3], [12, 0, 51, 52, 7], [12, 15, 7, 53, 3], [12, 54, 7, 55, 3], [12, 0, 17, 56, 7], [27, 57, 7, 3], [9, 40, 58, 7, 3], [12, 59, 5, 6, 7], [57, 30, 7, 3], [0, 22, 2, 23, 3], [12, 60, 5, 61, 3], [9, 40, 7, 16, 3], [12, 40, 7, 62, 3], [12, 40, 7, 63, 3], [0, 17, 64, 8, 7], [12, 0, 1, 65, 3], [12, 66, 40, 7, 48], [60, 4, 5, 47, 7], [0, 11, 5, 8, 29], [22, 54, 7, 16, 3], [12, 67, 5, 6, 3], [60, 11, 5, 46, 3], [4, 5, 14, 7, 21], [12, 68, 40, 7, 3], [22, 5, 10, 7, 3], [12, 60, 5, 69, 7], [0, 14, 10, 7, 3], [12, 70, 40, 48, 3], [27, 12, 30, 7, 3], [35, 40, 71, 7, 3], [0, 17, 72, 2, 3], [0, 72, 64, 5, 16], [0, 4, 5, 2, 29], [12, 54, 7, 21, 3]]
  | 5, 0 => [[12, 9, 70, 40, 7, 3], [0, 9, 5, 7, 16, 3], [12, 0, 5, 28, 7, 3], [73, 12, 0, 5, 7, 3], [12, 0, 5, 74, 7, 3], [27, 12, 40, 7, 3], [75, 12, 0, 5, 7, 3], [12, 0, 5, 14, 61, 3], [12, 0, 5, 7, 62, 3], [12, 0, 5, 7, 63, 3], [12, 0, 22, 65, 76, 3], [12, 38, 5, 7, 21, 3], [26, 12, 0, 5, 77], [78, 12, 0, 44, 7, 23], [12, 0, 39, 7, 16, 3], [43, 57, 35, 40, 3], [79, 12, 0, 5, 7, 3], [80, 12, 35, 40, 7, 3], [12, 35, 40, 7, 48, 3], [81, 12, 0, 5, 7, 3], [12, 0, 31, 82, 7, 3], [12, 0, 5, 7, 83, 3], [0, 22, 5, 84, 7, 3], [0, 17, 22, 2, 7, 3], [0, 64, 22, 5, 7, 16], [59, 0, 31, 14, 7, 3], [12, 0, 5, 85, 7, 3], [12, 60, 5, 86, 7, 3], [87, 12, 67, 5, 21, 3], [12, 0, 5, 6, 7, 3], [12, 0, 22, 44, 88, 7], [78, 12, 44, 7, 23], [87, 12, 67, 21, 3], [0, 11, 14, 89, 7, 3], [90, 12, 9, 7, 3], [91, 12, 0, 5, 7, 3], [12, 60, 5, 92, 7, 3], [12, 0, 17, 64, 44, 7], [12, 40, 29, 7, 48, 3], [93, 0, 5, 7, 3], [0, 4, 5, 47, 14, 7], [26, 43, 87, 78, 12], [12, 0, 5, 42, 7, 3], [12, 0, 65, 5, 34, 7], [0, 51, 11, 14, 7, 3], [12, 0, 39, 29, 7, 3], [12, 0, 5, 46, 47, 29], [43, 94, 12, 95, 3], [22, 5, 7, 16, 21, 3], [26, 12, 9, 40, 7], [0, 5, 40, 71, 7, 3], [12, 35, 96, 40, 7, 3], [33, 22, 5, 2, 7, 3], [97, 12, 0, 5, 7, 3], [12, 35, 30, 7, 3], [26, 98, 12, 99, 7], [43, 12, 0, 5, 100], [12, 0, 17, 72, 65, 3], [0, 101, 5, 20, 7, 3], [12, 0, 4, 65, 5, 29], [0, 11, 14, 40, 7, 3], [12, 35, 66, 40, 29, 7], [12, 0, 11, 44, 5, 29], [12, 102, 40, 29, 7, 3]]
  | 5, 1 => [[12, 0, 5, 103, 7, 3], [12, 0, 2, 23, 3], [12, 0, 17, 88, 7, 3], [12, 0, 5, 7, 104, 3], [22, 5, 2, 105, 7, 3], [12, 0, 22, 5, 56, 7], [12, 0, 5, 7, 106, 3], [12, 107, 9, 40, 7, 3], [12, 40, 7, 21, 23, 3], [0, 11, 5, 46, 14, 3], [12, 0, 1, 5, 7, 3], [108, 12, 9, 40, 7, 3], [109, 12, 35, 40, 7, 3], [0, 110, 111, 5, 7, 3], [0, 22, 5, 8, 29, 7], [12, 0, 5, 112, 7, 3], [12, 0, 11, 5, 52, 7], [78, 12, 0, 65, 23, 3], [0, 25, 14, 7, 16, 3], [113, 12, 0, 5, 7, 3], [114, 12, 0, 5, 7, 3], [12, 9, 40, 29, 7, 3], [26, 87, 78, 57, 7], [0, 4, 5, 14, 29, 7], [108, 12, 40, 7, 3], [12, 0, 4, 5, 32, 3], [60, 11, 5, 14, 7, 3], [12, 0, 5, 7, 115, 3], [116, 12, 0, 5, 7, 3], [94, 57, 95, 7, 3], [90, 117, 12, 7, 3], [12, 0, 40, 7, 48, 3], [12, 0, 5, 14, 69, 7], [12, 0, 5, 118, 7, 3], [119, 12, 0, 5, 7, 3], [12, 0, 54, 7, 16, 3], [73, 0, 5, 7, 3], [0, 5, 120, 7, 16, 3], [78, 12, 65, 23, 3], [12, 0, 121, 5, 7, 3], [12, 0, 5, 122, 7, 3], [26, 12, 17, 40, 7], [93, 0, 111, 5, 7, 3], [0, 64, 22, 5, 8, 7], [12, 0, 31, 123, 7, 3], [0, 19, 101, 5, 7, 3], [12, 4, 5, 7, 21], [26, 117, 12, 40, 7], [43, 12, 9, 40, 3], [36, 0, 5, 84, 7, 3], [0, 17, 22, 8, 7, 3], [116, 0, 5, 84, 7, 3], [12, 5, 40, 7, 48, 3], [12, 0, 22, 124, 7, 3], [26, 90, 12, 35, 7], [125, 12, 0, 5, 7, 3], [43, 98, 12, 99, 3], [79, 0, 5, 7, 3], [73, 0, 101, 5, 7, 3], [0, 25, 14, 29, 7, 3], [67, 0, 51, 14, 7, 3], [12, 40, 7, 48, 3], [12, 33, 5, 126, 7, 3], [26, 0, 127, 5, 7]]
  | 5, 2 => [[12, 0, 51, 128, 7, 3], [12, 0, 5, 129, 7, 3], [12, 0, 5, 130, 7, 3], [12, 24, 5, 7, 16, 3], [12, 0, 102, 7, 23, 3], [12, 0, 5, 131, 29], [12, 0, 132, 5, 7, 3], [133, 12, 0, 5, 7, 3], [12, 0, 5, 10, 7, 3], [12, 0, 54, 29, 7, 3], [12, 96, 9, 40, 7, 3], [22, 5, 2, 40, 7, 3], [43, 0, 111, 5, 3], [12, 35, 70, 40, 29, 3], [12, 0, 5, 7, 134, 3], [49, 22, 44, 5, 7, 3], [12, 0, 5, 2, 34, 7], [12, 9, 66, 40, 7, 3], [12, 17, 40, 29, 7, 3], [12, 0, 5, 70, 66, 29], [22, 5, 40, 7, 16, 3], [43, 87, 78, 57, 3], [12, 60, 59, 5, 47, 7], [12, 38, 5, 7, 55, 3], [78, 0, 5, 84, 7, 3], [27, 12, 7, 3], [12, 67, 0, 5, 52, 7], [12, 59, 0, 5, 32, 3], [12, 5, 15, 7, 16, 3], [12, 30, 7, 3], [12, 0, 5, 135, 7, 3], [0, 11, 5, 8, 7, 3], [12, 0, 136, 5, 7, 3], [57, 5, 137, 7, 3], [0, 101, 5, 14, 7, 3], [57, 59, 5, 7, 21], [12, 33, 5, 105, 7, 3], [0, 11, 5, 14, 29, 3], [138, 12, 0, 5, 7, 3], [139, 12, 0, 5, 7, 3], [98, 57, 99, 7, 3], [0, 14, 40, 7, 16, 3], [12, 24, 5, 29, 7, 3], [140, 12, 0, 5, 7, 3], [43, 12, 17, 40, 3], [12, 67, 0, 5, 8, 29], [0, 5, 84, 37, 7, 3], [0, 14, 7, 16, 23, 3], [49, 22, 5, 8, 7, 3], [12, 0, 22, 44, 7, 23], [12, 60, 5, 141, 7, 3], [43, 117, 12, 40, 3], [57, 0, 142, 7, 3], [0, 5, 46, 14, 16, 3], [12, 143, 5, 7, 21, 3], [12, 0, 17, 89, 7, 3], [78, 5, 84, 7, 3], [144, 12, 0, 5, 7, 3], [12, 35, 40, 41, 7, 3], [43, 90, 12, 35, 3], [57, 0, 44, 7, 23], [12, 0, 17, 82, 7, 3], [12, 11, 5, 21, 3], [145, 12, 0, 5, 7, 3]]
  | 5, 3 => [[12, 59, 5, 14, 7, 21], [26, 43, 87, 57, 0], [26, 43, 12, 35, 40], [12, 5, 14, 146, 7, 3], [12, 5, 15, 29, 7, 3], [12, 143, 40, 29, 7, 3], [12, 60, 67, 5, 46, 3], [0, 4, 14, 82, 7, 3], [12, 0, 72, 64, 5, 29], [0, 72, 22, 5, 2, 3], [116, 0, 5, 7, 3], [147, 12, 0, 5, 7, 3], [12, 0, 5, 148, 29], [87, 0, 101, 5, 7, 3], [149, 12, 0, 5, 7, 3], [0, 72, 22, 5, 16, 3], [12, 0, 5, 150, 7, 3], [26, 12, 60, 40, 7], [12, 67, 5, 14, 141, 3], [87, 0, 101, 7, 3], [12, 35, 151, 40, 7, 3], [152, 12, 35, 40, 7, 3], [12, 0, 8, 7, 23], [0, 22, 5, 2, 29, 3], [12, 0, 25, 7, 23, 3], [117, 57, 40, 7, 3], [93, 12, 0, 5, 7, 3], [0, 4, 14, 40, 7, 3], [12, 0, 25, 7, 53, 3], [12, 59, 0, 5, 2, 29], [22, 5, 8, 92, 7, 3], [12, 0, 22, 5, 18, 3], [38, 22, 5, 7, 16, 3], [90, 57, 35, 7, 3], [0, 4, 5, 2, 7, 3], [22, 5, 8, 40, 7, 3], [12, 0, 5, 7, 45, 3], [94, 12, 0, 7, 23, 3], [79, 0, 127, 5, 7, 3], [12, 0, 153, 5, 7, 3], [12, 0, 154, 5, 7, 3], [87, 12, 59, 5, 7, 21], [12, 35, 40, 58, 7, 3], [87, 12, 59, 7, 21], [26, 57, 35, 40, 7], [12, 0, 22, 65, 23, 3], [33, 22, 65, 5, 7, 3], [57, 67, 5, 21, 3], [12, 0, 5, 7, 48, 3], [12, 0, 44, 5, 50, 3], [57, 0, 65, 23, 3], [12, 60, 40, 29, 7, 3], [12, 0, 51, 89, 7, 3], [60, 4, 5, 14, 7, 3], [0, 155, 127, 5, 7, 3], [26, 43, 78, 57, 5], [12, 35, 40, 7, 16, 3], [0, 31, 4, 14, 7, 3], [12, 49, 5, 92, 7, 3], [156, 12, 0, 5, 7, 3], [12, 0, 17, 76, 7, 3], [12, 60, 5, 105, 7, 3], [38, 22, 5, 29, 7, 3], [98, 12, 5, 7, 21, 3]]
  | 5, 4 => [[12, 0, 157, 5, 7, 3], [12, 67, 5, 14, 21, 3], [12, 35, 107, 40, 7, 3], [12, 49, 5, 158, 7, 3], [0, 5, 47, 14, 7, 16], [159, 12, 0, 5, 7, 3], [43, 12, 60, 40, 3], [26, 94, 12, 95, 7], [12, 0, 5, 8, 50, 3], [108, 12, 35, 40, 7, 3], [12, 59, 5, 14, 86, 7]]
  | 6, 0 => [[78, 57, 5, 40, 7, 3], [26, 160, 87, 12, 0, 7], [0, 22, 5, 7, 16, 3], [43, 78, 12, 35, 5, 3], [12, 0, 5, 8, 29, 7], [12, 0, 25, 5, 29, 7, 3], [26, 12, 0, 5, 120, 7], [87, 78, 12, 65, 7, 3], [12, 67, 0, 51, 5, 7, 3], [87, 94, 78, 12, 7, 3], [12, 59, 0, 5, 47, 14, 7], [87, 57, 0, 29, 7, 3], [12, 35, 5, 40, 29, 7, 3], [12, 0, 72, 22, 65, 5, 3], [78, 57, 67, 5, 7, 3], [87, 12, 161, 0, 7, 3], [12, 60, 0, 5, 46, 7, 3], [78, 12, 0, 5, 47, 7, 3], [162, 12, 0, 5, 14, 7, 3], [163, 12, 0, 5, 14, 7, 3], [12, 35, 40, 29, 7, 3], [12, 164, 0, 5, 7, 3], [26, 78, 57, 0, 5, 7], [0, 22, 44, 5, 8, 7, 3], [43, 12, 35, 0, 40, 3], [12, 67, 0, 14, 89, 7, 3], [12, 0, 5, 151, 40, 7, 3], [152, 12, 0, 5, 40, 7, 3], [78, 12, 0, 5, 2, 7, 3], [12, 0, 22, 5, 88, 7, 3], [78, 12, 5, 7, 23, 3], [12, 67, 0, 165, 5, 7, 3], [94, 12, 0, 5, 29, 7, 3], [43, 12, 0, 17, 5, 3], [57, 0, 5, 95, 7, 3], [12, 0, 5, 46, 47, 7, 3], [166, 12, 0, 5, 14, 7, 3], [12, 0, 65, 5, 167, 7, 3], [26, 12, 0, 5, 89, 7], [43, 12, 168, 0, 5, 3], [12, 0, 17, 64, 5, 7, 3], [87, 57, 0, 44, 7, 3], [43, 87, 12, 0, 22, 3], [43, 117, 12, 0, 5, 3], [169, 78, 57, 5, 7, 3], [26, 12, 0, 5, 70, 7], [12, 59, 0, 22, 5, 29, 7], [26, 87, 12, 168, 0, 7], [90, 57, 0, 5, 7, 3], [78, 12, 0, 5, 7, 16, 3], [26, 78, 12, 22, 5, 7], [12, 67, 0, 5, 148, 7, 3], [12, 0, 22, 65, 5, 29, 3], [12, 0, 5, 14, 141, 7, 3], [43, 87, 57, 0, 5, 3], [80, 87, 12, 0, 5, 7, 3], [170, 12, 0, 11, 5, 7, 3], [171, 78, 12, 0, 5, 7, 3], [87, 12, 0, 172, 7, 3], [43, 87, 57, 0, 3], [12, 22, 5, 95, 7, 3], [43, 12, 35, 5, 40, 3], [78, 12, 14, 40, 7, 3], [80, 87, 12, 0, 7, 3]]
  | 6, 1 => [[26, 12, 0, 5, 46, 7], [57, 59, 0, 5, 29, 7], [12, 0, 5, 29, 7, 173, 3], [78, 12, 5, 47, 7, 3], [12, 0, 44, 5, 174, 7, 3], [26, 78, 57, 5, 7], [43, 12, 35, 40, 3], [12, 59, 0, 175, 5, 7, 3], [12, 0, 65, 5, 176, 7, 3], [87, 12, 0, 4, 5, 7, 3], [177, 12, 0, 65, 5, 7, 3], [12, 0, 4, 65, 5, 7, 3], [57, 0, 65, 5, 29, 3], [87, 57, 0, 99, 7, 3], [160, 12, 0, 22, 5, 7, 3], [12, 0, 11, 44, 5, 7, 3], [78, 12, 5, 2, 7, 3], [178, 12, 0, 44, 5, 7, 3], [179, 12, 0, 5, 7, 16, 3], [0, 5, 14, 7, 16, 3], [12, 0, 5, 40, 58, 7, 3], [43, 78, 12, 44, 5, 3], [87, 12, 0, 4, 7, 3], [26, 78, 12, 5, 95, 7], [26, 57, 0, 5, 40, 7], [180, 57, 0, 5, 7, 3], [43, 94, 12, 0, 5, 3], [12, 35, 0, 5, 70, 7, 3], [43, 87, 12, 59, 0, 3], [26, 43, 12, 35, 0, 5], [12, 0, 5, 2, 40, 7, 3], [87, 12, 0, 44, 29, 7], [87, 12, 0, 64, 5, 7, 3], [181, 78, 12, 0, 5, 7, 3], [12, 0, 64, 65, 5, 7, 3], [26, 87, 12, 0, 65, 7], [12, 0, 5, 120, 29, 7, 3], [12, 67, 0, 14, 40, 7, 3], [12, 143, 0, 5, 29, 7, 3], [87, 12, 182, 0, 7, 3], [160, 57, 0, 5, 7, 3], [12, 49, 0, 44, 5, 7, 3], [12, 67, 0, 5, 47, 7, 3], [26, 57, 67, 0, 5, 7], [87, 12, 0, 64, 7, 3], [78, 12, 5, 7, 16, 3], [57, 183, 0, 5, 7, 3], [12, 60, 0, 5, 47, 7, 3], [12, 35, 0, 5, 46, 7, 3], [171, 78, 12, 5, 7, 3], [78, 57, 35, 5, 7, 3], [12, 0, 101, 5, 7, 3], [12, 0, 5, 40, 7, 16, 3], [26, 12, 22, 5, 40, 7], [12, 67, 0, 5, 46, 14, 3], [12, 0, 11, 5, 29, 3], [0, 22, 65, 5, 2, 7, 3], [12, 60, 40, 7, 3], [12, 0, 5, 7, 16, 23, 3], [0, 5, 84, 7, 3], [160, 12, 59, 0, 5, 7, 3], [12, 0, 5, 184, 14, 7, 3], [43, 12, 185, 0, 5, 3], [78, 12, 186, 5, 7, 3]]
  | 6, 2 => [[43, 87, 12, 0, 14, 3], [12, 59, 0, 5, 14, 29, 7], [12, 0, 5, 7, 16, 53, 3], [87, 163, 12, 0, 5, 7, 3], [163, 12, 0, 65, 5, 7, 3], [26, 78, 12, 5, 14, 7], [57, 0, 5, 7, 21, 3], [57, 35, 0, 40, 7, 3], [187, 12, 0, 5, 14, 7, 3], [87, 12, 0, 8, 7, 3], [12, 0, 65, 5, 14, 29, 3], [188, 12, 0, 22, 5, 7, 3], [26, 12, 60, 0, 5, 7], [87, 163, 12, 0, 7, 3], [26, 78, 12, 189, 5, 7], [78, 12, 72, 5, 7, 3], [78, 12, 5, 190, 7, 3], [181, 78, 12, 5, 7, 3], [180, 12, 0, 5, 14, 7, 3], [12, 35, 66, 40, 7, 3], [43, 12, 0, 5, 120, 3], [26, 12, 0, 14, 40, 7], [117, 57, 0, 5, 7, 3], [12, 0, 65, 5, 66, 7, 3], [78, 57, 5, 29, 7, 3], [26, 169, 12, 0, 5, 7], [179, 12, 0, 5, 29, 7, 3], [12, 60, 67, 5, 14, 7, 3], [12, 49, 0, 5, 8, 7, 3], [43, 78, 57, 0, 5, 3], [80, 78, 12, 0, 5, 7, 3], [26, 12, 0, 5, 2, 7], [87, 12, 0, 66, 7, 3], [12, 59, 0, 17, 5, 7, 3], [12, 0, 44, 5, 70, 7, 3], [181, 12, 67, 0, 5, 7, 3], [87, 12, 164, 0, 7, 3], [12, 0, 191, 11, 5, 7, 3], [12, 35, 9, 40, 7, 3], [57, 35, 5, 40, 7, 3], [12, 168, 59, 0, 5, 7, 3], [87, 78, 12, 40, 7, 3], [67, 0, 11, 5, 14, 7, 3], [192, 78, 12, 0, 5, 7, 3], [0, 22, 5, 8, 7, 3], [57, 35, 40, 7, 3], [12, 0, 4, 5, 82, 7, 3], [12, 0, 11, 5, 128, 7, 3], [12, 0, 44, 5, 46, 7, 3], [78, 12, 0, 44, 5, 29, 7], [78, 57, 44, 5, 7, 3], [87, 78, 12, 67, 7, 3], [87, 12, 0, 9, 7, 3], [43, 87, 12, 168, 0, 3], [12, 0, 5, 14, 7, 21, 3], [43, 78, 12, 22, 5, 3], [193, 78, 12, 0, 5, 7, 3], [43, 12, 0, 5, 82, 3], [94, 57, 0, 5, 7, 3], [12, 35, 0, 5, 47, 7, 3], [87, 57, 59, 0, 7, 3], [26, 171, 12, 0, 5, 7], [26, 57, 35, 0, 5, 7], [26, 87, 78, 12, 0, 7]]
  | 6, 3 => [[12, 22, 5, 40, 29, 7, 3], [57, 0, 5, 105, 7, 3], [59, 0, 4, 5, 14, 7, 3], [0, 4, 5, 14, 7, 3], [178, 57, 0, 5, 7, 3], [12, 35, 40, 7, 3], [78, 12, 0, 194, 5, 7, 3], [12, 0, 5, 29, 7, 53, 3], [26, 98, 12, 0, 5, 7], [43, 78, 57, 5, 3], [87, 12, 0, 195, 7, 3], [80, 78, 12, 5, 7, 3], [12, 0, 5, 7, 16, 55, 3], [12, 196, 0, 5, 7, 3], [197, 12, 0, 22, 5, 7, 3], [12, 60, 0, 5, 29, 7, 3], [43, 78, 12, 5, 95, 3], [43, 57, 0, 5, 40, 3], [12, 59, 0, 5, 131, 7, 3], [87, 169, 78, 12, 7, 3], [78, 12, 198, 5, 7, 3], [80, 12, 0, 5, 40, 7, 3], [12, 22, 44, 5, 92, 7, 3], [12, 0, 5, 131, 7, 3], [170, 12, 67, 0, 5, 7, 3], [78, 12, 199, 5, 7, 3], [12, 0, 65, 5, 200, 7, 3], [192, 78, 12, 5, 7, 3], [26, 12, 0, 72, 5, 7], [12, 35, 0, 5, 7, 16, 3], [78, 12, 4, 5, 7, 3], [12, 0, 44, 5, 148, 7, 3], [12, 0, 111, 5, 7, 3], [57, 185, 0, 5, 7, 3], [78, 12, 0, 5, 8, 7, 3], [12, 22, 44, 5, 40, 7, 3], [87, 201, 12, 0, 5, 7, 3], [201, 12, 0, 65, 5, 7, 3], [43, 78, 12, 59, 5, 3], [87, 12, 59, 0, 5, 29, 7], [78, 12, 44, 5, 29, 7], [12, 67, 0, 22, 5, 29, 3], [12, 0, 14, 40, 29, 7, 3], [26, 87, 78, 12, 5, 7], [26, 78, 12, 65, 5, 7], [12, 0, 4, 5, 40, 7, 3], [87, 201, 12, 0, 7, 3], [43, 12, 0, 5, 92, 3], [193, 78, 12, 5, 7, 3], [202, 12, 0, 22, 5, 7, 3], [26, 94, 78, 12, 5, 7], [87, 12, 59, 0, 29, 7], [12, 0, 14, 29, 7, 23, 3], [203, 12, 0, 5, 29, 7, 3], [160, 87, 57, 0, 7, 3], [78, 12, 64, 5, 7, 3], [26, 87, 78, 12, 7], [12, 0, 44, 5, 40, 29, 7], [87, 12, 0, 65, 29, 3], [87, 180, 12, 0, 5, 7, 3], [180, 12, 0, 65, 5, 7, 3], [43, 12, 22, 5, 40, 3], [12, 60, 0, 44, 5, 7, 3], [94, 12, 5, 95, 7, 3]]
  | 6, 4 => [[192, 12, 67, 0, 5, 7, 3], [78, 12, 204, 5, 7, 3], [12, 0, 44, 5, 158, 7, 3], [87, 12, 189, 0, 5, 7, 3], [12, 0, 205, 22, 5, 7, 3], [57, 67, 0, 5, 29, 3], [12, 0, 5, 46, 14, 29, 3], [12, 189, 0, 65, 5, 7, 3], [78, 12, 194, 5, 7, 3], [26, 87, 12, 0, 40, 7], [87, 180, 12, 0, 7, 3], [12, 0, 5, 70, 66, 7, 3], [12, 0, 5, 14, 105, 7, 3], [94, 12, 0, 14, 7, 3], [94, 12, 95, 7, 3], [87, 12, 189, 0, 7, 3], [206, 12, 0, 5, 29, 7, 3], [178, 12, 0, 5, 14, 7, 3], [12, 35, 0, 72, 5, 7, 3], [12, 0, 22, 5, 89, 7, 3], [193, 12, 67, 0, 5, 7, 3], [43, 78, 12, 5, 14, 3], [43, 180, 78, 12, 5, 3], [12, 35, 0, 107, 5, 7, 3], [12, 0, 17, 22, 65, 7, 3], [207, 12, 0, 5, 7, 3], [43, 12, 60, 0, 5, 3], [12, 67, 0, 64, 5, 7, 3], [98, 87, 78, 12, 7, 3], [12, 0, 65, 5, 126, 7, 3], [26, 87, 12, 67, 0, 7], [43, 78, 12, 189, 5, 3], [26, 43, 12, 0, 22, 5], [169, 12, 0, 44, 5, 7, 3], [78, 12, 5, 8, 7, 3], [78, 12, 5, 208, 7, 3], [12, 0, 22, 5, 82, 7, 3], [108, 12, 35, 0, 5, 7, 3], [12, 0, 5, 8, 92, 7, 3], [12, 0, 5, 100, 7], [12, 38, 0, 5, 7, 16, 3], [87, 78, 12, 35, 7, 3], [57, 0, 5, 89, 7, 3], [12, 0, 5, 41, 7, 3], [43, 12, 0, 14, 40, 3], [181, 87, 78, 12, 7, 3], [12, 0, 5, 8, 40, 7, 3], [43, 12, 0, 5, 47, 3], [57, 0, 5, 70, 7, 3], [26, 43, 57, 0, 5], [12, 209, 0, 5, 14, 7, 3], [98, 12, 0, 5, 29, 7, 3], [12, 0, 5, 29, 7, 210, 3], [87, 12, 0, 5, 7, 21, 3], [12, 0, 5, 29, 7, 55, 3], [57, 0, 5, 82, 7, 3], [12, 59, 0, 65, 5, 29], [87, 12, 0, 7, 21, 3], [12, 0, 5, 77, 3], [12, 67, 0, 5, 8, 7, 3], [78, 12, 5, 66, 7, 3], [12, 0, 211, 4, 5, 7, 3], [12, 67, 0, 5, 14, 29, 3], [12, 0, 31, 4, 5, 7, 3]]
  | 6, 5 => [[12, 59, 0, 5, 70, 7, 3], [12, 0, 5, 2, 29, 3], [12, 0, 5, 8, 158, 7, 3], [12, 0, 44, 5, 212, 7, 3], [12, 0, 44, 5, 213, 7, 3], [12, 33, 0, 65, 5, 7, 3], [26, 193, 12, 0, 5, 7], [12, 5, 40, 29, 7, 21, 3], [78, 57, 5, 95, 7, 3], [12, 0, 127, 5, 7, 3], [87, 78, 12, 29, 7, 3], [26, 12, 0, 99, 5, 7], [12, 67, 0, 44, 5, 29], [78, 12, 9, 5, 7, 3], [43, 57, 35, 0, 5, 3], [43, 87, 78, 12, 0, 3], [12, 59, 0, 5, 46, 7, 3], [80, 12, 35, 0, 5, 7, 3], [12, 0, 72, 22, 5, 29, 3], [12, 67, 0, 5, 66, 7, 3], [12, 67, 0, 191, 5, 7, 3], [12, 0, 5, 29, 7, 214, 3], [87, 57, 0, 65, 7, 3], [12, 0, 5, 66, 40, 29, 7], [78, 57, 59, 5, 7, 3], [12, 0, 22, 5, 7, 23, 3], [12, 0, 72, 44, 5, 7, 3], [12, 35, 0, 5, 7, 48, 3], [78, 12, 0, 65, 5, 29, 3], [179, 12, 0, 5, 7, 3], [12, 0, 9, 5, 40, 7, 3], [57, 0, 5, 92, 7, 3], [43, 98, 12, 0, 5, 3], [12, 67, 0, 5, 128, 7, 3], [0, 101, 5, 7, 3], [26, 43, 12, 0, 5, 14], [12, 0, 9, 40, 7, 3], [26, 98, 87, 12, 0, 7], [57, 0, 5, 7, 23, 3], [215, 12, 59, 0, 5, 7, 3], [87, 78, 12, 44, 7, 3], [43, 181, 12, 0, 5, 3], [12, 59, 0, 14, 82, 7, 3], [12, 0, 65, 5, 131, 7, 3], [12, 38, 0, 5, 29, 7, 3], [160, 78, 12, 0, 5, 7, 3], [87, 12, 196, 0, 7, 3], [98, 12, 0, 99, 7, 3], [109, 12, 0, 5, 40, 7, 3], [12, 35, 0, 64, 5, 7, 3], [26, 87, 12, 35, 0, 7], [87, 12, 0, 11, 5, 7, 3], [12, 22, 65, 5, 105, 7, 3], [87, 178, 12, 0, 5, 7, 3], [12, 0, 72, 64, 5, 7, 3], [12, 216, 0, 5, 14, 7, 3], [87, 12, 0, 105, 7, 3], [43, 87, 78, 12, 5, 3], [57, 217, 0, 5, 7, 3], [180, 78, 57, 5, 7, 3], [43, 94, 78, 12, 5, 3], [87, 12, 0, 11, 7, 3], [87, 178, 12, 0, 7, 3], [12, 0, 4, 5, 123, 7, 3]]
  | 6, 6 => [[12, 0, 5, 148, 7, 3], [43, 87, 78, 12, 3], [78, 12, 5, 218, 7, 3], [78, 12, 59, 5, 29, 7], [12, 0, 5, 213, 8, 7, 3], [12, 0, 5, 29, 7, 48, 3], [12, 0, 5, 14, 86, 7, 3], [87, 12, 0, 219, 7, 3], [78, 12, 65, 5, 29, 3], [12, 9, 5, 40, 7, 3], [43, 87, 12, 0, 40, 3], [220, 12, 0, 22, 5, 7, 3], [87, 78, 12, 99, 7, 3], [12, 59, 0, 5, 40, 29, 7], [12, 67, 0, 5, 221, 7, 3], [78, 12, 222, 5, 7, 3], [26, 78, 12, 5, 40, 7], [12, 9, 40, 7, 3], [169, 57, 0, 5, 7, 3], [223, 12, 67, 0, 5, 7, 3], [12, 0, 65, 5, 40, 29, 3], [12, 0, 5, 14, 92, 7, 3], [12, 5, 137, 7, 3], [12, 59, 5, 7, 21], [193, 12, 0, 5, 29, 7, 3], [43, 57, 0, 44, 5, 3], [207, 12, 0, 65, 5, 7, 3], [160, 78, 12, 5, 7, 3], [98, 12, 99, 7, 3], [12, 0, 99, 5, 29, 7, 3], [78, 12, 168, 0, 5, 7, 3], [26, 78, 12, 67, 5, 7], [26, 12, 0, 9, 5, 7], [12, 35, 0, 96, 5, 7, 3], [12, 59, 0, 14, 40, 7, 3], [87, 12, 67, 0, 5, 29, 3], [171, 12, 0, 22, 5, 7, 3], [12, 0, 5, 58, 7, 3], [87, 12, 67, 0, 29, 3], [12, 59, 0, 5, 2, 7, 3], [12, 35, 0, 5, 66, 7, 3], [12, 0, 142, 7, 3], [12, 217, 0, 5, 14, 7, 3], [224, 12, 0, 4, 5, 7, 3], [26, 12, 0, 5, 95, 7], [171, 57, 0, 5, 7, 3], [87, 78, 57, 0, 7, 3], [12, 0, 5, 200, 2, 7, 3], [12, 0, 44, 7, 23], [43, 192, 12, 0, 5, 3], [43, 12, 0, 4, 5, 3], [12, 35, 70, 40, 7, 3], [12, 59, 0, 211, 5, 7, 3], [26, 169, 78, 12, 5, 7], [181, 12, 0, 22, 5, 7, 3], [12, 59, 0, 31, 5, 7, 3], [98, 57, 0, 5, 7, 3], [26, 90, 12, 0, 5, 7], [12, 0, 102, 5, 29, 7, 3], [12, 0, 22, 5, 76, 7, 3], [87, 78, 12, 0, 5, 7, 3], [78, 12, 17, 5, 7, 3], [26, 43, 87, 12, 0, 5], [169, 12, 0, 5, 14, 7, 3]]
  | 6, 7 => [[43, 193, 12, 0, 5, 3], [0, 22, 5, 29, 7, 16, 3], [171, 12, 59, 0, 5, 7, 3], [0, 111, 5, 7, 3], [12, 0, 107, 9, 5, 7, 3], [43, 12, 0, 64, 5, 3], [12, 0, 225, 22, 5, 7, 3], [87, 12, 0, 70, 7, 3], [12, 226, 0, 5, 7, 3], [12, 0, 5, 7, 21, 23, 3], [78, 12, 168, 5, 7, 3], [12, 0, 11, 5, 89, 7, 3], [87, 78, 12, 0, 7, 3], [26, 43, 87, 12, 0], [26, 201, 12, 0, 5, 7], [12, 189, 5, 40, 7, 3], [43, 12, 0, 99, 5, 3], [181, 57, 0, 5, 7, 3], [87, 78, 12, 22, 7, 3], [108, 12, 0, 9, 5, 7, 3], [12, 0, 5, 47, 14, 29, 7], [12, 186, 0, 5, 7, 3], [26, 87, 12, 0, 99, 7], [87, 78, 57, 5, 7, 3], [78, 57, 65, 5, 7, 3], [98, 12, 22, 5, 7, 3], [12, 60, 59, 5, 14, 7, 3], [227, 12, 0, 5, 14, 7, 3], [94, 78, 57, 5, 7, 3], [87, 12, 0, 46, 7, 3], [12, 168, 0, 40, 7, 3], [12, 67, 0, 17, 5, 7, 3], [228, 12, 0, 44, 5, 7, 3], [87, 78, 57, 7, 3], [12, 0, 5, 2, 126, 7, 3], [12, 0, 51, 11, 5, 7, 3], [26, 12, 189, 0, 5, 7], [12, 59, 0, 72, 5, 7, 3], [43, 98, 87, 12, 0, 3], [12, 168, 67, 0, 5, 7, 3], [26, 160, 12, 0, 5, 7], [43, 12, 0, 5, 8, 3], [0, 11, 5, 14, 7, 3], [87, 78, 12, 95, 7, 3], [87, 57, 0, 40, 7, 3], [43, 163, 12, 0, 5, 3], [12, 0, 9, 5, 29, 7, 3], [26, 12, 183, 0, 5, 7], [12, 0, 5, 70, 40, 29, 3], [43, 87, 12, 35, 0, 3], [87, 78, 12, 5, 7, 3], [108, 12, 0, 5, 7, 3], [43, 181, 87, 12, 0, 3], [12, 0, 40, 29, 7, 23, 3], [87, 78, 12, 59, 7, 3], [26, 78, 12, 35, 5, 7], [87, 78, 12, 7, 3], [12, 161, 0, 5, 7, 3], [90, 87, 78, 12, 7, 3], [87, 57, 67, 0, 7, 3], [12, 59, 0, 5, 123, 7, 3], [87, 12, 0, 92, 7, 3], [80, 12, 0, 22, 5, 7, 3], [78, 12, 11, 5, 7, 3]]
  | 6, 8 => [[12, 0, 5, 95, 29, 7, 3], [12, 22, 65, 5, 40, 7, 3], [78, 12, 5, 229, 7, 3], [12, 17, 40, 7, 3], [43, 12, 0, 5, 66, 3], [12, 0, 5, 84, 7, 3], [87, 12, 22, 40, 7, 3], [26, 12, 35, 0, 40, 7], [12, 0, 11, 5, 40, 7, 3], [192, 12, 0, 22, 5, 7, 3], [12, 0, 5, 7, 16, 21, 3], [78, 12, 230, 5, 7, 3], [43, 78, 12, 5, 40, 3], [90, 12, 0, 5, 29, 7, 3], [80, 57, 0, 5, 7, 3], [117, 12, 40, 7, 3], [87, 12, 217, 0, 5, 7, 3], [0, 5, 14, 29, 7, 16, 3], [12, 33, 0, 5, 2, 7, 3], [87, 12, 231, 0, 7, 3], [26, 12, 0, 17, 5, 7], [12, 0, 22, 44, 5, 29, 7], [12, 60, 0, 65, 5, 7, 3], [12, 0, 232, 22, 5, 7, 3], [87, 12, 217, 0, 7, 3], [87, 78, 12, 14, 7, 3], [87, 180, 78, 12, 7, 3], [170, 12, 0, 5, 7, 3], [228, 12, 0, 5, 8, 7, 3], [26, 12, 168, 0, 5, 7], [90, 12, 35, 7, 3], [94, 78, 12, 14, 7, 3], [87, 12, 60, 0, 7, 3], [201, 12, 0, 5, 29, 7, 3], [192, 57, 0, 5, 7, 3], [87, 78, 12, 189, 7, 3], [26, 87, 12, 0, 22, 7], [26, 117, 12, 0, 5, 7], [43, 12, 0, 9, 5, 3], [43, 57, 59, 0, 5, 3], [160, 87, 78, 12, 7, 3], [26, 43, 78, 12, 0, 5], [57, 0, 44, 5, 29, 7], [12, 0, 65, 5, 47, 7, 3], [0, 127, 5, 7, 3], [12, 0, 22, 194, 5, 7, 3], [26, 87, 57, 0, 5, 7], [26, 57, 0, 65, 5, 7], [87, 169, 12, 0, 5, 7, 3], [87, 12, 0, 47, 7, 3], [78, 12, 67, 5, 29, 3], [12, 0, 25, 5, 7, 16, 3], [12, 0, 64, 22, 5, 29, 7], [26, 87, 57, 0, 7], [26, 12, 35, 5, 40, 7], [12, 0, 5, 7, 48, 3], [224, 12, 59, 0, 5, 7, 3], [43, 12, 0, 5, 95, 3], [57, 0, 99, 5, 7, 3], [87, 169, 12, 0, 7, 3], [12, 198, 0, 5, 7, 3], [12, 189, 0, 5, 29, 7, 3], [224, 12, 0, 5, 7, 3], [78, 12, 0, 5, 46, 7, 3]]
  | 6, 9 => [[87, 12, 0, 2, 7, 3], [26, 12, 35, 40, 7], [12, 0, 5, 2, 105, 7, 3], [12, 67, 0, 5, 40, 29, 3], [43, 87, 12, 0, 44, 3], [201, 12, 0, 44, 5, 7, 3], [57, 0, 194, 5, 7, 3], [12, 0, 17, 72, 5, 7, 3], [12, 0, 5, 40, 41, 7, 3], [193, 12, 59, 0, 5, 7, 3], [43, 90, 12, 0, 5, 3], [26, 94, 12, 0, 5, 7], [87, 12, 0, 5, 7, 16, 3], [12, 67, 5, 21, 3], [80, 12, 0, 5, 14, 7, 3], [87, 233, 12, 0, 7, 3], [98, 87, 57, 0, 7, 3], [12, 0, 4, 5, 29, 7], [26, 12, 0, 5, 105, 7], [87, 12, 0, 7, 16, 3], [78, 12, 5, 89, 7, 3], [12, 0, 65, 23, 3], [43, 201, 12, 0, 5, 3], [12, 0, 64, 22, 44, 5, 7], [26, 12, 0, 11, 5, 7], [26, 178, 12, 0, 5, 7], [12, 189, 0, 44, 5, 7, 3], [12, 204, 0, 5, 7, 3], [163, 57, 0, 5, 7, 3], [78, 12, 5, 70, 7, 3], [26, 43, 78, 12, 5], [87, 12, 0, 234, 7, 3], [87, 57, 35, 0, 7, 3], [12, 0, 96, 9, 5, 7, 3], [87, 78, 12, 168, 7, 3], [78, 12, 5, 82, 7, 3], [43, 87, 12, 0, 99, 3], [181, 87, 57, 0, 7, 3], [12, 59, 0, 5, 235, 7, 3], [236, 12, 0, 44, 5, 7, 3], [87, 78, 117, 12, 7, 3], [12, 35, 0, 40, 29, 7, 3], [12, 0, 44, 5, 14, 29, 7], [12, 22, 5, 29, 7, 21, 3], [26, 43, 12, 0, 5, 40], [43, 180, 12, 0, 5, 3], [12, 0, 17, 22, 44, 7, 3], [0, 22, 5, 2, 7, 3], [207, 12, 0, 5, 2, 7, 3], [12, 0, 17, 5, 29, 7, 3], [78, 12, 0, 5, 7, 23, 3], [43, 12, 189, 0, 5, 3], [78, 12, 5, 46, 7, 3], [98, 87, 12, 22, 7, 3], [26, 87, 12, 0, 14, 7], [87, 12, 0, 72, 5, 7, 3], [12, 168, 0, 5, 29, 7, 3], [57, 0, 5, 66, 7, 3], [117, 12, 0, 5, 29, 7, 3], [228, 12, 0, 5, 7, 3], [12, 0, 99, 14, 7, 3], [87, 12, 0, 72, 7, 3]]
  | 7, 0 => [[12, 0, 5, 66, 7, 3], [78, 12, 5, 40, 7, 3], [12, 59, 0, 22, 5, 7, 3], [87, 12, 0, 5, 29, 7, 3], [87, 12, 0, 29, 7, 3], [78, 12, 67, 5, 7, 3], [12, 0, 9, 5, 7, 3], [57, 59, 0, 5, 7, 3], [26, 78, 12, 0, 5, 7], [12, 67, 0, 5, 40, 7, 3], [12, 0, 5, 95, 7, 3], [87, 12, 0, 44, 7, 3], [169, 78, 12, 5, 7, 3], [90, 12, 0, 5, 7, 3], [43, 87, 12, 0, 5, 3], [43, 87, 12, 0, 3], [201, 12, 0, 5, 7, 3], [12, 59, 0, 5, 29, 7], [26, 78, 12, 5, 7], [12, 0, 65, 5, 29, 3], [87, 12, 0, 99, 7, 3], [12, 59, 0, 5, 14, 7, 3], [26, 12, 0, 5, 40, 7], [180, 12, 0, 5, 7, 3], [12, 189, 0, 5, 7, 3], [160, 12, 0, 5, 7, 3], [12, 0, 17, 22, 5, 7, 3], [26, 12, 67, 0, 5, 7], [12, 183, 0, 5, 7, 3], [78, 12, 0, 5, 29, 7, 3], [78, 12, 35, 5, 7, 3], [12, 35, 0, 5, 40, 7, 3], [12, 0, 5, 7, 21, 3], [12, 35, 0, 40, 7, 3], [78, 12, 0, 44, 5, 7, 3], [12, 0, 17, 5, 7, 3], [87, 12, 0, 22, 5, 7, 3], [12, 0, 22, 65, 5, 7, 3], [12, 168, 0, 5, 7, 3], [87, 12, 0, 22, 7, 3], [117, 12, 0, 5, 7, 3], [78, 12, 5, 29, 7, 3], [43, 78, 12, 0, 5, 3], [87, 57, 0, 5, 7, 3], [57, 0, 65, 5, 7, 3], [12, 0, 5, 40, 29, 7, 3], [87, 57, 0, 7, 3], [12, 35, 5, 40, 7, 3], [12, 0, 5, 29, 7, 23, 3], [12, 35, 40, 7, 3], [87, 12, 59, 0, 5, 7, 3], [12, 59, 0, 65, 5, 7, 3], [78, 12, 44, 5, 7, 3], [87, 12, 0, 5, 7, 3], [94, 12, 0, 5, 7, 3], [12, 0, 44, 5, 92, 7, 3], [87, 12, 59, 0, 7, 3], [26, 12, 35, 0, 5, 7], [87, 12, 0, 7, 3], [12, 0, 44, 5, 40, 7, 3], [12, 0, 5, 105, 7, 3], [12, 0, 11, 5, 7, 3], [178, 12, 0, 5, 7, 3], [43, 78, 12, 5, 3]]
  | 7, 1 => [[12, 67, 0, 44, 5, 7, 3], [43, 12, 0, 5, 40, 3], [12, 0, 65, 5, 14, 7, 3], [12, 185, 0, 5, 7, 3], [87, 12, 0, 14, 7, 3], [160, 87, 12, 0, 7, 3], [12, 0, 5, 29, 7, 16, 3], [12, 0, 5, 120, 7, 3], [12, 67, 0, 5, 29, 3], [78, 57, 0, 5, 7, 3], [12, 35, 0, 5, 29, 7, 3], [12, 0, 5, 89, 7, 3], [12, 0, 5, 70, 7, 3], [12, 0, 5, 66, 40, 7, 3], [78, 12, 0, 5, 7, 3], [26, 43, 12, 0, 5], [12, 59, 0, 5, 82, 7, 3], [87, 12, 168, 0, 7, 3], [78, 12, 22, 5, 7, 3], [12, 0, 5, 82, 7, 3], [12, 0, 5, 46, 7, 3], [78, 57, 5, 7, 3], [12, 67, 0, 22, 5, 7, 3], [78, 12, 0, 5, 14, 7, 3], [78, 12, 5, 95, 7, 3], [57, 0, 5, 40, 7, 3], [43, 12, 35, 0, 5, 3], [87, 12, 0, 65, 7, 3], [78, 12, 59, 5, 7, 3], [12, 0, 65, 5, 105, 7, 3], [78, 12, 5, 7, 3], [57, 67, 0, 5, 7, 3], [12, 0, 5, 46, 14, 7, 3], [12, 0, 5, 92, 7, 3], [12, 59, 0, 5, 40, 7, 3], [12, 0, 5, 40, 7, 3], [12, 22, 5, 40, 7, 3], [12, 0, 5, 7, 23, 3], [12, 217, 0, 5, 7, 3], [78, 12, 5, 14, 7, 3], [180, 78, 12, 5, 7, 3], [12, 60, 0, 5, 7, 3], [78, 12, 189, 5, 7, 3], [26, 12, 0, 22, 5, 7], [12, 0, 14, 40, 7, 3], [12, 0, 5, 47, 7, 3], [26, 57, 0, 5, 7], [169, 12, 0, 5, 7, 3], [12, 67, 0, 5, 14, 7, 3], [12, 0, 5, 2, 7, 3], [43, 12, 0, 44, 5, 3], [12, 60, 0, 5, 14, 7, 3], [12, 35, 0, 22, 5, 7, 3], [12, 0, 72, 22, 5, 7, 3], [12, 0, 5, 7, 16, 3], [12, 0, 5, 47, 14, 7, 3], [12, 35, 0, 9, 5, 7, 3], [87, 78, 12, 0, 5, 7, 3], [78, 12, 0, 65, 5, 7, 3], [171, 12, 0, 5, 7, 3], [57, 35, 0, 5, 7, 3], [87, 78, 12, 0, 7, 3], [98, 12, 0, 5, 7, 3], [12, 0, 44, 5, 8, 7, 3]]
  | 7, 2 => [[26, 12, 0, 5, 14, 7], [12, 35, 0, 5, 7, 3], [12, 0, 22, 5, 29, 7, 3], [12, 0, 72, 5, 7, 3], [181, 12, 0, 5, 7, 3], [87, 78, 12, 5, 7, 3], [78, 12, 65, 5, 7, 3], [94, 78, 12, 5, 7, 3], [57, 0, 5, 29, 7, 3], [87, 78, 12, 7, 3], [12, 0, 65, 5, 40, 7, 3], [12, 0, 22, 44, 5, 7, 3], [12, 35, 0, 5, 14, 7, 3], [87, 12, 0, 40, 7, 3], [87, 12, 67, 0, 5, 7, 3], [57, 0, 44, 5, 7, 3], [87, 12, 67, 0, 7, 3], [43, 12, 0, 22, 5, 3], [12, 67, 0, 11, 5, 7, 3], [12, 0, 64, 22, 5, 7, 3], [43, 57, 0, 5, 3], [80, 12, 0, 5, 7, 3], [12, 0, 5, 14, 29, 7, 3], [12, 0, 65, 5, 2, 7, 3], [12, 59, 0, 4, 5, 7, 3], [192, 12, 0, 5, 7, 3], [12, 0, 4, 5, 7, 3], [43, 12, 59, 0, 5, 3], [12, 0, 44, 5, 29, 7], [26, 87, 12, 0, 5, 7], [26, 12, 0, 65, 5, 7], [193, 12, 0, 5, 7, 3], [12, 0, 64, 5, 7, 3], [26, 87, 12, 0, 7], [12, 0, 99, 5, 7, 3], [12, 0, 44, 5, 14, 7, 3], [12, 0, 194, 5, 7, 3], [12, 0, 5, 29, 7, 21, 3], [12, 0, 5, 70, 40, 7, 3], [43, 12, 0, 5, 14, 3], [98, 87, 12, 0, 7, 3], [12, 67, 0, 5, 89, 7, 3], [12, 0, 5, 8, 7, 3], [163, 12, 0, 5, 7, 3], [87, 12, 35, 0, 7, 3], [181, 87, 12, 0, 7, 3]]
  | 8, 0 => [[12, 0, 22, 5, 7, 3], [57, 0, 5, 7, 3], [12, 59, 0, 5, 7, 3], [12, 0, 5, 7, 3], [12, 0, 5, 14, 7, 3], [87, 12, 0, 5, 7, 3], [12, 0, 65, 5, 7, 3], [87, 12, 0, 7, 3], [78, 12, 0, 5, 7, 3], [78, 12, 5, 7, 3], [12, 0, 5, 40, 7, 3], [12, 67, 0, 5, 7, 3], [26, 12, 0, 5, 7], [12, 35, 0, 5, 7, 3], [12, 0, 5, 29, 7, 3], [12, 0, 44, 5, 7, 3], [43, 12, 0, 5, 3]]
  | 9, 0 => [[12, 0, 5, 7, 3]]
  | _, _ => []
def Sd32_0_SS (s j : Nat) : List Nat := ((Sd32_0_stT s (j / 64)).getD (j % 64) []).map Sd32_0_wireAt
def Sd32_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w))
theorem Sd32_0_SD_eq (s j : Nat) :
    Sd32_0_SD s j = (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w)) := rfl
def Sd32_0_htT : Nat → Nat → List Nat
  | 3, 0 => [1430370004, 2931949802, 3653737609, 3838768164, 3998880192, 4210796752]
  | 4, 0 => [38177813, 152780226, 342635584, 367866281, 374374768, 382106017, 644315386, 690816027, 706174934, 740448024, 924522885, 967958675, 976349762, 1274003543, 1363751625, 1370411523, 1557907273, 1619766821, 1665276872, 1678950355, 1895275015, 1934192152, 2039684074, 2078653368, 2104667254, 2131161398, 2151224030, 2155976978, 2267879618, 2271099351, 2285024839, 2329739166, 2445974459, 2469999404, 2487503281, 2595785830, 2600290721, 2692157554, 2716987005, 2894110790, 3037791146, 3115706677, 3240665028, 3528635549, 3531411939, 3595903187, 3664452436, 3713649207, 3917816351, 3962465672, 4009875841, 4038582953, 4041673047, 4075886294, 4108401979, 4120375978, 4277862685]
  | 5, 0 => [7332038, 90937619, 94752529, 99720230, 137344841, 160764692, 180874692, 181612896, 199220168, 203725059, 215129459, 238714199, 250216258, 298779742, 322610327, 335493287, 343546793, 344837173, 403996881, 417722038, 453114077, 478923070, 512386100, 528949556, 561465241, 575736939, 597166097, 602675662, 603784779, 614740086, 617099962, 623189232, 659315879, 665960113, 687359645, 698636258, 702363175, 703696817, 705353945, 713593144, 749404638, 767125355, 774348025, 819095795, 832517717, 864998556, 869088080, 871312647, 882756834, 895363023, 896960432, 897799666, 905911289, 955850993, 970771193, 981649266, 1012611447, 1067535999, 1092717946, 1112025683, 1115076473, 1119000659, 1127245940, 1140849356]
  | 5, 1 => [1165654676, 1174948098, 1175754247, 1188725684, 1192481590, 1198412735, 1202696835, 1213120328, 1218116120, 1243025431, 1266366914, 1281942583, 1302048390, 1306673490, 1327002422, 1339204119, 1342686382, 1350489875, 1373710474, 1429494136, 1438313775, 1461316346, 1477097700, 1505657908, 1509903529, 1522356869, 1551452861, 1561237800, 1567375371, 1581284992, 1599753535, 1609782662, 1629429843, 1633316319, 1641939192, 1645229177, 1668295394, 1669239525, 1674899365, 1691784010, 1698648946, 1727808309, 1729461905, 1734593311, 1763060617, 1774768271, 1807181971, 1807756913, 1808954910, 1829703466, 1854493272, 1855760437, 1878661052, 1879471526, 1885301086, 1893077503, 1895241153, 1912121957, 1913423760, 1916098703, 1930848238, 1934192152, 1938090714, 1969218652]
  | 5, 2 => [1997711151, 2069625459, 2070146547, 2071181020, 2086623336, 2097598446, 2105841663, 2111380863, 2118213356, 2187617406, 2200033991, 2209968678, 2224794119, 2234765710, 2253795958, 2257389101, 2258870926, 2288710394, 2293761632, 2328313957, 2362384324, 2390689587, 2390866183, 2407042840, 2425251811, 2439106916, 2441016903, 2444007070, 2488892793, 2500966464, 2517269973, 2519643179, 2533518872, 2541433278, 2555399419, 2557604874, 2557664994, 2572588298, 2585363756, 2600340633, 2605213498, 2611200789, 2613569249, 2615302524, 2641400196, 2645462034, 2646948907, 2652546052, 2677274674, 2680881327, 2682208552, 2721348800, 2724087507, 2739149747, 2740128943, 2749073989, 2749661301, 2784645695, 2787909432, 2798892973, 2807202832, 2832176097, 2874112361, 2923737578]
  | 5, 3 => [2948978224, 2951138955, 3006896351, 3011305914, 3031281022, 3046449326, 3061167296, 3079275238, 3082215044, 3118322051, 3135950535, 3145492687, 3145533283, 3261562560, 3266484540, 3270737697, 3272129318, 3307447039, 3307717507, 3317093660, 3349501511, 3352685974, 3398315703, 3398602113, 3414186029, 3431321145, 3439985276, 3445289490, 3466694059, 3473451015, 3486135396, 3490183279, 3496483838, 3508865318, 3524312480, 3535512394, 3577351989, 3583363623, 3586007138, 3588582876, 3601670411, 3655141365, 3695257158, 3710672465, 3716868696, 3732591460, 3761103454, 3801215584, 3832593786, 3833870589, 3858912965, 3873400362, 3878655965, 3881665878, 3898613290, 3909025060, 3911661088, 3949054034, 3971594753, 3998384781, 4017040907, 4029220381, 4038872067, 4061119239]
  | 5, 4 => [4099508918, 4192588934, 4205853299, 4208595159, 4210283233, 4214348764, 4221038926, 4252688056, 4253756162, 4274675554, 4279541203]
  | 6, 0 => [11706713, 15328401, 21349762, 49881321, 55976061, 71846387, 77099267, 79699315, 86595922, 96461583, 102479675, 103324625, 103550921, 109971756, 121028706, 143707400, 147271833, 151775268, 153766935, 158003150, 159082021, 161546075, 170847917, 176493893, 182311095, 195715470, 204788896, 207973359, 213224663, 218190004, 224279274, 239947832, 241023981, 244834534, 253032051, 273024582, 277074094, 292697121, 294267019, 295703513, 304786859, 314178893, 324641684, 324783138, 335999941, 338903088, 341038090, 363951919, 364152703, 365640309, 368935902, 380449554, 390251818, 393822044, 395432089, 404775975, 404853254, 432703442, 444387169, 450963189, 451120036, 451189485, 458611163, 460307075]
  | 6, 1 => [463324529, 467359595, 472526142, 476184758, 481010066, 495257407, 506720585, 507412848, 509911025, 510721295, 512329204, 515962185, 516573323, 528950871, 530730835, 531182442, 537634153, 538142890, 538357258, 539044617, 550544543, 562092653, 566252395, 569194217, 572156081, 572650117, 588662545, 603499347, 606702953, 610330689, 614532827, 617930781, 626611712, 629089173, 631852602, 640148683, 643052590, 644831830, 649883664, 655916463, 657052340, 661953250, 662405425, 681478074, 682142812, 690049799, 710006245, 720581430, 727920788, 757112932, 759853666, 766678203, 766948473, 770244066, 772780788, 783867082, 800484199, 807271273, 808293736, 809934903, 812792104, 813563955, 827521355, 831751844]
  | 6, 2 => [842336539, 858732945, 860801766, 864166291, 869407181, 886630757, 887320121, 892283440, 902665073, 905291764, 907946673, 909964453, 910881377, 919697391, 928555192, 952157966, 953032179, 953498663, 964023467, 986476069, 990691154, 1019060531, 1034755483, 1051655761, 1061210730, 1067676607, 1080745487, 1081208218, 1081838823, 1084439804, 1093783690, 1098083521, 1101945971, 1110546643, 1115710679, 1139719330, 1143386368, 1147996209, 1159959282, 1161161830, 1161415622, 1164774304, 1168867366, 1187425905, 1194477832, 1216692930, 1235022922, 1235730279, 1240132120, 1251407396, 1272064998, 1274096297, 1275429184, 1277543806, 1278693471, 1282527789, 1284947872, 1290961014, 1298634890, 1301230385, 1316675298, 1317562300, 1320303034, 1323915508]
  | 6, 3 => [1336197389, 1349460523, 1357645784, 1373133318, 1384899531, 1387920228, 1393257285, 1403189995, 1404920637, 1408849294, 1411411276, 1418193180, 1455649624, 1462582634, 1468331740, 1476834700, 1482786104, 1485747968, 1486047414, 1489067532, 1489241467, 1495091854, 1497674659, 1501534948, 1503183775, 1505608111, 1510925071, 1511835395, 1512607334, 1515095426, 1524138500, 1531485846, 1537418598, 1537493700, 1538768379, 1547051657, 1549058748, 1554299638, 1564589058, 1564896086, 1575816886, 1584648800, 1585013854, 1592793898, 1598034788, 1601037174, 1604589848, 1607598268, 1609357362, 1613272746, 1614797056, 1620427186, 1626359117, 1636119031, 1638892633, 1640028917, 1648324998, 1652715560, 1669640914, 1670186608, 1675427498, 1683835953, 1687688968, 1696981190]
  | 6, 4 => [1698056062, 1706100894, 1707814378, 1709929517, 1710856305, 1710970305, 1712962812, 1715170407, 1717666775, 1725223672, 1725717708, 1732250459, 1740833873, 1745539340, 1752512290, 1765460617, 1775425936, 1776272881, 1777203593, 1791509746, 1795578029, 1800222644, 1802404170, 1809287637, 1815566557, 1820655429, 1824473264, 1826249584, 1826311562, 1832663624, 1834545665, 1842147079, 1842977157, 1844484198, 1863177869, 1866965283, 1874611854, 1878109892, 1890699545, 1893811090, 1901047987, 1912921257, 1917831251, 1921539041, 1932652418, 1935338956, 1940076543, 1950226013, 1962467320, 1969298662, 1970148116, 1970873960, 1981231457, 1984856612, 1998037853, 2000933359, 2033675884, 2040387712, 2045007788, 2049398536, 2059832076, 2083149813, 2102343655, 2104801718]
  | 6, 5 => [2118207084, 2127575752, 2127699951, 2141223449, 2162033814, 2165667603, 2169806730, 2170743774, 2192758449, 2195435018, 2214278321, 2218513642, 2225576461, 2233315289, 2233894921, 2237507395, 2242628525, 2243238807, 2244550762, 2246052743, 2246326730, 2258874630, 2263712915, 2269255340, 2274561403, 2281971369, 2289414925, 2302398515, 2303117529, 2309583694, 2310213963, 2317570613, 2318512524, 2334060800, 2335253367, 2360672012, 2365745063, 2386760930, 2408292874, 2414294718, 2425132589, 2427539918, 2432350275, 2433085031, 2443436216, 2443596546, 2444422927, 2452031306, 2452303071, 2465074544, 2473370625, 2475475574, 2479098591, 2482436022, 2486151546, 2489075367, 2502528114, 2506385785, 2506752679, 2512376515, 2528388943, 2531006674, 2537967122, 2544969462]
  | 6, 6 => [2549469785, 2561916885, 2569904891, 2578313291, 2581919387, 2603755579, 2609256450, 2620122050, 2627527019, 2634623453, 2638815559, 2638831305, 2639904567, 2655211965, 2657920405, 2661380225, 2683109777, 2690154553, 2691240839, 2695146696, 2704425693, 2708943963, 2712660576, 2728832172, 2735760053, 2746106253, 2752205512, 2768006036, 2776440796, 2784466965, 2792220064, 2792431770, 2793764657, 2796201300, 2798364527, 2808506796, 2814805027, 2828886767, 2864037896, 2877387517, 2884877703, 2895314805, 2898126029, 2915184213, 2924435115, 2941126532, 2947479740, 2950700202, 2978430130, 2985876650, 2998179755, 3000065009, 3004800014, 3007403005, 3011190758, 3026451919, 3028484869, 3035555767, 3039250990, 3059476664, 3063175938, 3065760575, 3066835153, 3082614189]
  | 6, 7 => [3083398617, 3087478851, 3096866296, 3105993762, 3111521962, 3114070172, 3114761029, 3115534911, 3115879427, 3116517754, 3116629554, 3116675093, 3118707038, 3122366253, 3122925321, 3124654886, 3132105529, 3137512263, 3145567725, 3180344217, 3184096298, 3186992742, 3200353935, 3216358130, 3221599020, 3226572854, 3234740915, 3237190909, 3238361288, 3239956352, 3249059328, 3251981242, 3256200182, 3271889230, 3272438755, 3283232697, 3283796090, 3291911330, 3300352817, 3302850221, 3328455404, 3337219124, 3337887597, 3345826040, 3348787904, 3351624751, 3359717980, 3381409309, 3385020391, 3386962512, 3387585428, 3408305163, 3409380211, 3422838137, 3427628994, 3431256730, 3443116528, 3456834403, 3456946692, 3458109897, 3466619663, 3470638204, 3475885275, 3488892779]
  | 6, 8 => [3490388438, 3496585679, 3499414573, 3522599839, 3533873331, 3536327035, 3546875889, 3563686504, 3565791453, 3569527490, 3582288279, 3592001741, 3596701664, 3601509090, 3602206780, 3602548443, 3604289170, 3605173706, 3605442734, 3613758148, 3626209943, 3633508981, 3637222990, 3657766586, 3659820270, 3663262580, 3665444106, 3672204006, 3676085755, 3677078922, 3680092616, 3685265738, 3687513200, 3688878644, 3695848995, 3705187015, 3706017093, 3706158547, 3707356544, 3748602658, 3749846329, 3755842868, 3759830486, 3762975739, 3764010182, 3775358870, 3776807498, 3782048388, 3788777330, 3813265949, 3821924001, 3824425454, 3830245602, 3832338598, 3832564894, 3832593786, 3836834414, 3838027002, 3842077874, 3844308430, 3844482365, 3849749413, 3852321948, 3873432967]
  | 6, 9 => [3874715344, 3888095994, 3892013035, 3898822675, 3899173844, 3899732912, 3901680375, 3911883204, 3938164113, 3949110726, 3949147654, 3970037954, 3971599890, 3972442882, 3993580130, 4007431564, 4010325162, 4011903988, 4020863587, 4027130990, 4028784947, 4030140263, 4036517208, 4041099870, 4049342147, 4056302595, 4060603681, 4061341792, 4061597096, 4073421016, 4080252358, 4095774759, 4096934857, 4098435625, 4098469847, 4111887055, 4113945822, 4119352556, 4123590220, 4126660879, 4127549472, 4129639827, 4151203836, 4151537195, 4157151032, 4157645068, 4160999831, 4163901412, 4191980643, 4192163266, 4194837080, 4197387977, 4197842457, 4208413147, 4223711948, 4233708057, 4243032245, 4243845676, 4272111870, 4274184121, 4288982324, 4289239157]
  | 7, 0 => [120105678, 182934011, 208513500, 219020823, 274551923, 292256004, 293588891, 334835005, 342075215, 369154678, 424259349, 485406191, 507227239, 535380001, 566659387, 622190487, 622749555, 638586893, 666484705, 687800621, 700178169, 726208355, 743383379, 743877415, 783620324, 828279638, 828485374, 852705372, 881233543, 908028538, 931080964, 1007979638, 1058547419, 1063510738, 1118882806, 1126034177, 1150310227, 1155551117, 1176903156, 1205841327, 1205982781, 1232438028, 1255667102, 1276631732, 1281872622, 1309336702, 1332162832, 1332389128, 1350681965, 1387920228, 1432371496, 1437612386, 1443292296, 1447859030, 1469862188, 1470813972, 1487902596, 1491530332, 1503390130, 1520190970, 1520687821, 1549166381, 1556126829, 1580076592]
  | 7, 1 => [1629512963, 1656975266, 1673245972, 1708720998, 1723536182, 1810119931, 1816452490, 1871890797, 1882197603, 1965639447, 2057483655, 2089058549, 2133694618, 2136730750, 2136866745, 2140525960, 2156673123, 2158743449, 2163727432, 2172160657, 2258116059, 2290048937, 2349948099, 2357012797, 2363985747, 2366947611, 2405122219, 2434940213, 2445788701, 2452237904, 2461276235, 2476269604, 2478262111, 2488797911, 2522687375, 2538174909, 2565035596, 2579520172, 2677979977, 2681422287, 2683603813, 2705672907, 2723346722, 2724176800, 2813852061, 2831425656, 2850498305, 2862468137, 2867642954, 2892875051, 2917333551, 2925818959, 2988773059, 3009850061, 3045290697, 3051571708, 3058360916, 3063175938, 3068416828, 3112353830, 3115094564, 3118707038, 3199712167, 3200434828]
  | 7, 2 => [3241871655, 3286321862, 3290130123, 3307398864, 3308739561, 3387585428, 3392826318, 3409588586, 3416451628, 3443116528, 3469724992, 3500984391, 3506467914, 3520015202, 3573806095, 3627305896, 3629337195, 3637768687, 3675113446, 3697721012, 3764090192, 3773434078, 3807824978, 3824425134, 3863891864, 3867076293, 3879379398, 3919829956, 3931057784, 3948034796, 3953275686, 3964598260, 3995269815, 4003565896, 4013305172, 4018679246, 4072907673, 4124676508, 4150319690, 4155463542, 4181552460, 4215005614, 4218418767, 4232824394, 4268162155, 4290579854]
  | 8, 0 => [224001034, 350322539, 506062303, 521549837, 741695889, 1447859030, 1453099920, 1503390130, 2136866745, 2461276235, 2538174909, 2647496902, 3021725603, 3286321862, 3587678926, 3798533194, 3935317490]
  | 9, 0 => [521549837]
  | _, _ => []
def Sd32_0_htAt (s i : Nat) : Nat := (Sd32_0_htT s (i / 64)).getD (i % 64) 0
def Sd32_0_idxH (s h : Nat) : Nat := bsr (Sd32_0_htAt s) h 20 0 (Sd32_0_NN s)
def Sd32_0_idx (s : Nat) (zs : List Nat) : Nat := Sd32_0_idxH s (hk 0 zs)
def Sd32_0_CN : Nat → Nat
  | 3 => 27
  | 4 => 363
  | 5 => 1940
  | 6 => 3527
  | 7 => 400
  | 8 => 14
  | _ => 0
def Sd32_0_chT : Nat → Nat → List Nat
  | 3, 0 => [208735308, 333454612, 514729141, 538238927, 900907955, 901634589, 1290088757, 1445586653, 1552802303, 1696636300, 1808044100, 1952505316, 2064215129, 2469637778, 2786027937, 2949723323, 3338467133, 3431524131, 3450981254, 3576711775, 3825115564, 3863533208, 3877687549, 3952264541, 4067411881, 4137239106, 4151714633]
  | 4, 0 => [28832382, 54480958, 61199060, 63142416, 73072116, 107376354, 112566147, 118174549, 123591940, 134726276, 144379906, 148732343, 161409686, 175930778, 187758814, 198109341, 222624240, 228710829, 232484271, 240391201, 254764447, 258573052, 274583734, 277848829, 283118178, 286903421, 297348934, 298316505, 305571091, 315069838, 316227875, 321250630, 330116838, 331535971, 335413277, 337537834, 358659523, 383578320, 401017451, 402103109, 431389946, 433439702, 444451032, 446681303, 450434383, 465465326, 467467679, 480037708, 498548158, 517168386, 521549837, 522921114, 531194715, 548818631, 556887232, 560714642, 566007510, 571408330, 577200228, 579205893, 579535694, 600416089, 679989913, 682401774]
  | 4, 1 => [686474837, 723749063, 733004784, 733408339, 738850504, 746561520, 756608782, 760741140, 779766783, 792590360, 807271273, 809934903, 825489249, 832917736, 845272298, 875100630, 877493027, 887508050, 908911645, 920577434, 928622320, 948412554, 949344033, 950322691, 964067422, 968491218, 979631182, 997542180, 1002528963, 1014701304, 1024334011, 1040130103, 1042330835, 1046576381, 1072694450, 1091968068, 1092082698, 1102684030, 1106650886, 1117270147, 1131301761, 1141258485, 1155933946, 1162112173, 1174613192, 1190140800, 1193229595, 1210818394, 1217007386, 1257400681, 1263881347, 1277174737, 1292665863, 1308692058, 1325619001, 1329768137, 1335168294, 1341877013, 1344505192, 1349059067, 1350050382, 1361143690, 1375686303, 1379669736]
  | 4, 2 => [1409283791, 1438708702, 1459533390, 1463197696, 1469950343, 1483634610, 1495961538, 1560059749, 1562309152, 1564861340, 1587304379, 1592161790, 1633508514, 1637647602, 1651813609, 1668934653, 1691159818, 1711524687, 1720421116, 1752513000, 1753405227, 1754322154, 1761718174, 1769154349, 1789950651, 1796902930, 1805104005, 1805317057, 1808044100, 1808671320, 1842356516, 1848852598, 1851759351, 1869504921, 1874200446, 1889226812, 1893811090, 1915025183, 1925959805, 1944781073, 1960475284, 1971792027, 2011425512, 2042035364, 2045007788, 2061469354, 2064254072, 2093836763, 2124344468, 2126564362, 2128773368, 2139102974, 2150045833, 2159036254, 2167613580, 2177020329, 2189964439, 2233720458, 2235400506, 2269915364, 2277571010, 2280949134, 2281979788, 2284566665]
  | 4, 3 => [2287627945, 2294712444, 2335253367, 2359364101, 2365313550, 2366857388, 2369687563, 2382221829, 2401492900, 2405125602, 2439106916, 2452219260, 2459494604, 2487421197, 2492386852, 2500966464, 2509234631, 2510358918, 2515971003, 2526398000, 2528534865, 2532081999, 2553826530, 2558260043, 2572175214, 2594997985, 2613980891, 2615131720, 2645919191, 2659678183, 2687861148, 2690154553, 2696829912, 2703369511, 2705023228, 2705308178, 2707060417, 2712660576, 2728832172, 2739294366, 2742403635, 2757414766, 2760181481, 2791159862, 2802607405, 2827197277, 2854917756, 2860673857, 2889538704, 2895314805, 2897680948, 2905132970, 2911378179, 2912464342, 2920301274, 2923436338, 2926470667, 2930910438, 2947057946, 2954346621, 2959005518, 2978430130, 2978970902, 2986614328]
  | 4, 4 => [2998710883, 3011305748, 3020061439, 3034586306, 3051575258, 3076591193, 3087189150, 3104903453, 3105993762, 3106198518, 3109847638, 3113115631, 3118515885, 3120794107, 3128759538, 3132151478, 3136754251, 3137734722, 3165229792, 3166551449, 3167532921, 3175302656, 3177801817, 3196660439, 3211573389, 3229052066, 3238518352, 3245416141, 3249176749, 3252887289, 3267469710, 3280067415, 3281624051, 3288037977, 3296669545, 3297376794, 3299160262, 3329281143, 3334569170, 3337365942, 3375605022, 3383140305, 3403462981, 3407897630, 3416021934, 3416455613, 3426578793, 3434888906, 3451203937, 3476786636, 3483600347, 3491489071, 3506158915, 3522599839, 3524814028, 3597172891, 3600370544, 3620461859, 3628946455, 3635323910, 3662932576, 3706445734, 3747252310, 3756721877]
  | 4, 5 => [3764010182, 3767419646, 3787732082, 3789955824, 3790906429, 3794044416, 3842407456, 3907639106, 3910498877, 3912724015, 3921876946, 3972364153, 3972442882, 3976261947, 3985845334, 3995640064, 4006940355, 4011920703, 4013338320, 4030140263, 4050532705, 4058105885, 4059322838, 4070439470, 4071395528, 4075126956, 4100657163, 4109702054, 4112495637, 4126277450, 4133433898, 4169746712, 4182513008, 4198117049, 4211099881, 4211427722, 4221798121, 4256434140, 4260119229, 4263115509, 4273198134, 4275287533, 4293154739]
  | 5, 0 => [987978, 3726951, 6895859, 10504165, 12419915, 14936614, 18149360, 21137659, 29723594, 31429275, 32933969, 33010188, 37159292, 39549874, 39659443, 39828745, 40634868, 42187617, 43181677, 44110600, 47422677, 47992445, 51226476, 52453641, 56487501, 56911143, 56928042, 59115932, 59491640, 63827656, 64071941, 64533323, 67952034, 72259970, 73498802, 81216369, 84475696, 85896046, 87819334, 89013644, 90792009, 91557499, 91938492, 94856673, 95762867, 97063283, 97832764, 99626712, 114875929, 115607863, 120105678, 120379665, 120409243, 121365706, 135764265, 141779770, 144850708, 152004888, 152664179, 154008628, 156839393, 158501208, 159082021, 159182626]
  | 5, 1 => [159916938, 161546075, 161777913, 162529891, 163051807, 163819273, 163953865, 165854141, 166233136, 167173196, 172983075, 181610569, 188220647, 188346220, 208113735, 211836537, 215664417, 222408938, 224001034, 224158440, 230011526, 232997812, 234383900, 238626183, 240274695, 245200035, 247144764, 250630767, 252443419, 254707284, 255298912, 265219542, 266925233, 268904816, 269873535, 270398435, 272170549, 275453265, 276474833, 283820734, 285589237, 286757555, 291295486, 293588891, 293807968, 296105928, 296662753, 299167208, 301334391, 301665259, 305205326, 307174517, 308742516, 309263578, 310963754, 313060983, 314880323, 314902040, 318055856, 320429093, 325154166, 329905022, 330523954, 334159023]
  | 5, 2 => [334201344, 339714284, 341614629, 342287838, 342649478, 346378090, 352349056, 360849104, 363615819, 366445512, 371412670, 378506100, 383569735, 384203610, 386251094, 390766631, 394323779, 394451542, 395352079, 400592969, 401691299, 405827114, 409217078, 420113639, 421666063, 424259349, 424686422, 425769487, 426343374, 426538611, 429570983, 431272634, 431328516, 434318352, 434348285, 437955817, 440260318, 441836720, 442092544, 450489948, 450782493, 450883179, 451575577, 454239207, 454774208, 454886595, 455671023, 459313102, 463758523, 467507088, 468818221, 476828821, 482165359, 482861783, 483034600, 485829009, 490818979, 491835211, 491917807, 492973042, 496659430, 501969147, 502126471, 502460879]
  | 5, 3 => [506720585, 513771052, 514812517, 515898680, 516767332, 516904538, 521134322, 521549837, 521755165, 522605072, 522900382, 523735612, 527256231, 529258586, 531973340, 532448293, 535380001, 535693373, 536252374, 537166036, 537762600, 539023782, 540000086, 540073907, 540461837, 545700901, 549072539, 550492284, 554089368, 555441742, 556368704, 557964622, 559319680, 559340471, 561462062, 563603289, 564026931, 564683275, 566672910, 569199631, 577973503, 578300965, 578343764, 578549694, 579310327, 579374988, 581215810, 582315965, 583117811, 585516122, 588822596, 590048666, 590295016, 591224473, 593417903, 595450905, 595599708, 596028731, 599652540, 604696823, 605059476, 605861810, 607013321, 607855855]
  | 5, 4 => [609463315, 609478449, 609633347, 614326260, 614394378, 616904255, 616972581, 618444388, 620666752, 622113708, 622190487, 622749555, 622833514, 627658365, 630178493, 631860208, 633670229, 633731970, 635785801, 636043975, 638586893, 643106112, 643292083, 643439369, 644310768, 646733129, 648333488, 649049087, 650710908, 651677672, 651966496, 655009596, 655424972, 656020229, 656152945, 657684338, 659306448, 660547043, 661403073, 661724627, 664972883, 665357608, 666484705, 669142384, 670779317, 671490382, 672097941, 675944271, 682145684, 682519021, 682996219, 683610550, 684806208, 685927974, 687783567, 687800621, 694234181, 697496486, 700087906, 701856517, 702596764, 704761012, 705092130, 707312231]
  | 5, 5 => [707398807, 709632856, 712052578, 714487814, 716517057, 721653827, 726294574, 727726433, 731228636, 734310951, 735799954, 736235649, 739104796, 739392928, 741169060, 741695889, 743877415, 747359642, 748892520, 750752864, 751740173, 751939137, 752894770, 753243041, 760335158, 761610819, 762703083, 763928250, 769985787, 770967259, 777272277, 781248025, 782484385, 783620324, 789821862, 791783739, 793941199, 794447369, 794948004, 798309259, 802003580, 805058096, 807271273, 809381319, 809409899, 809934903, 811734015, 816169581, 816288555, 820541430, 821101437, 822102099, 825721522, 826498359, 827651538, 828279638, 828316559, 828385152, 833134666, 839777324, 843723513, 849677522, 853068341, 859014044]
  | 5, 6 => [865167586, 867760054, 868837173, 873985936, 874548822, 875827151, 880823288, 881233543, 883501753, 888475546, 889966460, 891545241, 895144567, 901113541, 906425143, 906508355, 909220211, 913134786, 917869046, 918335544, 919167114, 920775867, 923380947, 929816160, 932715481, 935062678, 936918198, 936973531, 943031398, 944265048, 945605092, 949879622, 950352091, 950588323, 954597435, 956673355, 957605736, 958597209, 963440694, 969564531, 972742978, 972858114, 976513052, 979039360, 982304635, 982944961, 984702765, 986476069, 986761394, 988254501, 989029710, 990514816, 1000371212, 1001529775, 1006897319, 1009267417, 1013730904, 1014158175, 1016931773, 1018802604, 1019602344, 1022879379, 1025141287, 1025261649]
  | 5, 7 => [1027023849, 1030013131, 1030080955, 1031177036, 1032224532, 1032646468, 1037400857, 1039530929, 1041573301, 1047379909, 1049617661, 1051340833, 1055350831, 1055437084, 1058547419, 1063510738, 1065466115, 1075508897, 1077085506, 1079156917, 1081232463, 1084359794, 1090007707, 1092064509, 1092345001, 1092352882, 1095089151, 1095714298, 1099234520, 1099481573, 1100523275, 1100645417, 1104296124, 1105974523, 1105981886, 1106415160, 1114037340, 1119202841, 1119359930, 1119416998, 1126034177, 1126498326, 1126692717, 1127173304, 1130778153, 1134058136, 1136296871, 1139191099, 1143934267, 1154944005, 1155512343, 1156239742, 1159959282, 1166177140, 1166390631, 1167689803, 1169723115, 1172386745, 1176903156, 1177919333, 1179723216, 1180298374, 1185924949, 1185995097]
  | 5, 8 => [1187100234, 1187344165, 1187391463, 1191010657, 1191921646, 1192157646, 1195557256, 1198055433, 1201051184, 1202534255, 1203109202, 1205982781, 1207203694, 1207513256, 1210049337, 1214573347, 1216305621, 1216692930, 1225757979, 1227916100, 1233886404, 1234117520, 1238627668, 1238758248, 1241971996, 1243105809, 1243582371, 1243859600, 1244984298, 1247387404, 1249976588, 1250736128, 1251459234, 1253150952, 1256029750, 1258468923, 1268429230, 1268855529, 1272943326, 1274140132, 1274234193, 1276798593, 1277041943, 1278136948, 1280396424, 1283012130, 1283150153, 1283160584, 1290165488, 1292045128, 1292665863, 1293163314, 1293308102, 1294847361, 1295712724, 1300684594, 1302245097, 1303962105, 1308361119, 1311202232, 1316627686, 1317269428, 1319201184, 1321383951]
  | 5, 9 => [1322484700, 1330363340, 1331034816, 1331306809, 1331416082, 1332162832, 1332389128, 1337625488, 1338499509, 1345416002, 1347816061, 1349263818, 1350686648, 1351622095, 1353579608, 1360613184, 1361486900, 1365852536, 1366191300, 1367922025, 1378083098, 1384093621, 1387920228, 1391826477, 1393355068, 1394426877, 1398115632, 1400027876, 1401750392, 1402600603, 1404684579, 1405019128, 1405440415, 1407798406, 1408769284, 1409000100, 1423484687, 1430135719, 1432676496, 1433109999, 1435734046, 1435913232, 1437504762, 1441074952, 1444900245, 1446713209, 1447859030, 1449370376, 1451065052, 1454053724, 1456745860, 1458865802, 1461809507, 1462582634, 1466957723, 1469862188, 1474536430, 1478394999, 1480542075, 1482772481, 1483822369, 1483885405, 1484701265, 1485667958]
  | 5, 10 => [1487072926, 1490316854, 1493025732, 1498931687, 1498994005, 1499848386, 1500211065, 1500936512, 1501534948, 1503390130, 1504957284, 1509970979, 1518066067, 1519804931, 1520687821, 1521670078, 1523476242, 1524136505, 1525311284, 1528350811, 1531520263, 1538115394, 1541180869, 1541318400, 1543039476, 1549166381, 1550576254, 1552769001, 1554171012, 1556126829, 1558754464, 1559575712, 1559688175, 1559807550, 1560579443, 1561128981, 1569045884, 1569793941, 1571550082, 1573579366, 1575798491, 1577827113, 1580076592, 1581468880, 1583961530, 1585137960, 1586795495, 1588475543, 1589069660, 1594989951, 1595399271, 1596262287, 1602914433, 1603543983, 1605264956, 1607841799, 1609892972, 1620935593, 1625523585, 1626743265, 1631518595, 1633691579, 1634059538, 1635442837]
  | 5, 11 => [1636816062, 1638281757, 1643668764, 1645274154, 1647719259, 1647991583, 1648324998, 1649277884, 1649625834, 1650930371, 1652275343, 1652779384, 1652984815, 1653338190, 1657567477, 1660320494, 1661775155, 1662049142, 1664679650, 1665579952, 1666476598, 1667684663, 1669943188, 1670755378, 1672170614, 1679937189, 1682819451, 1690625607, 1692526674, 1694100658, 1694676637, 1695672461, 1697133943, 1698353249, 1700960477, 1701364349, 1703695061, 1703880443, 1708720998, 1709238570, 1710969323, 1711774177, 1713721362, 1715032697, 1722583792, 1730919002, 1731068033, 1731624694, 1732394437, 1735410859, 1735445921, 1736244096, 1736868236, 1738821356, 1741484986, 1741639498, 1745539340, 1747430211, 1747458985, 1747603934, 1750002064, 1750372070, 1751798039, 1755907277]
  | 5, 12 => [1758048442, 1758661837, 1761255211, 1765373374, 1766653318, 1769471681, 1769719377, 1775157739, 1777467438, 1778455180, 1779083041, 1782797377, 1783344059, 1784170486, 1785320058, 1785545390, 1786721046, 1786852566, 1788063334, 1791694437, 1791775196, 1797043034, 1798691051, 1800782295, 1812461779, 1812960425, 1814511535, 1814628380, 1819206680, 1821006637, 1822429081, 1824109129, 1824822921, 1825242852, 1831460933, 1833336445, 1833905726, 1835654665, 1836195618, 1840368100, 1840851158, 1844725908, 1845651332, 1847632529, 1848002812, 1849225150, 1849560030, 1851283901, 1855083405, 1857595781, 1857946199, 1859255083, 1860172403, 1864565830, 1865269866, 1865684173, 1866060939, 1868001391, 1869909555, 1871889801, 1871890797, 1873780490, 1875662002, 1877155555]
  | 5, 13 => [1877188835, 1877336215, 1878313049, 1878323556, 1878721871, 1882197603, 1886690209, 1888000060, 1888867545, 1893811090, 1897686926, 1903893321, 1905484237, 1906522576, 1907394996, 1910821549, 1912261339, 1914396933, 1923167330, 1924583563, 1924917810, 1924924480, 1925250251, 1934083195, 1934925445, 1936255937, 1936944528, 1939293166, 1944313796, 1946084242, 1948747872, 1949178632, 1950267291, 1955263635, 1956228997, 1961015337, 1965578782, 1967094537, 1979557671, 1981295585, 1981648888, 1982059047, 1992757757, 1994064933, 1995164294, 1995563734, 2002211731, 2004819706, 2005863337, 2006995337, 2008299522, 2008405108, 2010411884, 2013481570, 2014115162, 2015403364, 2016963316, 2020882987, 2021406659, 2024207720, 2024791918, 2028989290, 2029520254, 2032142114]
  | 5, 14 => [2035723500, 2036068369, 2037280922, 2037704564, 2037762731, 2037886369, 2039364933, 2039742346, 2044595722, 2045007788, 2045695723, 2045790192, 2048893474, 2053910435, 2054251297, 2055464787, 2060617023, 2061061746, 2063458037, 2063614685, 2065216405, 2069465957, 2072294965, 2072353172, 2073642817, 2074689548, 2078433184, 2082110912, 2086160448, 2086666219, 2087822783, 2088009823, 2088130269, 2088141226, 2089058549, 2094173961, 2096510975, 2097230487, 2100547091, 2103610555, 2106498181, 2107306013, 2108365883, 2113957142, 2114863537, 2118103540, 2118392538, 2122836102, 2124950703, 2125644129, 2127112463, 2127526189, 2127549344, 2129624907, 2129742345, 2132726578, 2133694618, 2136866745, 2137174432, 2140525960, 2145139433, 2146454218, 2148828398, 2150879708]
  | 5, 15 => [2152042075, 2157612233, 2157651805, 2159079624, 2160626967, 2163602427, 2164232640, 2165714324, 2166384883, 2168856027, 2169477496, 2172160657, 2173634640, 2174191822, 2175674548, 2176250463, 2177651352, 2177861288, 2178326364, 2180404236, 2181296699, 2184335553, 2184901219, 2186435025, 2189088612, 2189679356, 2201216446, 2201745705, 2207563948, 2210028335, 2216221762, 2217875426, 2217887273, 2220433474, 2222751368, 2224229208, 2229802391, 2230927068, 2231433957, 2231468644, 2232640420, 2233814911, 2234820670, 2235348733, 2236076587, 2237489810, 2249319549, 2251965634, 2252472993, 2255616153, 2256262932, 2258116059, 2258913827, 2265153840, 2267524828, 2268929315, 2269049723, 2269123095, 2278644379, 2279760308, 2280837555, 2281057593, 2281248570, 2283612235]
  | 5, 16 => [2286975957, 2288044713, 2289181582, 2290048937, 2290337801, 2296423255, 2299329029, 2300410086, 2301686721, 2304296356, 2306422665, 2312366854, 2312483700, 2315063026, 2317067373, 2317288164, 2319765833, 2320479968, 2322440567, 2323491343, 2324867873, 2325242981, 2325976960, 2326747104, 2333132988, 2333229677, 2334458857, 2334846940, 2335066548, 2335253367, 2335338941, 2339448293, 2342985991, 2345082937, 2351071656, 2351386358, 2352170908, 2353703616, 2356216463, 2356964880, 2358025838, 2358563841, 2359157587, 2360504217, 2366131703, 2370892495, 2372838750, 2373136476, 2374541011, 2376355138, 2378386805, 2379256378, 2380331764, 2382801809, 2386647443, 2387821132, 2389467251, 2392605750, 2393028637, 2394589351, 2397422202, 2399532814, 2400802536, 2401453905]
  | 5, 17 => [2406654141, 2407459630, 2408218865, 2408520567, 2408968063, 2411551750, 2412946878, 2413097034, 2415111773, 2415536772, 2419271631, 2419416054, 2422313082, 2424927570, 2425402640, 2427834885, 2429782252, 2431283369, 2432392737, 2437540646, 2438522808, 2440020490, 2441918360, 2442165738, 2443654008, 2450140392, 2453493704, 2455238902, 2461276235, 2466488642, 2469914374, 2470413017, 2470954610, 2473923852, 2475922934, 2477607527, 2479727681, 2480330284, 2480803657, 2482411032, 2483131120, 2484101978, 2487112652, 2488797911, 2492585296, 2493478590, 2493832479, 2497240667, 2499805458, 2504615900, 2505143881, 2507895396, 2509234631, 2509939528, 2514796628, 2518246089, 2518927255, 2519003695, 2524479157, 2525640220, 2525972647, 2526733197, 2532066377, 2535171975]
  | 5, 18 => [2536120729, 2537898307, 2539619109, 2542361515, 2542371205, 2543837495, 2549469785, 2549702871, 2553870459, 2554650751, 2554975777, 2555336558, 2561117617, 2561916885, 2565035596, 2567050303, 2568069382, 2569904775, 2573008324, 2573174709, 2574183609, 2575091389, 2575186375, 2579520172, 2582480454, 2594405101, 2597766002, 2598002018, 2599002498, 2602319900, 2608755545, 2609612001, 2612308763, 2613324723, 2615272728, 2615873200, 2622734434, 2628494014, 2628774384, 2631263169, 2631917855, 2632028202, 2643338984, 2643638586, 2653235909, 2654348478, 2658318913, 2665188542, 2666027155, 2667745734, 2674667019, 2677979977, 2681994375, 2687363384, 2689988336, 2690154553, 2691927068, 2697705209, 2697718888, 2698841571, 2701335967, 2701352521, 2701505201, 2702624593]
  | 5, 19 => [2703984717, 2705672907, 2706919338, 2707615979, 2708604802, 2714270582, 2716646295, 2722598623, 2724692442, 2725798317, 2730178714, 2730894704, 2733159398, 2733287991, 2733297869, 2736319177, 2737286947, 2737469873, 2738261188, 2746026243, 2746863967, 2747529791, 2748447920, 2748567994, 2750298066, 2755791148, 2755794014, 2761298974, 2762397950, 2764984508, 2766382303, 2767152268, 2769161203, 2771965610, 2771971885, 2780882842, 2782267310, 2787962633, 2790634318, 2797312203, 2798555194, 2798737263, 2801053999, 2801059174, 2803415229, 2803727766, 2804593048, 2806351492, 2806764124, 2808444959, 2813852061, 2818263794, 2820120283, 2821061217, 2821399356, 2824043125, 2825361173, 2825596504, 2826559975, 2829553371, 2831425656, 2836675384, 2836756505, 2836921651]
  | 5, 20 => [2837232813, 2838692023, 2842116241, 2843186192, 2845559542, 2846753650, 2850266791, 2850498305, 2852297947, 2852818089, 2853821291, 2857426219, 2858378517, 2860158065, 2862468137, 2864957238, 2865096524, 2865611973, 2868348718, 2872669001, 2875635937, 2875651383, 2878032816, 2879827271, 2881072809, 2882810539, 2885478423, 2890815035, 2892875051, 2895082956, 2900248195, 2900366744, 2900930597, 2901149363, 2901600935, 2903642542, 2905738308, 2908756181, 2910300605, 2913102938, 2913765054, 2916981200, 2921644607, 2923652324, 2927452135, 2929815293, 2930772933, 2932806628, 2933218338, 2935881968, 2938234622, 2943255651, 2945747575, 2945933173, 2948541113, 2950963550, 2952331946, 2953641179, 2954458943, 2956124204, 2960190514, 2961330799, 2961411357, 2966538468]
  | 5, 21 => [2968708506, 2971316981, 2974815003, 2976557871, 2982279916, 2983308206, 2984205899, 2990369702, 2996880379, 2998710883, 3000065009, 3003715446, 3004264143, 3004844122, 3011013790, 3016800374, 3017143492, 3017196861, 3020287548, 3025591271, 3026848081, 3027328312, 3029148529, 3032070794, 3032512384, 3037572488, 3041939453, 3045290697, 3046973229, 3049838259, 3052327757, 3052606395, 3054335580, 3054569385, 3055774077, 3072624332, 3075112418, 3079306211, 3083669822, 3086273342, 3086350655, 3086830771, 3086983533, 3089405810, 3090506228, 3090521955, 3091284014, 3092129717, 3098019700, 3099443661, 3099553854, 3102439126, 3103335651, 3104747592, 3105993762, 3107394547, 3112353830, 3113123974, 3113572763, 3113934466, 3115460857, 3117147092, 3120494683, 3121155680]
  | 5, 22 => [3121229439, 3121409334, 3122827157, 3123539860, 3124444011, 3124486450, 3131452084, 3136418353, 3138376352, 3142401782, 3142675769, 3144936910, 3147119453, 3148826444, 3149127200, 3150444880, 3151188812, 3153852442, 3156858407, 3157975782, 3159207388, 3166904143, 3169411936, 3174464043, 3175674038, 3180017753, 3180868133, 3181260117, 3182903876, 3183820757, 3186992742, 3190723886, 3192621685, 3193312156, 3198190349, 3198576182, 3199712167, 3203807480, 3208141020, 3208415384, 3208789841, 3210069664, 3212451499, 3214394403, 3215249820, 3224943036, 3226572854, 3226876060, 3229162574, 3230409839, 3233457204, 3233569928, 3236334579, 3237646413, 3238498139, 3238518352, 3242906826, 3245218682, 3251303850, 3253983903, 3257766647, 3260326209, 3261138918, 3263182025]
  | 5, 23 => [3265256118, 3265913796, 3266803450, 3271889230, 3273240373, 3275037537, 3275373040, 3276597064, 3279490526, 3286530803, 3288134716, 3294067362, 3294638893, 3296690085, 3299947534, 3307398864, 3307582308, 3308273077, 3308739561, 3308873968, 3310110669, 3311278464, 3314545087, 3314701794, 3314997805, 3316670018, 3317028845, 3321055283, 3326139814, 3331952582, 3332693404, 3333110930, 3333675763, 3337110336, 3339482908, 3340881972, 3342784603, 3343531278, 3344538192, 3346836165, 3347852682, 3349152353, 3351372541, 3352914035, 3354120554, 3355427730, 3355661119, 3356223126, 3362436107, 3362859485, 3362869911, 3364240386, 3365099737, 3370994443, 3372817628, 3373041876, 3374587497, 3379766643, 3380202514, 3382751725, 3385813757, 3386048213, 3393609640, 3394335597]
  | 5, 24 => [3394603334, 3396717478, 3398845410, 3400059013, 3401509040, 3403174101, 3403506637, 3405033225, 3408073575, 3408314486, 3412309832, 3415870854, 3420795215, 3424014946, 3428798086, 3430806565, 3432337647, 3434316161, 3434535789, 3436662834, 3443116528, 3443512583, 3444996992, 3445658264, 3445818824, 3445890563, 3446510257, 3448257160, 3452090003, 3452591677, 3452824981, 3456140227, 3456346520, 3456834403, 3456906882, 3457253874, 3457329806, 3459436610, 3462863085, 3466461379, 3467068739, 3467462346, 3468402819, 3468445604, 3472149233, 3472871532, 3474066336, 3475361038, 3476058728, 3477590665, 3479025654, 3481267897, 3481268488, 3481896754, 3482107197, 3485706013, 3486508935, 3487712837, 3490563424, 3496083703, 3506129063, 3507112305, 3509127998, 3509629237]
  | 5, 25 => [3514573524, 3515427712, 3515920464, 3516024751, 3522599839, 3524707649, 3536049236, 3536430003, 3538206431, 3544350368, 3544834422, 3551898539, 3554269444, 3554764373, 3556857437, 3560351689, 3561151247, 3562730592, 3565531925, 3565733277, 3568286500, 3573022111, 3573981712, 3574706928, 3578624531, 3582016741, 3586606925, 3591495735, 3597792447, 3602548443, 3602589736, 3602966678, 3606318195, 3608340391, 3616463746, 3621691537, 3621704636, 3622291208, 3622795992, 3629385245, 3630412520, 3637387818, 3638969769, 3644210659, 3644490405, 3645981102, 3646032292, 3647836106, 3651729070, 3653305981, 3654691006, 3656114334, 3657364525, 3660324696, 3660382255, 3661519826, 3672274423, 3674894079, 3675259133, 3679227672, 3680092616, 3681672885, 3683067598, 3688109901]
  | 5, 26 => [3691123284, 3692944422, 3694474729, 3694500869, 3696048485, 3697796047, 3701898854, 3702944649, 3706445734, 3709516358, 3714596327, 3722101950, 3723601361, 3725259658, 3727001460, 3731837767, 3739284354, 3746107826, 3748522648, 3752664117, 3754412060, 3757500018, 3757514172, 3758945279, 3759132211, 3759245442, 3759568189, 3760163648, 3761197073, 3761371651, 3762046214, 3762142229, 3763389989, 3764010182, 3764090192, 3766618586, 3766991539, 3769583357, 3772148699, 3773071218, 3773434078, 3773765941, 3774468290, 3782460431, 3783840698, 3785010704, 3785381388, 3786046757, 3786618413, 3792618543, 3803649113, 3803857151, 3805485801, 3807143620, 3809252716, 3812560266, 3821623998, 3825735827, 3825867637, 3826055759, 3828967522, 3833537488, 3834436727, 3835843953]
  | 5, 27 => [3837046432, 3838452190, 3839778656, 3844482365, 3847502921, 3850097090, 3851473545, 3852566047, 3852934011, 3860849009, 3861536203, 3864362357, 3867076293, 3869332239, 3872410823, 3873328238, 3875746417, 3876063992, 3876908254, 3877325714, 3879379398, 3881266927, 3883006741, 3885051681, 3887974828, 3888095994, 3889683070, 3890038762, 3891130361, 3903034021, 3903787664, 3909827146, 3910436162, 3912371162, 3915961303, 3916003333, 3916199375, 3919138009, 3924686949, 3925123728, 3925143133, 3931057784, 3931443811, 3932636775, 3934061508, 3935334901, 3936578086, 3940436998, 3941721458, 3943085062, 3950570275, 3952770476, 3952862086, 3955315389, 3959238980, 3960923105, 3964124400, 3964598260, 3968899895, 3969043466, 3973010171, 3975071235, 3977453665, 3979494365]
  | 5, 28 => [3980055738, 3984156234, 3984734186, 3985392232, 3988405958, 3990137181, 3990571073, 3992787015, 3994751409, 3995269815, 3996841489, 4001920401, 4003491775, 4003565896, 4010325971, 4013024132, 4013305172, 4014652729, 4015576320, 4016624397, 4019758155, 4022746102, 4025389143, 4027911714, 4029020636, 4029299582, 4032302955, 4033210951, 4034127774, 4037511585, 4037543845, 4038509840, 4039769159, 4040495513, 4041408458, 4041766235, 4044337369, 4045798569, 4047349811, 4048517292, 4048590512, 4057437888, 4060211750, 4061341792, 4061632860, 4066015214, 4067218833, 4072036274, 4072907673, 4078573152, 4083746208, 4084254630, 4086918260, 4086962402, 4087834055, 4088417660, 4099868469, 4104092406, 4105189203, 4106682657, 4107065280, 4107274320, 4110287024, 4112018955]
  | 5, 29 => [4114956170, 4116801795, 4116884193, 4119747200, 4120987719, 4126462024, 4128605997, 4129827005, 4130293744, 4133357917, 4139077754, 4139704788, 4145963818, 4147177319, 4148292085, 4148330281, 4148864659, 4149096431, 4150501476, 4152749562, 4154764071, 4155985665, 4156315069, 4163167596, 4165184221, 4165601291, 4165918834, 4170954853, 4172402093, 4173769255, 4175972644, 4177245004, 4184840987, 4187522914, 4192412061, 4192631266, 4193406272, 4196479437, 4197451956, 4199199260, 4201148020, 4204630323, 4205037134, 4205605677, 4218418767, 4221648866, 4222206181, 4223702556, 4226270362, 4226823665, 4232824394, 4233163273, 4237695290, 4239409164, 4240665631, 4241077187, 4244655738, 4244806731, 4246332055, 4250286315, 4252486839, 4256032037, 4257765735, 4258337763]
  | 5, 30 => [4259437800, 4262351595, 4264381114, 4267935894, 4268089197, 4268461662, 4268605501, 4271048788, 4272143869, 4272370165, 4272985643, 4274556123, 4274979765, 4275033420, 4276099174, 4276496152, 4277179966, 4277237979, 4283850232, 4292872662]
  | 6, 0 => [33900, 2810790, 3140426, 4650166, 5327839, 9016235, 13285837, 13414951, 15464364, 16234917, 16646372, 18971110, 25931558, 26022519, 26863891, 27410804, 31429275, 31852112, 31890611, 32082806, 33623501, 34645650, 39800859, 40048112, 40563480, 40954311, 43181677, 43557840, 43681377, 45349037, 45526799, 46257739, 48599541, 49126265, 52989966, 53694693, 54584764, 54894154, 56577530, 56623653, 56928042, 57879237, 58536673, 60919540, 62754361, 64037437, 65616741, 65882859, 66325443, 68563653, 70381688, 70659026, 71006098, 71050442, 72456073, 73348712, 75319527, 76968605, 80789718, 81497634, 82791966, 83162019, 83683066, 83710204]
  | 6, 1 => [85400913, 85456061, 87406073, 89095828, 89393658, 92872771, 95172527, 97946788, 99472868, 102161165, 103120479, 103176604, 103822587, 104590506, 104618144, 105035814, 106473133, 108050238, 108542212, 110971167, 115934244, 118347000, 118578437, 120105678, 120379665, 122361593, 125123637, 126710546, 126841766, 126918143, 128346273, 128406298, 130167535, 131029546, 131518400, 132088335, 133557013, 133935842, 134201673, 134777911, 135808610, 137568890, 138008792, 138555927, 138631168, 139241304, 139555067, 139736456, 140392219, 141174623, 142395141, 142907428, 143597523, 145795853, 148403871, 149354747, 151244537, 151296144, 151875252, 152004888, 152585234, 156673467, 158085089, 158651579]
  | 6, 2 => [158770896, 158919217, 160184676, 161638598, 162688798, 163239116, 163581338, 164195100, 165705416, 165809494, 165854141, 166812312, 167170240, 167207040, 168497638, 173088070, 173675992, 174109537, 175187838, 175846372, 175949270, 176123174, 176370786, 177347776, 178525727, 178804444, 179275277, 179684305, 181867811, 182644861, 182657409, 182817749, 182934011, 183135365, 184384260, 184860880, 185816988, 186195971, 187998842, 190216295, 191676666, 192479251, 195457185, 196716211, 202700245, 204427830, 205347550, 207074134, 208113735, 208354902, 208513500, 209616357, 210455687, 211388278, 212236745, 214480031, 219020823, 220107376, 221110900, 224001034, 228506319, 230718938, 237831198, 239915360]
  | 6, 3 => [242560265, 245747395, 248128872, 249713079, 252630268, 252767714, 253074970, 255450987, 256628560, 256762274, 257068976, 262019307, 265004161, 265028191, 267053859, 267134472, 268904816, 268912308, 273844220, 274551923, 274582979, 275817804, 276495189, 276674731, 278101357, 280707076, 280831176, 282891197, 283837838, 284700592, 285903313, 286962201, 291378705, 291849614, 292256004, 293333676, 293588891, 293876662, 296810120, 298091365, 300308940, 301177948, 301592016, 301823695, 301908178, 302275909, 305602113, 307066302, 307645666, 310789009, 311050317, 311379967, 312039140, 312344133, 313007068, 314405189, 314902040, 314937959, 318341578, 319777680, 320328174, 320429093, 322433857, 322739079]
  | 6, 4 => [324984283, 325200752, 325468747, 326177400, 326864035, 327288622, 328941641, 329429489, 333170595, 333723066, 334473977, 334534953, 334761249, 335253124, 336722329, 337966901, 338991416, 338999180, 340251730, 340644407, 341695526, 342075215, 343913871, 345360758, 345770259, 349256087, 350322539, 350419033, 350432009, 351238385, 352002332, 352848449, 354048115, 356709048, 359895113, 362294649, 362772528, 363982447, 365692259, 367516013, 368313014, 368418846, 369154678, 369262637, 369936289, 370609618, 374202830, 374705776, 375102222, 376181158, 377369127, 380351522, 382395135, 384977938, 385665390, 386700640, 388181719, 388229126, 389108687, 390292349, 393892156, 395031241, 395495591, 396015365]
  | 6, 5 => [397064283, 398079095, 398460594, 399637753, 400672979, 400723498, 401847053, 401989532, 403954258, 404018921, 404307714, 407520559, 408771815, 410016865, 410455063, 410499941, 412984783, 413945739, 414909965, 420752672, 421223359, 423091013, 423844114, 424259349, 427291943, 427330683, 427924628, 428000810, 428028658, 428259787, 429222295, 429570983, 429875091, 430301459, 432358195, 433473586, 435677999, 438089513, 440983016, 442709598, 443488344, 446328612, 450231151, 451522257, 451801696, 451878249, 452208064, 453079832, 453457623, 455927890, 456877711, 458605053, 459071139, 467392787, 467507088, 468767498, 469218303, 471878814, 472234309, 472365245, 472583942, 474897258, 479882791, 479940519]
  | 6, 6 => [480243959, 480657974, 482557520, 482861783, 483449566, 483840596, 485207454, 485406191, 486071521, 489478053, 490295626, 491977867, 493620613, 494488138, 495584142, 495963856, 498418190, 499286839, 500172389, 500794739, 502703882, 503659080, 505762251, 505897113, 506062303, 507227239, 507463667, 508959746, 510119483, 510226478, 511558958, 511711665, 512487188, 513734943, 514136153, 515738807, 517176134, 518313597, 519892467, 520061779, 521549837, 522900382, 523059942, 523484936, 523495639, 525537847, 527152246, 528934761, 530419276, 530428358, 530629219, 531109806, 531973340, 532448293, 532659990, 532826564, 532888005, 533054268, 535380001, 536252374, 536652676, 537748154, 540000086, 543116556]
  | 6, 7 => [549166227, 551373239, 551538502, 552634736, 553083432, 553830250, 553949290, 554722900, 557845952, 558498950, 558612961, 558863278, 559687251, 562240688, 562399681, 562401825, 564683275, 565998176, 566659387, 566756059, 567640571, 569199631, 569972806, 572248418, 573051010, 574171827, 577498926, 578513439, 579374988, 579917105, 582188240, 582448713, 583437261, 583684740, 584125913, 586452876, 587125152, 590380674, 591440533, 591847751, 593417903, 595940157, 601181047, 603564738, 604256348, 605240666, 606671474, 607262021, 607627163, 607935865, 612393026, 613985839, 614144061, 614394378, 615070451, 617279751, 619827634, 622190487, 624292126, 626001506, 626317668, 627748476, 628470415, 629950478]
  | 6, 8 => [630178493, 632905441, 634583508, 639488178, 640640736, 641199804, 641893699, 641965386, 642452610, 642751068, 643780642, 644405401, 644647069, 646078847, 647796102, 649229912, 649887959, 650997171, 651110540, 651323906, 651471257, 653272597, 656040733, 657037142, 660630703, 662066579, 662603605, 662758859, 665323925, 665882993, 666484705, 666650227, 666811440, 667810700, 667966738, 669775910, 672313087, 672631632, 674927186, 678076634, 681155022, 681343144, 681350407, 681720331, 682008952, 682519021, 682996219, 684934954, 685202636, 688872834, 689911115, 690737059, 693447906, 693836153, 694006381, 695942891, 697496486, 698569923, 700178169, 700324562, 701246549, 702851723, 703007835, 704249570]
  | 6, 9 => [704761012, 706250870, 707815042, 708015709, 708956832, 709490460, 709618143, 710921966, 711093119, 714686847, 715677486, 716517057, 719649742, 721473773, 721653827, 723225071, 723854820, 725034114, 726930220, 727897941, 728389881, 728756984, 730838553, 730934059, 731150196, 741695889, 743383379, 743877415, 744319998, 746430105, 746987534, 748298698, 748995449, 751740173, 753200320, 753792030, 754623150, 755526053, 755938775, 756359592, 756777649, 757883076, 759153107, 759780670, 760146138, 760995005, 760998616, 762327664, 762485807, 764393997, 765961935, 767267182, 768132790, 770338481, 771583263, 772248648, 774885346, 774929399, 776211186, 777078361, 779163163, 781804036, 781880486, 783620324]
  | 6, 10 => [783904157, 784728642, 785404752, 786711191, 787010853, 788956067, 789788963, 790477015, 790827530, 792128194, 793042508, 794948004, 796315169, 797291570, 798372447, 799306748, 799846628, 801964809, 802070573, 807228571, 808443933, 811057153, 813958511, 814684207, 816387357, 820230914, 821207460, 823209220, 823261649, 824342045, 824872893, 825233134, 825989288, 826077311, 826753762, 826828424, 827422106, 827821334, 828279638, 828485374, 828760584, 831488166, 834011606, 834781750, 835549792, 836308196, 837750721, 838198639, 839114548, 839115488, 839717710, 841407632, 842895607, 843523331, 844471269, 846729887, 847469432, 849677522, 849760664, 850287085, 852278056, 853906858, 854828766, 854837848]
  | 6, 11 => [855001554, 857119792, 857150845, 859010865, 860087194, 860220342, 861062166, 861642437, 862802304, 864213664, 865746009, 868095034, 871285642, 871413076, 872889298, 873091220, 873555773, 874167445, 874262918, 876127013, 876205422, 876270466, 878740320, 878935199, 879224010, 879354353, 880375899, 880630178, 881233543, 882359524, 882924864, 883188447, 883352434, 884001679, 884569724, 884795393, 884820042, 887526706, 888812283, 890407666, 891539718, 892017357, 892020965, 896657908, 897501700, 897831843, 898073231, 898396628, 899683792, 900203513, 900282927, 901113541, 904001866, 904378657, 904856411, 905342563, 906597730, 906753541, 907027252, 907119501, 907694440, 908028538, 908278017, 908433978]
  | 6, 12 => [911418380, 913377508, 916753346, 917802550, 921369943, 921581271, 922002569, 924366981, 928622320, 928920288, 929826804, 930944969, 931080964, 931736522, 936122850, 936630526, 936680279, 936918198, 938177515, 938973745, 939106383, 941094227, 941825294, 943322450, 943333599, 945310386, 953436396, 954806879, 956832174, 958602640, 962108640, 962431853, 962488247, 962714543, 965609294, 965870445, 967171563, 967306340, 967516306, 967729137, 971886225, 972759527, 974586818, 976463946, 976693432, 976901043, 978021835, 978309606, 981630656, 983724314, 983766643, 984004507, 985201397, 985527415, 986256639, 986490459, 989634184, 989779129, 992884692, 994705156, 1001038735, 1002279748, 1003766376, 1005675858]
  | 6, 13 => [1007979638, 1008060419, 1008651603, 1008918667, 1010739326, 1015871750, 1015872419, 1018245643, 1020607858, 1021052672, 1022979413, 1023591968, 1027417325, 1027634550, 1028936547, 1029056640, 1029072341, 1029277852, 1030397337, 1030691936, 1031179479, 1031953380, 1032224532, 1034614029, 1034840325, 1036634126, 1039719530, 1039942352, 1041058515, 1043059885, 1045013651, 1045394743, 1046414871, 1047484327, 1048023204, 1048425690, 1049324901, 1050643479, 1051340833, 1052174794, 1055261152, 1055917327, 1061830135, 1062264440, 1063510738, 1068858294, 1071074610, 1073195128, 1074049599, 1075613288, 1076670067, 1076997668, 1077340902, 1078184445, 1079229885, 1081960987, 1083554971, 1083994039, 1085408106, 1089943273, 1090229213, 1090371425, 1091430670, 1091623194]
  | 6, 14 => [1092163334, 1093111118, 1093237272, 1094240940, 1094696549, 1097404224, 1097442905, 1100187603, 1101379595, 1101680857, 1104147731, 1104162526, 1104428182, 1105991518, 1106289976, 1106329257, 1106644176, 1107005485, 1110458902, 1110622632, 1111521256, 1114166492, 1116537684, 1117301631, 1117451998, 1118882806, 1120349565, 1122542021, 1122665675, 1123468901, 1124566284, 1125835413, 1126034177, 1126480063, 1128032497, 1128787012, 1133715545, 1135561196, 1136066739, 1136330939, 1138378633, 1138588143, 1139238866, 1141166440, 1144059360, 1144484426, 1146072166, 1146360607, 1147694434, 1147784706, 1148768372, 1150310227, 1151013236, 1153072589, 1154176718, 1155949981, 1156986814, 1159074978, 1159481799, 1161304073, 1164992125, 1166390631, 1166948060, 1169167615]
  | 6, 15 => [1170708258, 1171345113, 1171437515, 1171911379, 1172313385, 1174532778, 1175477636, 1175584475, 1176903156, 1177919333, 1179491796, 1180097384, 1181128703, 1181263162, 1183188650, 1186452244, 1188711748, 1189481892, 1190495247, 1190731480, 1193436358, 1193470685, 1194220284, 1194354725, 1194363822, 1195179799, 1195353405, 1198469875, 1198858764, 1199729010, 1200431133, 1201226785, 1202126997, 1203633500, 1205841327, 1205982781, 1207367887, 1207513256, 1207858906, 1209370613, 1209707818, 1214064797, 1216426847, 1218121926, 1219898084, 1220036594, 1220297045, 1223139018, 1224433030, 1224533913, 1224798203, 1225138974, 1226765530, 1227233895, 1232438028, 1234117520, 1234434818, 1234781621, 1235562306, 1237272947, 1242513837, 1243685385, 1246452123, 1248662410]
  | 6, 16 => [1248851063, 1249041424, 1249116219, 1249415440, 1250499167, 1250617583, 1250715876, 1251617578, 1252494975, 1254236294, 1254292913, 1255667102, 1257658097, 1258578026, 1258918647, 1259959704, 1259966633, 1260488180, 1261882701, 1264859515, 1265503717, 1265540795, 1275523422, 1275567694, 1276631732, 1280973517, 1281272717, 1281339566, 1281923141, 1283012130, 1283150153, 1283656790, 1285303797, 1285515503, 1290299716, 1292421058, 1292804047, 1297920015, 1300684594, 1300870115, 1300873436, 1302050519, 1303391216, 1303481808, 1304946540, 1305488235, 1305995180, 1307084138, 1309336702, 1311173156, 1314188619, 1314383422, 1315619427, 1315808487, 1316901594, 1318216309, 1324324084, 1327046945, 1332162832, 1332272866, 1332389128, 1333241426, 1333654784, 1335272105]
  | 6, 17 => [1335420552, 1336202956, 1336870666, 1339046413, 1340281240, 1341897538, 1342076767, 1342864043, 1345462162, 1346180229, 1346219292, 1346921125, 1348045637, 1350568542, 1350681965, 1350839377, 1350919563, 1353025302, 1353729551, 1354316699, 1355679973, 1355809432, 1356349107, 1357689804, 1358922316, 1359102487, 1360934356, 1362679780, 1362814003, 1366407097, 1367469375, 1368395319, 1370037080, 1370422925, 1370870888, 1372432694, 1372551368, 1375522566, 1375583037, 1375736945, 1376916416, 1377939083, 1382319585, 1383497468, 1384349871, 1385196409, 1387345386, 1389197045, 1390951652, 1396008447, 1397049208, 1401085100, 1401711329, 1401750392, 1405208993, 1406099642, 1406197186, 1406370477, 1408960671, 1410706018, 1411172195, 1414348386, 1414352763, 1417179914]
  | 6, 18 => [1417622465, 1418962243, 1420999261, 1423194444, 1424644921, 1425587418, 1425962580, 1426128833, 1429301975, 1431053666, 1431268045, 1432316685, 1432371496, 1432401860, 1437768183, 1440563473, 1440789769, 1443292296, 1447859030, 1449141770, 1449209575, 1450244903, 1453099920, 1454374654, 1458525177, 1459909705, 1460484844, 1461689194, 1463648356, 1463668291, 1463679295, 1466203097, 1466309279, 1466930084, 1467047747, 1467796695, 1469113510, 1469862188, 1470373293, 1470446638, 1470813972, 1471441562, 1471807990, 1472204848, 1474422128, 1475710096, 1475982400, 1477424435, 1479403091, 1480760052, 1481494612, 1483454734, 1486687105, 1487902596, 1488312437, 1488486019, 1489135508, 1490440884, 1490454382, 1490992468, 1491170032, 1491530332, 1492066771, 1492611249]
  | 6, 19 => [1492745202, 1492816760, 1493169966, 1494721278, 1496319008, 1496320869, 1497169958, 1498410856, 1498931687, 1498994005, 1499413500, 1499423113, 1499993965, 1502216212, 1502583849, 1503390130, 1504740675, 1505200287, 1505759754, 1506468359, 1511613600, 1512995626, 1513948031, 1516195101, 1517220294, 1517548000, 1517729586, 1519340257, 1520190970, 1520687821, 1521547473, 1521840379, 1521930757, 1524956849, 1527735948, 1531476709, 1533678847, 1535160073, 1536437117, 1539138070, 1539354998, 1539357071, 1540167241, 1540547030, 1540639295, 1546497328, 1546519400, 1546523568, 1547548508, 1548136500, 1548701066, 1549166381, 1551167146, 1552308884, 1552535180, 1553174006, 1553740570, 1553842048, 1556259671, 1557415094, 1559688175, 1560503281, 1561201262, 1561500561]
  | 6, 20 => [1561536233, 1563072318, 1563821259, 1567596402, 1567616630, 1568434623, 1568937099, 1570136976, 1570319502, 1572152417, 1574341994, 1574577078, 1577033314, 1578262829, 1580076592, 1581468880, 1581892293, 1582158559, 1582330581, 1582928703, 1587007809, 1588467918, 1588734069, 1591872817, 1592131811, 1592299819, 1593120633, 1594451203, 1595069961, 1595439055, 1598526841, 1599260267, 1599360783, 1601256813, 1602587449, 1603338562, 1603543983, 1604005705, 1604413847, 1605346402, 1605682207, 1606156894, 1607227882, 1608066280, 1609908174, 1609938737, 1611790771, 1614109814, 1617067333, 1620644964, 1620742261, 1621398995, 1621660098, 1623210030, 1628165710, 1629088462, 1632848784, 1633203883, 1633629930, 1638088737, 1638281757, 1641073660, 1642989100, 1644641626]
  | 6, 21 => [1646678948, 1647251255, 1648651733, 1652275343, 1653256051, 1653892623, 1653916658, 1656975266, 1657567022, 1658064274, 1659996038, 1664036844, 1664527470, 1664645080, 1665558737, 1668005082, 1669337418, 1669510675, 1669516896, 1670187105, 1671330615, 1673245972, 1674192970, 1676987052, 1677488651, 1679937189, 1680344901, 1680352098, 1681046271, 1682580881, 1683696810, 1686256036, 1686323006, 1686938605, 1687756261, 1690008240, 1690304438, 1692072834, 1693233464, 1694060823, 1694840970, 1695955582, 1698320529, 1699691642, 1700552146, 1700663499, 1701364349, 1703314066, 1706694152, 1708045028, 1708720998, 1710359167, 1713179538, 1713438117, 1713721362, 1715453293, 1716927591, 1719383964, 1723536182, 1727171247, 1727386819, 1728804375, 1729473061, 1730394346]
  | 6, 22 => [1730659039, 1733362853, 1734608662, 1734962948, 1735422586, 1738101314, 1739723369, 1740842242, 1741787136, 1743788278, 1744799849, 1745188451, 1747603934, 1747943682, 1749054411, 1749591923, 1750002064, 1750372070, 1751854436, 1754588831, 1758741847, 1759829721, 1761003456, 1761562524, 1761962340, 1762037553, 1762773169, 1764020033, 1764082868, 1765233497, 1765880543, 1767110295, 1767192160, 1767615279, 1768085733, 1769312433, 1769312435, 1769353172, 1770716498, 1771910510, 1773921608, 1773922714, 1775622447, 1776951894, 1777998922, 1778117019, 1778544290, 1779019515, 1779608074, 1779735928, 1781171049, 1781686921, 1785286209, 1791902874, 1792520628, 1794565449, 1795538913, 1795868122, 1796106414, 1796717880, 1796780334, 1797043034, 1801347304, 1802486072]
  | 6, 23 => [1802619274, 1807542736, 1810119931, 1810310872, 1810873198, 1812783626, 1813441717, 1815021769, 1816224182, 1816452490, 1816464961, 1817121639, 1819218881, 1822384321, 1822641395, 1823690035, 1825758054, 1826613590, 1829427396, 1830775403, 1831833010, 1832314030, 1832514366, 1833503342, 1833797777, 1835910712, 1835928740, 1836145815, 1839317942, 1840029437, 1841245588, 1842529638, 1844284941, 1847876464, 1847907198, 1849468986, 1850222413, 1851637514, 1852691008, 1853754034, 1854973616, 1855015693, 1855626646, 1856403263, 1858017172, 1859010835, 1861727948, 1863073836, 1864840258, 1865841972, 1866710069, 1870167380, 1870431574, 1871290817, 1871890797, 1874031053, 1874891112, 1876244236, 1877583496, 1878721871, 1879938017, 1880371527, 1880508858, 1880614304]
  | 6, 24 => [1882690384, 1882789253, 1883114052, 1883126583, 1883139663, 1883515623, 1884285767, 1886258225, 1888441474, 1890341046, 1890433369, 1891134712, 1891441812, 1893559447, 1895174822, 1895247172, 1898614117, 1900251525, 1900647852, 1901745759, 1902420363, 1902613877, 1903313411, 1903624103, 1903887442, 1905297493, 1908850087, 1908905799, 1910242214, 1910821549, 1911618223, 1914345830, 1915024235, 1916026536, 1917259048, 1917963143, 1918578671, 1920374352, 1922433293, 1924295702, 1925331041, 1928329641, 1928867050, 1928940779, 1931320256, 1931335603, 1934924415, 1941513307, 1941583311, 1941652748, 1944800058, 1945011558, 1954412168, 1954482170, 1956723423, 1959249915, 1960567256, 1961574574, 1961933188, 1962660313, 1964001010, 1965639447, 1965720725, 1966804772]
  | 6, 25 => [1967092607, 1969051116, 1971703936, 1974055273, 1976841234, 1976944826, 1977650026, 1978642548, 1979506783, 1980291438, 1981268494, 1987516151, 1988936960, 1989819931, 1989921470, 1990097502, 1992500134, 1993926386, 1995060821, 1996350051, 2002207642, 2007956827, 2008405108, 2009168919, 2009270409, 2010732496, 2011675408, 2011675976, 2013548503, 2016822072, 2019045458, 2020046512, 2027235036, 2027306758, 2029173497, 2030822661, 2031031656, 2033181126, 2033631616, 2037019290, 2037886369, 2039576257, 2044220058, 2044272651, 2044316904, 2045559292, 2047662818, 2047822780, 2048515683, 2052343370, 2054646685, 2057483655, 2057584260, 2058730732, 2059372438, 2060962096, 2062255415, 2062323094, 2062504283, 2063804163, 2067559328, 2067952755, 2068862001, 2070040919]
  | 6, 26 => [2071172840, 2072284763, 2072353172, 2073571015, 2078297603, 2078560657, 2079901354, 2081321866, 2081686961, 2084587868, 2084871424, 2085083232, 2086751786, 2086888761, 2087353752, 2087454088, 2089058549, 2089752678, 2091601650, 2092036849, 2094369891, 2095140035, 2098377977, 2099482052, 2103212349, 2103921498, 2105580539, 2107508798, 2107874470, 2108453239, 2113115360, 2113468145, 2113806877, 2114725951, 2115132790, 2115571332, 2119123326, 2119948403, 2120515904, 2121105930, 2121379211, 2121857916, 2122976065, 2125038426, 2125756794, 2127234835, 2127273831, 2128066378, 2128757855, 2129895419, 2130148168, 2132191987, 2132291974, 2133102215, 2133694618, 2133822449, 2135161909, 2136708343, 2136730750, 2136866745, 2137532864, 2138094419, 2139576936, 2145504884]
  | 6, 27 => [2147524782, 2149265591, 2150354872, 2150696909, 2152144867, 2154295132, 2155316994, 2156673123, 2157668085, 2158743449, 2158976209, 2159831348, 2161787252, 2163591437, 2163683134, 2163727432, 2164091054, 2165326867, 2168500324, 2169332870, 2172160657, 2173155619, 2175986239, 2176047004, 2176828056, 2177020092, 2180000183, 2181728228, 2182479213, 2183659398, 2185159189, 2185473793, 2187440108, 2187823074, 2189353549, 2190610906, 2191249108, 2191255322, 2194455355, 2195361011, 2195515028, 2196617523, 2196987286, 2197360388, 2197459190, 2197478036, 2199736025, 2199962219, 2200478285, 2201033345, 2201452512, 2201832615, 2201858413, 2202084288, 2202323707, 2204781017, 2209339900, 2209774968, 2209826232, 2209845587, 2210468863, 2213070422, 2214654011, 2215294095]
  | 6, 28 => [2215544202, 2223368629, 2223824476, 2224795798, 2226572790, 2227476049, 2227558941, 2231154187, 2231597987, 2233327290, 2234342639, 2234357434, 2237489810, 2238066463, 2238115918, 2240626106, 2241051112, 2241881309, 2242095259, 2245267386, 2250252441, 2250681899, 2250690152, 2252148623, 2253441781, 2253903801, 2255467353, 2255616153, 2256640079, 2258116059, 2258698321, 2261205101, 2261466258, 2263763434, 2263939211, 2264847146, 2265188369, 2266880252, 2267369010, 2268337923, 2268929315, 2269365229, 2271604076, 2272172126, 2273348003, 2273502710, 2276230704, 2276566308, 2277435669, 2277822317, 2278116143, 2280065767, 2280561298, 2281774637, 2282128348, 2285864992, 2285923229, 2288693983, 2289197713, 2290048937, 2290755622, 2291801206, 2291876656, 2292716290]
  | 6, 29 => [2294089061, 2294399410, 2297332148, 2297835929, 2301249497, 2301681237, 2302021047, 2308305392, 2309204601, 2309770985, 2309912013, 2310548842, 2311111682, 2311615656, 2314229421, 2315716125, 2315829647, 2319470311, 2320314129, 2322284281, 2323959778, 2327588826, 2328492588, 2328879103, 2328949260, 2329977897, 2329984125, 2330036191, 2330993772, 2333105211, 2334829725, 2335998322, 2336234662, 2336881022, 2337763148, 2337916957, 2341573451, 2344795750, 2346652960, 2347054531, 2348247390, 2349184127, 2349948099, 2349977211, 2351980382, 2353840670, 2357012797, 2357577681, 2359194323, 2359298721, 2360060706, 2360339035, 2361506475, 2363985747, 2364735701, 2365612994, 2365959271, 2366516700, 2366947611, 2367384145, 2369514514, 2372625035, 2379409113, 2380431174]
  | 6, 30 => [2381436234, 2384147158, 2384230643, 2386524872, 2388251086, 2389110398, 2391224771, 2391248655, 2391930690, 2392306709, 2393448057, 2393808298, 2394325893, 2396171381, 2396842084, 2398154306, 2398449578, 2398937232, 2400862513, 2401412271, 2404422682, 2405122219, 2407586160, 2408124104, 2408288399, 2408944701, 2408968063, 2409724629, 2411924398, 2412407902, 2412946878, 2413120135, 2413851698, 2414383274, 2414950292, 2415510787, 2418762824, 2418920442, 2419195185, 2419535956, 2422915245, 2423192932, 2423627237, 2425240880, 2425402640, 2426199221, 2426950299, 2427442608, 2427696971, 2428249514, 2428695527, 2429782252, 2432143606, 2432247983, 2434402989, 2434940213, 2438032864, 2440575018, 2440607819, 2440884421, 2444045430, 2445488649, 2445788701, 2446197120]
  | 6, 31 => [2446376158, 2446997014, 2447837809, 2448326989, 2448742255, 2451510391, 2451702481, 2451822051, 2452237904, 2452475868, 2453395206, 2453794643, 2455677335, 2458156365, 2459336055, 2460276712, 2461276235, 2461751071, 2463222037, 2464023217, 2469914374, 2470975801, 2471202097, 2473310377, 2475106399, 2475729960, 2476375137, 2476786131, 2477711961, 2478262111, 2478616305, 2479726484, 2480716464, 2480771980, 2480823720, 2483109901, 2483131120, 2483441417, 2486315583, 2487676912, 2488797911, 2489395294, 2492793552, 2493021932, 2495260546, 2495788324, 2496146460, 2496415521, 2496550451, 2499318587, 2500465668, 2504273355, 2504409673, 2505512155, 2506772441, 2507248160, 2507272153, 2507723404, 2510194989, 2511626675, 2513760785, 2514319853, 2515025608, 2515305889]
  | 6, 32 => [2515658598, 2516303258, 2519560289, 2519695565, 2520408041, 2522337742, 2522687375, 2523200466, 2523330102, 2524479157, 2525862002, 2526733197, 2527254140, 2529431235, 2531906237, 2531931349, 2533876853, 2533990492, 2534184458, 2534445609, 2534612499, 2534640847, 2535251985, 2536247930, 2537179355, 2537898307, 2538174909, 2538641001, 2539666483, 2540890459, 2542099565, 2542712402, 2544595871, 2546102227, 2549548062, 2550206414, 2552005073, 2552119424, 2552949502, 2554233395, 2555118724, 2556449280, 2556625158, 2558053087, 2562475953, 2563777157, 2564032638, 2564919334, 2565035596, 2565985130, 2569676876, 2572126434, 2575091389, 2575146877, 2576926649, 2578865760, 2579370919, 2581308347, 2583207842, 2583390860, 2583743373, 2585384276, 2586105323, 2586319233]
  | 6, 33 => [2586671999, 2590051047, 2591062514, 2591779030, 2591912889, 2592594793, 2595197583, 2595326248, 2597198552, 2597970421, 2601633327, 2601864281, 2603162646, 2606537838, 2607355464, 2608169034, 2608675157, 2611980380, 2612889448, 2613134518, 2613721652, 2614653584, 2619859709, 2620281444, 2620567901, 2622245419, 2622653610, 2623937228, 2627673542, 2627965390, 2631917855, 2632028202, 2633266187, 2635030191, 2635447713, 2637165659, 2637506430, 2638238086, 2639374627, 2640271081, 2641582915, 2642203099, 2642624763, 2646575550, 2647496902, 2647843023, 2648351009, 2650531264, 2650541191, 2658827345, 2659500790, 2660198358, 2660711651, 2661327066, 2662492443, 2662886564, 2664232417, 2666235314, 2668566621, 2668720863, 2668775971, 2669192620, 2673825936, 2673864327]
  | 6, 34 => [2674309226, 2675190622, 2675270512, 2675616112, 2675655519, 2677674755, 2678827646, 2681422287, 2682719121, 2682730088, 2683204642, 2683603813, 2687363384, 2687920813, 2687979350, 2688223496, 2689595001, 2690185373, 2690561291, 2692494767, 2692807838, 2693207799, 2693675132, 2694384675, 2694939798, 2695915015, 2696430226, 2696557228, 2698328840, 2699154769, 2700443163, 2701441703, 2702629123, 2705634167, 2705672907, 2709453408, 2709541346, 2710332819, 2711679815, 2713878300, 2714798481, 2715934522, 2718481589, 2718889561, 2719849936, 2721113415, 2721647753, 2723346722, 2723472634, 2724123156, 2724589759, 2725798317, 2726174359, 2726477182, 2726866183, 2727869456, 2728169122, 2729515361, 2731247453, 2731422056, 2732533594, 2735047138, 2735971713, 2737335640]
  | 6, 35 => [2738261188, 2739920277, 2740341443, 2741351085, 2742576530, 2742679245, 2743172314, 2743604675, 2745770956, 2747741894, 2748137552, 2748696620, 2748806345, 2750768964, 2754273343, 2755450139, 2756658134, 2758044359, 2758057056, 2758282743, 2758320961, 2760502487, 2764533958, 2764984508, 2766431608, 2766462313, 2767458071, 2768176888, 2770693990, 2772803841, 2774466586, 2774727689, 2775806199, 2775993570, 2780086825, 2780990220, 2781811485, 2782758230, 2785181648, 2786380618, 2788269948, 2789866981, 2792717575, 2792758505, 2792866740, 2793236241, 2795017033, 2795681254, 2797274421, 2797719867, 2798199990, 2798210345, 2799666224, 2799968794, 2800245396, 2800905315, 2801053999, 2801302056, 2803440880, 2810136603, 2811168788, 2813512751, 2813852061, 2813893843]
  | 6, 36 => [2814073548, 2815938122, 2816476332, 2816905298, 2816925596, 2820070988, 2820959941, 2821299689, 2823728077, 2824998952, 2826764668, 2827682225, 2829075540, 2830037582, 2830164200, 2831425656, 2832302310, 2835010771, 2835124140, 2836047795, 2837342585, 2839783705, 2840712748, 2842930087, 2844016471, 2844069466, 2844105055, 2844230761, 2844817531, 2844904710, 2846980603, 2847432553, 2847533967, 2848004415, 2848753725, 2849092354, 2849875905, 2851249753, 2852174254, 2853731090, 2855197324, 2856386664, 2856998843, 2861395459, 2862468137, 2864957238, 2865846390, 2869448414, 2869824480, 2871827307, 2872065024, 2873680216, 2874063399, 2874559094, 2879297540, 2880454410, 2880706269, 2880918386, 2881751519, 2884162863, 2885163028, 2885204990, 2886422293, 2887974729]
  | 6, 37 => [2888085843, 2889025631, 2892234435, 2892875051, 2897858615, 2900626751, 2900641546, 2902163364, 2902253717, 2903293722, 2904519710, 2905601575, 2909079735, 2909567389, 2909814147, 2911325300, 2911809438, 2912368506, 2912529943, 2916647277, 2916774595, 2918301088, 2920919150, 2921608042, 2921887648, 2922252702, 2922899030, 2923108343, 2923542921, 2925818959, 2927487438, 2929327257, 2929392981, 2930626166, 2931809840, 2936008489, 2936380108, 2937724279, 2938257877, 2939064976, 2939826297, 2939955191, 2941145594, 2941972014, 2944009712, 2944414548, 2944533909, 2945247392, 2946614321, 2947706036, 2948099761, 2948735799, 2950117717, 2951703168, 2952679646, 2953043865, 2953494608, 2954226703, 2954302211, 2955081036, 2956861668, 2958898946, 2959497246, 2959685368]
  | 6, 38 => [2960723580, 2961492703, 2963784117, 2963950246, 2965624372, 2966307492, 2966667094, 2966709199, 2966970381, 2969657872, 2970311349, 2970868778, 2973405358, 2974005056, 2975766679, 2977285876, 2977419572, 2979332068, 2979424183, 2980555737, 2981616944, 2981724005, 2982394623, 2983320348, 2984740049, 2985121141, 2985581957, 2986739374, 2988255602, 2988773059, 2989580560, 2994356449, 2995321233, 2996665840, 2997495223, 2997641936, 2997972111, 2998273817, 3001275692, 3003237136, 3003986187, 3004264143, 3004844122, 3007099208, 3007180608, 3009509764, 3009850061, 3010703766, 3014594863, 3015367742, 3015677293, 3015833486, 3017044857, 3017604475, 3020287548, 3020608632, 3021010572, 3021725603, 3024483497, 3025591271, 3026229992, 3026477270, 3029070030, 3029803163]
  | 6, 39 => [3033496366, 3033711809, 3034279151, 3038851448, 3039207971, 3040431819, 3041212731, 3041939453, 3044557564, 3048209153, 3048426907, 3049858141, 3051571708, 3051868791, 3054125056, 3054923734, 3056713067, 3057214290, 3058132080, 3058360916, 3059125835, 3060003811, 3061227137, 3061745130, 3063740946, 3065244701, 3066986020, 3067036539, 3068124749, 3068416828, 3068473454, 3070334423, 3070644357, 3070898842, 3072076043, 3073239275, 3073441943, 3075172491, 3075279794, 3075320690, 3075463756, 3076139732, 3078682833, 3082008370, 3084326583, 3084602749, 3085179096, 3087420832, 3087794954, 3088424135, 3090544835, 3094686219, 3096713212, 3097553079, 3097636440, 3098469850, 3102421679, 3103710740, 3106043840, 3111843066, 3112745390, 3113021103, 3113123974, 3113651963]
  | 6, 40 => [3113934466, 3114310913, 3115094564, 3115964550, 3117276230, 3117645731, 3117693273, 3117898589, 3119800470, 3120529853, 3123635541, 3126954138, 3127537863, 3129709591, 3130804079, 3132288038, 3132832602, 3134068071, 3135048414, 3136004729, 3136171566, 3136191794, 3136331100, 3137135187, 3142659249, 3144922616, 3145709179, 3146204094, 3150236246, 3153691338, 3154000950, 3155487268, 3155522747, 3155581507, 3159207388, 3161466106, 3162281151, 3162327753, 3163982071, 3164483289, 3165393444, 3166987206, 3167997531, 3169519936, 3170852494, 3171443737, 3172197177, 3174229779, 3176303903, 3177007720, 3177355321, 3177914389, 3180017753, 3180868133, 3182753793, 3182873638, 3183747118, 3184064690, 3184224633, 3184425252, 3184494484, 3186234767, 3187448324, 3187976387]
  | 6, 41 => [3189031374, 3189457803, 3189666142, 3190086881, 3190673475, 3191708030, 3193528228, 3193751727, 3193877498, 3197384495, 3198190349, 3199712167, 3200434828, 3200453716, 3205208922, 3206218153, 3210034728, 3210069664, 3210831783, 3211541481, 3212994480, 3213764624, 3214323692, 3214820915, 3214840455, 3214977559, 3215328092, 3217812251, 3218004341, 3218138018, 3218162416, 3220754471, 3220790888, 3221649539, 3222607853, 3223090745, 3223959426, 3224919979, 3225051036, 3225151082, 3225428638, 3226876060, 3227871518, 3228072866, 3228674198, 3231938583, 3231983230, 3232887042, 3233462861, 3235196515, 3238536262, 3242845605, 3242965455, 3243817636, 3244053181, 3244152050, 3245296957, 3245648564, 3246297138, 3246611567, 3248720545, 3249196317, 3252158274, 3252325060]
  | 6, 42 => [3252558757, 3255326893, 3259275962, 3261749253, 3262618369, 3265436749, 3267492588, 3267705285, 3268977927, 3270834328, 3272507587, 3273382957, 3275679714, 3278138953, 3278604614, 3278621845, 3279374758, 3279490526, 3281364379, 3283604643, 3284954574, 3286321862, 3286933402, 3287271174, 3290303576, 3293252027, 3294067362, 3295278268, 3295466742, 3295686659, 3296363179, 3299042249, 3299586703, 3300152026, 3300453085, 3300551284, 3304772111, 3306133495, 3307398864, 3308112808, 3308273077, 3308739561, 3310973626, 3313985667, 3318225140, 3324037906, 3325849113, 3327189810, 3329455300, 3331632798, 3331929846, 3332499882, 3332891442, 3332959418, 3335277256, 3335451552, 3338785158, 3339245405, 3339429328, 3339482908, 3340485674, 3340536193, 3341946893, 3344410977]
  | 6, 43 => [3348166370, 3350532302, 3351872999, 3352709800, 3353129689, 3355683126, 3355690650, 3356842914, 3357025467, 3359331818, 3360856248, 3361432486, 3362824739, 3363052641, 3363301317, 3367829198, 3372618643, 3372836397, 3373038773, 3373962119, 3374488094, 3374693698, 3374708150, 3375194461, 3380801350, 3383444472, 3383596933, 3385474560, 3387521580, 3390095608, 3390808356, 3391783797, 3392826318, 3394652721, 3394722503, 3394960428, 3395348748, 3396929028, 3397089035, 3397973335, 3399375384, 3399581981, 3401954820, 3402464958, 3403358918, 3403759493, 3404371524, 3404684502, 3407428277, 3407742539, 3408598582, 3409320320, 3409357392, 3409537264, 3409588586, 3412258119, 3412309832, 3413650308, 3414862918, 3415107104, 3415185385, 3415242076, 3415653128, 3415680397]
  | 6, 44 => [3415694003, 3415799505, 3417140202, 3417445095, 3417738382, 3418583741, 3419083631, 3419853775, 3419858219, 3420347994, 3423867080, 3428436026, 3428861906, 3430224798, 3431403716, 3436398377, 3438689636, 3438720403, 3438736740, 3439582503, 3440736679, 3447697127, 3448170338, 3449706315, 3449735071, 3451295194, 3452066970, 3452090003, 3452572646, 3456291048, 3458336193, 3460414219, 3461566777, 3464032857, 3464484102, 3465546334, 3465794616, 3466522107, 3466541389, 3467068739, 3469724992, 3469951716, 3471646890, 3472807680, 3473373083, 3474805672, 3474809307, 3475815801, 3477398579, 3480193387, 3482107197, 3484035578, 3484560711, 3485608746, 3486249966, 3486487260, 3486568286, 3486690641, 3487207705, 3487236540, 3487712837, 3491344789, 3492354162, 3492407021]
  | 6, 45 => [3495478013, 3495601732, 3495853227, 3497401708, 3497514511, 3501458147, 3505829365, 3506467914, 3508649440, 3508903974, 3509125705, 3509704813, 3510281649, 3510758898, 3511070255, 3511380597, 3512578267, 3513440864, 3513867293, 3514360695, 3519732755, 3520015202, 3520820695, 3523683702, 3527544916, 3528885613, 3530600655, 3530631644, 3531728639, 3533683822, 3534989548, 3537312893, 3539002664, 3539387049, 3540295451, 3542221741, 3542261347, 3543270381, 3547017343, 3547825423, 3548392349, 3549900320, 3551517169, 3551561222, 3552801161, 3553083688, 3554884488, 3558723185, 3558874398, 3559606005, 3561360465, 3561383199, 3562164009, 3563589315, 3565231153, 3566601355, 3567022017, 3568858913, 3570572248, 3572751901, 3572978300, 3573806095, 3574433219, 3575362088]
  | 6, 46 => [3581789610, 3581830595, 3585735085, 3585859051, 3587678926, 3588378131, 3588777489, 3588815638, 3590928308, 3592150162, 3593051663, 3593643056, 3594923675, 3595809253, 3596677731, 3597244999, 3597792447, 3599657339, 3600089204, 3600291296, 3605132452, 3608457019, 3608902564, 3609530060, 3613712253, 3616713450, 3618675572, 3619120415, 3620169055, 3620772669, 3621781783, 3622008079, 3624561516, 3625595230, 3626606968, 3627610880, 3629337195, 3629982362, 3631982100, 3632989862, 3633891311, 3637367333, 3639132201, 3639574119, 3643422040, 3643630587, 3646005568, 3646634886, 3647286026, 3647870200, 3648033392, 3648447396, 3648773704, 3650121556, 3652118419, 3653239453, 3655084875, 3655666229, 3656114334, 3657609476, 3659546992, 3662972139, 3663374302, 3665054952]
  | 6, 47 => [3667049457, 3668793315, 3669850706, 3669953063, 3671191403, 3671327625, 3672274423, 3675113446, 3675515425, 3675969072, 3676080371, 3676306667, 3676987878, 3677539179, 3680944590, 3681199011, 3681676926, 3682073894, 3684487978, 3686464968, 3688319576, 3689607139, 3691924634, 3694106160, 3695522138, 3696079567, 3696809164, 3697721012, 3700703060, 3701203330, 3701242706, 3702253249, 3702749989, 3703233088, 3703809266, 3703848565, 3704375457, 3705596521, 3706023657, 3708152100, 3713262349, 3713407456, 3715484985, 3715756369, 3716526620, 3717211977, 3717608314, 3718333141, 3720661518, 3721386120, 3721598766, 3724560394, 3725346070, 3731252325, 3731837767, 3732067990, 3732352691, 3732613794, 3732940529, 3733849069, 3734350362, 3736444278, 3737477981, 3745402144]
  | 6, 48 => [3747479496, 3749011526, 3757514172, 3757734849, 3757946544, 3759481139, 3761147615, 3763461095, 3763873642, 3763991993, 3768311189, 3768477293, 3770336537, 3771087426, 3773767901, 3774362437, 3778508383, 3779020450, 3782646146, 3785656911, 3786309871, 3787477565, 3788442347, 3789695807, 3789955824, 3791776569, 3791884327, 3792615364, 3793009081, 3793370962, 3793966341, 3794018220, 3797556918, 3798533194, 3798743299, 3804435213, 3804658564, 3805485801, 3805568370, 3806447084, 3806993336, 3810006504, 3810306772, 3810896750, 3811617195, 3812363358, 3813779727, 3815964023, 3816567516, 3816792946, 3818889254, 3819184244, 3823319444, 3823766439, 3824042517, 3824425134, 3825867637, 3827376817, 3830262407, 3831462288, 3832719418, 3834436727, 3834668063, 3835809114]
  | 6, 49 => [3838340515, 3838785332, 3840174475, 3843844130, 3844485876, 3845745780, 3846321195, 3847059479, 3847307669, 3847686683, 3848266891, 3848744182, 3851588759, 3860849009, 3862723071, 3863149809, 3863891864, 3864253598, 3864605360, 3865341021, 3869332239, 3869695543, 3873328238, 3875746417, 3875949129, 3876187193, 3877128698, 3877189216, 3878674508, 3879338413, 3879379398, 3881277290, 3881834719, 3882622539, 3884145111, 3885526542, 3887553962, 3888515869, 3890471134, 3890806202, 3891047329, 3893083920, 3894408727, 3897045129, 3897829647, 3900044368, 3900606475, 3903787664, 3905396971, 3906489516, 3909652420, 3910209731, 3910643795, 3914425914, 3915239189, 3915376556, 3915668190, 3915744179, 3918289457, 3919168658, 3919378808, 3919415884, 3919529904, 3920088972]
  | 6, 50 => [3920869964, 3920994892, 3921326318, 3922368244, 3922512836, 3923030638, 3923963265, 3924301159, 3924753222, 3925139954, 3934125134, 3934656192, 3935275591, 3935317490, 3936692206, 3936973512, 3937086877, 3937218173, 3939684862, 3940167938, 3941250718, 3941337539, 3941675181, 3942099876, 3943085062, 3943468062, 3947362632, 3947464665, 3948034796, 3948549492, 3948996807, 3949508033, 3952665030, 3955315389, 3956583912, 3960505854, 3962130619, 3964783978, 3966412016, 3966961434, 3968721399, 3969043466, 3970238625, 3970531957, 3970754806, 3971044376, 3973820557, 3974191222, 3974297806, 3974609163, 3974663014, 3975084449, 3975476934, 3976840780, 3978839874, 3979494365, 3979782281, 3979832259, 3980628426, 3980628847, 3983048509, 3984236244, 3985140038, 3987780039]
  | 6, 51 => [3988078362, 3988191731, 3989458785, 3994373083, 3995269815, 3996416454, 3996841489, 3997817638, 3997837862, 3998339949, 3998528456, 3998692633, 3999600883, 4000378562, 4001281106, 4003023864, 4003038118, 4003565896, 4006616226, 4007146599, 4007731698, 4008264754, 4008776164, 4012522797, 4013305172, 4013720064, 4013739483, 4014789003, 4016794172, 4018679246, 4019629463, 4020860772, 4022016145, 4024252499, 4024561182, 4024710419, 4025027022, 4025264916, 4027135336, 4027964523, 4028437043, 4029479076, 4031688020, 4031755421, 4037439504, 4038403253, 4038627743, 4038663023, 4038900996, 4039433167, 4039458425, 4039894475, 4040580751, 4041080163, 4041216832, 4043903913, 4045398389, 4046699334, 4047140009, 4047191469, 4052354546, 4052638537, 4056013867, 4056438610]
  | 6, 52 => [4057420139, 4058554964, 4059377278, 4060783907, 4061436325, 4061455930, 4062147326, 4063002167, 4063262798, 4063730955, 4070030674, 4072998901, 4075852655, 4076262922, 4080393072, 4080959741, 4085258035, 4087222345, 4089970713, 4091357922, 4093447695, 4094194123, 4094964267, 4095275901, 4096469533, 4096891361, 4099525450, 4100595097, 4102671109, 4103670456, 4103719749, 4104114819, 4104331215, 4105262995, 4105683621, 4106303559, 4107923577, 4111291663, 4111491814, 4111523832, 4111966537, 4112261958, 4113292377, 4116041111, 4116793149, 4116812936, 4117343784, 4117524171, 4121705813, 4122919496, 4123693888, 4124676508, 4124915693, 4125619055, 4125666348, 4126021360, 4127131901, 4127794405, 4127959224, 4129827005, 4131262250, 4133357917, 4135241426, 4135728138]
  | 6, 53 => [4135885920, 4136306909, 4137098150, 4139077754, 4139116291, 4140740518, 4145354375, 4145501813, 4145745644, 4147700966, 4147972986, 4148827499, 4149686357, 4150319690, 4150818372, 4151039702, 4151325642, 4152882047, 4153215215, 4153491817, 4156211526, 4158138412, 4158216900, 4161101429, 4161509748, 4164193021, 4165610662, 4166536022, 4169456604, 4171650729, 4171816554, 4171957757, 4177180377, 4177266284, 4177300919, 4177814666, 4178572960, 4181069157, 4181222037, 4181308314, 4181552460, 4181766616, 4184103666, 4184744312, 4185037837, 4185941344, 4187056336, 4188785729, 4189142789, 4189944729, 4190533606, 4190916341, 4191347121, 4191348966, 4196479437, 4201276744, 4202931233, 4204630323, 4205846977, 4208554601, 4208896764, 4209127921, 4212631055, 4212953863]
  | 6, 54 => [4215005614, 4215415867, 4215808336, 4217213569, 4217336860, 4217871945, 4218418767, 4218881602, 4220523836, 4222206181, 4226923979, 4227488857, 4227626782, 4228588179, 4229528135, 4231524514, 4232519720, 4232860491, 4233451224, 4234634213, 4235048754, 4236869016, 4237996427, 4238948947, 4239158457, 4240289644, 4241831240, 4242047291, 4243114316, 4244184013, 4245488689, 4247052995, 4247526931, 4251166799, 4251274643, 4254128080, 4254300461, 4259641683, 4261383002, 4261552205, 4262813810, 4263885832, 4266473025, 4268089197, 4268162155, 4271240384, 4274741131, 4275235643, 4275957832, 4276054936, 4277450644, 4281219763, 4282391577, 4282444654, 4282617873, 4283564874, 4285459846, 4287554006, 4287973788, 4288101067, 4290165313, 4290579854, 4291007384, 4292802059]
  | 6, 55 => [4293053725, 4293130889, 4293164923, 4293296885, 4293509626, 4294374895, 4294941447]
  | 7, 0 => [1926350, 27078374, 52773736, 57879237, 73348712, 103120479, 108361369, 130167535, 131518400, 134777911, 136387718, 150366607, 151875252, 158651579, 165854141, 178525727, 182817749, 185816988, 224001034, 224261713, 242451283, 244099904, 267134472, 275817804, 295476220, 310963754, 325200752, 332401675, 350322539, 354362663, 371889258, 372021304, 384519083, 386000193, 397064283, 429875091, 431524599, 433473586, 435115981, 444147086, 450231151, 453079832, 455472041, 455927890, 458723180, 505762251, 506062303, 508600591, 508959746, 510226478, 521549837, 524512552, 532826564, 540000086, 549195741, 564683275, 566860773, 570468591, 571900277, 586452876, 587125152, 606671474, 614462944, 629950478]
  | 7, 1 => [642148557, 642378867, 644647069, 666811440, 681155022, 690737059, 696447145, 701856517, 709490460, 721473773, 741695889, 752768369, 757883076, 760146138, 779163163, 784829327, 792128194, 798372447, 803445916, 834781750, 840360427, 850096530, 868514145, 869797221, 873786353, 879224010, 882924864, 884001679, 897501700, 907694440, 944103743, 1045394743, 1078184445, 1083425335, 1092163334, 1097404224, 1099481573, 1104147731, 1107135776, 1116537684, 1117301631, 1125194412, 1133715545, 1138956435, 1139238866, 1143526149, 1147694434, 1184281928, 1193436358, 1194206711, 1203633500, 1254820796, 1270308330, 1280973517, 1281923141, 1302758351, 1319627625, 1335272105, 1362814003, 1366407097, 1378498742, 1395136196, 1404684579, 1418658695]
  | 7, 2 => [1433109999, 1441074952, 1449141770, 1453099920, 1463648356, 1466309279, 1471550169, 1489135508, 1490992468, 1496233358, 1521840379, 1531920492, 1540547030, 1546519400, 1546523568, 1546964243, 1556259671, 1561500561, 1574341994, 1582330581, 1582928703, 1593120633, 1602495343, 1603543983, 1611790771, 1613357290, 1636629169, 1644875272, 1648651733, 1649869023, 1660362806, 1668005082, 1676987052, 1681046271, 1686880570, 1693233464, 1754588831, 1766297259, 1767192160, 1781171049, 1792626293, 1792887396, 1793184849, 1810310872, 1811026447, 1812783626, 1815551762, 1834636039, 1839317942, 1847483437, 1847876464, 1848715949, 1865841972, 1880508858, 1884285767, 1891134712, 1898614117, 1929969145, 1936460795, 1941583311, 1979652410, 1997491775, 2003741664, 2039576257]
  | 7, 3 => [2058730732, 2091601650, 2092036849, 2095140035, 2100168077, 2103212349, 2105580539, 2115571332, 2121379211, 2135435937, 2155316994, 2168500324, 2180000183, 2182479213, 2195515028, 2208246588, 2215544202, 2231924331, 2240626106, 2242940375, 2245267386, 2251622568, 2268337923, 2277822317, 2288693983, 2291801206, 2292716290, 2348247390, 2353404491, 2359194323, 2364660082, 2379409113, 2397632601, 2398937232, 2408935591, 2413120135, 2427696971, 2453794643, 2479726484, 2499318587, 2504409673, 2513619985, 2544595871, 2552005073, 2556625158, 2567918573, 2569676876, 2569694987, 2569720929, 2581308347, 2586671999, 2590051047, 2591912889, 2603162646, 2607355464, 2632009368, 2633266187, 2639941490, 2642203099, 2646575550, 2647496902, 2652051018, 2660711651, 2662492443]
  | 7, 4 => [2662886564, 2665947151, 2666029907, 2690630340, 2694240078, 2706479283, 2731422056, 2755897543, 2758320961, 2779165868, 2795681254, 2800905315, 2811168788, 2815575171, 2823728077, 2827803582, 2844069466, 2845536524, 2849092354, 2849979842, 2865467376, 2900626751, 2916647277, 2930626166, 2937689611, 2942939166, 2959497246, 2985121141, 2997991966, 3006238069, 3006351438, 3007180608, 3009948744, 3021725603, 3031314840, 3040175852, 3054923734, 3061227137, 3064859041, 3076714671, 3080307033, 3085179096, 3085613428, 3097636440, 3113123974, 3130126244, 3131452084, 3154547646, 3169199409, 3174229779, 3210078746, 3218004341, 3219436451, 3231983230, 3245648564, 3270834328, 3275679714, 3294214643, 3296860723, 3300551284, 3304772111, 3329455300, 3333270026, 3339429328]
  | 7, 5 => [3344670218, 3351598136, 3384177445, 3394722503, 3394960428, 3428858609, 3442837498, 3456291048, 3461530874, 3464484102, 3471778582, 3501271012, 3521340451, 3543845941, 3558874398, 3572191392, 3579046985, 3587678926, 3600089204, 3606129175, 3630812364, 3646005568, 3647661956, 3648773704, 3676987878, 3682073894, 3691924634, 3695522138, 3696079567, 3698104941, 3726111786, 3737477981, 3742718871, 3783045660, 3786309871, 3791776569, 3793009081, 3797017459, 3798533194, 3803401720, 3816983443, 3818889254, 3825614191, 3841666632, 3847307669, 3888515869, 3906933835, 3915239189, 3935317490, 3950130768, 3953767739, 3960923105, 3970754806, 3975885862, 3978450928, 4003023864, 4008264754, 4028437043, 4039035306, 4039433167, 4043903913, 4044674057, 4058554964, 4080429273]
  | 7, 6 => [4094964267, 4126021360, 4127811210, 4133357917, 4149293745, 4153491817, 4160985036, 4163272634, 4184744312, 4186016301, 4212631055, 4217336860, 4217871945, 4235048754, 4262813810, 4275615250]
  | 8, 0 => [151875252, 165854141, 540000086, 564683275, 629950478, 884001679, 1660362806, 2413120135, 2811168788, 2865467376, 3076714671, 3113123974, 3471778582, 3818889254]
  | _, _ => []
def Sd32_0_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(2, 0), (581917624534016, 0), (915382227713, 0), (635928052480, 0), (1707821570196480, 0), (819461, 0), (951357284811776, 0), (910805959424, 0), (955012021244929, 0), (910805959424, 0), (1777674905736193, 0), (885404321190913, 0), (668868947477504, 0), (955768203924481, 0), (819461, 0), (915382227714, 0), (819462, 0), (635928052480, 0), (1, 0), (863392601244672, 0), (2, 0), (1, 0), (819462, 0), (1707821570458624, 0), (950343655752704, 0), (669882576536576, 0), (867056204125185, 0)]
  | 4, 0 => [(8, 0), (1379238413056, 0), (819462, 0), (2, 0), (915919082241, 0), (4, 0), (847199867649, 0), (3, 0), (3, 0), (7, 0), (1095533058, 0), (6, 0), (8, 0), (8, 0), (819461, 0), (6, 0), (3, 0), (819461, 0), (1, 0), (7, 0), (635928052480, 0), (4, 0), (872956416, 0), (898206548737, 0), (819456, 0), (528642, 0), (1396704035584, 0), (528641, 0), (5, 0), (4, 0), (864367182593, 0), (1379524150016, 0), (819462, 0), (872940032, 0), (572309127937, 0), (7, 0), (528642, 0), (1379557458688, 0), (843584002, 0), (786688, 0), (819461, 0), (567472816896, 0), (7, 0), (915382227713, 0), (340263424, 0), (803072, 0), (2, 0), (571834897153, 0), (872681985, 0), (5, 0), (0, 0), (0, 0), (7, 0), (5, 0), (3, 0), (635928052480, 0), (819461, 0), (872956416, 0), (640822809346, 0), (915382227713, 0), (1, 0), (540928, 0), (1379238675200, 0), (266498, 0)]
  | 4, 1 => [(1379524150016, 0), (819462, 0), (819462, 0), (803079, 0), (1409626149633, 0), (640822809345, 0), (846918324993, 0), (0, 0), (864367182593, 0), (6, 0), (272892416, 0), (872956416, 0), (1396737315586, 0), (1396703773440, 0), (7, 0), (872940032, 0), (3, 0), (635928052480, 0), (5, 0), (608977410, 0), (0, 0), (2, 0), (340525568, 0), (266497, 0), (819463, 0), (911141507841, 0), (572309127938, 0), (273416704, 0), (572309127937, 0), (572338754305, 0), (524544, 0), (864367182594, 0), (5, 0), (1078755840, 0), (5, 0), (864115249921, 0), (5, 0), (6, 0), (635995685632, 0), (558383618, 0), (273154560, 0), (571834897154, 0), (5, 0), (910805959424, 0), (558383618, 0), (8, 0), (819464, 0), (545026, 0), (872956416, 0), (819462, 0), (554655027970, 0), (7, 0), (1, 0), (872940032, 0), (1379524150016, 0), (1078477312, 0), (572309127937, 0), (571771982593, 0), (915382227713, 0), (1396703773440, 0), (8, 0), (5, 0), (4, 0), (0, 0)]
  | 4, 2 => [(3, 0), (5, 0), (3, 0), (910805959424, 0), (6, 0), (915382227713, 0), (4, 0), (786688, 0), (571771982593, 0), (1379523887872, 0), (572309127937, 0), (915382227714, 0), (365609353984, 0), (572309127937, 0), (1379507372800, 0), (280263922434, 0), (8, 0), (8, 0), (8, 0), (915382227713, 0), (1379523887872, 0), (1095533056, 0), (819463, 0), (635928052480, 0), (555158868737, 0), (1, 0), (1396703773440, 0), (6, 0), (915382227713, 0), (8, 0), (7, 0), (636733899520, 0), (1396703773440, 0), (819461, 0), (872944129, 0), (819462, 0), (872681984, 0), (1379524150016, 0), (803072, 0), (7, 0), (864396530433, 0), (819456, 0), (571771982593, 0), (915382227713, 0), (604246528, 0), (641041437441, 0), (819461, 0), (3, 0), (572309127938, 0), (365609632512, 0), (8, 0), (819461, 0), (6, 0), (558383617, 0), (571834897153, 0), (4, 0), (5, 0), (786688, 0), (8, 0), (1379506848512, 0), (819462, 0), (608977409, 0), (1392648160000, 0), (819462, 0)]
  | 4, 3 => [(803072, 0), (803080, 0), (872940032, 0), (571771982593, 0), (819463, 0), (524544, 0), (3, 0), (6, 0), (864367182594, 0), (819461, 0), (5, 0), (8, 0), (4, 0), (1392446542593, 0), (1091047938, 0), (3, 0), (2, 0), (819461, 0), (5, 0), (864098456321, 0), (365878330112, 0), (1379523887872, 0), (3, 0), (4, 0), (8, 0), (1396737315585, 0), (847199900417, 0), (842619159296, 0), (7, 0), (1, 0), (572309127938, 0), (272892416, 0), (6, 0), (1, 0), (3, 0), (915382227713, 0), (572321698561, 0), (1379557458688, 0), (1379524150016, 0), (847187297026, 0), (6, 0), (819461, 0), (910805959424, 0), (3, 0), (558383617, 0), (554655027969, 0), (1, 0), (2, 0), (572309127937, 0), (365945160448, 0), (571771982594, 0), (1396972458753, 0), (635928052480, 0), (279777116928, 0), (572321993473, 0), (7, 0), (1078739456, 0), (872960513, 0), (571771982594, 0), (5, 0), (803079, 0), (1396704035584, 0), (567472816896, 0), (572309127937, 0)]
  | 4, 4 => [(819461, 0), (266499, 0), (847187297025, 0), (558383617, 0), (5, 0), (843584001, 0), (365877789440, 0), (266497, 0), (872677888, 0), (572309127938, 0), (910873330432, 0), (819461, 0), (1379523887872, 0), (910805959424, 0), (7, 0), (911628309250, 0), (5, 0), (572309127937, 0), (273170944, 0), (280045552384, 0), (6, 0), (7, 0), (1375485068032, 0), (7, 0), (826544641, 0), (2, 0), (819461, 0), (911141507842, 0), (604246530, 0), (1379557458690, 0), (1, 0), (819461, 0), (6, 0), (864396514049, 0), (911611544320, 0), (3, 0), (528641, 0), (819462, 0), (819462, 0), (911628309249, 0), (558383618, 0), (572321698562, 0), (5, 0), (819461, 0), (1091047937, 0), (5, 0), (572309127938, 0), (540928, 0), (915432280833, 0), (635928052480, 0), (847187297025, 0), (1396704035584, 0), (1396704035584, 0), (272892416, 0), (524544, 0), (540928, 0), (7, 0), (826544642, 0), (604246529, 0), (572309127938, 0), (266500, 0), (1443952874241, 0), (572321698561, 0), (7, 0)]
  | 4, 5 => [(604242432, 0), (571771982594, 0), (4, 0), (0, 0), (365945160448, 0), (819461, 0), (5, 0), (2, 0), (280263922433, 0), (280264184577, 0), (915382227714, 0), (572309127938, 0), (1379523887872, 0), (819462, 0), (2, 0), (266498, 0), (819463, 0), (545025, 0), (3, 0), (1396703773440, 0), (910805959424, 0), (842619159296, 0), (7, 0), (803079, 0), (572309127938, 0), (1396704035584, 0), (847187297026, 0), (1379557458689, 0), (4, 0), (572309127937, 0), (571771982594, 0), (0, 0), (3, 0), (1095533057, 0), (803079, 0), (4, 0), (910805959424, 0), (3, 0), (3, 0), (819462, 0), (7, 0), (5, 0), (273433088, 0)]
  | 5, 0 => [(3, 0), (819463, 0), (272892416, 0), (5, 0), (6, 0), (807169, 0), (6, 0), (604246528, 0), (3, 0), (872677888, 0), (558383617, 0), (3, 0), (819461, 0), (1379524150016, 0), (911141507842, 0), (3, 0), (4, 0), (839647744, 0), (558383617, 0), (819463, 0), (41216, 0), (790786, 0), (5, 0), (7, 0), (545026, 0), (5, 0), (5, 0), (3, 0), (8430081, 0), (1, 0), (819464, 0), (3, 0), (24833, 0), (528641, 0), (1091047938, 0), (1078739456, 0), (8, 0), (0, 0), (6, 0), (524544, 0), (8449, 0), (25207297, 0), (3, 0), (819462, 0), (819461, 0), (608977409, 0), (823554, 0), (5, 0), (604004865, 0), (7, 0), (872681984, 0), (872940032, 0), (7, 0), (7, 0), (819461, 0), (8446466, 0), (545025, 0), (1, 0), (3, 0), (872681984, 0), (6, 0), (7, 0), (558383617, 0), (6, 0)]
  | 5, 1 => [(4, 0), (872440320, 0), (528641, 0), (0, 0), (3, 0), (839664128, 0), (8, 0), (0, 0), (1078739458, 0), (558109185, 0), (5, 0), (5, 0), (0, 0), (2, 0), (1078481409, 0), (1078755841, 0), (5, 0), (3, 0), (0, 0), (1, 0), (75764226, 0), (5, 0), (803072, 0), (6, 0), (3, 0), (819456, 0), (807170, 0), (558383617, 0), (2, 0), (3, 0), (76284416, 0), (786688, 0), (558383617, 0), (76022272, 0), (4, 0), (872940032, 0), (7, 0), (823553, 0), (528642, 0), (1, 0), (5, 0), (272892416, 0), (1078477314, 0), (262400, 0), (7, 0), (819462, 0), (558383618, 0), (803072, 0), (272892416, 0), (7, 0), (604246528, 0), (8, 0), (877150721, 0), (1379557458688, 0), (1, 0), (2, 0), (819461, 0), (558383617, 0), (8, 0), (1, 0), (1078739458, 0), (1078739458, 0), (803072, 0), (42000897, 0)]
  | 5, 2 => [(6, 0), (272892416, 0), (604246528, 0), (76026370, 0), (5, 0), (876651009, 0), (2, 0), (819461, 0), (3, 0), (571834897154, 0), (6, 0), (266498, 0), (266500, 0), (1078739457, 0), (1078739457, 0), (7, 0), (42000898, 0), (872940032, 0), (6, 0), (6, 0), (266498, 0), (4, 0), (4, 0), (819461, 0), (528642, 0), (339747328, 0), (803079, 0), (5, 0), (5, 0), (540928, 0), (339780097, 0), (76038656, 0), (4, 0), (3, 0), (2, 0), (6, 0), (1078755841, 0), (839385600, 0), (608199169, 0), (3, 0), (5, 0), (6, 0), (272892416, 0), (1078755841, 0), (8413698, 0), (603988480, 0), (25207296, 0), (819462, 0), (8, 0), (5, 0), (819461, 0), (24832, 0), (528641, 0), (272892416, 0), (571834897154, 0), (558383617, 0), (558383618, 0), (8, 0), (365945160448, 0), (1078477313, 0), (5, 0), (3, 0), (1091047937, 0), (819462, 0)]
  | 5, 3 => [(558383617, 0), (8, 0), (3, 0), (604242432, 0), (872960514, 0), (608440833, 0), (5, 0), (0, 0), (7, 0), (524544, 0), (6, 0), (1091342849, 0), (872960514, 0), (8, 0), (608977410, 0), (872681984, 0), (3, 0), (6, 0), (76284416, 0), (4, 0), (8430080, 0), (1078739457, 0), (0, 0), (5, 0), (1078739458, 0), (558383617, 0), (911141507841, 0), (541331970, 0), (524544, 0), (41218, 0), (839664128, 0), (266497, 0), (803073, 0), (541331969, 0), (266497, 0), (790786, 0), (7, 0), (0, 0), (3, 0), (4, 0), (272892416, 0), (4, 0), (8, 0), (558383618, 0), (272892416, 0), (872956416, 0), (7, 0), (2, 0), (7, 0), (4, 0), (540928, 0), (1078477313, 0), (827081217, 0), (6, 0), (872944129, 0), (872940032, 0), (1, 0), (67133952, 0), (608977410, 0), (571834897153, 0), (272892416, 0), (1, 0), (805569024, 0), (1379557458690, 0)]
  | 5, 4 => [(76300800, 0), (266497, 0), (4, 0), (5, 0), (558383617, 0), (6, 0), (5, 0), (2, 0), (4, 0), (273433089, 0), (25207296, 0), (8448, 0), (8, 0), (872440320, 0), (608199170, 0), (1078739458, 0), (5, 0), (8, 0), (1, 0), (272892416, 0), (839647744, 0), (0, 0), (266498, 0), (272892416, 0), (6, 0), (823553, 0), (5, 0), (1078739458, 0), (8, 0), (872944130, 0), (790785, 0), (5, 0), (819462, 0), (2, 0), (8, 0), (25223681, 0), (872960513, 0), (0, 0), (4, 0), (76042753, 0), (8, 0), (1078739457, 0), (8446464, 0), (273170946, 0), (541331970, 0), (1, 0), (545026, 0), (340263424, 0), (843846145, 0), (3, 0), (5, 0), (8413698, 0), (572309127938, 0), (2, 0), (8449, 0), (839401984, 0), (8, 0), (558383618, 0), (4, 0), (2, 0), (872677888, 0), (558383618, 0), (7, 0), (1095533058, 0)]
  | 5, 5 => [(1, 0), (1078477314, 0), (819461, 0), (6, 0), (1078755840, 0), (603988480, 0), (608977410, 0), (2, 0), (872677888, 0), (7, 0), (8449, 0), (1095533058, 0), (572309127937, 0), (8446464, 0), (1078477313, 0), (0, 0), (872423936, 0), (1, 0), (67133952, 0), (5, 0), (272892416, 0), (75764224, 0), (558383617, 0), (3, 0), (4, 0), (1095533057, 0), (8, 0), (558371329, 0), (872677888, 0), (6, 0), (3, 0), (872681985, 0), (8, 0), (8448, 0), (6, 0), (5, 0), (4, 0), (1078755842, 0), (76026369, 0), (545026, 0), (3, 0), (5, 0), (272892416, 0), (528642, 0), (843874817, 0), (6, 0), (1, 0), (7, 0), (827081218, 0), (3, 0), (266499, 0), (1091047938, 0), (272892416, 0), (6, 0), (5, 0), (604004864, 0), (1095533058, 0), (872956416, 0), (572309127938, 0), (3, 0), (2, 0), (3, 0), (872956416, 0), (8, 0)]
  | 5, 6 => [(1, 0), (1078755842, 0), (1, 0), (843874818, 0), (528642, 0), (4, 0), (2, 0), (604242432, 0), (819461, 0), (819457, 0), (608977410, 0), (5, 0), (2, 0), (1078481409, 0), (911141507842, 0), (25207297, 0), (558109186, 0), (786688, 0), (1095533058, 0), (1078755841, 0), (8, 0), (819462, 0), (25207298, 0), (1078739457, 0), (819462, 0), (8413697, 0), (76300800, 0), (5, 0), (608977410, 0), (608977409, 0), (819456, 0), (541331969, 0), (272892416, 0), (4, 0), (76288513, 0), (8, 0), (8, 0), (558109186, 0), (540928, 0), (4, 0), (5, 0), (1379557458688, 0), (819463, 0), (540930, 0), (819461, 0), (604246529, 0), (819461, 0), (558383618, 0), (272892416, 0), (8449, 0), (1379524150016, 0), (1078739457, 0), (266498, 0), (604783104, 0), (5, 0), (1095533058, 0), (24832, 0), (8, 0), (5, 0), (76300801, 0), (0, 0), (7, 0), (572309127938, 0), (1, 0)]
  | 5, 7 => [(4, 0), (1078477314, 0), (6, 0), (8, 0), (272892416, 0), (524544, 0), (3, 0), (541884930, 0), (819456, 0), (911141507842, 0), (1078755842, 0), (3, 0), (1095533057, 0), (7, 0), (1078755840, 0), (272892416, 0), (0, 0), (1, 0), (872681984, 0), (528641, 0), (41217, 0), (5, 0), (8, 0), (558371329, 0), (4, 0), (76317184, 0), (5, 0), (528641, 0), (1091047938, 0), (1, 0), (608977410, 0), (1078477314, 0), (8430082, 0), (803079, 0), (365945160448, 0), (7, 0), (8, 0), (272892416, 0), (608440834, 0), (528644, 0), (262400, 0), (3, 0), (8450, 0), (528641, 0), (528642, 0), (6, 0), (339780097, 0), (3, 0), (2, 0), (1379557458689, 0), (365945160448, 0), (7, 0), (272892416, 0), (4, 0), (1078755840, 0), (5, 0), (272892416, 0), (872956416, 0), (24832, 0), (876634625, 0), (910805959424, 0), (3, 0), (572321698562, 0), (76300800, 0)]
  | 5, 8 => [(1078755841, 0), (524544, 0), (608977409, 0), (5, 0), (608977410, 0), (1078755842, 0), (339780098, 0), (1095533058, 0), (872960513, 0), (528642, 0), (6, 0), (5, 0), (8, 0), (4, 0), (558109185, 0), (540928, 0), (4, 0), (272892416, 0), (5, 0), (819464, 0), (558383618, 0), (604242432, 0), (1396704035584, 0), (1078477314, 0), (266498, 0), (819462, 0), (2, 0), (41217, 0), (7, 0), (803073, 0), (839664128, 0), (6, 0), (273433090, 0), (4, 0), (872440322, 0), (803080, 0), (3, 0), (1078755841, 0), (3, 0), (819461, 0), (872940032, 0), (1095533057, 0), (877138433, 0), (872944129, 0), (2, 0), (558383618, 0), (75764225, 0), (1379523887872, 0), (7, 0), (25223681, 0), (1, 0), (6, 0), (1, 0), (42000898, 0), (8, 0), (872956416, 0), (558371330, 0), (839647744, 0), (1078755841, 0), (1078477314, 0), (4, 0), (1078739458, 0), (528641, 0), (8430081, 0)]
  | 5, 9 => [(25223680, 0), (7, 0), (1078739456, 0), (5, 0), (6, 0), (24832, 0), (272892416, 0), (1078739458, 0), (2, 0), (572309127937, 0), (819462, 0), (528641, 0), (1091047937, 0), (558371330, 0), (3, 0), (604242432, 0), (6, 0), (76317184, 0), (872677888, 0), (1095533057, 0), (335553024, 0), (827081217, 0), (272892416, 0), (872956416, 0), (1078739457, 0), (7, 0), (1078739457, 0), (3, 0), (3, 0), (1078477314, 0), (2, 0), (604246528, 0), (1078755842, 0), (558383618, 0), (5, 0), (6, 0), (803074, 0), (7, 0), (1078739458, 0), (2, 0), (1, 0), (5, 0), (272892416, 0), (1, 0), (528641, 0), (839647744, 0), (24832, 0), (2, 0), (819462, 0), (1078739457, 0), (7, 0), (558371329, 0), (819461, 0), (604004864, 0), (42000897, 0), (335553024, 0), (7, 0), (819456, 0), (603988480, 0), (790787, 0), (7, 0), (3, 0), (272892416, 0), (5, 0)]
  | 5, 10 => [(571834897153, 0), (819462, 0), (76288513, 0), (876651009, 0), (5, 0), (558383617, 0), (843584001, 0), (872456706, 0), (608977409, 0), (24832, 0), (819461, 0), (76304897, 0), (528642, 0), (3, 0), (1078477312, 0), (266498, 0), (839664128, 0), (911141507841, 0), (877150722, 0), (537133568, 0), (5, 0), (872681984, 0), (558371329, 0), (5, 0), (5, 0), (524544, 0), (608977409, 0), (872960514, 0), (819462, 0), (76022272, 0), (872944129, 0), (0, 0), (608199169, 0), (3, 0), (5, 0), (3, 0), (1379523887872, 0), (273170944, 0), (571834897153, 0), (872944130, 0), (1078477314, 0), (8446465, 0), (8430080, 0), (604246528, 0), (819456, 0), (819456, 0), (786688, 0), (8, 0), (6, 0), (5, 0), (608977409, 0), (872681984, 0), (3, 0), (1, 0), (25174528, 0), (25207298, 0), (25223681, 0), (524544, 0), (3, 0), (1396703773440, 0), (819461, 0), (843874817, 0), (608977409, 0), (608977409, 0)]
  | 5, 11 => [(823553, 0), (339780097, 0), (819462, 0), (7, 0), (819464, 0), (8450, 0), (25207298, 0), (76321281, 0), (4, 0), (608977409, 0), (335553024, 0), (4, 0), (8430080, 0), (6, 0), (822870528, 0), (872944129, 0), (545026, 0), (1078739458, 0), (558383618, 0), (571834897154, 0), (7, 0), (839664128, 0), (8, 0), (540928, 0), (6, 0), (872677888, 0), (6, 0), (5, 0), (572309127938, 0), (3, 0), (1095533057, 0), (4, 0), (3, 0), (266497, 0), (872681986, 0), (6, 0), (75764225, 0), (7, 0), (872677888, 0), (1, 0), (604246528, 0), (819463, 0), (5, 0), (1095533058, 0), (872681984, 0), (1078739457, 0), (7, 0), (266498, 0), (1078755841, 0), (266497, 0), (7, 0), (6, 0), (541331970, 0), (4, 0), (1078755842, 0), (545025, 0), (335553024, 0), (25223681, 0), (604246528, 0), (558383617, 0), (1091047937, 0), (272892416, 0), (4, 0), (7, 0)]
  | 5, 12 => [(6, 0), (1379557458690, 0), (1379557458689, 0), (2, 0), (5, 0), (1095533058, 0), (822870528, 0), (3, 0), (822346240, 0), (0, 0), (604766720, 0), (272892416, 0), (1396703773440, 0), (608977410, 0), (41217, 0), (839401984, 0), (1379557462786, 0), (872681984, 0), (572309127937, 0), (8, 0), (6, 0), (3, 0), (604246530, 0), (5, 0), (819461, 0), (1078477313, 0), (553910784, 0), (6, 0), (272892416, 0), (76038656, 0), (0, 0), (4, 0), (872440321, 0), (76284416, 0), (1095533057, 0), (41217, 0), (827081218, 0), (5, 0), (819463, 0), (6, 0), (41217, 0), (335585793, 0), (4, 0), (827081217, 0), (1, 0), (272892416, 0), (71344642, 0), (1095533058, 0), (876634625, 0), (3, 0), (8450, 0), (272892416, 0), (540928, 0), (71328257, 0), (1095533058, 0), (7, 0), (528641, 0), (6, 0), (272892416, 0), (876876289, 0), (3, 0), (604246528, 0), (786688, 0), (1078477314, 0)]
  | 5, 13 => [(0, 0), (24833, 0), (266498, 0), (3, 0), (5, 0), (839385600, 0), (3, 0), (4, 0), (41217, 0), (872681984, 0), (608977410, 0), (2, 0), (608977410, 0), (266498, 0), (6, 0), (6, 0), (872681984, 0), (4, 0), (558109186, 0), (819456, 0), (3, 0), (7, 0), (8, 0), (1078739458, 0), (5, 0), (2, 0), (872681984, 0), (803079, 0), (75760128, 0), (572321698562, 0), (1078755842, 0), (2, 0), (4, 0), (5, 0), (0, 0), (608977410, 0), (1078739457, 0), (827081218, 0), (1078739457, 0), (7, 0), (8, 0), (608440833, 0), (1078755842, 0), (872681984, 0), (57600, 0), (3, 0), (911141507841, 0), (8430082, 0), (0, 0), (572309127938, 0), (4, 0), (604246529, 0), (1078739458, 0), (3, 0), (608977409, 0), (1078481409, 0), (4, 0), (3, 0), (554172928, 0), (604242432, 0), (823553, 0), (819462, 0), (3, 0), (8, 0)]
  | 5, 14 => [(5, 0), (872456705, 0), (266498, 0), (5, 0), (604246528, 0), (76038656, 0), (528642, 0), (2, 0), (826823169, 0), (604246528, 0), (877150721, 0), (541331970, 0), (803072, 0), (1, 0), (8, 0), (810029569, 0), (1379557458690, 0), (1078477312, 0), (604246528, 0), (1, 0), (541331969, 0), (608977410, 0), (25223682, 0), (5, 0), (608977410, 0), (3, 0), (541884929, 0), (819464, 0), (819461, 0), (1396704035584, 0), (5, 0), (6, 0), (25207297, 0), (604246528, 0), (340263424, 0), (2, 0), (6, 0), (843874817, 0), (1, 0), (3, 0), (7, 0), (1, 0), (1078477314, 0), (872681984, 0), (3, 0), (272892416, 0), (6, 0), (843874817, 0), (7, 0), (266497, 0), (819461, 0), (819456, 0), (803080, 0), (340525568, 0), (819461, 0), (877154817, 0), (604246528, 0), (8448, 0), (266497, 0), (42000896, 0), (819461, 0), (5, 0), (4, 0), (0, 0)]
  | 5, 15 => [(6, 0), (272892416, 0), (8446466, 0), (5, 0), (8, 0), (8450, 0), (3, 0), (25223680, 0), (1379557458689, 0), (5, 0), (8, 0), (340525568, 0), (272892416, 0), (1095533058, 0), (7, 0), (877150721, 0), (827081218, 0), (571834897153, 0), (604246529, 0), (3, 0), (3, 0), (572321698561, 0), (1078481410, 0), (1, 0), (3, 0), (1095533058, 0), (7, 0), (24833, 0), (3, 0), (819462, 0), (805569024, 0), (608977409, 0), (4, 0), (8448, 0), (7, 0), (41218, 0), (7, 0), (572309127938, 0), (5, 0), (4, 0), (1379523887872, 0), (1078477313, 0), (843874817, 0), (843874818, 0), (25207296, 0), (1095533056, 0), (528642, 0), (8449, 0), (839647744, 0), (604242432, 0), (872681984, 0), (540928, 0), (7, 0), (604246528, 0), (545026, 0), (1091047938, 0), (827081218, 0), (5, 0), (545025, 0), (41218, 0), (524544, 0), (75764224, 0), (8413697, 0), (7, 0)]
  | 5, 16 => [(1078477313, 0), (6, 0), (558109186, 0), (8448, 0), (1396703773440, 0), (558383618, 0), (5, 0), (911141507841, 0), (839401984, 0), (0, 0), (819461, 0), (872681984, 0), (786688, 0), (1091047937, 0), (266498, 0), (1091310081, 0), (1078739457, 0), (572309127937, 0), (3, 0), (3, 0), (545026, 0), (7, 0), (819462, 0), (843874818, 0), (528642, 0), (1078481410, 0), (272892416, 0), (872960513, 0), (8, 0), (5, 0), (8, 0), (7, 0), (1095533057, 0), (877150721, 0), (272892416, 0), (3, 0), (872423936, 0), (872940032, 0), (807170, 0), (1095533057, 0), (1078755841, 0), (3, 0), (827081217, 0), (558383617, 0), (8, 0), (839385600, 0), (572309127937, 0), (827081217, 0), (1078739458, 0), (540928, 0), (872940032, 0), (790785, 0), (8, 0), (3, 0), (545025, 0), (822346240, 0), (8, 0), (272892416, 0), (545026, 0), (0, 0), (42000898, 0), (75764225, 0), (8413696, 0), (819461, 0)]
  | 5, 17 => [(524544, 0), (604246528, 0), (4, 0), (4, 0), (6, 0), (1078755841, 0), (6, 0), (1, 0), (3, 0), (5, 0), (1078477313, 0), (4, 0), (803080, 0), (6, 0), (76317184, 0), (1095533057, 0), (4, 0), (3, 0), (4, 0), (2, 0), (558383617, 0), (554172928, 0), (803072, 0), (604004864, 0), (1078739457, 0), (1379523887872, 0), (5, 0), (6, 0), (8448, 0), (5, 0), (558383617, 0), (24833, 0), (819462, 0), (0, 0), (528641, 0), (877150721, 0), (272892416, 0), (5, 0), (872956416, 0), (7, 0), (872960513, 0), (5, 0), (272892416, 0), (1078739456, 0), (1, 0), (1078481409, 0), (819456, 0), (6, 0), (572309127938, 0), (6, 0), (5, 0), (6, 0), (2, 0), (819456, 0), (3, 0), (827081217, 0), (272892416, 0), (7, 0), (5, 0), (608977409, 0), (839647744, 0), (558383618, 0), (57600, 0), (1078477313, 0)]
  | 5, 18 => [(572309127938, 0), (5, 0), (608977409, 0), (572321698561, 0), (2, 0), (4, 0), (608977410, 0), (528643, 0), (8446464, 0), (5, 0), (528642, 0), (572309127938, 0), (819456, 0), (25207297, 0), (266496, 0), (3, 0), (0, 0), (335553024, 0), (819458, 0), (5, 0), (7, 0), (558383618, 0), (839401984, 0), (1095533056, 0), (608977409, 0), (76317185, 0), (5, 0), (1, 0), (524544, 0), (6, 0), (843874817, 0), (76026369, 0), (1, 0), (528641, 0), (266496, 0), (1078477314, 0), (843874817, 0), (558109185, 0), (810029570, 0), (872423936, 0), (604004864, 0), (1095533056, 0), (528641, 0), (3, 0), (5, 0), (540928, 0), (339780097, 0), (540928, 0), (790786, 0), (76026370, 0), (5, 0), (872940032, 0), (1095533057, 0), (1095533056, 0), (7, 0), (272892416, 0), (76026369, 0), (872940032, 0), (273433088, 0), (272892416, 0), (4, 0), (3, 0), (872956416, 0), (8, 0)]
  | 5, 19 => [(266499, 0), (262400, 0), (7, 0), (819461, 0), (272892416, 0), (803079, 0), (4, 0), (872681985, 0), (5, 0), (1078481410, 0), (1, 0), (42000897, 0), (528641, 0), (272892416, 0), (3, 0), (1379557458689, 0), (819463, 0), (1078755842, 0), (272892416, 0), (6, 0), (3, 0), (604246528, 0), (537133568, 0), (819461, 0), (1379557458689, 0), (541606401, 0), (1379557458688, 0), (8, 0), (6, 0), (558383617, 0), (1379557458690, 0), (1095533057, 0), (558383618, 0), (1379524150016, 0), (803072, 0), (57600, 0), (8413698, 0), (1078755841, 0), (528642, 0), (786688, 0), (572309127937, 0), (24833, 0), (75764226, 0), (41218, 0), (4, 0), (0, 0), (786688, 0), (872960514, 0), (819456, 0), (5, 0), (266499, 0), (4, 0), (4, 0), (1095533057, 0), (67133952, 0), (558383617, 0), (4, 0), (7, 0), (6, 0), (5, 0), (803072, 0), (827081217, 0), (5, 0), (3, 0)]
  | 5, 20 => [(827081217, 0), (803079, 0), (803080, 0), (5, 0), (0, 0), (24833, 0), (604246530, 0), (57600, 0), (1078755842, 0), (786688, 0), (7, 0), (528642, 0), (4, 0), (8, 0), (603988480, 0), (3, 0), (5, 0), (0, 0), (8448, 0), (0, 0), (545025, 0), (4, 0), (1078477314, 0), (608977409, 0), (7, 0), (1078477313, 0), (819463, 0), (819461, 0), (540928, 0), (803079, 0), (558383617, 0), (5, 0), (1078477313, 0), (340263424, 0), (76026369, 0), (6, 0), (608977410, 0), (41216, 0), (272892416, 0), (1108103681, 0), (365945160448, 0), (823553, 0), (1, 0), (545025, 0), (1, 0), (6, 0), (872944130, 0), (6, 0), (5, 0), (1078755841, 0), (2, 0), (0, 0), (1078755841, 0), (1078755840, 0), (807169, 0), (5, 0), (541331969, 0), (1078755842, 0), (827081218, 0), (1, 0), (807169, 0), (809767425, 0), (8, 0), (558383617, 0)]
  | 5, 21 => [(786688, 0), (4, 0), (807169, 0), (4, 0), (1095533057, 0), (1379557458688, 0), (0, 0), (843862529, 0), (1396704035584, 0), (7, 0), (558383617, 0), (608977409, 0), (4, 0), (3, 0), (41218, 0), (24834, 0), (272892416, 0), (7, 0), (872940032, 0), (67133952, 0), (4, 0), (7, 0), (803079, 0), (6, 0), (843874818, 0), (1095533057, 0), (872677888, 0), (819456, 0), (8, 0), (5, 0), (819456, 0), (272892416, 0), (5, 0), (524544, 0), (3, 0), (7, 0), (1379557458688, 0), (25207296, 0), (540928, 0), (843874817, 0), (273170945, 0), (843874817, 0), (819463, 0), (6, 0), (5, 0), (8430081, 0), (1379524150016, 0), (4, 0), (819456, 0), (4, 0), (1078755842, 0), (76042754, 0), (819462, 0), (809767425, 0), (5, 0), (8430082, 0), (76038656, 0), (0, 0), (1078739457, 0), (339780098, 0), (4, 0), (4, 0), (558371330, 0), (3, 0)]
  | 5, 22 => [(1095533058, 0), (1095533057, 0), (2, 0), (5, 0), (872677888, 0), (4, 0), (2, 0), (7, 0), (1396703773440, 0), (872960513, 0), (872681985, 0), (6, 0), (819461, 0), (7, 0), (872677888, 0), (1, 0), (572321698561, 0), (1078755841, 0), (5, 0), (266498, 0), (1095533057, 0), (272892416, 0), (6, 0), (819462, 0), (3, 0), (872956416, 0), (5, 0), (1078755842, 0), (7, 0), (911141507842, 0), (872423936, 0), (4, 0), (1078481410, 0), (635928052480, 0), (272892416, 0), (4, 0), (67133952, 0), (540928, 0), (7, 0), (2, 0), (6, 0), (5, 0), (8, 0), (1379557458689, 0), (25207298, 0), (6, 0), (5, 0), (1078755840, 0), (5, 0), (1095242241, 0), (8413697, 0), (1078477313, 0), (819462, 0), (24834, 0), (803072, 0), (8, 0), (877150721, 0), (572321698562, 0), (4, 0), (819463, 0), (365945160448, 0), (1396704035584, 0), (41218, 0), (803072, 0)]
  | 5, 23 => [(2, 0), (3, 0), (1078739457, 0), (8413696, 0), (1078739457, 0), (558662145, 0), (5, 0), (8413696, 0), (272892416, 0), (843874818, 0), (0, 0), (272892416, 0), (272892416, 0), (843600385, 0), (540928, 0), (524544, 0), (7, 0), (608199170, 0), (872440320, 0), (803072, 0), (1078755842, 0), (75764226, 0), (545026, 0), (1, 0), (4, 0), (41218, 0), (2, 0), (5, 0), (6, 0), (6, 0), (75764224, 0), (4, 0), (7, 0), (5, 0), (604242432, 0), (1396704035584, 0), (790788, 0), (7, 0), (7, 0), (819456, 0), (2, 0), (819456, 0), (272892416, 0), (1, 0), (1078755842, 0), (872681984, 0), (4, 0), (819456, 0), (272892416, 0), (786688, 0), (1078739458, 0), (608199169, 0), (872956416, 0), (8413697, 0), (1, 0), (5, 0), (5, 0), (76022272, 0), (839401984, 0), (790785, 0), (3, 0), (266496, 0), (604004864, 0), (1078477313, 0)]
  | 5, 24 => [(558645761, 0), (558662146, 0), (272892416, 0), (340525568, 0), (1078755842, 0), (4, 0), (7, 0), (41217, 0), (1078477312, 0), (1078477313, 0), (604246530, 0), (7, 0), (266497, 0), (3, 0), (57600, 0), (1379557458690, 0), (25207297, 0), (25207297, 0), (24834, 0), (6, 0), (8413696, 0), (76022272, 0), (604246528, 0), (41216, 0), (1095533057, 0), (4, 0), (2, 0), (273416704, 0), (3, 0), (0, 0), (266497, 0), (827068929, 0), (1, 0), (67133952, 0), (7, 0), (5, 0), (3, 0), (2, 0), (541331970, 0), (5, 0), (272892416, 0), (8430080, 0), (1078755841, 0), (872677888, 0), (71328258, 0), (1078739458, 0), (1078739458, 0), (76042753, 0), (8446465, 0), (1379524150016, 0), (810029569, 0), (5, 0), (266497, 0), (7, 0), (1078481410, 0), (1078477313, 0), (558371330, 0), (3, 0), (877150722, 0), (839385600, 0), (790786, 0), (3, 0), (3, 0), (528642, 0)]
  | 5, 25 => [(3, 0), (8, 0), (2, 0), (8413696, 0), (272892416, 0), (75760128, 0), (1078477313, 0), (3, 0), (76042754, 0), (5, 0), (819462, 0), (819456, 0), (872960513, 0), (3, 0), (272892416, 0), (266497, 0), (3, 0), (75764225, 0), (1078755842, 0), (272892416, 0), (7, 0), (558383618, 0), (4, 0), (6, 0), (572309127937, 0), (273154560, 0), (6, 0), (76042753, 0), (272892416, 0), (5, 0), (7, 0), (3, 0), (7, 0), (2, 0), (6, 0), (872440320, 0), (6, 0), (604242432, 0), (790785, 0), (1078739458, 0), (827081218, 0), (604242432, 0), (6, 0), (1095533058, 0), (24834, 0), (558109185, 0), (5, 0), (545025, 0), (1, 0), (272892416, 0), (0, 0), (5, 0), (2, 0), (3, 0), (827081217, 0), (5, 0), (872940032, 0), (3, 0), (266499, 0), (545025, 0), (3, 0), (839401984, 0), (803072, 0), (843874818, 0)]
  | 5, 26 => [(4, 0), (872681986, 0), (41216, 0), (6, 0), (558645762, 0), (4, 0), (803072, 0), (340263424, 0), (877150721, 0), (5, 0), (604246530, 0), (819456, 0), (71328257, 0), (558383618, 0), (553910784, 0), (558383617, 0), (839401984, 0), (1078755840, 0), (5, 0), (7, 0), (42000896, 0), (572321698561, 0), (339780098, 0), (24834, 0), (6, 0), (6, 0), (1078739457, 0), (1078755841, 0), (0, 0), (3, 0), (2, 0), (1078481409, 0), (266499, 0), (5, 0), (41216, 0), (558383617, 0), (3, 0), (839385600, 0), (572309127937, 0), (528642, 0), (76317184, 0), (2, 0), (786688, 0), (604242432, 0), (1, 0), (76317186, 0), (872681984, 0), (340525568, 0), (1091047937, 0), (809767426, 0), (528641, 0), (8450, 0), (1, 0), (604242432, 0), (8, 0), (843874817, 0), (4, 0), (272892416, 0), (558383618, 0), (635928052480, 0), (572309127938, 0), (3, 0), (3, 0), (545026, 0)]
  | 5, 27 => [(25223680, 0), (1078755841, 0), (6, 0), (603988480, 0), (572309127937, 0), (839385600, 0), (1095533058, 0), (604246528, 0), (266497, 0), (872423936, 0), (6, 0), (558383617, 0), (76300800, 0), (0, 0), (1078477313, 0), (1095533058, 0), (3, 0), (7, 0), (1, 0), (5, 0), (786688, 0), (272892416, 0), (541331970, 0), (272892416, 0), (803079, 0), (558383618, 0), (5, 0), (8, 0), (4, 0), (572309127937, 0), (76026370, 0), (541331969, 0), (872681984, 0), (872944129, 0), (6, 0), (819461, 0), (266497, 0), (8446464, 0), (2, 0), (6, 0), (8, 0), (839664128, 0), (8446465, 0), (1078739457, 0), (266497, 0), (25207298, 0), (604246528, 0), (877150721, 0), (872956416, 0), (272892416, 0), (5, 0), (272892416, 0), (545025, 0), (872681985, 0), (7, 0), (1, 0), (2, 0), (24832, 0), (24834, 0), (872440320, 0), (524544, 0), (5, 0), (272892416, 0), (272892416, 0)]
  | 5, 28 => [(872681986, 0), (6, 0), (3, 0), (4, 0), (0, 0), (8, 0), (1, 0), (42000897, 0), (819456, 0), (786688, 0), (0, 0), (786688, 0), (558383617, 0), (25223680, 0), (1, 0), (558109185, 0), (71328256, 0), (843874818, 0), (1379523887872, 0), (6, 0), (3, 0), (1078477314, 0), (826544641, 0), (42000896, 0), (6, 0), (1078477312, 0), (6, 0), (541606402, 0), (608977410, 0), (5, 0), (6, 0), (24833, 0), (25223682, 0), (272892416, 0), (558371329, 0), (1379557462785, 0), (6, 0), (545026, 0), (819458, 0), (2, 0), (1396703773440, 0), (540929, 0), (1, 0), (335553024, 0), (604246528, 0), (604246529, 0), (572309127937, 0), (262400, 0), (872956416, 0), (827081217, 0), (7, 0), (4, 0), (1078755841, 0), (608977410, 0), (6, 0), (803074, 0), (6, 0), (266498, 0), (1078739457, 0), (6, 0), (8, 0), (1078755842, 0), (5, 0), (558383618, 0)]
  | 5, 29 => [(5, 0), (1, 0), (71344641, 0), (839647744, 0), (6, 0), (604242432, 0), (6, 0), (2, 0), (5, 0), (877150721, 0), (608977409, 0), (266498, 0), (76038657, 0), (803079, 0), (8, 0), (604246529, 0), (819457, 0), (3, 0), (3, 0), (807169, 0), (1095242242, 0), (839385600, 0), (872677888, 0), (5, 0), (1, 0), (819462, 0), (272892416, 0), (3, 0), (7, 0), (3, 0), (819462, 0), (1078755842, 0), (545025, 0), (608199170, 0), (8, 0), (335553024, 0), (1095533056, 0), (1, 0), (872681985, 0), (71344641, 0), (872681984, 0), (2, 0), (1095533056, 0), (803072, 0), (803072, 0), (272892416, 0), (608199169, 0), (1078755841, 0), (1, 0), (872940032, 0), (76284416, 0), (819456, 0), (1078739458, 0), (910805959424, 0), (1108087297, 0), (7, 0), (76300802, 0), (1078477314, 0), (272892416, 0), (4, 0), (5, 0), (6, 0), (541331969, 0), (1078755841, 0)]
  | 5, 30 => [(266497, 0), (839664128, 0), (5, 0), (8, 0), (3, 0), (266498, 0), (25223682, 0), (872681984, 0), (8430081, 0), (558383617, 0), (608977409, 0), (24834, 0), (5, 0), (3, 0), (823554, 0), (1078739456, 0), (272892416, 0), (524544, 0), (2, 0), (1078739458, 0)]
  | 6, 0 => [(540929, 0), (0, 0), (5, 0), (2, 0), (540930, 0), (76038656, 0), (5, 0), (266497, 0), (7, 0), (57600, 0), (604004865, 0), (5, 0), (5, 0), (5, 0), (524544, 0), (2, 0), (8, 0), (1078755841, 0), (0, 0), (24832, 0), (5, 0), (807169, 0), (5, 0), (524544, 0), (807170, 0), (1, 0), (558383617, 0), (335585794, 0), (8, 0), (545026, 0), (6, 0), (76300801, 0), (604246528, 0), (1, 0), (528642, 0), (8448, 0), (608199169, 0), (819461, 0), (3, 0), (1, 0), (5, 0), (8448, 0), (528642, 0), (807169, 0), (786688, 0), (266498, 0), (5, 0), (558383618, 0), (6, 0), (608199169, 0), (8, 0), (24834, 0), (3, 0), (25223680, 0), (8448, 0), (540929, 0), (540928, 0), (41217, 0), (71328256, 0), (819457, 0), (24834, 0), (262400, 0), (3, 0), (608977410, 0)]
  | 6, 1 => [(1078739456, 0), (4, 0), (803074, 0), (528641, 0), (819456, 0), (41217, 0), (7, 0), (266497, 0), (262400, 0), (4, 0), (41217, 0), (2, 0), (57601, 0), (8449, 0), (545026, 0), (24834, 0), (57601, 0), (6, 0), (545025, 0), (7, 0), (7, 0), (1078755841, 0), (4, 0), (545026, 0), (8, 0), (262400, 0), (604004865, 0), (5, 0), (823553, 0), (803074, 0), (872960514, 0), (604246530, 0), (540930, 0), (4, 0), (24834, 0), (266496, 0), (3, 0), (3, 0), (266499, 0), (266496, 0), (803073, 0), (2, 0), (545025, 0), (872681984, 0), (807170, 0), (608977410, 0), (1078477314, 0), (8449, 0), (872956416, 0), (5, 0), (839385600, 0), (1078477312, 0), (803072, 0), (1091047937, 0), (41217, 0), (266496, 0), (872681986, 0), (1, 0), (1, 0), (540928, 0), (41218, 0), (6, 0), (5, 0), (41217, 0)]
  | 6, 2 => [(1078477314, 0), (6, 0), (24834, 0), (266496, 0), (41218, 0), (872681984, 0), (6, 0), (57602, 0), (76042753, 0), (803074, 0), (0, 0), (545026, 0), (807169, 0), (1, 0), (266496, 0), (8, 0), (3, 0), (4, 0), (41217, 0), (2, 0), (545025, 0), (1095533056, 0), (819457, 0), (807169, 0), (540930, 0), (803074, 0), (71344642, 0), (76042753, 0), (819456, 0), (545025, 0), (5, 0), (24833, 0), (3, 0), (8449, 0), (524544, 0), (57600, 0), (24833, 0), (823553, 0), (6, 0), (24832, 0), (76300802, 0), (57601, 0), (540928, 0), (5, 0), (42000896, 0), (266497, 0), (803072, 0), (2, 0), (4, 0), (76038658, 0), (786688, 0), (540928, 0), (545026, 0), (24833, 0), (1, 0), (8448, 0), (41217, 0), (803073, 0), (608977409, 0), (0, 0), (872960513, 0), (41217, 0), (3, 0), (524544, 0)]
  | 6, 3 => [(262400, 0), (24832, 0), (3, 0), (2, 0), (8, 0), (872944130, 0), (75764225, 0), (4, 0), (2, 0), (7, 0), (266498, 0), (1, 0), (608199170, 0), (6, 0), (8448, 0), (0, 0), (5, 0), (803073, 0), (24834, 0), (41217, 0), (872940032, 0), (1, 0), (266497, 0), (872960514, 0), (5, 0), (0, 0), (262400, 0), (803073, 0), (8, 0), (8413698, 0), (803072, 0), (25207298, 0), (266496, 0), (545025, 0), (24833, 0), (3, 0), (262400, 0), (0, 0), (25223681, 0), (262400, 0), (76284416, 0), (4, 0), (24834, 0), (2, 0), (524544, 0), (262400, 0), (4, 0), (528641, 0), (8413696, 0), (25223681, 0), (819461, 0), (872456706, 0), (262400, 0), (1, 0), (57602, 0), (6, 0), (6, 0), (7, 0), (24833, 0), (3, 0), (266497, 0), (524544, 0), (8430080, 0), (5, 0)]
  | 6, 4 => [(24832, 0), (8448, 0), (5, 0), (528641, 0), (41217, 0), (24833, 0), (790785, 0), (6, 0), (786688, 0), (6, 0), (540928, 0), (8430082, 0), (558383618, 0), (5, 0), (262400, 0), (8448, 0), (6, 0), (8413697, 0), (4, 0), (57600, 0), (3, 0), (24834, 0), (8448, 0), (57601, 0), (819458, 0), (340263424, 0), (0, 0), (262400, 0), (5, 0), (24833, 0), (819461, 0), (545025, 0), (3, 0), (4, 0), (839385600, 0), (2, 0), (3, 0), (872956417, 0), (4, 0), (2, 0), (803072, 0), (540929, 0), (545025, 0), (266497, 0), (6, 0), (545026, 0), (872440321, 0), (1, 0), (262400, 0), (8448, 0), (545026, 0), (558383618, 0), (41217, 0), (24832, 0), (608977410, 0), (2, 0), (872440321, 0), (823554, 0), (41216, 0), (558383618, 0), (604246528, 0), (4, 0), (266497, 0), (3, 0)]
  | 6, 5 => [(8448, 0), (3, 0), (872944130, 0), (5, 0), (8449, 0), (42000896, 0), (24834, 0), (1078477313, 0), (2, 0), (8, 0), (266498, 0), (7, 0), (5, 0), (57601, 0), (266496, 0), (823553, 0), (41217, 0), (71328257, 0), (339780097, 0), (25223681, 0), (4, 0), (819457, 0), (803072, 0), (5, 0), (545025, 0), (5, 0), (8448, 0), (803073, 0), (803072, 0), (4, 0), (6, 0), (7, 0), (41218, 0), (872960514, 0), (340525568, 0), (8448, 0), (7, 0), (3, 0), (7, 0), (339747328, 0), (1, 0), (3, 0), (41218, 0), (8448, 0), (24834, 0), (6, 0), (819456, 0), (266496, 0), (803072, 0), (24834, 0), (2, 0), (41217, 0), (603988480, 0), (339747328, 0), (5, 0), (545026, 0), (2, 0), (0, 0), (604004866, 0), (2, 0), (41217, 0), (24834, 0), (540930, 0), (266496, 0)]
  | 6, 6 => [(24832, 0), (1, 0), (872681984, 0), (5, 0), (545026, 0), (545026, 0), (57602, 0), (41218, 0), (8448, 0), (540928, 0), (24834, 0), (545025, 0), (3, 0), (76042753, 0), (8449, 0), (528641, 0), (41218, 0), (7, 0), (803074, 0), (3, 0), (6, 0), (6, 0), (41218, 0), (0, 0), (786688, 0), (24833, 0), (3, 0), (803073, 0), (3, 0), (24833, 0), (540929, 0), (71344642, 0), (24832, 0), (262400, 0), (41217, 0), (4, 0), (803072, 0), (540928, 0), (3, 0), (5, 0), (0, 0), (6, 0), (1095533058, 0), (57602, 0), (2, 0), (540929, 0), (608440833, 0), (540928, 0), (5, 0), (24834, 0), (8450, 0), (528641, 0), (8, 0), (8, 0), (608199169, 0), (545026, 0), (5, 0), (1, 0), (3, 0), (5, 0), (5, 0), (1095533057, 0), (0, 0), (0, 0)]
  | 6, 7 => [(76026369, 0), (786688, 0), (1078739458, 0), (7, 0), (4, 0), (75764224, 0), (41218, 0), (540928, 0), (803074, 0), (76300802, 0), (57600, 0), (5, 0), (558109186, 0), (3, 0), (819462, 0), (524544, 0), (0, 0), (24834, 0), (41217, 0), (340263424, 0), (819457, 0), (4, 0), (540929, 0), (266498, 0), (872944130, 0), (823553, 0), (3, 0), (75764224, 0), (8, 0), (3, 0), (819456, 0), (25223682, 0), (266498, 0), (5, 0), (3, 0), (0, 0), (545025, 0), (2, 0), (872681984, 0), (24832, 0), (7, 0), (24832, 0), (4, 0), (3, 0), (24834, 0), (262400, 0), (5, 0), (3, 0), (545025, 0), (8446466, 0), (8448, 0), (558109185, 0), (57600, 0), (5, 0), (24833, 0), (57601, 0), (872681985, 0), (41217, 0), (540930, 0), (24834, 0), (524544, 0), (3, 0), (823553, 0), (1, 0)]
  | 6, 8 => [(8, 0), (57600, 0), (0, 0), (545025, 0), (25207296, 0), (8448, 0), (819456, 0), (5, 0), (807169, 0), (24833, 0), (76042753, 0), (4, 0), (6, 0), (540928, 0), (41217, 0), (558383618, 0), (6, 0), (24834, 0), (25223681, 0), (803073, 0), (24832, 0), (5, 0), (262400, 0), (839647744, 0), (67133952, 0), (3, 0), (7, 0), (41218, 0), (25207296, 0), (8448, 0), (24834, 0), (3, 0), (1, 0), (2, 0), (266497, 0), (1, 0), (819458, 0), (803074, 0), (24833, 0), (5, 0), (545026, 0), (604246528, 0), (819456, 0), (839647744, 0), (5, 0), (3, 0), (5, 0), (8446464, 0), (0, 0), (807169, 0), (41218, 0), (540930, 0), (24833, 0), (558383617, 0), (545026, 0), (1, 0), (5, 0), (8450, 0), (6, 0), (1091047938, 0), (5, 0), (807169, 0), (4, 0), (6, 0)]
  | 6, 9 => [(558383618, 0), (839401984, 0), (558383617, 0), (558109186, 0), (76038656, 0), (819457, 0), (8446464, 0), (41218, 0), (540930, 0), (3, 0), (803073, 0), (807170, 0), (545025, 0), (8448, 0), (7, 0), (266498, 0), (528641, 0), (24833, 0), (803073, 0), (839664128, 0), (24834, 0), (266496, 0), (7, 0), (839401984, 0), (75764225, 0), (0, 0), (545026, 0), (24834, 0), (545025, 0), (803073, 0), (803073, 0), (2, 0), (1078739456, 0), (4, 0), (528641, 0), (3, 0), (1091047937, 0), (4, 0), (803072, 0), (604246529, 0), (5, 0), (8448, 0), (41218, 0), (6, 0), (0, 0), (823553, 0), (3, 0), (872423936, 0), (524544, 0), (819458, 0), (5, 0), (4, 0), (5, 0), (262400, 0), (5, 0), (1, 0), (25223681, 0), (57600, 0), (24834, 0), (6, 0), (57601, 0), (1078739457, 0), (24833, 0), (8448, 0)]
  | 6, 10 => [(3, 0), (823554, 0), (545026, 0), (339747328, 0), (872423936, 0), (545025, 0), (0, 0), (803074, 0), (7, 0), (24833, 0), (803072, 0), (4, 0), (67133952, 0), (1078739457, 0), (266496, 0), (24834, 0), (41216, 0), (545025, 0), (8448, 0), (71344641, 0), (76026370, 0), (4, 0), (24833, 0), (41218, 0), (545025, 0), (41218, 0), (24832, 0), (262400, 0), (819462, 0), (8, 0), (786688, 0), (266496, 0), (41218, 0), (528642, 0), (8448, 0), (545026, 0), (608977409, 0), (41217, 0), (41217, 0), (262400, 0), (4, 0), (3, 0), (6, 0), (266496, 0), (5, 0), (76038657, 0), (4, 0), (41218, 0), (7, 0), (266498, 0), (1095533056, 0), (266497, 0), (8448, 0), (803073, 0), (5, 0), (604004864, 0), (1095533058, 0), (3, 0), (6, 0), (76038657, 0), (872440321, 0), (4, 0), (5, 0), (24834, 0)]
  | 6, 11 => [(6, 0), (872440322, 0), (339780098, 0), (1, 0), (24834, 0), (545025, 0), (5, 0), (266496, 0), (558371329, 0), (803074, 0), (5, 0), (25223680, 0), (57601, 0), (604004864, 0), (41217, 0), (0, 0), (7, 0), (8450, 0), (608440834, 0), (823554, 0), (545026, 0), (790785, 0), (262400, 0), (266498, 0), (8448, 0), (24832, 0), (872944129, 0), (819457, 0), (540929, 0), (545026, 0), (262400, 0), (803074, 0), (41217, 0), (0, 0), (803074, 0), (5, 0), (8448, 0), (1078755842, 0), (24834, 0), (24834, 0), (803073, 0), (24834, 0), (71328257, 0), (266498, 0), (262400, 0), (75764224, 0), (262400, 0), (819456, 0), (604242432, 0), (2, 0), (5, 0), (3, 0), (524544, 0), (3, 0), (545025, 0), (872440320, 0), (819456, 0), (7, 0), (1, 0), (545025, 0), (524544, 0), (24833, 0), (1, 0), (5, 0)]
  | 6, 12 => [(24833, 0), (528641, 0), (819458, 0), (819458, 0), (5, 0), (819456, 0), (528642, 0), (604242432, 0), (0, 0), (41217, 0), (41216, 0), (4, 0), (5, 0), (545026, 0), (41217, 0), (57600, 0), (41217, 0), (6, 0), (872940032, 0), (8448, 0), (819456, 0), (545025, 0), (528641, 0), (545026, 0), (41217, 0), (8413697, 0), (41216, 0), (262400, 0), (558371330, 0), (3, 0), (24832, 0), (803074, 0), (8430081, 0), (558383617, 0), (8448, 0), (262400, 0), (524544, 0), (545026, 0), (57602, 0), (8449, 0), (4, 0), (0, 0), (803074, 0), (5, 0), (558383617, 0), (5, 0), (5, 0), (75760128, 0), (819456, 0), (5, 0), (41218, 0), (8448, 0), (8448, 0), (803074, 0), (76038658, 0), (41218, 0), (540929, 0), (786688, 0), (0, 0), (41216, 0), (839647744, 0), (262400, 0), (8448, 0), (24832, 0)]
  | 6, 13 => [(5, 0), (24833, 0), (823554, 0), (41217, 0), (5, 0), (24833, 0), (266496, 0), (558383617, 0), (1091047938, 0), (3, 0), (8450, 0), (0, 0), (4, 0), (0, 0), (8446464, 0), (3, 0), (41217, 0), (528641, 0), (4, 0), (5, 0), (819462, 0), (8, 0), (558383617, 0), (24832, 0), (3, 0), (528642, 0), (8413696, 0), (790786, 0), (803074, 0), (807170, 0), (0, 0), (2, 0), (4, 0), (819462, 0), (5, 0), (4, 0), (4, 0), (3, 0), (3, 0), (5, 0), (57602, 0), (3, 0), (1, 0), (528642, 0), (5, 0), (266498, 0), (4, 0), (24833, 0), (266496, 0), (872456705, 0), (24834, 0), (1078755840, 0), (3, 0), (41217, 0), (8, 0), (272892416, 0), (540928, 0), (803073, 0), (3, 0), (528642, 0), (803072, 0), (3, 0), (608977410, 0), (803072, 0)]
  | 6, 14 => [(24832, 0), (6, 0), (0, 0), (790785, 0), (872681984, 0), (540928, 0), (57601, 0), (604004865, 0), (6, 0), (1078755840, 0), (0, 0), (262400, 0), (6, 0), (2, 0), (24833, 0), (872423936, 0), (272892416, 0), (76317186, 0), (266496, 0), (6, 0), (6, 0), (604004865, 0), (24833, 0), (540929, 0), (803072, 0), (24834, 0), (528642, 0), (57602, 0), (603988480, 0), (803073, 0), (819456, 0), (24833, 0), (262400, 0), (8448, 0), (803072, 0), (558371330, 0), (41217, 0), (266498, 0), (872960514, 0), (1078755841, 0), (524544, 0), (7, 0), (24834, 0), (540928, 0), (1095533057, 0), (262400, 0), (8448, 0), (528642, 0), (24832, 0), (5, 0), (0, 0), (24832, 0), (545025, 0), (540928, 0), (545026, 0), (786688, 0), (5, 0), (872440322, 0), (1, 0), (41217, 0), (545025, 0), (807169, 0), (807169, 0), (262400, 0)]
  | 6, 15 => [(872960513, 0), (262400, 0), (786688, 0), (558383617, 0), (3, 0), (545026, 0), (262400, 0), (8, 0), (24832, 0), (2, 0), (266497, 0), (819456, 0), (1, 0), (819458, 0), (545025, 0), (24833, 0), (6, 0), (540928, 0), (5, 0), (604004864, 0), (545025, 0), (524544, 0), (545026, 0), (1, 0), (335585794, 0), (8450, 0), (24832, 0), (24832, 0), (819456, 0), (5, 0), (24833, 0), (262400, 0), (41217, 0), (8448, 0), (24832, 0), (5, 0), (1, 0), (4, 0), (545025, 0), (3, 0), (545026, 0), (266496, 0), (24834, 0), (1, 0), (6, 0), (24832, 0), (558109185, 0), (3, 0), (75760128, 0), (823553, 0), (7, 0), (6, 0), (790785, 0), (3, 0), (24833, 0), (5, 0), (604246529, 0), (823553, 0), (1, 0), (41217, 0), (1, 0), (604242432, 0), (6, 0), (335585793, 0)]
  | 6, 16 => [(1095533058, 0), (335585793, 0), (75760128, 0), (266497, 0), (790786, 0), (528642, 0), (4, 0), (524544, 0), (545025, 0), (41216, 0), (7, 0), (24833, 0), (41217, 0), (5, 0), (545026, 0), (545026, 0), (5, 0), (872944130, 0), (8450, 0), (2, 0), (545025, 0), (528642, 0), (41218, 0), (24832, 0), (24832, 0), (540930, 0), (24833, 0), (24832, 0), (57600, 0), (6, 0), (3, 0), (4, 0), (71344641, 0), (57601, 0), (608977409, 0), (8413698, 0), (41217, 0), (2, 0), (6, 0), (57601, 0), (5, 0), (872681986, 0), (41218, 0), (5, 0), (266497, 0), (819456, 0), (266497, 0), (8448, 0), (545025, 0), (524544, 0), (786688, 0), (76038657, 0), (3, 0), (0, 0), (5, 0), (5, 0), (872960514, 0), (57602, 0), (24832, 0), (5, 0), (6, 0), (803073, 0), (3, 0), (540929, 0)]
  | 6, 17 => [(803072, 0), (41217, 0), (24832, 0), (872956417, 0), (24833, 0), (819456, 0), (819457, 0), (8448, 0), (3, 0), (262400, 0), (3, 0), (24833, 0), (524544, 0), (4, 0), (823553, 0), (272892416, 0), (2, 0), (872956417, 0), (24832, 0), (2, 0), (823553, 0), (4, 0), (266497, 0), (872456705, 0), (41218, 0), (528641, 0), (1091047937, 0), (6, 0), (57600, 0), (2, 0), (807170, 0), (7, 0), (76317184, 0), (41216, 0), (24833, 0), (5, 0), (76038656, 0), (272892416, 0), (1078477313, 0), (8449, 0), (528641, 0), (524544, 0), (7, 0), (0, 0), (3, 0), (603988480, 0), (839647744, 0), (2, 0), (803072, 0), (807169, 0), (24832, 0), (1, 0), (262400, 0), (3, 0), (819457, 0), (4, 0), (4, 0), (272892416, 0), (76317186, 0), (819456, 0), (5, 0), (1078739458, 0), (528642, 0), (545025, 0)]
  | 6, 18 => [(2, 0), (8448, 0), (1078755840, 0), (5, 0), (57601, 0), (803073, 0), (272892416, 0), (6, 0), (540930, 0), (272892416, 0), (8449, 0), (8449, 0), (41218, 0), (1078477314, 0), (25207298, 0), (8430081, 0), (558383617, 0), (24834, 0), (24832, 0), (803073, 0), (6, 0), (24833, 0), (540928, 0), (5, 0), (823553, 0), (67133952, 0), (540928, 0), (4, 0), (24834, 0), (71328256, 0), (76300800, 0), (1, 0), (24832, 0), (4, 0), (42000898, 0), (540929, 0), (558371329, 0), (3, 0), (8448, 0), (3, 0), (545026, 0), (0, 0), (604004866, 0), (41216, 0), (819456, 0), (2, 0), (786688, 0), (8430081, 0), (266498, 0), (5, 0), (819456, 0), (545026, 0), (872944129, 0), (41218, 0), (335553024, 0), (262400, 0), (57600, 0), (25223680, 0), (0, 0), (24832, 0), (545026, 0), (540930, 0), (25207297, 0), (41217, 0)]
  | 6, 19 => [(545026, 0), (7, 0), (24832, 0), (4, 0), (335585794, 0), (558383617, 0), (872960513, 0), (540928, 0), (2, 0), (5, 0), (0, 0), (57600, 0), (8, 0), (608440833, 0), (819456, 0), (24832, 0), (6, 0), (3, 0), (8446465, 0), (1078477313, 0), (266496, 0), (335553024, 0), (41218, 0), (266496, 0), (4, 0), (608440833, 0), (24833, 0), (1095533057, 0), (545026, 0), (545025, 0), (5, 0), (24832, 0), (819458, 0), (24832, 0), (41216, 0), (803073, 0), (5, 0), (803072, 0), (7, 0), (1078477312, 0), (24832, 0), (6, 0), (803074, 0), (545026, 0), (5, 0), (41216, 0), (262400, 0), (24832, 0), (3, 0), (528641, 0), (24832, 0), (524544, 0), (266498, 0), (24832, 0), (6, 0), (24834, 0), (41217, 0), (57601, 0), (41217, 0), (608440834, 0), (4, 0), (24833, 0), (24832, 0), (1, 0)]
  | 6, 20 => [(823554, 0), (608199170, 0), (1078477312, 0), (524544, 0), (524544, 0), (75760128, 0), (872440320, 0), (803073, 0), (340263424, 0), (1, 0), (266496, 0), (76022272, 0), (1, 0), (604004865, 0), (24833, 0), (7, 0), (823554, 0), (6, 0), (823553, 0), (262400, 0), (803073, 0), (5, 0), (6, 0), (786688, 0), (24834, 0), (524544, 0), (41217, 0), (5, 0), (8449, 0), (524544, 0), (8430080, 0), (76022272, 0), (819458, 0), (540930, 0), (528642, 0), (8, 0), (1, 0), (524544, 0), (57601, 0), (41218, 0), (24833, 0), (4, 0), (0, 0), (4, 0), (71328256, 0), (5, 0), (41217, 0), (819462, 0), (823554, 0), (24834, 0), (0, 0), (8449, 0), (8450, 0), (8430080, 0), (41218, 0), (545025, 0), (2, 0), (1095533057, 0), (24833, 0), (786688, 0), (3, 0), (545026, 0), (807170, 0), (6, 0)]
  | 6, 21 => [(76042754, 0), (266498, 0), (41217, 0), (6, 0), (528642, 0), (1, 0), (1, 0), (545025, 0), (266497, 0), (3, 0), (803074, 0), (528641, 0), (24833, 0), (2, 0), (786688, 0), (24832, 0), (6, 0), (872956416, 0), (5, 0), (7, 0), (24833, 0), (540928, 0), (76042754, 0), (57601, 0), (8450, 0), (5, 0), (2, 0), (803074, 0), (0, 0), (545025, 0), (41218, 0), (4, 0), (3, 0), (7, 0), (1095533056, 0), (6, 0), (790785, 0), (5, 0), (540930, 0), (8, 0), (272892416, 0), (545025, 0), (823553, 0), (545025, 0), (790785, 0), (266496, 0), (6, 0), (8413696, 0), (6, 0), (1091047938, 0), (540930, 0), (5, 0), (0, 0), (803072, 0), (5, 0), (540930, 0), (3, 0), (545025, 0), (24832, 0), (872677888, 0), (8449, 0), (545026, 0), (1078739458, 0), (839647744, 0)]
  | 6, 22 => [(2, 0), (545025, 0), (41218, 0), (3, 0), (3, 0), (335553024, 0), (25207298, 0), (5, 0), (4, 0), (3, 0), (76300801, 0), (6, 0), (5, 0), (5, 0), (57601, 0), (8, 0), (5, 0), (272892416, 0), (872677888, 0), (41217, 0), (8446466, 0), (41217, 0), (42000898, 0), (75764226, 0), (1078755841, 0), (819457, 0), (339780098, 0), (545025, 0), (57600, 0), (8450, 0), (7, 0), (528641, 0), (24833, 0), (41217, 0), (57602, 0), (524544, 0), (4, 0), (262400, 0), (545026, 0), (540928, 0), (5, 0), (803072, 0), (4, 0), (2, 0), (545025, 0), (24834, 0), (6, 0), (1095533058, 0), (839401984, 0), (545026, 0), (8448, 0), (25207296, 0), (24832, 0), (1, 0), (819463, 0), (6, 0), (786688, 0), (4, 0), (41218, 0), (2, 0), (803073, 0), (3, 0), (819458, 0), (608977409, 0)]
  | 6, 23 => [(266497, 0), (6, 0), (41217, 0), (24832, 0), (3, 0), (540929, 0), (803072, 0), (803072, 0), (558371330, 0), (819456, 0), (608977409, 0), (872956417, 0), (2, 0), (57601, 0), (528641, 0), (528641, 0), (819461, 0), (819458, 0), (76284416, 0), (24833, 0), (6, 0), (335553024, 0), (8450, 0), (0, 0), (528642, 0), (7, 0), (6, 0), (3, 0), (8448, 0), (5, 0), (8, 0), (608977409, 0), (3, 0), (819456, 0), (7, 0), (545026, 0), (41216, 0), (41218, 0), (3, 0), (4, 0), (335585793, 0), (545026, 0), (24832, 0), (3, 0), (608977409, 0), (335585794, 0), (41218, 0), (6, 0), (872440322, 0), (24832, 0), (803074, 0), (5, 0), (5, 0), (807169, 0), (266496, 0), (266498, 0), (6, 0), (872440321, 0), (24834, 0), (5, 0), (819458, 0), (6, 0), (57600, 0), (262400, 0)]
  | 6, 24 => [(24834, 0), (3, 0), (872956417, 0), (803073, 0), (1078477312, 0), (41217, 0), (819456, 0), (786688, 0), (528641, 0), (266496, 0), (3, 0), (24833, 0), (7, 0), (4, 0), (7, 0), (1078755842, 0), (1, 0), (3, 0), (839385600, 0), (786688, 0), (540928, 0), (2, 0), (57600, 0), (1095533057, 0), (819457, 0), (262400, 0), (5, 0), (5, 0), (7, 0), (6, 0), (524544, 0), (5, 0), (266496, 0), (76317185, 0), (41218, 0), (41217, 0), (76022272, 0), (8413697, 0), (71328258, 0), (819456, 0), (839385600, 0), (1078739457, 0), (6, 0), (8449, 0), (57601, 0), (540929, 0), (5, 0), (2, 0), (540929, 0), (24834, 0), (266498, 0), (4, 0), (7, 0), (5, 0), (0, 0), (76026370, 0), (540928, 0), (608977409, 0), (4, 0), (266497, 0), (872456705, 0), (8448, 0), (57600, 0), (24833, 0)]
  | 6, 25 => [(872456706, 0), (6, 0), (41218, 0), (0, 0), (0, 0), (819458, 0), (6, 0), (57601, 0), (4, 0), (608440833, 0), (24833, 0), (24832, 0), (24833, 0), (6, 0), (266498, 0), (807169, 0), (8448, 0), (5, 0), (6, 0), (24833, 0), (7, 0), (339780098, 0), (6, 0), (604246530, 0), (0, 0), (3, 0), (528641, 0), (872681984, 0), (76026369, 0), (5, 0), (24834, 0), (872956418, 0), (41218, 0), (790786, 0), (2, 0), (57600, 0), (1, 0), (6, 0), (76317184, 0), (8450, 0), (6, 0), (5, 0), (872681985, 0), (5, 0), (8413697, 0), (604246529, 0), (790786, 0), (7, 0), (266496, 0), (6, 0), (5, 0), (540929, 0), (6, 0), (803072, 0), (3, 0), (5, 0), (339780097, 0), (819457, 0), (803074, 0), (5, 0), (819458, 0), (7, 0), (528642, 0), (57602, 0)]
  | 6, 26 => [(872677888, 0), (41218, 0), (5, 0), (5, 0), (57602, 0), (266497, 0), (41218, 0), (41217, 0), (8, 0), (266498, 0), (8, 0), (76284416, 0), (5, 0), (540928, 0), (545026, 0), (5, 0), (545025, 0), (5, 0), (24833, 0), (266496, 0), (6, 0), (803072, 0), (25207297, 0), (4, 0), (24832, 0), (25223682, 0), (8448, 0), (340263424, 0), (6, 0), (6, 0), (6, 0), (2, 0), (5, 0), (76317186, 0), (8, 0), (0, 0), (1095533057, 0), (786688, 0), (41218, 0), (266497, 0), (24834, 0), (819457, 0), (545026, 0), (57602, 0), (819458, 0), (0, 0), (76300800, 0), (24833, 0), (524544, 0), (2, 0), (0, 0), (340263424, 0), (6, 0), (1095533057, 0), (545025, 0), (4, 0), (6, 0), (4, 0), (545026, 0), (8448, 0), (6, 0), (545025, 0), (786688, 0), (558383617, 0)]
  | 6, 27 => [(3, 0), (6, 0), (1078755840, 0), (3, 0), (604246528, 0), (5, 0), (8448, 0), (545026, 0), (786688, 0), (24832, 0), (42000896, 0), (8, 0), (0, 0), (3, 0), (41218, 0), (8448, 0), (790785, 0), (540929, 0), (545025, 0), (2, 0), (545026, 0), (0, 0), (786688, 0), (41218, 0), (604246528, 0), (8430082, 0), (8448, 0), (6, 0), (266496, 0), (42000896, 0), (262400, 0), (8413696, 0), (528642, 0), (6, 0), (4, 0), (340525568, 0), (3, 0), (839664128, 0), (786688, 0), (558109185, 0), (41216, 0), (24832, 0), (0, 0), (807170, 0), (545025, 0), (803072, 0), (262400, 0), (41217, 0), (266498, 0), (1, 0), (819457, 0), (41218, 0), (540928, 0), (335585794, 0), (558383618, 0), (6, 0), (266496, 0), (8448, 0), (5, 0), (823553, 0), (819456, 0), (528642, 0), (540928, 0), (340525568, 0)]
  | 6, 28 => [(24833, 0), (6, 0), (823553, 0), (24832, 0), (4, 0), (24834, 0), (545025, 0), (41217, 0), (872423936, 0), (803072, 0), (266496, 0), (3, 0), (823554, 0), (8448, 0), (262400, 0), (266496, 0), (5, 0), (819461, 0), (545025, 0), (24833, 0), (57602, 0), (5, 0), (24833, 0), (24832, 0), (5, 0), (819461, 0), (786688, 0), (6, 0), (1, 0), (540928, 0), (6, 0), (24832, 0), (76038657, 0), (25223680, 0), (6, 0), (604246530, 0), (608977410, 0), (0, 0), (1078755841, 0), (540930, 0), (5, 0), (608977410, 0), (0, 0), (0, 0), (57602, 0), (71328256, 0), (803072, 0), (540928, 0), (0, 0), (1, 0), (819458, 0), (807169, 0), (608977409, 0), (76300801, 0), (24833, 0), (0, 0), (57601, 0), (540930, 0), (8, 0), (8448, 0), (41218, 0), (524544, 0), (786688, 0), (41218, 0)]
  | 6, 29 => [(24833, 0), (2, 0), (266496, 0), (3, 0), (540928, 0), (7, 0), (24834, 0), (803073, 0), (4, 0), (872681986, 0), (339780098, 0), (7, 0), (41218, 0), (8448, 0), (6, 0), (71344642, 0), (339747328, 0), (6, 0), (528641, 0), (803073, 0), (524544, 0), (545025, 0), (1, 0), (57602, 0), (4, 0), (872681984, 0), (7, 0), (819456, 0), (41218, 0), (872956416, 0), (2, 0), (1091047937, 0), (819458, 0), (6, 0), (823553, 0), (786688, 0), (24834, 0), (76038658, 0), (5, 0), (7, 0), (41218, 0), (5, 0), (524544, 0), (262400, 0), (528641, 0), (4, 0), (8448, 0), (1078755842, 0), (24834, 0), (41218, 0), (1, 0), (41217, 0), (872681985, 0), (5, 0), (4, 0), (803072, 0), (540928, 0), (528641, 0), (266496, 0), (41217, 0), (819458, 0), (1, 0), (41217, 0), (5, 0)]
  | 6, 30 => [(604246530, 0), (819456, 0), (540929, 0), (41218, 0), (3, 0), (3, 0), (57601, 0), (8448, 0), (24832, 0), (4, 0), (786688, 0), (266496, 0), (6, 0), (6, 0), (0, 0), (5, 0), (8413697, 0), (8448, 0), (819462, 0), (6, 0), (3, 0), (540929, 0), (528642, 0), (262400, 0), (807169, 0), (24834, 0), (6, 0), (545026, 0), (3, 0), (4, 0), (6, 0), (0, 0), (3, 0), (558383617, 0), (41218, 0), (262400, 0), (8448, 0), (41217, 0), (7, 0), (5, 0), (41217, 0), (1, 0), (528642, 0), (41218, 0), (7, 0), (266497, 0), (75764224, 0), (8, 0), (0, 0), (3, 0), (57601, 0), (4, 0), (6, 0), (1095533058, 0), (4, 0), (41217, 0), (24834, 0), (558383617, 0), (5, 0), (5, 0), (266496, 0), (25207298, 0), (24834, 0), (7, 0)]
  | 6, 31 => [(524544, 0), (6, 0), (4, 0), (8446464, 0), (5, 0), (340263424, 0), (6, 0), (57600, 0), (545025, 0), (24833, 0), (3, 0), (819457, 0), (8448, 0), (266496, 0), (0, 0), (2, 0), (8448, 0), (872944129, 0), (24834, 0), (872960513, 0), (558383617, 0), (8430082, 0), (558383618, 0), (545026, 0), (3, 0), (803072, 0), (3, 0), (528641, 0), (262400, 0), (540928, 0), (803072, 0), (8448, 0), (266497, 0), (41218, 0), (8446465, 0), (3, 0), (7, 0), (266497, 0), (8, 0), (24833, 0), (545026, 0), (803072, 0), (24833, 0), (76284416, 0), (41218, 0), (41218, 0), (604246528, 0), (5, 0), (5, 0), (8448, 0), (545026, 0), (5, 0), (8448, 0), (7, 0), (24833, 0), (1078739456, 0), (6, 0), (528642, 0), (8448, 0), (24833, 0), (25207296, 0), (8448, 0), (803072, 0), (6, 0)]
  | 6, 32 => [(3, 0), (266496, 0), (5, 0), (3, 0), (545026, 0), (76317185, 0), (545026, 0), (528641, 0), (540928, 0), (5, 0), (819457, 0), (558383618, 0), (57601, 0), (24834, 0), (3, 0), (1078739456, 0), (803072, 0), (76022272, 0), (8448, 0), (262400, 0), (340525568, 0), (1078739457, 0), (8449, 0), (4, 0), (540928, 0), (5, 0), (266496, 0), (3, 0), (24832, 0), (803072, 0), (7, 0), (6, 0), (57601, 0), (545025, 0), (3, 0), (5, 0), (3, 0), (8448, 0), (57600, 0), (786688, 0), (5, 0), (528642, 0), (266496, 0), (545026, 0), (8448, 0), (1, 0), (823554, 0), (3, 0), (266496, 0), (2, 0), (24833, 0), (528641, 0), (5, 0), (1, 0), (540928, 0), (3, 0), (839401984, 0), (266496, 0), (1078477314, 0), (1, 0), (5, 0), (41217, 0), (540928, 0), (819457, 0)]
  | 6, 33 => [(41218, 0), (807169, 0), (8, 0), (4, 0), (57601, 0), (604004864, 0), (24832, 0), (540928, 0), (1095533057, 0), (1095533056, 0), (545025, 0), (339747328, 0), (540930, 0), (24833, 0), (24832, 0), (266496, 0), (604004866, 0), (528642, 0), (6, 0), (819456, 0), (2, 0), (24833, 0), (76026369, 0), (545026, 0), (540928, 0), (3, 0), (1095533056, 0), (5, 0), (6, 0), (6, 0), (7, 0), (4, 0), (0, 0), (6, 0), (872423936, 0), (807169, 0), (1078477313, 0), (41218, 0), (3, 0), (6, 0), (24834, 0), (41218, 0), (266496, 0), (545025, 0), (524544, 0), (0, 0), (823554, 0), (872681985, 0), (266498, 0), (42000897, 0), (1095533058, 0), (803072, 0), (24834, 0), (3, 0), (803073, 0), (24832, 0), (1078755840, 0), (3, 0), (339780097, 0), (24832, 0), (0, 0), (2, 0), (1, 0), (3, 0)]
  | 6, 34 => [(8450, 0), (8448, 0), (872681984, 0), (790785, 0), (3, 0), (41216, 0), (5, 0), (8448, 0), (6, 0), (3, 0), (6, 0), (24834, 0), (823553, 0), (823553, 0), (1078739458, 0), (6, 0), (819456, 0), (5, 0), (6, 0), (24834, 0), (524544, 0), (0, 0), (0, 0), (0, 0), (76300802, 0), (819456, 0), (872940032, 0), (8, 0), (2, 0), (0, 0), (266497, 0), (0, 0), (5, 0), (545025, 0), (262400, 0), (558383617, 0), (803072, 0), (819456, 0), (545026, 0), (608199170, 0), (24833, 0), (786688, 0), (545026, 0), (25223682, 0), (604004864, 0), (872940032, 0), (540928, 0), (8448, 0), (0, 0), (262400, 0), (5, 0), (3, 0), (1, 0), (7, 0), (2, 0), (528642, 0), (819457, 0), (8448, 0), (7, 0), (0, 0), (262400, 0), (76300800, 0), (839401984, 0), (24832, 0)]
  | 6, 35 => [(3, 0), (262400, 0), (5, 0), (3, 0), (540928, 0), (41217, 0), (8448, 0), (7, 0), (7, 0), (819456, 0), (41217, 0), (3, 0), (262400, 0), (819458, 0), (24833, 0), (57602, 0), (41217, 0), (4, 0), (1078755842, 0), (0, 0), (266496, 0), (3, 0), (803073, 0), (558383617, 0), (266498, 0), (8446466, 0), (872440320, 0), (608199169, 0), (1078739456, 0), (604242432, 0), (41217, 0), (41218, 0), (57602, 0), (57601, 0), (8448, 0), (1, 0), (41218, 0), (266497, 0), (266496, 0), (803073, 0), (8450, 0), (0, 0), (6, 0), (1, 0), (24832, 0), (24834, 0), (803073, 0), (2, 0), (8, 0), (545026, 0), (4, 0), (41217, 0), (4, 0), (5, 0), (5, 0), (2, 0), (3, 0), (7, 0), (4, 0), (872440322, 0), (2, 0), (8448, 0), (266496, 0), (8413698, 0)]
  | 6, 36 => [(1091047937, 0), (528642, 0), (24832, 0), (41216, 0), (3, 0), (266496, 0), (5, 0), (5, 0), (8448, 0), (76042754, 0), (8449, 0), (266499, 0), (819457, 0), (335585793, 0), (1, 0), (803072, 0), (266496, 0), (8450, 0), (8446465, 0), (528641, 0), (41218, 0), (4, 0), (266496, 0), (872944129, 0), (335585793, 0), (819457, 0), (3, 0), (7, 0), (545026, 0), (4, 0), (5, 0), (76317186, 0), (540930, 0), (24833, 0), (262400, 0), (41218, 0), (803072, 0), (1078739456, 0), (4, 0), (4, 0), (4, 0), (71344641, 0), (266498, 0), (266498, 0), (24833, 0), (3, 0), (1, 0), (41218, 0), (5, 0), (807170, 0), (57600, 0), (1078755841, 0), (819456, 0), (803072, 0), (76042753, 0), (41217, 0), (819461, 0), (603988480, 0), (266498, 0), (5, 0), (262400, 0), (266497, 0), (545026, 0), (819463, 0)]
  | 6, 37 => [(76300801, 0), (872681986, 0), (57601, 0), (540928, 0), (5, 0), (266496, 0), (3, 0), (5, 0), (3, 0), (8, 0), (2, 0), (603988480, 0), (8449, 0), (5, 0), (7, 0), (540928, 0), (42000898, 0), (75764226, 0), (266498, 0), (540929, 0), (819461, 0), (41218, 0), (340525568, 0), (1095533057, 0), (266497, 0), (558371329, 0), (4, 0), (5, 0), (1078477314, 0), (262400, 0), (266496, 0), (3, 0), (524544, 0), (262400, 0), (3, 0), (540928, 0), (8, 0), (266497, 0), (4, 0), (872456705, 0), (872944129, 0), (6, 0), (24833, 0), (1095533056, 0), (2, 0), (41216, 0), (4, 0), (266496, 0), (4, 0), (5, 0), (819456, 0), (4, 0), (1078755840, 0), (524544, 0), (262400, 0), (872456705, 0), (24834, 0), (41217, 0), (3, 0), (272892416, 0), (2, 0), (8446465, 0), (2, 0), (604246528, 0)]
  | 6, 38 => [(819458, 0), (24832, 0), (3, 0), (8, 0), (6, 0), (524544, 0), (75764225, 0), (41218, 0), (76026370, 0), (272892416, 0), (24833, 0), (24833, 0), (872956418, 0), (839385600, 0), (6, 0), (266498, 0), (819458, 0), (25207296, 0), (339747328, 0), (41217, 0), (819462, 0), (24834, 0), (6, 0), (8450, 0), (8448, 0), (24834, 0), (41218, 0), (528641, 0), (4, 0), (262400, 0), (528642, 0), (7, 0), (6, 0), (0, 0), (3, 0), (266498, 0), (8449, 0), (3, 0), (528641, 0), (5, 0), (24834, 0), (4, 0), (3, 0), (0, 0), (540929, 0), (266496, 0), (524544, 0), (608440834, 0), (5, 0), (4, 0), (339780098, 0), (608199170, 0), (8, 0), (262400, 0), (7, 0), (545025, 0), (803074, 0), (57600, 0), (262400, 0), (5, 0), (5, 0), (41217, 0), (786688, 0), (790786, 0)]
  | 6, 39 => [(24834, 0), (545025, 0), (8448, 0), (8450, 0), (24833, 0), (872940032, 0), (6, 0), (6, 0), (786688, 0), (8449, 0), (24834, 0), (819457, 0), (803072, 0), (4, 0), (41218, 0), (819457, 0), (5, 0), (262400, 0), (786688, 0), (262400, 0), (7, 0), (4, 0), (786688, 0), (24832, 0), (819456, 0), (545025, 0), (540928, 0), (57600, 0), (262400, 0), (24833, 0), (24832, 0), (872960513, 0), (57600, 0), (4, 0), (57601, 0), (71328258, 0), (25207297, 0), (3, 0), (819458, 0), (0, 0), (819457, 0), (545025, 0), (24833, 0), (41217, 0), (1091047938, 0), (7, 0), (5, 0), (25207297, 0), (872440321, 0), (819456, 0), (75764224, 0), (57602, 0), (5, 0), (75760128, 0), (786688, 0), (4, 0), (5, 0), (4, 0), (3, 0), (803072, 0), (262400, 0), (540928, 0), (0, 0), (41216, 0)]
  | 6, 40 => [(3, 0), (5, 0), (262400, 0), (2, 0), (24832, 0), (24834, 0), (524544, 0), (872456706, 0), (823553, 0), (266497, 0), (5, 0), (76042754, 0), (71328257, 0), (3, 0), (76038656, 0), (540930, 0), (545025, 0), (8, 0), (1, 0), (3, 0), (524544, 0), (524544, 0), (6, 0), (7, 0), (3, 0), (24832, 0), (5, 0), (540928, 0), (803072, 0), (790785, 0), (4, 0), (76038656, 0), (819456, 0), (545025, 0), (7, 0), (266496, 0), (24833, 0), (8, 0), (266497, 0), (5, 0), (266496, 0), (57601, 0), (0, 0), (3, 0), (872956418, 0), (24833, 0), (41217, 0), (41216, 0), (266496, 0), (528642, 0), (25207296, 0), (8448, 0), (7, 0), (5, 0), (1, 0), (41217, 0), (57601, 0), (872940032, 0), (5, 0), (4, 0), (807169, 0), (545026, 0), (819457, 0), (819458, 0)]
  | 6, 41 => [(5, 0), (5, 0), (540928, 0), (41218, 0), (266498, 0), (819457, 0), (6, 0), (839647744, 0), (803072, 0), (25207297, 0), (3, 0), (5, 0), (803072, 0), (24832, 0), (6, 0), (41217, 0), (8448, 0), (5, 0), (545026, 0), (7, 0), (41217, 0), (42000898, 0), (8448, 0), (266496, 0), (24834, 0), (7, 0), (2, 0), (24833, 0), (1, 0), (528641, 0), (67133952, 0), (41217, 0), (528642, 0), (8446464, 0), (5, 0), (41218, 0), (272892416, 0), (603988480, 0), (3, 0), (540929, 0), (1, 0), (3, 0), (608977410, 0), (819461, 0), (8448, 0), (803074, 0), (819456, 0), (604246528, 0), (24832, 0), (24834, 0), (272892416, 0), (67133952, 0), (839401984, 0), (1078477313, 0), (24834, 0), (3, 0), (3, 0), (819456, 0), (266497, 0), (57602, 0), (24832, 0), (24833, 0), (57602, 0), (823553, 0)]
  | 6, 42 => [(6, 0), (540928, 0), (24832, 0), (41217, 0), (540928, 0), (819456, 0), (786688, 0), (24832, 0), (6, 0), (540930, 0), (872960514, 0), (272892416, 0), (24834, 0), (5, 0), (819462, 0), (41218, 0), (819458, 0), (272892416, 0), (0, 0), (1091047937, 0), (540928, 0), (262400, 0), (266496, 0), (6, 0), (8449, 0), (41218, 0), (272892416, 0), (24833, 0), (0, 0), (5, 0), (8448, 0), (872423936, 0), (528641, 0), (3, 0), (528641, 0), (41216, 0), (262400, 0), (24834, 0), (524544, 0), (335585793, 0), (4, 0), (41218, 0), (545026, 0), (2, 0), (24833, 0), (5, 0), (524544, 0), (872440320, 0), (262400, 0), (262400, 0), (5, 0), (6, 0), (262400, 0), (8, 0), (6, 0), (24834, 0), (8448, 0), (0, 0), (24832, 0), (7, 0), (540928, 0), (57600, 0), (1, 0), (24834, 0)]
  | 6, 43 => [(807170, 0), (524544, 0), (872440320, 0), (524544, 0), (558383618, 0), (3, 0), (786688, 0), (0, 0), (4, 0), (5, 0), (266499, 0), (335553024, 0), (1078755841, 0), (41217, 0), (1, 0), (5, 0), (8449, 0), (24834, 0), (872681984, 0), (57600, 0), (608199169, 0), (528642, 0), (6, 0), (8448, 0), (24833, 0), (604004864, 0), (803072, 0), (604246529, 0), (3, 0), (1, 0), (6, 0), (558371329, 0), (24833, 0), (76317185, 0), (540929, 0), (24832, 0), (3, 0), (872944130, 0), (545026, 0), (819456, 0), (5, 0), (3, 0), (3, 0), (807169, 0), (819461, 0), (57601, 0), (1, 0), (24833, 0), (558383617, 0), (819456, 0), (3, 0), (3, 0), (872944129, 0), (24832, 0), (3, 0), (1078477312, 0), (6, 0), (823553, 0), (5, 0), (6, 0), (75764226, 0), (524544, 0), (604246530, 0), (5, 0)]
  | 6, 44 => [(57602, 0), (266497, 0), (872456705, 0), (545026, 0), (57601, 0), (41217, 0), (41217, 0), (872456706, 0), (4, 0), (6, 0), (803074, 0), (1, 0), (8413698, 0), (528642, 0), (57602, 0), (604242432, 0), (1078739456, 0), (5, 0), (0, 0), (528641, 0), (524544, 0), (76022272, 0), (558109186, 0), (7, 0), (545026, 0), (8, 0), (2, 0), (3, 0), (819462, 0), (803073, 0), (5, 0), (3, 0), (8413696, 0), (24834, 0), (6, 0), (0, 0), (819456, 0), (71344642, 0), (41216, 0), (6, 0), (545025, 0), (604246529, 0), (8430080, 0), (872956418, 0), (2, 0), (76038656, 0), (6, 0), (2, 0), (71328258, 0), (524544, 0), (4, 0), (3, 0), (558109185, 0), (76042753, 0), (8413696, 0), (3, 0), (7, 0), (24833, 0), (3, 0), (5, 0), (3, 0), (266500, 0), (803074, 0), (0, 0)]
  | 6, 45 => [(1, 0), (76038658, 0), (24833, 0), (76317185, 0), (819461, 0), (558383618, 0), (4, 0), (262400, 0), (5, 0), (807169, 0), (1078739457, 0), (1078739457, 0), (528641, 0), (545025, 0), (823553, 0), (76317185, 0), (819457, 0), (5, 0), (5, 0), (0, 0), (528641, 0), (4, 0), (71344641, 0), (786688, 0), (524544, 0), (4, 0), (3, 0), (803074, 0), (803072, 0), (7, 0), (807169, 0), (545025, 0), (819457, 0), (7, 0), (1078739458, 0), (24833, 0), (272892416, 0), (24833, 0), (6, 0), (41218, 0), (5, 0), (76038657, 0), (25207297, 0), (24832, 0), (819457, 0), (8448, 0), (8449, 0), (807170, 0), (0, 0), (24834, 0), (4, 0), (819457, 0), (67133952, 0), (545025, 0), (41217, 0), (823553, 0), (1, 0), (1078477312, 0), (6, 0), (5, 0), (75764225, 0), (41217, 0), (528642, 0), (819457, 0)]
  | 6, 46 => [(266497, 0), (786688, 0), (0, 0), (6, 0), (819456, 0), (25207297, 0), (545025, 0), (803073, 0), (1078477314, 0), (1, 0), (6, 0), (24833, 0), (76026369, 0), (5, 0), (75764225, 0), (57601, 0), (272892416, 0), (57601, 0), (24834, 0), (872677888, 0), (262400, 0), (4, 0), (24832, 0), (803073, 0), (1078755840, 0), (25223681, 0), (272892416, 0), (545025, 0), (545025, 0), (8448, 0), (8430082, 0), (558383618, 0), (4, 0), (872681985, 0), (8448, 0), (545026, 0), (41217, 0), (266496, 0), (4, 0), (819456, 0), (42000897, 0), (266496, 0), (57601, 0), (786688, 0), (540929, 0), (339780097, 0), (540929, 0), (545025, 0), (57601, 0), (42000897, 0), (3, 0), (5, 0), (262400, 0), (807170, 0), (6, 0), (786688, 0), (558383618, 0), (41217, 0), (5, 0), (339780097, 0), (7, 0), (540928, 0), (266497, 0), (5, 0)]
  | 6, 47 => [(24832, 0), (1078739457, 0), (524544, 0), (819456, 0), (872440320, 0), (1095533056, 0), (5, 0), (524544, 0), (24832, 0), (6, 0), (8430081, 0), (558383617, 0), (545026, 0), (558383618, 0), (6, 0), (262400, 0), (528641, 0), (24833, 0), (0, 0), (1078477313, 0), (41217, 0), (1078755842, 0), (41216, 0), (872440321, 0), (819456, 0), (1, 0), (1078739458, 0), (786688, 0), (3, 0), (545025, 0), (4, 0), (4, 0), (6, 0), (819457, 0), (8446464, 0), (558109186, 0), (5, 0), (5, 0), (24833, 0), (786688, 0), (24832, 0), (540928, 0), (24833, 0), (3, 0), (604242432, 0), (819457, 0), (262400, 0), (823554, 0), (6, 0), (524544, 0), (608199170, 0), (5, 0), (5, 0), (2, 0), (558383617, 0), (24832, 0), (24833, 0), (24834, 0), (1, 0), (71328257, 0), (4, 0), (24834, 0), (41218, 0), (4, 0)]
  | 6, 48 => [(819456, 0), (3, 0), (8, 0), (4, 0), (57602, 0), (604004866, 0), (75760128, 0), (266496, 0), (3, 0), (528641, 0), (262400, 0), (24832, 0), (558383618, 0), (545026, 0), (839385600, 0), (8448, 0), (41217, 0), (0, 0), (807170, 0), (41216, 0), (57601, 0), (5, 0), (24834, 0), (8449, 0), (0, 0), (41217, 0), (76317184, 0), (1, 0), (41218, 0), (24832, 0), (4, 0), (24833, 0), (76038658, 0), (803072, 0), (0, 0), (1078755842, 0), (8450, 0), (1, 0), (8413696, 0), (5, 0), (524544, 0), (24834, 0), (1095533058, 0), (3, 0), (3, 0), (4, 0), (604004865, 0), (545026, 0), (76317184, 0), (803074, 0), (2, 0), (6, 0), (3, 0), (340525568, 0), (786688, 0), (540928, 0), (558383618, 0), (41218, 0), (266498, 0), (540929, 0), (76042754, 0), (3, 0), (5, 0), (266498, 0)]
  | 6, 49 => [(24833, 0), (1078739458, 0), (3, 0), (803072, 0), (1091047938, 0), (76300802, 0), (6, 0), (1, 0), (41217, 0), (41217, 0), (3, 0), (1078755841, 0), (41218, 0), (8, 0), (803072, 0), (76300801, 0), (786688, 0), (540929, 0), (545025, 0), (545026, 0), (0, 0), (25223682, 0), (8, 0), (3, 0), (5, 0), (24834, 0), (76300801, 0), (823554, 0), (57601, 0), (266497, 0), (786688, 0), (57601, 0), (57601, 0), (6, 0), (5, 0), (76300800, 0), (272892416, 0), (266496, 0), (803079, 0), (262400, 0), (819458, 0), (266497, 0), (41217, 0), (24833, 0), (786688, 0), (24833, 0), (3, 0), (4, 0), (1078477314, 0), (819456, 0), (803073, 0), (76300800, 0), (872677888, 0), (1, 0), (545025, 0), (266496, 0), (819456, 0), (1, 0), (528641, 0), (803073, 0), (8448, 0), (545026, 0), (42000898, 0), (75764226, 0)]
  | 6, 50 => [(803072, 0), (24833, 0), (3, 0), (42000896, 0), (786688, 0), (3, 0), (558383618, 0), (41217, 0), (0, 0), (1, 0), (5, 0), (1, 0), (5, 0), (41216, 0), (4, 0), (524544, 0), (76317184, 0), (8430080, 0), (7, 0), (7, 0), (57601, 0), (41218, 0), (6, 0), (558109185, 0), (272892416, 0), (24834, 0), (540929, 0), (6, 0), (41218, 0), (41218, 0), (8448, 0), (839664128, 0), (558371330, 0), (7, 0), (8450, 0), (24832, 0), (8450, 0), (819458, 0), (7, 0), (25207298, 0), (8448, 0), (8, 0), (528642, 0), (8448, 0), (5, 0), (545025, 0), (528641, 0), (839664128, 0), (545025, 0), (4, 0), (803074, 0), (2, 0), (76317185, 0), (790785, 0), (2, 0), (558383618, 0), (786688, 0), (41217, 0), (41216, 0), (340263424, 0), (24832, 0), (41216, 0), (819458, 0), (1078739457, 0)]
  | 6, 51 => [(41218, 0), (42000897, 0), (8, 0), (5, 0), (786688, 0), (8, 0), (0, 0), (3, 0), (3, 0), (540930, 0), (807169, 0), (0, 0), (8, 0), (6, 0), (872440322, 0), (24832, 0), (2, 0), (41218, 0), (41217, 0), (2, 0), (24832, 0), (540928, 0), (807169, 0), (75764224, 0), (3, 0), (786688, 0), (558383617, 0), (8449, 0), (6, 0), (803072, 0), (1, 0), (24834, 0), (25223680, 0), (8448, 0), (1, 0), (3, 0), (335553024, 0), (604246528, 0), (3, 0), (1, 0), (8448, 0), (5, 0), (1078755842, 0), (71328256, 0), (6, 0), (786688, 0), (803074, 0), (41217, 0), (819457, 0), (24832, 0), (819457, 0), (24833, 0), (786688, 0), (4, 0), (24834, 0), (41217, 0), (872960513, 0), (25223680, 0), (57601, 0), (803072, 0), (803073, 0), (872956417, 0), (4, 0), (71328256, 0)]
  | 6, 52 => [(819458, 0), (24832, 0), (872960513, 0), (57602, 0), (604004866, 0), (266498, 0), (41217, 0), (819458, 0), (24832, 0), (340525568, 0), (262400, 0), (76026369, 0), (1078477312, 0), (604246529, 0), (4, 0), (71328258, 0), (1, 0), (6, 0), (540928, 0), (872956416, 0), (1, 0), (41217, 0), (24832, 0), (7, 0), (3, 0), (262400, 0), (786688, 0), (266498, 0), (57601, 0), (872681985, 0), (57601, 0), (3, 0), (524544, 0), (6, 0), (545025, 0), (819457, 0), (266497, 0), (76022272, 0), (6, 0), (2, 0), (42000897, 0), (1095533058, 0), (41218, 0), (872956416, 0), (545025, 0), (8, 0), (803072, 0), (3, 0), (339780097, 0), (5, 0), (5, 0), (807169, 0), (5, 0), (872456706, 0), (8450, 0), (6, 0), (71344641, 0), (8, 0), (1, 0), (803072, 0), (6, 0), (2, 0), (8430080, 0), (5, 0)]
  | 6, 53 => [(76317184, 0), (5, 0), (819456, 0), (7, 0), (2, 0), (524544, 0), (8448, 0), (540928, 0), (41217, 0), (76300802, 0), (24834, 0), (42000897, 0), (540928, 0), (545025, 0), (8449, 0), (41217, 0), (2, 0), (266500, 0), (5, 0), (5, 0), (76038657, 0), (823553, 0), (6, 0), (528642, 0), (608440834, 0), (266496, 0), (1, 0), (57602, 0), (540930, 0), (25223682, 0), (803074, 0), (41218, 0), (3, 0), (6, 0), (8, 0), (71328257, 0), (872956418, 0), (528641, 0), (57600, 0), (819457, 0), (4, 0), (4, 0), (790786, 0), (24832, 0), (8448, 0), (872956416, 0), (57600, 0), (545026, 0), (786688, 0), (803079, 0), (872681986, 0), (558371329, 0), (76026370, 0), (8448, 0), (1, 0), (41217, 0), (528642, 0), (786688, 0), (540929, 0), (5, 0), (540930, 0), (41218, 0), (6, 0), (839664128, 0)]
  | 6, 54 => [(545025, 0), (786688, 0), (608440833, 0), (41216, 0), (24834, 0), (540929, 0), (803072, 0), (1078477313, 0), (24832, 0), (7, 0), (266497, 0), (41218, 0), (266498, 0), (7, 0), (76300800, 0), (2, 0), (807169, 0), (262400, 0), (6, 0), (5, 0), (41218, 0), (803072, 0), (4, 0), (266497, 0), (819458, 0), (6, 0), (786688, 0), (41217, 0), (266498, 0), (545025, 0), (5, 0), (266497, 0), (5, 0), (76317186, 0), (76284416, 0), (41216, 0), (608199169, 0), (545025, 0), (524544, 0), (803072, 0), (24833, 0), (872677888, 0), (57601, 0), (6, 0), (6, 0), (1078477313, 0), (4, 0), (0, 0), (76284416, 0), (24832, 0), (4, 0), (2, 0), (8430081, 0), (6, 0), (558383617, 0), (57602, 0), (3, 0), (41216, 0), (25207298, 0), (5, 0), (5, 0), (41218, 0), (262400, 0), (57601, 0)]
  | 6, 55 => [(6, 0), (8448, 0), (5, 0), (5, 0), (839664128, 0), (608977410, 0), (8448, 0)]
  | 7, 0 => [(2, 0), (1, 0), (0, 0), (8448, 0), (540929, 0), (41217, 0), (1, 0), (540930, 0), (24834, 0), (266496, 0), (803073, 0), (803073, 0), (1, 0), (41217, 0), (0, 0), (5, 0), (3, 0), (24833, 0), (0, 0), (1, 0), (0, 0), (524544, 0), (0, 0), (1, 0), (803073, 0), (1, 0), (3, 0), (266497, 0), (0, 0), (1, 0), (0, 0), (528641, 0), (819456, 0), (0, 0), (8448, 0), (6, 0), (2, 0), (24834, 0), (6, 0), (0, 0), (41218, 0), (266496, 0), (819458, 0), (24834, 0), (8449, 0), (41218, 0), (2, 0), (57600, 0), (5, 0), (24833, 0), (0, 0), (786688, 0), (545026, 0), (0, 0), (786688, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (545025, 0), (5, 0), (803073, 0), (1, 0)]
  | 7, 1 => [(803074, 0), (2, 0), (6, 0), (1, 0), (545026, 0), (6, 0), (1, 0), (2, 0), (6, 0), (8448, 0), (0, 0), (2, 0), (24834, 0), (0, 0), (57602, 0), (0, 0), (24833, 0), (266496, 0), (0, 0), (545026, 0), (0, 0), (528641, 0), (786688, 0), (2, 0), (0, 0), (8448, 0), (262400, 0), (0, 0), (262400, 0), (524544, 0), (803074, 0), (2, 0), (41217, 0), (1, 0), (41217, 0), (1, 0), (1, 0), (0, 0), (266498, 0), (24833, 0), (5, 0), (524544, 0), (41217, 0), (1, 0), (24834, 0), (266497, 0), (41217, 0), (819456, 0), (545025, 0), (2, 0), (8448, 0), (786688, 0), (0, 0), (540930, 0), (57600, 0), (1, 0), (528641, 0), (540929, 0), (266498, 0), (2, 0), (1, 0), (803072, 0), (2, 0), (1, 0)]
  | 7, 2 => [(2, 0), (1, 0), (7, 0), (1, 0), (24834, 0), (24832, 0), (540928, 0), (8450, 0), (24832, 0), (540928, 0), (24832, 0), (41216, 0), (545026, 0), (262400, 0), (24832, 0), (1, 0), (41217, 0), (1, 0), (3, 0), (2, 0), (540930, 0), (41217, 0), (1, 0), (1, 0), (41217, 0), (0, 0), (1, 0), (2, 0), (41217, 0), (803074, 0), (2, 0), (4, 0), (57601, 0), (0, 0), (0, 0), (5, 0), (4, 0), (1, 0), (24833, 0), (24833, 0), (1, 0), (2, 0), (2, 0), (24832, 0), (0, 0), (6, 0), (540928, 0), (0, 0), (3, 0), (819457, 0), (819456, 0), (2, 0), (24832, 0), (528642, 0), (2, 0), (24833, 0), (1, 0), (57602, 0), (2, 0), (540929, 0), (0, 0), (41216, 0), (2, 0), (5, 0)]
  | 7, 3 => [(803072, 0), (24833, 0), (4, 0), (2, 0), (1, 0), (6, 0), (24833, 0), (0, 0), (5, 0), (0, 0), (8448, 0), (545025, 0), (8448, 0), (545025, 0), (41216, 0), (2, 0), (24833, 0), (57602, 0), (3, 0), (1, 0), (24833, 0), (0, 0), (6, 0), (1, 0), (540930, 0), (1, 0), (41218, 0), (41218, 0), (0, 0), (3, 0), (819458, 0), (6, 0), (786688, 0), (5, 0), (0, 0), (0, 0), (0, 0), (819457, 0), (8448, 0), (8448, 0), (8448, 0), (266498, 0), (7, 0), (3, 0), (266496, 0), (266497, 0), (24833, 0), (2, 0), (0, 0), (266496, 0), (41218, 0), (2, 0), (819458, 0), (540930, 0), (24832, 0), (5, 0), (0, 0), (8450, 0), (41218, 0), (545025, 0), (1, 0), (57601, 0), (24834, 0), (5, 0)]
  | 7, 4 => [(24832, 0), (524544, 0), (57601, 0), (524544, 0), (8449, 0), (1, 0), (0, 0), (1, 0), (4, 0), (0, 0), (2, 0), (2, 0), (2, 0), (0, 0), (8448, 0), (803074, 0), (7, 0), (2, 0), (6, 0), (803073, 0), (1, 0), (266496, 0), (540929, 0), (540929, 0), (57602, 0), (819457, 0), (2, 0), (24834, 0), (1, 0), (2, 0), (57601, 0), (5, 0), (524544, 0), (2, 0), (528642, 0), (57600, 0), (6, 0), (786688, 0), (57600, 0), (0, 0), (1, 0), (3, 0), (528641, 0), (2, 0), (0, 0), (57601, 0), (2, 0), (2, 0), (1, 0), (266497, 0), (2, 0), (1, 0), (1, 0), (1, 0), (2, 0), (5, 0), (24834, 0), (0, 0), (0, 0), (8449, 0), (262400, 0), (262400, 0), (0, 0), (24832, 0)]
  | 7, 5 => [(540928, 0), (528642, 0), (57600, 0), (540929, 0), (24832, 0), (819457, 0), (819457, 0), (803073, 0), (1, 0), (4, 0), (1, 0), (540928, 0), (266498, 0), (1, 0), (0, 0), (2, 0), (1, 0), (1, 0), (24834, 0), (819456, 0), (819456, 0), (5, 0), (8450, 0), (262400, 0), (545026, 0), (5, 0), (528641, 0), (1, 0), (1, 0), (0, 0), (1, 0), (41218, 0), (819458, 0), (2, 0), (803074, 0), (41217, 0), (41218, 0), (1, 0), (2, 0), (2, 0), (803072, 0), (2, 0), (0, 0), (803072, 0), (41217, 0), (3, 0), (819457, 0), (545025, 0), (1, 0), (819456, 0), (41216, 0), (1, 0), (5, 0), (2, 0), (41216, 0), (24832, 0), (540928, 0), (8448, 0), (528642, 0), (41218, 0), (6, 0), (819458, 0), (24832, 0), (803072, 0)]
  | 7, 6 => [(41218, 0), (4, 0), (2, 0), (2, 0), (266497, 0), (3, 0), (803072, 0), (0, 0), (4, 0), (1, 0), (6, 0), (5, 0), (6, 0), (4, 0), (5, 0), (8449, 0)]
  | 8, 0 => [(1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (2, 0), (0, 0), (2, 0), (1, 0), (0, 0), (2, 0), (1, 0), (2, 0)]
  | _, _ => []
def Sd32_0_chAt (s i : Nat) : Nat := (Sd32_0_chT s (i / 64)).getD (i % 64) 0
def Sd32_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd32_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd32_0_cidxH (s h : Nat) : Nat := bsr (Sd32_0_chAt s) h 20 0 (Sd32_0_CN s)
def Sd32_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d33_0 roots_d33_0 7 s ws hint
  | 1 => checkCutEntry dom_d40_8 roots_d40_8 7 s ws hint
  | 2 => checkCutEntry dom_d48_16 roots_d48_16 7 s ws hint
  | 3 => checkCutEntry dom_d34_2 roots_d34_2 5 s ws hint
  | 4 => checkCutEntry dom_d36_4 roots_d36_4 5 s ws hint
  | 5 => checkCutEntry dom_d34_0 roots_d34_0 5 s ws hint
  | 6 => checkCutEntry dom_d36_0 roots_d36_0 5 s ws hint
  | 7 => checkCutEntry dom_d40_0 roots_d40_0 5 s ws hint
  | 8 => checkCutEntry dom_d48_0 roots_d48_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_0 _ hc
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
theorem Sd32_0_z3 : ∀ i, 0 ≤ i → i < 6 → Sd32_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z4_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd32_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z4_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd32_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z4_3 : ∀ i, 48 ≤ i → i < 48 + 9 → Sd32_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 4) 9 48 = true)
theorem Sd32_0_z4 : ∀ i, 0 ≤ i → i < 57 → Sd32_0_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z4_0 i (by omega) (by omega) else if h1 : i < 32 then Sd32_0_z4_1 i (by omega) (by omega) else if h2 : i < 48 then Sd32_0_z4_2 i (by omega) (by omega) else Sd32_0_z4_3 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_4 : ∀ i, 64 ≤ i → i < 64 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_5 : ∀ i, 80 ≤ i → i < 80 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_6 : ∀ i, 96 ≤ i → i < 96 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_7 : ∀ i, 112 ≤ i → i < 112 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_8 : ∀ i, 128 ≤ i → i < 128 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_9 : ∀ i, 144 ≤ i → i < 144 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_10 : ∀ i, 160 ≤ i → i < 160 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_11 : ∀ i, 176 ≤ i → i < 176 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_12 : ∀ i, 192 ≤ i → i < 192 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_13 : ∀ i, 208 ≤ i → i < 208 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_14 : ∀ i, 224 ≤ i → i < 224 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_15 : ∀ i, 240 ≤ i → i < 240 + 16 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5_16 : ∀ i, 256 ≤ i → i < 256 + 11 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 11 256 = true)
theorem Sd32_0_z5 : ∀ i, 0 ≤ i → i < 267 → Sd32_0_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z5_0 i (by omega) (by omega) else if h1 : i < 32 then Sd32_0_z5_1 i (by omega) (by omega) else if h2 : i < 48 then Sd32_0_z5_2 i (by omega) (by omega) else if h3 : i < 64 then Sd32_0_z5_3 i (by omega) (by omega) else if h4 : i < 80 then Sd32_0_z5_4 i (by omega) (by omega) else if h5 : i < 96 then Sd32_0_z5_5 i (by omega) (by omega) else if h6 : i < 112 then Sd32_0_z5_6 i (by omega) (by omega) else if h7 : i < 128 then Sd32_0_z5_7 i (by omega) (by omega) else if h8 : i < 144 then Sd32_0_z5_8 i (by omega) (by omega) else if h9 : i < 160 then Sd32_0_z5_9 i (by omega) (by omega) else if h10 : i < 176 then Sd32_0_z5_10 i (by omega) (by omega) else if h11 : i < 192 then Sd32_0_z5_11 i (by omega) (by omega) else if h12 : i < 208 then Sd32_0_z5_12 i (by omega) (by omega) else if h13 : i < 224 then Sd32_0_z5_13 i (by omega) (by omega) else if h14 : i < 240 then Sd32_0_z5_14 i (by omega) (by omega) else if h15 : i < 256 then Sd32_0_z5_15 i (by omega) (by omega) else Sd32_0_z5_16 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_4 : ∀ i, 64 ≤ i → i < 64 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_5 : ∀ i, 80 ≤ i → i < 80 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_6 : ∀ i, 96 ≤ i → i < 96 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_7 : ∀ i, 112 ≤ i → i < 112 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_8 : ∀ i, 128 ≤ i → i < 128 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_9 : ∀ i, 144 ≤ i → i < 144 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_10 : ∀ i, 160 ≤ i → i < 160 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_11 : ∀ i, 176 ≤ i → i < 176 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_12 : ∀ i, 192 ≤ i → i < 192 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_13 : ∀ i, 208 ≤ i → i < 208 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_14 : ∀ i, 224 ≤ i → i < 224 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_15 : ∀ i, 240 ≤ i → i < 240 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_16 : ∀ i, 256 ≤ i → i < 256 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_17 : ∀ i, 272 ≤ i → i < 272 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_18 : ∀ i, 288 ≤ i → i < 288 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_19 : ∀ i, 304 ≤ i → i < 304 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_20 : ∀ i, 320 ≤ i → i < 320 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_21 : ∀ i, 336 ≤ i → i < 336 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_22 : ∀ i, 352 ≤ i → i < 352 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_23 : ∀ i, 368 ≤ i → i < 368 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_24 : ∀ i, 384 ≤ i → i < 384 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_25 : ∀ i, 400 ≤ i → i < 400 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_26 : ∀ i, 416 ≤ i → i < 416 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_27 : ∀ i, 432 ≤ i → i < 432 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_28 : ∀ i, 448 ≤ i → i < 448 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_29 : ∀ i, 464 ≤ i → i < 464 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_30 : ∀ i, 480 ≤ i → i < 480 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_31 : ∀ i, 496 ≤ i → i < 496 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_32 : ∀ i, 512 ≤ i → i < 512 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_33 : ∀ i, 528 ≤ i → i < 528 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_34 : ∀ i, 544 ≤ i → i < 544 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_35 : ∀ i, 560 ≤ i → i < 560 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_36 : ∀ i, 576 ≤ i → i < 576 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_37 : ∀ i, 592 ≤ i → i < 592 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_38 : ∀ i, 608 ≤ i → i < 608 + 16 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z6_39 : ∀ i, 624 ≤ i → i < 624 + 14 → Sd32_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 6) 14 624 = true)
theorem Sd32_0_z6 : ∀ i, 0 ≤ i → i < 638 → Sd32_0_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z6_0 i (by omega) (by omega) else if h1 : i < 32 then Sd32_0_z6_1 i (by omega) (by omega) else if h2 : i < 48 then Sd32_0_z6_2 i (by omega) (by omega) else if h3 : i < 64 then Sd32_0_z6_3 i (by omega) (by omega) else if h4 : i < 80 then Sd32_0_z6_4 i (by omega) (by omega) else if h5 : i < 96 then Sd32_0_z6_5 i (by omega) (by omega) else if h6 : i < 112 then Sd32_0_z6_6 i (by omega) (by omega) else if h7 : i < 128 then Sd32_0_z6_7 i (by omega) (by omega) else if h8 : i < 144 then Sd32_0_z6_8 i (by omega) (by omega) else if h9 : i < 160 then Sd32_0_z6_9 i (by omega) (by omega) else if h10 : i < 176 then Sd32_0_z6_10 i (by omega) (by omega) else if h11 : i < 192 then Sd32_0_z6_11 i (by omega) (by omega) else if h12 : i < 208 then Sd32_0_z6_12 i (by omega) (by omega) else if h13 : i < 224 then Sd32_0_z6_13 i (by omega) (by omega) else if h14 : i < 240 then Sd32_0_z6_14 i (by omega) (by omega) else if h15 : i < 256 then Sd32_0_z6_15 i (by omega) (by omega) else if h16 : i < 272 then Sd32_0_z6_16 i (by omega) (by omega) else if h17 : i < 288 then Sd32_0_z6_17 i (by omega) (by omega) else if h18 : i < 304 then Sd32_0_z6_18 i (by omega) (by omega) else if h19 : i < 320 then Sd32_0_z6_19 i (by omega) (by omega) else if h20 : i < 336 then Sd32_0_z6_20 i (by omega) (by omega) else if h21 : i < 352 then Sd32_0_z6_21 i (by omega) (by omega) else if h22 : i < 368 then Sd32_0_z6_22 i (by omega) (by omega) else if h23 : i < 384 then Sd32_0_z6_23 i (by omega) (by omega) else if h24 : i < 400 then Sd32_0_z6_24 i (by omega) (by omega) else if h25 : i < 416 then Sd32_0_z6_25 i (by omega) (by omega) else if h26 : i < 432 then Sd32_0_z6_26 i (by omega) (by omega) else if h27 : i < 448 then Sd32_0_z6_27 i (by omega) (by omega) else if h28 : i < 464 then Sd32_0_z6_28 i (by omega) (by omega) else if h29 : i < 480 then Sd32_0_z6_29 i (by omega) (by omega) else if h30 : i < 496 then Sd32_0_z6_30 i (by omega) (by omega) else if h31 : i < 512 then Sd32_0_z6_31 i (by omega) (by omega) else if h32 : i < 528 then Sd32_0_z6_32 i (by omega) (by omega) else if h33 : i < 544 then Sd32_0_z6_33 i (by omega) (by omega) else if h34 : i < 560 then Sd32_0_z6_34 i (by omega) (by omega) else if h35 : i < 576 then Sd32_0_z6_35 i (by omega) (by omega) else if h36 : i < 592 then Sd32_0_z6_36 i (by omega) (by omega) else if h37 : i < 608 then Sd32_0_z6_37 i (by omega) (by omega) else if h38 : i < 624 then Sd32_0_z6_38 i (by omega) (by omega) else Sd32_0_z6_39 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_4 : ∀ i, 64 ≤ i → i < 64 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_5 : ∀ i, 80 ≤ i → i < 80 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_6 : ∀ i, 96 ≤ i → i < 96 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_7 : ∀ i, 112 ≤ i → i < 112 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_8 : ∀ i, 128 ≤ i → i < 128 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_9 : ∀ i, 144 ≤ i → i < 144 + 16 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z7_10 : ∀ i, 160 ≤ i → i < 160 + 14 → Sd32_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 7) 14 160 = true)
theorem Sd32_0_z7 : ∀ i, 0 ≤ i → i < 174 → Sd32_0_Z 7 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z7_0 i (by omega) (by omega) else if h1 : i < 32 then Sd32_0_z7_1 i (by omega) (by omega) else if h2 : i < 48 then Sd32_0_z7_2 i (by omega) (by omega) else if h3 : i < 64 then Sd32_0_z7_3 i (by omega) (by omega) else if h4 : i < 80 then Sd32_0_z7_4 i (by omega) (by omega) else if h5 : i < 96 then Sd32_0_z7_5 i (by omega) (by omega) else if h6 : i < 112 then Sd32_0_z7_6 i (by omega) (by omega) else if h7 : i < 128 then Sd32_0_z7_7 i (by omega) (by omega) else if h8 : i < 144 then Sd32_0_z7_8 i (by omega) (by omega) else if h9 : i < 160 then Sd32_0_z7_9 i (by omega) (by omega) else Sd32_0_z7_10 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z8_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd32_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z8_1 : ∀ i, 16 ≤ i → i < 16 + 1 → Sd32_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 8) 1 16 = true)
theorem Sd32_0_z8 : ∀ i, 0 ≤ i → i < 17 → Sd32_0_Z 8 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd32_0_z8_0 i (by omega) (by omega) else Sd32_0_z8_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z9 : ∀ i, 0 ≤ i → i < 1 → Sd32_0_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 9) 1 0 = true)
theorem Sd32_0_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd32_0_NN s, Sd32_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd32_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_0_z9 i (Nat.zero_le i) hi
def Sd32_0_RootG (s : Nat) : Bool :=
  scr dom_d32_0 Sd32_0_goalM s Sd32_0_pool6G Sd32_0_xsM || Sd32_0_cutHit s (Sd32_0_ori Sd32_0_xsM) || found Sd32_0_SS Sd32_0_NN Sd32_0_idx s (Sd32_0_ori Sd32_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_rootChecked : span Sd32_0_RootG 6 4 = true := by decide +kernel
theorem Sd32_0_proper_failG : ∀ zs ∈ Sd32_0_xsM.sublists, zs ≠ Sd32_0_xsM → unorientedCov Sd32_0_pairsG zs = false := by decide +kernel
theorem Sd32_0_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d32_0 Sd32_0_goalM s Sd32_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd32_0_rootChecked s hmin (by omega)
  unfold Sd32_0_RootG at hr
  rw [scr_no Sd32_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd32_0_cutHit_sound hcut (Sd32_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd32_0_SD_eq (by decide +kernel) Sd32_0_ori_ok Sd32_0_cutHitH_sound Sd32_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd32_0_ori_ok h))
theorem Sd32_0_noCircuit : Lower dom_d32_0 roots_d32_0 goalT 10 := by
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
theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 10 := Sd32_0_noCircuit

def dom_63 : Nat := 18446744073709551615
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_63 : Lower dom_63 roots_63 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(18446744069414584320, 6, 38)] (by decide +kernel) (by decide +kernel) low_d32_0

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

theorem hT6 : ∀ r : Fin 64, goalT.testBit r.val = (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalT 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78403__k11_aux

theorem PEqualNP.Outside.V_meta_78403__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167637301416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78403__k11_aux.upper, PEqualNP.Outside.V_meta_78403__k11_aux.lower⟩
