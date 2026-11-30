import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78490__k11_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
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

def goalT : Nat := 3672733859839

def dom_d31_20 : Nat := 4503599628419072
def roots_d31_20 : List Nat := [xs256.getD 5 0]

def Sd31_20_pairsG : List (Nat × Nat) := [(52, 20)]
def Sd31_20_r1sG : List Nat := [52]
def Sd31_20_r2sG : List Nat := [20]
def Sd31_20_mpG : Nat := 2 ^ 1 - 1
def Sd31_20_pool6G : List Nat := []
def Sd31_20_xsM : List Nat := roots_d31_20.map (· &&& dom_d31_20)
def Sd31_20_goalM : Nat := goalT &&& dom_d31_20
def Sd31_20_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_20_dictT : Nat → List Nat
  | 0 => [4503599627370496]
  | _ => []
def Sd31_20_wireAt (i : Nat) : Nat := (Sd31_20_dictT (i / 64)).getD (i % 64) 0
def Sd31_20_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_20_SS (s j : Nat) : List Nat := ((Sd31_20_stT s (j / 64)).getD (j % 64) []).map Sd31_20_wireAt
def Sd31_20_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_20_SS s j).map (fun w => (w, projBit Sd31_20_r1sG w, projBit Sd31_20_r2sG w))
theorem Sd31_20_SD_eq (s j : Nat) :
    Sd31_20_SD s j = (Sd31_20_SS s j).map (fun w => (w, projBit Sd31_20_r1sG w, projBit Sd31_20_r2sG w)) := rfl
def Sd31_20_htT : Nat → Nat → List Nat
  | 0, 0 => [13503469]
  | _, _ => []
def Sd31_20_htAt (s i : Nat) : Nat := (Sd31_20_htT s (i / 64)).getD (i % 64) 0
def Sd31_20_idxH (s h : Nat) : Nat := bsr (Sd31_20_htAt s) h 20 0 (Sd31_20_NN s)
def Sd31_20_idx (s : Nat) (zs : List Nat) : Nat := Sd31_20_idxH s (hk 0 zs)
def Sd31_20_CN : Nat → Nat
  | _ => 0
def Sd31_20_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_20_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_20_chAt (s i : Nat) : Nat := (Sd31_20_chT s (i / 64)).getD (i % 64) 0
def Sd31_20_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_20_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_20_cidxH (s h : Nat) : Nat := bsr (Sd31_20_chAt s) h 20 0 (Sd31_20_CN s)
def Sd31_20_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_20_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_20_cidxH s h
  decide (i < Sd31_20_CN s) && (Sd31_20_chAt s i == h) && Sd31_20_checkCutByIdx s ws (Sd31_20_cvAt s i)
def Sd31_20_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_20_cutHitH s (hk 0 ws) ws
theorem Sd31_20_cutHitH_sound {u ys} (h : Sd31_20_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_20 Sd31_20_goalM u ys := by
  unfold Sd31_20_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_20_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_20_cutHit_sound {u ys} (h : Sd31_20_cutHit u ys = true) : ¬ RunD dom_d31_20 Sd31_20_goalM u ys := Sd31_20_cutHitH_sound h
def Sd31_20_ori (zs : List Nat) : List Nat := zs
theorem Sd31_20_ori_ok {u ys} (h : RunD dom_d31_20 Sd31_20_goalM u ys) : RunD dom_d31_20 Sd31_20_goalM u (Sd31_20_ori ys) := h
def Sd31_20_Z (s : Nat) := bar dom_d31_20 Sd31_20_goalM Sd31_20_pairsG Sd31_20_r1sG Sd31_20_r2sG Sd31_20_mpG Sd31_20_SD Sd31_20_SS Sd31_20_NN Sd31_20_htAt Sd31_20_idxH Sd31_20_ori 0 Sd31_20_pool6G Sd31_20_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_20_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_20_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_20_Z 0) 1 0 = true)
theorem Sd31_20_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_20_NN s, Sd31_20_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_20_z0 i (Nat.zero_le i) hi
def Sd31_20_RootG (s : Nat) : Bool :=
  scr dom_d31_20 Sd31_20_goalM s Sd31_20_pool6G Sd31_20_xsM || Sd31_20_cutHit s (Sd31_20_ori Sd31_20_xsM) || found Sd31_20_SS Sd31_20_NN Sd31_20_idx s (Sd31_20_ori Sd31_20_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_20_rootChecked : span Sd31_20_RootG 1 0 = true := by decide +kernel
theorem Sd31_20_proper_failG : ∀ zs ∈ Sd31_20_xsM.sublists, zs ≠ Sd31_20_xsM → unorientedCov Sd31_20_pairsG zs = false := by decide +kernel
theorem Sd31_20_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_20 Sd31_20_goalM s Sd31_20_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_20_rootChecked s hmin (by omega)
  unfold Sd31_20_RootG at hr
  rw [scr_no Sd31_20_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_20_cutHit_sound hcut (Sd31_20_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_20_SD_eq (by decide +kernel) Sd31_20_ori_ok Sd31_20_cutHitH_sound Sd31_20_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_20_ori_ok h))
theorem Sd31_20_noCircuit : Lower dom_d31_20 roots_d31_20 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_20 goalT := by
    have h0 : isConstB dom_d31_20 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_20_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_20_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_20_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_20_xsM
  · subst heq; exact Sd31_20_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_20_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_20_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_20 : Lower dom_d31_20 roots_d31_20 goalT 1 := Sd31_20_noCircuit

def dom_d15_4 : Nat := 4503668347895824
def roots_d15_4 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d15_4 : Lower dom_d15_4 roots_d15_4 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4503599628419072, 36, 52)] (by decide +kernel) (by decide +kernel) low_d31_20

def dom_d7_4 : Nat := 1157442765409226768
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1152939097061330944, 36, 44)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d6_4 : Nat := 3472328296227680304
def roots_d6_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd6_4_pairsG : List (Nat × Nat) := [(29, 13), (29, 21), (29, 28), (37, 5), (37, 36), (44, 12), (44, 36), (45, 13), (52, 20), (52, 36), (53, 21), (60, 28)]
def Sd6_4_r1sG : List Nat := [29, 29, 29, 37, 37, 44, 44, 45, 52, 52, 53, 60]
def Sd6_4_r2sG : List Nat := [13, 21, 28, 5, 36, 12, 36, 13, 20, 36, 21, 28]
def Sd6_4_mpG : Nat := 2 ^ 12 - 1
def Sd6_4_pool6G : List Nat := []
def Sd6_4_xsM : List Nat := roots_d6_4.map (· &&& dom_d6_4)
def Sd6_4_goalM : Nat := goalT &&& dom_d6_4
def Sd6_4_NN : Nat → Nat
  | 4 => 29
  | 5 => 21
  | 6 => 1
  | _ => 0
def Sd6_4_dictT : Nat → List Nat
  | 0 => [2314885530818453536, 3458764514625847296, 3472328090069250048, 3472328295419215872, 3458817291183992832, 3472275313507958784, 3458817290915553280, 3472275313511104512, 3472275313241620480, 3472310635052671008, 808464432, 1157442765409226768, 2314885530818445312, 2314885530279477248, 3472328295958192160, 13511005043687472, 52982716575792, 3467824627877687296, 3467824627611344928, 3472328090069237760, 3472328090066104320, 3472275312702652416, 3472328296227667968, 3472310635322146816, 3458817291183980544, 2305878194122661888, 3467824627879784480, 2314885530816356352, 3458817290378674176, 3472328296224534528, 2314850209007403008, 3472310635322155040]
  | _ => []
def Sd6_4_wireAt (i : Nat) : Nat := (Sd6_4_dictT (i / 64)).getD (i % 64) 0
def Sd6_4_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3], [0, 4, 5, 3], [0, 6, 7, 3], [0, 4, 8, 3], [4, 7, 9, 3], [10, 11, 4, 7], [12, 4, 7, 3], [13, 4, 7, 14], [15, 11, 7, 3], [0, 4, 7, 3], [16, 11, 4, 3], [0, 17, 7, 3], [4, 18, 7, 3], [10, 15, 0, 7], [0, 4, 19, 3], [10, 16, 0, 4], [0, 7, 20, 3], [0, 4, 21, 22], [16, 15, 0, 3], [0, 4, 23, 3], [0, 24, 7, 3], [11, 4, 7, 3], [25, 26, 7, 3], [10, 0, 4, 7], [27, 4, 7, 3], [0, 28, 7, 29], [15, 0, 7, 3], [30, 4, 31, 3], [16, 0, 4, 3]]
  | 5, 0 => [[25, 0, 4, 7, 3], [0, 4, 7, 3, 29], [30, 0, 4, 7, 3], [0, 4, 7, 3], [0, 4, 7, 2, 3], [13, 0, 4, 7, 3], [11, 0, 4, 7, 3], [10, 0, 4, 7, 3], [0, 28, 4, 7, 3], [0, 4, 26, 7, 3], [15, 0, 4, 7, 3], [0, 4, 7, 3, 22], [11, 4, 7, 3], [0, 4, 7, 3, 14], [0, 1, 4, 7, 3], [10, 0, 4, 7], [0, 4, 21, 7, 3], [0, 4, 7, 31, 3], [15, 0, 7, 3], [16, 0, 4, 3], [16, 0, 4, 7, 3]]
  | 6, 0 => [[0, 4, 7, 3]]
  | _, _ => []
def Sd6_4_SS (s j : Nat) : List Nat := ((Sd6_4_stT s (j / 64)).getD (j % 64) []).map Sd6_4_wireAt
def Sd6_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd6_4_SS s j).map (fun w => (w, projBit Sd6_4_r1sG w, projBit Sd6_4_r2sG w))
theorem Sd6_4_SD_eq (s j : Nat) :
    Sd6_4_SD s j = (Sd6_4_SS s j).map (fun w => (w, projBit Sd6_4_r1sG w, projBit Sd6_4_r2sG w)) := rfl
def Sd6_4_htT : Nat → Nat → List Nat
  | 4, 0 => [79932632, 175734046, 296401550, 738816118, 766336860, 818216352, 1060827429, 1080124812, 1213758224, 1229509787, 1279040727, 1333827034, 1630875508, 1723701355, 1767150381, 1788983858, 1833904646, 2099353788, 2184525730, 2544804262, 2729212463, 2916375152, 2969849548, 3426318283, 3697469451, 3737383337, 3821860155, 3855033475, 3887142658]
  | 5, 0 => [85153902, 429896912, 726743201, 1229509787, 1383658223, 1512987385, 2129031577, 2177822138, 2232560457, 2270922248, 2765920545, 2873085842, 2916375152, 3055774790, 3191133703, 3426318283, 3528570705, 3596778307, 3821860155, 3887142658, 3913464479]
  | 6, 0 => [1229509787]
  | _, _ => []
def Sd6_4_htAt (s i : Nat) : Nat := (Sd6_4_htT s (i / 64)).getD (i % 64) 0
def Sd6_4_idxH (s h : Nat) : Nat := bsr (Sd6_4_htAt s) h 20 0 (Sd6_4_NN s)
def Sd6_4_idx (s : Nat) (zs : List Nat) : Nat := Sd6_4_idxH s (hk 0 zs)
def Sd6_4_CN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd6_4_chT : Nat → Nat → List Nat
  | 3, 0 => [1229509787]
  | _, _ => []
def Sd6_4_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0)]
  | _, _ => []
def Sd6_4_chAt (s i : Nat) : Nat := (Sd6_4_chT s (i / 64)).getD (i % 64) 0
def Sd6_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd6_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd6_4_cidxH (s h : Nat) : Nat := bsr (Sd6_4_chAt s) h 20 0 (Sd6_4_CN s)
def Sd6_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_4 roots_d7_4 3 s ws hint
  | _ => false
def Sd6_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd6_4_cidxH s h
  decide (i < Sd6_4_CN s) && (Sd6_4_chAt s i == h) && Sd6_4_checkCutByIdx s ws (Sd6_4_cvAt s i)
def Sd6_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd6_4_cutHitH s (hk 0 ws) ws
theorem Sd6_4_cutHitH_sound {u ys} (h : Sd6_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d6_4 Sd6_4_goalM u ys := by
  unfold Sd6_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd6_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · contradiction
theorem Sd6_4_cutHit_sound {u ys} (h : Sd6_4_cutHit u ys = true) : ¬ RunD dom_d6_4 Sd6_4_goalM u ys := Sd6_4_cutHitH_sound h
def Sd6_4_ori (zs : List Nat) : List Nat := zs
theorem Sd6_4_ori_ok {u ys} (h : RunD dom_d6_4 Sd6_4_goalM u ys) : RunD dom_d6_4 Sd6_4_goalM u (Sd6_4_ori ys) := h
def Sd6_4_Z (s : Nat) := bar dom_d6_4 Sd6_4_goalM Sd6_4_pairsG Sd6_4_r1sG Sd6_4_r2sG Sd6_4_mpG Sd6_4_SD Sd6_4_SS Sd6_4_NN Sd6_4_htAt Sd6_4_idxH Sd6_4_ori 0 Sd6_4_pool6G Sd6_4_cutHitH s
theorem Sd6_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd6_4_Z 0 i = true := by omega
theorem Sd6_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd6_4_Z 1 i = true := by omega
theorem Sd6_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd6_4_Z 2 i = true := by omega
theorem Sd6_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd6_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd6_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd6_4_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_z4_1 : ∀ i, 16 ≤ i → i < 16 + 13 → Sd6_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd6_4_Z 4) 13 16 = true)
theorem Sd6_4_z4 : ∀ i, 0 ≤ i → i < 29 → Sd6_4_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd6_4_z4_0 i (by omega) (by omega) else Sd6_4_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd6_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd6_4_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_z5_1 : ∀ i, 16 ≤ i → i < 16 + 5 → Sd6_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd6_4_Z 5) 5 16 = true)
theorem Sd6_4_z5 : ∀ i, 0 ≤ i → i < 21 → Sd6_4_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd6_4_z5_0 i (by omega) (by omega) else Sd6_4_z5_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_z6 : ∀ i, 0 ≤ i → i < 1 → Sd6_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd6_4_Z 6) 1 0 = true)
theorem Sd6_4_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd6_4_NN s, Sd6_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd6_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_4_z6 i (Nat.zero_le i) hi
def Sd6_4_RootG (s : Nat) : Bool :=
  scr dom_d6_4 Sd6_4_goalM s Sd6_4_pool6G Sd6_4_xsM || Sd6_4_cutHit s (Sd6_4_ori Sd6_4_xsM) || found Sd6_4_SS Sd6_4_NN Sd6_4_idx s (Sd6_4_ori Sd6_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_4_rootChecked : span Sd6_4_RootG 4 3 = true := by decide +kernel
theorem Sd6_4_proper_failG : ∀ zs ∈ Sd6_4_xsM.sublists, zs ≠ Sd6_4_xsM → unorientedCov Sd6_4_pairsG zs = false := by decide +kernel
theorem Sd6_4_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d6_4 Sd6_4_goalM s Sd6_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd6_4_rootChecked s hmin (by omega)
  unfold Sd6_4_RootG at hr
  rw [scr_no Sd6_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd6_4_cutHit_sound hcut (Sd6_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd6_4_SD_eq (by decide +kernel) Sd6_4_ori_ok Sd6_4_cutHitH_sound Sd6_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd6_4_ori_ok h))
theorem Sd6_4_noCircuit : Lower dom_d6_4 roots_d6_4 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d6_4 goalT := by
    have h0 : isConstB dom_d6_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd6_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd6_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd6_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd6_4_xsM
  · subst heq; exact Sd6_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd6_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd6_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d6_4 : Lower dom_d6_4 roots_d6_4 goalT 7 := Sd6_4_noCircuit

def dom_d31_25 : Nat := 144115188109410304
def roots_d31_25 : List Nat := [xs256.getD 5 0]

def Sd31_25_pairsG : List (Nat × Nat) := [(57, 25)]
def Sd31_25_r1sG : List Nat := [57]
def Sd31_25_r2sG : List Nat := [25]
def Sd31_25_mpG : Nat := 2 ^ 1 - 1
def Sd31_25_pool6G : List Nat := []
def Sd31_25_xsM : List Nat := roots_d31_25.map (· &&& dom_d31_25)
def Sd31_25_goalM : Nat := goalT &&& dom_d31_25
def Sd31_25_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_25_dictT : Nat → List Nat
  | 0 => [144115188075855872]
  | _ => []
def Sd31_25_wireAt (i : Nat) : Nat := (Sd31_25_dictT (i / 64)).getD (i % 64) 0
def Sd31_25_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_25_SS (s j : Nat) : List Nat := ((Sd31_25_stT s (j / 64)).getD (j % 64) []).map Sd31_25_wireAt
def Sd31_25_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_25_SS s j).map (fun w => (w, projBit Sd31_25_r1sG w, projBit Sd31_25_r2sG w))
theorem Sd31_25_SD_eq (s j : Nat) :
    Sd31_25_SD s j = (Sd31_25_SS s j).map (fun w => (w, projBit Sd31_25_r1sG w, projBit Sd31_25_r2sG w)) := rfl
def Sd31_25_htT : Nat → Nat → List Nat
  | 0, 0 => [1717080001]
  | _, _ => []
def Sd31_25_htAt (s i : Nat) : Nat := (Sd31_25_htT s (i / 64)).getD (i % 64) 0
def Sd31_25_idxH (s h : Nat) : Nat := bsr (Sd31_25_htAt s) h 20 0 (Sd31_25_NN s)
def Sd31_25_idx (s : Nat) (zs : List Nat) : Nat := Sd31_25_idxH s (hk 0 zs)
def Sd31_25_CN : Nat → Nat
  | _ => 0
def Sd31_25_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_25_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_25_chAt (s i : Nat) : Nat := (Sd31_25_chT s (i / 64)).getD (i % 64) 0
def Sd31_25_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_25_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_25_cidxH (s h : Nat) : Nat := bsr (Sd31_25_chAt s) h 20 0 (Sd31_25_CN s)
def Sd31_25_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_25_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_25_cidxH s h
  decide (i < Sd31_25_CN s) && (Sd31_25_chAt s i == h) && Sd31_25_checkCutByIdx s ws (Sd31_25_cvAt s i)
def Sd31_25_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_25_cutHitH s (hk 0 ws) ws
theorem Sd31_25_cutHitH_sound {u ys} (h : Sd31_25_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_25 Sd31_25_goalM u ys := by
  unfold Sd31_25_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_25_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_25_cutHit_sound {u ys} (h : Sd31_25_cutHit u ys = true) : ¬ RunD dom_d31_25 Sd31_25_goalM u ys := Sd31_25_cutHitH_sound h
def Sd31_25_ori (zs : List Nat) : List Nat := zs
theorem Sd31_25_ori_ok {u ys} (h : RunD dom_d31_25 Sd31_25_goalM u ys) : RunD dom_d31_25 Sd31_25_goalM u (Sd31_25_ori ys) := h
def Sd31_25_Z (s : Nat) := bar dom_d31_25 Sd31_25_goalM Sd31_25_pairsG Sd31_25_r1sG Sd31_25_r2sG Sd31_25_mpG Sd31_25_SD Sd31_25_SS Sd31_25_NN Sd31_25_htAt Sd31_25_idxH Sd31_25_ori 0 Sd31_25_pool6G Sd31_25_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_25_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_25_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_25_Z 0) 1 0 = true)
theorem Sd31_25_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_25_NN s, Sd31_25_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_25_z0 i (Nat.zero_le i) hi
def Sd31_25_RootG (s : Nat) : Bool :=
  scr dom_d31_25 Sd31_25_goalM s Sd31_25_pool6G Sd31_25_xsM || Sd31_25_cutHit s (Sd31_25_ori Sd31_25_xsM) || found Sd31_25_SS Sd31_25_NN Sd31_25_idx s (Sd31_25_ori Sd31_25_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_25_rootChecked : span Sd31_25_RootG 1 0 = true := by decide +kernel
theorem Sd31_25_proper_failG : ∀ zs ∈ Sd31_25_xsM.sublists, zs ≠ Sd31_25_xsM → unorientedCov Sd31_25_pairsG zs = false := by decide +kernel
theorem Sd31_25_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_25 Sd31_25_goalM s Sd31_25_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_25_rootChecked s hmin (by omega)
  unfold Sd31_25_RootG at hr
  rw [scr_no Sd31_25_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_25_cutHit_sound hcut (Sd31_25_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_25_SD_eq (by decide +kernel) Sd31_25_ori_ok Sd31_25_cutHitH_sound Sd31_25_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_25_ori_ok h))
theorem Sd31_25_noCircuit : Lower dom_d31_25 roots_d31_25 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_25 goalT := by
    have h0 : isConstB dom_d31_25 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_25_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_25_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_25_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_25_xsM
  · subst heq; exact Sd31_25_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_25_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_25_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_25 : Lower dom_d31_25 roots_d31_25 goalT 1 := Sd31_25_noCircuit

def dom_d15_9 : Nat := 144117387132666368
def roots_d15_9 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d15_9 : Lower dom_d15_9 roots_d15_9 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(144115188109410304, 41, 57)] (by decide +kernel) (by decide +kernel) low_d31_25

def dom_d11_9 : Nat := 2449995581255328256
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd11_9_pairsG : List (Nat × Nat) := [(29, 13), (29, 25), (45, 13), (45, 41), (57, 25), (57, 41)]
def Sd11_9_r1sG : List Nat := [29, 29, 45, 45, 57, 57]
def Sd11_9_r2sG : List Nat := [13, 25, 13, 41, 25, 41]
def Sd11_9_mpG : Nat := 2 ^ 6 - 1
def Sd11_9_pool6G : List Nat := []
def Sd11_9_xsM : List Nat := roots_d11_9.map (· &&& dom_d11_9)
def Sd11_9_goalM : Nat := goalT &&& dom_d11_9
def Sd11_9_NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def Sd11_9_dictT : Nat → List Nat
  | 0 => [2305878194122661888, 2449958197859975168, 2449995580684894208, 570434048, 37383395353088, 144117387132666368]
  | _ => []
def Sd11_9_wireAt (i : Nat) : Nat := (Sd11_9_dictT (i / 64)).getD (i % 64) 0
def Sd11_9_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2], [3, 0, 1], [4, 0, 2], [5, 1, 2]]
  | 4, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd11_9_SS (s j : Nat) : List Nat := ((Sd11_9_stT s (j / 64)).getD (j % 64) []).map Sd11_9_wireAt
def Sd11_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_9_SS s j).map (fun w => (w, projBit Sd11_9_r1sG w, projBit Sd11_9_r2sG w))
theorem Sd11_9_SD_eq (s j : Nat) :
    Sd11_9_SD s j = (Sd11_9_SS s j).map (fun w => (w, projBit Sd11_9_r1sG w, projBit Sd11_9_r2sG w)) := rfl
def Sd11_9_htT : Nat → Nat → List Nat
  | 3, 0 => [981181596, 1288580328, 1925281392, 2469473501]
  | 4, 0 => [981181596]
  | _, _ => []
def Sd11_9_htAt (s i : Nat) : Nat := (Sd11_9_htT s (i / 64)).getD (i % 64) 0
def Sd11_9_idxH (s h : Nat) : Nat := bsr (Sd11_9_htAt s) h 20 0 (Sd11_9_NN s)
def Sd11_9_idx (s : Nat) (zs : List Nat) : Nat := Sd11_9_idxH s (hk 0 zs)
def Sd11_9_CN : Nat → Nat
  | 2 => 1
  | _ => 0
def Sd11_9_chT : Nat → Nat → List Nat
  | 2, 0 => [981181596]
  | _, _ => []
def Sd11_9_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(0, 0)]
  | _, _ => []
def Sd11_9_chAt (s i : Nat) : Nat := (Sd11_9_chT s (i / 64)).getD (i % 64) 0
def Sd11_9_cvAt (s i : Nat) : Nat :=
  let e := (Sd11_9_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_9_cidxH (s h : Nat) : Nat := bsr (Sd11_9_chAt s) h 20 0 (Sd11_9_CN s)
def Sd11_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_9 roots_d15_9 2 s ws hint
  | _ => false
def Sd11_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd11_9_cidxH s h
  decide (i < Sd11_9_CN s) && (Sd11_9_chAt s i == h) && Sd11_9_checkCutByIdx s ws (Sd11_9_cvAt s i)
def Sd11_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_9_cutHitH s (hk 0 ws) ws
theorem Sd11_9_cutHitH_sound {u ys} (h : Sd11_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_9 Sd11_9_goalM u ys := by
  unfold Sd11_9_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd11_9_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_9 _ hc
  · contradiction
theorem Sd11_9_cutHit_sound {u ys} (h : Sd11_9_cutHit u ys = true) : ¬ RunD dom_d11_9 Sd11_9_goalM u ys := Sd11_9_cutHitH_sound h
def Sd11_9_ori (zs : List Nat) : List Nat := zs
theorem Sd11_9_ori_ok {u ys} (h : RunD dom_d11_9 Sd11_9_goalM u ys) : RunD dom_d11_9 Sd11_9_goalM u (Sd11_9_ori ys) := h
def Sd11_9_Z (s : Nat) := bar dom_d11_9 Sd11_9_goalM Sd11_9_pairsG Sd11_9_r1sG Sd11_9_r2sG Sd11_9_mpG Sd11_9_SD Sd11_9_SS Sd11_9_NN Sd11_9_htAt Sd11_9_idxH Sd11_9_ori 0 Sd11_9_pool6G Sd11_9_cutHitH s
theorem Sd11_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 0 i = true := by omega
theorem Sd11_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 1 i = true := by omega
theorem Sd11_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_9_z3 : ∀ i, 0 ≤ i → i < 4 → Sd11_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_9_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_9_z4 : ∀ i, 0 ≤ i → i < 1 → Sd11_9_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_9_Z 4) 1 0 = true)
theorem Sd11_9_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd11_9_NN s, Sd11_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z4 i (Nat.zero_le i) hi
def Sd11_9_RootG (s : Nat) : Bool :=
  scr dom_d11_9 Sd11_9_goalM s Sd11_9_pool6G Sd11_9_xsM || Sd11_9_cutHit s (Sd11_9_ori Sd11_9_xsM) || found Sd11_9_SS Sd11_9_NN Sd11_9_idx s (Sd11_9_ori Sd11_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_9_rootChecked : span Sd11_9_RootG 3 2 = true := by decide +kernel
theorem Sd11_9_proper_failG : ∀ zs ∈ Sd11_9_xsM.sublists, zs ≠ Sd11_9_xsM → unorientedCov Sd11_9_pairsG zs = false := by decide +kernel
theorem Sd11_9_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d11_9 Sd11_9_goalM s Sd11_9_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_9_rootChecked s hmin (by omega)
  unfold Sd11_9_RootG at hr
  rw [scr_no Sd11_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_9_cutHit_sound hcut (Sd11_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_9_SD_eq (by decide +kernel) Sd11_9_ori_ok Sd11_9_cutHitH_sound Sd11_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_9_ori_ok h))
theorem Sd11_9_noCircuit : Lower dom_d11_9 roots_d11_9 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d11_9 goalT := by
    have h0 : isConstB dom_d11_9 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd11_9_xsM ∧ ws.Perm zs := by
    refine ⟨Sd11_9_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd11_9_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd11_9_xsM
  · subst heq; exact Sd11_9_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd11_9_pairsG (by decide +kernel) hrun'
    have hbad := Sd11_9_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 := Sd11_9_noCircuit

def dom_d3_1 : Nat := 2459565876494606882
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2449995581255328256, 21, 29)] (by decide +kernel) (by decide +kernel) low_d11_9

def dom_d10_8 : Nat := 3674993371882992384
def roots_d10_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d10_8 : Lower dom_d10_8 roots_d10_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2449995581255328256, 28, 29)] (by decide +kernel) (by decide +kernel) low_d11_9

def dom_d2_0 : Nat := 3689348814741910323
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd2_0_pairsG : List (Nat × Nat) := [(29, 13), (29, 21), (29, 25), (29, 28), (37, 5), (37, 33), (37, 36), (44, 12), (44, 36), (44, 40), (45, 13), (45, 41), (48, 16), (48, 32), (49, 17), (49, 33), (52, 20), (52, 36), (53, 21), (56, 24), (56, 40), (57, 25), (57, 41), (60, 28)]
def Sd2_0_r1sG : List Nat := [29, 29, 29, 29, 37, 37, 37, 44, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 56, 56, 57, 57, 60]
def Sd2_0_r2sG : List Nat := [13, 21, 25, 28, 5, 33, 36, 12, 36, 40, 13, 41, 16, 32, 17, 33, 20, 36, 21, 24, 40, 25, 41, 28]
def Sd2_0_mpG : Nat := 2 ^ 24 - 1
def Sd2_0_pool6G : List Nat := []
def Sd2_0_xsM : List Nat := roots_d2_0.map (· &&& dom_d2_0)
def Sd2_0_goalM : Nat := goalT &&& dom_d2_0
def Sd2_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 16
  | 5 => 66
  | 6 => 88
  | 7 => 13
  | 8 => 1
  | _ => 0
def Sd2_0_dictT : Nat → List Nat
  | 0 => [2314885530818445312, 3458817291183980544, 3689292519746568192, 217020518514242355, 2459565876494606882, 3674993371882992384, 3472328296224522240, 3472328296227667968, 3689292520605548544, 3689348813882916864, 1229782938247303441, 56294995342131, 2459565876494598144, 14355442858917939, 3472328296227680304, 3689292519746581299, 3472328295958183936, 3689330049743462946, 3689348595695235840, 3674993371882979328, 56294995329024, 2459528347070365696, 3689330050029780992, 858993459, 56294136361779, 3689348814741897216, 9570295809712674, 2459565875921944576, 3467824627877687296, 3674993371027341312, 3689348814738554880, 2464351023543812147, 3472328295956094976, 3467824627611344928, 56294136348672, 3689348813882929971, 1229782938247312179, 3689311284745015569, 56075948667648, 3674937296789962752, 3689348595698565120, 3689348814455570432, 1224997791198098176, 52983525027888, 2459565876492369920, 37529996894754, 3689292738793242675, 3689348814453350912, 3674993371597766656, 858980352, 3689292520605561651, 3679778518932197649, 13107, 14355442858930995, 3689292520316993536, 855651072, 2459528346497712128, 572662306, 1229782938819965747, 2449958197859975168, 56075093029632, 37529424241186, 1239353233486582067, 2449995581255328256]
  | 1 => [3684563667120042752, 3674937295934324736, 14411517951947571, 1229820467671544627, 3689329904000901632, 3684563666837053986, 14355443714569011, 2449995580684894208]
  | _ => []
def Sd2_0_wireAt (i : Nat) : Nat := (Sd2_0_dictT (i / 64)).getD (i % 64) 0
def Sd2_0_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2]]
  | 4, 0 => [[3, 4, 5, 2], [4, 6, 5, 2], [4, 1, 7, 2], [0, 1, 8, 9], [10, 7, 5, 2], [11, 4, 7, 5], [12, 7, 5, 2], [13, 4, 7, 2], [4, 14, 5, 15], [4, 16, 5, 2], [7, 5, 2, 17], [0, 7, 5, 2], [4, 7, 2, 18], [4, 7, 19, 2], [20, 4, 14, 5], [12, 14, 19, 2]]
  | 5, 0 => [[4, 7, 5, 2, 9], [21, 14, 5, 22, 9], [23, 24, 10, 14, 5], [4, 7, 5, 2, 25], [10, 14, 19, 8, 9], [4, 16, 5, 8, 9], [12, 14, 5, 2, 9], [0, 7, 5, 8, 9], [26, 14, 5, 8, 9], [27, 4, 28, 8, 9], [12, 14, 5, 2, 25], [13, 4, 14, 2, 25], [23, 4, 7, 5, 8], [24, 4, 7, 5, 9], [4, 14, 29, 8, 30], [4, 31, 14, 8, 9], [4, 32, 5, 8, 9], [33, 29, 5, 8, 9], [12, 14, 5, 8, 9], [34, 4, 14, 5, 35], [23, 12, 14, 5, 8], [24, 12, 14, 5, 9], [4, 7, 19, 8, 9], [36, 14, 5, 8, 9], [14, 5, 8, 37, 9], [23, 24, 13, 4, 14], [12, 14, 19, 8, 9], [38, 4, 14, 8, 9], [14, 5, 2, 17, 25], [4, 14, 39, 40, 9], [3, 4, 5, 8, 9], [4, 6, 5, 8, 9], [27, 14, 5, 8, 41], [42, 4, 14, 8, 9], [4, 1, 7, 8, 9], [4, 14, 19, 2, 9], [4, 14, 5, 2, 30], [4, 14, 2, 18, 25], [4, 14, 19, 2, 25], [4, 14, 19, 8, 9], [14, 8, 17, 18, 9], [10, 7, 5, 8, 9], [43, 4, 5, 8, 9], [44, 14, 5, 8, 9], [45, 14, 5, 8, 9], [23, 4, 14, 19, 8], [24, 4, 14, 19, 9], [4, 14, 8, 46, 9], [4, 7, 5, 2, 8], [4, 14, 29, 8, 47], [27, 14, 5, 8, 47], [4, 14, 48, 8, 9], [4, 7, 5, 2], [49, 4, 14, 5, 50], [23, 13, 10, 14, 8], [24, 13, 10, 14, 9], [4, 14, 5, 2, 41], [10, 14, 5, 2, 25], [12, 7, 5, 8, 9], [13, 4, 7, 8, 9], [14, 5, 51, 8, 9], [52, 4, 14, 5, 2], [53, 4, 14, 8, 9], [4, 14, 5, 54, 9]]
  | 5, 1 => [[11, 4, 14, 5, 25], [13, 12, 14, 8, 9]]
  | 6, 0 => [[55, 23, 4, 14, 5, 8], [10, 14, 39, 5, 8, 9], [13, 4, 14, 2, 8, 9], [56, 4, 14, 5, 8, 9], [4, 7, 5, 8, 9], [57, 4, 14, 5, 8, 9], [4, 14, 39, 29, 8, 9], [4, 14, 5, 8, 9, 41], [57, 23, 4, 14, 5, 8], [12, 14, 5, 8, 9], [10, 14, 29, 5, 8, 9], [24, 13, 4, 14, 8, 9], [10, 14, 5, 8, 9, 25], [4, 14, 5, 8, 22, 9], [52, 4, 14, 5, 8, 9], [23, 13, 4, 14, 8], [23, 10, 14, 5, 8, 9], [58, 4, 14, 5, 8, 9], [24, 13, 4, 14, 9], [14, 5, 2, 8, 17, 9], [4, 14, 19, 5, 8, 9], [4, 14, 5, 2, 8, 25], [59, 4, 14, 5, 8, 9], [34, 4, 14, 5, 8, 9], [23, 4, 14, 5, 2, 8], [24, 4, 14, 5, 2, 9], [4, 14, 5, 2, 25], [4, 14, 5, 8, 9, 47], [60, 4, 14, 5, 8, 9], [61, 4, 14, 5, 8, 9], [34, 24, 4, 14, 5, 9], [62, 4, 14, 5, 8, 9], [63, 4, 14, 29, 8, 9], [4, 7, 5, 8, 9, 25], [27, 4, 14, 64, 8, 9], [4, 14, 2, 8, 18, 9], [63, 27, 14, 5, 8, 9], [49, 4, 14, 5, 8, 9], [60, 24, 4, 14, 5, 9], [4, 14, 65, 5, 8, 9], [4, 14, 39, 5, 2, 9], [61, 24, 4, 14, 5, 9], [21, 27, 14, 5, 8, 9], [23, 24, 4, 14, 5, 8], [12, 14, 5, 8, 9, 25], [49, 23, 4, 14, 5, 8], [13, 4, 14, 8, 9, 25], [4, 14, 5, 8, 9, 35], [23, 24, 4, 14, 5], [66, 4, 14, 5, 8, 9], [13, 27, 4, 14, 8, 9], [4, 14, 19, 8, 9], [23, 13, 4, 14, 8, 9], [24, 4, 14, 5, 9, 35], [23, 4, 14, 39, 5, 8], [24, 4, 14, 39, 5, 9], [4, 14, 5, 2, 9, 25], [13, 21, 4, 14, 8, 9], [13, 10, 14, 8, 9], [10, 14, 5, 2, 8, 9], [23, 4, 14, 29, 5, 8], [24, 4, 14, 29, 5, 9], [21, 4, 14, 5, 2, 9], [23, 4, 14, 5, 8, 25]]
  | 6, 1 => [[24, 4, 14, 5, 9, 25], [67, 4, 14, 5, 8, 9], [4, 14, 5, 8, 68, 9], [23, 27, 4, 14, 5, 8], [24, 27, 4, 14, 5, 9], [14, 29, 5, 69, 8, 9], [23, 24, 4, 14, 5, 9], [11, 4, 14, 5, 8, 9], [4, 14, 5, 8, 40, 9], [4, 14, 5, 8, 9, 30], [4, 14, 19, 8, 9, 25], [23, 63, 4, 14, 5, 8], [24, 63, 4, 14, 5, 9], [24, 10, 14, 5, 8, 9], [70, 4, 14, 5, 8, 9], [4, 14, 5, 8, 50, 9], [12, 4, 14, 5, 8, 9], [23, 21, 4, 14, 5, 8], [55, 4, 14, 5, 8, 9], [24, 21, 4, 14, 5, 9], [23, 10, 14, 5, 8], [24, 10, 14, 5, 9], [71, 4, 14, 5, 8, 9], [23, 4, 14, 5, 8, 50]]
  | 7, 0 => [[13, 4, 14, 8, 9], [4, 14, 5, 2, 8, 9], [24, 4, 14, 5, 8, 9], [23, 4, 14, 5, 8], [24, 4, 14, 5, 9], [4, 14, 39, 5, 8, 9], [4, 14, 29, 5, 8, 9], [4, 14, 5, 8, 9, 25], [27, 4, 14, 5, 8, 9], [23, 4, 14, 5, 8, 9], [63, 4, 14, 5, 8, 9], [21, 4, 14, 5, 8, 9], [10, 14, 5, 8, 9]]
  | 8, 0 => [[4, 14, 5, 8, 9]]
  | _, _ => []
def Sd2_0_SS (s j : Nat) : List Nat := ((Sd2_0_stT s (j / 64)).getD (j % 64) []).map Sd2_0_wireAt
def Sd2_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w))
theorem Sd2_0_SD_eq (s j : Nat) :
    Sd2_0_SD s j = (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w)) := rfl
def Sd2_0_htT : Nat → Nat → List Nat
  | 3, 0 => [3212826598]
  | 4, 0 => [27449338, 35789616, 433363406, 526122570, 898123287, 1376538283, 2141781779, 2192656460, 2565155844, 3042249401, 3155064818, 3198095308, 3785633303, 3807802405, 4053503959, 4194305842]
  | 5, 0 => [72135796, 108923619, 168844244, 193138946, 263943322, 355545373, 458639233, 511391280, 530622120, 570151065, 579642383, 630517064, 701556502, 707762126, 721295056, 721948676, 727008851, 767684497, 769822766, 1023851052, 1088059939, 1094265563, 1121098377, 1383409536, 1432875120, 1463377417, 1507601814, 1583976716, 1592925422, 1610364885, 1635712606, 1644052884, 1982487871, 1988513399, 2041626674, 2124659859, 2160713347, 2223493907, 2245663009, 2435843392, 2498715751, 2506386555, 2521255094, 2553538358, 2621765975, 2754080565, 2760286189, 2786897317, 2811329059, 2821164926, 2928383213, 3038467054, 3070023357, 3160453920, 3262001846, 3268207470, 3314687875, 3630951187, 3750045047, 3800919728, 3802743920, 3823319481, 3973822342, 4013674716]
  | 5, 1 => [4109366183, 4187423165]
  | 6, 0 => [62252521, 193662564, 250819616, 307002695, 383319329, 440421609, 614960810, 627983847, 758658782, 769822766, 855985467, 886445946, 944247159, 1040872937, 1136615453, 1138934620, 1141481182, 1143364345, 1145140244, 1213227974, 1221299113, 1249189663, 1313304989, 1419933099, 1446423686, 1452629310, 1507883961, 1573879189, 1686932851, 1733109174, 1744375896, 1757788016, 1801060854, 1801402214, 1835175603, 1843796459, 1908279141, 1920391922, 2011375648, 2035123077, 2054379101, 2057551971, 2074906603, 2082050016, 2187905651, 2238629095, 2238780332, 2340367734, 2340744314, 2363024364, 2388183322, 2435843392, 2436014355, 2664810531, 2683799807, 2690005431, 2804963696, 2840923243, 2943764673, 3251253739, 3346122710, 3352328334, 3407106607, 3434384402]
  | 6, 1 => [3440590026, 3503956626, 3524942750, 3583787392, 3589993016, 3619574449, 3637824049, 3729668735, 3764595314, 3768976615, 3853926277, 3869899851, 3876105475, 3886880069, 3969960157, 3976511779, 3980692178, 4036527313, 4038982644, 4042732937, 4139368743, 4145574367, 4208361180, 4294748952]
  | 7, 0 => [820697447, 1128186513, 1763812843, 2016301517, 2022507141, 2365562634, 3027885537, 3116147229, 3265550219, 3313381252, 3551662678, 3718290140, 3821131570]
  | 8, 0 => [1698064344]
  | _, _ => []
def Sd2_0_htAt (s i : Nat) : Nat := (Sd2_0_htT s (i / 64)).getD (i % 64) 0
def Sd2_0_idxH (s h : Nat) : Nat := bsr (Sd2_0_htAt s) h 20 0 (Sd2_0_NN s)
def Sd2_0_idx (s : Nat) (zs : List Nat) : Nat := Sd2_0_idxH s (hk 0 zs)
def Sd2_0_CN : Nat → Nat
  | 4 => 6
  | 5 => 96
  | 6 => 183
  | 7 => 20
  | _ => 0
def Sd2_0_chT : Nat → Nat → List Nat
  | 4, 0 => [1117196585, 1148831725, 1698064344, 2125498016, 2337038822, 3378014116]
  | 5, 0 => [3006116, 9211740, 66070269, 159664245, 189324939, 241774220, 254763323, 343571584, 348071358, 472289258, 478494882, 585926901, 592132525, 626715363, 719849323, 762684604, 820697447, 893961478, 901079077, 905738908, 928427435, 973421720, 979627344, 1062928573, 1124310449, 1185046284, 1244347186, 1311743009, 1435688929, 1441894553, 1666488630, 1683356467, 1698064344, 1722643353, 1733377131, 1804638270, 1826136295, 1949364335, 1958288674, 1964494298, 2003206689, 2014382496, 2016301517, 2022507141, 2101342978, 2102888771, 2107548602, 2220125652, 2268041001, 2277119311, 2281832106, 2425339792, 2499348983, 2607990429, 2614196053, 2637498623, 2701569010, 2711794154, 2731911463, 2732597701, 2738117087, 2804317121, 2877157171, 2883709993]
  | 5, 1 => [2972368354, 2976790854, 3156277181, 3205385946, 3209986566, 3216192190, 3252821847, 3259027471, 3339866878, 3356371689, 3370877750, 3372013408, 3388695435, 3442934810, 3522971773, 3551495244, 3607359339, 3621771188, 3683112322, 3695320547, 3750630299, 3821131570, 3892005153, 3951227396, 3999921191, 4006126815, 4054274806, 4062025899, 4075073096, 4105968193, 4171795825, 4212780596]
  | 6, 0 => [23449262, 25334411, 25864784, 33353872, 79916832, 87051740, 154052085, 184482565, 267689728, 302272566, 303405275, 341686435, 411494537, 425686064, 444708634, 526981873, 553708459, 589953635, 655184547, 694348090, 699007921, 742179123, 748384747, 767805372, 774010996, 846805468, 847019268, 892860569, 935067160, 960361907, 966567531, 1084470150, 1093650149, 1095351243, 1116148519, 1117451756, 1122354143, 1132301183, 1133290246, 1145441884, 1145992556, 1178054055, 1195297758, 1199130011, 1205655372, 1228957942, 1235163566, 1261040329, 1275520902, 1281726526, 1286791182, 1311767405, 1370582609, 1379762608, 1413202632, 1415369995, 1424940822, 1488195737, 1499320159, 1537210071, 1546390070, 1555103167, 1597938448, 1599352301]
  | 6, 1 => [1640051501, 1698064344, 1729220394, 1763812843, 1765359118, 1778445974, 1783105805, 1823762956, 1859666789, 1922417512, 1953855485, 1981541942, 1991107717, 2042623338, 2048828962, 2060567152, 2072043729, 2078249353, 2134142073, 2150518640, 2167766786, 2174906186, 2181111810, 2289753256, 2313055826, 2319261450, 2321871562, 2357108205, 2413674290, 2427823419, 2458584870, 2524167303, 2555573502, 2572635425, 2646376695, 2662316943, 2674295781, 2679953915, 2679999144, 2701115014, 2737033686, 2765191960, 2793542518, 2799748142, 2877577929, 2882892642, 2886279249, 2891749393, 2934584674, 2964613868, 3055270859, 3061476483, 3075525709, 3186490206, 3189844386, 3236203823, 3242073740, 3274751898, 3313381252, 3324639846, 3341640399, 3348112745, 3349524306, 3382695583]
  | 6, 2 => [3388549284, 3412901538, 3422564663, 3424154888, 3471985921, 3473831275, 3508081559, 3562304528, 3585488486, 3591694110, 3610135561, 3623427489, 3629633113, 3635849125, 3659688260, 3668191298, 3674396922, 3681684018, 3710267347, 3735607564, 3751177572, 3757383196, 3792068448, 3841542349, 3847453391, 3848416987, 3866053959, 3867168598, 3875729588, 3876873782, 3876894809, 3877700070, 3894543423, 3894979947, 3901120464, 3902235026, 3941855405, 3957170661, 3979736239, 3997125262, 4015044449, 4052656804, 4061607409, 4065775376, 4081883319, 4088088943, 4130188744, 4136394368, 4178097018, 4216539702, 4219357637, 4225563261, 4248581382, 4260432184, 4281613458]
  | 7, 0 => [423941950, 449568199, 642124734, 797911346, 910720769, 957283729, 1698064344, 1724386165, 1753806556, 1856669013, 1994818653, 2475305345, 2737033686, 3267251313, 3305190316, 3349954125, 3432940399, 3763646146, 3811951571, 3901120464]
  | _, _ => []
def Sd2_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(1108103681, 0), (843874816, 0), (0, 0), (1074549249, 0), (1091310082, 0), (1074057729, 0)]
  | 5, 0 => [(8446464, 0), (8430080, 0), (1, 0), (42000896, 0), (1, 0), (8450, 0), (1091342848, 0), (57601, 0), (315649, 0), (25223680, 0), (25207296, 0), (57602, 0), (41218, 0), (41218, 0), (8448, 0), (8413696, 0), (24832, 0), (790786, 0), (24833, 0), (24833, 0), (1074565632, 0), (57601, 0), (41217, 0), (1, 0), (41218, 0), (2, 0), (57602, 0), (1, 0), (25223680, 0), (25207296, 0), (843874816, 0), (2, 0), (0, 0), (8450, 0), (839684608, 0), (843874816, 0), (1074565632, 0), (1, 0), (8446464, 0), (8430080, 0), (57601, 0), (24832, 0), (57600, 0), (41216, 0), (57601, 0), (41217, 0), (41217, 0), (0, 0), (1, 0), (8413696, 0), (57602, 0), (8450, 0), (42000896, 0), (57601, 0), (41217, 0), (42000896, 0), (843874816, 0), (540929, 0), (57602, 0), (1091342848, 0), (41218, 0), (8413696, 0), (41217, 0), (1074565632, 0)]
  | 5, 1 => [(807169, 0), (1078755840, 0), (24833, 0), (2, 0), (57600, 0), (41216, 0), (25223680, 0), (25207296, 0), (2, 0), (1091342848, 0), (2, 0), (524546, 0), (2, 0), (24833, 0), (0, 0), (2, 0), (1095533056, 0), (843874816, 0), (0, 0), (41218, 0), (1, 0), (8448, 0), (41218, 0), (57601, 0), (8446464, 0), (8430080, 0), (2, 0), (1, 0), (41217, 0), (41217, 0), (540929, 0), (57602, 0)]
  | 6, 0 => [(2, 0), (1, 0), (2, 0), (24832, 0), (24833, 0), (41216, 0), (24832, 0), (540928, 0), (2, 0), (2, 0), (8448, 0), (57602, 0), (41216, 0), (8448, 0), (2, 0), (2, 0), (262400, 0), (0, 0), (1, 0), (1, 0), (1, 0), (57601, 0), (41217, 0), (57600, 0), (41216, 0), (803072, 0), (24832, 0), (1, 0), (823552, 0), (57600, 0), (41216, 0), (786688, 0), (1, 0), (8448, 0), (57601, 0), (24832, 0), (41217, 0), (57600, 0), (8448, 0), (1, 0), (0, 0), (8450, 0), (524544, 0), (2, 0), (1, 0), (57600, 0), (41216, 0), (8448, 0), (57601, 0), (41217, 0), (819456, 0), (24833, 0), (262400, 0), (1, 0), (819456, 0), (0, 0), (819456, 0), (2, 0), (1, 0), (524544, 0), (1, 0), (0, 0), (24832, 0), (2, 0)]
  | 6, 1 => [(8448, 0), (0, 0), (8450, 0), (41216, 0), (1, 0), (1, 0), (1, 0), (41217, 0), (24833, 0), (41216, 0), (2, 0), (786688, 0), (24832, 0), (57600, 0), (41216, 0), (41216, 0), (57602, 0), (41218, 0), (0, 0), (2, 0), (2, 0), (57600, 0), (41216, 0), (1, 0), (57600, 0), (41216, 0), (819456, 0), (24832, 0), (2, 0), (24832, 0), (41216, 0), (540928, 0), (24832, 0), (8448, 0), (57600, 0), (540928, 0), (2, 0), (540929, 0), (2, 0), (803072, 0), (8448, 0), (8448, 0), (57600, 0), (41216, 0), (819456, 0), (1, 0), (24832, 0), (0, 0), (24832, 0), (57600, 0), (57601, 0), (41217, 0), (1, 0), (803072, 0), (0, 0), (1, 0), (819456, 0), (823552, 0), (57600, 0), (803072, 0), (823552, 0), (2, 0), (2, 0), (2, 0)]
  | 6, 2 => [(1, 0), (823552, 0), (1, 0), (786688, 0), (57600, 0), (1, 0), (57600, 0), (786688, 0), (57600, 0), (41216, 0), (57600, 0), (57600, 0), (41216, 0), (2, 0), (540928, 0), (57602, 0), (41218, 0), (8448, 0), (262400, 0), (1, 0), (57600, 0), (41216, 0), (57601, 0), (24833, 0), (8448, 0), (262400, 0), (1, 0), (24832, 0), (1, 0), (8450, 0), (524544, 0), (41216, 0), (2, 0), (1, 0), (24832, 0), (1, 0), (8448, 0), (2, 0), (8448, 0), (819456, 0), (524544, 0), (0, 0), (1, 0), (0, 0), (57600, 0), (41216, 0), (57600, 0), (41216, 0), (0, 0), (2, 0), (57602, 0), (41218, 0), (2, 0), (1, 0), (41218, 0)]
  | 7, 0 => [(1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (2, 0)]
  | _, _ => []
def Sd2_0_chAt (s i : Nat) : Nat := (Sd2_0_chT s (i / 64)).getD (i % 64) 0
def Sd2_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd2_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_0_cidxH (s h : Nat) : Nat := bsr (Sd2_0_chAt s) h 20 0 (Sd2_0_CN s)
def Sd2_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d6_4 roots_d6_4 7 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 6 s ws hint
  | 2 => checkCutEntry dom_d10_8 roots_d10_8 6 s ws hint
  | _ => false
def Sd2_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd2_0_cidxH s h
  decide (i < Sd2_0_CN s) && (Sd2_0_chAt s i == h) && Sd2_0_checkCutByIdx s ws (Sd2_0_cvAt s i)
def Sd2_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_0_cutHitH s (hk 0 ws) ws
theorem Sd2_0_cutHitH_sound {u ys} (h : Sd2_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := by
  unfold Sd2_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd2_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_8 _ hc
  · contradiction
theorem Sd2_0_cutHit_sound {u ys} (h : Sd2_0_cutHit u ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := Sd2_0_cutHitH_sound h
def Sd2_0_ori (zs : List Nat) : List Nat := zs
theorem Sd2_0_ori_ok {u ys} (h : RunD dom_d2_0 Sd2_0_goalM u ys) : RunD dom_d2_0 Sd2_0_goalM u (Sd2_0_ori ys) := h
def Sd2_0_Z (s : Nat) := bar dom_d2_0 Sd2_0_goalM Sd2_0_pairsG Sd2_0_r1sG Sd2_0_r2sG Sd2_0_mpG Sd2_0_SD Sd2_0_SS Sd2_0_NN Sd2_0_htAt Sd2_0_idxH Sd2_0_ori 0 Sd2_0_pool6G Sd2_0_cutHitH s
theorem Sd2_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 0 i = true := by omega
theorem Sd2_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 1 i = true := by omega
theorem Sd2_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z4 : ∀ i, 0 ≤ i → i < 16 → Sd2_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd2_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z5_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd2_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z5_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd2_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z5_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd2_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z5_4 : ∀ i, 64 ≤ i → i < 64 + 2 → Sd2_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 5) 2 64 = true)
theorem Sd2_0_z5 : ∀ i, 0 ≤ i → i < 66 → Sd2_0_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd2_0_z5_0 i (by omega) (by omega) else if h1 : i < 32 then Sd2_0_z5_1 i (by omega) (by omega) else if h2 : i < 48 then Sd2_0_z5_2 i (by omega) (by omega) else if h3 : i < 64 then Sd2_0_z5_3 i (by omega) (by omega) else Sd2_0_z5_4 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_1 : ∀ i, 16 ≤ i → i < 16 + 16 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_2 : ∀ i, 32 ≤ i → i < 32 + 16 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_3 : ∀ i, 48 ≤ i → i < 48 + 16 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_4 : ∀ i, 64 ≤ i → i < 64 + 16 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6_5 : ∀ i, 80 ≤ i → i < 80 + 8 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 8 80 = true)
theorem Sd2_0_z6 : ∀ i, 0 ≤ i → i < 88 → Sd2_0_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd2_0_z6_0 i (by omega) (by omega) else if h1 : i < 32 then Sd2_0_z6_1 i (by omega) (by omega) else if h2 : i < 48 then Sd2_0_z6_2 i (by omega) (by omega) else if h3 : i < 64 then Sd2_0_z6_3 i (by omega) (by omega) else if h4 : i < 80 then Sd2_0_z6_4 i (by omega) (by omega) else Sd2_0_z6_5 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z7 : ∀ i, 0 ≤ i → i < 13 → Sd2_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 7) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 8) 1 0 = true)
theorem Sd2_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd2_0_NN s, Sd2_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z8 i (Nat.zero_le i) hi
def Sd2_0_RootG (s : Nat) : Bool :=
  scr dom_d2_0 Sd2_0_goalM s Sd2_0_pool6G Sd2_0_xsM || Sd2_0_cutHit s (Sd2_0_ori Sd2_0_xsM) || found Sd2_0_SS Sd2_0_NN Sd2_0_idx s (Sd2_0_ori Sd2_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_rootChecked : span Sd2_0_RootG 5 4 = true := by decide +kernel
theorem Sd2_0_proper_failG : ∀ zs ∈ Sd2_0_xsM.sublists, zs ≠ Sd2_0_xsM → unorientedCov Sd2_0_pairsG zs = false := by decide +kernel
theorem Sd2_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d2_0 Sd2_0_goalM s Sd2_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_0_rootChecked s hmin (by omega)
  unfold Sd2_0_RootG at hr
  rw [scr_no Sd2_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_0_cutHit_sound hcut (Sd2_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_0_SD_eq (by decide +kernel) Sd2_0_ori_ok Sd2_0_cutHitH_sound Sd2_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_0_ori_ok h))
theorem Sd2_0_noCircuit : Lower dom_d2_0 roots_d2_0 goalT 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d2_0 goalT := by
    have h0 : isConstB dom_d2_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd2_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd2_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd2_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd2_0_xsM
  · subst heq; exact Sd2_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd2_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd2_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 9 := Sd2_0_noCircuit

def dom_d31_12 : Nat := 17592186048512
def roots_d31_12 : List Nat := [xs256.getD 5 0]

def Sd31_12_pairsG : List (Nat × Nat) := [(44, 12)]
def Sd31_12_r1sG : List Nat := [44]
def Sd31_12_r2sG : List Nat := [12]
def Sd31_12_mpG : Nat := 2 ^ 1 - 1
def Sd31_12_pool6G : List Nat := []
def Sd31_12_xsM : List Nat := roots_d31_12.map (· &&& dom_d31_12)
def Sd31_12_goalM : Nat := goalT &&& dom_d31_12
def Sd31_12_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_12_dictT : Nat → List Nat
  | 0 => [17592186044416]
  | _ => []
def Sd31_12_wireAt (i : Nat) : Nat := (Sd31_12_dictT (i / 64)).getD (i % 64) 0
def Sd31_12_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_12_SS (s j : Nat) : List Nat := ((Sd31_12_stT s (j / 64)).getD (j % 64) []).map Sd31_12_wireAt
def Sd31_12_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_12_SS s j).map (fun w => (w, projBit Sd31_12_r1sG w, projBit Sd31_12_r2sG w))
theorem Sd31_12_SD_eq (s j : Nat) :
    Sd31_12_SD s j = (Sd31_12_SS s j).map (fun w => (w, projBit Sd31_12_r1sG w, projBit Sd31_12_r2sG w)) := rfl
def Sd31_12_htT : Nat → Nat → List Nat
  | 0, 0 => [642338766]
  | _, _ => []
def Sd31_12_htAt (s i : Nat) : Nat := (Sd31_12_htT s (i / 64)).getD (i % 64) 0
def Sd31_12_idxH (s h : Nat) : Nat := bsr (Sd31_12_htAt s) h 20 0 (Sd31_12_NN s)
def Sd31_12_idx (s : Nat) (zs : List Nat) : Nat := Sd31_12_idxH s (hk 0 zs)
def Sd31_12_CN : Nat → Nat
  | _ => 0
def Sd31_12_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_12_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_12_chAt (s i : Nat) : Nat := (Sd31_12_chT s (i / 64)).getD (i % 64) 0
def Sd31_12_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_12_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_12_cidxH (s h : Nat) : Nat := bsr (Sd31_12_chAt s) h 20 0 (Sd31_12_CN s)
def Sd31_12_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_12_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_12_cidxH s h
  decide (i < Sd31_12_CN s) && (Sd31_12_chAt s i == h) && Sd31_12_checkCutByIdx s ws (Sd31_12_cvAt s i)
def Sd31_12_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_12_cutHitH s (hk 0 ws) ws
theorem Sd31_12_cutHitH_sound {u ys} (h : Sd31_12_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_12 Sd31_12_goalM u ys := by
  unfold Sd31_12_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_12_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_12_cutHit_sound {u ys} (h : Sd31_12_cutHit u ys = true) : ¬ RunD dom_d31_12 Sd31_12_goalM u ys := Sd31_12_cutHitH_sound h
def Sd31_12_ori (zs : List Nat) : List Nat := zs
theorem Sd31_12_ori_ok {u ys} (h : RunD dom_d31_12 Sd31_12_goalM u ys) : RunD dom_d31_12 Sd31_12_goalM u (Sd31_12_ori ys) := h
def Sd31_12_Z (s : Nat) := bar dom_d31_12 Sd31_12_goalM Sd31_12_pairsG Sd31_12_r1sG Sd31_12_r2sG Sd31_12_mpG Sd31_12_SD Sd31_12_SS Sd31_12_NN Sd31_12_htAt Sd31_12_idxH Sd31_12_ori 0 Sd31_12_pool6G Sd31_12_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_12_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_12_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_12_Z 0) 1 0 = true)
theorem Sd31_12_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_12_NN s, Sd31_12_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_12_z0 i (Nat.zero_le i) hi
def Sd31_12_RootG (s : Nat) : Bool :=
  scr dom_d31_12 Sd31_12_goalM s Sd31_12_pool6G Sd31_12_xsM || Sd31_12_cutHit s (Sd31_12_ori Sd31_12_xsM) || found Sd31_12_SS Sd31_12_NN Sd31_12_idx s (Sd31_12_ori Sd31_12_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_12_rootChecked : span Sd31_12_RootG 1 0 = true := by decide +kernel
theorem Sd31_12_proper_failG : ∀ zs ∈ Sd31_12_xsM.sublists, zs ≠ Sd31_12_xsM → unorientedCov Sd31_12_pairsG zs = false := by decide +kernel
theorem Sd31_12_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_12 Sd31_12_goalM s Sd31_12_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_12_rootChecked s hmin (by omega)
  unfold Sd31_12_RootG at hr
  rw [scr_no Sd31_12_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_12_cutHit_sound hcut (Sd31_12_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_12_SD_eq (by decide +kernel) Sd31_12_ori_ok Sd31_12_cutHitH_sound Sd31_12_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_12_ori_ok h))
theorem Sd31_12_noCircuit : Lower dom_d31_12 roots_d31_12 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_12 goalT := by
    have h0 : isConstB dom_d31_12 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_12_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_12_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_12_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_12_xsM
  · subst heq; exact Sd31_12_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_12_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_12_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_12 : Lower dom_d31_12 roots_d31_12 goalT 1 := Sd31_12_noCircuit

def dom_d27_8 : Nat := 18691697676544
def roots_d27_8 : List Nat := [xs256.getD 2 0, xs256.getD 5 0]

theorem low_d27_8 : Lower dom_d27_8 roots_d27_8 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17592186048512, 40, 44)] (by decide +kernel) (by decide +kernel) low_d31_12

def dom_d25_8 : Nat := 93458488382720
def roots_d25_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def Sd25_8_pairsG : List (Nat × Nat) := [(14, 10), (14, 12), (42, 10), (42, 40), (44, 12), (44, 40)]
def Sd25_8_r1sG : List Nat := [14, 14, 42, 42, 44, 44]
def Sd25_8_r2sG : List Nat := [10, 12, 10, 40, 12, 40]
def Sd25_8_mpG : Nat := 2 ^ 6 - 1
def Sd25_8_pool6G : List Nat := []
def Sd25_8_xsM : List Nat := roots_d25_8.map (· &&& dom_d25_8)
def Sd25_8_goalM : Nat := goalT &&& dom_d25_8
def Sd25_8_NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def Sd25_8_dictT : Nat → List Nat
  | 0 => [18691697676544, 87960930242560, 93458488360960, 74766790706176, 21760, 5497558140160]
  | _ => []
def Sd25_8_wireAt (i : Nat) : Nat := (Sd25_8_dictT (i / 64)).getD (i % 64) 0
def Sd25_8_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2], [3, 1, 2], [4, 3, 1], [5, 3, 2]]
  | 4, 0 => [[3, 1, 2]]
  | _, _ => []
def Sd25_8_SS (s j : Nat) : List Nat := ((Sd25_8_stT s (j / 64)).getD (j % 64) []).map Sd25_8_wireAt
def Sd25_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_8_SS s j).map (fun w => (w, projBit Sd25_8_r1sG w, projBit Sd25_8_r2sG w))
theorem Sd25_8_SD_eq (s j : Nat) :
    Sd25_8_SD s j = (Sd25_8_SS s j).map (fun w => (w, projBit Sd25_8_r1sG w, projBit Sd25_8_r2sG w)) := rfl
def Sd25_8_htT : Nat → Nat → List Nat
  | 3, 0 => [826992292, 1444286261, 3125556365, 3471914431]
  | 4, 0 => [1444286261]
  | _, _ => []
def Sd25_8_htAt (s i : Nat) : Nat := (Sd25_8_htT s (i / 64)).getD (i % 64) 0
def Sd25_8_idxH (s h : Nat) : Nat := bsr (Sd25_8_htAt s) h 20 0 (Sd25_8_NN s)
def Sd25_8_idx (s : Nat) (zs : List Nat) : Nat := Sd25_8_idxH s (hk 0 zs)
def Sd25_8_CN : Nat → Nat
  | 2 => 1
  | _ => 0
def Sd25_8_chT : Nat → Nat → List Nat
  | 2, 0 => [1444286261]
  | _, _ => []
def Sd25_8_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(0, 0)]
  | _, _ => []
def Sd25_8_chAt (s i : Nat) : Nat := (Sd25_8_chT s (i / 64)).getD (i % 64) 0
def Sd25_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd25_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_8_cidxH (s h : Nat) : Nat := bsr (Sd25_8_chAt s) h 20 0 (Sd25_8_CN s)
def Sd25_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d27_8 roots_d27_8 2 s ws hint
  | _ => false
def Sd25_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd25_8_cidxH s h
  decide (i < Sd25_8_CN s) && (Sd25_8_chAt s i == h) && Sd25_8_checkCutByIdx s ws (Sd25_8_cvAt s i)
def Sd25_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_8_cutHitH s (hk 0 ws) ws
theorem Sd25_8_cutHitH_sound {u ys} (h : Sd25_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_8 Sd25_8_goalM u ys := by
  unfold Sd25_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd25_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_8 _ hc
  · contradiction
theorem Sd25_8_cutHit_sound {u ys} (h : Sd25_8_cutHit u ys = true) : ¬ RunD dom_d25_8 Sd25_8_goalM u ys := Sd25_8_cutHitH_sound h
def Sd25_8_ori (zs : List Nat) : List Nat := zs
theorem Sd25_8_ori_ok {u ys} (h : RunD dom_d25_8 Sd25_8_goalM u ys) : RunD dom_d25_8 Sd25_8_goalM u (Sd25_8_ori ys) := h
def Sd25_8_Z (s : Nat) := bar dom_d25_8 Sd25_8_goalM Sd25_8_pairsG Sd25_8_r1sG Sd25_8_r2sG Sd25_8_mpG Sd25_8_SD Sd25_8_SS Sd25_8_NN Sd25_8_htAt Sd25_8_idxH Sd25_8_ori 0 Sd25_8_pool6G Sd25_8_cutHitH s
theorem Sd25_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_8_Z 0 i = true := by omega
theorem Sd25_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_8_Z 1 i = true := by omega
theorem Sd25_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_8_z3 : ∀ i, 0 ≤ i → i < 4 → Sd25_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_8_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_8_z4 : ∀ i, 0 ≤ i → i < 1 → Sd25_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd25_8_Z 4) 1 0 = true)
theorem Sd25_8_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd25_8_NN s, Sd25_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_8_z4 i (Nat.zero_le i) hi
def Sd25_8_RootG (s : Nat) : Bool :=
  scr dom_d25_8 Sd25_8_goalM s Sd25_8_pool6G Sd25_8_xsM || Sd25_8_cutHit s (Sd25_8_ori Sd25_8_xsM) || found Sd25_8_SS Sd25_8_NN Sd25_8_idx s (Sd25_8_ori Sd25_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_8_rootChecked : span Sd25_8_RootG 3 2 = true := by decide +kernel
theorem Sd25_8_proper_failG : ∀ zs ∈ Sd25_8_xsM.sublists, zs ≠ Sd25_8_xsM → unorientedCov Sd25_8_pairsG zs = false := by decide +kernel
theorem Sd25_8_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d25_8 Sd25_8_goalM s Sd25_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_8_rootChecked s hmin (by omega)
  unfold Sd25_8_RootG at hr
  rw [scr_no Sd25_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_8_cutHit_sound hcut (Sd25_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_8_SD_eq (by decide +kernel) Sd25_8_ori_ok Sd25_8_cutHitH_sound Sd25_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_8_ori_ok h))
theorem Sd25_8_noCircuit : Lower dom_d25_8 roots_d25_8 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d25_8 goalT := by
    have h0 : isConstB dom_d25_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd25_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd25_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd25_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd25_8_xsM
  · subst heq; exact Sd25_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd25_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd25_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d25_8 : Lower dom_d25_8 roots_d25_8 goalT 5 := Sd25_8_noCircuit

def dom_d9_8 : Nat := 6124988953138320640
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6124895494649937920, 40, 56)] (by decide +kernel) (by decide +kernel) low_d25_8

def dom_d31_18 : Nat := 1125899907104768
def roots_d31_18 : List Nat := [xs256.getD 5 0]

def Sd31_18_pairsG : List (Nat × Nat) := [(50, 18)]
def Sd31_18_r1sG : List Nat := [50]
def Sd31_18_r2sG : List Nat := [18]
def Sd31_18_mpG : Nat := 2 ^ 1 - 1
def Sd31_18_pool6G : List Nat := []
def Sd31_18_xsM : List Nat := roots_d31_18.map (· &&& dom_d31_18)
def Sd31_18_goalM : Nat := goalT &&& dom_d31_18
def Sd31_18_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_18_dictT : Nat → List Nat
  | 0 => [1125899906842624]
  | _ => []
def Sd31_18_wireAt (i : Nat) : Nat := (Sd31_18_dictT (i / 64)).getD (i % 64) 0
def Sd31_18_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_18_SS (s j : Nat) : List Nat := ((Sd31_18_stT s (j / 64)).getD (j % 64) []).map Sd31_18_wireAt
def Sd31_18_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_18_SS s j).map (fun w => (w, projBit Sd31_18_r1sG w, projBit Sd31_18_r2sG w))
theorem Sd31_18_SD_eq (s j : Nat) :
    Sd31_18_SD s j = (Sd31_18_SS s j).map (fun w => (w, projBit Sd31_18_r1sG w, projBit Sd31_18_r2sG w)) := rfl
def Sd31_18_htT : Nat → Nat → List Nat
  | 0, 0 => [3959478124]
  | _, _ => []
def Sd31_18_htAt (s i : Nat) : Nat := (Sd31_18_htT s (i / 64)).getD (i % 64) 0
def Sd31_18_idxH (s h : Nat) : Nat := bsr (Sd31_18_htAt s) h 20 0 (Sd31_18_NN s)
def Sd31_18_idx (s : Nat) (zs : List Nat) : Nat := Sd31_18_idxH s (hk 0 zs)
def Sd31_18_CN : Nat → Nat
  | _ => 0
def Sd31_18_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_18_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_18_chAt (s i : Nat) : Nat := (Sd31_18_chT s (i / 64)).getD (i % 64) 0
def Sd31_18_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_18_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_18_cidxH (s h : Nat) : Nat := bsr (Sd31_18_chAt s) h 20 0 (Sd31_18_CN s)
def Sd31_18_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_18_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_18_cidxH s h
  decide (i < Sd31_18_CN s) && (Sd31_18_chAt s i == h) && Sd31_18_checkCutByIdx s ws (Sd31_18_cvAt s i)
def Sd31_18_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_18_cutHitH s (hk 0 ws) ws
theorem Sd31_18_cutHitH_sound {u ys} (h : Sd31_18_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_18 Sd31_18_goalM u ys := by
  unfold Sd31_18_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_18_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_18_cutHit_sound {u ys} (h : Sd31_18_cutHit u ys = true) : ¬ RunD dom_d31_18 Sd31_18_goalM u ys := Sd31_18_cutHitH_sound h
def Sd31_18_ori (zs : List Nat) : List Nat := zs
theorem Sd31_18_ori_ok {u ys} (h : RunD dom_d31_18 Sd31_18_goalM u ys) : RunD dom_d31_18 Sd31_18_goalM u (Sd31_18_ori ys) := h
def Sd31_18_Z (s : Nat) := bar dom_d31_18 Sd31_18_goalM Sd31_18_pairsG Sd31_18_r1sG Sd31_18_r2sG Sd31_18_mpG Sd31_18_SD Sd31_18_SS Sd31_18_NN Sd31_18_htAt Sd31_18_idxH Sd31_18_ori 0 Sd31_18_pool6G Sd31_18_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_18_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_18_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_18_Z 0) 1 0 = true)
theorem Sd31_18_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_18_NN s, Sd31_18_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_18_z0 i (Nat.zero_le i) hi
def Sd31_18_RootG (s : Nat) : Bool :=
  scr dom_d31_18 Sd31_18_goalM s Sd31_18_pool6G Sd31_18_xsM || Sd31_18_cutHit s (Sd31_18_ori Sd31_18_xsM) || found Sd31_18_SS Sd31_18_NN Sd31_18_idx s (Sd31_18_ori Sd31_18_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_18_rootChecked : span Sd31_18_RootG 1 0 = true := by decide +kernel
theorem Sd31_18_proper_failG : ∀ zs ∈ Sd31_18_xsM.sublists, zs ≠ Sd31_18_xsM → unorientedCov Sd31_18_pairsG zs = false := by decide +kernel
theorem Sd31_18_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_18 Sd31_18_goalM s Sd31_18_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_18_rootChecked s hmin (by omega)
  unfold Sd31_18_RootG at hr
  rw [scr_no Sd31_18_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_18_cutHit_sound hcut (Sd31_18_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_18_SD_eq (by decide +kernel) Sd31_18_ori_ok Sd31_18_cutHitH_sound Sd31_18_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_18_ori_ok h))
theorem Sd31_18_noCircuit : Lower dom_d31_18 roots_d31_18 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_18 goalT := by
    have h0 : isConstB dom_d31_18 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_18_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_18_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_18_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_18_xsM
  · subst heq; exact Sd31_18_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_18_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_18_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_18 : Lower dom_d31_18 roots_d31_18 goalT 1 := Sd31_18_noCircuit

def dom_d15_2 : Nat := 1125917086973956
def roots_d15_2 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d15_2 : Lower dom_d15_2 roots_d15_2 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1125899907104768, 34, 50)] (by decide +kernel) (by decide +kernel) low_d31_18

def dom_d7_2 : Nat := 289360691352306692
def roots_d7_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d7_2 : Lower dom_d7_2 roots_d7_2 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(288234774265332736, 34, 42)] (by decide +kernel) (by decide +kernel) low_d15_2

def dom_d3_2 : Nat := 4919131752989213764
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd3_2_pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (30, 22), (30, 26), (42, 10), (42, 34), (46, 38), (50, 18), (50, 34), (54, 22), (54, 38), (58, 26)]
def Sd3_2_r1sG : List Nat := [14, 14, 30, 30, 42, 42, 46, 50, 50, 54, 54, 58]
def Sd3_2_r2sG : List Nat := [6, 10, 22, 26, 10, 34, 38, 18, 34, 22, 38, 26]
def Sd3_2_mpG : Nat := 2 ^ 12 - 1
def Sd3_2_pool6G : List Nat := []
def Sd3_2_xsM : List Nat := roots_d3_2.map (· &&& dom_d3_2)
def Sd3_2_goalM : Nat := goalT &&& dom_d3_2
def Sd3_2_NN : Nat → Nat
  | 4 => 1
  | _ => 0
def Sd3_2_dictT : Nat → List Nat
  | 0 => [4629771061636907072, 4899991162510656512, 4919056694140731392, 4919131751843889152]
  | _ => []
def Sd3_2_wireAt (i : Nat) : Nat := (Sd3_2_dictT (i / 64)).getD (i % 64) 0
def Sd3_2_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd3_2_SS (s j : Nat) : List Nat := ((Sd3_2_stT s (j / 64)).getD (j % 64) []).map Sd3_2_wireAt
def Sd3_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w))
theorem Sd3_2_SD_eq (s j : Nat) :
    Sd3_2_SD s j = (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w)) := rfl
def Sd3_2_htT : Nat → Nat → List Nat
  | 4, 0 => [3626901715]
  | _, _ => []
def Sd3_2_htAt (s i : Nat) : Nat := (Sd3_2_htT s (i / 64)).getD (i % 64) 0
def Sd3_2_idxH (s h : Nat) : Nat := bsr (Sd3_2_htAt s) h 20 0 (Sd3_2_NN s)
def Sd3_2_idx (s : Nat) (zs : List Nat) : Nat := Sd3_2_idxH s (hk 0 zs)
def Sd3_2_CN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd3_2_chT : Nat → Nat → List Nat
  | 3, 0 => [3626901715]
  | _, _ => []
def Sd3_2_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0)]
  | _, _ => []
def Sd3_2_chAt (s i : Nat) : Nat := (Sd3_2_chT s (i / 64)).getD (i % 64) 0
def Sd3_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd3_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_2_cidxH (s h : Nat) : Nat := bsr (Sd3_2_chAt s) h 20 0 (Sd3_2_CN s)
def Sd3_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_2 roots_d7_2 3 s ws hint
  | _ => false
def Sd3_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd3_2_cidxH s h
  decide (i < Sd3_2_CN s) && (Sd3_2_chAt s i == h) && Sd3_2_checkCutByIdx s ws (Sd3_2_cvAt s i)
def Sd3_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_2_cutHitH s (hk 0 ws) ws
theorem Sd3_2_cutHitH_sound {u ys} (h : Sd3_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := by
  unfold Sd3_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd3_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · contradiction
theorem Sd3_2_cutHit_sound {u ys} (h : Sd3_2_cutHit u ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := Sd3_2_cutHitH_sound h
def Sd3_2_ori (zs : List Nat) : List Nat := zs
theorem Sd3_2_ori_ok {u ys} (h : RunD dom_d3_2 Sd3_2_goalM u ys) : RunD dom_d3_2 Sd3_2_goalM u (Sd3_2_ori ys) := h
def Sd3_2_Z (s : Nat) := bar dom_d3_2 Sd3_2_goalM Sd3_2_pairsG Sd3_2_r1sG Sd3_2_r2sG Sd3_2_mpG Sd3_2_SD Sd3_2_SS Sd3_2_NN Sd3_2_htAt Sd3_2_idxH Sd3_2_ori 0 Sd3_2_pool6G Sd3_2_cutHitH s
theorem Sd3_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 0 i = true := by omega
theorem Sd3_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 1 i = true := by omega
theorem Sd3_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 2 i = true := by omega
theorem Sd3_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 4) 1 0 = true)
theorem Sd3_2_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd3_2_NN s, Sd3_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z4 i (Nat.zero_le i) hi
def Sd3_2_RootG (s : Nat) : Bool :=
  scr dom_d3_2 Sd3_2_goalM s Sd3_2_pool6G Sd3_2_xsM || Sd3_2_cutHit s (Sd3_2_ori Sd3_2_xsM) || found Sd3_2_SS Sd3_2_NN Sd3_2_idx s (Sd3_2_ori Sd3_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_rootChecked : span Sd3_2_RootG 2 3 = true := by decide +kernel
theorem Sd3_2_proper_failG : ∀ zs ∈ Sd3_2_xsM.sublists, zs ≠ Sd3_2_xsM → unorientedCov Sd3_2_pairsG zs = false := by decide +kernel
theorem Sd3_2_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d3_2 Sd3_2_goalM s Sd3_2_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_2_rootChecked s hmin (by omega)
  unfold Sd3_2_RootG at hr
  rw [scr_no Sd3_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_2_cutHit_sound hcut (Sd3_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_2_SD_eq (by decide +kernel) Sd3_2_ori_ok Sd3_2_cutHitH_sound Sd3_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_2_ori_ok h))
theorem Sd3_2_noCircuit : Lower dom_d3_2 roots_d3_2 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d3_2 goalT := by
    have h0 : isConstB dom_d3_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd3_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd3_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd3_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd3_2_xsM
  · subst heq; exact Sd3_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd3_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd3_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 5 := Sd3_2_noCircuit

def dom_d17_0 : Nat := 93823560602965
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(93458488382720, 6, 14)] (by decide +kernel) (by decide +kernel) low_d25_8

def dom_d5_4 : Nat := 5787213827046133840
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd5_4_pairsG : List (Nat × Nat) := [(14, 6), (14, 12), (30, 22), (30, 28), (44, 12), (44, 36), (46, 38), (52, 20), (52, 36), (54, 22), (54, 38), (60, 28)]
def Sd5_4_r1sG : List Nat := [14, 14, 30, 30, 44, 44, 46, 52, 52, 54, 54, 60]
def Sd5_4_r2sG : List Nat := [6, 12, 22, 28, 12, 36, 38, 20, 36, 22, 38, 28]
def Sd5_4_mpG : Nat := 2 ^ 12 - 1
def Sd5_4_pool6G : List Nat := []
def Sd5_4_xsM : List Nat := roots_d5_4.map (· &&& dom_d5_4)
def Sd5_4_goalM : Nat := goalT &&& dom_d5_4
def Sd5_4_NN : Nat → Nat
  | 4 => 1
  | _ => 0
def Sd5_4_dictT : Nat → List Nat
  | 0 => [4629771061636907072, 5764695485306654720, 5787125522518507520, 5787213825698693120]
  | _ => []
def Sd5_4_wireAt (i : Nat) : Nat := (Sd5_4_dictT (i / 64)).getD (i % 64) 0
def Sd5_4_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd5_4_SS (s j : Nat) : List Nat := ((Sd5_4_stT s (j / 64)).getD (j % 64) []).map Sd5_4_wireAt
def Sd5_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w))
theorem Sd5_4_SD_eq (s j : Nat) :
    Sd5_4_SD s j = (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w)) := rfl
def Sd5_4_htT : Nat → Nat → List Nat
  | 4, 0 => [3962386907]
  | _, _ => []
def Sd5_4_htAt (s i : Nat) : Nat := (Sd5_4_htT s (i / 64)).getD (i % 64) 0
def Sd5_4_idxH (s h : Nat) : Nat := bsr (Sd5_4_htAt s) h 20 0 (Sd5_4_NN s)
def Sd5_4_idx (s : Nat) (zs : List Nat) : Nat := Sd5_4_idxH s (hk 0 zs)
def Sd5_4_CN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd5_4_chT : Nat → Nat → List Nat
  | 3, 0 => [3962386907]
  | _, _ => []
def Sd5_4_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0)]
  | _, _ => []
def Sd5_4_chAt (s i : Nat) : Nat := (Sd5_4_chT s (i / 64)).getD (i % 64) 0
def Sd5_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd5_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_4_cidxH (s h : Nat) : Nat := bsr (Sd5_4_chAt s) h 20 0 (Sd5_4_CN s)
def Sd5_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_4 roots_d7_4 3 s ws hint
  | _ => false
def Sd5_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd5_4_cidxH s h
  decide (i < Sd5_4_CN s) && (Sd5_4_chAt s i == h) && Sd5_4_checkCutByIdx s ws (Sd5_4_cvAt s i)
def Sd5_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_4_cutHitH s (hk 0 ws) ws
theorem Sd5_4_cutHitH_sound {u ys} (h : Sd5_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := by
  unfold Sd5_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd5_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · contradiction
theorem Sd5_4_cutHit_sound {u ys} (h : Sd5_4_cutHit u ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := Sd5_4_cutHitH_sound h
def Sd5_4_ori (zs : List Nat) : List Nat := zs
theorem Sd5_4_ori_ok {u ys} (h : RunD dom_d5_4 Sd5_4_goalM u ys) : RunD dom_d5_4 Sd5_4_goalM u (Sd5_4_ori ys) := h
def Sd5_4_Z (s : Nat) := bar dom_d5_4 Sd5_4_goalM Sd5_4_pairsG Sd5_4_r1sG Sd5_4_r2sG Sd5_4_mpG Sd5_4_SD Sd5_4_SS Sd5_4_NN Sd5_4_htAt Sd5_4_idxH Sd5_4_ori 0 Sd5_4_pool6G Sd5_4_cutHitH s
theorem Sd5_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 0 i = true := by omega
theorem Sd5_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 1 i = true := by omega
theorem Sd5_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 2 i = true := by omega
theorem Sd5_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z4 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 4) 1 0 = true)
theorem Sd5_4_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd5_4_NN s, Sd5_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z4 i (Nat.zero_le i) hi
def Sd5_4_RootG (s : Nat) : Bool :=
  scr dom_d5_4 Sd5_4_goalM s Sd5_4_pool6G Sd5_4_xsM || Sd5_4_cutHit s (Sd5_4_ori Sd5_4_xsM) || found Sd5_4_SS Sd5_4_NN Sd5_4_idx s (Sd5_4_ori Sd5_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_rootChecked : span Sd5_4_RootG 2 3 = true := by decide +kernel
theorem Sd5_4_proper_failG : ∀ zs ∈ Sd5_4_xsM.sublists, zs ≠ Sd5_4_xsM → unorientedCov Sd5_4_pairsG zs = false := by decide +kernel
theorem Sd5_4_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d5_4 Sd5_4_goalM s Sd5_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_4_rootChecked s hmin (by omega)
  unfold Sd5_4_RootG at hr
  rw [scr_no Sd5_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_4_cutHit_sound hcut (Sd5_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_4_SD_eq (by decide +kernel) Sd5_4_ori_ok Sd5_4_cutHitH_sound Sd5_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_4_ori_ok h))
theorem Sd5_4_noCircuit : Lower dom_d5_4 roots_d5_4 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_4 goalT := by
    have h0 : isConstB dom_d5_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd5_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd5_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd5_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd5_4_xsM
  · subst heq; exact Sd5_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd5_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd5_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 5 := Sd5_4_noCircuit

def dom_d1_0 : Nat := 6148914691236517205
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (14, 12), (30, 22), (30, 26), (30, 28), (42, 10), (42, 34), (42, 40), (44, 12), (44, 36), (44, 40), (46, 38), (48, 16), (48, 32), (50, 18), (50, 34), (52, 20), (52, 36), (54, 22), (54, 38), (56, 24), (56, 40), (58, 26), (60, 28)]
def Sd1_0_r1sG : List Nat := [14, 14, 14, 30, 30, 30, 42, 42, 42, 44, 44, 44, 46, 48, 48, 50, 50, 52, 52, 54, 54, 56, 56, 58, 60]
def Sd1_0_r2sG : List Nat := [6, 10, 12, 22, 26, 28, 10, 34, 40, 12, 36, 40, 38, 16, 32, 18, 34, 20, 36, 22, 38, 24, 40, 26, 28]
def Sd1_0_mpG : Nat := 2 ^ 25 - 1
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [361700864190383365, 1229782938247303441, 6124988953138320640, 6148820867675914240, 6148914689804861440, 1431655765, 5787213827046133840, 4919131752989213764, 6148820867675936085, 4629771061636907072, 4919131751843889152, 5787213825698693120]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4], [5, 1, 6, 2, 3], [7, 6, 2, 8, 4], [5, 0, 7, 2, 3], [5, 7, 6, 2, 8]]
  | 6, 0 => [[9, 7, 6, 2, 3, 4], [1, 6, 2, 3, 4], [5, 7, 6, 2, 3, 4], [0, 7, 2, 3, 4], [5, 7, 6, 2, 3], [10, 7, 6, 2, 3, 4], [7, 11, 6, 2, 3, 4]]
  | 7, 0 => [[7, 6, 2, 3, 4]]
  | _, _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htT : Nat → Nat → List Nat
  | 5, 0 => [990762821, 1248911296, 1359955566, 1428216761, 4244942083]
  | 6, 0 => [693630919, 2658892075, 2766524332, 2838197540, 3096346015, 4019476308, 4179729357]
  | 7, 0 => [211359498]
  | _, _ => []
def Sd1_0_htAt (s i : Nat) : Nat := (Sd1_0_htT s (i / 64)).getD (i % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := bsr (Sd1_0_htAt s) h 20 0 (Sd1_0_NN s)
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_CN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 27
  | _ => 0
def Sd1_0_chT : Nat → Nat → List Nat
  | 4, 0 => [211359498]
  | 5, 0 => [211359498, 397825518, 577130983, 699548953, 835279458, 1221355826, 1284758427, 2479164732, 2664002310, 2887778226, 2916618672, 3067083691, 3196434904, 3222860843, 3325232166, 3402166308, 3660314783, 3837789963, 3954113144, 4052617204, 4095938438]
  | 6, 0 => [31632155, 33223995, 36129960, 211359498, 313336453, 439932948, 440245649, 548930875, 775328266, 1054871952, 1210951921, 1249222276, 1250328840, 1597159262, 1634391757, 2099447743, 2170139945, 2245260237, 2617809216, 2719154247, 2965534095, 3119901838, 3362977256, 3508705863, 3916095466, 4097355982, 4251811090]
  | _, _ => []
def Sd1_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 0)]
  | 5, 0 => [(0, 0), (8450, 0), (24834, 0), (24832, 0), (57602, 0), (8448, 0), (1, 0), (8448, 0), (1, 0), (8448, 0), (57600, 0), (24832, 0), (1, 0), (8450, 0), (57600, 0), (24834, 0), (57602, 0), (24832, 0), (3, 0), (3, 0), (57600, 0)]
  | 6, 0 => [(0, 0), (1, 0), (3, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (2, 0), (1, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (2, 0), (0, 0), (2, 0), (2, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (2, 0), (0, 0), (2, 0)]
  | _, _ => []
def Sd1_0_chAt (s i : Nat) : Nat := (Sd1_0_chT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd1_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_cidxH (s h : Nat) : Nat := bsr (Sd1_0_chAt s) h 20 0 (Sd1_0_CN s)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 1 => checkCutEntry dom_d3_2 roots_d3_2 5 s ws hint
  | 2 => checkCutEntry dom_d17_0 roots_d17_0 6 s ws hint
  | 3 => checkCutEntry dom_d5_4 roots_d5_4 5 s ws hint
  | _ => false
def Sd1_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd1_0_cidxH s h
  decide (i < Sd1_0_CN s) && (Sd1_0_chAt s i == h) && Sd1_0_checkCutByIdx s ws (Sd1_0_cvAt s i)
def Sd1_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_0_cutHitH s (hk 0 ws) ws
theorem Sd1_0_cutHitH_sound {u ys} (h : Sd1_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := by
  unfold Sd1_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd1_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_ori (zs : List Nat) : List Nat := zs
theorem Sd1_0_ori_ok {u ys} (h : RunD dom_d1_0 Sd1_0_goalM u ys) : RunD dom_d1_0 Sd1_0_goalM u (Sd1_0_ori ys) := h
def Sd1_0_Z (s : Nat) := bar dom_d1_0 Sd1_0_goalM Sd1_0_pairsG Sd1_0_r1sG Sd1_0_r2sG Sd1_0_mpG Sd1_0_SD Sd1_0_SS Sd1_0_NN Sd1_0_htAt Sd1_0_idxH Sd1_0_ori 0 Sd1_0_pool6G Sd1_0_cutHitH s
theorem Sd1_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 0 i = true := by omega
theorem Sd1_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 1 i = true := by omega
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 2 i = true := by omega
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 3 i = true := by omega
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd1_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 7 → Sd1_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 7) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z7 i (Nat.zero_le i) hi
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 4 4 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d1_0 goalT := by
    have h0 : isConstB dom_d1_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd1_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd1_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd1_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd1_0_xsM
  · subst heq; exact Sd1_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd1_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd1_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 := Sd1_0_noCircuit

def dom_d4_4 : Nat := 17361641481138401520
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13889313184910721216, 12, 14)] (by decide +kernel) (by decide +kernel) low_d6_4

def dom_d9_9 : Nat := 12249977906276641280
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9799982325021313024, 13, 15)] (by decide +kernel) (by decide +kernel) low_d11_9

def dom_d8_8 : Nat := 18374966859414961920
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd8_8_pairsG : List (Nat × Nat) := [(14, 10), (14, 12), (15, 11), (15, 13), (29, 13), (29, 25), (29, 28), (30, 26), (30, 28), (31, 27), (42, 10), (42, 40), (43, 11), (43, 41), (44, 12), (44, 40), (45, 13), (45, 41), (56, 24), (56, 40), (57, 25), (57, 41), (58, 26), (59, 27), (60, 28)]
def Sd8_8_r1sG : List Nat := [14, 14, 15, 15, 29, 29, 29, 30, 30, 31, 42, 42, 43, 43, 44, 44, 45, 45, 56, 56, 57, 57, 58, 59, 60]
def Sd8_8_r2sG : List Nat := [10, 12, 11, 13, 13, 25, 28, 26, 28, 27, 10, 40, 11, 41, 12, 40, 13, 41, 24, 40, 25, 41, 26, 27, 28]
def Sd8_8_mpG : Nat := 2 ^ 25 - 1
def Sd8_8_pool6G : List Nat := []
def Sd8_8_xsM : List Nat := roots_d8_8.map (· &&& dom_d8_8)
def Sd8_8_goalM : Nat := goalT &&& dom_d8_8
def Sd8_8_NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def Sd8_8_dictT : Nat → List Nat
  | 0 => [12249977906276641280, 18158790777910643712, 18374686483949813760, 18374966859163299840, 14699973487531969536, 17294086455919964160, 18374950366740480000, 18374966855136706560, 4278255360, 1080880403494997760, 17294086451893370880]
  | _ => []
def Sd8_8_wireAt (i : Nat) : Nat := (Sd8_8_dictT (i / 64)).getD (i % 64) 0
def Sd8_8_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3]]
  | 5, 0 => [[0, 4, 5, 6, 7], [8, 9, 0, 4, 2], [0, 4, 10, 2, 3], [0, 5, 1, 2, 7]]
  | 6, 0 => [[9, 0, 4, 5, 2, 7], [8, 0, 4, 5, 2], [0, 4, 5, 2, 7, 3], [8, 0, 4, 5, 2, 7], [0, 4, 10, 5, 2, 7], [9, 0, 4, 2, 7]]
  | 7, 0 => [[0, 4, 5, 2, 7]]
  | _, _ => []
def Sd8_8_SS (s j : Nat) : List Nat := ((Sd8_8_stT s (j / 64)).getD (j % 64) []).map Sd8_8_wireAt
def Sd8_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w))
theorem Sd8_8_SD_eq (s j : Nat) :
    Sd8_8_SD s j = (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w)) := rfl
def Sd8_8_htT : Nat → Nat → List Nat
  | 4, 0 => [2780908631]
  | 5, 0 => [1601919135, 1902905104, 2805981700, 3438272287]
  | 6, 0 => [1199577552, 1610155192, 1817643917, 3178335125, 3463345356, 3934623945]
  | 7, 0 => [3641874033]
  | _, _ => []
def Sd8_8_htAt (s i : Nat) : Nat := (Sd8_8_htT s (i / 64)).getD (i % 64) 0
def Sd8_8_idxH (s h : Nat) : Nat := bsr (Sd8_8_htAt s) h 20 0 (Sd8_8_NN s)
def Sd8_8_idx (s : Nat) (zs : List Nat) : Nat := Sd8_8_idxH s (hk 0 zs)
def Sd8_8_CN : Nat → Nat
  | 4 => 1
  | 5 => 25
  | 6 => 30
  | _ => 0
def Sd8_8_chT : Nat → Nat → List Nat
  | 4, 0 => [3641874033]
  | 5, 0 => [103959945, 190783031, 301334198, 406875384, 676354497, 974491334, 1124025848, 1258826889, 1267241246, 1401202142, 1545679661, 1777629735, 1929607989, 1997706895, 2074458488, 2161281574, 2271832741, 2377373927, 3094524391, 3229325432, 3371700685, 3577398502, 3641874033, 3900106532, 4200710425]
  | 6, 0 => [8584286, 114125472, 224844199, 262451124, 324960492, 435511659, 512519158, 541052845, 831275936, 966076977, 974603850, 1108452230, 1217998199, 1258203309, 1267247362, 1272799952, 1308530653, 1535379603, 1582067866, 1597500294, 1636858077, 1852406061, 1857427694, 1925779092, 1938053109, 2427329754, 2731770376, 3641874033, 4106177329, 4193000415]
  | _, _ => []
def Sd8_8_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 0)]
  | 5, 0 => [(24835, 0), (24832, 0), (24832, 0), (24832, 0), (2, 0), (1, 0), (24833, 0), (24834, 0), (24833, 0), (24833, 0), (57600, 0), (3, 0), (24834, 0), (1, 0), (41219, 0), (57600, 0), (57600, 0), (57600, 0), (57601, 0), (57602, 0), (57601, 0), (0, 0), (0, 0), (57602, 0), (0, 0)]
  | 6, 0 => [(0, 0), (0, 0), (3, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (2, 0), (3, 0), (1, 0), (0, 0), (0, 0), (2, 0), (2, 0), (3, 0), (0, 0), (2, 0), (0, 0), (2, 0), (0, 0), (2, 0), (2, 0), (3, 0), (2, 0), (3, 0), (0, 0), (3, 0), (0, 0)]
  | _, _ => []
def Sd8_8_chAt (s i : Nat) : Nat := (Sd8_8_chT s (i / 64)).getD (i % 64) 0
def Sd8_8_cvAt (s i : Nat) : Nat :=
  let e := (Sd8_8_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_8_cidxH (s h : Nat) : Nat := bsr (Sd8_8_chAt s) h 20 0 (Sd8_8_CN s)
def Sd8_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 1 => checkCutEntry dom_d9_9 roots_d9_9 6 s ws hint
  | 2 => checkCutEntry dom_d10_8 roots_d10_8 6 s ws hint
  | 3 => checkCutEntry dom_d25_8 roots_d25_8 5 s ws hint
  | _ => false
def Sd8_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd8_8_cidxH s h
  decide (i < Sd8_8_CN s) && (Sd8_8_chAt s i == h) && Sd8_8_checkCutByIdx s ws (Sd8_8_cvAt s i)
def Sd8_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_8_cutHitH s (hk 0 ws) ws
theorem Sd8_8_cutHitH_sound {u ys} (h : Sd8_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := by
  unfold Sd8_8_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd8_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_8 _ hc
  · contradiction
theorem Sd8_8_cutHit_sound {u ys} (h : Sd8_8_cutHit u ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := Sd8_8_cutHitH_sound h
def Sd8_8_ori (zs : List Nat) : List Nat := zs
theorem Sd8_8_ori_ok {u ys} (h : RunD dom_d8_8 Sd8_8_goalM u ys) : RunD dom_d8_8 Sd8_8_goalM u (Sd8_8_ori ys) := h
def Sd8_8_Z (s : Nat) := bar dom_d8_8 Sd8_8_goalM Sd8_8_pairsG Sd8_8_r1sG Sd8_8_r2sG Sd8_8_mpG Sd8_8_SD Sd8_8_SS Sd8_8_NN Sd8_8_htAt Sd8_8_idxH Sd8_8_ori 0 Sd8_8_pool6G Sd8_8_cutHitH s
theorem Sd8_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 0 i = true := by omega
theorem Sd8_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 1 i = true := by omega
theorem Sd8_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 2 i = true := by omega
theorem Sd8_8_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z4 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z5 : ∀ i, 0 ≤ i → i < 4 → Sd8_8_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z6 : ∀ i, 0 ≤ i → i < 6 → Sd8_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z7 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 7) 1 0 = true)
theorem Sd8_8_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd8_8_NN s, Sd8_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z7 i (Nat.zero_le i) hi
def Sd8_8_RootG (s : Nat) : Bool :=
  scr dom_d8_8 Sd8_8_goalM s Sd8_8_pool6G Sd8_8_xsM || Sd8_8_cutHit s (Sd8_8_ori Sd8_8_xsM) || found Sd8_8_SS Sd8_8_NN Sd8_8_idx s (Sd8_8_ori Sd8_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_rootChecked : span Sd8_8_RootG 4 4 = true := by decide +kernel
theorem Sd8_8_proper_failG : ∀ zs ∈ Sd8_8_xsM.sublists, zs ≠ Sd8_8_xsM → unorientedCov Sd8_8_pairsG zs = false := by decide +kernel
theorem Sd8_8_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d8_8 Sd8_8_goalM s Sd8_8_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_8_rootChecked s hmin (by omega)
  unfold Sd8_8_RootG at hr
  rw [scr_no Sd8_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_8_cutHit_sound hcut (Sd8_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_8_SD_eq (by decide +kernel) Sd8_8_ori_ok Sd8_8_cutHitH_sound Sd8_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_8_ori_ok h))
theorem Sd8_8_noCircuit : Lower dom_d8_8 roots_d8_8 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d8_8 goalT := by
    have h0 : isConstB dom_d8_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd8_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd8_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd8_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd8_8_xsM
  · subst heq; exact Sd8_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd8_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd8_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 8 := Sd8_8_noCircuit

def dom_d31_13 : Nat := 35184372097024
def roots_d31_13 : List Nat := [xs256.getD 5 0]

def Sd31_13_pairsG : List (Nat × Nat) := [(45, 13)]
def Sd31_13_r1sG : List Nat := [45]
def Sd31_13_r2sG : List Nat := [13]
def Sd31_13_mpG : Nat := 2 ^ 1 - 1
def Sd31_13_pool6G : List Nat := []
def Sd31_13_xsM : List Nat := roots_d31_13.map (· &&& dom_d31_13)
def Sd31_13_goalM : Nat := goalT &&& dom_d31_13
def Sd31_13_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_13_dictT : Nat → List Nat
  | 0 => [35184372088832]
  | _ => []
def Sd31_13_wireAt (i : Nat) : Nat := (Sd31_13_dictT (i / 64)).getD (i % 64) 0
def Sd31_13_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_13_SS (s j : Nat) : List Nat := ((Sd31_13_stT s (j / 64)).getD (j % 64) []).map Sd31_13_wireAt
def Sd31_13_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_13_SS s j).map (fun w => (w, projBit Sd31_13_r1sG w, projBit Sd31_13_r2sG w))
theorem Sd31_13_SD_eq (s j : Nat) :
    Sd31_13_SD s j = (Sd31_13_SS s j).map (fun w => (w, projBit Sd31_13_r1sG w, projBit Sd31_13_r2sG w)) := rfl
def Sd31_13_htT : Nat → Nat → List Nat
  | 0, 0 => [663873092]
  | _, _ => []
def Sd31_13_htAt (s i : Nat) : Nat := (Sd31_13_htT s (i / 64)).getD (i % 64) 0
def Sd31_13_idxH (s h : Nat) : Nat := bsr (Sd31_13_htAt s) h 20 0 (Sd31_13_NN s)
def Sd31_13_idx (s : Nat) (zs : List Nat) : Nat := Sd31_13_idxH s (hk 0 zs)
def Sd31_13_CN : Nat → Nat
  | _ => 0
def Sd31_13_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_13_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_13_chAt (s i : Nat) : Nat := (Sd31_13_chT s (i / 64)).getD (i % 64) 0
def Sd31_13_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_13_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_13_cidxH (s h : Nat) : Nat := bsr (Sd31_13_chAt s) h 20 0 (Sd31_13_CN s)
def Sd31_13_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_13_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_13_cidxH s h
  decide (i < Sd31_13_CN s) && (Sd31_13_chAt s i == h) && Sd31_13_checkCutByIdx s ws (Sd31_13_cvAt s i)
def Sd31_13_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_13_cutHitH s (hk 0 ws) ws
theorem Sd31_13_cutHitH_sound {u ys} (h : Sd31_13_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_13 Sd31_13_goalM u ys := by
  unfold Sd31_13_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_13_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_13_cutHit_sound {u ys} (h : Sd31_13_cutHit u ys = true) : ¬ RunD dom_d31_13 Sd31_13_goalM u ys := Sd31_13_cutHitH_sound h
def Sd31_13_ori (zs : List Nat) : List Nat := zs
theorem Sd31_13_ori_ok {u ys} (h : RunD dom_d31_13 Sd31_13_goalM u ys) : RunD dom_d31_13 Sd31_13_goalM u (Sd31_13_ori ys) := h
def Sd31_13_Z (s : Nat) := bar dom_d31_13 Sd31_13_goalM Sd31_13_pairsG Sd31_13_r1sG Sd31_13_r2sG Sd31_13_mpG Sd31_13_SD Sd31_13_SS Sd31_13_NN Sd31_13_htAt Sd31_13_idxH Sd31_13_ori 0 Sd31_13_pool6G Sd31_13_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_13_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_13_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_13_Z 0) 1 0 = true)
theorem Sd31_13_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_13_NN s, Sd31_13_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_13_z0 i (Nat.zero_le i) hi
def Sd31_13_RootG (s : Nat) : Bool :=
  scr dom_d31_13 Sd31_13_goalM s Sd31_13_pool6G Sd31_13_xsM || Sd31_13_cutHit s (Sd31_13_ori Sd31_13_xsM) || found Sd31_13_SS Sd31_13_NN Sd31_13_idx s (Sd31_13_ori Sd31_13_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_13_rootChecked : span Sd31_13_RootG 1 0 = true := by decide +kernel
theorem Sd31_13_proper_failG : ∀ zs ∈ Sd31_13_xsM.sublists, zs ≠ Sd31_13_xsM → unorientedCov Sd31_13_pairsG zs = false := by decide +kernel
theorem Sd31_13_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_13 Sd31_13_goalM s Sd31_13_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_13_rootChecked s hmin (by omega)
  unfold Sd31_13_RootG at hr
  rw [scr_no Sd31_13_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_13_cutHit_sound hcut (Sd31_13_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_13_SD_eq (by decide +kernel) Sd31_13_ori_ok Sd31_13_cutHitH_sound Sd31_13_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_13_ori_ok h))
theorem Sd31_13_noCircuit : Lower dom_d31_13 roots_d31_13 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_13 goalT := by
    have h0 : isConstB dom_d31_13 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_13_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_13_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_13_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_13_xsM
  · subst heq; exact Sd31_13_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_13_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_13_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_13 : Lower dom_d31_13 roots_d31_13 goalT 1 := Sd31_13_noCircuit

def dom_d27_9 : Nat := 37383395353088
def roots_d27_9 : List Nat := [xs256.getD 2 0, xs256.getD 5 0]

theorem low_d27_9 : Lower dom_d27_9 roots_d27_9 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(35184372097024, 41, 45)] (by decide +kernel) (by decide +kernel) low_d31_13

def dom_d25_9 : Nat := 186916976765440
def roots_d25_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def Sd25_9_pairsG : List (Nat × Nat) := [(15, 11), (15, 13), (43, 11), (43, 41), (45, 13), (45, 41)]
def Sd25_9_r1sG : List Nat := [15, 15, 43, 43, 45, 45]
def Sd25_9_r2sG : List Nat := [11, 13, 11, 41, 13, 41]
def Sd25_9_mpG : Nat := 2 ^ 6 - 1
def Sd25_9_pool6G : List Nat := []
def Sd25_9_xsM : List Nat := roots_d25_9.map (· &&& dom_d25_9)
def Sd25_9_goalM : Nat := goalT &&& dom_d25_9
def Sd25_9_NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def Sd25_9_dictT : Nat → List Nat
  | 0 => [37383395353088, 175921860485120, 186916976721920, 149533581412352, 10995116280320, 43520]
  | _ => []
def Sd25_9_wireAt (i : Nat) : Nat := (Sd25_9_dictT (i / 64)).getD (i % 64) 0
def Sd25_9_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2], [3, 1, 2], [4, 3, 2], [5, 3, 1]]
  | 4, 0 => [[3, 1, 2]]
  | _, _ => []
def Sd25_9_SS (s j : Nat) : List Nat := ((Sd25_9_stT s (j / 64)).getD (j % 64) []).map Sd25_9_wireAt
def Sd25_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_9_SS s j).map (fun w => (w, projBit Sd25_9_r1sG w, projBit Sd25_9_r2sG w))
theorem Sd25_9_SD_eq (s j : Nat) :
    Sd25_9_SD s j = (Sd25_9_SS s j).map (fun w => (w, projBit Sd25_9_r1sG w, projBit Sd25_9_r2sG w)) := rfl
def Sd25_9_htT : Nat → Nat → List Nat
  | 3, 0 => [1444912698, 1908864352, 2115226052, 3929735915]
  | 4, 0 => [1908864352]
  | _, _ => []
def Sd25_9_htAt (s i : Nat) : Nat := (Sd25_9_htT s (i / 64)).getD (i % 64) 0
def Sd25_9_idxH (s h : Nat) : Nat := bsr (Sd25_9_htAt s) h 20 0 (Sd25_9_NN s)
def Sd25_9_idx (s : Nat) (zs : List Nat) : Nat := Sd25_9_idxH s (hk 0 zs)
def Sd25_9_CN : Nat → Nat
  | 2 => 1
  | _ => 0
def Sd25_9_chT : Nat → Nat → List Nat
  | 2, 0 => [1908864352]
  | _, _ => []
def Sd25_9_cvT : Nat → Nat → List (Nat × Nat)
  | 2, 0 => [(0, 0)]
  | _, _ => []
def Sd25_9_chAt (s i : Nat) : Nat := (Sd25_9_chT s (i / 64)).getD (i % 64) 0
def Sd25_9_cvAt (s i : Nat) : Nat :=
  let e := (Sd25_9_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_9_cidxH (s h : Nat) : Nat := bsr (Sd25_9_chAt s) h 20 0 (Sd25_9_CN s)
def Sd25_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d27_9 roots_d27_9 2 s ws hint
  | _ => false
def Sd25_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd25_9_cidxH s h
  decide (i < Sd25_9_CN s) && (Sd25_9_chAt s i == h) && Sd25_9_checkCutByIdx s ws (Sd25_9_cvAt s i)
def Sd25_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_9_cutHitH s (hk 0 ws) ws
theorem Sd25_9_cutHitH_sound {u ys} (h : Sd25_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_9 Sd25_9_goalM u ys := by
  unfold Sd25_9_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd25_9_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_9 _ hc
  · contradiction
theorem Sd25_9_cutHit_sound {u ys} (h : Sd25_9_cutHit u ys = true) : ¬ RunD dom_d25_9 Sd25_9_goalM u ys := Sd25_9_cutHitH_sound h
def Sd25_9_ori (zs : List Nat) : List Nat := zs
theorem Sd25_9_ori_ok {u ys} (h : RunD dom_d25_9 Sd25_9_goalM u ys) : RunD dom_d25_9 Sd25_9_goalM u (Sd25_9_ori ys) := h
def Sd25_9_Z (s : Nat) := bar dom_d25_9 Sd25_9_goalM Sd25_9_pairsG Sd25_9_r1sG Sd25_9_r2sG Sd25_9_mpG Sd25_9_SD Sd25_9_SS Sd25_9_NN Sd25_9_htAt Sd25_9_idxH Sd25_9_ori 0 Sd25_9_pool6G Sd25_9_cutHitH s
theorem Sd25_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_9_Z 0 i = true := by omega
theorem Sd25_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_9_Z 1 i = true := by omega
theorem Sd25_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_9_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_9_z3 : ∀ i, 0 ≤ i → i < 4 → Sd25_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_9_Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_9_z4 : ∀ i, 0 ≤ i → i < 1 → Sd25_9_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd25_9_Z 4) 1 0 = true)
theorem Sd25_9_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd25_9_NN s, Sd25_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_9_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_9_z4 i (Nat.zero_le i) hi
def Sd25_9_RootG (s : Nat) : Bool :=
  scr dom_d25_9 Sd25_9_goalM s Sd25_9_pool6G Sd25_9_xsM || Sd25_9_cutHit s (Sd25_9_ori Sd25_9_xsM) || found Sd25_9_SS Sd25_9_NN Sd25_9_idx s (Sd25_9_ori Sd25_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_9_rootChecked : span Sd25_9_RootG 3 2 = true := by decide +kernel
theorem Sd25_9_proper_failG : ∀ zs ∈ Sd25_9_xsM.sublists, zs ≠ Sd25_9_xsM → unorientedCov Sd25_9_pairsG zs = false := by decide +kernel
theorem Sd25_9_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d25_9 Sd25_9_goalM s Sd25_9_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_9_rootChecked s hmin (by omega)
  unfold Sd25_9_RootG at hr
  rw [scr_no Sd25_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_9_cutHit_sound hcut (Sd25_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_9_SD_eq (by decide +kernel) Sd25_9_ori_ok Sd25_9_cutHitH_sound Sd25_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_9_ori_ok h))
theorem Sd25_9_noCircuit : Lower dom_d25_9 roots_d25_9 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d25_9 goalT := by
    have h0 : isConstB dom_d25_9 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd25_9_xsM ∧ ws.Perm zs := by
    refine ⟨Sd25_9_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd25_9_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd25_9_xsM
  · subst heq; exact Sd25_9_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd25_9_pairsG (by decide +kernel) hrun'
    have hbad := Sd25_9_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d25_9 : Lower dom_d25_9 roots_d25_9 goalT 5 := Sd25_9_noCircuit

def dom_d17_1 : Nat := 187647121205930
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(186916976765440, 7, 15)] (by decide +kernel) (by decide +kernel) low_d25_9

def dom_d31_10 : Nat := 4398046512128
def roots_d31_10 : List Nat := [xs256.getD 5 0]

def Sd31_10_pairsG : List (Nat × Nat) := [(42, 10)]
def Sd31_10_r1sG : List Nat := [42]
def Sd31_10_r2sG : List Nat := [10]
def Sd31_10_mpG : Nat := 2 ^ 1 - 1
def Sd31_10_pool6G : List Nat := []
def Sd31_10_xsM : List Nat := roots_d31_10.map (· &&& dom_d31_10)
def Sd31_10_goalM : Nat := goalT &&& dom_d31_10
def Sd31_10_NN : Nat → Nat
  | 0 => 1
  | _ => 0
def Sd31_10_dictT : Nat → List Nat
  | 0 => [4398046511104]
  | _ => []
def Sd31_10_wireAt (i : Nat) : Nat := (Sd31_10_dictT (i / 64)).getD (i % 64) 0
def Sd31_10_stT : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | _, _ => []
def Sd31_10_SS (s j : Nat) : List Nat := ((Sd31_10_stT s (j / 64)).getD (j % 64) []).map Sd31_10_wireAt
def Sd31_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd31_10_SS s j).map (fun w => (w, projBit Sd31_10_r1sG w, projBit Sd31_10_r2sG w))
theorem Sd31_10_SD_eq (s j : Nat) :
    Sd31_10_SD s j = (Sd31_10_SS s j).map (fun w => (w, projBit Sd31_10_r1sG w, projBit Sd31_10_r2sG w)) := rfl
def Sd31_10_htT : Nat → Nat → List Nat
  | 0, 0 => [510688160]
  | _, _ => []
def Sd31_10_htAt (s i : Nat) : Nat := (Sd31_10_htT s (i / 64)).getD (i % 64) 0
def Sd31_10_idxH (s h : Nat) : Nat := bsr (Sd31_10_htAt s) h 20 0 (Sd31_10_NN s)
def Sd31_10_idx (s : Nat) (zs : List Nat) : Nat := Sd31_10_idxH s (hk 0 zs)
def Sd31_10_CN : Nat → Nat
  | _ => 0
def Sd31_10_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd31_10_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd31_10_chAt (s i : Nat) : Nat := (Sd31_10_chT s (i / 64)).getD (i % 64) 0
def Sd31_10_cvAt (s i : Nat) : Nat :=
  let e := (Sd31_10_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd31_10_cidxH (s h : Nat) : Nat := bsr (Sd31_10_chAt s) h 20 0 (Sd31_10_CN s)
def Sd31_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd31_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd31_10_cidxH s h
  decide (i < Sd31_10_CN s) && (Sd31_10_chAt s i == h) && Sd31_10_checkCutByIdx s ws (Sd31_10_cvAt s i)
def Sd31_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd31_10_cutHitH s (hk 0 ws) ws
theorem Sd31_10_cutHitH_sound {u ys} (h : Sd31_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d31_10 Sd31_10_goalM u ys := by
  unfold Sd31_10_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd31_10_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd31_10_cutHit_sound {u ys} (h : Sd31_10_cutHit u ys = true) : ¬ RunD dom_d31_10 Sd31_10_goalM u ys := Sd31_10_cutHitH_sound h
def Sd31_10_ori (zs : List Nat) : List Nat := zs
theorem Sd31_10_ori_ok {u ys} (h : RunD dom_d31_10 Sd31_10_goalM u ys) : RunD dom_d31_10 Sd31_10_goalM u (Sd31_10_ori ys) := h
def Sd31_10_Z (s : Nat) := bar dom_d31_10 Sd31_10_goalM Sd31_10_pairsG Sd31_10_r1sG Sd31_10_r2sG Sd31_10_mpG Sd31_10_SD Sd31_10_SS Sd31_10_NN Sd31_10_htAt Sd31_10_idxH Sd31_10_ori 0 Sd31_10_pool6G Sd31_10_cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_10_z0 : ∀ i, 0 ≤ i → i < 1 → Sd31_10_Z 0 i = true :=
  span_ok (by decide +kernel : span (Sd31_10_Z 0) 1 0 = true)
theorem Sd31_10_checked (s : Nat) (hs : s ≤ 0) : ∀ i < Sd31_10_NN s, Sd31_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd31_10_z0 i (Nat.zero_le i) hi
def Sd31_10_RootG (s : Nat) : Bool :=
  scr dom_d31_10 Sd31_10_goalM s Sd31_10_pool6G Sd31_10_xsM || Sd31_10_cutHit s (Sd31_10_ori Sd31_10_xsM) || found Sd31_10_SS Sd31_10_NN Sd31_10_idx s (Sd31_10_ori Sd31_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd31_10_rootChecked : span Sd31_10_RootG 1 0 = true := by decide +kernel
theorem Sd31_10_proper_failG : ∀ zs ∈ Sd31_10_xsM.sublists, zs ≠ Sd31_10_xsM → unorientedCov Sd31_10_pairsG zs = false := by decide +kernel
theorem Sd31_10_noRunFull (s : Nat) (hs : s ≤ 0) (h : RunD dom_d31_10 Sd31_10_goalM s Sd31_10_xsM) : False := by
  have hmin : 0 ≤ s := by
    have hl := run_len h; change 1 ≤ s + 1 at hl; omega
  have hr := span_ok Sd31_10_rootChecked s hmin (by omega)
  unfold Sd31_10_RootG at hr
  rw [scr_no Sd31_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd31_10_cutHit_sound hcut (Sd31_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd31_10_SD_eq (by decide +kernel) Sd31_10_ori_ok Sd31_10_cutHitH_sound Sd31_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd31_10_ori_ok h))
theorem Sd31_10_noCircuit : Lower dom_d31_10 roots_d31_10 goalT 1 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d31_10 goalT := by
    have h0 : isConstB dom_d31_10 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd31_10_xsM ∧ ws.Perm zs := by
    refine ⟨Sd31_10_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd31_10_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd31_10_xsM
  · subst heq; exact Sd31_10_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd31_10_pairsG (by decide +kernel) hrun'
    have hbad := Sd31_10_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d31_10 : Lower dom_d31_10 roots_d31_10 goalT 1 := Sd31_10_noCircuit

def dom_d23_2 : Nat := 4415226381316
def roots_d23_2 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d23_2 : Lower dom_d23_2 roots_d23_2 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4398046512128, 34, 42)] (by decide +kernel) (by decide +kernel) low_d31_10

def dom_d19_2 : Nat := 75058848482372
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(70643622101056, 10, 14)] (by decide +kernel) (by decide +kernel) low_d23_2

def dom_d18_2 : Nat := 225176545447116
def roots_d18_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd18_2_pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (15, 7), (15, 11), (35, 3), (35, 34), (39, 7), (39, 38), (42, 10), (42, 34), (43, 11), (46, 38)]
def Sd18_2_r1sG : List Nat := [14, 14, 15, 15, 35, 35, 39, 39, 42, 42, 43, 46]
def Sd18_2_r2sG : List Nat := [6, 10, 7, 11, 3, 34, 7, 38, 10, 34, 11, 38]
def Sd18_2_mpG : Nat := 2 ^ 12 - 1
def Sd18_2_pool6G : List Nat := []
def Sd18_2_xsM : List Nat := roots_d18_2.map (· &&& dom_d18_2)
def Sd18_2_goalM : Nat := goalT &&& dom_d18_2
def Sd18_2_NN : Nat → Nat
  | 4 => 1
  | _ => 0
def Sd18_2_dictT : Nat → List Nat
  | 0 => [150117696964744, 211930866303168, 224300372118528, 225176545394688]
  | _ => []
def Sd18_2_wireAt (i : Nat) : Nat := (Sd18_2_dictT (i / 64)).getD (i % 64) 0
def Sd18_2_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd18_2_SS (s j : Nat) : List Nat := ((Sd18_2_stT s (j / 64)).getD (j % 64) []).map Sd18_2_wireAt
def Sd18_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd18_2_SS s j).map (fun w => (w, projBit Sd18_2_r1sG w, projBit Sd18_2_r2sG w))
theorem Sd18_2_SD_eq (s j : Nat) :
    Sd18_2_SD s j = (Sd18_2_SS s j).map (fun w => (w, projBit Sd18_2_r1sG w, projBit Sd18_2_r2sG w)) := rfl
def Sd18_2_htT : Nat → Nat → List Nat
  | 4, 0 => [1050685270]
  | _, _ => []
def Sd18_2_htAt (s i : Nat) : Nat := (Sd18_2_htT s (i / 64)).getD (i % 64) 0
def Sd18_2_idxH (s h : Nat) : Nat := bsr (Sd18_2_htAt s) h 20 0 (Sd18_2_NN s)
def Sd18_2_idx (s : Nat) (zs : List Nat) : Nat := Sd18_2_idxH s (hk 0 zs)
def Sd18_2_CN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd18_2_chT : Nat → Nat → List Nat
  | 3, 0 => [1050685270]
  | _, _ => []
def Sd18_2_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0)]
  | _, _ => []
def Sd18_2_chAt (s i : Nat) : Nat := (Sd18_2_chT s (i / 64)).getD (i % 64) 0
def Sd18_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd18_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd18_2_cidxH (s h : Nat) : Nat := bsr (Sd18_2_chAt s) h 20 0 (Sd18_2_CN s)
def Sd18_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_2 roots_d19_2 3 s ws hint
  | _ => false
def Sd18_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd18_2_cidxH s h
  decide (i < Sd18_2_CN s) && (Sd18_2_chAt s i == h) && Sd18_2_checkCutByIdx s ws (Sd18_2_cvAt s i)
def Sd18_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd18_2_cutHitH s (hk 0 ws) ws
theorem Sd18_2_cutHitH_sound {u ys} (h : Sd18_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d18_2 Sd18_2_goalM u ys := by
  unfold Sd18_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd18_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · contradiction
theorem Sd18_2_cutHit_sound {u ys} (h : Sd18_2_cutHit u ys = true) : ¬ RunD dom_d18_2 Sd18_2_goalM u ys := Sd18_2_cutHitH_sound h
def Sd18_2_ori (zs : List Nat) : List Nat := zs
theorem Sd18_2_ori_ok {u ys} (h : RunD dom_d18_2 Sd18_2_goalM u ys) : RunD dom_d18_2 Sd18_2_goalM u (Sd18_2_ori ys) := h
def Sd18_2_Z (s : Nat) := bar dom_d18_2 Sd18_2_goalM Sd18_2_pairsG Sd18_2_r1sG Sd18_2_r2sG Sd18_2_mpG Sd18_2_SD Sd18_2_SS Sd18_2_NN Sd18_2_htAt Sd18_2_idxH Sd18_2_ori 0 Sd18_2_pool6G Sd18_2_cutHitH s
theorem Sd18_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd18_2_Z 0 i = true := by omega
theorem Sd18_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd18_2_Z 1 i = true := by omega
theorem Sd18_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd18_2_Z 2 i = true := by omega
theorem Sd18_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd18_2_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_2_z4 : ∀ i, 0 ≤ i → i < 1 → Sd18_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd18_2_Z 4) 1 0 = true)
theorem Sd18_2_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd18_2_NN s, Sd18_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd18_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_2_z4 i (Nat.zero_le i) hi
def Sd18_2_RootG (s : Nat) : Bool :=
  scr dom_d18_2 Sd18_2_goalM s Sd18_2_pool6G Sd18_2_xsM || Sd18_2_cutHit s (Sd18_2_ori Sd18_2_xsM) || found Sd18_2_SS Sd18_2_NN Sd18_2_idx s (Sd18_2_ori Sd18_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_2_rootChecked : span Sd18_2_RootG 2 3 = true := by decide +kernel
theorem Sd18_2_proper_failG : ∀ zs ∈ Sd18_2_xsM.sublists, zs ≠ Sd18_2_xsM → unorientedCov Sd18_2_pairsG zs = false := by decide +kernel
theorem Sd18_2_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d18_2 Sd18_2_goalM s Sd18_2_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd18_2_rootChecked s hmin (by omega)
  unfold Sd18_2_RootG at hr
  rw [scr_no Sd18_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd18_2_cutHit_sound hcut (Sd18_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd18_2_SD_eq (by decide +kernel) Sd18_2_ori_ok Sd18_2_cutHitH_sound Sd18_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd18_2_ori_ok h))
theorem Sd18_2_noCircuit : Lower dom_d18_2 roots_d18_2 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d18_2 goalT := by
    have h0 : isConstB dom_d18_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd18_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd18_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd18_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd18_2_xsM
  · subst heq; exact Sd18_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd18_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd18_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d18_2 : Lower dom_d18_2 roots_d18_2 goalT 5 := Sd18_2_noCircuit

def dom_d23_4 : Nat := 17660905525264
def roots_d23_4 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d23_4 : Lower dom_d23_4 roots_d23_4 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17592186048512, 36, 44)] (by decide +kernel) (by decide +kernel) low_d31_12

def dom_d21_4 : Nat := 88304527626320
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(70643622101056, 12, 14)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d20_4 : Nat := 264913582878960
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd20_4_pairsG : List (Nat × Nat) := [(14, 6), (14, 12), (15, 7), (15, 13), (37, 5), (37, 36), (39, 7), (39, 38), (44, 12), (44, 36), (45, 13), (46, 38)]
def Sd20_4_r1sG : List Nat := [14, 14, 15, 15, 37, 37, 39, 39, 44, 44, 45, 46]
def Sd20_4_r2sG : List Nat := [6, 12, 7, 13, 5, 36, 7, 38, 12, 36, 13, 38]
def Sd20_4_mpG : Nat := 2 ^ 12 - 1
def Sd20_4_pool6G : List Nat := []
def Sd20_4_xsM : List Nat := roots_d20_4.map (· &&& dom_d20_4)
def Sd20_4_goalM : Nat := goalT &&& dom_d20_4
def Sd20_4_NN : Nat → Nat
  | 4 => 1
  | _ => 0
def Sd20_4_dictT : Nat → List Nat
  | 0 => [176609055252640, 211930866303168, 263882790727680, 264913582817280]
  | _ => []
def Sd20_4_wireAt (i : Nat) : Nat := (Sd20_4_dictT (i / 64)).getD (i % 64) 0
def Sd20_4_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3]]
  | _, _ => []
def Sd20_4_SS (s j : Nat) : List Nat := ((Sd20_4_stT s (j / 64)).getD (j % 64) []).map Sd20_4_wireAt
def Sd20_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd20_4_SS s j).map (fun w => (w, projBit Sd20_4_r1sG w, projBit Sd20_4_r2sG w))
theorem Sd20_4_SD_eq (s j : Nat) :
    Sd20_4_SD s j = (Sd20_4_SS s j).map (fun w => (w, projBit Sd20_4_r1sG w, projBit Sd20_4_r2sG w)) := rfl
def Sd20_4_htT : Nat → Nat → List Nat
  | 4, 0 => [198923620]
  | _, _ => []
def Sd20_4_htAt (s i : Nat) : Nat := (Sd20_4_htT s (i / 64)).getD (i % 64) 0
def Sd20_4_idxH (s h : Nat) : Nat := bsr (Sd20_4_htAt s) h 20 0 (Sd20_4_NN s)
def Sd20_4_idx (s : Nat) (zs : List Nat) : Nat := Sd20_4_idxH s (hk 0 zs)
def Sd20_4_CN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd20_4_chT : Nat → Nat → List Nat
  | 3, 0 => [198923620]
  | _, _ => []
def Sd20_4_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(0, 0)]
  | _, _ => []
def Sd20_4_chAt (s i : Nat) : Nat := (Sd20_4_chT s (i / 64)).getD (i % 64) 0
def Sd20_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd20_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd20_4_cidxH (s h : Nat) : Nat := bsr (Sd20_4_chAt s) h 20 0 (Sd20_4_CN s)
def Sd20_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_4 roots_d21_4 3 s ws hint
  | _ => false
def Sd20_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd20_4_cidxH s h
  decide (i < Sd20_4_CN s) && (Sd20_4_chAt s i == h) && Sd20_4_checkCutByIdx s ws (Sd20_4_cvAt s i)
def Sd20_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd20_4_cutHitH s (hk 0 ws) ws
theorem Sd20_4_cutHitH_sound {u ys} (h : Sd20_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d20_4 Sd20_4_goalM u ys := by
  unfold Sd20_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd20_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · contradiction
theorem Sd20_4_cutHit_sound {u ys} (h : Sd20_4_cutHit u ys = true) : ¬ RunD dom_d20_4 Sd20_4_goalM u ys := Sd20_4_cutHitH_sound h
def Sd20_4_ori (zs : List Nat) : List Nat := zs
theorem Sd20_4_ori_ok {u ys} (h : RunD dom_d20_4 Sd20_4_goalM u ys) : RunD dom_d20_4 Sd20_4_goalM u (Sd20_4_ori ys) := h
def Sd20_4_Z (s : Nat) := bar dom_d20_4 Sd20_4_goalM Sd20_4_pairsG Sd20_4_r1sG Sd20_4_r2sG Sd20_4_mpG Sd20_4_SD Sd20_4_SS Sd20_4_NN Sd20_4_htAt Sd20_4_idxH Sd20_4_ori 0 Sd20_4_pool6G Sd20_4_cutHitH s
theorem Sd20_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 0 i = true := by omega
theorem Sd20_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 1 i = true := by omega
theorem Sd20_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 2 i = true := by omega
theorem Sd20_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_z4 : ∀ i, 0 ≤ i → i < 1 → Sd20_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd20_4_Z 4) 1 0 = true)
theorem Sd20_4_checked (s : Nat) (hs : s ≤ 4) : ∀ i < Sd20_4_NN s, Sd20_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd20_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z4 i (Nat.zero_le i) hi
def Sd20_4_RootG (s : Nat) : Bool :=
  scr dom_d20_4 Sd20_4_goalM s Sd20_4_pool6G Sd20_4_xsM || Sd20_4_cutHit s (Sd20_4_ori Sd20_4_xsM) || found Sd20_4_SS Sd20_4_NN Sd20_4_idx s (Sd20_4_ori Sd20_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_rootChecked : span Sd20_4_RootG 2 3 = true := by decide +kernel
theorem Sd20_4_proper_failG : ∀ zs ∈ Sd20_4_xsM.sublists, zs ≠ Sd20_4_xsM → unorientedCov Sd20_4_pairsG zs = false := by decide +kernel
theorem Sd20_4_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d20_4 Sd20_4_goalM s Sd20_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd20_4_rootChecked s hmin (by omega)
  unfold Sd20_4_RootG at hr
  rw [scr_no Sd20_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd20_4_cutHit_sound hcut (Sd20_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd20_4_SD_eq (by decide +kernel) Sd20_4_ori_ok Sd20_4_cutHitH_sound Sd20_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd20_4_ori_ok h))
theorem Sd20_4_noCircuit : Lower dom_d20_4 roots_d20_4 goalT 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d20_4 goalT := by
    have h0 : isConstB dom_d20_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd20_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd20_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd20_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd20_4_xsM
  · subst heq; exact Sd20_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd20_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd20_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 5 := Sd20_4_noCircuit

def dom_d16_0 : Nat := 281470681808895
def roots_d16_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd16_0_pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (14, 12), (15, 7), (15, 11), (15, 13), (35, 3), (35, 33), (35, 34), (37, 5), (37, 33), (37, 36), (39, 7), (39, 38), (42, 10), (42, 34), (42, 40), (43, 11), (43, 41), (44, 12), (44, 36), (44, 40), (45, 13), (45, 41), (46, 38)]
def Sd16_0_r1sG : List Nat := [14, 14, 14, 15, 15, 15, 35, 35, 35, 37, 37, 37, 39, 39, 42, 42, 42, 43, 43, 44, 44, 44, 45, 45, 46]
def Sd16_0_r2sG : List Nat := [6, 10, 12, 7, 11, 13, 3, 33, 34, 5, 33, 36, 7, 38, 10, 34, 40, 11, 41, 12, 36, 40, 13, 41, 38]
def Sd16_0_mpG : Nat := 2 ^ 25 - 1
def Sd16_0_pool6G : List Nat := []
def Sd16_0_xsM : List Nat := roots_d16_0.map (· &&& dom_d16_0)
def Sd16_0_goalM : Nat := goalT &&& dom_d16_0
def Sd16_0_NN : Nat → Nat
  | 5 => 3
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd16_0_dictT : Nat → List Nat
  | 0 => [16557098929935, 56294136361779, 187647121205930, 280375465148160, 281470681743360, 65535, 264913582878960, 225176545447116, 264913582817280, 225176545394688, 211930866303168]
  | _ => []
def Sd16_0_wireAt (i : Nat) : Nat := (Sd16_0_dictT (i / 64)).getD (i % 64) 0
def Sd16_0_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4], [5, 1, 2, 6, 3], [5, 0, 2, 7, 3]]
  | 6, 0 => [[2, 7, 8, 6, 3, 4], [1, 2, 6, 3, 4], [5, 2, 7, 6, 3, 4], [0, 2, 7, 3, 4], [2, 9, 7, 6, 3, 4], [5, 2, 7, 6, 3], [2, 10, 7, 6, 3, 4]]
  | 7, 0 => [[2, 7, 6, 3, 4]]
  | _, _ => []
def Sd16_0_SS (s j : Nat) : List Nat := ((Sd16_0_stT s (j / 64)).getD (j % 64) []).map Sd16_0_wireAt
def Sd16_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w))
theorem Sd16_0_SD_eq (s j : Nat) :
    Sd16_0_SD s j = (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w)) := rfl
def Sd16_0_htT : Nat → Nat → List Nat
  | 5, 0 => [256446734, 436001981, 1826627808]
  | 6, 0 => [744939073, 2078186930, 2134398626, 3468812757, 3548046709, 3648368004, 3961105564]
  | 7, 0 => [995585657]
  | _, _ => []
def Sd16_0_htAt (s i : Nat) : Nat := (Sd16_0_htT s (i / 64)).getD (i % 64) 0
def Sd16_0_idxH (s h : Nat) : Nat := bsr (Sd16_0_htAt s) h 20 0 (Sd16_0_NN s)
def Sd16_0_idx (s : Nat) (zs : List Nat) : Nat := Sd16_0_idxH s (hk 0 zs)
def Sd16_0_CN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 26
  | _ => 0
def Sd16_0_chT : Nat → Nat → List Nat
  | 4, 0 => [995585657]
  | 5, 0 => [327146542, 512004632, 793418875, 872566045, 972974122, 995585657, 1175917470, 1416316165, 1802133415, 1902630459, 2032684502, 2072431798, 2082185706, 2319406596, 2566543297, 2746098544, 3697760344, 3710032423, 3889587670, 4069098512]
  | 6, 0 => [90271005, 92817356, 93316197, 200292718, 350121220, 351902236, 995585657, 1007210531, 1013817507, 1061334156, 1236805323, 1468721701, 1730255984, 1808412400, 2169631934, 2553705025, 2615159071, 2732275108, 2814266998, 3165293140, 3411473670, 3503380406, 3677371551, 3724370655, 3795143441, 3913768525]
  | _, _ => []
def Sd16_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 0)]
  | 5, 0 => [(4, 0), (8451, 0), (24833, 0), (2, 0), (57601, 0), (0, 0), (8448, 0), (1, 0), (2, 0), (24835, 0), (4, 0), (2, 0), (41219, 0), (8448, 0), (24832, 0), (57600, 0), (8449, 0), (24832, 0), (57600, 0), (57601, 0)]
  | 6, 0 => [(4, 0), (3, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (3, 0), (2, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (3, 0), (3, 0), (3, 0), (2, 0), (0, 0), (0, 0), (3, 0), (0, 0), (3, 0)]
  | _, _ => []
def Sd16_0_chAt (s i : Nat) : Nat := (Sd16_0_chT s (i / 64)).getD (i % 64) 0
def Sd16_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd16_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_0_cidxH (s h : Nat) : Nat := bsr (Sd16_0_chAt s) h 20 0 (Sd16_0_CN s)
def Sd16_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d17_0 roots_d17_0 6 s ws hint
  | 1 => checkCutEntry dom_d17_1 roots_d17_1 6 s ws hint
  | 2 => checkCutEntry dom_d18_2 roots_d18_2 5 s ws hint
  | 3 => checkCutEntry dom_d25_8 roots_d25_8 5 s ws hint
  | 4 => checkCutEntry dom_d20_4 roots_d20_4 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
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
theorem Sd16_0_z5 : ∀ i, 0 ≤ i → i < 3 → Sd16_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z6 : ∀ i, 0 ≤ i → i < 7 → Sd16_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd16_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 7) 1 0 = true)
theorem Sd16_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd16_0_NN s, Sd16_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z7 i (Nat.zero_le i) hi
def Sd16_0_RootG (s : Nat) : Bool :=
  scr dom_d16_0 Sd16_0_goalM s Sd16_0_pool6G Sd16_0_xsM || Sd16_0_cutHit s (Sd16_0_ori Sd16_0_xsM) || found Sd16_0_SS Sd16_0_NN Sd16_0_idx s (Sd16_0_ori Sd16_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_rootChecked : span Sd16_0_RootG 4 4 = true := by decide +kernel
theorem Sd16_0_proper_failG : ∀ zs ∈ Sd16_0_xsM.sublists, zs ≠ Sd16_0_xsM → unorientedCov Sd16_0_pairsG zs = false := by decide +kernel
theorem Sd16_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d16_0 Sd16_0_goalM s Sd16_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_0_rootChecked s hmin (by omega)
  unfold Sd16_0_RootG at hr
  rw [scr_no Sd16_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_0_cutHit_sound hcut (Sd16_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_0_SD_eq (by decide +kernel) Sd16_0_ori_ok Sd16_0_cutHitH_sound Sd16_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_0_ori_ok h))
theorem Sd16_0_noCircuit : Lower dom_d16_0 roots_d16_0 goalT 8 := by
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
theorem low_d16_0 : Lower dom_d16_0 roots_d16_0 goalT 8 := Sd16_0_noCircuit

def dom_d1_1 : Nat := 12297829382473034410
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9838263505978427528, 13, 15)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d2_2 : Nat := 14757395258967641292
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9838263505978427528, 34, 35)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_63 : Nat := 18446744073709551615
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def S63_pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (14, 12), (15, 7), (15, 11), (15, 13), (29, 13), (29, 21), (29, 25), (29, 28), (30, 22), (30, 26), (30, 28), (31, 23), (31, 27), (35, 3), (35, 33), (35, 34), (37, 5), (37, 33), (37, 36), (39, 7), (39, 38), (42, 10), (42, 34), (42, 40), (43, 11), (43, 41), (44, 12), (44, 36), (44, 40), (45, 13), (45, 41), (46, 38), (48, 16), (48, 32), (49, 17), (49, 33), (50, 18), (50, 34), (51, 19), (52, 20), (52, 36), (53, 21), (54, 22), (54, 38), (55, 23), (56, 24), (56, 40), (57, 25), (57, 41), (58, 26), (59, 27), (60, 28)]
def S63_r1sG : List Nat := [14, 14, 14, 15, 15, 15, 29, 29, 29, 29, 30, 30, 30, 31, 31, 35, 35, 35, 37, 37, 37, 39, 39, 42, 42, 42, 43, 43, 44, 44, 44, 45, 45, 46, 48, 48, 49, 49, 50, 50, 51, 52, 52, 53, 54, 54, 55, 56, 56, 57, 57, 58, 59, 60]
def S63_r2sG : List Nat := [6, 10, 12, 7, 11, 13, 13, 21, 25, 28, 22, 26, 28, 23, 27, 3, 33, 34, 5, 33, 36, 7, 38, 10, 34, 40, 11, 41, 12, 36, 40, 13, 41, 38, 16, 32, 17, 33, 18, 34, 19, 20, 36, 21, 22, 38, 23, 24, 40, 25, 41, 26, 27, 28]
def S63_mpG : Nat := 2 ^ 54 - 1
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goalT &&& dom_63
def S63_NN : Nat → Nat
  | 4 => 3
  | 5 => 12
  | 6 => 83
  | 7 => 265
  | 8 => 104
  | 9 => 12
  | 10 => 1
  | _ => 0
def S63_dictT : Nat → List Nat
  | 0 => [12297829382473034410, 18229723554386857164, 18446739679957994496, 18446744073441177600, 18422818334185269930, 18446462603027742720, 18350759641776582314, 12297829382294118400, 18374966859414961920, 17294086455919964160, 18446744069414584320, 217020519322694451, 18158790777910643712, 268374015, 18374966855136706560, 14757395258967641292, 17361641477096079360, 6148914691236517205, 18446462602759372800, 281470681808895, 17361641481138401520, 18216212549346315468, 4278255360, 4294967295, 1085102592571150095, 1152657617789587455, 71777218572845055, 18374966859414896640, 18446726485818470400, 18446726481523507200, 18446744073709486080, 12297829382472990720, 18446462603027808255, 18446726485818408960, 71777214294589695, 1085102596613472255, 18062524866437491370, 17587891142655, 18446462603027746815, 4042322160, 281470681804800, 18422818334185226240, 281470681787050, 17361641481138339840, 93462766616320, 18446650610942935295, 18446744072277895850, 4294945450, 17361553176610775200, 18374686483949879040, 18085043208171727530, 18446742978492825600, 1152657621816180735, 17361641479790960800, 17294086451893370880, 18446650250148948650, 65535, 1095216726015, 1152657617521213440, 71777214294654975, 12249977907702726400, 18446463698244468735, 18446462603027808000, 4026593280]
  | 1 => [61680, 17361376567555584240, 18446479160126734335, 18446744069682958335, 17294086456188338175, 18446727516610560000, 18374966857988876800, 1085190897098776415, 11574427655439708400, 17294086454577766400, 17361640450346188800, 18446462603027804400, 1080880407521591040, 18446650245854003200, 6148914691236495360, 65280, 47851479048563370, 18446743708620619520, 18374873400926579200, 93827855548415, 18446727516610601120, 18446742978492869120, 18374873396648345600, 17294086455919902720, 12297829383904690175, 17293998494989721600, 18374950366740480000, 18446744073456885920, 17361553172568473600, 67555029245030640, 17587891081215, 12297829382473056255, 71870672782972415, 18446744073709547520, 16557098991615, 1085102592571211775, 23925739524281685, 18446744073692817920, 71777215720674815, 18446480190918823935, 1085102593918590815, 18062524867779689130, 18446744073709529770]
  | _ => []
def S63_wireAt (i : Nat) : Nat := (S63_dictT (i / 64)).getD (i % 64) 0
def S63_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3], [1, 4, 5, 3], [1, 6, 5, 3]]
  | 5, 0 => [[7, 1, 8, 5, 3], [0, 9, 1, 2, 10], [11, 0, 8, 5, 3], [0, 12, 1, 5, 3], [13, 0, 1, 8, 5], [0, 1, 14, 5, 3], [15, 16, 4, 5, 3], [17, 1, 8, 5, 3], [9, 1, 4, 5, 10], [0, 1, 8, 18, 3], [9, 1, 6, 5, 10], [19, 0, 1, 8, 3]]
  | 6, 0 => [[19, 0, 15, 20, 14, 3], [0, 1, 8, 5, 10, 3], [19, 0, 20, 21, 8, 10], [22, 23, 15, 20, 4, 5], [0, 9, 1, 8, 5, 3], [19, 24, 15, 8, 4, 10], [25, 15, 20, 4, 5, 10], [26, 0, 15, 20, 5, 3], [0, 15, 20, 27, 28, 10], [17, 15, 16, 8, 5, 3], [0, 15, 20, 8, 29, 30], [31, 15, 20, 8, 32, 10], [7, 15, 20, 14, 5, 3], [23, 19, 15, 20, 8, 4], [15, 9, 16, 4, 5, 10], [17, 15, 20, 8, 33, 10], [19, 11, 0, 20, 8, 10], [23, 19, 34, 24, 0, 15], [17, 9, 1, 8, 5, 10], [0, 15, 16, 8, 18, 3], [23, 19, 0, 20, 1, 8], [19, 34, 0, 20, 1, 10], [0, 16, 1, 8, 5, 3], [19, 15, 9, 20, 4, 10], [23, 0, 20, 21, 8, 5], [15, 20, 8, 4, 33, 10], [35, 0, 15, 8, 5, 3], [15, 20, 36, 8, 33, 10], [23, 24, 15, 8, 4, 5], [13, 0, 15, 20, 14, 5], [0, 20, 1, 8, 33, 10], [0, 15, 20, 8, 33, 10], [20, 1, 8, 4, 5, 10], [37, 0, 15, 20, 8, 10], [20, 36, 1, 8, 5, 10], [0, 15, 20, 8, 38, 10], [23, 11, 0, 20, 8, 5], [20, 1, 6, 8, 5, 10], [0, 20, 21, 8, 5, 3], [25, 0, 1, 8, 5, 10], [34, 11, 0, 20, 5, 10], [23, 19, 24, 17, 15, 8], [23, 34, 0, 20, 1, 5], [19, 34, 24, 17, 15, 10], [39, 23, 0, 1, 8, 5], [19, 17, 20, 1, 8, 10], [23, 15, 9, 20, 4, 5], [22, 15, 20, 4, 5, 10], [40, 0, 15, 20, 8, 10], [19, 0, 15, 16, 8, 3], [17, 15, 20, 14, 5, 3], [17, 20, 21, 8, 5, 10], [23, 19, 34, 17, 15, 20], [15, 20, 8, 41, 5, 10], [42, 24, 0, 15, 8, 10], [19, 0, 9, 1, 8, 10], [0, 15, 43, 8, 28, 10], [0, 15, 20, 14, 18, 3], [15, 20, 4, 5, 10, 3], [0, 1, 8, 5, 3], [15, 20, 14, 4, 5, 3], [0, 20, 21, 8, 33, 10], [7, 15, 16, 8, 5, 3], [20, 21, 8, 4, 5, 10]]
  | 6, 1 => [[20, 36, 21, 8, 5, 10], [44, 0, 15, 20, 5, 10], [23, 42, 0, 15, 20, 8], [11, 17, 20, 8, 5, 10], [23, 34, 24, 17, 15, 5], [7, 15, 20, 8, 18, 10], [23, 17, 20, 1, 8, 5], [42, 34, 0, 15, 20, 10], [34, 17, 20, 1, 5, 10], [13, 0, 15, 16, 8, 5], [11, 0, 9, 8, 5, 10], [23, 0, 15, 20, 8, 33], [0, 20, 1, 8, 2, 10], [23, 0, 9, 1, 8, 5], [0, 15, 16, 14, 5, 3], [0, 9, 12, 1, 5, 10], [0, 15, 20, 5, 45, 10], [39, 0, 1, 8, 5, 10], [0, 9, 1, 14, 5, 10]]
  | 7, 0 => [[23, 19, 0, 15, 20, 8, 46], [13, 0, 15, 20, 8, 5, 10], [47, 0, 15, 20, 8, 5, 10], [34, 0, 15, 48, 20, 5, 10], [23, 0, 15, 20, 49, 8, 5], [23, 31, 15, 20, 8, 5, 30], [24, 17, 15, 14, 8, 5, 10], [0, 20, 50, 1, 8, 5, 10], [24, 0, 15, 27, 8, 5, 10], [19, 34, 0, 15, 20, 10, 46], [25, 0, 15, 16, 8, 5, 10], [24, 0, 15, 8, 5, 51, 10], [23, 19, 17, 15, 20, 8], [52, 0, 15, 20, 8, 5, 10], [23, 0, 15, 53, 20, 8, 5], [0, 15, 54, 20, 8, 5, 3], [34, 31, 15, 20, 5, 10, 30], [23, 34, 0, 15, 16, 20, 5], [19, 34, 17, 15, 20, 10], [0, 15, 20, 14, 5, 10, 3], [23, 24, 0, 15, 8, 5, 55], [34, 0, 15, 53, 20, 5, 10], [26, 15, 20, 8, 4, 5, 10], [23, 17, 15, 20, 8, 5, 30], [39, 23, 0, 15, 16, 8, 5], [0, 15, 9, 20, 14, 5, 3], [56, 24, 0, 15, 8, 5, 10], [57, 0, 15, 20, 8, 5, 10], [23, 17, 15, 20, 8, 5, 32], [22, 23, 19, 0, 15, 20, 8], [58, 0, 15, 20, 8, 5, 10], [19, 17, 15, 16, 20, 8, 10], [23, 19, 34, 0, 15, 20, 10], [34, 24, 0, 15, 5, 55, 10], [0, 9, 20, 21, 8, 5, 10], [34, 17, 15, 20, 5, 10, 30], [0, 20, 21, 14, 8, 5, 10], [59, 0, 15, 20, 8, 5, 10], [23, 60, 0, 15, 20, 8, 5], [0, 20, 1, 8, 5, 55, 10], [23, 17, 15, 9, 20, 8, 5], [23, 17, 15, 20, 14, 8, 5], [0, 15, 20, 8, 5, 61, 10], [23, 0, 15, 20, 8, 5, 62], [23, 0, 15, 20, 27, 8, 5], [24, 15, 14, 8, 4, 5, 10], [22, 17, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 51], [19, 25, 0, 15, 20, 8, 10], [23, 24, 0, 15, 8, 5, 46], [63, 23, 0, 15, 20, 8, 5], [64, 0, 15, 20, 8, 5, 10], [24, 0, 15, 8, 5, 32, 10], [23, 0, 15, 65, 20, 8, 5], [0, 15, 20, 8, 5, 66, 10], [34, 24, 0, 15, 5, 10, 46], [23, 24, 17, 15, 8, 5], [0, 15, 20, 8, 5, 10, 67], [0, 15, 68, 20, 8, 5, 10], [23, 0, 15, 20, 8, 32, 30], [0, 20, 1, 8, 5, 10, 46], [39, 23, 19, 0, 15, 20, 8], [0, 15, 20, 8, 55, 69, 10], [19, 0, 15, 20, 70, 8, 10]]
  | 7, 1 => [[17, 15, 54, 20, 8, 5, 10], [42, 0, 15, 20, 8, 10], [23, 34, 0, 15, 20, 5, 55], [34, 24, 17, 15, 5, 10], [71, 0, 15, 20, 8, 5, 10], [23, 15, 20, 8, 4, 5, 10], [19, 0, 15, 9, 16, 8, 10], [17, 20, 1, 8, 5, 10], [56, 34, 0, 15, 20, 5, 10], [39, 17, 15, 20, 8, 5, 10], [23, 15, 20, 14, 8, 4, 5], [22, 23, 24, 0, 15, 8, 5], [17, 15, 9, 20, 14, 5, 10], [23, 34, 24, 0, 15, 5, 10], [23, 72, 0, 15, 20, 8, 5], [0, 15, 9, 20, 27, 5, 10], [0, 15, 9, 20, 5, 51, 10], [19, 0, 16, 20, 1, 8, 10], [23, 0, 20, 1, 8, 5, 10], [0, 15, 16, 8, 5, 3], [0, 15, 73, 20, 8, 5, 10], [17, 15, 20, 8, 5, 10, 3], [23, 34, 0, 15, 20, 5, 46], [19, 35, 0, 15, 20, 8, 10], [0, 15, 74, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 75], [76, 0, 15, 20, 8, 5, 10], [0, 15, 54, 20, 8, 33, 10], [34, 0, 15, 20, 5, 32, 10], [22, 26, 0, 15, 20, 5, 10], [24, 0, 15, 8, 5, 77, 10], [23, 34, 17, 15, 20, 5], [15, 54, 20, 8, 4, 5, 10], [78, 15, 20, 8, 5, 10, 30], [15, 54, 20, 36, 8, 5, 10], [0, 15, 20, 8, 33, 10], [0, 16, 20, 21, 8, 5, 10], [24, 0, 15, 70, 8, 5, 10], [23, 17, 15, 16, 20, 8, 5], [0, 9, 1, 8, 5, 10], [15, 9, 20, 14, 4, 5, 10], [0, 54, 20, 1, 8, 5, 10], [0, 15, 20, 8, 18, 10, 3], [23, 0, 15, 43, 20, 8, 5], [79, 0, 15, 20, 8, 5, 10], [34, 17, 15, 16, 20, 5, 10], [23, 25, 0, 15, 20, 8, 5], [23, 19, 17, 15, 20, 8, 10], [23, 0, 15, 20, 8, 5, 69], [31, 15, 20, 27, 8, 5, 10], [34, 0, 15, 43, 20, 5, 10], [80, 26, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 77], [0, 15, 20, 5, 77, 81, 10], [24, 0, 15, 82, 8, 5, 10], [19, 26, 0, 15, 20, 8, 10], [34, 0, 15, 20, 5, 69, 10], [0, 15, 9, 48, 8, 5, 10], [34, 0, 15, 20, 5, 77, 10], [23, 0, 15, 20, 70, 8, 5], [56, 31, 15, 20, 8, 5, 10], [17, 15, 20, 27, 8, 5, 10], [17, 15, 20, 8, 5, 51, 10], [83, 0, 15, 20, 8, 5, 10]]
  | 7, 2 => [[22, 23, 0, 15, 20, 14, 5], [0, 15, 20, 8, 5, 84, 10], [0, 15, 20, 8, 5, 85, 10], [0, 15, 20, 86, 8, 5, 10], [23, 0, 15, 9, 16, 8, 5], [39, 23, 34, 0, 15, 20, 5], [19, 24, 0, 15, 14, 8, 10], [11, 0, 16, 20, 8, 5, 10], [0, 15, 9, 53, 8, 5, 10], [23, 0, 16, 20, 1, 8, 5], [25, 0, 15, 20, 14, 5, 10], [0, 15, 20, 49, 8, 5, 10], [56, 17, 15, 20, 8, 5, 10], [23, 0, 15, 20, 82, 8, 5], [0, 15, 87, 20, 8, 5, 10], [23, 24, 17, 15, 8, 5, 10], [0, 15, 20, 8, 5, 29, 10], [34, 0, 16, 20, 1, 5, 10], [47, 23, 0, 15, 20, 8, 5], [23, 0, 15, 20, 8, 5, 28], [34, 35, 0, 15, 20, 5, 10], [0, 15, 9, 20, 70, 5, 10], [26, 24, 0, 15, 8, 5, 10], [15, 20, 8, 4, 5, 51, 10], [23, 19, 0, 15, 9, 20, 8], [23, 19, 0, 15, 20, 14, 8], [39, 0, 15, 16, 8, 5, 10], [23, 19, 0, 88, 15, 20, 8], [17, 15, 20, 8, 5, 32, 10], [22, 19, 0, 15, 20, 8, 10], [0, 15, 9, 16, 14, 5, 10], [39, 35, 0, 15, 8, 5, 10], [0, 15, 89, 20, 8, 5, 10], [0, 15, 20, 8, 5, 62, 10], [31, 15, 43, 20, 8, 5, 10], [0, 15, 16, 8, 5, 10, 3], [56, 0, 15, 20, 8, 32, 10], [0, 15, 20, 90, 8, 5, 10], [23, 19, 24, 0, 15, 8], [63, 0, 15, 20, 8, 5, 10], [19, 15, 20, 8, 4, 10], [0, 15, 9, 16, 8, 5, 3], [0, 15, 20, 8, 5, 10, 91], [0, 15, 92, 20, 8, 5, 10], [19, 0, 15, 54, 20, 8, 10], [0, 15, 65, 20, 8, 5, 10], [22, 23, 17, 15, 20, 8, 5], [19, 34, 24, 0, 15, 10], [23, 34, 17, 15, 20, 5, 10], [23, 24, 0, 15, 8, 5, 30], [19, 0, 20, 1, 8, 10], [0, 15, 20, 8, 32, 10, 30], [17, 15, 43, 20, 8, 5, 10], [39, 19, 0, 15, 20, 8, 10], [15, 20, 8, 4, 5, 10, 30], [23, 24, 0, 15, 8, 5, 32], [19, 0, 15, 9, 20, 14, 10], [0, 20, 12, 1, 8, 5, 10], [25, 17, 15, 20, 8, 5, 10], [0, 15, 9, 20, 8, 33, 10], [0, 15, 20, 14, 8, 33, 10], [17, 15, 20, 8, 5, 69, 10], [34, 24, 0, 15, 5, 10, 30], [23, 0, 15, 68, 20, 8, 5]]
  | 7, 3 => [[0, 54, 20, 21, 8, 5, 10], [23, 24, 0, 15, 14, 8, 5], [23, 24, 0, 88, 15, 8, 5], [0, 20, 1, 8, 5, 10, 30], [19, 0, 15, 20, 8, 10, 3], [22, 24, 0, 15, 8, 5, 10], [15, 9, 20, 36, 8, 5, 10], [15, 20, 36, 14, 8, 5, 10], [0, 15, 20, 14, 5, 3], [0, 15, 20, 8, 5, 33, 10], [93, 0, 15, 20, 8, 5, 10], [94, 0, 15, 20, 8, 5, 10], [39, 23, 17, 15, 20, 8, 5], [0, 20, 21, 8, 5, 10], [23, 19, 34, 0, 15, 20], [0, 20, 1, 14, 8, 5, 10], [0, 15, 20, 8, 5, 75, 10], [56, 95, 15, 20, 8, 5, 10], [24, 15, 8, 4, 5, 10], [26, 0, 15, 9, 20, 5, 10], [17, 15, 9, 16, 8, 5, 10], [23, 19, 0, 15, 16, 20, 8], [0, 15, 9, 43, 8, 5, 10], [23, 34, 0, 15, 20, 5, 30], [19, 0, 15, 53, 20, 8, 10], [17, 16, 20, 1, 8, 5, 10], [96, 0, 15, 20, 8, 5, 10], [23, 34, 0, 15, 20, 5, 32], [19, 34, 0, 15, 16, 20, 10], [0, 15, 9, 8, 5, 69, 10], [95, 15, 20, 8, 5, 10, 30], [0, 15, 20, 8, 5, 10, 97], [35, 17, 15, 20, 8, 5, 10], [7, 15, 20, 8, 5, 10, 3], [17, 15, 20, 8, 5, 28, 10], [23, 34, 0, 88, 15, 20, 5], [98, 0, 15, 20, 8, 5, 10], [0, 20, 1, 8, 5, 69, 10], [99, 0, 15, 20, 8, 5, 10], [23, 15, 20, 8, 4, 5], [100, 15, 20, 14, 8, 5, 10], [19, 17, 15, 9, 20, 8, 10], [19, 17, 15, 20, 14, 8, 10], [23, 0, 15, 54, 20, 8, 5], [11, 0, 20, 8, 5, 10], [23, 34, 24, 0, 15, 5], [19, 24, 0, 15, 8, 10, 46], [0, 15, 20, 8, 5, 10, 101], [0, 15, 20, 14, 8, 5, 77], [23, 0, 20, 1, 8, 5], [0, 15, 16, 20, 8, 33, 10], [24, 31, 15, 8, 5, 10, 30], [23, 0, 15, 9, 20, 14, 5], [0, 9, 16, 1, 8, 5, 10], [15, 16, 20, 8, 4, 5, 10], [19, 24, 17, 15, 8, 10], [22, 0, 15, 20, 14, 5, 10], [0, 15, 20, 8, 28, 10, 30], [102, 0, 15, 20, 8, 5, 10], [34, 0, 20, 1, 5, 10], [15, 16, 20, 36, 8, 5, 10], [39, 34, 0, 15, 20, 5, 10], [35, 0, 15, 9, 8, 5, 10], [23, 0, 15, 20, 8, 5, 3]]
  | 7, 4 => [[0, 15, 20, 8, 5, 103, 10], [23, 19, 24, 0, 15, 8, 10], [26, 17, 15, 20, 8, 5, 10], [24, 17, 15, 8, 5, 10, 30], [15, 9, 20, 4, 5, 10], [35, 0, 20, 1, 8, 5, 10], [23, 0, 15, 48, 20, 8, 5], [104, 0, 15, 20, 8, 5, 10], [19, 15, 20, 14, 8, 4, 10]]
  | 8, 0 => [[35, 0, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 55, 10], [0, 15, 20, 8, 5, 28, 10], [19, 0, 15, 9, 20, 8, 10], [19, 0, 15, 20, 14, 8, 10], [23, 0, 15, 20, 8, 5, 10, 46], [0, 15, 9, 20, 8, 5, 10, 30], [0, 15, 20, 14, 8, 5, 10, 30], [19, 24, 0, 15, 8, 10], [23, 17, 15, 20, 8, 5, 10], [26, 0, 15, 20, 8, 5, 10], [24, 0, 15, 8, 5, 10, 30], [0, 15, 43, 20, 8, 5, 10, 30], [22, 23, 0, 15, 20, 8, 5, 10], [24, 0, 15, 14, 8, 5, 10], [23, 19, 0, 15, 20, 8], [25, 0, 15, 9, 20, 8, 5, 10], [19, 34, 0, 15, 20, 10], [23, 0, 15, 20, 8, 5, 30], [39, 23, 0, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 32], [19, 0, 15, 16, 20, 8, 10], [34, 0, 15, 20, 5, 10, 30], [23, 0, 15, 9, 20, 8, 5], [23, 0, 15, 20, 14, 8, 5], [23, 0, 88, 15, 20, 8, 5], [22, 0, 15, 20, 8, 5, 10], [0, 15, 16, 20, 8, 5, 10, 30], [23, 24, 0, 15, 8, 5], [15, 20, 8, 4, 5, 10], [0, 15, 16, 20, 14, 8, 5, 10], [0, 15, 54, 20, 8, 5, 10], [0, 15, 9, 20, 105, 8, 5, 10], [34, 24, 0, 15, 5, 10], [0, 15, 9, 20, 8, 5, 28, 10], [0, 20, 1, 8, 5, 10], [39, 0, 15, 20, 8, 5, 10], [0, 15, 9, 20, 14, 5, 10], [0, 15, 20, 8, 5, 10, 3], [0, 15, 16, 20, 8, 5, 69, 10], [0, 15, 48, 20, 8, 5, 10], [23, 34, 0, 15, 20, 5], [19, 0, 15, 20, 8, 10, 46], [0, 15, 9, 20, 8, 5, 55, 10], [26, 0, 15, 20, 14, 8, 5, 10], [31, 15, 20, 8, 5, 10, 30], [0, 15, 20, 14, 8, 5, 55, 10], [23, 0, 15, 16, 20, 8, 5], [19, 17, 15, 20, 8, 10], [0, 15, 53, 20, 8, 5, 10], [0, 15, 20, 8, 5, 10, 46, 30], [34, 0, 15, 16, 20, 5, 10], [23, 19, 0, 15, 20, 8, 10], [24, 0, 15, 8, 5, 55, 10], [17, 15, 20, 8, 5, 10, 30], [0, 15, 9, 20, 8, 5, 10, 46], [0, 15, 20, 14, 8, 4, 5, 10], [0, 15, 20, 14, 8, 5, 10, 46], [35, 0, 15, 16, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 10, 30], [17, 15, 9, 20, 8, 5, 10], [17, 15, 20, 14, 8, 5, 10], [23, 0, 15, 20, 8, 5, 32, 10], [0, 15, 20, 27, 8, 5, 10]]
  | 8, 1 => [[0, 15, 20, 8, 5, 51, 10], [24, 0, 15, 8, 5, 10, 46], [0, 15, 16, 20, 50, 8, 5, 10], [23, 0, 15, 9, 20, 8, 5, 10], [23, 0, 15, 20, 14, 8, 5, 10], [23, 0, 88, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 55], [24, 17, 15, 8, 5, 10], [56, 0, 15, 20, 8, 5, 10], [34, 0, 15, 20, 5, 55, 10], [23, 24, 0, 15, 8, 5, 10], [15, 20, 14, 8, 4, 5, 10], [0, 15, 16, 20, 8, 5, 55, 10], [23, 0, 15, 20, 8, 5, 46], [0, 15, 54, 9, 20, 8, 5, 10], [0, 15, 54, 20, 14, 8, 5, 10], [0, 15, 20, 8, 5, 10, 30, 106], [0, 15, 20, 8, 5, 32, 10], [34, 0, 15, 20, 5, 10, 46], [23, 17, 15, 20, 8, 5], [0, 15, 16, 20, 8, 5, 10, 46], [34, 17, 15, 20, 5, 10], [0, 15, 9, 20, 8, 5, 10, 3], [22, 23, 0, 15, 20, 8, 5], [17, 15, 16, 20, 8, 5, 10], [23, 34, 0, 15, 20, 5, 10], [0, 15, 43, 20, 8, 5, 10], [23, 0, 15, 16, 20, 8, 5, 10], [25, 0, 15, 20, 8, 5, 10], [0, 15, 20, 8, 5, 69, 10], [0, 15, 20, 8, 5, 77, 10], [39, 23, 0, 15, 20, 8, 5], [0, 15, 20, 70, 8, 5, 10], [0, 15, 20, 27, 8, 5, 10, 30], [0, 15, 9, 16, 8, 5, 10], [0, 15, 54, 16, 20, 8, 5, 10], [0, 16, 20, 1, 8, 5, 10], [0, 15, 20, 14, 8, 5, 51, 10], [0, 15, 20, 82, 8, 5, 10], [56, 0, 15, 20, 8, 5, 10, 30]]
  | 9, 0 => [[0, 15, 20, 8, 5, 55, 10], [0, 15, 20, 8, 5, 10, 46], [17, 15, 20, 8, 5, 10], [23, 0, 15, 20, 8, 5, 10], [19, 0, 15, 20, 8, 10], [0, 15, 20, 8, 5, 10, 30], [0, 15, 9, 20, 8, 5, 10], [0, 15, 20, 14, 8, 5, 10], [24, 0, 15, 8, 5, 10], [23, 0, 15, 20, 8, 5], [34, 0, 15, 20, 5, 10], [0, 15, 16, 20, 8, 5, 10]]
  | 10, 0 => [[0, 15, 20, 8, 5, 10]]
  | _, _ => []
def S63_SS (s j : Nat) : List Nat := ((S63_stT s (j / 64)).getD (j % 64) []).map S63_wireAt
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w))
theorem S63_SD_eq (s j : Nat) :
    S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_htT : Nat → Nat → List Nat
  | 4, 0 => [1746285474, 3770470657, 4176893543]
  | 5, 0 => [317226559, 374575518, 702936973, 986785953, 1040589666, 1297314855, 2049308670, 2145320938, 2398760701, 2521045649, 2805183587, 4056423950]
  | 6, 0 => [19817241, 65266332, 117145218, 135346938, 135778687, 197605356, 309222258, 389644030, 389756104, 424158951, 434931647, 512652952, 575587146, 631207578, 677598714, 701698271, 715221088, 737002961, 773610982, 799883662, 811284431, 945732707, 1076108385, 1121263087, 1154688880, 1173570852, 1192342032, 1213402371, 1235149018, 1298950253, 1353647705, 1427202413, 1443878764, 1459323551, 1483710283, 1581609188, 1752764750, 1850301650, 1863177207, 1872673165, 1887213026, 1948875307, 1983276369, 2083323583, 2106805653, 2157605053, 2158806749, 2207171702, 2207172452, 2335261963, 2403681525, 2501009502, 2516925805, 2569675754, 2657724248, 2684713994, 2744049933, 2779406236, 2796782721, 2870825080, 2875554106, 2882651024, 2891031868, 2972882083]
  | 6, 1 => [3012713602, 3027153961, 3091326470, 3099085372, 3120867245, 3162654377, 3195148715, 3225774746, 3329596991, 3614394975, 3626194313, 3650344945, 3714660877, 3722257656, 3871120164, 3910043293, 4152090733, 4178630417, 4220572195]
  | 7, 0 => [12372105, 66901730, 67671874, 88107590, 90221170, 96527862, 108313838, 117117461, 143575509, 146820381, 151511178, 151727152, 159334997, 160598835, 195602918, 229199919, 230976138, 262114382, 293783273, 323626919, 324477754, 330051194, 346071768, 358693414, 385643666, 394139274, 404451016, 411605626, 418701578, 421300231, 431528121, 436443066, 436871199, 458926030, 491467251, 493141690, 499726281, 522930942, 531421091, 533207500, 533657030, 541916060, 545723818, 558179829, 577177731, 580186419, 582021983, 585329374, 595175551, 616313545, 630790352, 685800225, 710603498, 723040393, 730733925, 750761821, 763276437, 775902111, 795650424, 813455169, 825043291, 829308039, 850018650, 850169473]
  | 7, 1 => [867032214, 868183938, 892528252, 897724713, 929387336, 935017256, 963552007, 972006183, 972501514, 990029791, 1013788641, 1025241671, 1031971569, 1040812639, 1063593981, 1067233240, 1075384883, 1088392500, 1115094109, 1149663093, 1164319718, 1171633002, 1184364043, 1204626147, 1217088855, 1217803951, 1241575390, 1248673736, 1278653996, 1289441559, 1307272343, 1331326935, 1338904795, 1368382561, 1378736314, 1427202413, 1431796949, 1454110913, 1473986728, 1499115124, 1503844150, 1518981648, 1547357713, 1548097506, 1594875954, 1608435004, 1632719213, 1648743545, 1658204549, 1661332801, 1682545782, 1725041425, 1740874565, 1758473771, 1771137371, 1785302199, 1792652825, 1827088877, 1875322841, 1887713135, 1922208308, 1923498353, 1931649996, 1945587875]
  | 7, 2 => [1957158432, 1979918783, 1995787920, 1996361230, 2001095669, 2001299977, 2019416850, 2029872819, 2069032481, 2125936162, 2131033752, 2162045934, 2184373860, 2204739593, 2216571833, 2252684985, 2255090746, 2260384438, 2290814406, 2297391874, 2376618085, 2377768644, 2389243639, 2403522577, 2444760042, 2453019072, 2457468430, 2477362351, 2490526342, 2493124995, 2499410208, 2500147369, 2501863703, 2630004593, 2632252576, 2639071641, 2639135615, 2651670478, 2674379449, 2702615116, 2703032342, 2709583996, 2731861041, 2745721641, 2778135226, 2794865157, 2805164515, 2808827725, 2820735483, 2873737866, 2883109195, 2885279933, 2894418128, 2901132803, 2902390759, 2933746030, 2943074581, 2955161356, 2979039835, 2987123316, 2995382346, 3004525171, 3008186142, 3018792956]
  | 7, 3 => [3047984967, 3056960512, 3081303791, 3082467612, 3082736014, 3097066435, 3117185894, 3125444924, 3129185667, 3142910251, 3158549509, 3166952712, 3213172323, 3226513644, 3242429947, 3265690258, 3289628715, 3296952483, 3306973782, 3312901370, 3347416291, 3385089740, 3421527069, 3441788364, 3453026552, 3472256784, 3475283354, 3501796528, 3519538016, 3531634112, 3543096801, 3584717156, 3588490431, 3638505919, 3643712496, 3649354289, 3651467093, 3656474605, 3659599904, 3740576004, 3773315032, 3791080664, 3799339694, 3815678888, 3824589514, 3846371387, 3873737179, 3874203336, 3891470714, 3920652857, 3927453014, 3957892936, 3980618243, 3999365725, 4017684073, 4020700071, 4028983196, 4038466087, 4045709080, 4055101133, 4057515592, 4073124741, 4115599372, 4120279676]
  | 7, 4 => [4135795749, 4163787997, 4169166483, 4220058488, 4230631513, 4240439865, 4248626610, 4256527987, 4271212275]
  | 8, 0 => [19027277, 24345992, 74249342, 221617510, 229876540, 316181783, 420975927, 429234957, 451236917, 463144675, 599703329, 650595334, 709912261, 725109909, 833817980, 884839139, 969497584, 1019287415, 1084197556, 1133117717, 1144205720, 1161947208, 1218645832, 1259161172, 1267420202, 1291763481, 1307526125, 1361305625, 1488780579, 1517433472, 1544528271, 1592536356, 1609973490, 1623228855, 1634170245, 1697510325, 1715533933, 1757475711, 1897137144, 1935312618, 2025484078, 2056831077, 2084196869, 2166683111, 2167883262, 2168352626, 2174942141, 2199490870, 2231159761, 2267427682, 2283555286, 2333939146, 2374247687, 2396302518, 2430518178, 2458518902, 2466374113, 2466777932, 2519277878, 2573606104, 2605481794, 2613740824, 2633614268, 2649002495]
  | 8, 1 => [2657154138, 2688138309, 2690922770, 2748569720, 2756828750, 2781172029, 2829904740, 2835101201, 2909878002, 2964353016, 2978189127, 3085613405, 3107012809, 3121740531, 3152457259, 3160716289, 3179807849, 3216030484, 3256188807, 3268703423, 3398848600, 3403151699, 3457058047, 3530668657, 3545811492, 3546239625, 3619922270, 3688899418, 3704543977, 3730029313, 3812699329, 3938676465, 3959537899, 4033959782, 4072920433, 4092786957, 4197760926, 4225334071, 4276564357, 4294835289]
  | 9, 0 => [606762208, 898597999, 1045560891, 1188648817, 2956663903, 3156022320, 3330985936, 3339244966, 3560605343, 3994207565, 4128655841, 4271315634]
  | 10, 0 => [1771065033]
  | _, _ => []
def S63_htAt (s i : Nat) : Nat := (S63_htT s (i / 64)).getD (i % 64) 0
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 20 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 317
  | 7 => 1306
  | 8 => 505
  | 9 => 31
  | _ => 0
def S63_chT : Nat → Nat → List Nat
  | 4, 0 => [2291517717]
  | 5, 0 => [711845041, 933448592, 1759246049, 1771065033, 2199872102, 2313595728, 2767369259, 2898343779, 3253662177, 3563208539]
  | 6, 0 => [5579232, 15837481, 21220052, 43728566, 88644804, 125209398, 132686551, 133310335, 134096330, 138222532, 142679796, 148370990, 167399177, 175741448, 202951585, 204133340, 207348120, 220763026, 228917698, 237061664, 244107947, 251466812, 255402780, 270899368, 286026151, 316010647, 320477655, 341424440, 374607913, 377682209, 378556223, 390976143, 391527595, 403065382, 417552257, 439091611, 447537423, 451236917, 452837693, 474249257, 478710115, 479590357, 501110885, 509821041, 586812641, 591072451, 623365844, 623758681, 630310765, 635559161, 638102596, 681280817, 692390695, 695781460, 709840631, 716421488, 721086658, 732889450, 749194388, 749612869, 750332624, 752818173, 765655854, 782726113]
  | 6, 1 => [783395339, 786045764, 786158359, 787379046, 810653453, 812158445, 846480494, 855408252, 865134679, 868975238, 883642664, 884839139, 886228835, 889424838, 917390720, 919061325, 945365880, 957924134, 1007142109, 1019287415, 1021493697, 1029736936, 1058750599, 1063912987, 1069161383, 1081512193, 1091766728, 1099486857, 1104288011, 1112302535, 1162504116, 1179717704, 1198361263, 1213285110, 1215720504, 1239668378, 1259251627, 1266461360, 1289137156, 1300517150, 1317244886, 1318124108, 1319162528, 1355442925, 1369597294, 1378968102, 1392946990, 1405252775, 1412906140, 1414594893, 1415225871, 1440609044, 1441998740, 1450974053, 1463339158, 1484006547, 1488780579, 1493366278, 1506379785, 1512883188, 1517433472, 1532500190, 1549674147, 1557264991]
  | 6, 2 => [1597787434, 1616151859, 1623228855, 1658184102, 1665839106, 1666128282, 1697510325, 1712565796, 1725204527, 1731988977, 1733136659, 1743396513, 1771065033, 1772965584, 1803199516, 1837736278, 1842046552, 1848197115, 1852245862, 1881952221, 1885986030, 1923772497, 1928293834, 1939982007, 1996888430, 2025407616, 2045199342, 2056831077, 2067280598, 2069659220, 2077007025, 2078502189, 2082057665, 2110442695, 2155327762, 2158139514, 2165591199, 2166396107, 2172188099, 2183190405, 2201728874, 2205135099, 2206567806, 2217721106, 2219014455, 2231159761, 2263758666, 2265381947, 2285710925, 2293695462, 2300039475, 2300476791, 2311359203, 2326161422, 2326933903, 2339477452, 2341016082, 2358640435, 2370304509, 2391738396, 2427592850, 2453667254, 2456187302, 2485775978]
  | 6, 3 => [2509013051, 2544338056, 2559605732, 2600969247, 2612781982, 2620865463, 2635331096, 2636041155, 2638221284, 2646310733, 2653797976, 2682195231, 2691690552, 2698482058, 2703032342, 2714384135, 2716799122, 2731206574, 2735795484, 2737254528, 2742863861, 2750928041, 2752106116, 2761546493, 2766555433, 2802511167, 2823680592, 2826387586, 2835101201, 2841480830, 2856786492, 2889789524, 2896403129, 2896618011, 2899942294, 2932596709, 2944518597, 2950117493, 3040872457, 3071108870, 3071949897, 3079542284, 3082743004, 3110418053, 3112388554, 3139642455, 3153096992, 3166282285, 3211555166, 3211620162, 3216742723, 3217274981, 3220655360, 3229873514, 3268703423, 3269705033, 3270093119, 3282434633, 3285650350, 3287016775, 3302423498, 3306973782, 3323254587, 3349139266]
  | 6, 4 => [3364444130, 3368310868, 3374195321, 3390733969, 3403151699, 3424822811, 3450792866, 3468398571, 3475631012, 3490843238, 3507253901, 3530845051, 3570512781, 3581057543, 3635102381, 3644428134, 3645817830, 3658667915, 3701812910, 3702305720, 3716329994, 3740576004, 3776811274, 3780334091, 3780407523, 3784793221, 3789639522, 3790611464, 3827465320, 3856705932, 3859603349, 3908562205, 3925126438, 3947679824, 3951913531, 3963978462, 3978383610, 3988110037, 3994207565, 3994675409, 4001104500, 4007036503, 4011041883, 4038624783, 4078442774, 4082001999, 4090578156, 4112831886, 4149611131, 4153100481, 4157909362, 4176484959, 4178870117, 4198269976, 4201135154, 4222462215, 4228792724, 4230631513, 4249163824, 4252424825, 4269863408]
  | 7, 0 => [1049627, 1386682, 2434641, 4197959, 23019536, 25739122, 35857249, 36254239, 47407700, 48508243, 54718074, 60725105, 61692111, 61853825, 67244109, 72920583, 74538518, 74765985, 78788122, 79264097, 83520925, 94650270, 95119991, 99159371, 100054808, 102808892, 106662058, 114373626, 114399098, 120792544, 123772884, 125915693, 127417782, 128016781, 130434149, 130777396, 134384328, 135558454, 137728257, 138959849, 142427492, 142849643, 143026519, 144037145, 147704319, 149406074, 156579833, 160790234, 163245259, 164895901, 167882235, 168150455, 169615766, 170275475, 171328309, 171502536, 173154931, 173434624, 173914381, 178049797, 190672169, 191947240, 196302101, 197042780]
  | 7, 1 => [200408044, 200979123, 202489869, 207348120, 216418015, 217969201, 223047396, 225067349, 226479875, 229568267, 231304597, 240551101, 240782186, 240869762, 241243994, 241759694, 249729823, 254219819, 257095655, 257854604, 258403173, 263756892, 264098726, 265225672, 265859975, 270332688, 272176533, 274122571, 277297919, 277740288, 278485421, 281514296, 291028109, 294857593, 294966654, 298450009, 303849737, 304723751, 305250975, 305604533, 320165420, 323103372, 335390051, 335954151, 342427609, 345656993, 347538244, 351579389, 352766891, 353130647, 355482504, 359606050, 364434158, 365259139, 377639819, 380691000, 383630690, 392804720, 394515308, 395806004, 396658080, 398205168, 398386058, 399230477]
  | 7, 2 => [401335880, 404780964, 409702236, 412188564, 414346786, 425134097, 425609272, 426547156, 434988904, 443758590, 443987214, 445881619, 446501755, 449062626, 450600697, 453832235, 454234897, 463144675, 464790991, 469021770, 469951717, 469989137, 475284779, 480711049, 482110465, 488255913, 490022456, 497611703, 500212153, 508368207, 510553844, 511895375, 512088095, 531216662, 532788069, 533678753, 539705522, 542226826, 548489982, 554254564, 554848357, 555276490, 556818719, 558283496, 560057548, 560266976, 560429649, 560995432, 563898698, 566259339, 580325494, 587589822, 593720701, 603239731, 604454607, 606762208, 616445800, 616558741, 616857948, 620660887, 620927907, 628959135, 638864694, 642816483]
  | 7, 3 => [644966438, 656858439, 657937744, 663170489, 666646992, 668105306, 668390539, 674153323, 675361916, 676364336, 695468280, 703330903, 706750332, 710900141, 711626007, 712087643, 712092526, 713580842, 714732554, 717190383, 718340538, 718963454, 719777650, 721151401, 721361935, 724005503, 724733984, 727037716, 728568876, 739066178, 739499894, 746993431, 748437456, 753081094, 754797746, 756623606, 756717712, 764775249, 767186699, 768992273, 770322590, 773814154, 774415037, 777387415, 785356221, 787845191, 789967575, 801248920, 801634932, 802467047, 807180868, 808061667, 808601599, 809810192, 811884999, 818028959, 819622253, 821736194, 822596526, 823547579, 837485101, 838053238, 843546634, 847949008]
  | 7, 4 => [852544272, 858161259, 859600472, 863017152, 864767255, 867698332, 872765934, 878164290, 879096619, 881781155, 882404751, 883863332, 884202919, 885469373, 889377544, 892903319, 893335160, 898194180, 898597999, 902623992, 902927021, 903440549, 903553939, 904380363, 908107824, 908262430, 924573729, 924843825, 925044413, 926072005, 927070284, 938025699, 942509943, 944330344, 947713330, 948551538, 949683062, 950399443, 952184505, 953656097, 954156163, 962565806, 968565114, 968574764, 979596026, 985672583, 988802102, 991180656, 1002146608, 1002445469, 1007018438, 1013544895, 1018651195, 1021720125, 1029550712, 1036827819, 1038535739, 1040384506, 1042556100, 1045560891, 1060563198, 1064551651, 1067428846, 1069025654]
  | 7, 5 => [1070002300, 1081957298, 1085295481, 1085789823, 1085946803, 1090346121, 1096321604, 1100112055, 1105225599, 1109696998, 1114044302, 1114495284, 1118160893, 1123620252, 1129119779, 1129392402, 1129605798, 1135758137, 1136513607, 1136729509, 1137378809, 1140352554, 1143056399, 1144205720, 1146323967, 1147537846, 1148236917, 1152431422, 1163998988, 1164371089, 1166786982, 1167195931, 1167675995, 1167977811, 1172005897, 1173041565, 1186469625, 1188648817, 1193234516, 1195011474, 1199116991, 1200254557, 1200445825, 1203802984, 1214306987, 1216861441, 1224602327, 1226184166, 1233841040, 1235651457, 1237683263, 1238280458, 1240568962, 1241826968, 1241877983, 1242883155, 1243715637, 1247099715, 1257149801, 1258094195, 1259848212, 1260550868, 1264199191, 1267912392]
  | 7, 6 => [1278094763, 1279101847, 1285601222, 1288959785, 1299979936, 1302426087, 1306747656, 1307526125, 1307550392, 1309720195, 1310500010, 1311766512, 1311835166, 1321056104, 1323031438, 1326937382, 1332264246, 1335237197, 1337413833, 1341864652, 1342414816, 1346543029, 1349481241, 1358226847, 1358380297, 1358692727, 1358739186, 1363118495, 1371688618, 1372933713, 1376271039, 1376275244, 1378253503, 1379306753, 1382025066, 1383132268, 1383200655, 1385786727, 1388088739, 1391598077, 1398630071, 1400862438, 1401586606, 1404811085, 1410028858, 1412543039, 1415674873, 1421285602, 1426211757, 1426537966, 1429841547, 1433249479, 1435748830, 1441440613, 1442324626, 1443105202, 1443465677, 1448676245, 1450823747, 1451970636, 1460694248, 1463258168, 1484048879, 1486824509]
  | 7, 7 => [1487720087, 1489170265, 1489561641, 1490393179, 1490458175, 1491162796, 1507381989, 1510343509, 1512883188, 1517433472, 1517648931, 1520235003, 1522051528, 1525621671, 1528900961, 1530025189, 1530894041, 1533078347, 1533880701, 1538900222, 1540198349, 1541923540, 1545563938, 1557264991, 1557464031, 1563116349, 1570331731, 1571015322, 1586033644, 1591632069, 1591798226, 1592536356, 1593292169, 1594694059, 1595122096, 1597601210, 1600412086, 1604723795, 1611920469, 1612404422, 1613675761, 1614794770, 1616653310, 1625133484, 1641998269, 1648391715, 1650620285, 1655550587, 1655744007, 1656499804, 1658156505, 1660864185, 1670798376, 1683341064, 1689740652, 1690363222, 1692333940, 1696756668, 1700548186, 1715533933, 1719979003, 1722364149, 1723960441, 1726246502]
  | 7, 8 => [1732421587, 1734860362, 1740455047, 1743179246, 1744356379, 1746997839, 1755241078, 1756214585, 1757896801, 1759365731, 1759945258, 1761575874, 1767148836, 1767167489, 1769705289, 1771016055, 1771065033, 1773432796, 1782372591, 1786067340, 1791289213, 1794850562, 1799740748, 1800425258, 1805428388, 1806662617, 1808567587, 1810799623, 1812908975, 1814198471, 1815964803, 1818533074, 1820802881, 1825187334, 1836194204, 1844510402, 1846145261, 1851067809, 1860140188, 1860996593, 1863789652, 1875042835, 1877067899, 1880012716, 1880568868, 1883923856, 1894072816, 1894296470, 1901338078, 1903707490, 1906587598, 1907340626, 1910309596, 1911286396, 1911349688, 1912272600, 1912489694, 1913940394, 1915707952, 1922772487, 1926789684, 1932996120, 1936291438, 1936842134]
  | 7, 9 => [1938542375, 1940984211, 1946115228, 1947357251, 1949379048, 1950440525, 1953696357, 1954599495, 1962634167, 1973611975, 1975908529, 1988640527, 1989767811, 1992030179, 1994588464, 2009491111, 2011157820, 2011516175, 2019616313, 2020473945, 2022161411, 2023652108, 2024106596, 2026021292, 2027475260, 2028724318, 2041966593, 2045734672, 2053895602, 2057220763, 2067159010, 2069449477, 2070063039, 2074889498, 2082389988, 2083793050, 2086313304, 2089152809, 2092261049, 2094572334, 2096565667, 2101188174, 2104400598, 2106049432, 2106303333, 2108233718, 2110223146, 2115312895, 2115687917, 2116226933, 2117584318, 2120134776, 2124437698, 2131832736, 2132656030, 2133516875, 2134150408, 2135543945, 2135581583, 2137822141, 2143074776, 2143867113, 2144745347, 2154382289]
  | 7, 10 => [2158139514, 2161856173, 2166944755, 2174057269, 2174438152, 2185008986, 2188843300, 2192617308, 2197992406, 2198314535, 2199242546, 2201779860, 2205135099, 2207035018, 2209553021, 2215861909, 2220094951, 2237951019, 2238848874, 2239030610, 2239223941, 2242169809, 2244206294, 2248944614, 2249874561, 2254405103, 2254428446, 2256673229, 2262393044, 2269796426, 2273195119, 2277163837, 2278112624, 2279100518, 2279288943, 2279974241, 2288608847, 2299976719, 2303907732, 2308505545, 2312952456, 2313068758, 2314606422, 2315932711, 2317526078, 2318420804, 2323291576, 2325916648, 2325982038, 2329804590, 2331183779, 2334722714, 2337930146, 2339187869, 2341193811, 2341483294, 2341933026, 2343316242, 2346091916, 2346236440, 2349058225, 2351575272, 2362102381, 2366682357]
  | 7, 11 => [2373478886, 2373643545, 2374247687, 2382311867, 2384913911, 2386387791, 2387298579, 2388201717, 2388853379, 2391814061, 2392483052, 2394257329, 2395230653, 2395770509, 2396236389, 2396577156, 2404244702, 2406418459, 2408624135, 2410294471, 2413083272, 2413814701, 2414252373, 2415089772, 2415487734, 2415524634, 2416850415, 2419521375, 2425632401, 2426242571, 2427437107, 2431840150, 2435416845, 2445503308, 2448209881, 2449097398, 2451974354, 2453218535, 2457708130, 2463924718, 2464012294, 2465951369, 2469940874, 2471490698, 2480238187, 2486637980, 2500143591, 2500801830, 2504656828, 2505279518, 2512864059, 2516498459, 2519752208, 2521592541, 2521746855, 2522649993, 2528001837, 2530218785, 2530684665, 2536937560, 2540783574, 2541813901, 2543066831, 2547109543]
  | 7, 12 => [2548262977, 2548285568, 2549967706, 2551298691, 2553736998, 2560080677, 2563165333, 2566258252, 2567961451, 2569143413, 2571424363, 2572935649, 2575746234, 2576676998, 2579208318, 2584066382, 2587467348, 2588147590, 2591399745, 2595767642, 2595938649, 2599658775, 2600546977, 2611530286, 2617853344, 2617916576, 2621838216, 2624415385, 2626575720, 2632254413, 2632464947, 2632844768, 2635250106, 2635382082, 2648276629, 2649002495, 2649464131, 2651219423, 2653797976, 2654196972, 2656040817, 2657154138, 2658744176, 2660032958, 2661800820, 2662450113, 2668291988, 2668484451, 2673258004, 2678273644, 2680220444, 2687734490, 2688185274, 2693094249, 2694043466, 2701253778, 2706017319, 2710215372, 2710493097, 2711125274, 2717180769, 2719254335, 2721747142, 2722211069]
  | 7, 13 => [2725225292, 2733903963, 2734995253, 2738091848, 2740361728, 2744950693, 2749118788, 2749534933, 2752526182, 2753775152, 2755637533, 2765369358, 2766744741, 2767293044, 2768168133, 2769830358, 2772404024, 2772899056, 2777938649, 2781284127, 2783912407, 2783917290, 2786199406, 2788645248, 2792784740, 2794966344, 2796558748, 2802255975, 2802511167, 2805280193, 2821019152, 2821437633, 2821641676, 2822845861, 2823018605, 2828832875, 2836147425, 2837968756, 2840000480, 2842972050, 2843746020, 2844941373, 2845516126, 2848147734, 2856659345, 2858529633, 2877366675, 2883983209, 2887793793, 2889725870, 2893194516, 2896403129, 2896540517, 2897449385, 2901823995, 2906862420, 2907979197, 2923727823, 2927233016, 2931357669, 2931889376, 2933649136, 2938118848, 2938881740]
  | 7, 14 => [2944293933, 2944518597, 2946821594, 2947930831, 2950033356, 2951487518, 2953605919, 2956663903, 2957294137, 2962121361, 2970244501, 2970539782, 2971454106, 2971666210, 2974385796, 2976223626, 2977420326, 2978189127, 2978686249, 2981206505, 2984900913, 2990329231, 2990886089, 2995755501, 2996398493, 2997031594, 2997049815, 3002291736, 3006537871, 3007184807, 3008498753, 3009965759, 3014573346, 3019538094, 3020376302, 3021507826, 3024672935, 3025480861, 3026643002, 3026939827, 3036863345, 3048701482, 3048900083, 3051330503, 3051455566, 3058017607, 3061479872, 3073330016, 3077354375, 3081063121, 3085613405, 3087195187, 3087282616, 3088122000, 3090800194, 3095504629, 3106114486, 3110360503, 3112520076, 3117336677, 3119973111, 3121336712, 3135737751, 3136376415]
  | 7, 15 => [3136993440, 3140986147, 3144414035, 3145130585, 3150321354, 3152471963, 3152856557, 3153096992, 3156022320, 3159229597, 3163050388, 3172349246, 3176951018, 3191408788, 3192465883, 3201141305, 3206501278, 3211082948, 3216030484, 3218695505, 3221603022, 3222693565, 3222769245, 3223876062, 3230160970, 3232234835, 3234033757, 3235858197, 3236195853, 3236406387, 3243388039, 3247096683, 3254621374, 3256630218, 3257431228, 3257607018, 3265194244, 3277456757, 3281749956, 3283645940, 3285109874, 3287304833, 3294303667, 3297931501, 3304976398, 3308134323, 3308438013, 3308995211, 3314417195, 3317441044, 3319277459, 3321396015, 3329488239, 3330985936, 3338286124, 3339244966, 3341451394, 3345664591, 3349038278, 3352271991, 3353951496, 3357217521, 3359851073, 3360835238]
  | 7, 16 => [3363588245, 3370306473, 3379553972, 3379957791, 3381544959, 3382076666, 3388201030, 3388524934, 3389069650, 3394528293, 3395148429, 3399038902, 3401460779, 3401681148, 3404192865, 3409221633, 3411022548, 3414003467, 3414474366, 3416198232, 3425305869, 3428751943, 3429357723, 3432187953, 3435473431, 3442469183, 3443513382, 3450792866, 3455844291, 3460542049, 3460595291, 3472356787, 3473841649, 3480471030, 3487050635, 3501313248, 3501390825, 3503495031, 3505074243, 3507484536, 3509642106, 3512433808, 3515826807, 3526920683, 3527183716, 3528976569, 3530668657, 3531729443, 3534977698, 3535163922, 3546239625, 3547016021, 3550407721, 3551060215, 3552907317, 3556707799, 3557295870, 3558379729, 3559471587, 3560605343, 3571431843, 3572593092, 3578016257, 3581901388]
  | 7, 17 => [3581914213, 3584390872, 3587511368, 3594990325, 3600725725, 3604260543, 3605505113, 3610553240, 3611231271, 3611366056, 3611392221, 3616117048, 3616751980, 3617166477, 3618176671, 3619922270, 3623735848, 3624433246, 3625011010, 3627980438, 3633171390, 3637943307, 3646665579, 3655397006, 3660563014, 3663846700, 3664385882, 3665116933, 3665837057, 3670008609, 3678251848, 3684049899, 3684855997, 3686677454, 3691744146, 3692412538, 3699708449, 3700306679, 3705906338, 3708248068, 3713823033, 3718694081, 3720216479, 3727568771, 3729351439, 3730029313, 3734522339, 3739953389, 3742597433, 3757803069, 3758944260, 3763171037, 3769490646, 3777879756, 3782454526, 3784337396, 3784715959, 3799539157, 3800285333, 3804246351, 3808337150, 3815024388, 3816181143, 3817690610]
  | 7, 18 => [3817811320, 3832510006, 3834601365, 3835063001, 3835546954, 3836100556, 3842753008, 3842823855, 3844190663, 3847122452, 3847321340, 3857892104, 3861301126, 3862006643, 3868422034, 3873691087, 3873762817, 3874322459, 3874871289, 3875024280, 3876071405, 3877045709, 3882331017, 3887789567, 3890145990, 3890482660, 3897012098, 3900831179, 3909485955, 3912578874, 3913126124, 3913505754, 3917744985, 3919899200, 3920021879, 3923218899, 3926898000, 3929484072, 3931157810, 3934993047, 3938676465, 3939721587, 3940575932, 3944885999, 3946867599, 3948433237, 3950127164, 3950911274, 3951837480, 3952393632, 3953006656, 3961158299, 3969511277, 3975764172, 3977272131, 3979165390, 3985474493, 3989031180, 3992142470, 3994207565, 3995597261, 3997540045, 3998793264, 4011806771]
  | 7, 19 => [4015503610, 4017993094, 4021203812, 4029247309, 4031640549, 4031710119, 4032476054, 4033124401, 4033942155, 4034593477, 4035279455, 4037341003, 4038755263, 4039414871, 4044968278, 4045268825, 4047574400, 4056967992, 4057102432, 4058540280, 4060465291, 4065485301, 4068531691, 4073896148, 4077087083, 4084412470, 4087381074, 4091792141, 4095476872, 4096305827, 4100608749, 4105372642, 4106974853, 4117050325, 4119547324, 4120019892, 4121669372, 4123479456, 4125121966, 4128655841, 4133908901, 4136401014, 4136520253, 4139105362, 4143206524, 4143230015, 4143658148, 4149951886, 4150326953, 4152441370, 4160047626, 4160977573, 4162953661, 4164716979, 4165531458, 4168390431, 4174693980, 4175153497, 4177263875, 4187512681, 4189572423, 4196773259, 4197760926, 4201135154]
  | 7, 20 => [4205895601, 4213882163, 4215172711, 4221086056, 4237019660, 4237415963, 4238943481, 4241802213, 4251413542, 4254727952, 4255456684, 4259146684, 4260595551, 4268357177, 4269702778, 4271315634, 4278392570, 4282193288, 4283277578, 4284746557, 4286974346, 4290656348, 4290684200, 4291919715, 4292513241, 4294903348]
  | 8, 0 => [15888078, 18728759, 26987789, 31262571, 46653894, 50052587, 54970092, 65368694, 94383546, 110366293, 122949384, 124623562, 126167642, 128157958, 147532341, 151487117, 164156047, 165059185, 172627977, 173093857, 183631574, 190672169, 193707883, 202489869, 215129451, 215246495, 223107883, 230076003, 240332310, 248348166, 248591340, 277515752, 277659298, 284091548, 285329909, 293588939, 298450009, 304859305, 313866053, 320682836, 322307801, 330594466, 336452658, 340022801, 343115720, 343662970, 348281831, 353534466, 377404445, 382240204, 390210111, 396076392, 398469141, 403275711, 403641723, 409702236, 412239550, 414813216, 418208776, 424602222, 426321599, 428076891, 431054440, 439368132]
  | 8, 1 => [441537935, 469951717, 470900934, 473682392, 478111246, 487350565, 488829669, 490915342, 497088699, 497271417, 499068537, 505530447, 514949316, 526392401, 535511242, 549261492, 557203820, 565462850, 567566570, 569642208, 573766861, 574142366, 604198573, 605690343, 613560727, 619829518, 620771039, 627310105, 630547737, 671974783, 681950388, 687912183, 691921285, 715739208, 726890824, 729418950, 747214289, 747397250, 748523678, 751243264, 761758381, 782751133, 783395339, 786823227, 825558950, 828313034, 834875075, 845543321, 861181253, 864239327, 898194180, 903553939, 904418174, 915369132, 922383528, 929714025, 947882095, 948551538, 959058457, 961911855, 977963001, 983358746, 997642556, 999626713]
  | 8, 2 => [1003244430, 1007018438, 1012715665, 1023954151, 1027671451, 1031478842, 1033689581, 1053431740, 1058607424, 1071161135, 1072801951, 1098253483, 1118308862, 1122845711, 1131104741, 1137379112, 1137692706, 1152051298, 1156204688, 1160493046, 1171385761, 1172005897, 1180662008, 1187880016, 1188648817, 1200788921, 1202635067, 1206215191, 1210894097, 1220425449, 1225659607, 1228383407, 1237399517, 1243974597, 1251184909, 1270519552, 1273105624, 1280352499, 1284342004, 1286499574, 1322335155, 1325525372, 1327265189, 1330539809, 1334153338, 1354873725, 1364368836, 1369633205, 1382362581, 1387410708, 1389632404, 1393609448, 1394960648, 1401868478, 1427429930, 1429159367, 1432254474, 1437601115, 1442694525, 1445483168, 1446655543, 1446866077, 1448069240, 1453742198]
  | 8, 3 => [1456328270, 1497533518, 1519454901, 1534832044, 1535810388, 1536269241, 1543020700, 1549113334, 1589472327, 1609367474, 1611920469, 1614170946, 1615576190, 1619681323, 1623150025, 1650548555, 1652928873, 1677688647, 1689983592, 1711850515, 1762331961, 1762361732, 1765888648, 1771065033, 1781615367, 1786067340, 1792361078, 1794850562, 1810091384, 1810799623, 1811075878, 1811278886, 1811450945, 1821825746, 1825861206, 1826667835, 1833071518, 1856073477, 1865856696, 1868906295, 1881308118, 1904221764, 1910766369, 1920515616, 1937325348, 1939811129, 1941574447, 1945584378, 1956578983, 1960953679, 1964838013, 1973630727, 1985055000, 1986242502, 1991719495, 1993314030, 1994501532, 2028271010, 2036004152, 2046560246, 2047306738, 2059573237, 2063175409, 2068014985]
  | 8, 4 => [2071760816, 2102911669, 2108704797, 2111290869, 2116718653, 2127947388, 2133678589, 2142964765, 2147909268, 2155345689, 2164671740, 2166944755, 2171358936, 2186198390, 2186223862, 2202602160, 2209553021, 2214674407, 2215861909, 2228404597, 2239706999, 2242100239, 2243153073, 2245739145, 2249874561, 2252789470, 2288242779, 2294872160, 2319423197, 2330227937, 2335581656, 2342157452, 2349565052, 2351409028, 2359850776, 2368316033, 2385582279, 2385812866, 2388398938, 2392962487, 2408911438, 2419783179, 2425632401, 2437960086, 2441055895, 2449464583, 2471055241, 2492652978, 2497434036, 2498371920, 2506813668, 2534940073, 2541515869, 2542840288, 2553935229, 2560545895, 2568804925, 2580192971, 2583875054, 2592134084, 2600546977, 2616019511, 2619800612, 2622356804]
  | 8, 5 => [2624278541, 2632091740, 2632844768, 2641459846, 2648276629, 2648396504, 2649464131, 2649901594, 2690197469, 2693589279, 2696792453, 2709833997, 2709903689, 2716479485, 2718162719, 2724738515, 2734995253, 2745978087, 2747186680, 2773378635, 2777909899, 2782724905, 2783912407, 2790165302, 2800393640, 2840817037, 2845638918, 2859669955, 2871756069, 2877655046, 2879886431, 2880015099, 2896908681, 2899942294, 2919773772, 2925384698, 2926572200, 2939523096, 2945336504, 2950921383, 2956027683, 2964728083, 2974448756, 2975378703, 2979932588, 2985425070, 3016226736, 3018812808, 3025480861, 3040175454, 3051420790, 3065214426, 3087070865, 3099147687, 3101375476, 3110418053, 3112261532, 3114556957, 3120300120, 3128559150, 3132387962, 3195445016, 3212177318, 3215139070]
  | 8, 6 => [3223398100, 3223767524, 3230160970, 3239802575, 3244926880, 3247096683, 3272613685, 3275475888, 3279241140, 3308062527, 3310648599, 3313651732, 3328974565, 3349919527, 3355265244, 3363588245, 3373125318, 3373414999, 3379701114, 3381544959, 3383591276, 3394803433, 3398762146, 3413689416, 3444758477, 3453762833, 3455025419, 3457611491, 3470454835, 3499877314, 3500875593, 3507573594, 3508068916, 3514149390, 3524204752, 3527322551, 3534977698, 3540302976, 3555798568, 3556349209, 3556986070, 3569767049, 3578026079, 3582949693, 3593876292, 3595128239, 3598113345, 3600699417, 3604184085, 3618015036, 3642156495, 3650233387, 3656809183, 3657858408, 3663622990, 3669425974, 3669798075, 3672236850, 3696958248, 3713823033, 3732688949, 3757913309, 3766172339, 3783521749]
  | 8, 7 => [3793234709, 3799904707, 3800445021, 3812085767, 3819158342, 3842840819, 3847634359, 3848821861, 3864166172, 3871595267, 3878360699, 3884733739, 3915040949, 3917970025, 3931964952, 3946867599, 3948892663, 3966121234, 3968198325, 3975408637, 3976457355, 3982134360, 3983111160, 3983667667, 3987532716, 3994597251, 4012808975, 4029262470, 4033942155, 4046558883, 4054817913, 4060629818, 4084092156, 4089955525, 4100549082, 4109209160, 4122253316, 4131289463, 4137685177, 4138732439, 4138872679, 4154618622, 4155468768, 4160977573, 4176225362, 4186763079, 4192012643, 4205975172, 4232988678, 4245882033, 4252424825, 4259055772, 4260668064, 4267314802, 4278859782, 4280647257, 4287223053]
  | 9, 0 => [377404445, 396658080, 425134097, 426321599, 1000624992, 1023954151, 1056098608, 1149982786, 1156558582, 1311835166, 1560379217, 1655218167, 1771065033, 2009846146, 2197992406, 2408277422, 2415487734, 2486637980, 2699134869, 2753775152, 2975378703, 3020376302, 3075069194, 3125256504, 3223876062, 3232317810, 3292250213, 3857892104, 3937681460, 4180529561, 4183115633]
  | _, _ => []
def S63_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(2024308835632128, 0)]
  | 5, 0 => [(1139530564355, 0), (1139530564355, 0), (1052931, 0), (0, 0), (1112560130, 0), (1203938312964, 0), (1207440524032, 0), (2024308835632128, 0), (1139530564355, 0), (1069314, 0)]
  | 6, 0 => [(3, 0), (1085701, 0), (1125155329, 0), (75555330, 0), (1094754818, 0), (1364230658, 0), (41221, 0), (73989, 0), (8451, 0), (1207440540416, 0), (1157685761, 0), (42017284, 0), (8462850, 0), (57603, 0), (73989, 0), (1069314, 0), (73987, 0), (41221, 0), (42000898, 0), (8446468, 0), (42017284, 0), (43008467712, 0), (3, 0), (1363739138, 0), (4, 0), (1654669730560, 0), (3, 0), (57601, 0), (8450, 0), (1094771202, 0), (42000900, 0), (24833, 0), (93327875, 0), (57601, 0), (8446467, 0), (75538948, 0), (8430082, 0), (25223680, 0), (1364230660, 0), (1, 0), (1085698, 0), (1, 0), (25240065, 0), (1393594883, 0), (1654670246656, 0), (2, 0), (540933, 0), (1112572418, 0), (41220, 0), (25207297, 0), (3, 0), (5, 0), (2, 0), (8452, 0), (1347437057, 0), (58794500, 0), (1364230658, 0), (3, 0), (25240065, 0), (1654669779712, 0), (1393594882, 0), (93327875, 0), (1077993987, 0), (4, 0)]
  | 6, 1 => [(1, 0), (1364230659, 0), (5, 0), (8462851, 0), (1077993987, 0), (58794500, 0), (1347453442, 0), (25811821312, 0), (42017282, 0), (93344258, 0), (25207297, 0), (58794496, 0), (57600, 0), (1077993987, 0), (1, 0), (73986, 0), (24833, 0), (1347437057, 0), (75555332, 0), (42000896, 0), (8430083, 0), (8615158528, 0), (1207440540416, 0), (73988, 0), (42017281, 0), (1397752324, 0), (57600, 0), (1094754818, 0), (2, 0), (1157636612, 0), (3, 0), (1, 0), (57604, 0), (73987, 0), (75538946, 0), (1654670246656, 0), (1078010371, 0), (42017282, 0), (1364230659, 0), (1094722050, 0), (42017281, 0), (5, 0), (93344258, 0), (6, 0), (1077977603, 0), (73985, 0), (58794499, 0), (1125122564, 0), (1364230659, 0), (1077977603, 0), (1094787586, 0), (73985, 0), (1650429805312, 0), (1207440524032, 0), (8648729344, 0), (1, 0), (25240064, 0), (1077977603, 0), (41219, 0), (73987, 0), (1347453440, 0), (1112572419, 0), (1094754818, 0), (5, 0)]
  | 6, 2 => [(8631935744, 0), (3, 0), (25207296, 0), (6, 0), (893927937, 0), (1073816068, 0), (1065216, 0), (0, 0), (1347453442, 0), (1124098561, 0), (1364230658, 0), (73987, 0), (0, 0), (24837, 0), (1078010371, 0), (1, 0), (2, 0), (1078010371, 0), (1077993987, 0), (1364230659, 0), (0, 0), (73984, 0), (8462852, 0), (73987, 0), (42017283, 0), (3, 0), (57603, 0), (42017280, 0), (8615174912, 0), (5, 0), (8462850, 0), (58794498, 0), (73986, 0), (75555329, 0), (3, 0), (5, 0), (1124147713, 0), (1376784899, 0), (1736244781824, 0), (1381024257, 0), (8615142144, 0), (5, 0), (73989, 0), (1085699, 0), (75506180, 0), (8446464, 0), (41216, 0), (8450, 0), (57602, 0), (2, 0), (1124114945, 0), (5, 0), (1094722050, 0), (1, 0), (4, 0), (1, 0), (41221, 0), (42000898, 0), (93372929, 0), (5, 0), (8462850, 0), (1207440524032, 0), (1077977603, 0), (540933, 0)]
  | 6, 3 => [(1347453442, 0), (25223681, 0), (8451, 0), (1343263235, 0), (8430082, 0), (894468610, 0), (8631952128, 0), (2, 0), (83960323, 0), (1347469828, 0), (73988, 0), (0, 0), (2, 0), (75555331, 0), (1077993987, 0), (75522561, 0), (0, 0), (933166072576, 0), (893460993, 0), (1347453442, 0), (57605, 0), (1347453442, 0), (42000900, 0), (1094722050, 0), (893977090, 0), (73986, 0), (1112572418, 0), (1364230660, 0), (8413696, 0), (1343263234, 0), (1347453442, 0), (1078010371, 0), (1, 0), (1346961922, 0), (4, 0), (42000899, 0), (73988, 0), (3, 0), (88154628, 0), (1376784899, 0), (894468611, 0), (1094787586, 0), (73987, 0), (2, 0), (42000897, 0), (894468611, 0), (73986, 0), (5, 0), (1364230659, 0), (1094771202, 0), (894468610, 0), (2, 0), (1, 0), (1052931, 0), (8462848, 0), (1347453443, 0), (8448, 0), (75538945, 0), (1112572419, 0), (88154628, 0), (42017283, 0), (1077977603, 0), (73986, 0), (894468610, 0)]
  | 6, 4 => [(41218, 0), (1364230659, 0), (1207440524032, 0), (57605, 0), (8430080, 0), (8446466, 0), (1, 0), (6, 0), (8448, 0), (894468610, 0), (1112572419, 0), (4, 0), (8446466, 0), (3, 0), (1364230659, 0), (73988, 0), (1701969412864, 0), (41219, 0), (1073783300, 0), (5, 0), (25207297, 0), (1078010371, 0), (8462851, 0), (1207440540416, 0), (73989, 0), (894468611, 0), (6, 0), (1347437057, 0), (1094754818, 0), (1364230659, 0), (24837, 0), (894468611, 0), (1347453442, 0), (24837, 0), (894468611, 0), (8430084, 0), (25828598528, 0), (58794498, 0), (73984, 0), (24837, 0), (1, 0), (1654669763328, 0), (5, 0), (1347453443, 0), (2, 0), (57601, 0), (3, 0), (25811804928, 0), (73988, 0), (93344258, 0), (1112572418, 0), (57602, 0), (1364230659, 0), (3, 0), (0, 0), (1094771202, 0), (894468610, 0), (1052931, 0), (1094787586, 0), (3, 0), (1073799684, 0)]
  | 7, 0 => [(57602, 0), (8413696, 0), (42000896, 0), (41217, 0), (8446466, 0), (1107304960, 0), (1081602, 0), (8430080, 0), (1081601, 0), (24832, 0), (1102082, 0), (92815872, 0), (73985, 0), (8462848, 0), (2, 0), (73988, 0), (73988, 0), (809525760, 0), (5, 0), (1091060224, 0), (1128342016, 0), (1347453440, 0), (42017284, 0), (1081602, 0), (8450, 0), (8446464, 0), (73988, 0), (42017284, 0), (58794499, 0), (58794499, 0), (1347469828, 0), (73988, 0), (42017284, 0), (24833, 0), (25223681, 0), (1078010368, 0), (42000897, 0), (57601, 0), (58794498, 0), (73988, 0), (73987, 0), (42017284, 0), (1052931, 0), (25240065, 0), (5, 0), (2, 0), (73986, 0), (1081603, 0), (75555328, 0), (819460, 0), (73985, 0), (2, 0), (1081601, 0), (73988, 0), (42017280, 0), (1347469828, 0), (1097988, 0), (352395776, 0), (42017280, 0), (8462851, 0), (1065217, 0), (2, 0), (8430080, 0), (1162363392, 0)]
  | 7, 1 => [(1102082, 0), (73985, 0), (1, 0), (73987, 0), (553722369, 0), (1128309248, 0), (8462851, 0), (893460992, 0), (894468608, 0), (42000900, 0), (1069314, 0), (25223680, 0), (1, 0), (0, 0), (893460992, 0), (24833, 0), (1343279616, 0), (57605, 0), (4, 0), (8451, 0), (73987, 0), (58794496, 0), (1081602, 0), (1077977600, 0), (73986, 0), (58794496, 0), (42000898, 0), (8452, 0), (42000900, 0), (8462848, 0), (25207297, 0), (8451, 0), (41218, 0), (352395776, 0), (41220, 0), (8413696, 0), (1364230660, 0), (57604, 0), (4, 0), (73985, 0), (819460, 0), (1364230660, 0), (25223680, 0), (1376522752, 0), (73985, 0), (8446464, 0), (73986, 0), (1364230660, 0), (1347437057, 0), (5, 0), (1, 0), (73987, 0), (819457, 0), (73988, 0), (58794498, 0), (73988, 0), (1081602, 0), (8450, 0), (41220, 0), (3, 0), (819457, 0), (42000896, 0), (1097988, 0), (809574912, 0)]
  | 7, 2 => [(5, 0), (42000896, 0), (4, 0), (8430080, 0), (41219, 0), (1097985, 0), (58794497, 0), (8462850, 0), (8462848, 0), (6, 0), (57601, 0), (8450, 0), (8451, 0), (73985, 0), (41220, 0), (1081604, 0), (2, 0), (8462848, 0), (819460, 0), (41219, 0), (25207296, 0), (73988, 0), (8462848, 0), (8430080, 0), (73984, 0), (42017281, 0), (1102083, 0), (1347453440, 0), (1069314, 0), (809574912, 0), (1081604, 0), (8448, 0), (42000898, 0), (41217, 0), (57601, 0), (809542144, 0), (620831232, 0), (4, 0), (57601, 0), (57600, 0), (1090527744, 0), (42017280, 0), (5, 0), (1081604, 0), (42000897, 0), (553722368, 0), (58794496, 0), (8430082, 0), (1097985, 0), (73985, 0), (1347453442, 0), (57600, 0), (41219, 0), (41218, 0), (57603, 0), (790784, 0), (73986, 0), (41216, 0), (3, 0), (1081604, 0), (2, 0), (1360056832, 0), (8430082, 0), (809542144, 0)]
  | 7, 3 => [(1052931, 0), (8450, 0), (540929, 0), (58794500, 0), (1052931, 0), (8451, 0), (1081604, 0), (58794496, 0), (73985, 0), (8451, 0), (58794500, 0), (1048836, 0), (8413696, 0), (58794500, 0), (1102083, 0), (42017281, 0), (73987, 0), (92815872, 0), (1107837441, 0), (8452, 0), (42017283, 0), (1065217, 0), (856323, 0), (8448, 0), (8451, 0), (1081601, 0), (42017283, 0), (0, 0), (73988, 0), (894452224, 0), (24833, 0), (1052931, 0), (4, 0), (4, 0), (57601, 0), (1102083, 0), (3, 0), (856323, 0), (75522560, 0), (58794496, 0), (1347453442, 0), (25240064, 0), (856322, 0), (540929, 0), (893460992, 0), (73985, 0), (893927936, 0), (2, 0), (41218, 0), (1347453440, 0), (1102081, 0), (73986, 0), (42000896, 0), (41217, 0), (1102083, 0), (1102082, 0), (1052930, 0), (1158418944, 0), (8446464, 0), (809525760, 0), (2, 0), (73988, 0), (856323, 0), (73987, 0)]
  | 7, 4 => [(1097985, 0), (24837, 0), (3, 0), (57604, 0), (1, 0), (25240064, 0), (553705984, 0), (25223681, 0), (73985, 0), (73985, 0), (1048836, 0), (8450, 0), (73988, 0), (73987, 0), (2, 0), (73986, 0), (41220, 0), (1081601, 0), (1052928, 0), (73987, 0), (1347453440, 0), (42000896, 0), (42017280, 0), (803073, 0), (25240064, 0), (25207296, 0), (58794498, 0), (73985, 0), (553656832, 0), (1364230660, 0), (1364230659, 0), (5, 0), (41218, 0), (1, 0), (352395776, 0), (73987, 0), (893460993, 0), (1069314, 0), (8413696, 0), (73986, 0), (1102081, 0), (57604, 0), (1376834048, 0), (1376784896, 0), (25240064, 0), (1085699, 0), (1, 0), (42000897, 0), (25207296, 0), (1081603, 0), (3, 0), (41217, 0), (57604, 0), (1, 0), (25240065, 0), (8451, 0), (73989, 0), (8450, 0), (25207296, 0), (8448, 0), (8462850, 0), (73987, 0), (73987, 0), (93356544, 0)]
  | 7, 5 => [(4, 0), (1091060224, 0), (8450, 0), (3, 0), (8450, 0), (2, 0), (8451, 0), (2, 0), (1081604, 0), (5, 0), (25207296, 0), (1102082, 0), (2, 0), (58794498, 0), (540929, 0), (1052931, 0), (73988, 0), (540929, 0), (57600, 0), (24833, 0), (1081601, 0), (8462848, 0), (57603, 0), (893460992, 0), (1065217, 0), (540929, 0), (1052931, 0), (24833, 0), (25207297, 0), (25240064, 0), (790787, 0), (49412, 0), (1343279616, 0), (25240065, 0), (823554, 0), (41218, 0), (540929, 0), (73984, 0), (1052931, 0), (8430082, 0), (41218, 0), (3, 0), (3, 0), (1, 0), (8446464, 0), (57605, 0), (856322, 0), (1085698, 0), (1, 0), (57605, 0), (1347469828, 0), (1347437057, 0), (57600, 0), (73986, 0), (93377024, 0), (1081604, 0), (528642, 0), (1360056832, 0), (809574912, 0), (1, 0), (819460, 0), (540928, 0), (73988, 0), (823554, 0)]
  | 7, 6 => [(25240064, 0), (823555, 0), (1376522752, 0), (803073, 0), (803073, 0), (25207297, 0), (1347453440, 0), (73987, 0), (41217, 0), (42017282, 0), (8450, 0), (58794497, 0), (1, 0), (8452, 0), (93340160, 0), (73988, 0), (5, 0), (75538944, 0), (41219, 0), (42017280, 0), (1102083, 0), (1, 0), (3, 0), (57602, 0), (73986, 0), (57601, 0), (24833, 0), (41218, 0), (73987, 0), (25240064, 0), (57605, 0), (41218, 0), (893927936, 0), (25223680, 0), (1158418944, 0), (1081601, 0), (8462848, 0), (8462848, 0), (57601, 0), (809542144, 0), (73986, 0), (819457, 0), (1347453440, 0), (0, 0), (73986, 0), (25207296, 0), (42000896, 0), (4, 0), (41221, 0), (8413696, 0), (1128276480, 0), (73986, 0), (42017280, 0), (8430084, 0), (42017280, 0), (823554, 0), (24837, 0), (24833, 0), (1097985, 0), (1081602, 0), (8430084, 0), (1090576896, 0), (8446466, 0), (1065216, 0)]
  | 7, 7 => [(2, 0), (8430084, 0), (6, 0), (1081603, 0), (57602, 0), (1158418944, 0), (25207296, 0), (4, 0), (73987, 0), (1052931, 0), (8430080, 0), (8430080, 0), (58794498, 0), (553705984, 0), (73985, 0), (1052930, 0), (5, 0), (41218, 0), (1107354112, 0), (5, 0), (3, 0), (1065217, 0), (41219, 0), (5, 0), (4, 0), (894452224, 0), (73985, 0), (4, 0), (73985, 0), (1085698, 0), (73984, 0), (1081602, 0), (73987, 0), (0, 0), (25207297, 0), (42017281, 0), (58794497, 0), (8451, 0), (8446464, 0), (2, 0), (57602, 0), (4, 0), (8446464, 0), (73984, 0), (73987, 0), (73987, 0), (620831232, 0), (42000899, 0), (73989, 0), (42000898, 0), (1097985, 0), (73988, 0), (24833, 0), (790786, 0), (57603, 0), (73987, 0), (1069314, 0), (73987, 0), (42000899, 0), (73986, 0), (790786, 0), (5, 0), (8446466, 0), (41216, 0)]
  | 7, 8 => [(42017280, 0), (42000897, 0), (24832, 0), (540929, 0), (73989, 0), (41219, 0), (25223680, 0), (1347453442, 0), (540929, 0), (57602, 0), (0, 0), (57602, 0), (8462848, 0), (41218, 0), (92815872, 0), (73987, 0), (0, 0), (24837, 0), (1347453442, 0), (73986, 0), (57603, 0), (1102081, 0), (0, 0), (790786, 0), (25223680, 0), (1158169088, 0), (73986, 0), (2, 0), (58794496, 0), (1, 0), (73986, 0), (57601, 0), (24837, 0), (73984, 0), (41220, 0), (24832, 0), (42017280, 0), (894468608, 0), (8462848, 0), (2, 0), (823554, 0), (8462852, 0), (73989, 0), (73986, 0), (73985, 0), (41220, 0), (0, 0), (8462852, 0), (57601, 0), (93356544, 0), (553656832, 0), (8462852, 0), (553722368, 0), (73988, 0), (4, 0), (1048836, 0), (25223680, 0), (1081603, 0), (25240065, 0), (8462852, 0), (41217, 0), (1077993987, 0), (1069314, 0), (1107354112, 0)]
  | 7, 9 => [(893927936, 0), (42017280, 0), (790786, 0), (42000896, 0), (73984, 0), (5, 0), (24833, 0), (1128292864, 0), (24833, 0), (1359745536, 0), (1085699, 0), (73987, 0), (1065217, 0), (24833, 0), (8430080, 0), (8446468, 0), (57602, 0), (41221, 0), (25207296, 0), (8446464, 0), (1052931, 0), (73988, 0), (92815872, 0), (1069314, 0), (1052932, 0), (42017281, 0), (2, 0), (57604, 0), (819460, 0), (8446468, 0), (1052931, 0), (1065217, 0), (5, 0), (8452, 0), (1, 0), (57605, 0), (819460, 0), (58794499, 0), (1052930, 0), (1097988, 0), (42017282, 0), (2, 0), (73985, 0), (1, 0), (41218, 0), (1360056832, 0), (41220, 0), (8446464, 0), (73989, 0), (1376784899, 0), (790787, 0), (8413696, 0), (1347437057, 0), (3, 0), (42000899, 0), (1, 0), (58794499, 0), (1081603, 0), (1, 0), (1107321344, 0), (24837, 0), (73986, 0), (73988, 0), (8450, 0)]
  | 7, 10 => [(5, 0), (1347469828, 0), (25223680, 0), (73984, 0), (8452, 0), (41218, 0), (58794496, 0), (57603, 0), (1, 0), (57601, 0), (41220, 0), (24833, 0), (5, 0), (73989, 0), (25223680, 0), (8413696, 0), (73986, 0), (1052930, 0), (41217, 0), (58794496, 0), (8450, 0), (73986, 0), (57601, 0), (8451, 0), (8430080, 0), (73985, 0), (8413696, 0), (1364230659, 0), (2, 0), (73988, 0), (73989, 0), (1, 0), (73984, 0), (1376784896, 0), (1, 0), (1085699, 0), (25223680, 0), (8450, 0), (57602, 0), (41216, 0), (73986, 0), (893460992, 0), (1, 0), (41220, 0), (73988, 0), (1360007680, 0), (42000896, 0), (8413696, 0), (1343279618, 0), (73988, 0), (6, 0), (1069314, 0), (73985, 0), (790787, 0), (1347453440, 0), (41221, 0), (1069314, 0), (540929, 0), (58794496, 0), (4, 0), (73988, 0), (1081601, 0), (73988, 0), (352395776, 0)]
  | 7, 11 => [(42000896, 0), (8451, 0), (58794496, 0), (73986, 0), (8450, 0), (58794496, 0), (73985, 0), (1128342016, 0), (41221, 0), (42000896, 0), (1091060224, 0), (894468610, 0), (41219, 0), (73986, 0), (73985, 0), (352395776, 0), (57604, 0), (1065216, 0), (1107837440, 0), (0, 0), (1347437057, 0), (73989, 0), (73985, 0), (73986, 0), (803073, 0), (41218, 0), (25240064, 0), (3, 0), (73985, 0), (1065216, 0), (1065217, 0), (823555, 0), (1, 0), (1347453440, 0), (893460992, 0), (93340160, 0), (57604, 0), (42017280, 0), (1081603, 0), (73985, 0), (73984, 0), (1090576896, 0), (8446466, 0), (42017283, 0), (73988, 0), (1, 0), (1052931, 0), (1090593280, 0), (8462851, 0), (24833, 0), (57601, 0), (1097985, 0), (57601, 0), (8462850, 0), (41217, 0), (1128309248, 0), (73986, 0), (41218, 0), (41217, 0), (1077977603, 0), (1107321344, 0), (4, 0), (3, 0), (75506176, 0)]
  | 7, 12 => [(41221, 0), (1162363392, 0), (42000898, 0), (25207296, 0), (8462848, 0), (41217, 0), (553722368, 0), (58794499, 0), (57602, 0), (1097988, 0), (1107370496, 0), (24833, 0), (0, 0), (73989, 0), (57603, 0), (73984, 0), (57603, 0), (8450, 0), (540929, 0), (88154624, 0), (1052930, 0), (1081601, 0), (58794496, 0), (620831232, 0), (25223680, 0), (1085698, 0), (3, 0), (8413696, 0), (73985, 0), (57600, 0), (57603, 0), (73988, 0), (1090560512, 0), (73985, 0), (73988, 0), (856323, 0), (8462848, 0), (73986, 0), (73988, 0), (8462848, 0), (8430082, 0), (1102083, 0), (856322, 0), (2, 0), (92815873, 0), (41218, 0), (1081602, 0), (1, 0), (8452, 0), (57604, 0), (1364230659, 0), (24837, 0), (8430080, 0), (42017283, 0), (42017282, 0), (58794500, 0), (1081604, 0), (1347437057, 0), (73986, 0), (41221, 0), (1, 0), (8413696, 0), (1052931, 0), (58794496, 0)]
  | 7, 13 => [(0, 0), (0, 0), (42000896, 0), (42017283, 0), (1, 0), (8450, 0), (4, 0), (73988, 0), (540929, 0), (823554, 0), (4, 0), (73988, 0), (1052931, 0), (57604, 0), (540928, 0), (41217, 0), (42017281, 0), (41219, 0), (2, 0), (0, 0), (8430080, 0), (3, 0), (1081602, 0), (8430080, 0), (25240064, 0), (57602, 0), (41219, 0), (24833, 0), (73986, 0), (1077993984, 0), (24833, 0), (1347453440, 0), (2, 0), (73987, 0), (1081602, 0), (73987, 0), (553705984, 0), (57603, 0), (73987, 0), (25240064, 0), (1158418944, 0), (41218, 0), (1052931, 0), (24833, 0), (42000896, 0), (3, 0), (1347437057, 0), (57604, 0), (24833, 0), (0, 0), (1, 0), (1, 0), (1158169088, 0), (57603, 0), (1364230659, 0), (5, 0), (1085698, 0), (1052932, 0), (25207296, 0), (41218, 0), (590082, 0), (1102081, 0), (8448, 0), (73985, 0)]
  | 7, 14 => [(8462848, 0), (73988, 0), (1364230659, 0), (57603, 0), (25240064, 0), (57602, 0), (1, 0), (57600, 0), (73987, 0), (790786, 0), (1347453442, 0), (1078010371, 0), (8448, 0), (58794498, 0), (1107370496, 0), (73988, 0), (25207296, 0), (25240064, 0), (1347453440, 0), (819460, 0), (42017280, 0), (25240064, 0), (2, 0), (25207296, 0), (57602, 0), (894468611, 0), (57602, 0), (73987, 0), (73985, 0), (8452, 0), (893460992, 0), (25240065, 0), (1102083, 0), (352395776, 0), (1085698, 0), (893460993, 0), (4, 0), (2, 0), (1081604, 0), (24832, 0), (1069314, 0), (73986, 0), (0, 0), (1052931, 0), (58794496, 0), (8462848, 0), (1107837440, 0), (41217, 0), (1052931, 0), (73987, 0), (1347453440, 0), (1097985, 0), (3, 0), (790787, 0), (1085698, 0), (2, 0), (42000898, 0), (5, 0), (73986, 0), (8451, 0), (540929, 0), (73989, 0), (4, 0), (3, 0)]
  | 7, 15 => [(4, 0), (41217, 0), (25207297, 0), (1347469828, 0), (1069314, 0), (57601, 0), (8462848, 0), (73986, 0), (1102080, 0), (8446464, 0), (73986, 0), (88154624, 0), (41219, 0), (41219, 0), (8430080, 0), (1162363392, 0), (73987, 0), (33028, 0), (73988, 0), (1347437057, 0), (57602, 0), (1102081, 0), (73988, 0), (2, 0), (73987, 0), (41220, 0), (1081601, 0), (73985, 0), (24832, 0), (41219, 0), (3, 0), (25240064, 0), (73985, 0), (553656832, 0), (1069314, 0), (8452, 0), (88154624, 0), (41217, 0), (73985, 0), (1065217, 0), (3, 0), (8430080, 0), (58794496, 0), (823554, 0), (1081603, 0), (0, 0), (8462850, 0), (24833, 0), (1102082, 0), (0, 0), (8446464, 0), (73985, 0), (1359745536, 0), (540928, 0), (41218, 0), (1081600, 0), (73986, 0), (3, 0), (73987, 0), (1376834048, 0), (1048836, 0), (57604, 0), (1081603, 0), (42017280, 0)]
  | 7, 16 => [(88154624, 0), (41217, 0), (1052931, 0), (1052931, 0), (25207296, 0), (1081602, 0), (1077993984, 0), (1081601, 0), (41217, 0), (73986, 0), (73987, 0), (41218, 0), (25223681, 0), (1048836, 0), (1102082, 0), (1077961216, 0), (42017280, 0), (57602, 0), (5, 0), (41217, 0), (57601, 0), (42000896, 0), (42017280, 0), (73985, 0), (8446467, 0), (24833, 0), (73987, 0), (1, 0), (41217, 0), (73984, 0), (1052931, 0), (1343279616, 0), (553705985, 0), (8446467, 0), (1069314, 0), (3, 0), (41219, 0), (1090593280, 0), (73986, 0), (8462850, 0), (42017282, 0), (1, 0), (57603, 0), (8451, 0), (3, 0), (41218, 0), (620831232, 0), (1065217, 0), (73985, 0), (8446464, 0), (42017280, 0), (1081602, 0), (73985, 0), (819457, 0), (1, 0), (41218, 0), (73985, 0), (42017280, 0), (5, 0), (24832, 0), (1360007680, 0), (3, 0), (42017281, 0), (41220, 0)]
  | 7, 17 => [(2, 0), (24837, 0), (42017282, 0), (41216, 0), (73985, 0), (1347453442, 0), (73986, 0), (73987, 0), (58794497, 0), (41219, 0), (540933, 0), (8452, 0), (73987, 0), (1, 0), (1097985, 0), (856322, 0), (2, 0), (8448, 0), (73987, 0), (1048836, 0), (73986, 0), (1090560512, 0), (1102082, 0), (25240064, 0), (3, 0), (8452, 0), (73985, 0), (73987, 0), (73988, 0), (73987, 0), (58794496, 0), (1347453440, 0), (41217, 0), (1085698, 0), (41217, 0), (8446464, 0), (41218, 0), (809525760, 0), (1052931, 0), (1048836, 0), (540929, 0), (4, 0), (3, 0), (5, 0), (25223680, 0), (1102082, 0), (1128276480, 0), (41218, 0), (73985, 0), (1065216, 0), (1364230659, 0), (8413696, 0), (1052932, 0), (1097988, 0), (1102083, 0), (1069314, 0), (819460, 0), (8430080, 0), (57604, 0), (41216, 0), (1052931, 0), (790786, 0), (5, 0), (553705984, 0)]
  | 7, 18 => [(8430083, 0), (73986, 0), (1097988, 0), (58794497, 0), (73986, 0), (41220, 0), (1097988, 0), (1078010368, 0), (1, 0), (1090527744, 0), (41217, 0), (2, 0), (25223681, 0), (856323, 0), (5, 0), (553722368, 0), (620831232, 0), (8450, 0), (41219, 0), (1052931, 0), (73985, 0), (41217, 0), (1097988, 0), (2, 0), (8452, 0), (1097988, 0), (0, 0), (25240064, 0), (553656832, 0), (8446467, 0), (8462852, 0), (73987, 0), (1107304960, 0), (73987, 0), (1052931, 0), (8413696, 0), (1347453440, 0), (1347453440, 0), (2, 0), (73987, 0), (352395776, 0), (1364230660, 0), (5, 0), (1128292864, 0), (8446464, 0), (1102082, 0), (1081603, 0), (57602, 0), (2, 0), (1, 0), (1376834048, 0), (894468608, 0), (42000897, 0), (42000899, 0), (1077977600, 0), (8452, 0), (73987, 0), (73986, 0), (1077961216, 0), (73984, 0), (0, 0), (8450, 0), (1052931, 0), (3, 0)]
  | 7, 19 => [(73988, 0), (73989, 0), (0, 0), (24833, 0), (41220, 0), (73986, 0), (2, 0), (1085699, 0), (73986, 0), (73986, 0), (25207296, 0), (73985, 0), (73988, 0), (8430083, 0), (73987, 0), (57601, 0), (8446468, 0), (1052930, 0), (5, 0), (856322, 0), (3, 0), (57602, 0), (8446464, 0), (1081603, 0), (4, 0), (8430083, 0), (41219, 0), (5, 0), (73988, 0), (1347453440, 0), (3, 0), (57603, 0), (1065216, 0), (93340160, 0), (1081601, 0), (0, 0), (1162363392, 0), (41218, 0), (25223680, 0), (41216, 0), (809574912, 0), (1347453440, 0), (57601, 0), (8413696, 0), (73988, 0), (8450, 0), (42017282, 0), (57604, 0), (57602, 0), (41221, 0), (57603, 0), (42000896, 0), (58794496, 0), (73985, 0), (25223680, 0), (41218, 0), (893927937, 0), (8451, 0), (73987, 0), (5, 0), (1360007680, 0), (8462848, 0), (1065216, 0), (0, 0)]
  | 7, 20 => [(1, 0), (93377024, 0), (25240065, 0), (1376784896, 0), (25223680, 0), (1097985, 0), (73988, 0), (2, 0), (8462851, 0), (1085699, 0), (5, 0), (73986, 0), (809525760, 0), (809542144, 0), (73988, 0), (1065216, 0), (5, 0), (25240064, 0), (790787, 0), (57603, 0), (25223681, 0), (1343279619, 0), (57605, 0), (73986, 0), (1162363392, 0), (58794497, 0)]
  | 8, 0 => [(57600, 0), (3, 0), (3, 0), (5, 0), (4, 0), (5, 0), (0, 0), (1102083, 0), (4, 0), (1102083, 0), (57600, 0), (540929, 0), (73985, 0), (1, 0), (1, 0), (1052930, 0), (1, 0), (1102080, 0), (2, 0), (1, 0), (1052928, 0), (5, 0), (24832, 0), (1, 0), (2, 0), (1102080, 0), (790787, 0), (41216, 0), (3, 0), (41219, 0), (3, 0), (1052928, 0), (1065216, 0), (1052928, 0), (3, 0), (3, 0), (8450, 0), (2, 0), (1102082, 0), (4, 0), (1102080, 0), (8448, 0), (73986, 0), (540928, 0), (57603, 0), (73988, 0), (1081600, 0), (5, 0), (57600, 0), (1102081, 0), (540928, 0), (790784, 0), (1081600, 0), (1065217, 0), (1102082, 0), (4, 0), (1, 0), (73985, 0), (73987, 0), (73987, 0), (8448, 0), (2, 0), (8448, 0), (1, 0)]
  | 8, 1 => [(73986, 0), (41219, 0), (41218, 0), (73984, 0), (57604, 0), (2, 0), (2, 0), (790784, 0), (1081602, 0), (540928, 0), (57600, 0), (1081600, 0), (41219, 0), (4, 0), (1081603, 0), (41217, 0), (540929, 0), (1081601, 0), (73984, 0), (24832, 0), (2, 0), (73984, 0), (3, 0), (3, 0), (2, 0), (24832, 0), (2, 0), (73984, 0), (5, 0), (1097988, 0), (73987, 0), (1052928, 0), (1065217, 0), (1, 0), (24832, 0), (73985, 0), (1052928, 0), (1052931, 0), (57602, 0), (1081600, 0), (41216, 0), (1052928, 0), (1, 0), (24833, 0), (2, 0), (57600, 0), (8448, 0), (790786, 0), (5, 0), (73984, 0), (5, 0), (73987, 0), (1065216, 0), (1081601, 0), (5, 0), (8448, 0), (1102082, 0), (73987, 0), (1081603, 0), (540928, 0), (73984, 0), (3, 0), (819460, 0), (4, 0)]
  | 8, 2 => [(73984, 0), (3, 0), (1, 0), (24832, 0), (1102080, 0), (1, 0), (1, 0), (73984, 0), (1, 0), (57600, 0), (73984, 0), (1, 0), (2, 0), (2, 0), (1081602, 0), (1052930, 0), (41216, 0), (73986, 0), (1065217, 0), (73984, 0), (2, 0), (3, 0), (1081603, 0), (41216, 0), (73984, 0), (73984, 0), (540928, 0), (41216, 0), (1081600, 0), (73985, 0), (1081603, 0), (73986, 0), (0, 0), (1, 0), (4, 0), (1102080, 0), (1102080, 0), (1065216, 0), (8450, 0), (41218, 0), (1, 0), (1, 0), (1, 0), (1065216, 0), (1, 0), (41217, 0), (41218, 0), (1052932, 0), (2, 0), (3, 0), (790784, 0), (3, 0), (5, 0), (3, 0), (73986, 0), (2, 0), (24832, 0), (1065216, 0), (4, 0), (540928, 0), (0, 0), (3, 0), (540928, 0), (1081600, 0)]
  | 8, 3 => [(1081600, 0), (1065217, 0), (1, 0), (790784, 0), (1, 0), (2, 0), (1052932, 0), (1102081, 0), (790787, 0), (2, 0), (57601, 0), (1, 0), (73985, 0), (1052928, 0), (1081600, 0), (540928, 0), (1, 0), (24832, 0), (8452, 0), (3, 0), (3, 0), (4, 0), (2, 0), (0, 0), (4, 0), (73986, 0), (4, 0), (5, 0), (4, 0), (2, 0), (790787, 0), (1102081, 0), (2, 0), (3, 0), (73986, 0), (1052928, 0), (73988, 0), (790787, 0), (73984, 0), (1065216, 0), (1052931, 0), (73985, 0), (790784, 0), (41218, 0), (819460, 0), (57600, 0), (1, 0), (1097988, 0), (3, 0), (790784, 0), (3, 0), (8448, 0), (819460, 0), (540929, 0), (4, 0), (1097988, 0), (1081601, 0), (8451, 0), (2, 0), (4, 0), (1052931, 0), (790786, 0), (2, 0), (790784, 0)]
  | 8, 4 => [(57601, 0), (1052931, 0), (73984, 0), (73984, 0), (73984, 0), (1, 0), (8448, 0), (1065216, 0), (1052931, 0), (1102080, 0), (790784, 0), (41220, 0), (73987, 0), (41220, 0), (57603, 0), (1052928, 0), (57602, 0), (41220, 0), (24833, 0), (2, 0), (1, 0), (4, 0), (41216, 0), (41216, 0), (8451, 0), (1052928, 0), (540929, 0), (8451, 0), (1081600, 0), (3, 0), (57600, 0), (57600, 0), (8448, 0), (1052930, 0), (1052928, 0), (1102083, 0), (1102083, 0), (1065216, 0), (1065216, 0), (73987, 0), (1102082, 0), (1, 0), (73985, 0), (73987, 0), (1102080, 0), (57602, 0), (790784, 0), (73984, 0), (57601, 0), (8450, 0), (8448, 0), (1102080, 0), (1102080, 0), (73984, 0), (0, 0), (3, 0), (3, 0), (790784, 0), (2, 0), (1081602, 0), (73988, 0), (540928, 0), (73988, 0), (1102080, 0)]
  | 8, 5 => [(1081600, 0), (540928, 0), (73988, 0), (73986, 0), (73988, 0), (5, 0), (73985, 0), (73984, 0), (73984, 0), (790786, 0), (1102081, 0), (73985, 0), (540928, 0), (540928, 0), (1081600, 0), (1081600, 0), (57604, 0), (57600, 0), (1, 0), (790784, 0), (1065216, 0), (57604, 0), (41217, 0), (41219, 0), (4, 0), (57600, 0), (24832, 0), (1, 0), (540929, 0), (1081604, 0), (2, 0), (1081601, 0), (1081604, 0), (4, 0), (3, 0), (1081604, 0), (1065217, 0), (24832, 0), (1102080, 0), (1, 0), (4, 0), (2, 0), (3, 0), (41216, 0), (24832, 0), (1052930, 0), (790784, 0), (790784, 0), (2, 0), (1102080, 0), (24832, 0), (1052928, 0), (5, 0), (3, 0), (24833, 0), (2, 0), (5, 0), (5, 0), (540928, 0), (1081600, 0), (8450, 0), (57602, 0), (8448, 0), (540928, 0)]
  | 8, 6 => [(1081600, 0), (73987, 0), (73987, 0), (24833, 0), (1, 0), (73986, 0), (73984, 0), (73986, 0), (73984, 0), (1052928, 0), (1052928, 0), (2, 0), (790784, 0), (24832, 0), (73984, 0), (5, 0), (73984, 0), (1052928, 0), (73984, 0), (41218, 0), (57601, 0), (1102082, 0), (4, 0), (41216, 0), (24832, 0), (5, 0), (8448, 0), (8448, 0), (2, 0), (1081604, 0), (1081603, 0), (41216, 0), (4, 0), (41216, 0), (2, 0), (4, 0), (73985, 0), (1102080, 0), (4, 0), (1065216, 0), (1, 0), (2, 0), (1081602, 0), (1102081, 0), (57602, 0), (1052930, 0), (73984, 0), (73984, 0), (1081602, 0), (790786, 0), (1, 0), (1065216, 0), (1065216, 0), (1, 0), (0, 0), (41217, 0), (73984, 0), (57601, 0), (0, 0), (3, 0), (4, 0), (540929, 0), (1081601, 0), (73984, 0)]
  | 8, 7 => [(1102082, 0), (1052932, 0), (4, 0), (1065217, 0), (1052932, 0), (3, 0), (1052932, 0), (1, 0), (1, 0), (1102081, 0), (73984, 0), (57600, 0), (73985, 0), (41216, 0), (8448, 0), (8452, 0), (5, 0), (8452, 0), (2, 0), (2, 0), (1081602, 0), (540928, 0), (4, 0), (1097988, 0), (24833, 0), (8452, 0), (41216, 0), (1, 0), (73986, 0), (540929, 0), (1081601, 0), (1065216, 0), (1102080, 0), (73988, 0), (41217, 0), (73988, 0), (73988, 0), (1, 0), (73988, 0), (1102083, 0), (73985, 0), (790786, 0), (1065216, 0), (57603, 0), (1, 0), (790784, 0), (540928, 0), (57603, 0), (73986, 0), (0, 0), (3, 0), (540928, 0), (57600, 0), (1081600, 0), (5, 0), (790784, 0), (790784, 0)]
  | 9, 0 => [(4, 0), (4, 0), (4, 0), (1, 0), (3, 0), (2, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (2, 0), (4, 0), (1, 0), (0, 0), (3, 0), (3, 0), (3, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 0), (2, 0), (0, 0), (0, 0), (0, 0)]
  | _, _ => []
def S63_chAt (s i : Nat) : Nat := (S63_chT s (i / 64)).getD (i % 64) 0
def S63_cvAt (s i : Nat) : Nat :=
  let e := (S63_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 20 0 (S63_CN s)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d2_0 roots_d2_0 9 s ws hint
  | 1 => checkCutEntry dom_d1_0 roots_d1_0 8 s ws hint
  | 2 => checkCutEntry dom_d4_4 roots_d4_4 8 s ws hint
  | 3 => checkCutEntry dom_d8_8 roots_d8_8 8 s ws hint
  | 4 => checkCutEntry dom_d16_0 roots_d16_0 8 s ws hint
  | 5 => checkCutEntry dom_d1_1 roots_d1_1 7 s ws hint
  | 6 => checkCutEntry dom_d2_2 roots_d2_2 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · contradiction
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h
def S63_ori (zs : List Nat) : List Nat := zs
theorem S63_ori_ok {u ys} (h : RunD dom_63 S63_goalM u ys) : RunD dom_63 S63_goalM u (S63_ori ys) := h
def S63_Z (s : Nat) := bar dom_63 S63_goalM S63_pairsG S63_r1sG S63_r2sG S63_mpG S63_SD S63_SS S63_NN S63_htAt S63_idxH S63_ori 0 S63_pool6G S63_cutHitH s
theorem S63_z0 : ∀ i, 0 ≤ i → i < 0 → S63_Z 0 i = true := by omega
theorem S63_z1 : ∀ i, 0 ≤ i → i < 0 → S63_Z 1 i = true := by omega
theorem S63_z2 : ∀ i, 0 ≤ i → i < 0 → S63_Z 2 i = true := by omega
theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z4 : ∀ i, 0 ≤ i → i < 3 → S63_Z 4 i = true :=
  span_ok (by decide +kernel : span (S63_Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z5 : ∀ i, 0 ≤ i → i < 12 → S63_Z 5 i = true :=
  span_ok (by decide +kernel : span (S63_Z 5) 12 0 = true)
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
theorem S63_z6_4 : ∀ i, 64 ≤ i → i < 64 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_5 : ∀ i, 80 ≤ i → i < 80 + 3 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 3 80 = true)
theorem S63_z6 : ∀ i, 0 ≤ i → i < 83 → S63_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z6_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z6_1 i (by omega) (by omega) else if h2 : i < 48 then S63_z6_2 i (by omega) (by omega) else if h3 : i < 64 then S63_z6_3 i (by omega) (by omega) else if h4 : i < 80 then S63_z6_4 i (by omega) (by omega) else S63_z6_5 i (by omega) (by omega)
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
theorem S63_z7_6 : ∀ i, 96 ≤ i → i < 96 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_7 : ∀ i, 112 ≤ i → i < 112 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_8 : ∀ i, 128 ≤ i → i < 128 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_9 : ∀ i, 144 ≤ i → i < 144 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_10 : ∀ i, 160 ≤ i → i < 160 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_11 : ∀ i, 176 ≤ i → i < 176 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_12 : ∀ i, 192 ≤ i → i < 192 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_13 : ∀ i, 208 ≤ i → i < 208 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_14 : ∀ i, 224 ≤ i → i < 224 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_15 : ∀ i, 240 ≤ i → i < 240 + 16 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z7_16 : ∀ i, 256 ≤ i → i < 256 + 9 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 9 256 = true)
theorem S63_z7 : ∀ i, 0 ≤ i → i < 265 → S63_Z 7 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z7_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z7_1 i (by omega) (by omega) else if h2 : i < 48 then S63_z7_2 i (by omega) (by omega) else if h3 : i < 64 then S63_z7_3 i (by omega) (by omega) else if h4 : i < 80 then S63_z7_4 i (by omega) (by omega) else if h5 : i < 96 then S63_z7_5 i (by omega) (by omega) else if h6 : i < 112 then S63_z7_6 i (by omega) (by omega) else if h7 : i < 128 then S63_z7_7 i (by omega) (by omega) else if h8 : i < 144 then S63_z7_8 i (by omega) (by omega) else if h9 : i < 160 then S63_z7_9 i (by omega) (by omega) else if h10 : i < 176 then S63_z7_10 i (by omega) (by omega) else if h11 : i < 192 then S63_z7_11 i (by omega) (by omega) else if h12 : i < 208 then S63_z7_12 i (by omega) (by omega) else if h13 : i < 224 then S63_z7_13 i (by omega) (by omega) else if h14 : i < 240 then S63_z7_14 i (by omega) (by omega) else if h15 : i < 256 then S63_z7_15 i (by omega) (by omega) else S63_z7_16 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_0 : ∀ i, 0 ≤ i → i < 0 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_1 : ∀ i, 16 ≤ i → i < 16 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_2 : ∀ i, 32 ≤ i → i < 32 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_3 : ∀ i, 48 ≤ i → i < 48 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_4 : ∀ i, 64 ≤ i → i < 64 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_5 : ∀ i, 80 ≤ i → i < 80 + 16 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8_6 : ∀ i, 96 ≤ i → i < 96 + 8 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 8 96 = true)
theorem S63_z8 : ∀ i, 0 ≤ i → i < 104 → S63_Z 8 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z8_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z8_1 i (by omega) (by omega) else if h2 : i < 48 then S63_z8_2 i (by omega) (by omega) else if h3 : i < 64 then S63_z8_3 i (by omega) (by omega) else if h4 : i < 80 then S63_z8_4 i (by omega) (by omega) else if h5 : i < 96 then S63_z8_5 i (by omega) (by omega) else S63_z8_6 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z9 : ∀ i, 0 ≤ i → i < 12 → S63_Z 9 i = true :=
  span_ok (by decide +kernel : span (S63_Z 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z10 : ∀ i, 0 ≤ i → i < 1 → S63_Z 10 i = true :=
  span_ok (by decide +kernel : span (S63_Z 10) 1 0 = true)
theorem S63_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S63_NN s, S63_Z s i = true := by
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
  · exact fun i hi => S63_z10 i (Nat.zero_le i) hi
def S63_RootG (s : Nat) : Bool :=
  scr dom_63 S63_goalM s S63_pool6G S63_xsM || S63_cutHit s (S63_ori S63_xsM) || found S63_SS S63_NN S63_idx s (S63_ori S63_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_rootChecked : span S63_RootG 6 5 = true := by decide +kernel
theorem S63_proper_failG : ∀ zs ∈ S63_xsM.sublists, zs ≠ S63_xsM → unorientedCov S63_pairsG zs = false := by decide +kernel
theorem S63_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 S63_goalM s S63_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok S63_rootChecked s hmin (by omega)
  unfold S63_RootG at hr
  rw [scr_no S63_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S63_cutHit_sound hcut (S63_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S63_SD_eq (by decide +kernel) S63_ori_ok S63_cutHitH_sound S63_checked s hs _ hf.1 (Run.perm hf.2 (S63_ori_ok h))
theorem S63_noCircuit : Lower dom_63 roots_63 goalT 11 := by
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
theorem low_63 : Lower dom_63 roots_63 goalT 11 := S63_noCircuit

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

theorem hT6 : ∀ r : Fin 64, goalT.testBit r.val = (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalT 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78490__k11_aux

theorem PEqualNP.Outside.V_meta_78490__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672733859839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78490__k11_aux.upper, PEqualNP.Outside.V_meta_78490__k11_aux.lower⟩
