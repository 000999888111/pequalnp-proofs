import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78566__k10_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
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

def goalT : Nat := 16927037073247486080

def dom_d36_4 : Nat := 4042322160
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd36_4_pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (6, 14), (6, 22), (12, 14), (13, 15), (13, 29), (20, 22), (21, 23), (21, 29), (28, 29), (28, 30)]
def Sd36_4_r1sG : List Nat := [5, 6, 6, 6, 12, 13, 13, 20, 21, 21, 28, 28]
def Sd36_4_r2sG : List Nat := [7, 7, 14, 22, 14, 15, 29, 22, 23, 29, 29, 30]
def Sd36_4_mpG : Nat := 2 ^ 12 - 1
def Sd36_4_pool6G : List Nat := []
def Sd36_4_xsM : List Nat := roots_d36_4.map (· &&& dom_d36_4)
def Sd36_4_goalM : Nat := goalT &&& dom_d36_4
def Sd36_4_NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def Sd36_4_dictT : Nat → List Nat
  | 0 => [2694881440, 3233808384, 4026593280, 4042309824, 3233857728, 3768639648, 4042260480, 3772817568, 4034982016, 4042293376, 2694873216, 3221274624, 4039176384, 3772776448, 2155905152, 3772834016, 4042309632, 3758153728, 2694840320, 4042301600, 4039176192, 2684395520, 4037079200, 2692784256, 4039114752, 4026531840, 4042321920, 4026580992, 808464432, 61680, 15728880, 1347440720]
  | _ => []
def Sd36_4_wireAt (i : Nat) : Nat := (Sd36_4_dictT (i / 64)).getD (i % 64) 0
def Sd36_4_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 5, 2, 6], [4, 7, 2, 6], [0, 4, 8, 6], [0, 4, 2, 9], [10, 4, 2, 6], [0, 11, 12, 6], [0, 4, 13, 2], [14, 15, 2, 6], [0, 4, 2, 16], [0, 4, 2, 6], [0, 4, 17, 6], [18, 4, 2, 19], [0, 4, 20, 6], [21, 4, 22, 6], [23, 4, 2, 6], [0, 4, 2, 24], [0, 4, 25, 26], [0, 4, 27, 6]]
  | 4, 0 => [[14, 0, 4, 2, 6], [21, 0, 4, 2, 6], [0, 4, 2, 6, 26], [0, 4, 2, 6, 3], [28, 0, 2, 6], [0, 4, 2, 12, 6], [29, 0, 4, 2, 6], [0, 4, 25, 2, 6], [0, 4, 2, 6, 19], [30, 0, 4, 6], [0, 4, 2, 22, 6], [29, 0, 4, 2], [31, 4, 2, 6], [0, 4, 2, 6], [31, 0, 4, 2, 6], [30, 0, 4, 2, 6], [18, 0, 4, 2, 6], [0, 11, 4, 2, 6], [0, 4, 15, 2, 6], [28, 0, 4, 2, 6], [0, 1, 4, 2, 6]]
  | 5, 0 => [[0, 4, 2, 6]]
  | _, _ => []
def Sd36_4_SS (s j : Nat) : List Nat := ((Sd36_4_stT s (j / 64)).getD (j % 64) []).map Sd36_4_wireAt
def Sd36_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd36_4_SS s j).map (fun w => (w, projBit Sd36_4_r1sG w, projBit Sd36_4_r2sG w))
theorem Sd36_4_SD_eq (s j : Nat) :
    Sd36_4_SD s j = (Sd36_4_SS s j).map (fun w => (w, projBit Sd36_4_r1sG w, projBit Sd36_4_r2sG w)) := rfl
def Sd36_4_htT : Nat → Nat → List Nat
  | 3, 0 => [43666389, 117437189, 903760489, 1054889445, 1622204804, 2031074810, 2267654892, 2335248245, 2424197618, 2684984627, 2721471607, 3276776795, 3291528059, 3375677700, 3425414229, 3497098926, 4006156986, 4181746741, 4243699321]
  | 4, 0 => [332651445, 474675403, 543955049, 603283314, 905011933, 1309325998, 1636206799, 1977862147, 2034781479, 2040620335, 2351926658, 2654190738, 2699904888, 2721471607, 2743038326, 2972170418, 3003367686, 3081155313, 3325955947, 3669783958, 3908642768]
  | 5, 0 => [2721471607]
  | _, _ => []
def Sd36_4_htAt (s i : Nat) : Nat := (Sd36_4_htT s (i / 64)).getD (i % 64) 0
def Sd36_4_idxH (s h : Nat) : Nat := bsr (Sd36_4_htAt s) h 20 0 (Sd36_4_NN s)
def Sd36_4_idx (s : Nat) (zs : List Nat) : Nat := Sd36_4_idxH s (hk 0 zs)
def Sd36_4_CN : Nat → Nat
  | _ => 0
def Sd36_4_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd36_4_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd36_4_chAt (s i : Nat) : Nat := (Sd36_4_chT s (i / 64)).getD (i % 64) 0
def Sd36_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd36_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd36_4_cidxH (s h : Nat) : Nat := bsr (Sd36_4_chAt s) h 20 0 (Sd36_4_CN s)
def Sd36_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd36_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd36_4_cidxH s h
  decide (i < Sd36_4_CN s) && (Sd36_4_chAt s i == h) && Sd36_4_checkCutByIdx s ws (Sd36_4_cvAt s i)
def Sd36_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd36_4_cutHitH s (hk 0 ws) ws
theorem Sd36_4_cutHitH_sound {u ys} (h : Sd36_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d36_4 Sd36_4_goalM u ys := by
  unfold Sd36_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd36_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd36_4_cutHit_sound {u ys} (h : Sd36_4_cutHit u ys = true) : ¬ RunD dom_d36_4 Sd36_4_goalM u ys := Sd36_4_cutHitH_sound h
def Sd36_4_ori (zs : List Nat) : List Nat := zs
theorem Sd36_4_ori_ok {u ys} (h : RunD dom_d36_4 Sd36_4_goalM u ys) : RunD dom_d36_4 Sd36_4_goalM u (Sd36_4_ori ys) := h
def Sd36_4_Z (s : Nat) := bar dom_d36_4 Sd36_4_goalM Sd36_4_pairsG Sd36_4_r1sG Sd36_4_r2sG Sd36_4_mpG Sd36_4_SD Sd36_4_SS Sd36_4_NN Sd36_4_htAt Sd36_4_idxH Sd36_4_ori 0 Sd36_4_pool6G Sd36_4_cutHitH s
theorem Sd36_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd36_4_Z 0 i = true := by omega
theorem Sd36_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd36_4_Z 1 i = true := by omega
theorem Sd36_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd36_4_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_z3_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd36_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd36_4_Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_z3_1 : ∀ i, 16 ≤ i → i < 16 + 3 → Sd36_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd36_4_Z 3) 3 16 = true)
theorem Sd36_4_z3 : ∀ i, 0 ≤ i → i < 19 → Sd36_4_Z 3 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd36_4_z3_0 i (by omega) (by omega) else Sd36_4_z3_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd36_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd36_4_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_z4_1 : ∀ i, 16 ≤ i → i < 16 + 5 → Sd36_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd36_4_Z 4) 5 16 = true)
theorem Sd36_4_z4 : ∀ i, 0 ≤ i → i < 21 → Sd36_4_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd36_4_z4_0 i (by omega) (by omega) else Sd36_4_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_z5 : ∀ i, 0 ≤ i → i < 1 → Sd36_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd36_4_Z 5) 1 0 = true)
theorem Sd36_4_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd36_4_NN s, Sd36_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd36_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_4_z5 i (Nat.zero_le i) hi
def Sd36_4_RootG (s : Nat) : Bool :=
  scr dom_d36_4 Sd36_4_goalM s Sd36_4_pool6G Sd36_4_xsM || Sd36_4_cutHit s (Sd36_4_ori Sd36_4_xsM) || found Sd36_4_SS Sd36_4_NN Sd36_4_idx s (Sd36_4_ori Sd36_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_4_rootChecked : span Sd36_4_RootG 3 3 = true := by decide +kernel
theorem Sd36_4_proper_failG : ∀ zs ∈ Sd36_4_xsM.sublists, zs ≠ Sd36_4_xsM → unorientedCov Sd36_4_pairsG zs = false := by decide +kernel
theorem Sd36_4_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d36_4 Sd36_4_goalM s Sd36_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd36_4_rootChecked s hmin (by omega)
  unfold Sd36_4_RootG at hr
  rw [scr_no Sd36_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd36_4_cutHit_sound hcut (Sd36_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd36_4_SD_eq (by decide +kernel) Sd36_4_ori_ok Sd36_4_cutHitH_sound Sd36_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd36_4_ori_ok h))
theorem Sd36_4_noCircuit : Lower dom_d36_4 roots_d36_4 goalT 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d36_4 goalT := by
    have h0 : isConstB dom_d36_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd36_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd36_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd36_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd36_4_xsM
  · subst heq; exact Sd36_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd36_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd36_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 6 := Sd36_4_noCircuit

def dom_d7_5 : Nat := 2314885530818453536
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd7_5_pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (21, 29), (21, 53), (37, 45), (37, 53)]
def Sd7_5_r1sG : List Nat := [13, 13, 21, 21, 37, 37]
def Sd7_5_r2sG : List Nat := [29, 45, 29, 53, 45, 53]
def Sd7_5_mpG : Nat := 2 ^ 6 - 1
def Sd7_5_pool6G : List Nat := []
def Sd7_5_xsM : List Nat := roots_d7_5.map (· &&& dom_d7_5)
def Sd7_5_goalM : Nat := goalT &&& dom_d7_5
def Sd7_5_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd7_5_dictT : Nat → List Nat
  | 0 => [2305878194122661888, 2314850209007403008, 2314885530279477248]
  | _ => []
def Sd7_5_wireAt (i : Nat) : Nat := (Sd7_5_dictT (i / 64)).getD (i % 64) 0
def Sd7_5_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd7_5_SS (s j : Nat) : List Nat := ((Sd7_5_stT s (j / 64)).getD (j % 64) []).map Sd7_5_wireAt
def Sd7_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w))
theorem Sd7_5_SD_eq (s j : Nat) :
    Sd7_5_SD s j = (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w)) := rfl
def Sd7_5_htT : Nat → Nat → List Nat
  | 2, 0 => [2931322423]
  | 3, 0 => [2931322423]
  | _, _ => []
def Sd7_5_htAt (s i : Nat) : Nat := (Sd7_5_htT s (i / 64)).getD (i % 64) 0
def Sd7_5_idxH (s h : Nat) : Nat := bsr (Sd7_5_htAt s) h 20 0 (Sd7_5_NN s)
def Sd7_5_idx (s : Nat) (zs : List Nat) : Nat := Sd7_5_idxH s (hk 0 zs)
def Sd7_5_CN : Nat → Nat
  | _ => 0
def Sd7_5_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd7_5_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd7_5_chAt (s i : Nat) : Nat := (Sd7_5_chT s (i / 64)).getD (i % 64) 0
def Sd7_5_cvAt (s i : Nat) : Nat :=
  let e := (Sd7_5_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_5_cidxH (s h : Nat) : Nat := bsr (Sd7_5_chAt s) h 20 0 (Sd7_5_CN s)
def Sd7_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd7_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd7_5_cidxH s h
  decide (i < Sd7_5_CN s) && (Sd7_5_chAt s i == h) && Sd7_5_checkCutByIdx s ws (Sd7_5_cvAt s i)
def Sd7_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_5_cutHitH s (hk 0 ws) ws
theorem Sd7_5_cutHitH_sound {u ys} (h : Sd7_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_5 Sd7_5_goalM u ys := by
  unfold Sd7_5_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd7_5_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd7_5_cutHit_sound {u ys} (h : Sd7_5_cutHit u ys = true) : ¬ RunD dom_d7_5 Sd7_5_goalM u ys := Sd7_5_cutHitH_sound h
def Sd7_5_ori (zs : List Nat) : List Nat := zs
theorem Sd7_5_ori_ok {u ys} (h : RunD dom_d7_5 Sd7_5_goalM u ys) : RunD dom_d7_5 Sd7_5_goalM u (Sd7_5_ori ys) := h
def Sd7_5_Z (s : Nat) := bar dom_d7_5 Sd7_5_goalM Sd7_5_pairsG Sd7_5_r1sG Sd7_5_r2sG Sd7_5_mpG Sd7_5_SD Sd7_5_SS Sd7_5_NN Sd7_5_htAt Sd7_5_idxH Sd7_5_ori 0 Sd7_5_pool6G Sd7_5_cutHitH s
theorem Sd7_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_5_Z 0 i = true := by omega
theorem Sd7_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_5_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z2 : ∀ i, 0 ≤ i → i < 1 → Sd7_5_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 3) 1 0 = true)
theorem Sd7_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd7_5_NN s, Sd7_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z3 i (Nat.zero_le i) hi
def Sd7_5_RootG (s : Nat) : Bool :=
  scr dom_d7_5 Sd7_5_goalM s Sd7_5_pool6G Sd7_5_xsM || Sd7_5_cutHit s (Sd7_5_ori Sd7_5_xsM) || found Sd7_5_SS Sd7_5_NN Sd7_5_idx s (Sd7_5_ori Sd7_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_rootChecked : span Sd7_5_RootG 2 2 = true := by decide +kernel
theorem Sd7_5_proper_failG : ∀ zs ∈ Sd7_5_xsM.sublists, zs ≠ Sd7_5_xsM → unorientedCov Sd7_5_pairsG zs = false := by decide +kernel
theorem Sd7_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d7_5 Sd7_5_goalM s Sd7_5_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_5_rootChecked s hmin (by omega)
  unfold Sd7_5_RootG at hr
  rw [scr_no Sd7_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_5_cutHit_sound hcut (Sd7_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_5_SD_eq (by decide +kernel) Sd7_5_ori_ok Sd7_5_cutHitH_sound Sd7_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_5_ori_ok h))
theorem Sd7_5_noCircuit : Lower dom_d7_5 roots_d7_5 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d7_5 goalT := by
    have h0 : isConstB dom_d7_5 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd7_5_xsM ∧ ws.Perm zs := by
    refine ⟨Sd7_5_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd7_5_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd7_5_xsM
  · subst heq; exact Sd7_5_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd7_5_pairsG (by decide +kernel) hrun'
    have hbad := Sd7_5_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 4 := Sd7_5_noCircuit

def dom_d5_5 : Nat := 11574427654092267680
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9259542123273814144, 5, 7)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d6_4 : Nat := 3472328296227680304
def roots_d6_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d6_4 : Lower dom_d6_4 roots_d6_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2314885530818453536, 28, 29)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d44_36 : Nat := 67555025202708480
def roots_d44_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def Sd44_36_pairsG : List (Nat × Nat) := [(37, 39), (37, 53), (38, 39), (38, 54), (52, 53), (52, 54)]
def Sd44_36_r1sG : List Nat := [37, 37, 38, 38, 52, 52]
def Sd44_36_r2sG : List Nat := [39, 53, 39, 54, 53, 54]
def Sd44_36_mpG : Nat := 2 ^ 6 - 1
def Sd44_36_pool6G : List Nat := []
def Sd44_36_xsM : List Nat := roots_d44_36.map (· &&& dom_d44_36)
def Sd44_36_goalM : Nat := goalT &&& dom_d44_36
def Sd44_36_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd44_36_dictT : Nat → List Nat
  | 0 => [45036683468472320, 54044020162166784, 67553994410557440]
  | _ => []
def Sd44_36_wireAt (i : Nat) : Nat := (Sd44_36_dictT (i / 64)).getD (i % 64) 0
def Sd44_36_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd44_36_SS (s j : Nat) : List Nat := ((Sd44_36_stT s (j / 64)).getD (j % 64) []).map Sd44_36_wireAt
def Sd44_36_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd44_36_SS s j).map (fun w => (w, projBit Sd44_36_r1sG w, projBit Sd44_36_r2sG w))
theorem Sd44_36_SD_eq (s j : Nat) :
    Sd44_36_SD s j = (Sd44_36_SS s j).map (fun w => (w, projBit Sd44_36_r1sG w, projBit Sd44_36_r2sG w)) := rfl
def Sd44_36_htT : Nat → Nat → List Nat
  | 2, 0 => [3483960595]
  | 3, 0 => [3483960595]
  | _, _ => []
def Sd44_36_htAt (s i : Nat) : Nat := (Sd44_36_htT s (i / 64)).getD (i % 64) 0
def Sd44_36_idxH (s h : Nat) : Nat := bsr (Sd44_36_htAt s) h 20 0 (Sd44_36_NN s)
def Sd44_36_idx (s : Nat) (zs : List Nat) : Nat := Sd44_36_idxH s (hk 0 zs)
def Sd44_36_CN : Nat → Nat
  | _ => 0
def Sd44_36_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd44_36_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd44_36_chAt (s i : Nat) : Nat := (Sd44_36_chT s (i / 64)).getD (i % 64) 0
def Sd44_36_cvAt (s i : Nat) : Nat :=
  let e := (Sd44_36_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd44_36_cidxH (s h : Nat) : Nat := bsr (Sd44_36_chAt s) h 20 0 (Sd44_36_CN s)
def Sd44_36_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd44_36_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd44_36_cidxH s h
  decide (i < Sd44_36_CN s) && (Sd44_36_chAt s i == h) && Sd44_36_checkCutByIdx s ws (Sd44_36_cvAt s i)
def Sd44_36_cutHit (s : Nat) (ws : List Nat) : Bool := Sd44_36_cutHitH s (hk 0 ws) ws
theorem Sd44_36_cutHitH_sound {u ys} (h : Sd44_36_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d44_36 Sd44_36_goalM u ys := by
  unfold Sd44_36_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd44_36_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd44_36_cutHit_sound {u ys} (h : Sd44_36_cutHit u ys = true) : ¬ RunD dom_d44_36 Sd44_36_goalM u ys := Sd44_36_cutHitH_sound h
def Sd44_36_ori (zs : List Nat) : List Nat := zs
theorem Sd44_36_ori_ok {u ys} (h : RunD dom_d44_36 Sd44_36_goalM u ys) : RunD dom_d44_36 Sd44_36_goalM u (Sd44_36_ori ys) := h
def Sd44_36_Z (s : Nat) := bar dom_d44_36 Sd44_36_goalM Sd44_36_pairsG Sd44_36_r1sG Sd44_36_r2sG Sd44_36_mpG Sd44_36_SD Sd44_36_SS Sd44_36_NN Sd44_36_htAt Sd44_36_idxH Sd44_36_ori 0 Sd44_36_pool6G Sd44_36_cutHitH s
theorem Sd44_36_z0 : ∀ i, 0 ≤ i → i < 0 → Sd44_36_Z 0 i = true := by omega
theorem Sd44_36_z1 : ∀ i, 0 ≤ i → i < 0 → Sd44_36_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_36_z2 : ∀ i, 0 ≤ i → i < 1 → Sd44_36_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd44_36_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_36_z3 : ∀ i, 0 ≤ i → i < 1 → Sd44_36_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd44_36_Z 3) 1 0 = true)
theorem Sd44_36_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd44_36_NN s, Sd44_36_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd44_36_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_36_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_36_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_36_z3 i (Nat.zero_le i) hi
def Sd44_36_RootG (s : Nat) : Bool :=
  scr dom_d44_36 Sd44_36_goalM s Sd44_36_pool6G Sd44_36_xsM || Sd44_36_cutHit s (Sd44_36_ori Sd44_36_xsM) || found Sd44_36_SS Sd44_36_NN Sd44_36_idx s (Sd44_36_ori Sd44_36_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_36_rootChecked : span Sd44_36_RootG 2 2 = true := by decide +kernel
theorem Sd44_36_proper_failG : ∀ zs ∈ Sd44_36_xsM.sublists, zs ≠ Sd44_36_xsM → unorientedCov Sd44_36_pairsG zs = false := by decide +kernel
theorem Sd44_36_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d44_36 Sd44_36_goalM s Sd44_36_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd44_36_rootChecked s hmin (by omega)
  unfold Sd44_36_RootG at hr
  rw [scr_no Sd44_36_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd44_36_cutHit_sound hcut (Sd44_36_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd44_36_SD_eq (by decide +kernel) Sd44_36_ori_ok Sd44_36_cutHitH_sound Sd44_36_checked s hs _ hf.1 (Run.perm hf.2 (Sd44_36_ori_ok h))
theorem Sd44_36_noCircuit : Lower dom_d44_36 roots_d44_36 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d44_36 goalT := by
    have h0 : isConstB dom_d44_36 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd44_36_xsM ∧ ws.Perm zs := by
    refine ⟨Sd44_36_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd44_36_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd44_36_xsM
  · subst heq; exact Sd44_36_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd44_36_pairsG (by decide +kernel) hrun'
    have hbad := Sd44_36_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d44_36 : Lower dom_d44_36 roots_d44_36 goalT 4 := Sd44_36_noCircuit

def dom_d12_4 : Nat := 67555025218437360
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(67555025202708480, 21, 53)] (by decide +kernel) (by decide +kernel) low_d44_36

def dom_d52_36 : Nat := 264913582817280
def roots_d52_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def Sd52_36_pairsG : List (Nat × Nat) := [(37, 39), (37, 45), (38, 39), (38, 46), (44, 45), (44, 46)]
def Sd52_36_r1sG : List Nat := [37, 37, 38, 38, 44, 44]
def Sd52_36_r2sG : List Nat := [39, 45, 39, 46, 45, 46]
def Sd52_36_mpG : Nat := 2 ^ 6 - 1
def Sd52_36_pool6G : List Nat := []
def Sd52_36_xsM : List Nat := roots_d52_36.map (· &&& dom_d52_36)
def Sd52_36_goalM : Nat := goalT &&& dom_d52_36
def Sd52_36_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd52_36_dictT : Nat → List Nat
  | 0 => [176609055211520, 211930866253824, 263882790666240]
  | _ => []
def Sd52_36_wireAt (i : Nat) : Nat := (Sd52_36_dictT (i / 64)).getD (i % 64) 0
def Sd52_36_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd52_36_SS (s j : Nat) : List Nat := ((Sd52_36_stT s (j / 64)).getD (j % 64) []).map Sd52_36_wireAt
def Sd52_36_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd52_36_SS s j).map (fun w => (w, projBit Sd52_36_r1sG w, projBit Sd52_36_r2sG w))
theorem Sd52_36_SD_eq (s j : Nat) :
    Sd52_36_SD s j = (Sd52_36_SS s j).map (fun w => (w, projBit Sd52_36_r1sG w, projBit Sd52_36_r2sG w)) := rfl
def Sd52_36_htT : Nat → Nat → List Nat
  | 2, 0 => [1344271746]
  | 3, 0 => [1344271746]
  | _, _ => []
def Sd52_36_htAt (s i : Nat) : Nat := (Sd52_36_htT s (i / 64)).getD (i % 64) 0
def Sd52_36_idxH (s h : Nat) : Nat := bsr (Sd52_36_htAt s) h 20 0 (Sd52_36_NN s)
def Sd52_36_idx (s : Nat) (zs : List Nat) : Nat := Sd52_36_idxH s (hk 0 zs)
def Sd52_36_CN : Nat → Nat
  | _ => 0
def Sd52_36_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd52_36_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd52_36_chAt (s i : Nat) : Nat := (Sd52_36_chT s (i / 64)).getD (i % 64) 0
def Sd52_36_cvAt (s i : Nat) : Nat :=
  let e := (Sd52_36_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd52_36_cidxH (s h : Nat) : Nat := bsr (Sd52_36_chAt s) h 20 0 (Sd52_36_CN s)
def Sd52_36_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd52_36_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd52_36_cidxH s h
  decide (i < Sd52_36_CN s) && (Sd52_36_chAt s i == h) && Sd52_36_checkCutByIdx s ws (Sd52_36_cvAt s i)
def Sd52_36_cutHit (s : Nat) (ws : List Nat) : Bool := Sd52_36_cutHitH s (hk 0 ws) ws
theorem Sd52_36_cutHitH_sound {u ys} (h : Sd52_36_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d52_36 Sd52_36_goalM u ys := by
  unfold Sd52_36_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd52_36_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd52_36_cutHit_sound {u ys} (h : Sd52_36_cutHit u ys = true) : ¬ RunD dom_d52_36 Sd52_36_goalM u ys := Sd52_36_cutHitH_sound h
def Sd52_36_ori (zs : List Nat) : List Nat := zs
theorem Sd52_36_ori_ok {u ys} (h : RunD dom_d52_36 Sd52_36_goalM u ys) : RunD dom_d52_36 Sd52_36_goalM u (Sd52_36_ori ys) := h
def Sd52_36_Z (s : Nat) := bar dom_d52_36 Sd52_36_goalM Sd52_36_pairsG Sd52_36_r1sG Sd52_36_r2sG Sd52_36_mpG Sd52_36_SD Sd52_36_SS Sd52_36_NN Sd52_36_htAt Sd52_36_idxH Sd52_36_ori 0 Sd52_36_pool6G Sd52_36_cutHitH s
theorem Sd52_36_z0 : ∀ i, 0 ≤ i → i < 0 → Sd52_36_Z 0 i = true := by omega
theorem Sd52_36_z1 : ∀ i, 0 ≤ i → i < 0 → Sd52_36_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_36_z2 : ∀ i, 0 ≤ i → i < 1 → Sd52_36_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd52_36_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_36_z3 : ∀ i, 0 ≤ i → i < 1 → Sd52_36_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd52_36_Z 3) 1 0 = true)
theorem Sd52_36_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd52_36_NN s, Sd52_36_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd52_36_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_36_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_36_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd52_36_z3 i (Nat.zero_le i) hi
def Sd52_36_RootG (s : Nat) : Bool :=
  scr dom_d52_36 Sd52_36_goalM s Sd52_36_pool6G Sd52_36_xsM || Sd52_36_cutHit s (Sd52_36_ori Sd52_36_xsM) || found Sd52_36_SS Sd52_36_NN Sd52_36_idx s (Sd52_36_ori Sd52_36_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd52_36_rootChecked : span Sd52_36_RootG 2 2 = true := by decide +kernel
theorem Sd52_36_proper_failG : ∀ zs ∈ Sd52_36_xsM.sublists, zs ≠ Sd52_36_xsM → unorientedCov Sd52_36_pairsG zs = false := by decide +kernel
theorem Sd52_36_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d52_36 Sd52_36_goalM s Sd52_36_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd52_36_rootChecked s hmin (by omega)
  unfold Sd52_36_RootG at hr
  rw [scr_no Sd52_36_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd52_36_cutHit_sound hcut (Sd52_36_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd52_36_SD_eq (by decide +kernel) Sd52_36_ori_ok Sd52_36_cutHitH_sound Sd52_36_checked s hs _ hf.1 (Run.perm hf.2 (Sd52_36_ori_ok h))
theorem Sd52_36_noCircuit : Lower dom_d52_36 roots_d52_36 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d52_36 goalT := by
    have h0 : isConstB dom_d52_36 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd52_36_xsM ∧ ws.Perm zs := by
    refine ⟨Sd52_36_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd52_36_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd52_36_xsM
  · subst heq; exact Sd52_36_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd52_36_pairsG (by decide +kernel) hrun'
    have hbad := Sd52_36_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d52_36 : Lower dom_d52_36 roots_d52_36 goalT 4 := Sd52_36_noCircuit

def dom_d20_4 : Nat := 264913582878960
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(264913582817280, 13, 45)] (by decide +kernel) (by decide +kernel) low_d52_36

def dom_d36_36 : Nat := 17361641477096079360
def roots_d36_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d36_36 : Lower dom_d36_36 roots_d36_36 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(17294086451893370880, 37, 45)] (by decide +kernel) (by decide +kernel) low_d44_36

def dom_d4_4 : Nat := 17361641481138401520
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd4_4_pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (6, 14), (6, 22), (12, 14), (13, 15), (13, 29), (13, 45), (20, 22), (21, 23), (21, 29), (21, 53), (28, 29), (28, 30), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62)]
def Sd4_4_r1sG : List Nat := [5, 6, 6, 6, 12, 13, 13, 13, 20, 21, 21, 21, 28, 28, 37, 37, 37, 38, 38, 38, 44, 44, 52, 52, 60, 60]
def Sd4_4_r2sG : List Nat := [7, 7, 14, 22, 14, 15, 29, 45, 22, 23, 29, 53, 29, 30, 39, 45, 53, 39, 46, 54, 45, 46, 53, 54, 61, 62]
def Sd4_4_mpG : Nat := 2 ^ 26 - 1
def Sd4_4_pool6G : List Nat := []
def Sd4_4_xsM : List Nat := roots_d4_4.map (· &&& dom_d4_4)
def Sd4_4_goalM : Nat := goalT &&& dom_d4_4
def Sd4_4_NN : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 8
  | 7 => 1
  | _ => 0
def Sd4_4_dictT : Nat → List Nat
  | 0 => [11574427654092267680, 13889313184910721216, 17294086455919964160, 17361376567555522560, 17361640449537785856, 11574427516653314176, 17361641477096079360, 11574392332281217152, 11574427653553291392, 67555025218437360, 3472328296227680304, 264913582878960, 17361641480329937088, 5787213827046133840, 11565420317396476032, 17348130476094714048, 17361640450346250240, 17361588498421825728, 13511005043687472, 17361641274979971264, 11574426966897500160, 52982716575792, 1030792151280]
  | _ => []
def Sd4_4_wireAt (i : Nat) : Nat := (Sd4_4_dictT (i / 64)).getD (i % 64) 0
def Sd4_4_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3, 4], [5, 1, 2, 3, 6]]
  | 5, 0 => [[7, 0, 1, 2, 3, 6], [8, 0, 1, 2, 3], [9, 10, 0, 3, 6], [11, 10, 0, 2, 6], [9, 0, 1, 3, 12], [9, 13, 1, 3, 6], [11, 0, 1, 2, 12], [11, 13, 1, 2, 6], [14, 0, 1, 2, 3, 6], [11, 9, 0, 1, 6], [0, 1, 15, 3, 16, 6], [0, 1, 2, 17, 16, 6], [18, 0, 1, 2, 3, 6], [0, 1, 2, 3, 19, 6], [20, 0, 1, 2, 3, 6], [21, 0, 1, 2, 3, 6], [10, 13, 2, 3, 6], [13, 1, 2, 3, 12], [0, 1, 2, 3, 16, 12], [22, 0, 1, 2, 3, 6]]
  | 6, 0 => [[0, 1, 2, 3, 12], [13, 1, 2, 3, 6], [0, 1, 2, 3, 16, 6], [9, 0, 1, 3, 6], [11, 0, 1, 2, 6], [0, 1, 2, 3, 17, 6], [0, 1, 2, 15, 3, 6], [10, 0, 2, 3, 6]]
  | 7, 0 => [[0, 1, 2, 3, 6]]
  | _, _ => []
def Sd4_4_SS (s j : Nat) : List Nat := ((Sd4_4_stT s (j / 64)).getD (j % 64) []).map Sd4_4_wireAt
def Sd4_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w))
theorem Sd4_4_SD_eq (s j : Nat) :
    Sd4_4_SD s j = (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w)) := rfl
def Sd4_4_htT : Nat → Nat → List Nat
  | 4, 0 => [280510106, 1259797927]
  | 5, 0 => [90977385, 93164432, 157276143, 170578186, 439458061, 445547269, 452760104, 458849312, 653717515, 1261440474, 1545323411, 1557706312, 2047104163, 2376028726, 2519129906, 3194648097, 3649652277, 3931834195, 4037743013, 4198101859]
  | 6, 0 => [70735548, 76824756, 182733574, 879415918, 892717961, 2530088844, 3433204145, 4083520926]
  | 7, 0 => [510693405]
  | _, _ => []
def Sd4_4_htAt (s i : Nat) : Nat := (Sd4_4_htT s (i / 64)).getD (i % 64) 0
def Sd4_4_idxH (s h : Nat) : Nat := bsr (Sd4_4_htAt s) h 20 0 (Sd4_4_NN s)
def Sd4_4_idx (s : Nat) (zs : List Nat) : Nat := Sd4_4_idxH s (hk 0 zs)
def Sd4_4_CN : Nat → Nat
  | 3 => 1
  | 4 => 22
  | 5 => 70
  | 6 => 25
  | _ => 0
def Sd4_4_chT : Nat → Nat → List Nat
  | 3, 0 => [37790418]
  | 4, 0 => [5740620, 6938792, 18123521, 38411308, 70735548, 182852358, 466196407, 510693405, 1157255053, 2007832003, 2089920729, 2349977483, 2912717613, 3082170769, 3280368078, 3323039574, 3423349157, 3517530723, 3795023325, 4059727581, 4086585852, 4220494240]
  | 5, 0 => [41243058, 118715612, 231697418, 325154593, 328919976, 334774180, 352439846, 510693405, 584436587, 655749509, 671655275, 753347256, 792397703, 1019047899, 1097182805, 1136047072, 1159340470, 1172476057, 1209694593, 1300172210, 1319506908, 1387168110, 1499934789, 1500435888, 1527739225, 1537140662, 1618038827, 1657571983, 1678636515, 1748949370, 1816010351, 1820008883, 1871517282, 1996628763, 1999378964, 2032359464, 2057445091, 2090130987, 2112809894, 2140085188, 2153457176, 2264774960, 2264901838, 2297063720, 2323611628, 2334061201, 2439336821, 2521279759, 2618601513, 2631903556, 2763126675, 2993246288, 3029056618, 3157306619, 3253722451, 3329909163, 3420586521, 3469014475, 3584068545, 3643563069, 3764631510, 3799176457, 3853988963, 3867291006]
  | 5, 1 => [4000686489, 4006384889, 4016183637, 4116493220, 4183929415, 4234981182]
  | 6, 0 => [161174198, 261483781, 332164728, 455162305, 510693405, 765112450, 792397703, 1007056054, 1357544948, 1537140662, 1599298327, 1690549755, 2057996684, 2249879000, 2359550642, 2403251362, 2436586620, 2439336821, 2472317321, 2570986149, 2704859695, 2961237616, 3469014475, 3485266450, 4034222381]
  | _, _ => []
def Sd4_4_cvT : Nat → Nat → List (Nat × Nat)
  | 3, 0 => [(1108103683, 0)]
  | 4, 0 => [(2, 0), (2, 0), (2, 0), (528641, 0), (0, 0), (5, 0), (1074549251, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1074549248, 0), (1074287104, 0), (4, 0), (528641, 0), (790785, 0), (1074549252, 0), (266497, 0), (807171, 0), (3, 0), (0, 0), (266497, 0)]
  | 5, 0 => [(2, 0), (2, 0), (5, 0), (790785, 0), (807168, 0), (24832, 0), (790785, 0), (0, 0), (3, 0), (2, 0), (545024, 0), (1, 0), (8448, 0), (5, 0), (807172, 0), (823552, 0), (807171, 0), (823552, 0), (807168, 0), (2, 0), (4, 0), (823552, 0), (3, 0), (0, 0), (24832, 0), (57600, 0), (790785, 0), (807171, 0), (2, 0), (0, 0), (8448, 0), (1, 0), (807172, 0), (2, 0), (807171, 0), (807171, 0), (790785, 0), (2, 0), (545024, 0), (528641, 0), (5, 0), (0, 0), (2, 0), (3, 0), (2, 0), (1, 0), (41216, 0), (2, 0), (41216, 0), (57600, 0), (24832, 0), (2, 0), (2, 0), (823552, 0), (5, 0), (1, 0), (266497, 0), (24832, 0), (4, 0), (2, 0), (823552, 0), (2, 0), (41216, 0), (57600, 0)]
  | 5, 1 => [(0, 0), (3, 0), (790785, 0), (807172, 0), (5, 0), (3, 0)]
  | 6, 0 => [(1, 0), (4, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (4, 0), (3, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (2, 0), (3, 0), (3, 0), (0, 0), (2, 0), (2, 0), (2, 0), (0, 0), (0, 0)]
  | _, _ => []
def Sd4_4_chAt (s i : Nat) : Nat := (Sd4_4_chT s (i / 64)).getD (i % 64) 0
def Sd4_4_cvAt (s i : Nat) : Nat :=
  let e := (Sd4_4_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_4_cidxH (s h : Nat) : Nat := bsr (Sd4_4_chAt s) h 20 0 (Sd4_4_CN s)
def Sd4_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d36_4 roots_d36_4 6 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 5 s ws hint
  | 2 => checkCutEntry dom_d6_4 roots_d6_4 5 s ws hint
  | 3 => checkCutEntry dom_d12_4 roots_d12_4 5 s ws hint
  | 4 => checkCutEntry dom_d20_4 roots_d20_4 5 s ws hint
  | 5 => checkCutEntry dom_d36_36 roots_d36_36 5 s ws hint
  | _ => false
def Sd4_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd4_4_cidxH s h
  decide (i < Sd4_4_CN s) && (Sd4_4_chAt s i == h) && Sd4_4_checkCutByIdx s ws (Sd4_4_cvAt s i)
def Sd4_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_4_cutHitH s (hk 0 ws) ws
theorem Sd4_4_cutHitH_sound {u ys} (h : Sd4_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := by
  unfold Sd4_4_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd4_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
  · contradiction
theorem Sd4_4_cutHit_sound {u ys} (h : Sd4_4_cutHit u ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := Sd4_4_cutHitH_sound h
def Sd4_4_ori (zs : List Nat) : List Nat := zs
theorem Sd4_4_ori_ok {u ys} (h : RunD dom_d4_4 Sd4_4_goalM u ys) : RunD dom_d4_4 Sd4_4_goalM u (Sd4_4_ori ys) := h
def Sd4_4_Z (s : Nat) := bar dom_d4_4 Sd4_4_goalM Sd4_4_pairsG Sd4_4_r1sG Sd4_4_r2sG Sd4_4_mpG Sd4_4_SD Sd4_4_SS Sd4_4_NN Sd4_4_htAt Sd4_4_idxH Sd4_4_ori 0 Sd4_4_pool6G Sd4_4_cutHitH s
theorem Sd4_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 0 i = true := by omega
theorem Sd4_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 1 i = true := by omega
theorem Sd4_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 2 i = true := by omega
theorem Sd4_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z4 : ∀ i, 0 ≤ i → i < 2 → Sd4_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z5_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd4_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z5_1 : ∀ i, 16 ≤ i → i < 16 + 4 → Sd4_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 5) 4 16 = true)
theorem Sd4_4_z5 : ∀ i, 0 ≤ i → i < 20 → Sd4_4_Z 5 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd4_4_z5_0 i (by omega) (by omega) else Sd4_4_z5_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z6 : ∀ i, 0 ≤ i → i < 8 → Sd4_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 6) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z7 : ∀ i, 0 ≤ i → i < 1 → Sd4_4_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 7) 1 0 = true)
theorem Sd4_4_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd4_4_NN s, Sd4_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z7 i (Nat.zero_le i) hi
def Sd4_4_RootG (s : Nat) : Bool :=
  scr dom_d4_4 Sd4_4_goalM s Sd4_4_pool6G Sd4_4_xsM || Sd4_4_cutHit s (Sd4_4_ori Sd4_4_xsM) || found Sd4_4_SS Sd4_4_NN Sd4_4_idx s (Sd4_4_ori Sd4_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_rootChecked : span Sd4_4_RootG 4 4 = true := by decide +kernel
theorem Sd4_4_proper_failG : ∀ zs ∈ Sd4_4_xsM.sublists, zs ≠ Sd4_4_xsM → unorientedCov Sd4_4_pairsG zs = false := by decide +kernel
theorem Sd4_4_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d4_4 Sd4_4_goalM s Sd4_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_4_rootChecked s hmin (by omega)
  unfold Sd4_4_RootG at hr
  rw [scr_no Sd4_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_4_cutHit_sound hcut (Sd4_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_4_SD_eq (by decide +kernel) Sd4_4_ori_ok Sd4_4_cutHitH_sound Sd4_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_4_ori_ok h))
theorem Sd4_4_noCircuit : Lower dom_d4_4 roots_d4_4 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_4 goalT := by
    have h0 : isConstB dom_d4_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd4_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd4_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd4_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd4_4_xsM
  · subst heq; exact Sd4_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd4_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd4_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 8 := Sd4_4_noCircuit

def dom_d9_1 : Nat := 47851476196393130
def roots_d9_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd9_1_pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (17, 19), (21, 23), (21, 53), (33, 35), (37, 39), (37, 53), (49, 51), (49, 53)]
def Sd9_1_r1sG : List Nat := [3, 3, 3, 5, 17, 21, 21, 33, 37, 37, 49, 49]
def Sd9_1_r2sG : List Nat := [7, 19, 35, 7, 19, 23, 53, 35, 39, 53, 51, 53]
def Sd9_1_mpG : Nat := 2 ^ 12 - 1
def Sd9_1_pool6G : List Nat := []
def Sd9_1_xsM : List Nat := roots_d9_1.map (· &&& dom_d9_1)
def Sd9_1_goalM : Nat := goalT &&& dom_d9_1
def Sd9_1_NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def Sd9_1_dictT : Nat → List Nat
  | 0 => [38281180948201472, 45036683478958240, 47850746051952640, 47851476194164872, 38281180957114504, 47851476185251840, 47287796098400256, 47851476193640576, 45036683468472320, 47851476195737760, 47851295807766656, 47851330156363776, 47288517652381856, 45035996284190720, 47851433246720160, 45036546040004736, 47850746040811520, 47851476196392960, 36029346783166592, 47288517652906152, 47851330167504896, 38280596841562112, 47851330167505032, 47850746049724416, 47288517641895936, 47851476194164736, 45036683476861056, 47288483293167776, 730144440490, 11141290, 2814792717434890, 9570295239278626]
  | _ => []
def Sd9_1_wireAt (i : Nat) : Nat := (Sd9_1_dictT (i / 64)).getD (i % 64) 0
def Sd9_1_stT : Nat → Nat → List (List Nat)
  | 3, 0 => [[0, 1, 2, 3], [4, 1, 2, 5], [4, 1, 6, 5], [4, 1, 2, 7], [4, 8, 2, 9], [4, 1, 10, 5], [4, 1, 2, 11], [4, 12, 2, 5], [4, 13, 14, 5], [4, 15, 2, 5], [4, 1, 16, 17], [18, 19, 2, 5], [4, 1, 20, 5], [21, 1, 22, 5], [4, 1, 23, 5], [4, 1, 24, 2], [4, 1, 2, 25], [4, 26, 2, 5], [4, 27, 2, 5]]
  | 4, 0 => [[28, 4, 1, 2, 5], [4, 13, 1, 2, 5], [29, 4, 1, 2], [4, 1, 16, 2, 5], [0, 4, 1, 2, 5], [4, 1, 2, 5], [4, 1, 19, 2, 5], [30, 4, 2, 5], [4, 1, 2, 14, 5], [31, 4, 1, 2, 5], [4, 1, 2, 5, 3], [4, 1, 2, 22, 5], [4, 1, 2, 5, 9], [31, 1, 2, 5], [30, 4, 1, 2, 5], [18, 4, 1, 2, 5], [28, 4, 1, 5], [29, 4, 1, 2, 5], [21, 4, 1, 2, 5], [4, 1, 2, 5, 17], [4, 8, 1, 2, 5]]
  | 5, 0 => [[4, 1, 2, 5]]
  | _, _ => []
def Sd9_1_SS (s j : Nat) : List Nat := ((Sd9_1_stT s (j / 64)).getD (j % 64) []).map Sd9_1_wireAt
def Sd9_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_1_SS s j).map (fun w => (w, projBit Sd9_1_r1sG w, projBit Sd9_1_r2sG w))
theorem Sd9_1_SD_eq (s j : Nat) :
    Sd9_1_SD s j = (Sd9_1_SS s j).map (fun w => (w, projBit Sd9_1_r1sG w, projBit Sd9_1_r2sG w)) := rfl
def Sd9_1_htT : Nat → Nat → List Nat
  | 3, 0 => [85263222, 304515821, 656694129, 1452832579, 1625659786, 2093888013, 2294262675, 2406121774, 2454581797, 2646569164, 2999644333, 3089736192, 3479107849, 3596436186, 3620932468, 3717002526, 3952814517, 4032292957, 4221585688]
  | 4, 0 => [26226896, 55306197, 95644309, 96616940, 226438555, 304515821, 1129048255, 1220931137, 1377715195, 1437673859, 1793932535, 2001188070, 2172734654, 2373094905, 2429131899, 2537983474, 2560503884, 2661657402, 2725033199, 3239279319, 3531654808]
  | 5, 0 => [304515821]
  | _, _ => []
def Sd9_1_htAt (s i : Nat) : Nat := (Sd9_1_htT s (i / 64)).getD (i % 64) 0
def Sd9_1_idxH (s h : Nat) : Nat := bsr (Sd9_1_htAt s) h 20 0 (Sd9_1_NN s)
def Sd9_1_idx (s : Nat) (zs : List Nat) : Nat := Sd9_1_idxH s (hk 0 zs)
def Sd9_1_CN : Nat → Nat
  | _ => 0
def Sd9_1_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd9_1_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd9_1_chAt (s i : Nat) : Nat := (Sd9_1_chT s (i / 64)).getD (i % 64) 0
def Sd9_1_cvAt (s i : Nat) : Nat :=
  let e := (Sd9_1_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_1_cidxH (s h : Nat) : Nat := bsr (Sd9_1_chAt s) h 20 0 (Sd9_1_CN s)
def Sd9_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd9_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd9_1_cidxH s h
  decide (i < Sd9_1_CN s) && (Sd9_1_chAt s i == h) && Sd9_1_checkCutByIdx s ws (Sd9_1_cvAt s i)
def Sd9_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_1_cutHitH s (hk 0 ws) ws
theorem Sd9_1_cutHitH_sound {u ys} (h : Sd9_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_1 Sd9_1_goalM u ys := by
  unfold Sd9_1_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd9_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd9_1_cutHit_sound {u ys} (h : Sd9_1_cutHit u ys = true) : ¬ RunD dom_d9_1 Sd9_1_goalM u ys := Sd9_1_cutHitH_sound h
def Sd9_1_ori (zs : List Nat) : List Nat := zs
theorem Sd9_1_ori_ok {u ys} (h : RunD dom_d9_1 Sd9_1_goalM u ys) : RunD dom_d9_1 Sd9_1_goalM u (Sd9_1_ori ys) := h
def Sd9_1_Z (s : Nat) := bar dom_d9_1 Sd9_1_goalM Sd9_1_pairsG Sd9_1_r1sG Sd9_1_r2sG Sd9_1_mpG Sd9_1_SD Sd9_1_SS Sd9_1_NN Sd9_1_htAt Sd9_1_idxH Sd9_1_ori 0 Sd9_1_pool6G Sd9_1_cutHitH s
theorem Sd9_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_1_Z 0 i = true := by omega
theorem Sd9_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_1_Z 1 i = true := by omega
theorem Sd9_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z3_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd9_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z3_1 : ∀ i, 16 ≤ i → i < 16 + 3 → Sd9_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 3) 3 16 = true)
theorem Sd9_1_z3 : ∀ i, 0 ≤ i → i < 19 → Sd9_1_Z 3 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd9_1_z3_0 i (by omega) (by omega) else Sd9_1_z3_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z4_0 : ∀ i, 0 ≤ i → i < 0 + 16 → Sd9_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z4_1 : ∀ i, 16 ≤ i → i < 16 + 5 → Sd9_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 4) 5 16 = true)
theorem Sd9_1_z4 : ∀ i, 0 ≤ i → i < 21 → Sd9_1_Z 4 i = true := fun i _ hi =>
  if h0 : i < 16 then Sd9_1_z4_0 i (by omega) (by omega) else Sd9_1_z4_1 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z5 : ∀ i, 0 ≤ i → i < 1 → Sd9_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 5) 1 0 = true)
theorem Sd9_1_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd9_1_NN s, Sd9_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z5 i (Nat.zero_le i) hi
def Sd9_1_RootG (s : Nat) : Bool :=
  scr dom_d9_1 Sd9_1_goalM s Sd9_1_pool6G Sd9_1_xsM || Sd9_1_cutHit s (Sd9_1_ori Sd9_1_xsM) || found Sd9_1_SS Sd9_1_NN Sd9_1_idx s (Sd9_1_ori Sd9_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_rootChecked : span Sd9_1_RootG 3 3 = true := by decide +kernel
theorem Sd9_1_proper_failG : ∀ zs ∈ Sd9_1_xsM.sublists, zs ≠ Sd9_1_xsM → unorientedCov Sd9_1_pairsG zs = false := by decide +kernel
theorem Sd9_1_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d9_1 Sd9_1_goalM s Sd9_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_1_rootChecked s hmin (by omega)
  unfold Sd9_1_RootG at hr
  rw [scr_no Sd9_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_1_cutHit_sound hcut (Sd9_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_1_SD_eq (by decide +kernel) Sd9_1_ori_ok Sd9_1_cutHitH_sound Sd9_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_1_ori_ok h))
theorem Sd9_1_noCircuit : Lower dom_d9_1 roots_d9_1 goalT 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d9_1 goalT := by
    have h0 : isConstB dom_d9_1 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd9_1_xsM ∧ ws.Perm zs := by
    refine ⟨Sd9_1_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd9_1_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd9_1_xsM
  · subst heq; exact Sd9_1_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd9_1_pairsG (by decide +kernel) hrun'
    have hbad := Sd9_1_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d9_1 : Lower dom_d9_1 roots_d9_1 goalT 6 := Sd9_1_noCircuit

def dom_d1_1 : Nat := 12297829382473034410
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(12249977906276641280, 17, 25)] (by decide +kernel) (by decide +kernel) low_d9_1

def dom_d42_2 : Nat := 13369548
def roots_d42_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd42_2_pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (6, 7), (6, 22), (18, 19), (18, 22)]
def Sd42_2_r1sG : List Nat := [3, 3, 6, 6, 18, 18]
def Sd42_2_r2sG : List Nat := [7, 19, 7, 22, 19, 22]
def Sd42_2_mpG : Nat := 2 ^ 6 - 1
def Sd42_2_pool6G : List Nat := []
def Sd42_2_xsM : List Nat := roots_d42_2.map (· &&& dom_d42_2)
def Sd42_2_goalM : Nat := goalT &&& dom_d42_2
def Sd42_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd42_2_dictT : Nat → List Nat
  | 0 => [8913032, 12583104, 13369344]
  | _ => []
def Sd42_2_wireAt (i : Nat) : Nat := (Sd42_2_dictT (i / 64)).getD (i % 64) 0
def Sd42_2_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd42_2_SS (s j : Nat) : List Nat := ((Sd42_2_stT s (j / 64)).getD (j % 64) []).map Sd42_2_wireAt
def Sd42_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd42_2_SS s j).map (fun w => (w, projBit Sd42_2_r1sG w, projBit Sd42_2_r2sG w))
theorem Sd42_2_SD_eq (s j : Nat) :
    Sd42_2_SD s j = (Sd42_2_SS s j).map (fun w => (w, projBit Sd42_2_r1sG w, projBit Sd42_2_r2sG w)) := rfl
def Sd42_2_htT : Nat → Nat → List Nat
  | 2, 0 => [1624865472]
  | 3, 0 => [1624865472]
  | _, _ => []
def Sd42_2_htAt (s i : Nat) : Nat := (Sd42_2_htT s (i / 64)).getD (i % 64) 0
def Sd42_2_idxH (s h : Nat) : Nat := bsr (Sd42_2_htAt s) h 20 0 (Sd42_2_NN s)
def Sd42_2_idx (s : Nat) (zs : List Nat) : Nat := Sd42_2_idxH s (hk 0 zs)
def Sd42_2_CN : Nat → Nat
  | _ => 0
def Sd42_2_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd42_2_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd42_2_chAt (s i : Nat) : Nat := (Sd42_2_chT s (i / 64)).getD (i % 64) 0
def Sd42_2_cvAt (s i : Nat) : Nat :=
  let e := (Sd42_2_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd42_2_cidxH (s h : Nat) : Nat := bsr (Sd42_2_chAt s) h 20 0 (Sd42_2_CN s)
def Sd42_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd42_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd42_2_cidxH s h
  decide (i < Sd42_2_CN s) && (Sd42_2_chAt s i == h) && Sd42_2_checkCutByIdx s ws (Sd42_2_cvAt s i)
def Sd42_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd42_2_cutHitH s (hk 0 ws) ws
theorem Sd42_2_cutHitH_sound {u ys} (h : Sd42_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d42_2 Sd42_2_goalM u ys := by
  unfold Sd42_2_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd42_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd42_2_cutHit_sound {u ys} (h : Sd42_2_cutHit u ys = true) : ¬ RunD dom_d42_2 Sd42_2_goalM u ys := Sd42_2_cutHitH_sound h
def Sd42_2_ori (zs : List Nat) : List Nat := zs
theorem Sd42_2_ori_ok {u ys} (h : RunD dom_d42_2 Sd42_2_goalM u ys) : RunD dom_d42_2 Sd42_2_goalM u (Sd42_2_ori ys) := h
def Sd42_2_Z (s : Nat) := bar dom_d42_2 Sd42_2_goalM Sd42_2_pairsG Sd42_2_r1sG Sd42_2_r2sG Sd42_2_mpG Sd42_2_SD Sd42_2_SS Sd42_2_NN Sd42_2_htAt Sd42_2_idxH Sd42_2_ori 0 Sd42_2_pool6G Sd42_2_cutHitH s
theorem Sd42_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd42_2_Z 0 i = true := by omega
theorem Sd42_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd42_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd42_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd42_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd42_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd42_2_Z 3) 1 0 = true)
theorem Sd42_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd42_2_NN s, Sd42_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd42_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z3 i (Nat.zero_le i) hi
def Sd42_2_RootG (s : Nat) : Bool :=
  scr dom_d42_2 Sd42_2_goalM s Sd42_2_pool6G Sd42_2_xsM || Sd42_2_cutHit s (Sd42_2_ori Sd42_2_xsM) || found Sd42_2_SS Sd42_2_NN Sd42_2_idx s (Sd42_2_ori Sd42_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_2_rootChecked : span Sd42_2_RootG 2 2 = true := by decide +kernel
theorem Sd42_2_proper_failG : ∀ zs ∈ Sd42_2_xsM.sublists, zs ≠ Sd42_2_xsM → unorientedCov Sd42_2_pairsG zs = false := by decide +kernel
theorem Sd42_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d42_2 Sd42_2_goalM s Sd42_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd42_2_rootChecked s hmin (by omega)
  unfold Sd42_2_RootG at hr
  rw [scr_no Sd42_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd42_2_cutHit_sound hcut (Sd42_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd42_2_SD_eq (by decide +kernel) Sd42_2_ori_ok Sd42_2_cutHitH_sound Sd42_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd42_2_ori_ok h))
theorem Sd42_2_noCircuit : Lower dom_d42_2 roots_d42_2 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d42_2 goalT := by
    have h0 : isConstB dom_d42_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd42_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd42_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd42_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd42_2_xsM
  · subst heq; exact Sd42_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd42_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd42_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d42_2 : Lower dom_d42_2 roots_d42_2 goalT 4 := Sd42_2_noCircuit

def dom_d10_2 : Nat := 57421771435671756
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(57421771422302208, 3, 35)] (by decide +kernel) (by decide +kernel) low_d42_2

def dom_d40_0 : Nat := 16711935
def roots_d40_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

theorem low_d40_0 : Lower dom_d40_0 roots_d40_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13369548, 5, 7)] (by decide +kernel) (by decide +kernel) low_d42_2

def dom_d56_48 : Nat := 71776119061217280
def roots_d56_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def Sd56_48_pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def Sd56_48_r1sG : List Nat := [49, 49, 50, 50, 52, 52]
def Sd56_48_r2sG : List Nat := [51, 53, 51, 54, 53, 54]
def Sd56_48_mpG : Nat := 2 ^ 6 - 1
def Sd56_48_pool6G : List Nat := []
def Sd56_48_xsM : List Nat := roots_d56_48.map (· &&& dom_d56_48)
def Sd56_48_goalM : Nat := goalT &&& dom_d56_48
def Sd56_48_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd56_48_dictT : Nat → List Nat
  | 0 => [47850746040811520, 57420895248973824, 67553994410557440]
  | _ => []
def Sd56_48_wireAt (i : Nat) : Nat := (Sd56_48_dictT (i / 64)).getD (i % 64) 0
def Sd56_48_stT : Nat → Nat → List (List Nat)
  | 2, 0 => [[0, 1, 2]]
  | 3, 0 => [[0, 1, 2]]
  | _, _ => []
def Sd56_48_SS (s j : Nat) : List Nat := ((Sd56_48_stT s (j / 64)).getD (j % 64) []).map Sd56_48_wireAt
def Sd56_48_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd56_48_SS s j).map (fun w => (w, projBit Sd56_48_r1sG w, projBit Sd56_48_r2sG w))
theorem Sd56_48_SD_eq (s j : Nat) :
    Sd56_48_SD s j = (Sd56_48_SS s j).map (fun w => (w, projBit Sd56_48_r1sG w, projBit Sd56_48_r2sG w)) := rfl
def Sd56_48_htT : Nat → Nat → List Nat
  | 2, 0 => [808346108]
  | 3, 0 => [808346108]
  | _, _ => []
def Sd56_48_htAt (s i : Nat) : Nat := (Sd56_48_htT s (i / 64)).getD (i % 64) 0
def Sd56_48_idxH (s h : Nat) : Nat := bsr (Sd56_48_htAt s) h 20 0 (Sd56_48_NN s)
def Sd56_48_idx (s : Nat) (zs : List Nat) : Nat := Sd56_48_idxH s (hk 0 zs)
def Sd56_48_CN : Nat → Nat
  | _ => 0
def Sd56_48_chT : Nat → Nat → List Nat
  | _, _ => []
def Sd56_48_cvT : Nat → Nat → List (Nat × Nat)
  | _, _ => []
def Sd56_48_chAt (s i : Nat) : Nat := (Sd56_48_chT s (i / 64)).getD (i % 64) 0
def Sd56_48_cvAt (s i : Nat) : Nat :=
  let e := (Sd56_48_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd56_48_cidxH (s h : Nat) : Nat := bsr (Sd56_48_chAt s) h 20 0 (Sd56_48_CN s)
def Sd56_48_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd56_48_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd56_48_cidxH s h
  decide (i < Sd56_48_CN s) && (Sd56_48_chAt s i == h) && Sd56_48_checkCutByIdx s ws (Sd56_48_cvAt s i)
def Sd56_48_cutHit (s : Nat) (ws : List Nat) : Bool := Sd56_48_cutHitH s (hk 0 ws) ws
theorem Sd56_48_cutHitH_sound {u ys} (h : Sd56_48_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d56_48 Sd56_48_goalM u ys := by
  unfold Sd56_48_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd56_48_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd56_48_cutHit_sound {u ys} (h : Sd56_48_cutHit u ys = true) : ¬ RunD dom_d56_48 Sd56_48_goalM u ys := Sd56_48_cutHitH_sound h
def Sd56_48_ori (zs : List Nat) : List Nat := zs
theorem Sd56_48_ori_ok {u ys} (h : RunD dom_d56_48 Sd56_48_goalM u ys) : RunD dom_d56_48 Sd56_48_goalM u (Sd56_48_ori ys) := h
def Sd56_48_Z (s : Nat) := bar dom_d56_48 Sd56_48_goalM Sd56_48_pairsG Sd56_48_r1sG Sd56_48_r2sG Sd56_48_mpG Sd56_48_SD Sd56_48_SS Sd56_48_NN Sd56_48_htAt Sd56_48_idxH Sd56_48_ori 0 Sd56_48_pool6G Sd56_48_cutHitH s
theorem Sd56_48_z0 : ∀ i, 0 ≤ i → i < 0 → Sd56_48_Z 0 i = true := by omega
theorem Sd56_48_z1 : ∀ i, 0 ≤ i → i < 0 → Sd56_48_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_48_z2 : ∀ i, 0 ≤ i → i < 1 → Sd56_48_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd56_48_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_48_z3 : ∀ i, 0 ≤ i → i < 1 → Sd56_48_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd56_48_Z 3) 1 0 = true)
theorem Sd56_48_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd56_48_NN s, Sd56_48_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd56_48_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z3 i (Nat.zero_le i) hi
def Sd56_48_RootG (s : Nat) : Bool :=
  scr dom_d56_48 Sd56_48_goalM s Sd56_48_pool6G Sd56_48_xsM || Sd56_48_cutHit s (Sd56_48_ori Sd56_48_xsM) || found Sd56_48_SS Sd56_48_NN Sd56_48_idx s (Sd56_48_ori Sd56_48_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_48_rootChecked : span Sd56_48_RootG 2 2 = true := by decide +kernel
theorem Sd56_48_proper_failG : ∀ zs ∈ Sd56_48_xsM.sublists, zs ≠ Sd56_48_xsM → unorientedCov Sd56_48_pairsG zs = false := by decide +kernel
theorem Sd56_48_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d56_48 Sd56_48_goalM s Sd56_48_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd56_48_rootChecked s hmin (by omega)
  unfold Sd56_48_RootG at hr
  rw [scr_no Sd56_48_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd56_48_cutHit_sound hcut (Sd56_48_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd56_48_SD_eq (by decide +kernel) Sd56_48_ori_ok Sd56_48_cutHitH_sound Sd56_48_checked s hs _ hf.1 (Run.perm hf.2 (Sd56_48_ori_ok h))
theorem Sd56_48_noCircuit : Lower dom_d56_48 roots_d56_48 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d56_48 goalT := by
    have h0 : isConstB dom_d56_48 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd56_48_xsM ∧ ws.Perm zs := by
    refine ⟨Sd56_48_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd56_48_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd56_48_xsM
  · subst heq; exact Sd56_48_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd56_48_pairsG (by decide +kernel) hrun'
    have hbad := Sd56_48_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d56_48 : Lower dom_d56_48 roots_d56_48 goalT 4 := Sd56_48_noCircuit

def dom_d24_16 : Nat := 71776119077928960
def roots_d24_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

theorem low_d24_16 : Lower dom_d24_16 roots_d24_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(71776119061217280, 21, 53)] (by decide +kernel) (by decide +kernel) low_d56_48

def dom_d40_32 : Nat := 71777214277877760
def roots_d40_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

theorem low_d40_32 : Lower dom_d40_32 roots_d40_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(67555025202708480, 49, 53)] (by decide +kernel) (by decide +kernel) low_d44_36

def dom_d8_0 : Nat := 71777214294589695
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd8_0_pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (6, 22), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def Sd8_0_r1sG : List Nat := [3, 3, 3, 5, 6, 6, 17, 18, 18, 20, 21, 21, 33, 34, 37, 37, 38, 38, 49, 49, 50, 50, 52, 52]
def Sd8_0_r2sG : List Nat := [7, 19, 35, 7, 7, 22, 19, 19, 22, 22, 23, 53, 35, 35, 39, 53, 39, 54, 51, 53, 51, 54, 53, 54]
def Sd8_0_mpG : Nat := 2 ^ 24 - 1
def Sd8_0_pool6G : List Nat := []
def Sd8_0_xsM : List Nat := roots_d8_0.map (· &&& dom_d8_0)
def Sd8_0_goalM : Nat := goalT &&& dom_d8_0
def Sd8_0_NN : Nat → Nat
  | 5 => 14
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd8_0_dictT : Nat → List Nat
  | 0 => [47851476196393130, 54044020174749888, 57421771435671756, 67553994426286080, 71776119077928960, 71777214277877760, 54043195541028864, 67555025218437360, 71777214290460864, 57420895262343168, 1095216660735, 14355442858917939, 4222189076152335, 16711935, 14356319032246527, 71777214291247104, 4223219868303615, 17733194119839807]
  | _ => []
def Sd8_0_wireAt (i : Nat) : Nat := (Sd8_0_dictT (i / 64)).getD (i % 64) 0
def Sd8_0_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4, 5], [0, 6, 2, 7, 4, 5], [0, 1, 2, 7, 4, 8], [0, 9, 2, 3, 7, 5], [10, 11, 0, 7, 5], [12, 11, 0, 4, 5], [13, 11, 0, 7, 4], [10, 12, 0, 2, 5], [13, 10, 0, 2, 7], [13, 12, 0, 2, 4], [14, 0, 2, 7, 4, 5], [0, 9, 2, 7, 4, 15], [16, 0, 2, 7, 4, 5], [17, 0, 2, 7, 4, 5]]
  | 6, 0 => [[0, 2, 3, 7, 4, 5], [11, 0, 7, 4, 5], [10, 0, 2, 7, 5], [12, 0, 2, 4, 5], [0, 1, 2, 7, 4, 5], [13, 0, 2, 7, 4], [0, 9, 2, 7, 4, 5]]
  | 7, 0 => [[0, 2, 7, 4, 5]]
  | _, _ => []
def Sd8_0_SS (s j : Nat) : List Nat := ((Sd8_0_stT s (j / 64)).getD (j % 64) []).map Sd8_0_wireAt
def Sd8_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w))
theorem Sd8_0_SD_eq (s j : Nat) :
    Sd8_0_SD s j = (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w)) := rfl
def Sd8_0_htT : Nat → Nat → List Nat
  | 5, 0 => [370545001, 938687806, 1657406948, 1695195061, 2399308620, 2401025777, 2473039204, 2698853478, 2770866905, 2772584062, 2853830414, 3329903660, 3515006850, 4202980149]
  | 6, 0 => [143908996, 294812257, 592639958, 594357115, 643423016, 666370542, 4048581934]
  | 7, 0 => [2783110891]
  | _, _ => []
def Sd8_0_htAt (s i : Nat) : Nat := (Sd8_0_htT s (i / 64)).getD (i % 64) 0
def Sd8_0_idxH (s h : Nat) : Nat := bsr (Sd8_0_htAt s) h 20 0 (Sd8_0_NN s)
def Sd8_0_idx (s : Nat) (zs : List Nat) : Nat := Sd8_0_idxH s (hk 0 zs)
def Sd8_0_CN : Nat → Nat
  | 4 => 15
  | 5 => 52
  | 6 => 25
  | _ => 0
def Sd8_0_chT : Nat → Nat → List Nat
  | 4, 0 => [69152272, 289055325, 405881869, 725864890, 1323106881, 1337941917, 1579358067, 1613705385, 2156033880, 2420596829, 2783110891, 3524216808, 3650675444, 4006013040, 4170537833]
  | 5, 0 => [66197859, 73283378, 74386422, 274129325, 306824936, 379896709, 402437971, 458806778, 470773880, 691199715, 721611248, 825621240, 850121405, 908660973, 983811756, 1438372340, 1461878235, 1547625933, 1566421060, 1624997956, 1745951275, 1800119968, 1922075610, 1937920291, 2043778976, 2045496133, 2064432617, 2088823552, 2117509560, 2143096873, 2190414326, 2386651253, 2388368410, 2408274771, 2437434311, 2523000531, 2533901267, 2716773430, 2783110891, 2836434415, 2930630263, 3199436259, 3216445285, 3350135636, 3606581808, 3683318089, 3718433638, 3746523094, 3797094823, 4074695773, 4083538696, 4217947658]
  | 6, 0 => [3936291, 52606492, 248833903, 282154890, 306824936, 691199715, 1054156688, 1147178978, 1438372340, 1741737666, 1847689845, 2181638766, 2520146129, 2523000531, 2750969574, 2783110891, 3123577940, 3203508278, 3214455111, 3519887089, 3640259177, 3991311653, 4149676903, 4206143150, 4234249909]
  | _, _ => []
def Sd8_0_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(807169, 0), (1, 0), (1, 0), (1, 0), (0, 0), (2, 0), (3, 0), (1, 0), (4, 0), (5, 0), (0, 0), (819461, 0), (823553, 0), (819461, 0), (2, 0)]
  | 5, 0 => [(2, 0), (57600, 0), (1, 0), (5, 0), (41216, 0), (803074, 0), (0, 0), (1, 0), (1, 0), (8448, 0), (262400, 0), (2, 0), (3, 0), (524544, 0), (1, 0), (57600, 0), (2, 0), (524544, 0), (3, 0), (5, 0), (8448, 0), (524544, 0), (0, 0), (540928, 0), (41216, 0), (24832, 0), (5, 0), (8448, 0), (57600, 0), (4, 0), (540928, 0), (41216, 0), (24832, 0), (540930, 0), (262400, 0), (24832, 0), (540928, 0), (524544, 0), (0, 0), (5, 0), (3, 0), (0, 0), (3, 0), (1, 0), (262400, 0), (4, 0), (540928, 0), (1, 0), (5, 0), (3, 0), (1, 0), (262400, 0)]
  | 6, 0 => [(0, 0), (3, 0), (0, 0), (0, 0), (4, 0), (1, 0), (0, 0), (2, 0), (2, 0), (4, 0), (0, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (2, 0), (3, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  | _, _ => []
def Sd8_0_chAt (s i : Nat) : Nat := (Sd8_0_chT s (i / 64)).getD (i % 64) 0
def Sd8_0_cvAt (s i : Nat) : Nat :=
  let e := (Sd8_0_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_0_cidxH (s h : Nat) : Nat := bsr (Sd8_0_chAt s) h 20 0 (Sd8_0_CN s)
def Sd8_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_1 roots_d9_1 6 s ws hint
  | 1 => checkCutEntry dom_d10_2 roots_d10_2 5 s ws hint
  | 2 => checkCutEntry dom_d40_0 roots_d40_0 5 s ws hint
  | 3 => checkCutEntry dom_d12_4 roots_d12_4 5 s ws hint
  | 4 => checkCutEntry dom_d24_16 roots_d24_16 5 s ws hint
  | 5 => checkCutEntry dom_d40_32 roots_d40_32 5 s ws hint
  | _ => false
def Sd8_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd8_0_cidxH s h
  decide (i < Sd8_0_CN s) && (Sd8_0_chAt s i == h) && Sd8_0_checkCutByIdx s ws (Sd8_0_cvAt s i)
def Sd8_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_0_cutHitH s (hk 0 ws) ws
theorem Sd8_0_cutHitH_sound {u ys} (h : Sd8_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := by
  unfold Sd8_0_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd8_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_32 _ hc
  · contradiction
theorem Sd8_0_cutHit_sound {u ys} (h : Sd8_0_cutHit u ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := Sd8_0_cutHitH_sound h
def Sd8_0_ori (zs : List Nat) : List Nat := zs
theorem Sd8_0_ori_ok {u ys} (h : RunD dom_d8_0 Sd8_0_goalM u ys) : RunD dom_d8_0 Sd8_0_goalM u (Sd8_0_ori ys) := h
def Sd8_0_Z (s : Nat) := bar dom_d8_0 Sd8_0_goalM Sd8_0_pairsG Sd8_0_r1sG Sd8_0_r2sG Sd8_0_mpG Sd8_0_SD Sd8_0_SS Sd8_0_NN Sd8_0_htAt Sd8_0_idxH Sd8_0_ori 0 Sd8_0_pool6G Sd8_0_cutHitH s
theorem Sd8_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 0 i = true := by omega
theorem Sd8_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 1 i = true := by omega
theorem Sd8_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 2 i = true := by omega
theorem Sd8_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 3 i = true := by omega
theorem Sd8_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z5 : ∀ i, 0 ≤ i → i < 14 → Sd8_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z6 : ∀ i, 0 ≤ i → i < 7 → Sd8_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd8_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 7) 1 0 = true)
theorem Sd8_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd8_0_NN s, Sd8_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z7 i (Nat.zero_le i) hi
def Sd8_0_RootG (s : Nat) : Bool :=
  scr dom_d8_0 Sd8_0_goalM s Sd8_0_pool6G Sd8_0_xsM || Sd8_0_cutHit s (Sd8_0_ori Sd8_0_xsM) || found Sd8_0_SS Sd8_0_NN Sd8_0_idx s (Sd8_0_ori Sd8_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_rootChecked : span Sd8_0_RootG 4 4 = true := by decide +kernel
theorem Sd8_0_proper_failG : ∀ zs ∈ Sd8_0_xsM.sublists, zs ≠ Sd8_0_xsM → unorientedCov Sd8_0_pairsG zs = false := by decide +kernel
theorem Sd8_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d8_0 Sd8_0_goalM s Sd8_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_0_rootChecked s hmin (by omega)
  unfold Sd8_0_RootG at hr
  rw [scr_no Sd8_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_0_cutHit_sound hcut (Sd8_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_0_SD_eq (by decide +kernel) Sd8_0_ori_ok Sd8_0_cutHitH_sound Sd8_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_0_ori_ok h))
theorem Sd8_0_noCircuit : Lower dom_d8_0 roots_d8_0 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d8_0 goalT := by
    have h0 : isConstB dom_d8_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd8_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd8_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd8_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd8_0_xsM
  · subst heq; exact Sd8_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd8_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd8_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 8 := Sd8_0_noCircuit

def dom_d32_0 : Nat := 4294967295
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4042322160, 3, 7)] (by decide +kernel) (by decide +kernel) low_d36_4

def dom_d48_32 : Nat := 281470681743360
def roots_d48_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

theorem low_d48_32 : Lower dom_d48_32 roots_d48_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(264913582817280, 42, 46)] (by decide +kernel) (by decide +kernel) low_d52_36

def dom_d48_48 : Nat := 18446462598732840960
def roots_d48_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

theorem low_d48_48 : Lower dom_d48_48 roots_d48_48 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(18374686479671623680, 49, 57)] (by decide +kernel) (by decide +kernel) low_d56_48

def dom_d32_32 : Nat := 18446744069414584320
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd32_32_pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def Sd32_32_r1sG : List Nat := [33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def Sd32_32_r2sG : List Nat := [35, 41, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def Sd32_32_mpG : Nat := 2 ^ 26 - 1
def Sd32_32_pool6G : List Nat := []
def Sd32_32_xsM : List Nat := roots_d32_32.map (· &&& dom_d32_32)
def Sd32_32_goalM : Nat := goalT &&& dom_d32_32
def Sd32_32_NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd32_32_dictT : Nat → List Nat
  | 0 => [9838263503687778304, 17216961131453612032, 17361641477096079360, 18374966855136706560, 18446462598732840960, 12297829379609722880, 14757395255531667456, 18413248036084908032, 16204198711956340736, 3689348813882916864, 6148914689804861440]
  | _ => []
def Sd32_32_wireAt (i : Nat) : Nat := (Sd32_32_dictT (i / 64)).getD (i % 64) 0
def Sd32_32_stT : Nat → Nat → List (List Nat)
  | 4, 0 => [[0, 1, 2, 3, 4], [5, 6, 2, 7, 4], [5, 6, 8, 3, 4]]
  | 5, 0 => [[9, 5, 6, 2, 3, 4], [0, 5, 6, 2, 3, 4], [10, 5, 6, 2, 3, 4], [5, 6, 1, 2, 3, 4], [10, 6, 2, 3, 4], [9, 5, 2, 3, 4]]
  | 6, 0 => [[5, 6, 2, 3, 4]]
  | _, _ => []
def Sd32_32_SS (s j : Nat) : List Nat := ((Sd32_32_stT s (j / 64)).getD (j % 64) []).map Sd32_32_wireAt
def Sd32_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd32_32_SS s j).map (fun w => (w, projBit Sd32_32_r1sG w, projBit Sd32_32_r2sG w))
theorem Sd32_32_SD_eq (s j : Nat) :
    Sd32_32_SD s j = (Sd32_32_SS s j).map (fun w => (w, projBit Sd32_32_r1sG w, projBit Sd32_32_r2sG w)) := rfl
def Sd32_32_htT : Nat → Nat → List Nat
  | 4, 0 => [1524030891, 3052923590, 3120010811]
  | 5, 0 => [193452006, 1899600923, 2861517884, 3284609504, 3320747751, 3560349466]
  | 6, 0 => [3191339567]
  | _, _ => []
def Sd32_32_htAt (s i : Nat) : Nat := (Sd32_32_htT s (i / 64)).getD (i % 64) 0
def Sd32_32_idxH (s h : Nat) : Nat := bsr (Sd32_32_htAt s) h 20 0 (Sd32_32_NN s)
def Sd32_32_idx (s : Nat) (zs : List Nat) : Nat := Sd32_32_idxH s (hk 0 zs)
def Sd32_32_CN : Nat → Nat
  | 4 => 5
  | 5 => 27
  | _ => 0
def Sd32_32_chT : Nat → Nat → List Nat
  | 4, 0 => [896596428, 1850336531, 3191339567, 3810621456, 4253351167]
  | 5, 0 => [10370054, 11436523, 16774646, 76228621, 355634648, 356258640, 524069384, 767463733, 788930228, 938006567, 1004061354, 1157783292, 1475244626, 1677370189, 2041202441, 2395161432, 2419901247, 2510620655, 2803298497, 2925980025, 2960472883, 3012810890, 3023301125, 3191339567, 3765832183, 3920071813, 3963341365]
  | _, _ => []
def Sd32_32_cvT : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(1, 0), (0, 0), (0, 0), (2, 0), (3, 0)]
  | 5, 0 => [(0, 0), (1, 0), (1, 0), (0, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 0), (2, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (2, 0), (1, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (1, 0)]
  | _, _ => []
def Sd32_32_chAt (s i : Nat) : Nat := (Sd32_32_chT s (i / 64)).getD (i % 64) 0
def Sd32_32_cvAt (s i : Nat) : Nat :=
  let e := (Sd32_32_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd32_32_cidxH (s h : Nat) : Nat := bsr (Sd32_32_chAt s) h 20 0 (Sd32_32_CN s)
def Sd32_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d36_36 roots_d36_36 5 s ws hint
  | 1 => checkCutEntry dom_d40_32 roots_d40_32 5 s ws hint
  | 2 => checkCutEntry dom_d48_32 roots_d48_32 5 s ws hint
  | 3 => checkCutEntry dom_d48_48 roots_d48_48 5 s ws hint
  | _ => false
def Sd32_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := Sd32_32_cidxH s h
  decide (i < Sd32_32_CN s) && (Sd32_32_chAt s i == h) && Sd32_32_checkCutByIdx s ws (Sd32_32_cvAt s i)
def Sd32_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd32_32_cutHitH s (hk 0 ws) ws
theorem Sd32_32_cutHitH_sound {u ys} (h : Sd32_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d32_32 Sd32_32_goalM u ys := by
  unfold Sd32_32_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold Sd32_32_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_48 _ hc
  · contradiction
theorem Sd32_32_cutHit_sound {u ys} (h : Sd32_32_cutHit u ys = true) : ¬ RunD dom_d32_32 Sd32_32_goalM u ys := Sd32_32_cutHitH_sound h
def Sd32_32_ori (zs : List Nat) : List Nat := zs
theorem Sd32_32_ori_ok {u ys} (h : RunD dom_d32_32 Sd32_32_goalM u ys) : RunD dom_d32_32 Sd32_32_goalM u (Sd32_32_ori ys) := h
def Sd32_32_Z (s : Nat) := bar dom_d32_32 Sd32_32_goalM Sd32_32_pairsG Sd32_32_r1sG Sd32_32_r2sG Sd32_32_mpG Sd32_32_SD Sd32_32_SS Sd32_32_NN Sd32_32_htAt Sd32_32_idxH Sd32_32_ori 0 Sd32_32_pool6G Sd32_32_cutHitH s
theorem Sd32_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd32_32_Z 0 i = true := by omega
theorem Sd32_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd32_32_Z 1 i = true := by omega
theorem Sd32_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd32_32_Z 2 i = true := by omega
theorem Sd32_32_z3 : ∀ i, 0 ≤ i → i < 0 → Sd32_32_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_32_z4 : ∀ i, 0 ≤ i → i < 3 → Sd32_32_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd32_32_Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_32_z5 : ∀ i, 0 ≤ i → i < 6 → Sd32_32_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_32_Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_32_z6 : ∀ i, 0 ≤ i → i < 1 → Sd32_32_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd32_32_Z 6) 1 0 = true)
theorem Sd32_32_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd32_32_NN s, Sd32_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd32_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd32_32_z6 i (Nat.zero_le i) hi
def Sd32_32_RootG (s : Nat) : Bool :=
  scr dom_d32_32 Sd32_32_goalM s Sd32_32_pool6G Sd32_32_xsM || Sd32_32_cutHit s (Sd32_32_ori Sd32_32_xsM) || found Sd32_32_SS Sd32_32_NN Sd32_32_idx s (Sd32_32_ori Sd32_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_32_rootChecked : span Sd32_32_RootG 3 4 = true := by decide +kernel
theorem Sd32_32_proper_failG : ∀ zs ∈ Sd32_32_xsM.sublists, zs ≠ Sd32_32_xsM → unorientedCov Sd32_32_pairsG zs = false := by decide +kernel
theorem Sd32_32_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d32_32 Sd32_32_goalM s Sd32_32_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd32_32_rootChecked s hmin (by omega)
  unfold Sd32_32_RootG at hr
  rw [scr_no Sd32_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd32_32_cutHit_sound hcut (Sd32_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd32_32_SD_eq (by decide +kernel) Sd32_32_ori_ok Sd32_32_cutHitH_sound Sd32_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd32_32_ori_ok h))
theorem Sd32_32_noCircuit : Lower dom_d32_32 roots_d32_32 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d32_32 goalT := by
    have h0 : isConstB dom_d32_32 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd32_32_xsM ∧ ws.Perm zs := by
    refine ⟨Sd32_32_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd32_32_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd32_32_xsM
  · subst heq; exact Sd32_32_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd32_32_pairsG (by decide +kernel) hrun'
    have hbad := Sd32_32_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 7 := Sd32_32_noCircuit

def dom_d3_1 : Nat := 2459565876494606882
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2314885530818453536, 49, 53)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d2_0 : Nat := 3689348814741910323
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2459565876494606882, 24, 25)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d16_16 : Nat := 18446462603027742720
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(18374686483949813760, 17, 25)] (by decide +kernel) (by decide +kernel) low_d24_16

def dom_d16_0 : Nat := 281470681808895
def roots_d16_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d16_0 : Lower dom_d16_0 roots_d16_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(264913582878960, 3, 7)] (by decide +kernel) (by decide +kernel) low_d20_4

def dom_d2_2 : Nat := 14757395258967641292
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(14699973487531969536, 6, 14)] (by decide +kernel) (by decide +kernel) low_d10_2

def dom_63 : Nat := 18446744073709551615
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def S63_pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (6, 14), (6, 22), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def S63_r1sG : List Nat := [3, 3, 3, 5, 6, 6, 6, 9, 9, 10, 11, 11, 11, 12, 13, 13, 13, 17, 17, 18, 18, 20, 21, 21, 21, 24, 26, 26, 28, 28, 33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def S63_r2sG : List Nat := [7, 19, 35, 7, 7, 14, 22, 25, 41, 14, 15, 27, 43, 14, 15, 29, 45, 19, 25, 19, 22, 22, 23, 29, 53, 25, 27, 30, 29, 30, 35, 41, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def S63_mpG : Nat := 2 ^ 56 - 1
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goalT &&& dom_63
def S63_NN : Nat → Nat
  | 5 => 2
  | 6 => 30
  | 7 => 34
  | 8 => 11
  | 9 => 1
  | _ => 0
def S63_dictT : Nat → List Nat
  | 0 => [12297829382473034410, 14757395258967641292, 17361641000102064256, 18413248040372076424, 18446462603027742720, 18446744069414584320, 17361641481138401520, 18412967080791375872, 18446743562608443272, 12297829379609722880, 17361588498421825728, 18374966859414961920, 4294967295, 281470681808895, 6148914691236517205, 3689348814741910323, 18432387754677305088, 14757170082422194176, 18446687779573189836, 1085155575287725887, 17216886076041068544, 11574392332281217152, 33496033337475191, 14356319032246527, 12297791853048793224, 6148952220660758391, 12288258503118203392, 12297641735351828480, 9838263505978427528]
  | _ => []
def S63_wireAt (i : Nat) : Nat := (S63_dictT (i / 64)).getD (i % 64) 0
def S63_stT : Nat → Nat → List (List Nat)
  | 5, 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 6, 7, 8, 5]]
  | 6, 0 => [[9, 0, 1, 10, 11, 4], [12, 13, 14, 1, 6, 11], [12, 15, 14, 6, 11, 4], [13, 0, 1, 6, 3, 4, 5], [14, 1, 6, 16, 4, 5], [12, 0, 17, 6, 11, 18], [9, 0, 17, 6, 11, 18], [19, 0, 1, 11, 4, 5], [14, 1, 10, 11, 4, 5], [0, 1, 20, 6, 11, 4], [21, 0, 1, 10, 11, 4, 5], [0, 1, 6, 7, 3, 4, 5], [22, 0, 1, 6, 3, 4, 5], [23, 0, 1, 6, 16, 4, 5], [12, 13, 15, 0, 6, 11], [0, 1, 6, 3, 4, 8, 5], [24, 9, 1, 6, 11, 4], [13, 15, 9, 0, 6, 11], [14, 17, 6, 11, 18, 5], [25, 0, 1, 6, 11, 4, 5], [22, 0, 1, 6, 4, 5], [23, 0, 1, 6, 4, 5], [13, 0, 1, 6, 3, 5], [26, 0, 1, 6, 16, 4, 5], [19, 0, 1, 10, 11, 4, 5], [13, 15, 14, 6, 11, 5], [12, 0, 1, 6, 16, 4], [9, 0, 1, 6, 16, 4], [12, 0, 1, 6, 3, 4], [12, 0, 1, 10, 11, 4]]
  | 7, 0 => [[13, 15, 0, 1, 6, 11, 4, 5], [15, 27, 0, 6, 11, 4, 5], [14, 1, 6, 11, 4, 18, 5], [12, 13, 0, 1, 6, 11], [15, 14, 1, 6, 11, 4, 5], [12, 15, 0, 6, 11, 4], [13, 9, 0, 1, 6, 11], [15, 9, 0, 6, 11, 4], [12, 27, 0, 1, 6, 11, 4], [13, 15, 0, 6, 11, 4, 5], [0, 1, 6, 16, 4, 5], [0, 1, 6, 3, 4, 5], [0, 1, 10, 11, 4, 5], [12, 0, 17, 1, 6, 11, 4], [13, 14, 1, 6, 11, 5], [9, 0, 17, 1, 6, 11, 4], [13, 28, 0, 1, 6, 11, 5], [15, 14, 6, 11, 4, 5], [12, 13, 0, 1, 6, 11, 4], [13, 9, 0, 1, 6, 11, 4], [13, 15, 0, 1, 6, 11, 5], [0, 17, 6, 11, 18, 5], [15, 27, 0, 1, 6, 11, 4, 5], [12, 14, 1, 6, 11, 4], [12, 0, 1, 6, 11, 4, 18], [12, 28, 0, 1, 6, 11, 4], [9, 0, 1, 6, 11, 4, 18], [14, 17, 1, 6, 11, 4, 5], [24, 0, 1, 6, 11, 4, 5], [12, 15, 0, 1, 6, 11, 4], [13, 14, 1, 6, 11, 4, 5], [15, 9, 0, 1, 6, 11, 4], [13, 28, 0, 1, 6, 11, 4, 5], [13, 15, 0, 6, 11, 5]]
  | 8, 0 => [[13, 0, 1, 6, 11, 4, 5], [14, 1, 6, 11, 4, 5], [0, 1, 6, 11, 4, 18, 5], [28, 0, 1, 6, 11, 4, 5], [15, 0, 1, 6, 11, 4, 5], [13, 0, 1, 6, 11, 5], [15, 0, 6, 11, 4, 5], [27, 0, 1, 6, 11, 4, 5], [12, 0, 1, 6, 11, 4], [9, 0, 1, 6, 11, 4], [0, 17, 1, 6, 11, 4, 5]]
  | 9, 0 => [[0, 1, 6, 11, 4, 5]]
  | _, _ => []
def S63_SS (s j : Nat) : List Nat := ((S63_stT s (j / 64)).getD (j % 64) []).map S63_wireAt
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w))
theorem S63_SD_eq (s j : Nat) :
    S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_htT : Nat → Nat → List Nat
  | 5, 0 => [1094881967, 1259045275]
  | 6, 0 => [83505953, 159334997, 277740288, 513229380, 1056001241, 1100467633, 1223653982, 1271982855, 1306640226, 1374594734, 1612428348, 1638396657, 1788882845, 1852224906, 2188843300, 2225794221, 2295411623, 2312029649, 2446788255, 2502267251, 2806335048, 2995061694, 3092488838, 3109334994, 3291378294, 3535163922, 4004647915, 4127834264, 4130032500, 4255286900]
  | 7, 0 => [261557579, 301287078, 330594466, 884839139, 929714025, 1003244430, 1008025488, 1126430779, 1220425449, 1681408606, 1781505383, 1906889968, 2032144368, 2111290869, 2231159761, 2234477218, 2335581656, 2349565052, 2600546977, 2723733326, 2840817037, 3172292397, 3176403347, 3268703423, 3279241140, 3373125318, 3402427489, 3457611491, 3624810746, 3878360699, 3946867599, 4001547048, 4051289494, 4260668064]
  | 8, 0 => [377404445, 1045560891, 1056098608, 1149982786, 1655218167, 2956663903, 3075069194, 3292250213, 3994207565, 4117393914, 4183115633]
  | 9, 0 => [1771065033]
  | _, _ => []
def S63_htAt (s i : Nat) : Nat := (S63_htT s (i / 64)).getD (i % 64) 0
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 20 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 5 => 24
  | 6 => 266
  | 7 => 527
  | 8 => 33
  | _ => 0
def S63_chT : Nat → Nat → List Nat
  | 5, 0 => [15364522, 111563535, 282654621, 715008966, 869472486, 1180072076, 1234094332, 1247182882, 1484733317, 1539588589, 1771065033, 1781505383, 1906889968, 2032144368, 2775822098, 2991754385, 3172292397, 3218690471, 3238887767, 3459088552, 3547602222, 3696638987, 3805341054, 3933311606]
  | 6, 0 => [17085482, 21387200, 23973272, 26186212, 29205540, 81638771, 94767880, 112173273, 113649455, 126636370, 149227672, 155939100, 240563563, 271137122, 282521346, 289509348, 293783273, 337211470, 376010115, 377404445, 387844795, 400926637, 412188564, 435234633, 435574447, 436761949, 437246004, 445505034, 498372178, 560959032, 562146534, 562760010, 567950368, 576258809, 595268123, 617202558, 638483780, 657737415, 666865411, 686213432, 687400934, 708905987, 731070814, 737971005, 742587143, 763276437, 791933959, 804261020, 827311278, 836888820, 848873875, 867841543, 896720540, 909038349, 915364867, 915631976, 964152172, 969840425, 1034394501, 1034422934, 1045560891, 1056098608, 1066538958, 1070591172]
  | 6, 1 => [1101040617, 1125600596, 1136449927, 1149982786, 1159677334, 1159779086, 1160423136, 1166998932, 1176568293, 1181385826, 1191923543, 1196404584, 1199089167, 1234915909, 1261704327, 1285807721, 1292383517, 1303274213, 1317177943, 1322275516, 1324473752, 1327869312, 1331326935, 1351349013, 1377575702, 1380336150, 1387846058, 1389912493, 1411062121, 1417637917, 1433896150, 1447660101, 1449728152, 1464197371, 1503845731, 1540369640, 1555580491, 1570819567, 1572914501, 1580445198, 1586982725, 1604462125, 1605017589, 1655218167, 1659798548, 1665658517, 1676172331, 1696204152, 1755241078, 1771065033, 1778917896, 1791043102, 1809950560, 1821458552, 1827548963, 1836813532, 1841822057, 1851962484, 1908782987, 1916297502, 1969177732, 2015692689, 2029455609, 2039954560]
  | 6, 2 => [2074534091, 2121669810, 2141506101, 2178680893, 2244917568, 2272970829, 2299825363, 2323291576, 2332947575, 2335483003, 2340629411, 2401852356, 2418717772, 2425181515, 2425928084, 2457745138, 2459071741, 2471439812, 2497078330, 2534004049, 2544102357, 2547314304, 2551312669, 2586177444, 2589876181, 2622462915, 2674379449, 2676567069, 2709575219, 2712234544, 2713062530, 2723733326, 2723956182, 2764215502, 2780747688, 2792784740, 2797565798, 2834959804, 2902849635, 2906932855, 2914279249, 2915971089, 2939361820, 2956663903, 2960214204, 2967104253, 2974557126, 3014854487, 3033296030, 3039815389, 3075069194, 3079747213, 3080443102, 3085509544, 3100541140, 3135696854, 3138262840, 3149603988, 3166462670, 3182732747, 3207290257, 3210894129, 3217743238, 3218973156]
  | 6, 3 => [3232490827, 3234316412, 3236458038, 3238040896, 3242429947, 3247139234, 3254621374, 3261081439, 3281455637, 3291847255, 3292250213, 3302690563, 3336148529, 3336653924, 3338794706, 3359460756, 3359700997, 3360835238, 3365616296, 3375300383, 3386335839, 3411073510, 3417101655, 3428075148, 3433371732, 3473710493, 3484021587, 3493397145, 3493705674, 3496153895, 3553329548, 3556573053, 3571045693, 3599219770, 3600324301, 3610194594, 3663506824, 3696430278, 3784820171, 3786225923, 3786645334, 3791290829, 3809504786, 3818514683, 3852094428, 3858699616, 3868332454, 3887865344, 3899061217, 3902931621, 3918644624, 3947596201, 3948121810, 3953007321, 3987987934, 3993717039, 3994207565, 4001547048, 4020700071, 4073506395, 4087836784, 4098770251, 4116757694, 4117393914]
  | 6, 4 => [4139105362, 4183115633, 4183142413, 4190969911, 4193555983, 4193647487, 4198760795, 4253218849, 4280768423, 4281755984]
  | 7, 0 => [3098663, 15888078, 29413167, 46653894, 61207731, 77181633, 114507636, 122949384, 126167642, 126929450, 132530583, 134293369, 165059185, 166718629, 182881787, 183178773, 183631574, 193833563, 201596587, 221134182, 221617510, 229876540, 232912927, 241354675, 246594186, 248297280, 249353991, 257095655, 277515752, 280811214, 285658567, 298450009, 308987726, 309287231, 310474733, 315075710, 318571941, 336452658, 340022801, 343115720, 343662970, 348281831, 351474388, 376768225, 377404445, 377690532, 379542745, 382240204, 402871904, 412239550, 414813216, 424478644, 426321599, 431054440, 434418807, 435016361, 440673888, 441592157, 450093946, 451236917, 456545294, 458535694, 459639007, 463144675]
  | 7, 1 => [466849319, 473682392, 479326389, 490915342, 499068537, 525360726, 532571038, 535476335, 537999565, 556520754, 557203820, 565462850, 567566570, 567950368, 569642208, 571120283, 577609311, 593032939, 596868741, 603721284, 616185558, 628228245, 671877141, 679534829, 681950388, 686967149, 690752919, 715739208, 748523678, 753612830, 754212259, 782751133, 786823227, 790739066, 804261020, 804331818, 805136737, 814915810, 816218173, 828313034, 834875075, 845412792, 860961376, 866928969, 870858456, 884778126, 886161946, 903553939, 908107285, 933351908, 939296970, 940251742, 946718325, 983936427, 988802102, 1002282968, 1012715665, 1014616834, 1019287415, 1021827146, 1026740288, 1031478842, 1033978148, 1034135920]
  | 7, 2 => [1040711716, 1053431740, 1071161135, 1072801951, 1073747207, 1084109988, 1092462007, 1092977392, 1098253483, 1121847107, 1129149505, 1137459606, 1137692706, 1139702851, 1144205720, 1149825014, 1152051298, 1160493046, 1161947208, 1163899344, 1166762336, 1176618089, 1188648817, 1189566426, 1192152498, 1195988300, 1198691558, 1200788921, 1242339808, 1259161172, 1263865713, 1273105624, 1275237647, 1280352499, 1281688995, 1283679395, 1284342004, 1285807721, 1291763481, 1294879721, 1296526109, 1300332584, 1305474281, 1317177943, 1327265189, 1334153338, 1340959366, 1343611798, 1348034706, 1349401114, 1354873725, 1360114564, 1382347521, 1388763899, 1396523869, 1403851702, 1406747445, 1409333517, 1440379264, 1442694525, 1444532351, 1448069240, 1456328270, 1456468877]
  | 7, 3 => [1483025981, 1488780579, 1497533518, 1505705491, 1512370735, 1519454901, 1521855409, 1572315743, 1576910159, 1581718115, 1582256950, 1605018674, 1610732967, 1611920469, 1611966928, 1614794770, 1626715714, 1655218167, 1677688647, 1689983592, 1693310997, 1693518080, 1700521309, 1700662241, 1729138258, 1730325760, 1730471646, 1731595916, 1738422968, 1752441370, 1762361732, 1770428813, 1771065033, 1771671555, 1787195175, 1792361078, 1794405487, 1830215474, 1836813532, 1838657222, 1860524915, 1865555733, 1865856696, 1893999280, 1898589625, 1910766369, 1917843260, 1937325348, 1939811129, 1945584378, 1946319277, 1947506779, 1955327362, 1971642995, 1973630727, 1974975408, 1984168444, 1989043045, 1990971310, 2028271010, 2038808727, 2046560246, 2054764764, 2056831077]
  | 7, 4 => [2058823558, 2071760816, 2078052622, 2082145540, 2084196869, 2108704797, 2127947388, 2132692905, 2133678589, 2155345689, 2166944755, 2180017426, 2186223862, 2187391529, 2189701513, 2202602160, 2207227820, 2209553021, 2214776375, 2220965076, 2231891146, 2239706999, 2241697478, 2245739145, 2249874561, 2260412278, 2292430556, 2294872160, 2297612865, 2299640868, 2304629153, 2305409877, 2327958312, 2338692548, 2342157452, 2354296456, 2360102769, 2370791114, 2374247687, 2388398938, 2398669294, 2399294055, 2409050358, 2410290079, 2419783179, 2425632401, 2430518178, 2441055895, 2449464583, 2453829175, 2453986947, 2460562743, 2464231516, 2492652978, 2497434036, 2498371920, 2504174257, 2506813668, 2508909637, 2509987282, 2517351385, 2521810172, 2524897224, 2534940073]
  | 7, 5 => [2544020872, 2545139331, 2559252494, 2566746071, 2577283788, 2583288003, 2602793815, 2605481794, 2611235563, 2613740824, 2614008140, 2615839327, 2616019511, 2619800612, 2624278541, 2632844768, 2637928286, 2649464131, 2671167966, 2677743762, 2686609420, 2692377235, 2701811385, 2709833997, 2709903689, 2718162719, 2734995253, 2742986961, 2745978087, 2747186680, 2749118788, 2772650480, 2774041630, 2786868973, 2789455045, 2789741132, 2797512290, 2800393640, 2802631974, 2808708680, 2816374896, 2825655270, 2829904740, 2833020346, 2835101201, 2837184697, 2838372199, 2845638918, 2859531837, 2864383378, 2876319904, 2877655046, 2878214932, 2904529436, 2909844321, 2918478840, 2939523096, 2952297902, 2953091089, 2956027683, 2980000968, 2994061798, 3008048617, 3009409638]
  | 7, 6 => [3018812808, 3040175454, 3040278845, 3043040589, 3049679032, 3068144768, 3075494047, 3081564397, 3108029196, 3116470944, 3123413549, 3132387962, 3142925679, 3158402363, 3183249280, 3195445016, 3212177318, 3215139070, 3222715035, 3223398100, 3223767524, 3230160970, 3230327410, 3230951402, 3236809857, 3247096683, 3249364679, 3297964788, 3310648599, 3313850307, 3316599213, 3326440805, 3327628307, 3328974565, 3344149076, 3346953873, 3370283032, 3379701114, 3383591276, 3391889772, 3400576343, 3403151699, 3412675592, 3413689416, 3436004751, 3444758477, 3449225978, 3452484146, 3455025419, 3465563136, 3468149208, 3489008055, 3496311667, 3501996567, 3502887463, 3507573594, 3508068916, 3530668657, 3531031326, 3545811492, 3556349209, 3559447314, 3562033386, 3568609182]
  | 7, 7 => [3593876292, 3600699417, 3601086604, 3608436963, 3650233387, 3655518967, 3657858408, 3669798075, 3672236850, 3707134024, 3712281583, 3719177586, 3719491895, 3723885766, 3742045238, 3762268084, 3787468654, 3790460472, 3790642141, 3799904707, 3818274413, 3821834594, 3828901385, 3884733739, 3901931700, 3902931621, 3913484967, 3924025284, 3925260859, 3929462602, 3931964952, 3936672914, 3938676465, 3939374022, 3957405316, 3964331104, 3965231323, 3966121234, 3972429817, 3976658951, 3983111160, 3988592975, 3994597251, 4003139030, 4005134968, 4006322470, 4007823160, 4012808975, 4021658590, 4033942155, 4057779313, 4057865290, 4064682695, 4067268767, 4070308225, 4070543129, 4089955525, 4090144516, 4099019146, 4100206648, 4153211438, 4155468768, 4160977573, 4165172421]
  | 7, 8 => [4186763079, 4193555983, 4205975172, 4213141874, 4213562415, 4220320049, 4221609244, 4222483001, 4232988678, 4255761824, 4270303968, 4274960332, 4279382864, 4280647257, 4281585990]
  | 8, 0 => [396658080, 425134097, 426321599, 606762208, 898597999, 1000624992, 1023954151, 1156558582, 1188648817, 1311835166, 1560379217, 1771065033, 2009846146, 2197992406, 2408277422, 2415487734, 2486637980, 2699134869, 2753775152, 2975378703, 3020376302, 3125256504, 3156022320, 3223876062, 3232317810, 3330985936, 3339244966, 3560605343, 3857892104, 3937681460, 4128655841, 4180529561, 4271315634]
  | _, _ => []
def S63_cvT : Nat → Nat → List (Nat × Nat)
  | 5, 0 => [(893649412, 0), (1343246851, 0), (528641, 0), (893649411, 0), (625738241, 0), (1414267393, 0), (1048837, 0), (1376801283, 0), (1048840, 0), (1359745537, 0), (0, 0), (625754624, 0), (625213952, 0), (807168, 0), (1048837, 0), (1074528773, 0), (827081216, 0), (803077, 0), (1048837, 0), (1343246851, 0), (528648, 0), (1048840, 0), (1414267393, 0), (625738241, 0)]
  | 6, 0 => [(24836, 0), (625213952, 0), (5, 0), (786693, 0), (1376539138, 0), (827081218, 0), (1376539138, 0), (625213952, 0), (803074, 0), (827081218, 0), (803077, 0), (810287617, 0), (625754624, 0), (1069315, 0), (57601, 0), (5, 0), (8446466, 0), (1095778819, 0), (1342984706, 0), (57600, 0), (7, 0), (8449, 0), (8413698, 0), (810287617, 0), (894452227, 0), (625738241, 0), (827081216, 0), (827081218, 0), (3, 0), (893649411, 0), (528641, 0), (262402, 0), (5, 0), (1, 0), (827081216, 0), (625738241, 0), (295175, 0), (1376539138, 0), (827081216, 0), (1376801283, 0), (1359745537, 0), (57601, 0), (8, 0), (1048834, 0), (528641, 0), (8462848, 0), (3, 0), (790785, 0), (8449, 0), (807168, 0), (1073799680, 0), (1359745537, 0), (827081216, 0), (625738241, 0), (1065219, 0), (8449, 0), (827081216, 0), (1048837, 0), (625754624, 0), (528641, 0), (8448, 0), (807168, 0), (5, 0), (827081218, 0)]
  | 6, 1 => [(1, 0), (5, 0), (262402, 0), (262400, 0), (1359745537, 0), (625213952, 0), (5, 0), (625754624, 0), (5, 0), (528641, 0), (5, 0), (827081216, 0), (894452227, 0), (827081218, 0), (1376539138, 0), (625213952, 0), (625213952, 0), (790785, 0), (807168, 0), (894452227, 0), (893649411, 0), (827081216, 0), (8462850, 0), (1342984704, 0), (827081216, 0), (1, 0), (827081218, 0), (3, 0), (803077, 0), (807168, 0), (57601, 0), (528641, 0), (1376801283, 0), (73985, 0), (59769346, 0), (1048832, 0), (807168, 0), (894452228, 0), (1376801283, 0), (1048840, 0), (7, 0), (1342984706, 0), (894452227, 0), (24832, 0), (1048840, 0), (5, 0), (790785, 0), (893649412, 0), (25223680, 0), (0, 0), (1095778820, 0), (5, 0), (4, 0), (1376801284, 0), (810287617, 0), (8, 0), (827326976, 0), (262402, 0), (0, 0), (803077, 0), (5, 0), (827326978, 0), (827081218, 0), (786689, 0)]
  | 6, 2 => [(625738241, 0), (786689, 0), (1048832, 0), (625213952, 0), (1048837, 0), (823132672, 0), (810287617, 0), (25223682, 0), (1048834, 0), (8449, 0), (7, 0), (827081218, 0), (625754624, 0), (827081216, 0), (625754624, 0), (8452, 0), (1376539138, 0), (73985, 0), (625754624, 0), (2, 0), (625213952, 0), (3, 0), (625213952, 0), (1376801284, 0), (1095778819, 0), (625213952, 0), (58794496, 0), (807168, 0), (894452227, 0), (625213952, 0), (1095778819, 0), (1073799680, 0), (786693, 0), (803074, 0), (1073766912, 0), (25240064, 0), (1073799680, 0), (893649411, 0), (1048834, 0), (1095778819, 0), (1048837, 0), (1073766912, 0), (1048839, 0), (57600, 0), (1376801283, 0), (7, 0), (823132674, 0), (1376539138, 0), (8449, 0), (893649412, 0), (24832, 0), (790785, 0), (24835, 0), (5, 0), (1048837, 0), (625738241, 0), (3, 0), (57601, 0), (894452228, 0), (5, 0), (1048834, 0), (5, 0), (6, 0), (625213952, 0)]
  | 6, 3 => [(57601, 0), (625754624, 0), (1376539138, 0), (8, 0), (58794498, 0), (5, 0), (73985, 0), (528641, 0), (1376539138, 0), (893649412, 0), (786688, 0), (7, 0), (8, 0), (893649411, 0), (1069315, 0), (1359745537, 0), (625213952, 0), (25240066, 0), (1073799682, 0), (73987, 0), (1359745537, 0), (827081216, 0), (1376801284, 0), (528641, 0), (8, 0), (3, 0), (1073766914, 0), (1376539138, 0), (24835, 0), (1048832, 0), (295175, 0), (1095778820, 0), (625754624, 0), (827081218, 0), (1376539138, 0), (1048832, 0), (1048840, 0), (625213952, 0), (1343246851, 0), (1376801283, 0), (1048837, 0), (8, 0), (827081216, 0), (1376539138, 0), (5, 0), (1048840, 0), (625754624, 0), (827081216, 0), (894452228, 0), (790785, 0), (26214914, 0), (803074, 0), (803074, 0), (8, 0), (625754624, 0), (625213952, 0), (73984, 0), (1073766912, 0), (8446464, 0), (262402, 0), (827081218, 0), (1048837, 0), (1, 0), (1048832, 0)]
  | 6, 4 => [(8413696, 0), (803072, 0), (1048840, 0), (625754624, 0), (625754624, 0), (73988, 0), (1376539138, 0), (528641, 0), (73987, 0), (625754624, 0)]
  | 7, 0 => [(24836, 0), (57601, 0), (24834, 0), (73988, 0), (1048832, 0), (24835, 0), (57600, 0), (57602, 0), (73986, 0), (803072, 0), (262402, 0), (8449, 0), (24836, 0), (73988, 0), (7, 0), (5, 0), (790785, 0), (5, 0), (786690, 0), (73988, 0), (57600, 0), (57602, 0), (24832, 0), (24834, 0), (786690, 0), (1, 0), (1048834, 0), (3, 0), (1, 0), (24834, 0), (807170, 0), (8448, 0), (807168, 0), (24835, 0), (8449, 0), (803074, 0), (24832, 0), (73984, 0), (24832, 0), (57602, 0), (73984, 0), (24834, 0), (1, 0), (57601, 0), (57600, 0), (4, 0), (262402, 0), (1048836, 0), (262400, 0), (1, 0), (73984, 0), (1, 0), (8448, 0), (8448, 0), (24832, 0), (5, 0), (24834, 0), (807168, 0), (786688, 0), (57600, 0), (1048835, 0), (786690, 0), (1048832, 0), (8451, 0)]
  | 7, 1 => [(1048832, 0), (1069315, 0), (3, 0), (8449, 0), (7, 0), (803072, 0), (803072, 0), (262400, 0), (1048832, 0), (2, 0), (786688, 0), (786690, 0), (262403, 0), (5, 0), (24832, 0), (5, 0), (262400, 0), (7, 0), (1069315, 0), (803072, 0), (57600, 0), (803074, 0), (1048832, 0), (3, 0), (73986, 0), (8, 0), (1, 0), (1, 0), (57600, 0), (262402, 0), (5, 0), (8449, 0), (786688, 0), (1069315, 0), (6, 0), (57602, 0), (1048834, 0), (5, 0), (1065219, 0), (57602, 0), (8452, 0), (1069316, 0), (2, 0), (24832, 0), (803074, 0), (24834, 0), (6, 0), (73986, 0), (24832, 0), (786688, 0), (262404, 0), (5, 0), (24834, 0), (262404, 0), (4, 0), (1048832, 0), (1, 0), (57600, 0), (57602, 0), (57600, 0), (1048834, 0), (1, 0), (24832, 0), (5, 0)]
  | 7, 2 => [(24832, 0), (73985, 0), (57600, 0), (24835, 0), (7, 0), (786688, 0), (803074, 0), (57600, 0), (1, 0), (8, 0), (7, 0), (803074, 0), (24834, 0), (786690, 0), (3, 0), (0, 0), (73984, 0), (73986, 0), (57600, 0), (786690, 0), (786689, 0), (1, 0), (73984, 0), (24832, 0), (5, 0), (24835, 0), (0, 0), (3, 0), (786689, 0), (73984, 0), (0, 0), (1065220, 0), (1048832, 0), (24832, 0), (3, 0), (1048834, 0), (8448, 0), (5, 0), (73985, 0), (807168, 0), (7, 0), (5, 0), (73987, 0), (8, 0), (8448, 0), (8448, 0), (803072, 0), (1, 0), (1065219, 0), (803074, 0), (786690, 0), (57602, 0), (1048832, 0), (262400, 0), (5, 0), (57600, 0), (786688, 0), (7, 0), (1069316, 0), (73987, 0), (24836, 0), (803072, 0), (803074, 0), (24834, 0)]
  | 7, 3 => [(807170, 0), (73984, 0), (786688, 0), (3, 0), (8, 0), (1, 0), (786688, 0), (24834, 0), (262402, 0), (57602, 0), (57602, 0), (4, 0), (73987, 0), (57601, 0), (1048832, 0), (4, 0), (57602, 0), (24832, 0), (803072, 0), (8448, 0), (807168, 0), (1048834, 0), (807168, 0), (24834, 0), (24835, 0), (8449, 0), (3, 0), (57601, 0), (24832, 0), (5, 0), (73988, 0), (1, 0), (0, 0), (807168, 0), (262400, 0), (57601, 0), (262400, 0), (57600, 0), (8, 0), (57602, 0), (24834, 0), (262400, 0), (73986, 0), (24832, 0), (7, 0), (8449, 0), (786690, 0), (57600, 0), (6, 0), (57602, 0), (1048835, 0), (1, 0), (262400, 0), (807170, 0), (8451, 0), (803072, 0), (1069315, 0), (1048834, 0), (8, 0), (8450, 0), (807170, 0), (57602, 0), (803074, 0), (73986, 0)]
  | 7, 4 => [(57602, 0), (6, 0), (262403, 0), (24834, 0), (57601, 0), (73984, 0), (1, 0), (262402, 0), (1, 0), (4, 0), (57600, 0), (1048834, 0), (57602, 0), (5, 0), (3, 0), (8449, 0), (803072, 0), (57600, 0), (7, 0), (786688, 0), (1048832, 0), (8450, 0), (6, 0), (803074, 0), (8450, 0), (807170, 0), (24832, 0), (8450, 0), (803072, 0), (24832, 0), (24834, 0), (807170, 0), (24832, 0), (803072, 0), (57600, 0), (262402, 0), (8, 0), (24832, 0), (73987, 0), (803072, 0), (803074, 0), (262402, 0), (8449, 0), (790785, 0), (1, 0), (3, 0), (8452, 0), (1069316, 0), (57600, 0), (24832, 0), (5, 0), (24832, 0), (57600, 0), (24835, 0), (73987, 0), (8448, 0), (1, 0), (8450, 0), (807168, 0), (1048836, 0), (807170, 0), (786690, 0), (1, 0), (262404, 0)]
  | 7, 5 => [(57602, 0), (786688, 0), (786690, 0), (1, 0), (7, 0), (24835, 0), (262400, 0), (8448, 0), (262402, 0), (8450, 0), (790785, 0), (24835, 0), (807168, 0), (73986, 0), (807170, 0), (3, 0), (24834, 0), (73985, 0), (1, 0), (786688, 0), (2, 0), (7, 0), (3, 0), (1048835, 0), (262400, 0), (262402, 0), (57602, 0), (1048834, 0), (73988, 0), (1, 0), (2, 0), (1, 0), (807168, 0), (57600, 0), (7, 0), (1065220, 0), (57600, 0), (73988, 0), (5, 0), (803074, 0), (8, 0), (3, 0), (73985, 0), (1, 0), (8448, 0), (1065219, 0), (786689, 0), (807168, 0), (24834, 0), (24836, 0), (24834, 0), (57600, 0), (24836, 0), (24834, 0), (8, 0), (5, 0), (262400, 0), (24835, 0), (1, 0), (57601, 0), (5, 0), (4, 0), (4, 0), (8449, 0)]
  | 7, 6 => [(786689, 0), (24836, 0), (803074, 0), (786688, 0), (1, 0), (3, 0), (807168, 0), (1048836, 0), (24832, 0), (24834, 0), (1, 0), (8448, 0), (807168, 0), (73987, 0), (4, 0), (57600, 0), (8450, 0), (24832, 0), (807170, 0), (24834, 0), (73986, 0), (73986, 0), (3, 0), (3, 0), (262400, 0), (73984, 0), (807170, 0), (57602, 0), (786689, 0), (24832, 0), (262402, 0), (73987, 0), (57601, 0), (1, 0), (262400, 0), (1048834, 0), (1048832, 0), (73984, 0), (57602, 0), (1, 0), (262402, 0), (8450, 0), (803074, 0), (807170, 0), (803072, 0), (24832, 0), (5, 0), (57602, 0), (8448, 0), (807168, 0), (5, 0), (0, 0), (1, 0), (24834, 0), (1048832, 0), (262402, 0), (57601, 0), (73986, 0), (786688, 0), (8448, 0), (807168, 0), (262400, 0), (5, 0), (803072, 0)]
  | 7, 7 => [(57600, 0), (1065219, 0), (57600, 0), (8, 0), (262400, 0), (7, 0), (8450, 0), (3, 0), (57600, 0), (0, 0), (24832, 0), (786690, 0), (24832, 0), (1065219, 0), (24832, 0), (57602, 0), (7, 0), (807168, 0), (24832, 0), (57601, 0), (1, 0), (24834, 0), (8449, 0), (73987, 0), (57602, 0), (8, 0), (786690, 0), (1, 0), (57600, 0), (786688, 0), (1, 0), (786688, 0), (73984, 0), (57602, 0), (7, 0), (807170, 0), (262400, 0), (8450, 0), (1065220, 0), (807170, 0), (57600, 0), (7, 0), (8451, 0), (24835, 0), (1069315, 0), (790785, 0), (786688, 0), (24834, 0), (2, 0), (73984, 0), (24834, 0), (57600, 0), (24832, 0), (5, 0), (5, 0), (262402, 0), (73987, 0), (0, 0), (262403, 0), (1, 0), (262403, 0), (24832, 0), (57602, 0), (57600, 0)]
  | 7, 8 => [(790785, 0), (5, 0), (57602, 0), (73987, 0), (7, 0), (1048835, 0), (803072, 0), (5, 0), (73984, 0), (1048834, 0), (786690, 0), (786690, 0), (24834, 0), (1, 0), (2, 0)]
  | 8, 0 => [(2, 0), (3, 0), (1, 0), (1, 0), (1, 0), (2, 0), (0, 0), (0, 0), (3, 0), (3, 0), (4, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0), (4, 0), (0, 0), (2, 0), (0, 0), (2, 0), (0, 0), (0, 0), (2, 0), (2, 0), (0, 0), (0, 0)]
  | _, _ => []
def S63_chAt (s i : Nat) : Nat := (S63_chT s (i / 64)).getD (i % 64) 0
def S63_cvAt (s i : Nat) : Nat :=
  let e := (S63_cvT s (i / 64)).getD (i % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 20 0 (S63_CN s)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_4 roots_d4_4 8 s ws hint
  | 1 => checkCutEntry dom_d1_1 roots_d1_1 7 s ws hint
  | 2 => checkCutEntry dom_d8_0 roots_d8_0 8 s ws hint
  | 3 => checkCutEntry dom_d32_0 roots_d32_0 7 s ws hint
  | 4 => checkCutEntry dom_d32_32 roots_d32_32 7 s ws hint
  | 5 => checkCutEntry dom_d2_0 roots_d2_0 6 s ws hint
  | 6 => checkCutEntry dom_d16_16 roots_d16_16 6 s ws hint
  | 7 => checkCutEntry dom_d16_0 roots_d16_0 6 s ws hint
  | 8 => checkCutEntry dom_d2_2 roots_d2_2 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_0 _ hc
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
theorem S63_z4 : ∀ i, 0 ≤ i → i < 0 → S63_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z5 : ∀ i, 0 ≤ i → i < 2 → S63_Z 5 i = true :=
  span_ok (by decide +kernel : span (S63_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_0 : ∀ i, 0 ≤ i → i < 0 + 16 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z6_1 : ∀ i, 16 ≤ i → i < 16 + 14 → S63_Z 6 i = true :=
  span_ok (by decide +kernel : span (S63_Z 6) 14 16 = true)
theorem S63_z6 : ∀ i, 0 ≤ i → i < 30 → S63_Z 6 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z6_0 i (by omega) (by omega) else S63_z6_1 i (by omega) (by omega)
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
theorem S63_z7_2 : ∀ i, 32 ≤ i → i < 32 + 2 → S63_Z 7 i = true :=
  span_ok (by decide +kernel : span (S63_Z 7) 2 32 = true)
theorem S63_z7 : ∀ i, 0 ≤ i → i < 34 → S63_Z 7 i = true := fun i _ hi =>
  if h0 : i < 16 then S63_z7_0 i (by omega) (by omega) else if h1 : i < 32 then S63_z7_1 i (by omega) (by omega) else S63_z7_2 i (by omega) (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_z8 : ∀ i, 0 ≤ i → i < 11 → S63_Z 8 i = true :=
  span_ok (by decide +kernel : span (S63_Z 8) 11 0 = true)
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

theorem hT6 : ∀ r : Fin 64, goalT.testBit r.val = (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalT 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78566__k10_aux

theorem PEqualNP.Outside.V_meta_78566__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073247486080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78566__k10_aux.upper, PEqualNP.Outside.V_meta_78566__k10_aux.lower⟩
