import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105192__k11_aux

def tabT : ℕ := 0xfffffff0ffff8800 * 2 ^ 64 + 0xfc00f00000000000

def fn (x : Fin 7 → Bool) : Bool := tabT.testBit (PEqualNP.MetaComplexity.tableIndex x)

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

theorem noCircuit_gen {dom goal cap : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : dom &&& mask256 = dom) (h0 : isConstB dom goal = false)
    (hnd : (roots.map (· &&& dom)).Nodup)
    (hp : pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 &&
      (goal &&& dom).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dom)).sublists, zs ≠ roots.map (· &&& dom) →
      unorientedCov pairs zs = false)
    (hfull : ∀ s, s ≤ cap → RunD dom (goal &&& dom) s (roots.map (· &&& dom)) → False) :
    Lower dom roots goal (cap + 1) := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dom)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dom)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dom)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def nlet (a : Nat) (f : Nat → Nat) : Nat :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

def pc64 (w : Nat) : Nat :=
  nlet (Nat.sub w (Nat.land (Nat.shiftRight w 1) 6148914691236517205)) fun a =>
  nlet (Nat.add (Nat.land a 3689348814741910323) (Nat.land (Nat.shiftRight a 2) 3689348814741910323)) fun b =>
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add b (Nat.shiftRight b 4)) 1085102592571150095)
    72340172838076673) 56) 255

def pcW (w : Nat) : Nat :=
  Nat.add (pc64 (Nat.land w 18446744073709551615)) (pc64 (Nat.shiftRight w 64))

def ckey (xv y : Nat) (zs : List Nat) : Nat :=
  zs.foldl (fun t w =>
    nlet (Nat.land w xv) fun a =>
    nlet (Nat.add (Nat.add (Nat.add (Nat.mul (pcW a) 4225) (Nat.mul (pcW w) 65)) (pcW (Nat.land a y))) 1) fun h =>
    Nat.add t (Nat.land (Nat.add (Nat.mul (Nat.mul h h) 2654435761) (Nat.mul h 40503)) 4294967295)) 0

def ckeys (xs : List Nat) (y : Nat) (zs : List Nat) : List Nat := xs.map (fun xv => ckey xv y zs)

def cselStep (st : List Nat × List (Nat × Nat)) (c : Nat × Nat × Nat × Nat) : List Nat × List (Nat × Nat) :=
  let ki := st.1.getD c.1 0
  let kj := st.1.getD c.2.1 0
  if kj < ki then ((st.1.set c.1 kj).set c.2.1 ki, (c.2.2.1, c.2.2.2) :: st.2) else st

def forceL : List Nat → (List Nat → List (Nat × Nat)) → List (Nat × Nat)
  | [], k => k []
  | a :: t, k =>
    match a with
    | 0 => forceL t (fun r => k (0 :: r))
    | n + 1 => forceL t (fun r => k ((n + 1) :: r))

def csel (keys : List Nat) (net : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat) :=
  forceL keys (fun ks => (net.foldl cselStep (ks, [])).2.reverse)

def capply (dm y : Nat) (ms : List (Nat × Nat)) (zs : List Nat) : List Nat :=
  ms.foldl (fun acc m =>
    if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] y == y) then acc.map (applyMoves [m])
    else acc) zs

theorem capply_runD {dm Y u} : ∀ (ms : List (Nat × Nat)) (zs : List Nat),
    RunD dm Y u zs → RunD dm Y u (capply dm Y ms zs)
  | [], _, h => h
  | m :: rest, zs, h => by
    have h1 : RunD dm Y u (if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] Y == Y)
        then zs.map (applyMoves [m]) else zs) := by
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact applyMoves_runD [m] (by simp [hc.1.1]) hc.1.2 hc.2 h
      · exact h
    exact capply_runD rest _ h1

def nletB (a : Nat) (f : Nat → Bool) : Bool :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem nletB_eq (a : Nat) (f : Nat → Bool) : nletB a f = f a := by
  unfold nletB; cases a <;> rfl

def crange (cp : Nat → Nat) (chk : Nat → Bool) (h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, j, e =>
    if j = e then false
    else nletB (cp j) fun x =>
      if Nat.shiftRight x 16 = h then chk (Nat.land x 65535)
      else crange cp chk h f (j + 1) e

theorem crange_sound {cp : Nat → Nat} {chk : Nat → Bool} {h : Nat} :
    ∀ (f j e : Nat), crange cp chk h f j e = true → ∃ k, chk k = true
  | 0, _, _, hh => by simp [crange] at hh
  | f + 1, j, e, hh => by
    rw [crange] at hh
    split at hh
    · contradiction
    · rw [nletB_eq] at hh
      split at hh
      · exact ⟨_, hh⟩
      · exact crange_sound f _ _ hh

def iprobe (ht : Nat → Nat) (n h : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, i => if ht i = h then i else iprobe ht n h f (i + 1)

def goalT : Nat := tabT

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd13_9_pairsG : List (Nat × Nat) := [(11, 75), (25, 89), (27, 59), (27, 91), (41, 105), (43, 59), (43, 107), (57, 59), (57, 121), (73, 75), (73, 89), (73, 105)]
set_option maxRecDepth 100000 in
def Sd13_9_r1sG : List Nat := [11, 25, 27, 27, 41, 43, 43, 57, 57, 73, 73, 73]
set_option maxRecDepth 100000 in
def Sd13_9_r2sG : List Nat := [75, 89, 59, 91, 105, 59, 107, 59, 121, 75, 89, 105]
def Sd13_9_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd13_9_pool6G : List Nat := []
def Sd13_9_xsM : List Nat := roots_d13_9.map (· &&& dom_d13_9)
def Sd13_9_goalM : Nat := goalT &&& dom_d13_9
def Sd13_9_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd13_9_dictT : Nat → List Nat
  | 0 => [(576469548530665472 * 18446744073709551616 + 576469548530665472), (720575940547051520 * 18446744073709551616 + 720575940547051520), (720586935629776896 * 18446744073709551616 + 720586935495557120), (720586935663331840 * 18446744073709551616 + 0), (720586935495557120 * 18446744073709551616 + 720575940379279360), (720575940379279360 * 18446744073709551616 + 720575940379279360), (720586935663329280 * 18446744073709551616 + 720586935663329280), (720586935495557120 * 18446744073709551616 + 720586935495557120), (720586935495557120 * 18446744073709551616 + 0), (720586935663331840 * 18446744073709551616 + 720586935495557120), 720586935663331840, (167774720 * 18446744073709551616 + 167774720), (720586935663331840 * 18446744073709551616 + 576469548530665472)]
  | _ => []
def Sd13_9_wireAt (i : Nat) : Nat := (Sd13_9_dictT (i / 64)).getD (i % 64) 0
def Sd13_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 3], [0, 5, 6, 3], [0, 1, 7, 3], [0, 1, 8, 9]]
  | _ => []
def Sd13_9_stT_L4 : Nat → List (List Nat)
  | 0 => [[10, 0, 1, 7], [11, 0, 1, 3], [0, 1, 8, 7, 3], [0, 1, 7, 3], [10, 0, 1, 7, 3], [0, 1, 7, 6, 3], [0, 1, 7, 3, 12], [0, 5, 1, 7, 3], [11, 0, 1, 7, 3]]
  | _ => []
def Sd13_9_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 3]]
  | _ => []
def Sd13_9_stT : Nat → Nat → List (List Nat)
  | 3 => Sd13_9_stT_L3
  | 4 => Sd13_9_stT_L4
  | 5 => Sd13_9_stT_L5
  | _ => fun _ => []
def Sd13_9_SS (s j : Nat) : List Nat := ((Sd13_9_stT s (j / 64)).getD (j % 64) []).map Sd13_9_wireAt
def Sd13_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd13_9_SS s j).map (fun w => (w, projBit Sd13_9_r1sG w, projBit Sd13_9_r2sG w))
theorem Sd13_9_SD_eq (s j : Nat) :
    Sd13_9_SD s j = (Sd13_9_SS s j).map (fun w => (w, projBit Sd13_9_r1sG w, projBit Sd13_9_r2sG w)) := rfl
def Sd13_9_htAt (s i : Nat) : Nat := hk 0 (Sd13_9_SS s i)
def Sd13_9_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd13_9_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 2, 3]
  | _ => []
def Sd13_9_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8]
  | _ => []
def Sd13_9_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd13_9_btT : Nat → Nat → List Nat
  | 3 => Sd13_9_btT_L3
  | 4 => Sd13_9_btT_L4
  | 5 => Sd13_9_btT_L5
  | _ => fun _ => []
def Sd13_9_btAt (s b : Nat) : Nat := (Sd13_9_btT s (b / 64)).getD (b % 64) 0
def Sd13_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd13_9_htAt s) (Sd13_9_NN s) h1 4 (Sd13_9_btAt s (h1 % Sd13_9_BM s))
def Sd13_9_idx (s : Nat) (zs : List Nat) : Nat := Sd13_9_idxH s (hk 0 zs)
def Sd13_9_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd13_9_CM : Nat → Nat
  | _ => 1
def Sd13_9_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_9_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_9_cbAt (s b : Nat) : Nat := (Sd13_9_cbT s (b / 64)).getD (b % 64) 0
def Sd13_9_cpAt (s i : Nat) : Nat := (Sd13_9_cpT s (i / 64)).getD (i % 64) 0
def Sd13_9_cvAt (k : Nat) : Nat :=
  let e := (Sd13_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd13_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd13_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd13_9_cpAt s) (fun k => Sd13_9_checkCutByIdx s ws (Sd13_9_cvAt k)) (h1 / Sd13_9_CM s) 12
    (Sd13_9_cbAt s (h1 % Sd13_9_CM s)) (Sd13_9_cbAt s (h1 % Sd13_9_CM s + 1))
def Sd13_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd13_9_cutHitH s (hk 0 ws) ws
theorem Sd13_9_cutHitH_sound {u ys} (h : Sd13_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d13_9 Sd13_9_goalM u ys := by
  unfold Sd13_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd13_9_checkCutByIdx u ys (Sd13_9_cvAt k) = true := hk1
  unfold Sd13_9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd13_9_cutHit_sound {u ys} (h : Sd13_9_cutHit u ys = true) : ¬ RunD dom_d13_9 Sd13_9_goalM u ys := Sd13_9_cutHitH_sound h
def Sd13_9_symsG : List (List (Nat × Nat)) := []
theorem Sd13_9_symsG_ok : Sd13_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d13_9 == dom_d13_9) && (applyMoves ms Sd13_9_goalM == Sd13_9_goalM)) = true := by decide +kernel
def Sd13_9_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd13_9_xsG : List Nat := [(576469548530665472 * 18446744073709551616 + 576469548530665472), (720575940547051520 * 18446744073709551616 + 720575940547051520), (720586935495557120 * 18446744073709551616 + 720586935495557120)]
def Sd13_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd13_9_symsG cz (hk 0 cz)
def Sd13_9_oriC (zs : List Nat) : List Nat := capply dom_d13_9 Sd13_9_goalM (csel (ckeys Sd13_9_xsG Sd13_9_goalM zs) Sd13_9_netG) zs
def Sd13_9_ori (zs : List Nat) : List Nat := Sd13_9_oriP (Sd13_9_oriC zs)
theorem Sd13_9_ori_ok {u ys} (h : RunD dom_d13_9 Sd13_9_goalM u ys) : RunD dom_d13_9 Sd13_9_goalM u (Sd13_9_ori ys) :=
  pickMin_runD 0 (Sd13_9_oriC ys) (capply_runD (csel (ckeys Sd13_9_xsG Sd13_9_goalM ys) Sd13_9_netG) ys h) Sd13_9_symsG (Sd13_9_oriC ys) (hk 0 (Sd13_9_oriC ys)) Sd13_9_symsG_ok (capply_runD (csel (ckeys Sd13_9_xsG Sd13_9_goalM ys) Sd13_9_netG) ys h)
def Sd13_9_Z (s : Nat) := bar dom_d13_9 Sd13_9_goalM Sd13_9_pairsG Sd13_9_r1sG Sd13_9_r2sG Sd13_9_mpG Sd13_9_SD Sd13_9_SS Sd13_9_NN Sd13_9_htAt Sd13_9_idxH Sd13_9_ori 0 Sd13_9_pool6G Sd13_9_cutHitH s
theorem Sd13_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd13_9_Z 0 i = true := by omega
theorem Sd13_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd13_9_Z 1 i = true := by omega
theorem Sd13_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd13_9_Z 2 i = true := by omega
theorem Sd13_9_z3_0 : span (Sd13_9_Z 3) 4 0 = true := by decide +kernel
theorem Sd13_9_z3_1 : span (Sd13_9_Z 3) 1 4 = true := by decide +kernel
theorem Sd13_9_z3 : ∀ i, 0 ≤ i → i < 5 → Sd13_9_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd13_9_z3_0 i (by omega) (by omega) else span_ok Sd13_9_z3_1 i (by omega) (by omega))
theorem Sd13_9_z4_0 : span (Sd13_9_Z 4) 4 0 = true := by decide +kernel
theorem Sd13_9_z4_1 : span (Sd13_9_Z 4) 4 4 = true := by decide +kernel
theorem Sd13_9_z4_2 : span (Sd13_9_Z 4) 1 8 = true := by decide +kernel
theorem Sd13_9_z4 : ∀ i, 0 ≤ i → i < 9 → Sd13_9_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd13_9_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd13_9_z4_1 i (by omega) (by omega) else span_ok Sd13_9_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_9_z5 : ∀ i, 0 ≤ i → i < 1 → Sd13_9_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd13_9_Z 5) 1 0 = true)
theorem Sd13_9_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd13_9_NN s, Sd13_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd13_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_9_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_9_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_9_z5 i (Nat.zero_le i) hi
def Sd13_9_RootG (s : Nat) : Bool :=
  scr dom_d13_9 Sd13_9_goalM s Sd13_9_pool6G Sd13_9_xsM || Sd13_9_cutHit s (Sd13_9_ori Sd13_9_xsM) || found Sd13_9_SS Sd13_9_NN Sd13_9_idx s (Sd13_9_ori Sd13_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_9_rootChecked : span Sd13_9_RootG 3 3 = true := by decide +kernel
theorem Sd13_9_proper_failG : ∀ zs ∈ Sd13_9_xsM.sublists, zs ≠ Sd13_9_xsM → unorientedCov Sd13_9_pairsG zs = false := by decide +kernel
theorem Sd13_9_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d13_9 Sd13_9_goalM s Sd13_9_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd13_9_rootChecked s hmin (by omega)
  unfold Sd13_9_RootG at hr
  rw [scr_no Sd13_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd13_9_cutHit_sound hcut (Sd13_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd13_9_SD_eq (by decide +kernel) Sd13_9_ori_ok Sd13_9_cutHitH_sound Sd13_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd13_9_ori_ok h))
theorem Sd13_9_noCircuit : Lower dom_d13_9 roots_d13_9 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd13_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd13_9_proper_failG Sd13_9_noRunFull
theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 6 := Sd13_9_noCircuit

def dom_d39_35 : Nat := (578721382569869312 * 18446744073709551616 + 578721382569869312)
set_option maxRecDepth 100000 in
def roots_d39_35 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_35_pairsG : List (Nat × Nat) := [(43, 59), (43, 107), (51, 59), (51, 115), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd39_35_r1sG : List Nat := [43, 43, 51, 51, 99, 99]
set_option maxRecDepth 100000 in
def Sd39_35_r2sG : List Nat := [59, 107, 59, 115, 107, 115]
def Sd39_35_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_35_pool6G : List Nat := []
def Sd39_35_xsM : List Nat := roots_d39_35.map (· &&& dom_d39_35)
def Sd39_35_goalM : Nat := goalT &&& dom_d39_35
def Sd39_35_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_35_dictT : Nat → List Nat
  | 0 => [(576469548396445696 * 18446744073709551616 + 576469548396445696), (578712552117108736 * 18446744073709551616 + 578712552117108736), (578721382569869312 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_35_wireAt (i : Nat) : Nat := (Sd39_35_dictT (i / 64)).getD (i % 64) 0
def Sd39_35_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_35_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_35_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_35_stT_L2
  | 3 => Sd39_35_stT_L3
  | _ => fun _ => []
def Sd39_35_SS (s j : Nat) : List Nat := ((Sd39_35_stT s (j / 64)).getD (j % 64) []).map Sd39_35_wireAt
def Sd39_35_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_35_SS s j).map (fun w => (w, projBit Sd39_35_r1sG w, projBit Sd39_35_r2sG w))
theorem Sd39_35_SD_eq (s j : Nat) :
    Sd39_35_SD s j = (Sd39_35_SS s j).map (fun w => (w, projBit Sd39_35_r1sG w, projBit Sd39_35_r2sG w)) := rfl
def Sd39_35_htAt (s i : Nat) : Nat := hk 0 (Sd39_35_SS s i)
def Sd39_35_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_35_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_35_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_35_btT : Nat → Nat → List Nat
  | 2 => Sd39_35_btT_L2
  | 3 => Sd39_35_btT_L3
  | _ => fun _ => []
def Sd39_35_btAt (s b : Nat) : Nat := (Sd39_35_btT s (b / 64)).getD (b % 64) 0
def Sd39_35_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_35_htAt s) (Sd39_35_NN s) h1 4 (Sd39_35_btAt s (h1 % Sd39_35_BM s))
def Sd39_35_idx (s : Nat) (zs : List Nat) : Nat := Sd39_35_idxH s (hk 0 zs)
def Sd39_35_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_35_CM : Nat → Nat
  | _ => 1
def Sd39_35_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_35_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_35_cbAt (s b : Nat) : Nat := (Sd39_35_cbT s (b / 64)).getD (b % 64) 0
def Sd39_35_cpAt (s i : Nat) : Nat := (Sd39_35_cpT s (i / 64)).getD (i % 64) 0
def Sd39_35_cvAt (k : Nat) : Nat :=
  let e := (Sd39_35_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_35_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_35_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_35_cpAt s) (fun k => Sd39_35_checkCutByIdx s ws (Sd39_35_cvAt k)) (h1 / Sd39_35_CM s) 12
    (Sd39_35_cbAt s (h1 % Sd39_35_CM s)) (Sd39_35_cbAt s (h1 % Sd39_35_CM s + 1))
def Sd39_35_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_35_cutHitH s (hk 0 ws) ws
theorem Sd39_35_cutHitH_sound {u ys} (h : Sd39_35_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_35 Sd39_35_goalM u ys := by
  unfold Sd39_35_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_35_checkCutByIdx u ys (Sd39_35_cvAt k) = true := hk1
  unfold Sd39_35_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_35_cutHit_sound {u ys} (h : Sd39_35_cutHit u ys = true) : ¬ RunD dom_d39_35 Sd39_35_goalM u ys := Sd39_35_cutHitH_sound h
def Sd39_35_symsG : List (List (Nat × Nat)) := []
theorem Sd39_35_symsG_ok : Sd39_35_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_35 == dom_d39_35) && (applyMoves ms Sd39_35_goalM == Sd39_35_goalM)) = true := by decide +kernel
def Sd39_35_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_35_xsG : List Nat := [(576469548396445696 * 18446744073709551616 + 576469548396445696), (578712552117108736 * 18446744073709551616 + 578712552117108736), (578721382569869312 * 18446744073709551616 + 0)]
def Sd39_35_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_35_symsG cz (hk 0 cz)
def Sd39_35_oriC (zs : List Nat) : List Nat := capply dom_d39_35 Sd39_35_goalM (csel (ckeys Sd39_35_xsG Sd39_35_goalM zs) Sd39_35_netG) zs
def Sd39_35_ori (zs : List Nat) : List Nat := Sd39_35_oriP (Sd39_35_oriC zs)
theorem Sd39_35_ori_ok {u ys} (h : RunD dom_d39_35 Sd39_35_goalM u ys) : RunD dom_d39_35 Sd39_35_goalM u (Sd39_35_ori ys) :=
  pickMin_runD 0 (Sd39_35_oriC ys) (capply_runD (csel (ckeys Sd39_35_xsG Sd39_35_goalM ys) Sd39_35_netG) ys h) Sd39_35_symsG (Sd39_35_oriC ys) (hk 0 (Sd39_35_oriC ys)) Sd39_35_symsG_ok (capply_runD (csel (ckeys Sd39_35_xsG Sd39_35_goalM ys) Sd39_35_netG) ys h)
def Sd39_35_Z (s : Nat) := bar dom_d39_35 Sd39_35_goalM Sd39_35_pairsG Sd39_35_r1sG Sd39_35_r2sG Sd39_35_mpG Sd39_35_SD Sd39_35_SS Sd39_35_NN Sd39_35_htAt Sd39_35_idxH Sd39_35_ori 0 Sd39_35_pool6G Sd39_35_cutHitH s
theorem Sd39_35_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_35_Z 0 i = true := by omega
theorem Sd39_35_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_35_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_35_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_35_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_35_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_35_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_35_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_35_Z 3) 1 0 = true)
theorem Sd39_35_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_35_NN s, Sd39_35_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_35_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_35_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_35_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_35_z3 i (Nat.zero_le i) hi
def Sd39_35_RootG (s : Nat) : Bool :=
  scr dom_d39_35 Sd39_35_goalM s Sd39_35_pool6G Sd39_35_xsM || Sd39_35_cutHit s (Sd39_35_ori Sd39_35_xsM) || found Sd39_35_SS Sd39_35_NN Sd39_35_idx s (Sd39_35_ori Sd39_35_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_35_rootChecked : span Sd39_35_RootG 2 2 = true := by decide +kernel
theorem Sd39_35_proper_failG : ∀ zs ∈ Sd39_35_xsM.sublists, zs ≠ Sd39_35_xsM → unorientedCov Sd39_35_pairsG zs = false := by decide +kernel
theorem Sd39_35_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_35 Sd39_35_goalM s Sd39_35_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_35_rootChecked s hmin (by omega)
  unfold Sd39_35_RootG at hr
  rw [scr_no Sd39_35_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_35_cutHit_sound hcut (Sd39_35_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_35_SD_eq (by decide +kernel) Sd39_35_ori_ok Sd39_35_cutHitH_sound Sd39_35_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_35_ori_ok h))
theorem Sd39_35_noCircuit : Lower dom_d39_35 roots_d39_35 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_35_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_35_proper_failG Sd39_35_noRunFull
theorem low_d39_35 : Lower dom_d39_35 roots_d39_35 goalT 4 := Sd39_35_noCircuit

def dom_d37_33 : Nat := (723401728212336640 * 18446744073709551616 + 723401728212336640)
set_option maxRecDepth 100000 in
def roots_d37_33 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_33 : Lower dom_d37_33 roots_d37_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382569869312 * 18446744073709551616 + 578721382569869312), 57, 59)] (by decide +kernel) (by decide +kernel) low_d39_35

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382569869312 * 18446744073709551616 + 578721382569869312), 27, 59)] (by decide +kernel) (by decide +kernel) low_d39_35

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_1_pairsG : List (Nat × Nat) := [(11, 75), (17, 81), (19, 83), (25, 89), (27, 59), (27, 91), (41, 105), (43, 59), (43, 107), (49, 113), (51, 59), (51, 115), (57, 59), (57, 121), (65, 81), (67, 75), (67, 83), (73, 75), (73, 89), (73, 105), (97, 105), (97, 113), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd5_1_r1sG : List Nat := [11, 17, 19, 25, 27, 27, 41, 43, 43, 49, 51, 51, 57, 57, 65, 67, 67, 73, 73, 73, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd5_1_r2sG : List Nat := [75, 81, 83, 89, 59, 91, 105, 59, 107, 113, 59, 115, 59, 121, 81, 75, 83, 75, 89, 105, 105, 113, 107, 115]
def Sd5_1_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd5_1_pool6G : List Nat := []
def Sd5_1_xsM : List Nat := roots_d5_1.map (· &&& dom_d5_1)
def Sd5_1_goalM : Nat := goalT &&& dom_d5_1
def Sd5_1_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd5_1_dictT : Nat → List Nat
  | 0 => [(576469548530665472 * 18446744073709551616 + 576460752437641216), (720586935495557120 * 18446744073709551616 + 720575940379279360), (723390690314813440 * 18446744073709551616 + 0), (578721382704613384 * 18446744073709551616 + 578721382704613384), (720586935663331840 * 18446744073709551616 + 576460752437641216), (723401728212336640 * 18446744073709551616 + 723401728212336640), (720586935663331840 * 18446744073709551616 + 720575940547051520), (723401728212336640 * 18446744073709551616 + 723390690146385920), (723399520767576072 * 18446744073709551616 + 578721382704613384), (578721382704613384 * 18446744073709551616 + 578712552251850752), (720586935663331840 * 18446744073709551616 + 720586935663331840), (723390690314813440 * 18446744073709551616 + 723390690314813440), (723401728380766730 * 18446744073709551616 + 0), (578712552251850752 * 18446744073709551616 + 578712552251850752), (723399520767576072 * 18446744073709551616 + 723390690314813440), (723401728380766730 * 18446744073709551616 + 723390690314813440), (723401728380766730 * 18446744073709551616 + 723390690146385920), (8830452762632 * 18446744073709551616 + 578721382704613384), (578721382704613384 * 18446744073709551616 + 0), (723401728380766730 * 18446744073709551616 + 578712552251850752), (10995116280320 * 18446744073709551616 + 720586935663331840), (134744072 * 18446744073709551616 + 578721382704613384), (578721382704613384 * 18446744073709551616 + 578712552117108736), 723390690314813440, (168430090 * 18446744073709551616 + 168430090), (11038065953290 * 18446744073709551616 + 11038065953290), (144689176128915978 * 18446744073709551616 + 144689176128915978), (11038065953290 * 18446744073709551616 + 0), (723401728380766730 * 18446744073709551616 + 11038065953290), (723401728380764160 * 18446744073709551616 + 723390690314813440), 723401728380766730, (11038065953290 * 18446744073709551616 + 723401728380766730), (723390690146385920 * 18446744073709551616 + 0), 578721382704613384, (8830452762632 * 18446744073709551616 + 8830452762632), (168430090 * 18446744073709551616 + 723401728380766730), 11038065953290, (723390690314813440 * 18446744073709551616 + 723401728380766730)]
  | _ => []
def Sd5_1_wireAt (i : Nat) : Nat := (Sd5_1_dictT (i / 64)).getD (i % 64) 0
def Sd5_1_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd5_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 2, 5], [3, 6, 2, 7], [3, 1, 6, 2], [6, 2, 8, 5], [9, 10, 2, 7], [0, 1, 11, 12]]
  | _ => []
def Sd5_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[3, 4, 11, 5, 12], [9, 10, 11, 7, 12], [13, 10, 14, 5, 12], [3, 6, 2, 5, 15], [3, 10, 11, 7, 12], [3, 10, 2, 7, 15], [10, 2, 8, 5, 15], [3, 10, 2, 5, 16], [3, 6, 2, 11, 5], [17, 10, 11, 5, 12], [3, 6, 11, 7, 12], [18, 10, 11, 5, 19], [20, 3, 11, 5, 12], [3, 6, 2, 5, 12], [3, 10, 2, 7, 12], [21, 10, 11, 5, 12], [22, 10, 11, 5, 12], [3, 6, 2, 5], [3, 1, 6, 11, 12]]
  | _ => []
def Sd5_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[23, 3, 10, 11, 5, 12], [24, 25, 3, 10, 12], [26, 3, 10, 11, 5, 12], [3, 10, 11, 5, 12, 16], [3, 6, 11, 5, 12], [27, 3, 10, 11, 5, 12], [3, 10, 11, 5, 12, 28], [3, 10, 11, 5, 29, 12], [30, 25, 3, 10, 5], [3, 10, 11, 7, 12], [31, 3, 10, 11, 5, 12], [3, 10, 11, 7, 5, 12], [13, 18, 10, 11, 5, 12], [3, 10, 32, 11, 5, 12], [3, 10, 2, 5, 15], [13, 3, 10, 2, 5, 12], [33, 3, 10, 11, 5, 12], [34, 3, 10, 11, 5, 12], [3, 6, 11, 5, 12, 15], [35, 3, 10, 11, 5, 12], [10, 2, 11, 8, 5, 12], [3, 10, 2, 5, 12, 15], [3, 10, 11, 7, 12, 15], [3, 10, 2, 11, 5, 15], [30, 24, 3, 10, 11], [36, 3, 10, 11, 5, 12], [3, 10, 11, 37, 5, 12]]
  | _ => []
def Sd5_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[3, 10, 11, 5, 12, 15], [30, 3, 10, 11, 5], [30, 3, 10, 11, 5, 12], [24, 3, 10, 11, 12], [13, 3, 10, 11, 5, 12], [18, 3, 10, 11, 5, 12], [25, 3, 10, 5, 12], [3, 10, 2, 11, 5, 12], [25, 3, 10, 11, 5, 12]]
  | _ => []
def Sd5_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[3, 10, 11, 5, 12]]
  | _ => []
def Sd5_1_stT : Nat → Nat → List (List Nat)
  | 2 => Sd5_1_stT_L2
  | 3 => Sd5_1_stT_L3
  | 4 => Sd5_1_stT_L4
  | 5 => Sd5_1_stT_L5
  | 6 => Sd5_1_stT_L6
  | 7 => Sd5_1_stT_L7
  | _ => fun _ => []
def Sd5_1_SS (s j : Nat) : List Nat := ((Sd5_1_stT s (j / 64)).getD (j % 64) []).map Sd5_1_wireAt
def Sd5_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w))
theorem Sd5_1_SD_eq (s j : Nat) :
    Sd5_1_SD s j = (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w)) := rfl
def Sd5_1_htAt (s i : Nat) : Nat := hk 0 (Sd5_1_SS s i)
def Sd5_1_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd5_1_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 5, 6, 6, 6]
  | _ => []
def Sd5_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 6, 6, 6, 7, 8, 8, 8, 9, 11, 11, 11, 12, 12, 13, 13, 14, 15, 17, 17, 17, 17, 18, 18, 18, 18]
  | _ => []
def Sd5_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 1, 2, 3, 4, 4, 4, 5, 5, 5, 5, 6, 9, 9, 11, 12, 14, 14, 15, 17, 18, 19, 19, 19, 20, 21, 22, 22, 23, 25, 25, 26, 26, 27, 27, 27, 27]
  | _ => []
def Sd5_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 1, 4, 4, 5, 5, 7, 8, 8, 8]
  | _ => []
def Sd5_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT : Nat → Nat → List Nat
  | 2 => Sd5_1_btT_L2
  | 3 => Sd5_1_btT_L3
  | 4 => Sd5_1_btT_L4
  | 5 => Sd5_1_btT_L5
  | 6 => Sd5_1_btT_L6
  | 7 => Sd5_1_btT_L7
  | _ => fun _ => []
def Sd5_1_btAt (s b : Nat) : Nat := (Sd5_1_btT s (b / 64)).getD (b % 64) 0
def Sd5_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_1_htAt s) (Sd5_1_NN s) h1 4 (Sd5_1_btAt s (h1 % Sd5_1_BM s))
def Sd5_1_idx (s : Nat) (zs : List Nat) : Nat := Sd5_1_idxH s (hk 0 zs)
def Sd5_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(827081216, 0), (1, 0), (2, 0), (1078739456, 0), (1108103680, 0), (0, 0), (524545, 0), (3, 0), (822891008, 0), (57600, 0), (41216, 0), (24832, 0), (819456, 0), (803072, 0), (786688, 0), (262400, 0), (295168, 0), (807168, 0)]
  | _ => []
def Sd5_1_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd5_1_cpT_L3 : Nat → List Nat
  | 0 => [102148001038336]
  | _ => []
def Sd5_1_cpT_L4 : Nat → List Nat
  | 0 => [19165113876486, 20354669543431, 29397401206792, 2534952927233, 5035197595651, 5593540591616, 27466255040513, 2821621350401, 3839027380226, 16689474830338, 18493494263808, 12198515703812, 14565893799941, 24992649248773, 26182714654725, 23372370870276]
  | _ => []
def Sd5_1_cpT_L5 : Nat → List Nat
  | 0 => [1590621503490, 3815242006533, 6024627224592, 5640251899917, 6838474506242, 666393575436, 7282489753609, 5475818405897, 8889566691338, 9788714450949, 2317917814786, 1235202670601, 4396369969159, 4562580537346, 6514076418065, 9971233193986, 1493838200845, 1958141689866, 3570509348869, 5891797483533, 973999702027, 7858925273099, 7892328513541, 2407385333774, 3525361729538, 7911792508939, 9440411975682, 903642349581, 1864505425931, 4039489224709, 8354426650631, 8604356837378, 9798457753614, 2287944204301, 10018903621649, 327363985415, 4083800145922, 5306783039490, 8510117904386, 53549269001, 1660085665802, 5326478508037, 5357224591375, 8205350797314, 2695619280911, 5632424607749, 275749470218, 2266633994246, 8033351499781, 629444247563, 1759479332866, 6368091373570, 8299015110665, 4976258187271, 6074388774919]
  | _ => []
def Sd5_1_cpT_L6 : Nat → List Nat
  | 0 => [97572618247, 5459381714949, 33499389689861, 13131813945349, 28116730445829, 1554216189954, 11630365442049, 32595324567554, 6951225655301, 12154349289477, 32254409113605, 834120712197, 6853495947265, 24344745541637, 31228387131397]
  | _ => []
def Sd5_1_cpT : Nat → Nat → List Nat
  | 3 => Sd5_1_cpT_L3
  | 4 => Sd5_1_cpT_L4
  | 5 => Sd5_1_cpT_L5
  | 6 => Sd5_1_cpT_L6
  | _ => fun _ => []
def Sd5_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 7, 7, 11, 11, 12, 15, 15, 16]
  | _ => []
def Sd5_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 3, 5, 5, 7, 10, 11, 16, 20, 23, 25, 25, 27, 28, 28, 33, 35, 36, 36, 37, 39, 41, 44, 46, 49, 53, 55]
  | _ => []
def Sd5_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 8, 8, 11, 13, 14, 15]
  | _ => []
def Sd5_1_cbT : Nat → Nat → List Nat
  | 3 => Sd5_1_cbT_L3
  | 4 => Sd5_1_cbT_L4
  | 5 => Sd5_1_cbT_L5
  | 6 => Sd5_1_cbT_L6
  | _ => fun _ => []
def Sd5_1_cbAt (s b : Nat) : Nat := (Sd5_1_cbT s (b / 64)).getD (b % 64) 0
def Sd5_1_cpAt (s i : Nat) : Nat := (Sd5_1_cpT s (i / 64)).getD (i % 64) 0
def Sd5_1_cvAt (k : Nat) : Nat :=
  let e := (Sd5_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_9 roots_d13_9 6 s ws hint
  | 1 => checkCutEntry dom_d37_33 roots_d37_33 5 s ws hint
  | 2 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 3 => checkCutEntry dom_d39_35 roots_d39_35 4 s ws hint
  | _ => false
def Sd5_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_1_cpAt s) (fun k => Sd5_1_checkCutByIdx s ws (Sd5_1_cvAt k)) (h1 / Sd5_1_CM s) 12
    (Sd5_1_cbAt s (h1 % Sd5_1_CM s)) (Sd5_1_cbAt s (h1 % Sd5_1_CM s + 1))
def Sd5_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_1_cutHitH s (hk 0 ws) ws
theorem Sd5_1_cutHitH_sound {u ys} (h : Sd5_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := by
  unfold Sd5_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_1_checkCutByIdx u ys (Sd5_1_cvAt k) = true := hk1
  unfold Sd5_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_35 _ hc
  · contradiction
theorem Sd5_1_cutHit_sound {u ys} (h : Sd5_1_cutHit u ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := Sd5_1_cutHitH_sound h
def Sd5_1_symsG : List (List (Nat × Nat)) := []
theorem Sd5_1_symsG_ok : Sd5_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_1 == dom_d5_1) && (applyMoves ms Sd5_1_goalM == Sd5_1_goalM)) = true := by decide +kernel
def Sd5_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd5_1_xsG : List Nat := [(578721382704613384 * 18446744073709551616 + 578721382704613384), (723401728212336640 * 18446744073709551616 + 723401728212336640)]
def Sd5_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_1_symsG cz (hk 0 cz)
def Sd5_1_oriC (zs : List Nat) : List Nat := capply dom_d5_1 Sd5_1_goalM (csel (ckeys Sd5_1_xsG Sd5_1_goalM zs) Sd5_1_netG) zs
def Sd5_1_ori (zs : List Nat) : List Nat := Sd5_1_oriP (Sd5_1_oriC zs)
theorem Sd5_1_ori_ok {u ys} (h : RunD dom_d5_1 Sd5_1_goalM u ys) : RunD dom_d5_1 Sd5_1_goalM u (Sd5_1_ori ys) :=
  pickMin_runD 0 (Sd5_1_oriC ys) (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h) Sd5_1_symsG (Sd5_1_oriC ys) (hk 0 (Sd5_1_oriC ys)) Sd5_1_symsG_ok (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h)
def Sd5_1_Z (s : Nat) := bar dom_d5_1 Sd5_1_goalM Sd5_1_pairsG Sd5_1_r1sG Sd5_1_r2sG Sd5_1_mpG Sd5_1_SD Sd5_1_SS Sd5_1_NN Sd5_1_htAt Sd5_1_idxH Sd5_1_ori 0 Sd5_1_pool6G Sd5_1_cutHitH s
theorem Sd5_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 0 i = true := by omega
theorem Sd5_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z2 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 2) 1 0 = true)
theorem Sd5_1_z3_0 : span (Sd5_1_Z 3) 4 0 = true := by decide +kernel
theorem Sd5_1_z3_1 : span (Sd5_1_Z 3) 2 4 = true := by decide +kernel
theorem Sd5_1_z3 : ∀ i, 0 ≤ i → i < 6 → Sd5_1_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_1_z3_0 i (by omega) (by omega) else span_ok Sd5_1_z3_1 i (by omega) (by omega))
theorem Sd5_1_z4_0 : span (Sd5_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd5_1_z4_1 : span (Sd5_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd5_1_z4_2 : span (Sd5_1_Z 4) 4 8 = true := by decide +kernel
theorem Sd5_1_z4_3 : span (Sd5_1_Z 4) 4 12 = true := by decide +kernel
theorem Sd5_1_z4_4 : span (Sd5_1_Z 4) 3 16 = true := by decide +kernel
theorem Sd5_1_z4 : ∀ i, 0 ≤ i → i < 19 → Sd5_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd5_1_z4_0 i (by omega) (by omega) else span_ok Sd5_1_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd5_1_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd5_1_z4_3 i (by omega) (by omega) else span_ok Sd5_1_z4_4 i (by omega) (by omega))))
theorem Sd5_1_z5_0 : span (Sd5_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_1_z5_1 : span (Sd5_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_1_z5_2 : span (Sd5_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd5_1_z5_3 : span (Sd5_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd5_1_z5_4 : span (Sd5_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd5_1_z5_5 : span (Sd5_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd5_1_z5_6 : span (Sd5_1_Z 5) 3 24 = true := by decide +kernel
theorem Sd5_1_z5 : ∀ i, 0 ≤ i → i < 27 → Sd5_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd5_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd5_1_z5_1 i (by omega) (by omega) else span_ok Sd5_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd5_1_z5_3 i (by omega) (by omega) else span_ok Sd5_1_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd5_1_z5_5 i (by omega) (by omega) else span_ok Sd5_1_z5_6 i (by omega) (by omega))))
theorem Sd5_1_z6_0 : span (Sd5_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_1_z6_1 : span (Sd5_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd5_1_z6_2 : span (Sd5_1_Z 6) 1 8 = true := by decide +kernel
theorem Sd5_1_z6 : ∀ i, 0 ≤ i → i < 9 → Sd5_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_1_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd5_1_z6_1 i (by omega) (by omega) else span_ok Sd5_1_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z7 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 7) 1 0 = true)
theorem Sd5_1_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd5_1_NN s, Sd5_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z7 i (Nat.zero_le i) hi
def Sd5_1_RootG (s : Nat) : Bool :=
  scr dom_d5_1 Sd5_1_goalM s Sd5_1_pool6G Sd5_1_xsM || Sd5_1_cutHit s (Sd5_1_ori Sd5_1_xsM) || found Sd5_1_SS Sd5_1_NN Sd5_1_idx s (Sd5_1_ori Sd5_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_rootChecked : span Sd5_1_RootG 4 4 = true := by decide +kernel
theorem Sd5_1_proper_failG : ∀ zs ∈ Sd5_1_xsM.sublists, zs ≠ Sd5_1_xsM → unorientedCov Sd5_1_pairsG zs = false := by decide +kernel
theorem Sd5_1_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_1 Sd5_1_goalM s Sd5_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_1_rootChecked s hmin (by omega)
  unfold Sd5_1_RootG at hr
  rw [scr_no Sd5_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_1_cutHit_sound hcut (Sd5_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_1_SD_eq (by decide +kernel) Sd5_1_ori_ok Sd5_1_cutHitH_sound Sd5_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_1_ori_ok h))
theorem Sd5_1_noCircuit : Lower dom_d5_1 roots_d5_1 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd5_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_1_proper_failG Sd5_1_noRunFull
theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 8 := Sd5_1_noCircuit

def dom_d51_33 : Nat := (37529424232448 * 18446744073709551616 + 37529424232448)
set_option maxRecDepth 100000 in
def roots_d51_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def Sd51_33_pairsG : List (Nat × Nat) := [(37, 45), (37, 101), (41, 45), (41, 105), (97, 101), (97, 105)]
set_option maxRecDepth 100000 in
def Sd51_33_r1sG : List Nat := [37, 37, 41, 41, 97, 97]
set_option maxRecDepth 100000 in
def Sd51_33_r2sG : List Nat := [45, 101, 45, 105, 101, 105]
def Sd51_33_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd51_33_pool6G : List Nat := []
def Sd51_33_xsM : List Nat := roots_d51_33.map (· &&& dom_d51_33)
def Sd51_33_goalM : Nat := goalT &&& dom_d51_33
def Sd51_33_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd51_33_dictT : Nat → List Nat
  | 0 => [(35321811042304 * 18446744073709551616 + 35321811042304), (37383395344384 * 18446744073709551616 + 37383395344384), (37529424232448 * 18446744073709551616 + 0)]
  | _ => []
def Sd51_33_wireAt (i : Nat) : Nat := (Sd51_33_dictT (i / 64)).getD (i % 64) 0
def Sd51_33_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd51_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd51_33_stT : Nat → Nat → List (List Nat)
  | 2 => Sd51_33_stT_L2
  | 3 => Sd51_33_stT_L3
  | _ => fun _ => []
def Sd51_33_SS (s j : Nat) : List Nat := ((Sd51_33_stT s (j / 64)).getD (j % 64) []).map Sd51_33_wireAt
def Sd51_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd51_33_SS s j).map (fun w => (w, projBit Sd51_33_r1sG w, projBit Sd51_33_r2sG w))
theorem Sd51_33_SD_eq (s j : Nat) :
    Sd51_33_SD s j = (Sd51_33_SS s j).map (fun w => (w, projBit Sd51_33_r1sG w, projBit Sd51_33_r2sG w)) := rfl
def Sd51_33_htAt (s i : Nat) : Nat := hk 0 (Sd51_33_SS s i)
def Sd51_33_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd51_33_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd51_33_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd51_33_btT : Nat → Nat → List Nat
  | 2 => Sd51_33_btT_L2
  | 3 => Sd51_33_btT_L3
  | _ => fun _ => []
def Sd51_33_btAt (s b : Nat) : Nat := (Sd51_33_btT s (b / 64)).getD (b % 64) 0
def Sd51_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd51_33_htAt s) (Sd51_33_NN s) h1 4 (Sd51_33_btAt s (h1 % Sd51_33_BM s))
def Sd51_33_idx (s : Nat) (zs : List Nat) : Nat := Sd51_33_idxH s (hk 0 zs)
def Sd51_33_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd51_33_CM : Nat → Nat
  | _ => 1
def Sd51_33_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd51_33_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd51_33_cbAt (s b : Nat) : Nat := (Sd51_33_cbT s (b / 64)).getD (b % 64) 0
def Sd51_33_cpAt (s i : Nat) : Nat := (Sd51_33_cpT s (i / 64)).getD (i % 64) 0
def Sd51_33_cvAt (k : Nat) : Nat :=
  let e := (Sd51_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd51_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd51_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd51_33_cpAt s) (fun k => Sd51_33_checkCutByIdx s ws (Sd51_33_cvAt k)) (h1 / Sd51_33_CM s) 12
    (Sd51_33_cbAt s (h1 % Sd51_33_CM s)) (Sd51_33_cbAt s (h1 % Sd51_33_CM s + 1))
def Sd51_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd51_33_cutHitH s (hk 0 ws) ws
theorem Sd51_33_cutHitH_sound {u ys} (h : Sd51_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d51_33 Sd51_33_goalM u ys := by
  unfold Sd51_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd51_33_checkCutByIdx u ys (Sd51_33_cvAt k) = true := hk1
  unfold Sd51_33_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd51_33_cutHit_sound {u ys} (h : Sd51_33_cutHit u ys = true) : ¬ RunD dom_d51_33 Sd51_33_goalM u ys := Sd51_33_cutHitH_sound h
def Sd51_33_symsG : List (List (Nat × Nat)) := []
theorem Sd51_33_symsG_ok : Sd51_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d51_33 == dom_d51_33) && (applyMoves ms Sd51_33_goalM == Sd51_33_goalM)) = true := by decide +kernel
def Sd51_33_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, 18374966859414961920, 56), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd51_33_xsG : List Nat := [(35321811042304 * 18446744073709551616 + 35321811042304), (37383395344384 * 18446744073709551616 + 37383395344384), (37529424232448 * 18446744073709551616 + 0)]
def Sd51_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd51_33_symsG cz (hk 0 cz)
def Sd51_33_oriC (zs : List Nat) : List Nat := capply dom_d51_33 Sd51_33_goalM (csel (ckeys Sd51_33_xsG Sd51_33_goalM zs) Sd51_33_netG) zs
def Sd51_33_ori (zs : List Nat) : List Nat := Sd51_33_oriP (Sd51_33_oriC zs)
theorem Sd51_33_ori_ok {u ys} (h : RunD dom_d51_33 Sd51_33_goalM u ys) : RunD dom_d51_33 Sd51_33_goalM u (Sd51_33_ori ys) :=
  pickMin_runD 0 (Sd51_33_oriC ys) (capply_runD (csel (ckeys Sd51_33_xsG Sd51_33_goalM ys) Sd51_33_netG) ys h) Sd51_33_symsG (Sd51_33_oriC ys) (hk 0 (Sd51_33_oriC ys)) Sd51_33_symsG_ok (capply_runD (csel (ckeys Sd51_33_xsG Sd51_33_goalM ys) Sd51_33_netG) ys h)
def Sd51_33_Z (s : Nat) := bar dom_d51_33 Sd51_33_goalM Sd51_33_pairsG Sd51_33_r1sG Sd51_33_r2sG Sd51_33_mpG Sd51_33_SD Sd51_33_SS Sd51_33_NN Sd51_33_htAt Sd51_33_idxH Sd51_33_ori 0 Sd51_33_pool6G Sd51_33_cutHitH s
theorem Sd51_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd51_33_Z 0 i = true := by omega
theorem Sd51_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd51_33_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd51_33_z2 : ∀ i, 0 ≤ i → i < 1 → Sd51_33_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd51_33_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd51_33_z3 : ∀ i, 0 ≤ i → i < 1 → Sd51_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd51_33_Z 3) 1 0 = true)
theorem Sd51_33_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd51_33_NN s, Sd51_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd51_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd51_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd51_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd51_33_z3 i (Nat.zero_le i) hi
def Sd51_33_RootG (s : Nat) : Bool :=
  scr dom_d51_33 Sd51_33_goalM s Sd51_33_pool6G Sd51_33_xsM || Sd51_33_cutHit s (Sd51_33_ori Sd51_33_xsM) || found Sd51_33_SS Sd51_33_NN Sd51_33_idx s (Sd51_33_ori Sd51_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd51_33_rootChecked : span Sd51_33_RootG 2 2 = true := by decide +kernel
theorem Sd51_33_proper_failG : ∀ zs ∈ Sd51_33_xsM.sublists, zs ≠ Sd51_33_xsM → unorientedCov Sd51_33_pairsG zs = false := by decide +kernel
theorem Sd51_33_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d51_33 Sd51_33_goalM s Sd51_33_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd51_33_rootChecked s hmin (by omega)
  unfold Sd51_33_RootG at hr
  rw [scr_no Sd51_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd51_33_cutHit_sound hcut (Sd51_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd51_33_SD_eq (by decide +kernel) Sd51_33_ori_ok Sd51_33_cutHitH_sound Sd51_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd51_33_ori_ok h))
theorem Sd51_33_noCircuit : Lower dom_d51_33 roots_d51_33 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd51_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd51_33_proper_failG Sd51_33_noRunFull
theorem low_d51_33 : Lower dom_d51_33 roots_d51_33 goalT 4 := Sd51_33_noCircuit

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((37529424232448 * 18446744073709551616 + 37529424232448), 13, 45)] (by decide +kernel) (by decide +kernel) low_d51_33

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_9_pairsG : List (Nat × Nat) := [(13, 45), (25, 89), (29, 61), (29, 93), (41, 45), (41, 105), (57, 61), (57, 121), (73, 89), (73, 105), (77, 93), (77, 109)]
set_option maxRecDepth 100000 in
def Sd11_9_r1sG : List Nat := [13, 25, 29, 29, 41, 41, 57, 57, 73, 73, 77, 77]
set_option maxRecDepth 100000 in
def Sd11_9_r2sG : List Nat := [45, 89, 61, 93, 45, 105, 61, 121, 89, 105, 93, 109]
def Sd11_9_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_9_pool6G : List Nat := []
def Sd11_9_xsM : List Nat := roots_d11_9.map (· &&& dom_d11_9)
def Sd11_9_goalM : Nat := goalT &&& dom_d11_9
def Sd11_9_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd11_9_dictT : Nat → List Nat
  | 0 => [(2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2449958197859975168 * 18446744073709551616 + 2449958197859975168), (2449995580684894208 * 18446744073709551616 + 2449995580684894208), (2449995581255328256 * 18446744073709551616 + 0)]
  | _ => []
def Sd11_9_wireAt (i : Nat) : Nat := (Sd11_9_dictT (i / 64)).getD (i % 64) 0
def Sd11_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_9_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_9_stT_L3
  | _ => fun _ => []
def Sd11_9_SS (s j : Nat) : List Nat := ((Sd11_9_stT s (j / 64)).getD (j % 64) []).map Sd11_9_wireAt
def Sd11_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_9_SS s j).map (fun w => (w, projBit Sd11_9_r1sG w, projBit Sd11_9_r2sG w))
theorem Sd11_9_SD_eq (s j : Nat) :
    Sd11_9_SD s j = (Sd11_9_SS s j).map (fun w => (w, projBit Sd11_9_r1sG w, projBit Sd11_9_r2sG w)) := rfl
def Sd11_9_htAt (s i : Nat) : Nat := hk 0 (Sd11_9_SS s i)
def Sd11_9_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd11_9_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_9_btT : Nat → Nat → List Nat
  | 3 => Sd11_9_btT_L3
  | _ => fun _ => []
def Sd11_9_btAt (s b : Nat) : Nat := (Sd11_9_btT s (b / 64)).getD (b % 64) 0
def Sd11_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_9_htAt s) (Sd11_9_NN s) h1 4 (Sd11_9_btAt s (h1 % Sd11_9_BM s))
def Sd11_9_idx (s : Nat) (zs : List Nat) : Nat := Sd11_9_idxH s (hk 0 zs)
def Sd11_9_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd11_9_CM : Nat → Nat
  | _ => 1
def Sd11_9_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_9_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_9_cbAt (s b : Nat) : Nat := (Sd11_9_cbT s (b / 64)).getD (b % 64) 0
def Sd11_9_cpAt (s i : Nat) : Nat := (Sd11_9_cpT s (i / 64)).getD (i % 64) 0
def Sd11_9_cvAt (k : Nat) : Nat :=
  let e := (Sd11_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd11_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_9_cpAt s) (fun k => Sd11_9_checkCutByIdx s ws (Sd11_9_cvAt k)) (h1 / Sd11_9_CM s) 12
    (Sd11_9_cbAt s (h1 % Sd11_9_CM s)) (Sd11_9_cbAt s (h1 % Sd11_9_CM s + 1))
def Sd11_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_9_cutHitH s (hk 0 ws) ws
theorem Sd11_9_cutHitH_sound {u ys} (h : Sd11_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_9 Sd11_9_goalM u ys := by
  unfold Sd11_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_9_checkCutByIdx u ys (Sd11_9_cvAt k) = true := hk1
  unfold Sd11_9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd11_9_cutHit_sound {u ys} (h : Sd11_9_cutHit u ys = true) : ¬ RunD dom_d11_9 Sd11_9_goalM u ys := Sd11_9_cutHitH_sound h
def Sd11_9_symsG : List (List (Nat × Nat)) := [[((264913582878960 * 18446744073709551616 + 264913582878960), 12), (18446744069414584320, 32)]]
theorem Sd11_9_symsG_ok : Sd11_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_9 == dom_d11_9) && (applyMoves ms Sd11_9_goalM == Sd11_9_goalM)) = true := by decide +kernel
def Sd11_9_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd11_9_xsG : List Nat := []
def Sd11_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_9_symsG cz (hk 0 cz)
def Sd11_9_oriC (zs : List Nat) : List Nat := capply dom_d11_9 Sd11_9_goalM (csel (ckeys Sd11_9_xsG Sd11_9_goalM zs) Sd11_9_netG) zs
def Sd11_9_ori (zs : List Nat) : List Nat := Sd11_9_oriP (Sd11_9_oriC zs)
theorem Sd11_9_ori_ok {u ys} (h : RunD dom_d11_9 Sd11_9_goalM u ys) : RunD dom_d11_9 Sd11_9_goalM u (Sd11_9_ori ys) :=
  pickMin_runD 0 (Sd11_9_oriC ys) (capply_runD (csel (ckeys Sd11_9_xsG Sd11_9_goalM ys) Sd11_9_netG) ys h) Sd11_9_symsG (Sd11_9_oriC ys) (hk 0 (Sd11_9_oriC ys)) Sd11_9_symsG_ok (capply_runD (csel (ckeys Sd11_9_xsG Sd11_9_goalM ys) Sd11_9_netG) ys h)
def Sd11_9_Z (s : Nat) := bar dom_d11_9 Sd11_9_goalM Sd11_9_pairsG Sd11_9_r1sG Sd11_9_r2sG Sd11_9_mpG Sd11_9_SD Sd11_9_SS Sd11_9_NN Sd11_9_htAt Sd11_9_idxH Sd11_9_ori 0 Sd11_9_pool6G Sd11_9_cutHitH s
theorem Sd11_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 0 i = true := by omega
theorem Sd11_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 1 i = true := by omega
theorem Sd11_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_9_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_9_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_9_Z 3) 1 0 = true)
theorem Sd11_9_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd11_9_NN s, Sd11_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_9_z3 i (Nat.zero_le i) hi
def Sd11_9_RootG (s : Nat) : Bool :=
  scr dom_d11_9 Sd11_9_goalM s Sd11_9_pool6G Sd11_9_xsM || Sd11_9_cutHit s (Sd11_9_ori Sd11_9_xsM) || found Sd11_9_SS Sd11_9_NN Sd11_9_idx s (Sd11_9_ori Sd11_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_9_rootChecked : span Sd11_9_RootG 1 3 = true := by decide +kernel
theorem Sd11_9_proper_failG : ∀ zs ∈ Sd11_9_xsM.sublists, zs ≠ Sd11_9_xsM → unorientedCov Sd11_9_pairsG zs = false := by decide +kernel
theorem Sd11_9_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d11_9 Sd11_9_goalM s Sd11_9_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_9_rootChecked s hmin (by omega)
  unfold Sd11_9_RootG at hr
  rw [scr_no Sd11_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_9_cutHit_sound hcut (Sd11_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_9_SD_eq (by decide +kernel) Sd11_9_ori_ok Sd11_9_cutHitH_sound Sd11_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_9_ori_ok h))
theorem Sd11_9_noCircuit : Lower dom_d11_9 roots_d11_9 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd11_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_9_proper_failG Sd11_9_noRunFull
theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 4 := Sd11_9_noCircuit

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459528346497712128 * 18446744073709551616 + 2459528346497712128), 97, 113)] (by decide +kernel) (by decide +kernel) low_d51_33

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_5 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d7_5 : Lower dom_d11_9 roots_d11_9 (applyMoves isoMv_d7_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d11_9
theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 4 :=
  lower_iso isoMv_d7_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_5

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_1_pairsG : List (Nat × Nat) := [(13, 45), (17, 81), (21, 85), (25, 89), (29, 61), (29, 93), (37, 45), (37, 101), (41, 45), (41, 105), (49, 113), (53, 61), (53, 117), (57, 61), (57, 121), (65, 81), (69, 85), (69, 101), (73, 89), (73, 105), (77, 93), (77, 109), (97, 101), (97, 105), (97, 113)]
set_option maxRecDepth 100000 in
def Sd3_1_r1sG : List Nat := [13, 17, 21, 25, 29, 29, 37, 37, 41, 41, 49, 53, 53, 57, 57, 65, 69, 69, 73, 73, 77, 77, 97, 97, 97]
set_option maxRecDepth 100000 in
def Sd3_1_r2sG : List Nat := [45, 81, 85, 89, 61, 93, 45, 101, 45, 105, 113, 61, 117, 61, 121, 81, 85, 101, 89, 105, 93, 109, 101, 105, 113]
def Sd3_1_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_1_pool6G : List Nat := []
def Sd3_1_xsM : List Nat := roots_d3_1.map (· &&& dom_d3_1)
def Sd3_1_goalM : Nat := goalT &&& dom_d3_1
def Sd3_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_1_dictT : Nat → List Nat
  | 0 => [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (2459528347070365696 * 18446744073709551616 + 2459565876494606882), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494606882 * 18446744073709551616 + 0), 2459565876494606882, (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2314885530818453536 * 18446744073709551616 + 0), (144680345676153346 * 18446744073709551616 + 144680345676153346)]
  | _ => []
def Sd3_1_wireAt (i : Nat) : Nat := (Sd3_1_dictT (i / 64)).getD (i % 64) 0
def Sd3_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 6, 3], [7, 0, 1, 6, 3, 4], [8, 0, 1, 6, 3, 4], [9, 1, 6, 3, 4], [5, 0, 1, 6, 3, 4]]
  | _ => []
def Sd3_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 3, 4]]
  | _ => []
def Sd3_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_1_stT_L4
  | 5 => Sd3_1_stT_L5
  | 6 => Sd3_1_stT_L6
  | _ => fun _ => []
def Sd3_1_SS (s j : Nat) : List Nat := ((Sd3_1_stT s (j / 64)).getD (j % 64) []).map Sd3_1_wireAt
def Sd3_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w))
theorem Sd3_1_SD_eq (s j : Nat) :
    Sd3_1_SD s j = (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w)) := rfl
def Sd3_1_htAt (s i : Nat) : Nat := hk 0 (Sd3_1_SS s i)
def Sd3_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 3, 3, 4]
  | _ => []
def Sd3_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT : Nat → Nat → List Nat
  | 4 => Sd3_1_btT_L4
  | 5 => Sd3_1_btT_L5
  | 6 => Sd3_1_btT_L6
  | _ => fun _ => []
def Sd3_1_btAt (s b : Nat) : Nat := (Sd3_1_btT s (b / 64)).getD (b % 64) 0
def Sd3_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_1_htAt s) (Sd3_1_NN s) h1 4 (Sd3_1_btAt s (h1 % Sd3_1_BM s))
def Sd3_1_idx (s : Nat) (zs : List Nat) : Nat := Sd3_1_idxH s (hk 0 zs)
def Sd3_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (3, 0), (0, 0), (2, 0)]
  | _ => []
def Sd3_1_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_1_cpT_L4 : Nat → List Nat
  | 0 => [76234346856449, 13808973185024, 63893920874497, 80503961747458]
  | _ => []
def Sd3_1_cpT_L5 : Nat → List Nat
  | 0 => [19060552957954, 21955625943042, 2112090472450, 20433352327170, 13816432361475, 9114724139010, 21720371625986, 18461378478082, 23093170995202, 9493597585411, 15711848431616, 10530382544896, 18081780072448, 25302011740163, 3905218871299, 4333718929411, 742867533826, 758281076736, 20867439788034, 10346396909571]
  | _ => []
def Sd3_1_cpT : Nat → Nat → List Nat
  | 4 => Sd3_1_cpT_L4
  | 5 => Sd3_1_cpT_L5
  | _ => fun _ => []
def Sd3_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd3_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 7, 9, 11, 14, 16, 19, 20]
  | _ => []
def Sd3_1_cbT : Nat → Nat → List Nat
  | 4 => Sd3_1_cbT_L4
  | 5 => Sd3_1_cbT_L5
  | _ => fun _ => []
def Sd3_1_cbAt (s b : Nat) : Nat := (Sd3_1_cbT s (b / 64)).getD (b % 64) 0
def Sd3_1_cpAt (s i : Nat) : Nat := (Sd3_1_cpT s (i / 64)).getD (i % 64) 0
def Sd3_1_cvAt (k : Nat) : Nat :=
  let e := (Sd3_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_1 roots_d19_1 5 s ws hint
  | 1 => checkCutEntry dom_d11_9 roots_d11_9 4 s ws hint
  | 2 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 3 => checkCutEntry dom_d7_5 roots_d7_5 4 s ws hint
  | _ => false
def Sd3_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_1_cpAt s) (fun k => Sd3_1_checkCutByIdx s ws (Sd3_1_cvAt k)) (h1 / Sd3_1_CM s) 12
    (Sd3_1_cbAt s (h1 % Sd3_1_CM s)) (Sd3_1_cbAt s (h1 % Sd3_1_CM s + 1))
def Sd3_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_1_cutHitH s (hk 0 ws) ws
theorem Sd3_1_cutHitH_sound {u ys} (h : Sd3_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := by
  unfold Sd3_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_1_checkCutByIdx u ys (Sd3_1_cvAt k) = true := hk1
  unfold Sd3_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · contradiction
theorem Sd3_1_cutHit_sound {u ys} (h : Sd3_1_cutHit u ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := Sd3_1_cutHitH_sound h
def Sd3_1_symsG : List (List (Nat × Nat)) := []
theorem Sd3_1_symsG_ok : Sd3_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_1 == dom_d3_1) && (applyMoves ms Sd3_1_goalM == Sd3_1_goalM)) = true := by decide +kernel
def Sd3_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd3_1_xsG : List Nat := [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256)]
def Sd3_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_1_symsG cz (hk 0 cz)
def Sd3_1_oriC (zs : List Nat) : List Nat := capply dom_d3_1 Sd3_1_goalM (csel (ckeys Sd3_1_xsG Sd3_1_goalM zs) Sd3_1_netG) zs
def Sd3_1_ori (zs : List Nat) : List Nat := Sd3_1_oriP (Sd3_1_oriC zs)
theorem Sd3_1_ori_ok {u ys} (h : RunD dom_d3_1 Sd3_1_goalM u ys) : RunD dom_d3_1 Sd3_1_goalM u (Sd3_1_ori ys) :=
  pickMin_runD 0 (Sd3_1_oriC ys) (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h) Sd3_1_symsG (Sd3_1_oriC ys) (hk 0 (Sd3_1_oriC ys)) Sd3_1_symsG_ok (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h)
def Sd3_1_Z (s : Nat) := bar dom_d3_1 Sd3_1_goalM Sd3_1_pairsG Sd3_1_r1sG Sd3_1_r2sG Sd3_1_mpG Sd3_1_SD Sd3_1_SS Sd3_1_NN Sd3_1_htAt Sd3_1_idxH Sd3_1_ori 0 Sd3_1_pool6G Sd3_1_cutHitH s
theorem Sd3_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 0 i = true := by omega
theorem Sd3_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 1 i = true := by omega
theorem Sd3_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 2 i = true := by omega
theorem Sd3_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 4) 1 0 = true)
theorem Sd3_1_z5_0 : span (Sd3_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_1_z5_1 : span (Sd3_1_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_1_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_1_z5_0 i (by omega) (by omega) else span_ok Sd3_1_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 6) 1 0 = true)
theorem Sd3_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_1_NN s, Sd3_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z6 i (Nat.zero_le i) hi
def Sd3_1_RootG (s : Nat) : Bool :=
  scr dom_d3_1 Sd3_1_goalM s Sd3_1_pool6G Sd3_1_xsM || Sd3_1_cutHit s (Sd3_1_ori Sd3_1_xsM) || found Sd3_1_SS Sd3_1_NN Sd3_1_idx s (Sd3_1_ori Sd3_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_rootChecked : span Sd3_1_RootG 3 4 = true := by decide +kernel
theorem Sd3_1_proper_failG : ∀ zs ∈ Sd3_1_xsM.sublists, zs ≠ Sd3_1_xsM → unorientedCov Sd3_1_pairsG zs = false := by decide +kernel
theorem Sd3_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_1 Sd3_1_goalM s Sd3_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_1_rootChecked s hmin (by omega)
  unfold Sd3_1_RootG at hr
  rw [scr_no Sd3_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_1_cutHit_sound hcut (Sd3_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_1_SD_eq (by decide +kernel) Sd3_1_ori_ok Sd3_1_cutHitH_sound Sd3_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_1_ori_ok h))
theorem Sd3_1_noCircuit : Lower dom_d3_1 roots_d3_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_1_proper_failG Sd3_1_noRunFull
theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 7 := Sd3_1_noCircuit

def dom_d23_7 : Nat := (141287244202112 * 18446744073709551616 + 141287244202112)
set_option maxRecDepth 100000 in
def roots_d23_7 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_7 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d23_7 : Lower dom_d39_35 roots_d39_35 (applyMoves isoMv_d23_7 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_35
theorem low_d23_7 : Lower dom_d23_7 roots_d23_7 goalT 4 :=
  lower_iso isoMv_d23_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_7

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 71, 87)] (by decide +kernel) (by decide +kernel) low_d23_7

def dom_d19_3 : Nat := (150117696964744 * 18446744073709551616 + 150117696964744)
set_option maxRecDepth 100000 in
def roots_d19_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_3 : Lower dom_d19_3 roots_d19_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((141287244202112 * 18446744073709551616 + 141287244202112), 43, 47)] (by decide +kernel) (by decide +kernel) low_d23_7

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_35 : Lower dom_d35_35 roots_d35_35 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542121117908992 * 18446744073709551616 + 9259542121117908992), 43, 47)] (by decide +kernel) (by decide +kernel) low_d39_35

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(11, 75), (15, 47), (15, 79), (19, 83), (23, 87), (27, 59), (27, 91), (31, 63), (31, 95), (39, 47), (39, 103), (43, 47), (43, 59), (43, 107), (51, 59), (51, 115), (55, 63), (55, 119), (67, 75), (67, 83), (71, 79), (71, 87), (71, 103), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [11, 15, 15, 19, 23, 27, 27, 31, 31, 39, 39, 43, 43, 43, 51, 51, 55, 55, 67, 67, 71, 71, 71, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [75, 47, 79, 83, 87, 59, 91, 63, 95, 47, 103, 47, 59, 107, 59, 115, 63, 119, 75, 83, 79, 87, 103, 103, 107, 115]
def Sd3_3_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [(9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838262921862875136 * 18446744073709551616 + 9838113388281462784), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9838263505978427528 * 18446744073709551616 + 0), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (9838263503687778304 * 18446744073709551616 + 9799982322739576832), (9799982325021313024 * 18446744073709551616 + 0), (9838263505978427528 * 18446744073709551616 + 9799982325021313024), 9838263505978427528, (38281180957114504 * 18446744073709551616 + 38281180957114504)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 5, 6, 4], [0, 7, 5, 3, 8]]
  | _ => []
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 5, 3, 4], [10, 0, 5, 3, 4], [9, 0, 1, 5, 3], [0, 1, 5, 3, 4, 8], [10, 0, 1, 5, 3, 4], [0, 7, 1, 5, 3, 4]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 3, 4]]
  | _ => []
def Sd3_3_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_3_stT_L4
  | 5 => Sd3_3_stT_L5
  | 6 => Sd3_3_stT_L6
  | _ => fun _ => []
def Sd3_3_SS (s j : Nat) : List Nat := ((Sd3_3_stT s (j / 64)).getD (j % 64) []).map Sd3_3_wireAt
def Sd3_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w))
theorem Sd3_3_SD_eq (s j : Nat) :
    Sd3_3_SD s j = (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w)) := rfl
def Sd3_3_htAt (s i : Nat) : Nat := hk 0 (Sd3_3_SS s i)
def Sd3_3_BM : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd3_3_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1]
  | _ => []
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3, 3, 4, 5, 5, 5]
  | _ => []
def Sd3_3_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT : Nat → Nat → List Nat
  | 4 => Sd3_3_btT_L4
  | 5 => Sd3_3_btT_L5
  | 6 => Sd3_3_btT_L6
  | _ => fun _ => []
def Sd3_3_btAt (s b : Nat) : Nat := (Sd3_3_btT s (b / 64)).getD (b % 64) 0
def Sd3_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_3_htAt s) (Sd3_3_NN s) h1 4 (Sd3_3_btAt s (h1 % Sd3_3_BM s))
def Sd3_3_idx (s : Nat) (zs : List Nat) : Nat := Sd3_3_idxH s (hk 0 zs)
def Sd3_3_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0), (3, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 4 => 3
  | 5 => 14
  | _ => 1
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [30456943869953, 75379221725186, 91279575678979, 16003229351936, 80907980111873]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [3096282595329, 7055614738434, 3207026180097, 4964428283907, 6364465201153, 10688093028353, 16071630258178, 17529450921987, 6900813660161, 6982643941377, 9938668421123, 10058252681217, 4817819598850, 6526487953409, 7438488895490, 3185098424321, 13607909654531, 1534885036034, 8436592803842, 3755873599490, 106054549505, 9856030998530, 13373691658243, 4037836013571, 9208104747009, 10644207435777, 16517622530048]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | _ => fun _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 5]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 8, 12, 15, 17, 18, 18, 19, 20, 23, 27, 27]
  | _ => []
def Sd3_3_cbT : Nat → Nat → List Nat
  | 4 => Sd3_3_cbT_L4
  | 5 => Sd3_3_cbT_L5
  | _ => fun _ => []
def Sd3_3_cbAt (s b : Nat) : Nat := (Sd3_3_cbT s (b / 64)).getD (b % 64) 0
def Sd3_3_cpAt (s i : Nat) : Nat := (Sd3_3_cpT s (i / 64)).getD (i % 64) 0
def Sd3_3_cvAt (k : Nat) : Nat :=
  let e := (Sd3_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 1 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 2 => checkCutEntry dom_d19_3 roots_d19_3 5 s ws hint
  | 3 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | _ => false
def Sd3_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_3_cpAt s) (fun k => Sd3_3_checkCutByIdx s ws (Sd3_3_cvAt k)) (h1 / Sd3_3_CM s) 12
    (Sd3_3_cbAt s (h1 % Sd3_3_CM s)) (Sd3_3_cbAt s (h1 % Sd3_3_CM s + 1))
def Sd3_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_3_cutHitH s (hk 0 ws) ws
theorem Sd3_3_cutHitH_sound {u ys} (h : Sd3_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := by
  unfold Sd3_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_3_checkCutByIdx u ys (Sd3_3_cvAt k) = true := hk1
  unfold Sd3_3_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := []
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := []
def Sd3_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_3_symsG cz (hk 0 cz)
def Sd3_3_oriC (zs : List Nat) : List Nat := capply dom_d3_3 Sd3_3_goalM (csel (ckeys Sd3_3_xsG Sd3_3_goalM zs) Sd3_3_netG) zs
def Sd3_3_ori (zs : List Nat) : List Nat := Sd3_3_oriP (Sd3_3_oriC zs)
theorem Sd3_3_ori_ok {u ys} (h : RunD dom_d3_3 Sd3_3_goalM u ys) : RunD dom_d3_3 Sd3_3_goalM u (Sd3_3_ori ys) :=
  pickMin_runD 0 (Sd3_3_oriC ys) (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h) Sd3_3_symsG (Sd3_3_oriC ys) (hk 0 (Sd3_3_oriC ys)) Sd3_3_symsG_ok (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h)
def Sd3_3_Z (s : Nat) := bar dom_d3_3 Sd3_3_goalM Sd3_3_pairsG Sd3_3_r1sG Sd3_3_r2sG Sd3_3_mpG Sd3_3_SD Sd3_3_SS Sd3_3_NN Sd3_3_htAt Sd3_3_idxH Sd3_3_ori 0 Sd3_3_pool6G Sd3_3_cutHitH s
theorem Sd3_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 0 i = true := by omega
theorem Sd3_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 1 i = true := by omega
theorem Sd3_3_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 2 i = true := by omega
theorem Sd3_3_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z4 : ∀ i, 0 ≤ i → i < 3 → Sd3_3_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 4) 3 0 = true)
theorem Sd3_3_z5_0 : span (Sd3_3_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_3_z5_1 : span (Sd3_3_Z 5) 2 4 = true := by decide +kernel
theorem Sd3_3_z5 : ∀ i, 0 ≤ i → i < 6 → Sd3_3_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_3_z5_0 i (by omega) (by omega) else span_ok Sd3_3_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 6) 1 0 = true)
theorem Sd3_3_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_3_NN s, Sd3_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z6 i (Nat.zero_le i) hi
def Sd3_3_RootG (s : Nat) : Bool :=
  scr dom_d3_3 Sd3_3_goalM s Sd3_3_pool6G Sd3_3_xsM || Sd3_3_cutHit s (Sd3_3_ori Sd3_3_xsM) || found Sd3_3_SS Sd3_3_NN Sd3_3_idx s (Sd3_3_ori Sd3_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_rootChecked : span Sd3_3_RootG 3 4 = true := by decide +kernel
theorem Sd3_3_proper_failG : ∀ zs ∈ Sd3_3_xsM.sublists, zs ≠ Sd3_3_xsM → unorientedCov Sd3_3_pairsG zs = false := by decide +kernel
theorem Sd3_3_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_3 Sd3_3_goalM s Sd3_3_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_3_rootChecked s hmin (by omega)
  unfold Sd3_3_RootG at hr
  rw [scr_no Sd3_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_3_cutHit_sound hcut (Sd3_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_3_SD_eq (by decide +kernel) Sd3_3_ori_ok Sd3_3_cutHitH_sound Sd3_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_3_ori_ok h))
theorem Sd3_3_noCircuit : Lower dom_d3_3 roots_d3_3 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_3_proper_failG Sd3_3_noRunFull
theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 7 := Sd3_3_noCircuit

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11529390970613309440 * 18446744073709551616 + 11529390970613309440), 41, 45)] (by decide +kernel) (by decide +kernel) low_d13_9

def dom_d21_5 : Nat := (176609055252640 * 18446744073709551616 + 176609055252640)
set_option maxRecDepth 100000 in
def roots_d21_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_5 : Lower dom_d21_5 roots_d21_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((141287244202112 * 18446744073709551616 + 141287244202112), 77, 79)] (by decide +kernel) (by decide +kernel) low_d23_7

def dom_d81_65 : Nat := (187647121205930 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d81_65 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d81_65 : Lower dom_d11_9 roots_d11_9 (applyMoves isoMv_d81_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d11_9
theorem low_d81_65 : Lower dom_d81_65 roots_d81_65 goalT 4 :=
  lower_iso isoMv_d81_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d81_65

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_1_pairsG : List (Nat × Nat) := [(11, 75), (13, 45), (15, 47), (15, 79), (37, 45), (37, 101), (39, 47), (39, 103), (41, 45), (41, 105), (43, 47), (43, 107), (67, 75), (69, 101), (71, 79), (71, 103), (73, 75), (73, 105), (77, 79), (77, 109), (97, 101), (97, 105), (99, 103), (99, 107)]
set_option maxRecDepth 100000 in
def Sd17_1_r1sG : List Nat := [11, 13, 15, 15, 37, 37, 39, 39, 41, 41, 43, 43, 67, 69, 71, 71, 73, 73, 77, 77, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd17_1_r2sG : List Nat := [75, 45, 47, 79, 45, 101, 47, 103, 45, 105, 47, 107, 75, 101, 79, 103, 75, 105, 79, 109, 101, 105, 103, 107]
def Sd17_1_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd17_1_pool6G : List Nat := []
def Sd17_1_xsM : List Nat := roots_d17_1.map (· &&& dom_d17_1)
def Sd17_1_goalM : Nat := goalT &&& dom_d17_1
def Sd17_1_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd17_1_dictT : Nat → List Nat
  | 0 => [187647121205930, (150117696964744 * 18446744073709551616 + 150117696964744), (176609055252640 * 18446744073709551616 + 176609055252640), (186916976765440 * 18446744073709551616 + 186916976765440), (187647121162240 * 18446744073709551616 + 187647121162240), (186916976765440 * 18446744073709551616 + 0), (187647121205930 * 18446744073709551616 + 0)]
  | _ => []
def Sd17_1_wireAt (i : Nat) : Nat := (Sd17_1_dictT (i / 64)).getD (i % 64) 0
def Sd17_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [1, 2, 5, 3, 4, 6]]
  | _ => []
def Sd17_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 6]]
  | _ => []
def Sd17_1_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_1_stT_L5
  | 6 => Sd17_1_stT_L6
  | _ => fun _ => []
def Sd17_1_SS (s j : Nat) : List Nat := ((Sd17_1_stT s (j / 64)).getD (j % 64) []).map Sd17_1_wireAt
def Sd17_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w))
theorem Sd17_1_SD_eq (s j : Nat) :
    Sd17_1_SD s j = (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w)) := rfl
def Sd17_1_htAt (s i : Nat) : Nat := hk 0 (Sd17_1_SS s i)
def Sd17_1_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd17_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd17_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_1_btT : Nat → Nat → List Nat
  | 5 => Sd17_1_btT_L5
  | 6 => Sd17_1_btT_L6
  | _ => fun _ => []
def Sd17_1_btAt (s b : Nat) : Nat := (Sd17_1_btT s (b / 64)).getD (b % 64) 0
def Sd17_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_1_htAt s) (Sd17_1_NN s) h1 4 (Sd17_1_btAt s (h1 % Sd17_1_BM s))
def Sd17_1_idx (s : Nat) (zs : List Nat) : Nat := Sd17_1_idxH s (hk 0 zs)
def Sd17_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (4, 0), (3, 0), (1, 0)]
  | _ => []
def Sd17_1_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd17_1_cpT_L4 : Nat → List Nat
  | 0 => [19321149128704, 47280181346305, 49500406677506, 21414354092032]
  | _ => []
def Sd17_1_cpT_L5 : Nat → List Nat
  | 0 => [14090538450947, 21649647337474, 3170649047040, 4196907286529, 17929933488131, 21115969863681, 2188494176256, 20258454372352, 7228299149315, 15929359466499, 4458726686720, 20492389384193, 20875409948672, 4123797159936, 15497558556672, 16220444557312, 20373094596609, 3438892351488, 20254730289155, 21405093396481, 13632267943937, 14515403685892, 2456737480704, 12775933476866]
  | _ => []
def Sd17_1_cpT : Nat → Nat → List Nat
  | 4 => Sd17_1_cpT_L4
  | 5 => Sd17_1_cpT_L5
  | _ => fun _ => []
def Sd17_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd17_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 6, 7, 7, 8, 10, 13, 17, 20, 22, 24, 24]
  | _ => []
def Sd17_1_cbT : Nat → Nat → List Nat
  | 4 => Sd17_1_cbT_L4
  | 5 => Sd17_1_cbT_L5
  | _ => fun _ => []
def Sd17_1_cbAt (s b : Nat) : Nat := (Sd17_1_cbT s (b / 64)).getD (b % 64) 0
def Sd17_1_cpAt (s i : Nat) : Nat := (Sd17_1_cpT s (i / 64)).getD (i % 64) 0
def Sd17_1_cvAt (k : Nat) : Nat :=
  let e := (Sd17_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_1 roots_d19_1 5 s ws hint
  | 1 => checkCutEntry dom_d19_3 roots_d19_3 5 s ws hint
  | 2 => checkCutEntry dom_d21_5 roots_d21_5 5 s ws hint
  | 3 => checkCutEntry dom_d51_33 roots_d51_33 4 s ws hint
  | 4 => checkCutEntry dom_d81_65 roots_d81_65 4 s ws hint
  | _ => false
def Sd17_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_1_cpAt s) (fun k => Sd17_1_checkCutByIdx s ws (Sd17_1_cvAt k)) (h1 / Sd17_1_CM s) 12
    (Sd17_1_cbAt s (h1 % Sd17_1_CM s)) (Sd17_1_cbAt s (h1 % Sd17_1_CM s + 1))
def Sd17_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_1_cutHitH s (hk 0 ws) ws
theorem Sd17_1_cutHitH_sound {u ys} (h : Sd17_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := by
  unfold Sd17_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_1_checkCutByIdx u ys (Sd17_1_cvAt k) = true := hk1
  unfold Sd17_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_65 _ hc
  · contradiction
theorem Sd17_1_cutHit_sound {u ys} (h : Sd17_1_cutHit u ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := Sd17_1_cutHitH_sound h
def Sd17_1_symsG : List (List (Nat × Nat)) := []
theorem Sd17_1_symsG_ok : Sd17_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_1 == dom_d17_1) && (applyMoves ms Sd17_1_goalM == Sd17_1_goalM)) = true := by decide +kernel
def Sd17_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18374966859414961920, 56)]
set_option maxRecDepth 100000 in
def Sd17_1_xsG : List Nat := [(186916976765440 * 18446744073709551616 + 186916976765440), (187647121205930 * 18446744073709551616 + 0)]
def Sd17_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_1_symsG cz (hk 0 cz)
def Sd17_1_oriC (zs : List Nat) : List Nat := capply dom_d17_1 Sd17_1_goalM (csel (ckeys Sd17_1_xsG Sd17_1_goalM zs) Sd17_1_netG) zs
def Sd17_1_ori (zs : List Nat) : List Nat := Sd17_1_oriP (Sd17_1_oriC zs)
theorem Sd17_1_ori_ok {u ys} (h : RunD dom_d17_1 Sd17_1_goalM u ys) : RunD dom_d17_1 Sd17_1_goalM u (Sd17_1_ori ys) :=
  pickMin_runD 0 (Sd17_1_oriC ys) (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h) Sd17_1_symsG (Sd17_1_oriC ys) (hk 0 (Sd17_1_oriC ys)) Sd17_1_symsG_ok (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h)
def Sd17_1_Z (s : Nat) := bar dom_d17_1 Sd17_1_goalM Sd17_1_pairsG Sd17_1_r1sG Sd17_1_r2sG Sd17_1_mpG Sd17_1_SD Sd17_1_SS Sd17_1_NN Sd17_1_htAt Sd17_1_idxH Sd17_1_ori 0 Sd17_1_pool6G Sd17_1_cutHitH s
theorem Sd17_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 0 i = true := by omega
theorem Sd17_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 1 i = true := by omega
theorem Sd17_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 2 i = true := by omega
theorem Sd17_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 3 i = true := by omega
theorem Sd17_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z5 : ∀ i, 0 ≤ i → i < 2 → Sd17_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 6) 1 0 = true)
theorem Sd17_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_1_NN s, Sd17_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z6 i (Nat.zero_le i) hi
def Sd17_1_RootG (s : Nat) : Bool :=
  scr dom_d17_1 Sd17_1_goalM s Sd17_1_pool6G Sd17_1_xsM || Sd17_1_cutHit s (Sd17_1_ori Sd17_1_xsM) || found Sd17_1_SS Sd17_1_NN Sd17_1_idx s (Sd17_1_ori Sd17_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_rootChecked : span Sd17_1_RootG 3 4 = true := by decide +kernel
theorem Sd17_1_proper_failG : ∀ zs ∈ Sd17_1_xsM.sublists, zs ≠ Sd17_1_xsM → unorientedCov Sd17_1_pairsG zs = false := by decide +kernel
theorem Sd17_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_1 Sd17_1_goalM s Sd17_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_1_rootChecked s hmin (by omega)
  unfold Sd17_1_RootG at hr
  rw [scr_no Sd17_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_1_cutHit_sound hcut (Sd17_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_1_SD_eq (by decide +kernel) Sd17_1_ori_ok Sd17_1_cutHitH_sound Sd17_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_1_ori_ok h))
theorem Sd17_1_noCircuit : Lower dom_d17_1 roots_d17_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_1_proper_failG Sd17_1_noRunFull
theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 7 := Sd17_1_noCircuit

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_33_pairsG : List (Nat × Nat) := [(37, 45), (37, 101), (39, 47), (39, 103), (41, 45), (41, 105), (43, 47), (43, 59), (43, 107), (49, 113), (51, 59), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 59), (57, 61), (57, 121), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd33_33_r1sG : List Nat := [37, 37, 39, 39, 41, 41, 43, 43, 43, 49, 51, 51, 53, 53, 55, 55, 57, 57, 57, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd33_33_r2sG : List Nat := [45, 101, 47, 103, 45, 105, 47, 59, 107, 113, 59, 115, 61, 117, 63, 119, 59, 61, 121, 101, 105, 113, 103, 107, 115]
def Sd33_33_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd33_33_pool6G : List Nat := []
def Sd33_33_xsM : List Nat := roots_d33_33.map (· &&& dom_d33_33)
def Sd33_33_goalM : Nat := goalT &&& dom_d33_33
def Sd33_33_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd33_33_dictT : Nat → List Nat
  | 0 => [(9838263503687778304 * 18446744073709551616 + 9838263503687778304), (12295014586892943360 * 18446744073709551616 + 11574427651397386240), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 12249977903424471040), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297829379609722880 * 18446744073709551616 + 0), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (12249977903424471040 * 18446744073709551616 + 0), (12297828649465282560 * 18446744073709551616 + 12297641732488560640), (47851476185251840 * 18446744073709551616 + 47851476185251840), 12297829379609722880]
  | _ => []
def Sd33_33_wireAt (i : Nat) : Nat := (Sd33_33_dictT (i / 64)).getD (i % 64) 0
def Sd33_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd33_33_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 2, 5], [0, 6, 7, 2, 3], [0, 6, 4, 8, 5]]
  | _ => []
def Sd33_33_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 6, 4, 2, 5, 3], [0, 6, 7, 4, 2, 5], [9, 0, 6, 4, 2, 5], [9, 0, 6, 2, 5], [10, 0, 6, 4, 2, 5], [10, 0, 6, 4, 2]]
  | _ => []
def Sd33_33_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 6, 4, 2, 5]]
  | _ => []
def Sd33_33_stT : Nat → Nat → List (List Nat)
  | 3 => Sd33_33_stT_L3
  | 4 => Sd33_33_stT_L4
  | 5 => Sd33_33_stT_L5
  | 6 => Sd33_33_stT_L6
  | _ => fun _ => []
def Sd33_33_SS (s j : Nat) : List Nat := ((Sd33_33_stT s (j / 64)).getD (j % 64) []).map Sd33_33_wireAt
def Sd33_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w))
theorem Sd33_33_SD_eq (s j : Nat) :
    Sd33_33_SD s j = (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w)) := rfl
def Sd33_33_htAt (s i : Nat) : Nat := hk 0 (Sd33_33_SS s i)
def Sd33_33_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd33_33_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd33_33_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd33_33_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 4, 4, 5, 5, 5, 5]
  | _ => []
def Sd33_33_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_33_btT : Nat → Nat → List Nat
  | 3 => Sd33_33_btT_L3
  | 4 => Sd33_33_btT_L4
  | 5 => Sd33_33_btT_L5
  | 6 => Sd33_33_btT_L6
  | _ => fun _ => []
def Sd33_33_btAt (s b : Nat) : Nat := (Sd33_33_btT s (b / 64)).getD (b % 64) 0
def Sd33_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_33_htAt s) (Sd33_33_NN s) h1 4 (Sd33_33_btAt s (h1 % Sd33_33_BM s))
def Sd33_33_idx (s : Nat) (zs : List Nat) : Nat := Sd33_33_idxH s (hk 0 zs)
def Sd33_33_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd33_33_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd33_33_cpT_L4 : Nat → List Nat
  | 0 => [1842743279616, 40615442186241, 57020028223489, 48155120173058, 18818681733120, 49703407124483, 54298185564160]
  | _ => []
def Sd33_33_cpT_L5 : Nat → List Nat
  | 0 => [1446800457731, 5604363993091, 11706222968834, 2780590178306, 7690328342528, 12739307372547, 15369909501955, 9027707994113, 17437458169859, 2797048168448, 5032205418496, 7264625098752, 862660067328, 6376012185600, 6647405084674, 11411587923970, 12235702075394, 6593567850499, 11129972064258, 11794172477442, 12459056562176, 16892962078722, 10695973666816, 5187466625026, 8828734078976, 16957885579265, 2944663552000, 15023497478144, 4704670384128, 6984929705984]
  | _ => []
def Sd33_33_cpT : Nat → Nat → List Nat
  | 4 => Sd33_33_cpT_L4
  | 5 => Sd33_33_cpT_L5
  | _ => fun _ => []
def Sd33_33_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 7]
  | _ => []
def Sd33_33_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 7, 9, 12, 17, 18, 18, 18, 19, 22, 23, 23, 26, 28, 29, 30]
  | _ => []
def Sd33_33_cbT : Nat → Nat → List Nat
  | 4 => Sd33_33_cbT_L4
  | 5 => Sd33_33_cbT_L5
  | _ => fun _ => []
def Sd33_33_cbAt (s b : Nat) : Nat := (Sd33_33_cbT s (b / 64)).getD (b % 64) 0
def Sd33_33_cpAt (s i : Nat) : Nat := (Sd33_33_cpT s (i / 64)).getD (i % 64) 0
def Sd33_33_cvAt (k : Nat) : Nat :=
  let e := (Sd33_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 1 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | 2 => checkCutEntry dom_d37_33 roots_d37_33 5 s ws hint
  | 3 => checkCutEntry dom_d51_33 roots_d51_33 4 s ws hint
  | _ => false
def Sd33_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_33_cpAt s) (fun k => Sd33_33_checkCutByIdx s ws (Sd33_33_cvAt k)) (h1 / Sd33_33_CM s) 12
    (Sd33_33_cbAt s (h1 % Sd33_33_CM s)) (Sd33_33_cbAt s (h1 % Sd33_33_CM s + 1))
def Sd33_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_33_cutHitH s (hk 0 ws) ws
theorem Sd33_33_cutHitH_sound {u ys} (h : Sd33_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := by
  unfold Sd33_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_33_checkCutByIdx u ys (Sd33_33_cvAt k) = true := hk1
  unfold Sd33_33_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_33 _ hc
  · contradiction
theorem Sd33_33_cutHit_sound {u ys} (h : Sd33_33_cutHit u ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := Sd33_33_cutHitH_sound h
def Sd33_33_symsG : List (List (Nat × Nat)) := []
theorem Sd33_33_symsG_ok : Sd33_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_33 == dom_d33_33) && (applyMoves ms Sd33_33_goalM == Sd33_33_goalM)) = true := by decide +kernel
def Sd33_33_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd33_33_xsG : List Nat := []
def Sd33_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_33_symsG cz (hk 0 cz)
def Sd33_33_oriC (zs : List Nat) : List Nat := capply dom_d33_33 Sd33_33_goalM (csel (ckeys Sd33_33_xsG Sd33_33_goalM zs) Sd33_33_netG) zs
def Sd33_33_ori (zs : List Nat) : List Nat := Sd33_33_oriP (Sd33_33_oriC zs)
theorem Sd33_33_ori_ok {u ys} (h : RunD dom_d33_33 Sd33_33_goalM u ys) : RunD dom_d33_33 Sd33_33_goalM u (Sd33_33_ori ys) :=
  pickMin_runD 0 (Sd33_33_oriC ys) (capply_runD (csel (ckeys Sd33_33_xsG Sd33_33_goalM ys) Sd33_33_netG) ys h) Sd33_33_symsG (Sd33_33_oriC ys) (hk 0 (Sd33_33_oriC ys)) Sd33_33_symsG_ok (capply_runD (csel (ckeys Sd33_33_xsG Sd33_33_goalM ys) Sd33_33_netG) ys h)
def Sd33_33_Z (s : Nat) := bar dom_d33_33 Sd33_33_goalM Sd33_33_pairsG Sd33_33_r1sG Sd33_33_r2sG Sd33_33_mpG Sd33_33_SD Sd33_33_SS Sd33_33_NN Sd33_33_htAt Sd33_33_idxH Sd33_33_ori 0 Sd33_33_pool6G Sd33_33_cutHitH s
theorem Sd33_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 0 i = true := by omega
theorem Sd33_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 1 i = true := by omega
theorem Sd33_33_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z3 : ∀ i, 0 ≤ i → i < 1 → Sd33_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z4 : ∀ i, 0 ≤ i → i < 3 → Sd33_33_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 4) 3 0 = true)
theorem Sd33_33_z5_0 : span (Sd33_33_Z 5) 4 0 = true := by decide +kernel
theorem Sd33_33_z5_1 : span (Sd33_33_Z 5) 2 4 = true := by decide +kernel
theorem Sd33_33_z5 : ∀ i, 0 ≤ i → i < 6 → Sd33_33_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd33_33_z5_0 i (by omega) (by omega) else span_ok Sd33_33_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_33_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 6) 1 0 = true)
theorem Sd33_33_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_33_NN s, Sd33_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z6 i (Nat.zero_le i) hi
def Sd33_33_RootG (s : Nat) : Bool :=
  scr dom_d33_33 Sd33_33_goalM s Sd33_33_pool6G Sd33_33_xsM || Sd33_33_cutHit s (Sd33_33_ori Sd33_33_xsM) || found Sd33_33_SS Sd33_33_NN Sd33_33_idx s (Sd33_33_ori Sd33_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_rootChecked : span Sd33_33_RootG 3 4 = true := by decide +kernel
theorem Sd33_33_proper_failG : ∀ zs ∈ Sd33_33_xsM.sublists, zs ≠ Sd33_33_xsM → unorientedCov Sd33_33_pairsG zs = false := by decide +kernel
theorem Sd33_33_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_33 Sd33_33_goalM s Sd33_33_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_33_rootChecked s hmin (by omega)
  unfold Sd33_33_RootG at hr
  rw [scr_no Sd33_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_33_cutHit_sound hcut (Sd33_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_33_SD_eq (by decide +kernel) Sd33_33_ori_ok Sd33_33_cutHitH_sound Sd33_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_33_ori_ok h))
theorem Sd33_33_noCircuit : Lower dom_d33_33 roots_d33_33 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_33_proper_failG Sd33_33_noRunFull
theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 7 := Sd33_33_noCircuit

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_65 : Lower dom_d65_65 roots_d65_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641735351828480 * 18446744073709551616 + 0), 65, 81)] (by decide +kernel) (by decide +kernel) low_d81_65

def dom_d51_35 : Nat := (150117696929792 * 18446744073709551616 + 150117696929792)
set_option maxRecDepth 100000 in
def roots_d51_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_35 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d51_35 : Lower dom_d39_35 roots_d39_35 (applyMoves isoMv_d51_35 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_35
theorem low_d51_35 : Lower dom_d51_35 roots_d51_35 goalT 4 :=
  lower_iso isoMv_d51_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_35

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(11, 75), (13, 45), (15, 47), (15, 79), (17, 81), (19, 83), (21, 85), (23, 87), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (37, 45), (37, 101), (39, 47), (39, 103), (41, 45), (41, 105), (43, 47), (43, 59), (43, 107), (49, 113), (51, 59), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 59), (57, 61), (57, 121), (65, 81), (67, 75), (67, 83), (69, 85), (69, 101), (71, 79), (71, 87), (71, 103), (73, 75), (73, 89), (73, 105), (77, 79), (77, 93), (77, 109), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [11, 13, 15, 15, 17, 19, 21, 23, 25, 27, 27, 29, 29, 31, 31, 37, 37, 39, 39, 41, 41, 43, 43, 43, 49, 51, 51, 53, 53, 55, 55, 57, 57, 57, 65, 67, 67, 69, 69, 71, 71, 71, 73, 73, 73, 77, 77, 77, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [75, 45, 47, 79, 81, 83, 85, 87, 89, 59, 91, 61, 93, 63, 95, 45, 101, 47, 103, 45, 105, 47, 59, 107, 113, 59, 115, 61, 117, 63, 119, 59, 61, 121, 81, 75, 83, 85, 101, 79, 87, 103, 75, 89, 105, 79, 93, 109, 101, 105, 113, 103, 107, 115]
def Sd1_1_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 4 => 3
  | 5 => 21
  | 6 => 81
  | 7 => 78
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9799982325021313024 * 18446744073709551616 + 9799982325021313024), (12295014589587824800 * 18446744073709551616 + 11574427654092267680), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 12249977903424471040), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (12249977906276641280 * 18446744073709551616 + 0), (12295014586892943360 * 18446744073709551616 + 11574427651397386240), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977905706207232 * 18446744073709551616 + 9799982325021313024), (12297829379609722880 * 18446744073709551616 + 0), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297829382473034410 * 18446744073709551616 + 0), (12297829381891459072 * 18446744073709551616 + 9799982325021313024), (12249977906276641280 * 18446744073709551616 + 12249790989299875840), (12297828652328550400 * 18446744073709551616 + 12297828652328550400), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297828652328550400 * 18446744073709551616 + 12297641735351828480), (12297829381900372104 * 18446744073709551616 + 9838263505978427528), (9799982325021313024 * 18446744073709551616 + 9800020438561106602), (12295014589755599520 * 18446744073709551616 + 11574427654092267680), (12297828652328550400 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12297641735351828480), (12288259086663321736 * 18446744073709551616 + 9838263505978427528), (12249977903424471040 * 18446744073709551616 + 0), (12297829339523317760 * 18446744073709551616 + 12297818344407040000), (12297829379609722880 * 18446744073709551616 + 12297641732488560640), 12297829382473034410, (2863311530 * 18446744073709551616 + 2863311530), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (12297642465496268970 * 18446744073709551616 + 12297829382473034410), (43690 * 18446744073709551616 + 187647121205930), (2863311530 * 18446744073709551616 + 12297829382473034410), (187647121205930 * 18446744073709551616 + 187647121205930), (12297828652328593920 * 18446744073709551616 + 12297641735351828480), (12249977903424471040 * 18446744073709551616 + 12249790986447749120), (12297642465496312490 * 18446744073709551616 + 12297642465496312490), (47851476196393130 * 18446744073709551616 + 47851476196393130), (9838262921862875136 * 18446744073709551616 + 9838113388281462784), (47851476196393130 * 18446744073709551616 + 48038393173158570), (2290649224 * 18446744073709551616 + 9838263505978427528), (47851479048563370 * 18446744073709551616 + 47851479048563370), (12249977903424471040 * 18446744073709551616 + 12297829382473034410), (9838263505978427528 * 18446744073709551616 + 9838113388281462784), (12297641735351828480 * 18446744073709551616 + 12297829382473034410), (2863311530 * 18446744073709551616 + 187649984473770), 12297829379609722880, (47851476185251840 * 18446744073709551616 + 12297829379609722880), (47851476196393130 * 18446744073709551616 + 12297829382473034410), (12297829382472990720 * 18446744073709551616 + 12297641735351828480), (730144484010 * 18446744073709551616 + 730144484010), (2852170240 * 18446744073709551616 + 12249977906276641280), (12249977906276597760 * 18446744073709551616 + 12249790989299875840), (730144440490 * 18446744073709551616 + 187647121205930), (9799982325021313024 * 18446744073709551616 + 9799832791439900672), (12297641735351872170 * 18446744073709551616 + 12297829382473034410), 187647121205930, (47851479048563370 * 18446744073709551616 + 0), (12297828649465282560 * 18446744073709551616 + 12297641732488560640), (47851479048563370 * 18446744073709551616 + 12297829382473034410), 12249977906276641280]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 7, 2, 4], [8, 9, 2, 10, 4]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[8, 11, 9, 2, 10, 12], [8, 11, 2, 10, 13, 12], [5, 8, 14, 15, 3, 12], [5, 8, 16, 17, 3, 12], [8, 16, 2, 10, 18, 4], [5, 16, 1, 17, 3, 12], [19, 8, 16, 2, 3, 12], [0, 8, 11, 2, 10, 4], [5, 6, 20, 2, 3, 4], [8, 16, 17, 3, 18, 12], [5, 16, 1, 2, 3, 4], [5, 8, 16, 21, 3, 22], [8, 16, 23, 17, 3, 12], [0, 11, 1, 2, 3, 12], [0, 8, 11, 17, 3, 12], [5, 16, 20, 17, 3, 12], [8, 11, 2, 13, 12], [0, 8, 24, 2, 3, 4], [5, 16, 7, 25, 3, 12], [5, 11, 6, 7, 2, 12], [5, 8, 16, 15, 26, 12]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[27, 28, 29, 8, 16, 2], [8, 24, 16, 23, 2, 3, 12], [5, 11, 6, 20, 2, 3, 12], [5, 8, 11, 6, 2, 3, 4], [5, 8, 16, 2, 30, 3, 12], [31, 5, 8, 16, 2, 3, 12], [8, 11, 16, 2, 10, 18, 12], [5, 16, 7, 2, 3, 12], [28, 5, 16, 20, 2, 12], [32, 8, 16, 2, 3, 18, 12], [27, 33, 29, 8, 16, 3], [5, 8, 16, 15, 3, 12, 22], [5, 8, 11, 16, 17, 3, 12], [0, 8, 24, 11, 2, 3, 12], [5, 11, 16, 1, 2, 3, 12], [5, 8, 11, 2, 34, 3, 12], [5, 8, 16, 2, 21, 3, 12], [27, 5, 16, 20, 2, 3, 12], [0, 8, 11, 2, 10, 12], [5, 8, 35, 16, 2, 3, 12], [5, 8, 16, 2, 36, 3, 12], [5, 16, 20, 2, 10, 3, 12], [5, 8, 24, 16, 17, 3, 12], [5, 8, 16, 2, 17, 3, 12], [28, 37, 29, 8, 2, 12], [38, 8, 16, 2, 34, 3, 12], [39, 5, 8, 16, 2, 3, 12], [5, 24, 16, 1, 2, 3, 12], [8, 24, 16, 2, 3, 18, 12], [5, 8, 6, 2, 3, 4], [33, 37, 29, 8, 3, 12], [32, 0, 8, 16, 2, 3, 12], [40, 32, 8, 16, 2, 3, 12], [27, 0, 8, 11, 2, 3, 12], [27, 28, 0, 8, 16, 2], [5, 8, 16, 17, 3, 12], [5, 8, 11, 16, 2, 26, 12], [8, 16, 2, 3, 13, 12], [27, 28, 37, 5, 8, 2], [5, 6, 16, 7, 2, 3, 12], [41, 0, 8, 11, 2, 3, 12], [27, 33, 0, 8, 16, 3], [5, 8, 42, 16, 2, 3, 12], [43, 8, 14, 16, 2, 3, 12], [0, 8, 16, 2, 44, 3, 12], [45, 5, 8, 16, 2, 3, 12], [27, 33, 37, 5, 8, 3], [46, 0, 8, 16, 2, 3, 12], [5, 8, 11, 16, 2, 10, 4], [5, 8, 16, 17, 10, 3, 12], [47, 5, 8, 16, 2, 3, 12], [48, 5, 16, 20, 2, 3, 12], [5, 8, 11, 16, 2, 49, 12], [8, 16, 2, 10, 3, 13, 12], [27, 28, 33, 5, 8, 16], [50, 5, 8, 16, 2, 3, 12], [5, 16, 1, 2, 10, 3, 12], [51, 5, 8, 16, 2, 3, 12], [27, 5, 16, 20, 2, 3], [5, 8, 52, 16, 2, 3, 12], [53, 5, 8, 16, 2, 3, 12], [5, 16, 20, 2, 34, 3, 12], [5, 8, 11, 6, 2, 10, 12], [54, 8, 14, 16, 2, 3, 12]]
  | 1 => [[5, 8, 16, 2, 55, 3, 12], [56, 0, 8, 16, 2, 3, 12], [57, 5, 8, 16, 2, 3, 12], [41, 0, 8, 2, 3, 12], [5, 8, 16, 2, 58, 3, 12], [5, 8, 11, 14, 2, 3, 12], [5, 8, 6, 16, 17, 3, 12], [0, 8, 11, 2, 3, 12, 4], [5, 8, 24, 16, 2, 3, 4], [8, 9, 16, 2, 10, 3, 12], [59, 5, 8, 16, 2, 3, 12], [27, 37, 29, 8, 2, 3], [5, 24, 16, 20, 2, 3, 12], [5, 6, 16, 1, 2, 3, 12], [28, 33, 37, 5, 8, 12], [27, 0, 8, 11, 2, 3], [5, 8, 16, 2, 10, 4]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[27, 5, 8, 16, 2, 3, 22], [5, 8, 16, 2, 34, 3, 12], [27, 5, 8, 16, 2, 10, 3], [33, 5, 8, 11, 16, 3, 12], [27, 5, 8, 6, 16, 2, 3], [5, 8, 14, 16, 2, 3, 12], [27, 28, 5, 8, 16, 2], [5, 16, 20, 2, 3, 12], [27, 37, 5, 8, 2, 3, 12], [33, 0, 8, 16, 3, 12], [27, 5, 8, 16, 2, 10, 3, 12], [5, 8, 16, 2, 10, 3, 49, 12], [5, 8, 24, 11, 16, 2, 3, 12], [37, 5, 8, 2, 3, 12, 22], [27, 5, 8, 6, 16, 2, 3, 12], [27, 29, 8, 16, 2, 3], [37, 5, 8, 2, 10, 3, 12], [27, 5, 8, 16, 2, 44, 3], [27, 28, 5, 8, 16, 2, 12], [5, 8, 24, 16, 2, 3, 12], [5, 8, 16, 2, 10, 3, 12, 22], [5, 8, 11, 16, 2, 3, 12, 4], [28, 37, 5, 8, 2, 12], [5, 8, 16, 2, 26, 3, 12], [27, 5, 8, 11, 16, 2, 3], [5, 8, 6, 16, 2, 3, 12, 22], [0, 8, 11, 2, 3, 12], [27, 29, 8, 16, 2, 3, 12], [5, 8, 6, 16, 2, 10, 3, 12], [28, 5, 8, 16, 2, 12, 22], [48, 5, 8, 6, 16, 2, 3, 12], [43, 8, 16, 2, 3, 12, 22], [32, 5, 8, 16, 2, 10, 3, 12], [5, 8, 16, 2, 3, 12, 4], [41, 5, 8, 11, 16, 2, 3, 12], [28, 5, 8, 6, 16, 2, 12], [27, 33, 5, 8, 16, 3], [27, 0, 8, 16, 2, 3], [37, 29, 8, 2, 3, 12], [29, 8, 16, 2, 3, 12, 22], [27, 5, 8, 11, 16, 2, 3, 12], [29, 8, 16, 2, 10, 3, 12], [41, 5, 8, 16, 2, 3, 12], [29, 8, 6, 16, 2, 3, 12], [27, 0, 8, 16, 2, 3, 12], [28, 29, 8, 16, 2, 12], [5, 8, 16, 2, 3, 49, 12], [60, 5, 8, 16, 2, 3, 12], [27, 33, 5, 8, 16, 3, 12], [5, 8, 11, 16, 2, 3, 12, 22], [46, 5, 8, 16, 2, 3, 12], [5, 8, 11, 16, 2, 15, 3, 12], [5, 8, 14, 16, 2, 3, 12, 22], [5, 8, 6, 16, 2, 34, 3, 12], [0, 8, 16, 2, 3, 12, 22], [33, 37, 5, 8, 3, 12], [5, 8, 11, 16, 2, 10, 12], [56, 5, 8, 16, 2, 3, 12], [0, 8, 16, 2, 10, 3, 12], [5, 8, 16, 2, 15, 3, 12], [48, 5, 8, 16, 2, 3, 12], [33, 5, 8, 16, 10, 3, 12], [5, 6, 16, 20, 2, 3, 12], [33, 5, 8, 6, 16, 3, 12]]
  | 1 => [[32, 5, 8, 16, 2, 3, 12], [28, 0, 8, 16, 2, 12], [29, 8, 11, 16, 2, 3, 12], [28, 33, 5, 8, 16, 12], [5, 8, 24, 16, 2, 10, 3, 12], [5, 8, 16, 2, 26, 3, 12, 22], [60, 27, 5, 8, 16, 2, 3], [5, 8, 24, 6, 16, 2, 3, 12], [8, 16, 2, 10, 3, 18, 12], [33, 29, 8, 16, 3, 12], [5, 8, 16, 2, 44, 3, 12], [46, 27, 5, 8, 16, 2, 3], [27, 37, 5, 8, 2, 3], [5, 8, 11, 6, 2, 3, 12]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[37, 5, 8, 2, 3, 12], [29, 8, 16, 2, 3, 12], [5, 8, 6, 16, 2, 3, 12], [27, 5, 8, 16, 2, 3], [5, 8, 11, 16, 2, 3, 12], [5, 8, 16, 2, 3, 12, 22], [0, 8, 16, 2, 3, 12], [5, 8, 16, 2, 10, 3, 12], [27, 5, 8, 16, 2, 3, 12], [28, 5, 8, 16, 2, 12], [33, 5, 8, 16, 3, 12]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[5, 8, 16, 2, 3, 12]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd1_1_stT_L4
  | 5 => Sd1_1_stT_L5
  | 6 => Sd1_1_stT_L6
  | 7 => Sd1_1_stT_L7
  | 8 => Sd1_1_stT_L8
  | 9 => Sd1_1_stT_L9
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 4 => 5
  | 5 => 32
  | 6 => 122
  | 7 => 126
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 7, 7, 7, 10, 11, 12, 13, 13, 14, 15, 16, 16, 17, 17, 19]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 1, 3, 4, 5, 6, 7, 7, 8, 10, 12, 12, 12, 12, 13, 13, 13, 13, 13, 15, 15, 17, 17, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 24, 25, 26, 26, 27, 28, 28, 28, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 33, 35, 35, 36, 37, 37, 37, 38]
  | 1 => [39, 39, 40, 40, 40, 42, 44, 44, 44, 45, 45, 46, 47, 47, 48, 49, 49, 50, 50, 52, 53, 54, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 60, 60, 60, 61, 62, 63, 63, 63, 63, 64, 65, 65, 67, 68, 69, 69, 71, 71, 73, 76, 76, 78, 79, 81, 81, 81]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 7, 7, 8, 8, 9, 9, 9, 10, 11, 11, 11, 11, 12, 13, 13, 15, 15, 16, 16, 16, 19, 20, 20, 21, 21, 22, 22, 22, 24, 24, 26, 27, 27, 28, 28, 30, 31, 34, 34, 34, 34, 34, 35, 36, 37, 39, 39, 39, 40, 40]
  | 1 => [41, 41, 41, 42, 43, 43, 43, 43, 43, 43, 44, 46, 47, 48, 49, 50, 50, 51, 51, 52, 52, 54, 54, 54, 54, 54, 56, 56, 57, 57, 57, 60, 60, 61, 62, 63, 63, 65, 65, 66, 66, 67, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 72, 74, 75, 76, 76, 76, 77, 78]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 3, 3, 5, 7, 8, 8, 9, 9, 9, 9, 10]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 4 => Sd1_1_btT_L4
  | 5 => Sd1_1_btT_L5
  | 6 => Sd1_1_btT_L6
  | 7 => Sd1_1_btT_L7
  | 8 => Sd1_1_btT_L8
  | 9 => Sd1_1_btT_L9
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(1237054482809856, 0), (1347469827, 0), (1203413189376, 0), (691696715432960, 0), (928804258560, 0), (299272, 0), (1364230661, 0), (1190864372480, 0), (658288427776, 0), (1376784901, 0), (1129366019, 0), (1740586091264, 0), (625803779, 0), (1102083, 0), (1364247043, 0), (2, 0), (1364001283, 0), (524549, 0), (0, 0), (274970985216, 0), (8, 0), (928338952960, 0), (3, 0), (1162347013, 0), (1065216, 0), (1381024259, 0), (803073, 0), (1207708959488, 0), (839385604, 0), (625754625, 0), (894468613, 0), (842082099968, 0), (890262019, 0), (929060373249, 0), (6, 0), (1347437057, 0), (1, 0), (822346240, 0), (9, 0), (1347437058, 0), (929077166852, 0), (1124876801, 0), (1207708156672, 0), (1069315, 0), (626049539, 0), (890257920, 0), (5, 0), (803074, 0), (1085701, 0), (4, 0), (1158431232, 0), (658221318912, 0), (1112572421, 0), (1190797263616, 0), (1207708992256, 0), (1736279081728, 0), (1667559604992, 0), (73987, 0), (1111753216, 0), (1085699, 0), (7, 0), (268509696, 0), (1048836, 0), (57603, 0)]
  | 1 => [(73984, 0), (1081605, 0), (1360040448, 0), (625754624, 0), (1091322368, 0), (1347469828, 0), (1343263232, 0), (1085696, 0), (57600, 0), (10, 0), (73988, 0), (73989, 0), (594179, 0), (1081604, 0), (24832, 0), (8430080, 0), (8453, 0), (41219, 0), (1364230660, 0), (1097988, 0), (1381024256, 0), (25240064, 0), (1097987, 0), (8452, 0), (352395776, 0), (1162625536, 0), (1085697, 0), (1124336128, 0), (803072, 0), (625025536, 0), (41218, 0), (41217, 0), (1097984, 0), (1343263235, 0), (1343279621, 0), (8451, 0), (822092288, 0), (57601, 0), (8446464, 0), (268493312, 0), (268476928, 0), (24833, 0), (262400, 0), (8413696, 0), (57605, 0), (73986, 0), (1102085, 0), (819460, 0), (1085698, 0), (1097986, 0), (1347469824, 0), (1065217, 0), (93372928, 0), (24834, 0), (1097985, 0), (524548, 0), (577795, 0), (1065218, 0), (889266688, 0), (93340160, 0), (822125056, 0), (93078016, 0), (42000896, 0), (25207296, 0)]
  | 2 => [(41221, 0), (57604, 0), (1052933, 0), (41220, 0), (73985, 0), (1393594880, 0), (11, 0), (822157824, 0), (8462848, 0), (1112293888, 0), (57602, 0), (25223680, 0), (852227, 0), (625025537, 0), (42017280, 0), (8448, 0), (75760128, 0), (93360640, 0), (626016768, 0), (58794496, 0), (626016770, 0), (41216, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 58
  | 6 => 253
  | 7 => 237
  | 8 => 18
  | _ => 1
def Sd1_1_cpT_L3 : Nat → List Nat
  | 0 => [77287189381120]
  | _ => []
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [49336327274503, 7231450251264, 22646735831043, 41618792644613, 31999194693636, 4630759407617, 33914181255169, 11131316011010, 49122700558342]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [705007976468, 3772731424769, 1181174857750, 2954998120484, 4073729163283, 4482099904558, 801940832278, 1157320540186, 3149721698350, 100433264650, 3132736143382, 3543994793991, 616776859649, 4121898647604, 102685147147, 917860778007, 1633388593191, 4830000513080, 603900149779, 4279449681950, 848561831959, 1973735981078, 247015342090, 1141001617433, 4291914432558, 1569029685285, 1440593412131, 3445199470612, 1173762998299, 3096557649935, 1596826517510, 4825449300012, 500798455824, 2351098822697, 2954952179742, 3111608713261, 3838989697049, 4455300726818, 1461289549858, 1874272256018, 2279461158946, 2932986413092, 3539896959025, 1437227155490, 3907094773775, 4769636352022, 250459324418, 1281759903774, 2296969625639, 572629909521, 1509111758874, 2954937958444, 1312667860998, 1517462290470, 4194233548853, 4458695229476, 2788329455658, 1740785188891, 2892168232997, 2955081809950, 4108780503060, 2022093094948, 1469399236644, 3496545353738]
  | 1 => [18914803718, 19881852936, 143414198284, 1312653639712, 2440937406479, 3358824988690, 1830158991400, 1888346112018, 4623414657055, 36553555969, 3192858607663, 3293913415726, 2840589959211, 1182918115356, 1852428124168, 2529706639383, 2749485219860, 3880190083122, 465807802383, 574741151762, 4114404409378, 4652400836622, 329816670222, 756170424341, 2229653471233, 1294934409247, 1486476148773, 3471334047766, 3850368516132, 20986593289, 1025319436294, 2825022996486, 1019794554898, 3485036314646, 4417962442806, 170928504845, 752260808705, 3471853551664, 1565700194330, 4632164368422, 1218298707997, 3744510640177, 4727147790391, 3935865339955, 4636833873926, 1356939984929, 2661790187542, 3354146701344, 4295016579116, 1047577165848]
  | _ => []
def Sd1_1_cpT_L6 : Nat → List Nat
  | 0 => [220020670556, 913038704707, 379714076689, 415894077458, 548860723327, 902160973944, 324980113491, 190568202327, 378978041882, 901709430875, 141358530637, 264782217238, 520067153946, 856544378930, 793421938734, 1097237528612, 395600789521, 32054050838, 322538569754, 906087825454, 987538391126, 899750232154, 17950244901, 302157004902, 409595740219, 338862735382, 636691873874, 206780694565, 400523788403, 509480730750, 192341671954, 344376279097, 846645624856, 88684298275, 388978245658, 745099296785, 134093078598, 1011729956900, 471067525243, 562703564883, 1039022489683, 68247683108, 315274100799, 481814773817, 192447774756, 233786900498, 619445813284, 230165970964, 784328425508, 1012103118967, 341289926705, 355226746916, 1068166676495, 374780264478, 414531059791, 388099145841, 123225636886, 381134635014, 490587947102, 155871019082, 961823244314, 232425455710, 288418693159, 386426339341]
  | 1 => [870113607686, 472829657131, 717902905409, 988125397125, 641772617803, 1080724488231, 409496649750, 123431288908, 715368759311, 404491468820, 17237147706, 746284253233, 1029241765980, 32454213694, 71915077670, 675221143615, 343990730795, 344684429346, 462502494251, 171481169935, 344263295056, 378361610323, 1064855207982, 346688978972, 480859586635, 771345022989, 862944362542, 751898066966, 1042167038070, 188818194456, 551587020908, 591441559628, 670298341435, 212212908049, 436340064321, 877619839000, 487137607729, 590913208385, 336858316836, 462716731438, 685185761308, 812001001515, 825647431766, 316785819670, 312825348162, 440011522167, 227322757180, 676464623693, 186101268502, 807599538210, 323885465636, 932457676834, 770007302162, 732457795694, 95303958543, 857598197780, 144784293967, 602133299320, 66588639268, 273167417379, 316794339352, 1099175624728, 619925143670, 837161582628]
  | 2 => [961022656537, 651759386757, 724687716435, 789510029431, 1064921923657, 1110516367406, 412227207227, 573923328074, 799114723350, 114830016587, 368580886639, 1064283930743, 46692827179, 1090957869076, 157901389905, 901098831975, 1078464741498, 327310442601, 741180702742, 428453003300, 99126804495, 1060561879066, 189434036241, 721471602710, 620334481449, 687626125347, 114042339346, 313984286735, 384541458447, 444761833556, 400806903854, 928464830482, 142756151374, 165304729676, 447315050601, 515774283794, 762313637965, 88613060644, 287930450021, 500677083153, 809156018317, 167206715414, 702914232342, 633642614877, 680493711396, 210783895589, 324612063336, 381882138663, 641978663049, 1013472886888, 631100932155, 310524706915, 530089836660, 867817816092, 618262757402, 682240311330, 989656055825, 361389096982, 594481905750, 667520860196, 38423167019, 97956724806, 116180123711, 359701741614]
  | 3 => [489295118403, 517848432721, 853741666347, 189119791138, 103376158792, 407935058021, 438356738166, 879879192598, 28301983805, 857988530202, 78827225101, 189030072342, 522980425834, 1025737621589, 224723861526, 179632996400, 19596574779, 98453356615, 1050077036630, 587316133910, 1079098605607, 68500062242, 253802446944, 377800491069, 943205122065, 983231299730, 183587504196, 471166615612, 520731099198, 742181044270, 287273451585, 266820845665, 968200224913, 650428350486, 971039768594, 596847165561, 986357629075, 51201703999, 108378193966, 699820867707, 997036982361, 719121940612, 915372245010, 1050888503345, 731662647415, 870229606462, 196215701593, 257320026189, 185337970701, 186540752945, 75661574210, 457158295587, 30307844134, 359803846765, 743726121064, 891407958152, 752653369426, 1035610882091, 388555800582, 718466121762, 967464845421, 270153613410, 1098731683982, 107768905765]
  | 4 => [278619422766, 282205028452, 1070537768982, 50989105199, 271327297635, 836064444462, 591787458634, 1068639256594, 709302354029, 886641066001, 328410857531, 489528754300, 507697496086, 871623098512, 920605360164, 201524772954, 478651023441, 375693443155, 611402055814, 616325120089, 1066466541643, 212760264710, 411816362021, 459658625060, 746314399833, 76963774531, 335654879281, 550233833600, 611787735089, 108053725245, 227837739092, 82141052997, 444721856633, 1028463919179, 105157623882, 250562347103, 420226728047, 1055246778417, 80572514372, 869074403341, 252216475724, 622613168174, 859444674625, 1068792348765, 364884459554, 820215480335, 926552031346, 1041766547471, 139938365455, 640706609272, 676724015138, 453415731283, 495424962598, 747549818923, 559274131505, 621661192328, 437567553556, 505931038830, 490892296317, 833114865700, 998101811222, 480014565439, 828984918158, 38681772089]
  | 5 => [232115339282, 253237526564, 391309820018, 415985434663, 611286122629, 34520891442, 149125267499, 634778288185, 891379974162, 953973211170, 364540002341, 88020156465, 967522779158, 1026356084881, 1083680817238, 177216553021, 702762844197, 1030701514882, 669130817560, 848634183716, 176065478740, 506692042809, 800818069550, 111027421222, 142069596197, 256065077282, 738595110938, 433034887206, 529419862064, 787819921518, 940918308970, 370284298299, 770320957486, 287270174806, 443635007608, 161026539602, 241103536174, 447008931846, 308801372197, 911001714813, 645226823737, 25343164476, 872195817500, 602858782831, 770081226877, 244739407958, 428814762022, 195461644376, 220598763587, 104822472777, 179965919247, 263196114962, 755280445580, 74605330497, 368083533839, 370882117669, 594644566147, 890107854981, 61883547674, 83641696271, 374765453325, 587556454437, 31830573090, 628377518170]
  | 6 => [337777524810, 214861545490, 224576143436, 332302712849, 706233368715, 816770646052, 863744426104, 891413921807, 385714552881, 1007892758554, 101246697498, 448210927673, 473348046968, 290684469270, 655511846932, 1019966324758, 1073511727133, 281604980804, 362014638139, 1084296659058, 146157404240, 164196581459, 555264573569, 743964737642, 1053586423845, 578188017794, 337621549162, 353481130092, 569215615036, 573905764367, 67049947170, 431163703385, 611283697771, 145271160881, 235904827467, 1022151426084, 53373435962, 362943676526, 462299594829, 463482191994, 54130901014, 705690861651, 818607423615, 927686525058, 420045062193, 425553494042, 494979448947, 208722526299, 106378952739, 902678183949, 958971904034, 1010316410972, 133566824514, 429178093685, 157320019986, 430053720121, 357640372270, 616907145351, 219026620479, 606029414457, 807986724989, 848114221073, 797108994111, 851229016207]
  | 7 => [1086482088011, 711718928399, 842280730659, 310425157656, 647960592522, 1071356706897, 224939343965, 560422649882, 726960767026, 1058552742037, 22204448816, 539411611666, 716083036246, 1076986052718, 1021637886022, 788673265701, 922503217195, 940726026351, 787092865157, 966405652615, 40323645462, 182935027797, 421281398900, 748339658880, 898481782907, 955527921721, 1084588687506, 593829494806, 941332693031, 162294792229, 487115325523, 607434637444, 73381838912, 592083877889, 760185880610, 1048986255423, 227146465362, 384875298928, 1033201385620, 229287723025, 420620468246, 1031976714278, 1091618603026, 310225797223, 917541158927, 183435460694, 978760171555, 3495690297, 435684311097, 565643247698, 845716455512, 224364920870, 341536931947, 422880346176, 727439245444, 420628987947, 754254086181]
  | _ => []
def Sd1_1_cpT_L7 : Nat → List Nat
  | 0 => [197173248106, 555328471055, 603655438442, 114966462488, 955918057498, 922162888719, 1076342423623, 4503896128, 120651710488, 441086443658, 806771687488, 552785608728, 1082027671623, 1001550184470, 391671054372, 582779076698, 636434710564, 1088827490326, 115694895150, 116030242838, 317494394957, 676374904975, 1077406203963, 998525632586, 829788979292, 1166516879473, 458636591217, 824880070784, 1183889752159, 311463378990, 547337928785, 358872318001, 387018588184, 973916012653, 2819817521, 92854288492, 266035724397, 1100771033196, 893126443086, 157562110030, 369003462748, 648388214848, 1059404578934, 94598463534, 629626568847, 669627711552, 791992729649, 384045940841, 872621604928, 819622248512, 866803712132, 913600544917, 999349682262, 1107026182208, 75854774382, 1081597558856, 919285792917, 902062866454, 1087282806856, 196391272482, 806748815417, 420037197919, 430715568164, 1032900968465]
  | 1 => [588034211941, 646890324031, 60736536600, 1079895720057, 977982849102, 1022112497735, 1082661339199, 201446719594, 482676310137, 528426795030, 486927171606, 499854803075, 1101147340906, 365583007850, 974408777777, 473585090606, 1134566375534, 928146456598, 1185652670613, 169684500595, 1015423762454, 1120093274158, 91212218417, 1131060461658, 990952947795, 61564452910, 1069481197614, 812585058387, 131721986094, 463367962688, 449473609871, 943423160366, 99061071896, 160736411719, 456107884566, 498685575273, 619984191562, 977169547282, 1060437033031, 1072408231954, 111968911456, 750822293579, 882310709340, 969586114609, 707875700855, 1011669532768, 1108593672228, 276105199712, 540031516729, 887995957340, 21912944662, 244905279545, 1059817914392, 859370619029, 388747362330, 472500207734, 699490041987, 819068665920, 909364428864, 1027367632968, 83504332864, 502589030518, 506330480769, 925945954390]
  | 2 => [883374489622, 1084838641775, 730997194830, 309988163716, 733345087545, 653071286318, 853613543536, 968318582879, 96467353729, 451133374500, 1136315596901, 256394133616, 279685628036, 1154362835036, 370592120910, 764890775588, 308620886148, 519081951353, 749728104591, 573586014286, 618397892691, 162124202020, 913864392847, 883502612558, 897695154325, 449450737763, 1065692168264, 301090865167, 425797025866, 907510939767, 784091906097, 794526285870, 1119849939059, 893595615250, 873106505824, 601925419083, 1059795042326, 828080783452, 781377601679, 872072282186, 690871664734, 781606912106, 833535737927, 851739672672, 858868678794, 93652254814, 261649268874, 470387654702, 818033131603, 937028747290, 972412420132, 1110641082440, 164332372046, 262686113879, 654046134308, 760821383190, 929108328580, 1025289682993, 306245271588, 393524215888, 625432264778, 1058981740568, 1180538634262, 39304102009]
  | 3 => [866405318748, 1000680063088, 292799774832, 461770588303, 873030418454, 489135210592, 757426094174, 985546293297, 610328838222, 1003868520513, 692129103968, 296534343744, 376047009891, 391550926884, 497951506454, 172414271512, 499528237120, 893567762522, 1059470049337, 1072114892824, 1133790232647, 336550559768, 372353269866, 670793859221, 740689903663, 838790873160, 422184026187, 1128680980540, 833512865851, 563034390643, 659581829167, 986391314454, 9585295465, 62362419247, 658822463503, 68498948183, 153890586646, 235013537856, 818349736042, 1094250397828, 240698785856, 382903058553, 1003189108772, 837938184286, 1123185655940, 298054910090, 615794802780, 678843252813, 236077318201, 282875461728, 302889828480, 437541470282, 90274594880, 730825883743, 971048353941, 898822897765, 646748241969, 507065663552, 742523076757, 1123636084814, 64412778582, 446583603236, 670770987089, 777586343985]
  | 4 => [639504023644, 838768001087, 1129321332814, 263238320150, 728871927904, 813418020900, 166938148921, 552199848001, 268134187095, 845832716359, 110268383303, 536271061056, 266620502052, 338172182550, 510910726161, 920634654863, 336752214106, 672876134449, 760109137979, 878478491725, 892344467492, 219344994376, 818176851990, 128128385142, 806648348719, 98768060463, 180783611968, 453491032175, 649301786688, 142230159503, 602723385453, 702171971683, 897832517741, 959511593006, 77826293796, 750816329754, 652003377281, 749125632071, 123148435584, 452561076273, 549580570648, 699536048154, 939758518364, 289731575940, 752574464024, 1103894806620, 421432918062, 639481151510, 683090837653, 69878612017, 851087851592, 1095214301255, 115523518536, 228832051275, 219108147264, 760319180901, 853911011350, 174010335327, 288650756142, 498978914378, 597367259217, 670212948017, 1049578307648, 1179864989760]
  | 5 => [138505879683, 317554163787, 748615827574, 1178354122857, 331169333265, 1044393230428, 1055263555648, 653192069142, 347664154710, 469760999470, 87820402710, 556014960772, 1048061870114, 1059192111184, 652196315185, 733906534492, 830919606287, 208030072910, 1050642087993, 12284657773, 649319743524, 1107730694222, 343320821784, 452716527638, 896036765742, 149684093034, 583554629678, 684556681262, 178972983439, 326297321494, 731965620273, 639129026669, 475773206550, 1052368830500, 57785319446, 145062625302, 323298394183, 651801002076, 842607624309, 1021481517120, 124858138646, 346526777463, 241691525166, 526292287559, 704712409184, 1086234099771, 754688327757, 789317287960, 974156660851, 142720499738, 566077423638, 49090658379, 514352480368, 900907204725, 416050970730, 1179842117689, 54521036896, 220324692040, 683345575954, 60206284896, 78335901760, 529789878294, 657451450497, 995348381760]
  | 6 => [188573745267, 860020473878, 249569935378, 1141954904213, 1149949706330, 55584817238, 258529362031, 257048969299, 879450718288, 234205872150, 470973349912, 574689771556, 64448102474, 160556515477, 1104296345732, 89768919146, 328553529416, 117038645319, 326573162592, 923492221009, 531547422792, 1091489235007, 159351177325, 235682136213, 481878278209, 668948037722, 133972295744, 697965478031, 993077493834, 1033672917056, 669221912612, 1123915595851, 315544436762, 693344010339, 52238876804, 292461346880, 563035111495, 894808162391, 1131008557115, 442226769942, 456597635136, 1132118933579, 458164600943, 128093454442, 809061187699, 1155204841573, 291111008, 51103268913, 1019450294385, 1139006308386, 683081465988, 964332355727, 1047973724277, 1106438389817, 340093436021, 422230884465, 1110665068636, 826849427565, 276208418880, 1079191535631, 1088850296938, 229630017645, 524739149933, 109239074934]
  | 7 => [129266679900, 1095749795876, 447442452498, 940861423721, 1181083893838, 332260573276, 695973183503, 892202385430, 536742985750, 242714804373, 798890328138, 950744318023, 91378155566, 38615646304, 87872241807, 302136885313, 400293232789, 638050304143, 943529656433, 255596101742, 568290246728, 1121524056098, 277293105244, 999372488800]
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [450537521174, 13667497082916, 2900942454830, 9315484237842, 1192927559698, 11910291980310, 13038985740306, 227110223890, 6158950662162, 15077808996367, 436531036178, 9575445692452, 15360002490386, 10489439911985, 3354055344146, 4018550734866, 12140408471598, 5267537330222, 1156985323556, 5278044127247, 8831703580690, 7860909178929, 12877075316754, 5757385179151, 511386779666, 12876774244374, 6336092438564, 10417706762289, 1405694246948, 3286004793362, 3443197345810, 3103148802097, 13141432991759, 566772039702]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 3 => Sd1_1_cpT_L3
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 7, 9]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 6, 9, 10, 12, 14, 14, 17, 18, 20, 22, 25, 26, 28, 30, 32, 36, 38, 38, 40, 43, 46, 49, 52, 56, 56, 57, 57, 61, 62, 64, 70, 70, 73, 76, 77, 78, 81, 82, 84, 85, 86, 89, 92, 93, 95, 96, 99, 102, 102, 104, 107, 109, 110, 110, 112, 113, 114]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 6, 7, 10, 14, 16, 17, 17, 21, 22, 25, 25, 27, 27, 30, 33, 36, 38, 41, 44, 44, 44, 47, 47, 49, 50, 53, 55, 56, 58, 59, 59, 59, 59, 61, 65, 68, 70, 70, 71, 73, 74, 77, 80, 83, 83, 87, 89, 91, 93, 97, 100, 101, 102, 107, 108, 110, 112, 114, 116, 117, 118, 120]
  | 1 => [122, 126, 129, 134, 137, 137, 138, 140, 142, 143, 145, 147, 148, 150, 152, 153, 154, 154, 156, 157, 158, 160, 163, 165, 169, 171, 173, 178, 179, 182, 185, 188, 189, 195, 196, 200, 202, 202, 206, 206, 207, 208, 210, 211, 212, 213, 218, 222, 223, 225, 227, 229, 229, 233, 233, 236, 236, 238, 240, 242, 242, 244, 246, 247]
  | 2 => [248, 248, 250, 253, 255, 259, 262, 264, 266, 271, 273, 274, 275, 276, 277, 277, 281, 285, 287, 288, 288, 288, 289, 290, 294, 296, 298, 298, 300, 304, 307, 308, 308, 309, 310, 311, 312, 314, 314, 317, 319, 321, 325, 326, 326, 330, 331, 334, 335, 338, 340, 343, 347, 351, 353, 355, 355, 358, 360, 361, 363, 363, 365, 367]
  | 3 => [369, 373, 374, 378, 382, 382, 382, 384, 385, 385, 392, 394, 397, 401, 404, 406, 409, 410, 410, 412, 414, 414, 415, 417, 420, 421, 424, 428, 431, 432, 436, 438, 440, 440, 440, 442, 446, 449, 451, 454, 454, 458, 462, 463, 466, 468, 475, 475, 477, 480, 484, 487, 491, 492, 492, 493, 495, 496, 499, 501, 503, 505]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 11, 13, 13, 14, 18, 20, 23, 24, 26, 28, 29, 31, 34, 38, 39, 40, 43, 47, 47, 49, 54, 56, 57, 59, 61, 64, 66, 68, 71, 74, 77, 78, 79, 81, 83, 86, 88, 89, 91, 92, 94, 96, 98, 103, 104, 108, 111, 114, 117, 118, 124, 128, 129, 130, 131, 133, 134, 136, 139, 142]
  | 1 => [144, 147, 149, 151, 153, 155, 158, 159, 161, 162, 162, 163, 165, 165, 166, 168, 168, 168, 171, 173, 174, 175, 180, 181, 185, 186, 189, 191, 191, 193, 194, 197, 200, 202, 203, 203, 207, 208, 213, 216, 218, 220, 221, 224, 225, 226, 227, 229, 230, 232, 235, 237, 237, 239, 240, 243, 244, 244, 244, 247, 248, 249, 252, 256]
  | 2 => [259, 262, 264, 265, 266, 268, 270, 272, 272, 275, 277, 279, 281, 284, 285, 290, 290, 290, 292, 294, 299, 300, 302, 303, 304, 305, 308, 310, 312, 313, 317, 317, 317, 317, 320, 324, 327, 328, 330, 334, 337, 339, 342, 345, 345, 348, 351, 352, 354, 355, 360, 362, 366, 368, 369, 371, 374, 375, 376, 377, 379, 382, 383, 384]
  | 3 => [386, 389, 391, 392, 393, 394, 396, 399, 401, 404, 406, 410, 410, 413, 414, 416, 417, 417, 418, 422, 423, 426, 427, 430, 434, 438, 441, 441, 442, 445, 447, 447, 450, 453, 456, 457, 460, 461, 461, 462, 467, 469, 470, 470, 470, 472]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 7, 10, 13, 14, 17, 18, 21, 23, 24, 24, 26, 28, 31, 33, 34]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 3 => Sd1_1_cbT_L3
  | 4 => Sd1_1_cbT_L4
  | 5 => Sd1_1_cbT_L5
  | 6 => Sd1_1_cbT_L6
  | 7 => Sd1_1_cbT_L7
  | 8 => Sd1_1_cbT_L8
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_1 roots_d5_1 8 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 7 s ws hint
  | 2 => checkCutEntry dom_d3_3 roots_d3_3 7 s ws hint
  | 3 => checkCutEntry dom_d9_9 roots_d9_9 7 s ws hint
  | 4 => checkCutEntry dom_d17_1 roots_d17_1 7 s ws hint
  | 5 => checkCutEntry dom_d33_33 roots_d33_33 7 s ws hint
  | 6 => checkCutEntry dom_d65_65 roots_d65_65 5 s ws hint
  | 7 => checkCutEntry dom_d81_65 roots_d81_65 4 s ws hint
  | 8 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 9 => checkCutEntry dom_d51_33 roots_d51_33 4 s ws hint
  | 10 => checkCutEntry dom_d21_5 roots_d21_5 5 s ws hint
  | 11 => checkCutEntry dom_d51_35 roots_d51_35 4 s ws hint
  | _ => false
def Sd1_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_1_cpAt s) (fun k => Sd1_1_checkCutByIdx s ws (Sd1_1_cvAt k)) (h1 / Sd1_1_CM s) 12
    (Sd1_1_cbAt s (h1 % Sd1_1_CM s)) (Sd1_1_cbAt s (h1 % Sd1_1_CM s + 1))
def Sd1_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_1_cutHitH s (hk 0 ws) ws
theorem Sd1_1_cutHitH_sound {u ys} (h : Sd1_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := by
  unfold Sd1_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_1_checkCutByIdx u ys (Sd1_1_cvAt k) = true := hk1
  unfold Sd1_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_35 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := []
theorem Sd1_1_symsG_ok : Sd1_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_1 == dom_d1_1) && (applyMoves ms Sd1_1_goalM == Sd1_1_goalM)) = true := by decide +kernel
def Sd1_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_1_xsG : List Nat := []
def Sd1_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_1_symsG cz (hk 0 cz)
def Sd1_1_oriC (zs : List Nat) : List Nat := capply dom_d1_1 Sd1_1_goalM (csel (ckeys Sd1_1_xsG Sd1_1_goalM zs) Sd1_1_netG) zs
def Sd1_1_ori (zs : List Nat) : List Nat := Sd1_1_oriP (Sd1_1_oriC zs)
theorem Sd1_1_ori_ok {u ys} (h : RunD dom_d1_1 Sd1_1_goalM u ys) : RunD dom_d1_1 Sd1_1_goalM u (Sd1_1_ori ys) :=
  pickMin_runD 0 (Sd1_1_oriC ys) (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h) Sd1_1_symsG (Sd1_1_oriC ys) (hk 0 (Sd1_1_oriC ys)) Sd1_1_symsG_ok (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h)
def Sd1_1_Z (s : Nat) := bar dom_d1_1 Sd1_1_goalM Sd1_1_pairsG Sd1_1_r1sG Sd1_1_r2sG Sd1_1_mpG Sd1_1_SD Sd1_1_SS Sd1_1_NN Sd1_1_htAt Sd1_1_idxH Sd1_1_ori 0 Sd1_1_pool6G Sd1_1_cutHitH s
theorem Sd1_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 0 i = true := by omega
theorem Sd1_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 1 i = true := by omega
theorem Sd1_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 2 i = true := by omega
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 3 → Sd1_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 4) 3 0 = true)
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 1 20 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 21 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z5_1 i (by omega) (by omega) else span_ok Sd1_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_1_z5_4 i (by omega) (by omega) else span_ok Sd1_1_z5_5 i (by omega) (by omega))))
theorem Sd1_1_z6_0 : span (Sd1_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_1_z6_1 : span (Sd1_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_1_z6_2 : span (Sd1_1_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_1_z6_3 : span (Sd1_1_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_1_z6_4 : span (Sd1_1_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_1_z6_5 : span (Sd1_1_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_1_z6_6 : span (Sd1_1_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_1_z6_7 : span (Sd1_1_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_1_z6_8 : span (Sd1_1_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_1_z6_9 : span (Sd1_1_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_1_z6_10 : span (Sd1_1_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_1_z6_11 : span (Sd1_1_Z 6) 4 44 = true := by decide +kernel
theorem Sd1_1_z6_12 : span (Sd1_1_Z 6) 4 48 = true := by decide +kernel
theorem Sd1_1_z6_13 : span (Sd1_1_Z 6) 4 52 = true := by decide +kernel
theorem Sd1_1_z6_14 : span (Sd1_1_Z 6) 4 56 = true := by decide +kernel
theorem Sd1_1_z6_15 : span (Sd1_1_Z 6) 4 60 = true := by decide +kernel
theorem Sd1_1_z6_16 : span (Sd1_1_Z 6) 4 64 = true := by decide +kernel
theorem Sd1_1_z6_17 : span (Sd1_1_Z 6) 4 68 = true := by decide +kernel
theorem Sd1_1_z6_18 : span (Sd1_1_Z 6) 4 72 = true := by decide +kernel
theorem Sd1_1_z6_19 : span (Sd1_1_Z 6) 4 76 = true := by decide +kernel
theorem Sd1_1_z6_20 : span (Sd1_1_Z 6) 1 80 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 81 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else span_ok Sd1_1_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else span_ok Sd1_1_z6_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_1_z6_5 i (by omega) (by omega) else span_ok Sd1_1_z6_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_1_z6_8 i (by omega) (by omega) else span_ok Sd1_1_z6_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_1_z6_10 i (by omega) (by omega) else span_ok Sd1_1_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_1_z6_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else span_ok Sd1_1_z6_14 i (by omega) (by omega)))) else (if h2 : i < 72 then (if h3 : i < 64 then span_ok Sd1_1_z6_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_1_z6_16 i (by omega) (by omega) else span_ok Sd1_1_z6_17 i (by omega) (by omega))) else (if h3 : i < 76 then span_ok Sd1_1_z6_18 i (by omega) (by omega) else (if h4 : i < 80 then span_ok Sd1_1_z6_19 i (by omega) (by omega) else span_ok Sd1_1_z6_20 i (by omega) (by omega))))))
theorem Sd1_1_z7_0 : span (Sd1_1_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_1_z7_1 : span (Sd1_1_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_1_z7_2 : span (Sd1_1_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_1_z7_3 : span (Sd1_1_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_1_z7_4 : span (Sd1_1_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_1_z7_5 : span (Sd1_1_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_1_z7_6 : span (Sd1_1_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_1_z7_7 : span (Sd1_1_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_1_z7_8 : span (Sd1_1_Z 7) 4 32 = true := by decide +kernel
theorem Sd1_1_z7_9 : span (Sd1_1_Z 7) 4 36 = true := by decide +kernel
theorem Sd1_1_z7_10 : span (Sd1_1_Z 7) 4 40 = true := by decide +kernel
theorem Sd1_1_z7_11 : span (Sd1_1_Z 7) 4 44 = true := by decide +kernel
theorem Sd1_1_z7_12 : span (Sd1_1_Z 7) 4 48 = true := by decide +kernel
theorem Sd1_1_z7_13 : span (Sd1_1_Z 7) 4 52 = true := by decide +kernel
theorem Sd1_1_z7_14 : span (Sd1_1_Z 7) 4 56 = true := by decide +kernel
theorem Sd1_1_z7_15 : span (Sd1_1_Z 7) 4 60 = true := by decide +kernel
theorem Sd1_1_z7_16 : span (Sd1_1_Z 7) 4 64 = true := by decide +kernel
theorem Sd1_1_z7_17 : span (Sd1_1_Z 7) 4 68 = true := by decide +kernel
theorem Sd1_1_z7_18 : span (Sd1_1_Z 7) 4 72 = true := by decide +kernel
theorem Sd1_1_z7_19 : span (Sd1_1_Z 7) 2 76 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 78 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else span_ok Sd1_1_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z7_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else span_ok Sd1_1_z7_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_1_z7_5 i (by omega) (by omega) else span_ok Sd1_1_z7_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_1_z7_8 i (by omega) (by omega) else span_ok Sd1_1_z7_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_1_z7_10 i (by omega) (by omega) else span_ok Sd1_1_z7_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_1_z7_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_1_z7_13 i (by omega) (by omega) else span_ok Sd1_1_z7_14 i (by omega) (by omega)))) else (if h2 : i < 68 then (if h3 : i < 64 then span_ok Sd1_1_z7_15 i (by omega) (by omega) else span_ok Sd1_1_z7_16 i (by omega) (by omega)) else (if h3 : i < 72 then span_ok Sd1_1_z7_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_1_z7_18 i (by omega) (by omega) else span_ok Sd1_1_z7_19 i (by omega) (by omega))))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 3 8 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 11 → Sd1_1_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_1_z8_1 i (by omega) (by omega) else span_ok Sd1_1_z8_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z9 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 9) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z9 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 5 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 10 := Sd1_1_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 74, 75)] (by decide +kernel) (by decide +kernel) low_d1_1

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hrw : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hrw (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hTN : ∀ r : Fin 128, goalT.testBit r.val = fn (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 11 ≤ t :=
  lower_to_circuitN fn goalT 11 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105192__k11_aux

theorem PEqualNP.Outside.V_meta_105192__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515459083590376751531819008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515459083590376751531819008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_105192__k11_aux.upper, PEqualNP.Outside.V_meta_105192__k11_aux.lower⟩
