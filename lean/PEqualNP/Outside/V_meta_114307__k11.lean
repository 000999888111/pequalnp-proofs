import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114307__k11_aux

def tabT : ℕ := 0xfffffffffcfc0000 * 2 ^ 64 + 0xfc00f800c0000000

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

def dom_d27_24 : Nat := (1224979098929987584 * 18446744073709551616 + 1224979098929987584)
set_option maxRecDepth 100000 in
def roots_d27_24 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd27_24_pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (56, 60), (56, 120), (88, 92), (88, 120)]
set_option maxRecDepth 100000 in
def Sd27_24_r1sG : List Nat := [28, 28, 56, 56, 88, 88]
set_option maxRecDepth 100000 in
def Sd27_24_r2sG : List Nat := [60, 92, 60, 120, 92, 120]
def Sd27_24_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd27_24_pool6G : List Nat := []
def Sd27_24_xsM : List Nat := roots_d27_24.map (· &&& dom_d27_24)
def Sd27_24_goalM : Nat := goalT &&& dom_d27_24
def Sd27_24_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd27_24_dictT : Nat → List Nat
  | 0 => [(1152921504875282432 * 18446744073709551616 + 1152921504875282432), (1224979098644774912 * 18446744073709551616 + 1224979098644774912), (1224979098929987584 * 18446744073709551616 + 0)]
  | _ => []
def Sd27_24_wireAt (i : Nat) : Nat := (Sd27_24_dictT (i / 64)).getD (i % 64) 0
def Sd27_24_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_24_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_24_stT : Nat → Nat → List (List Nat)
  | 2 => Sd27_24_stT_L2
  | 3 => Sd27_24_stT_L3
  | _ => fun _ => []
def Sd27_24_SS (s j : Nat) : List Nat := ((Sd27_24_stT s (j / 64)).getD (j % 64) []).map Sd27_24_wireAt
def Sd27_24_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd27_24_SS s j).map (fun w => (w, projBit Sd27_24_r1sG w, projBit Sd27_24_r2sG w))
theorem Sd27_24_SD_eq (s j : Nat) :
    Sd27_24_SD s j = (Sd27_24_SS s j).map (fun w => (w, projBit Sd27_24_r1sG w, projBit Sd27_24_r2sG w)) := rfl
def Sd27_24_htAt (s i : Nat) : Nat := hk 0 (Sd27_24_SS s i)
def Sd27_24_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd27_24_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_24_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_24_btT : Nat → Nat → List Nat
  | 2 => Sd27_24_btT_L2
  | 3 => Sd27_24_btT_L3
  | _ => fun _ => []
def Sd27_24_btAt (s b : Nat) : Nat := (Sd27_24_btT s (b / 64)).getD (b % 64) 0
def Sd27_24_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd27_24_htAt s) (Sd27_24_NN s) h1 4 (Sd27_24_btAt s (h1 % Sd27_24_BM s))
def Sd27_24_idx (s : Nat) (zs : List Nat) : Nat := Sd27_24_idxH s (hk 0 zs)
def Sd27_24_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd27_24_CM : Nat → Nat
  | _ => 1
def Sd27_24_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_24_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_24_cbAt (s b : Nat) : Nat := (Sd27_24_cbT s (b / 64)).getD (b % 64) 0
def Sd27_24_cpAt (s i : Nat) : Nat := (Sd27_24_cpT s (i / 64)).getD (i % 64) 0
def Sd27_24_cvAt (k : Nat) : Nat :=
  let e := (Sd27_24_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd27_24_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd27_24_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd27_24_cpAt s) (fun k => Sd27_24_checkCutByIdx s ws (Sd27_24_cvAt k)) (h1 / Sd27_24_CM s) 12
    (Sd27_24_cbAt s (h1 % Sd27_24_CM s)) (Sd27_24_cbAt s (h1 % Sd27_24_CM s + 1))
def Sd27_24_cutHit (s : Nat) (ws : List Nat) : Bool := Sd27_24_cutHitH s (hk 0 ws) ws
theorem Sd27_24_cutHitH_sound {u ys} (h : Sd27_24_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d27_24 Sd27_24_goalM u ys := by
  unfold Sd27_24_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd27_24_checkCutByIdx u ys (Sd27_24_cvAt k) = true := hk1
  unfold Sd27_24_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd27_24_cutHit_sound {u ys} (h : Sd27_24_cutHit u ys = true) : ¬ RunD dom_d27_24 Sd27_24_goalM u ys := Sd27_24_cutHitH_sound h
def Sd27_24_symsG : List (List (Nat × Nat)) := []
theorem Sd27_24_symsG_ok : Sd27_24_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d27_24 == dom_d27_24) && (applyMoves ms Sd27_24_goalM == Sd27_24_goalM)) = true := by decide +kernel
def Sd27_24_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28), (1, 2, 18446744069414584320, 32), (0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd27_24_xsG : List Nat := [(1152921504875282432 * 18446744073709551616 + 1152921504875282432), (1224979098644774912 * 18446744073709551616 + 1224979098644774912), (1224979098929987584 * 18446744073709551616 + 0)]
def Sd27_24_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd27_24_symsG cz (hk 0 cz)
def Sd27_24_oriC (zs : List Nat) : List Nat := capply dom_d27_24 Sd27_24_goalM (csel (ckeys Sd27_24_xsG Sd27_24_goalM zs) Sd27_24_netG) zs
def Sd27_24_ori (zs : List Nat) : List Nat := Sd27_24_oriP (Sd27_24_oriC zs)
theorem Sd27_24_ori_ok {u ys} (h : RunD dom_d27_24 Sd27_24_goalM u ys) : RunD dom_d27_24 Sd27_24_goalM u (Sd27_24_ori ys) :=
  pickMin_runD 0 (Sd27_24_oriC ys) (capply_runD (csel (ckeys Sd27_24_xsG Sd27_24_goalM ys) Sd27_24_netG) ys h) Sd27_24_symsG (Sd27_24_oriC ys) (hk 0 (Sd27_24_oriC ys)) Sd27_24_symsG_ok (capply_runD (csel (ckeys Sd27_24_xsG Sd27_24_goalM ys) Sd27_24_netG) ys h)
def Sd27_24_Z (s : Nat) := bar dom_d27_24 Sd27_24_goalM Sd27_24_pairsG Sd27_24_r1sG Sd27_24_r2sG Sd27_24_mpG Sd27_24_SD Sd27_24_SS Sd27_24_NN Sd27_24_htAt Sd27_24_idxH Sd27_24_ori 0 Sd27_24_pool6G Sd27_24_cutHitH s
theorem Sd27_24_z0 : ∀ i, 0 ≤ i → i < 0 → Sd27_24_Z 0 i = true := by omega
theorem Sd27_24_z1 : ∀ i, 0 ≤ i → i < 0 → Sd27_24_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_24_z2 : ∀ i, 0 ≤ i → i < 1 → Sd27_24_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd27_24_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_24_z3 : ∀ i, 0 ≤ i → i < 1 → Sd27_24_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd27_24_Z 3) 1 0 = true)
theorem Sd27_24_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd27_24_NN s, Sd27_24_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd27_24_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_24_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_24_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_24_z3 i (Nat.zero_le i) hi
def Sd27_24_RootG (s : Nat) : Bool :=
  scr dom_d27_24 Sd27_24_goalM s Sd27_24_pool6G Sd27_24_xsM || Sd27_24_cutHit s (Sd27_24_ori Sd27_24_xsM) || found Sd27_24_SS Sd27_24_NN Sd27_24_idx s (Sd27_24_ori Sd27_24_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_24_rootChecked : span Sd27_24_RootG 2 2 = true := by decide +kernel
theorem Sd27_24_proper_failG : ∀ zs ∈ Sd27_24_xsM.sublists, zs ≠ Sd27_24_xsM → unorientedCov Sd27_24_pairsG zs = false := by decide +kernel
theorem Sd27_24_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d27_24 Sd27_24_goalM s Sd27_24_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd27_24_rootChecked s hmin (by omega)
  unfold Sd27_24_RootG at hr
  rw [scr_no Sd27_24_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd27_24_cutHit_sound hcut (Sd27_24_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd27_24_SD_eq (by decide +kernel) Sd27_24_ori_ok Sd27_24_cutHitH_sound Sd27_24_checked s hs _ hf.1 (Run.perm hf.2 (Sd27_24_ori_ok h))
theorem Sd27_24_noCircuit : Lower dom_d27_24 roots_d27_24 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd27_24_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd27_24_proper_failG Sd27_24_noRunFull
theorem low_d27_24 : Lower dom_d27_24 roots_d27_24 goalT 4 := Sd27_24_noCircuit

def dom_d57_24 : Nat := (1426063360 * 18446744073709551616 + 1426063360)
set_option maxRecDepth 100000 in
def roots_d57_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_24 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30)]
theorem lowT_d57_24 : Lower dom_d27_24 roots_d27_24 (applyMoves isoMv_d57_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_24
theorem low_d57_24 : Lower dom_d57_24 roots_d57_24 goalT 4 :=
  lower_iso isoMv_d57_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_24

def dom_d89_24 : Nat := 6124895494649937920
set_option maxRecDepth 100000 in
def roots_d89_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d89_24 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62)]
theorem lowT_d89_24 : Lower dom_d27_24 roots_d27_24 (applyMoves isoMv_d89_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_24
theorem low_d89_24 : Lower dom_d89_24 roots_d89_24 goalT 4 :=
  lower_iso isoMv_d89_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d89_24

def dom_d25_24 : Nat := (6124895494649937920 * 18446744073709551616 + 6124895494649937920)
set_option maxRecDepth 100000 in
def roots_d25_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd25_24_pairsG : List (Nat × Nat) := [(26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (56, 58), (56, 60), (56, 120), (88, 90), (88, 92), (88, 120)]
set_option maxRecDepth 100000 in
def Sd25_24_r1sG : List Nat := [26, 26, 26, 28, 28, 28, 56, 56, 56, 88, 88, 88]
set_option maxRecDepth 100000 in
def Sd25_24_r2sG : List Nat := [30, 58, 90, 30, 60, 92, 58, 60, 120, 90, 92, 120]
def Sd25_24_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd25_24_pool6G : List Nat := []
def Sd25_24_xsM : List Nat := roots_d25_24.map (· &&& dom_d25_24)
def Sd25_24_goalM : Nat := goalT &&& dom_d25_24
def Sd25_24_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd25_24_dictT : Nat → List Nat
  | 0 => [(4899916395719950336 * 18446744073709551616 + 4899916395719950336), (6124895494566051840 * 18446744073709551616 + 6124895494566051840), (6124895494649937920 * 18446744073709551616 + 5764607524376412160), (6124895494649937920 * 18446744073709551616 + 6124895493223874560), (360287970273525760 * 18446744073709551616 + 360287970273525760), (1224979098929987584 * 18446744073709551616 + 1224979098929987584), (6124895493223874560 * 18446744073709551616 + 6124895493223874560), (6124895494649937920 * 18446744073709551616 + 0), (5764607524376412160 * 18446744073709551616 + 5764607524376412160), (6124895494649937920 * 18446744073709551616 + 6124895494566051840), 1426063360]
  | _ => []
def Sd25_24_wireAt (i : Nat) : Nat := (Sd25_24_dictT (i / 64)).getD (i % 64) 0
def Sd25_24_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd25_24_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 5, 6, 7], [0, 8, 6, 7, 9], [0, 8, 6, 2, 3], [10, 0, 8, 6, 7]]
  | _ => []
def Sd25_24_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 8, 6, 7], [0, 8, 6, 7, 3], [0, 8, 6, 7]]
  | _ => []
def Sd25_24_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 8, 6, 7]]
  | _ => []
def Sd25_24_stT : Nat → Nat → List (List Nat)
  | 3 => Sd25_24_stT_L3
  | 4 => Sd25_24_stT_L4
  | 5 => Sd25_24_stT_L5
  | 6 => Sd25_24_stT_L6
  | _ => fun _ => []
def Sd25_24_SS (s j : Nat) : List Nat := ((Sd25_24_stT s (j / 64)).getD (j % 64) []).map Sd25_24_wireAt
def Sd25_24_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_24_SS s j).map (fun w => (w, projBit Sd25_24_r1sG w, projBit Sd25_24_r2sG w))
theorem Sd25_24_SD_eq (s j : Nat) :
    Sd25_24_SD s j = (Sd25_24_SS s j).map (fun w => (w, projBit Sd25_24_r1sG w, projBit Sd25_24_r2sG w)) := rfl
def Sd25_24_htAt (s i : Nat) : Nat := hk 0 (Sd25_24_SS s i)
def Sd25_24_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd25_24_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_24_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 2]
  | _ => []
def Sd25_24_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3]
  | _ => []
def Sd25_24_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_24_btT : Nat → Nat → List Nat
  | 3 => Sd25_24_btT_L3
  | 4 => Sd25_24_btT_L4
  | 5 => Sd25_24_btT_L5
  | 6 => Sd25_24_btT_L6
  | _ => fun _ => []
def Sd25_24_btAt (s b : Nat) : Nat := (Sd25_24_btT s (b / 64)).getD (b % 64) 0
def Sd25_24_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd25_24_htAt s) (Sd25_24_NN s) h1 4 (Sd25_24_btAt s (h1 % Sd25_24_BM s))
def Sd25_24_idx (s : Nat) (zs : List Nat) : Nat := Sd25_24_idxH s (hk 0 zs)
def Sd25_24_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd25_24_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd25_24_cpT_L2 : Nat → List Nat
  | 0 => [74484302544896]
  | _ => []
def Sd25_24_cpT_L3 : Nat → List Nat
  | 0 => [31437059850241, 45875820953600, 71360285835265, 89297663426562]
  | _ => []
def Sd25_24_cpT_L4 : Nat → List Nat
  | 0 => [44098367979520, 13930452877313, 18973570695169, 28631995187200, 45542988972032, 30847996788738, 42816171474945, 11978594844672]
  | _ => []
def Sd25_24_cpT_L5 : Nat → List Nat
  | 0 => [34826132258817, 113857472495616]
  | _ => []
def Sd25_24_cpT : Nat → Nat → List Nat
  | 2 => Sd25_24_cpT_L2
  | 3 => Sd25_24_cpT_L3
  | 4 => Sd25_24_cpT_L4
  | 5 => Sd25_24_cpT_L5
  | _ => fun _ => []
def Sd25_24_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_24_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 4, 4]
  | _ => []
def Sd25_24_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 5, 7, 8]
  | _ => []
def Sd25_24_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd25_24_cbT : Nat → Nat → List Nat
  | 2 => Sd25_24_cbT_L2
  | 3 => Sd25_24_cbT_L3
  | 4 => Sd25_24_cbT_L4
  | 5 => Sd25_24_cbT_L5
  | _ => fun _ => []
def Sd25_24_cbAt (s b : Nat) : Nat := (Sd25_24_cbT s (b / 64)).getD (b % 64) 0
def Sd25_24_cpAt (s i : Nat) : Nat := (Sd25_24_cpT s (i / 64)).getD (i % 64) 0
def Sd25_24_cvAt (k : Nat) : Nat :=
  let e := (Sd25_24_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_24_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d27_24 roots_d27_24 4 s ws hint
  | 1 => checkCutEntry dom_d57_24 roots_d57_24 4 s ws hint
  | 2 => checkCutEntry dom_d89_24 roots_d89_24 4 s ws hint
  | _ => false
def Sd25_24_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd25_24_cpAt s) (fun k => Sd25_24_checkCutByIdx s ws (Sd25_24_cvAt k)) (h1 / Sd25_24_CM s) 12
    (Sd25_24_cbAt s (h1 % Sd25_24_CM s)) (Sd25_24_cbAt s (h1 % Sd25_24_CM s + 1))
def Sd25_24_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_24_cutHitH s (hk 0 ws) ws
theorem Sd25_24_cutHitH_sound {u ys} (h : Sd25_24_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_24 Sd25_24_goalM u ys := by
  unfold Sd25_24_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd25_24_checkCutByIdx u ys (Sd25_24_cvAt k) = true := hk1
  unfold Sd25_24_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d89_24 _ hc
  · contradiction
theorem Sd25_24_cutHit_sound {u ys} (h : Sd25_24_cutHit u ys = true) : ¬ RunD dom_d25_24 Sd25_24_goalM u ys := Sd25_24_cutHitH_sound h
def Sd25_24_symsG : List (List (Nat × Nat)) := []
theorem Sd25_24_symsG_ok : Sd25_24_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d25_24 == dom_d25_24) && (applyMoves ms Sd25_24_goalM == Sd25_24_goalM)) = true := by decide +kernel
def Sd25_24_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (2, 3, 18446744069414584320, 32), (0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd25_24_xsG : List Nat := [(4899916395719950336 * 18446744073709551616 + 4899916395719950336), (5764607524376412160 * 18446744073709551616 + 5764607524376412160), (6124895493223874560 * 18446744073709551616 + 6124895493223874560), (6124895494649937920 * 18446744073709551616 + 0)]
def Sd25_24_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd25_24_symsG cz (hk 0 cz)
def Sd25_24_oriC (zs : List Nat) : List Nat := capply dom_d25_24 Sd25_24_goalM (csel (ckeys Sd25_24_xsG Sd25_24_goalM zs) Sd25_24_netG) zs
def Sd25_24_ori (zs : List Nat) : List Nat := Sd25_24_oriP (Sd25_24_oriC zs)
theorem Sd25_24_ori_ok {u ys} (h : RunD dom_d25_24 Sd25_24_goalM u ys) : RunD dom_d25_24 Sd25_24_goalM u (Sd25_24_ori ys) :=
  pickMin_runD 0 (Sd25_24_oriC ys) (capply_runD (csel (ckeys Sd25_24_xsG Sd25_24_goalM ys) Sd25_24_netG) ys h) Sd25_24_symsG (Sd25_24_oriC ys) (hk 0 (Sd25_24_oriC ys)) Sd25_24_symsG_ok (capply_runD (csel (ckeys Sd25_24_xsG Sd25_24_goalM ys) Sd25_24_netG) ys h)
def Sd25_24_Z (s : Nat) := bar dom_d25_24 Sd25_24_goalM Sd25_24_pairsG Sd25_24_r1sG Sd25_24_r2sG Sd25_24_mpG Sd25_24_SD Sd25_24_SS Sd25_24_NN Sd25_24_htAt Sd25_24_idxH Sd25_24_ori 0 Sd25_24_pool6G Sd25_24_cutHitH s
theorem Sd25_24_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_24_Z 0 i = true := by omega
theorem Sd25_24_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_24_Z 1 i = true := by omega
theorem Sd25_24_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_24_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_24_z3 : ∀ i, 0 ≤ i → i < 1 → Sd25_24_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_24_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_24_z4 : ∀ i, 0 ≤ i → i < 4 → Sd25_24_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd25_24_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_24_z5 : ∀ i, 0 ≤ i → i < 3 → Sd25_24_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd25_24_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_24_z6 : ∀ i, 0 ≤ i → i < 1 → Sd25_24_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd25_24_Z 6) 1 0 = true)
theorem Sd25_24_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd25_24_NN s, Sd25_24_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_24_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_24_z6 i (Nat.zero_le i) hi
def Sd25_24_RootG (s : Nat) : Bool :=
  scr dom_d25_24 Sd25_24_goalM s Sd25_24_pool6G Sd25_24_xsM || Sd25_24_cutHit s (Sd25_24_ori Sd25_24_xsM) || found Sd25_24_SS Sd25_24_NN Sd25_24_idx s (Sd25_24_ori Sd25_24_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_24_rootChecked : span Sd25_24_RootG 4 3 = true := by decide +kernel
theorem Sd25_24_proper_failG : ∀ zs ∈ Sd25_24_xsM.sublists, zs ≠ Sd25_24_xsM → unorientedCov Sd25_24_pairsG zs = false := by decide +kernel
theorem Sd25_24_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d25_24 Sd25_24_goalM s Sd25_24_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_24_rootChecked s hmin (by omega)
  unfold Sd25_24_RootG at hr
  rw [scr_no Sd25_24_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_24_cutHit_sound hcut (Sd25_24_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_24_SD_eq (by decide +kernel) Sd25_24_ori_ok Sd25_24_cutHitH_sound Sd25_24_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_24_ori_ok h))
theorem Sd25_24_noCircuit : Lower dom_d25_24 roots_d25_24 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd25_24_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd25_24_proper_failG Sd25_24_noRunFull
theorem low_d25_24 : Lower dom_d25_24 roots_d25_24 goalT 7 := Sd25_24_noCircuit

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6124895494649937920 * 18446744073709551616 + 6124895494649937920), 14, 30)] (by decide +kernel) (by decide +kernel) low_d25_24

def dom_d27_25 : Nat := (2449958197859975168 * 18446744073709551616 + 2449958197859975168)
set_option maxRecDepth 100000 in
def roots_d27_25 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd27_25_pairsG : List (Nat × Nat) := [(29, 61), (29, 93), (57, 61), (57, 121), (89, 93), (89, 121)]
set_option maxRecDepth 100000 in
def Sd27_25_r1sG : List Nat := [29, 29, 57, 57, 89, 89]
set_option maxRecDepth 100000 in
def Sd27_25_r2sG : List Nat := [61, 93, 61, 121, 93, 121]
def Sd27_25_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd27_25_pool6G : List Nat := []
def Sd27_25_xsM : List Nat := roots_d27_25.map (· &&& dom_d27_25)
def Sd27_25_goalM : Nat := goalT &&& dom_d27_25
def Sd27_25_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd27_25_dictT : Nat → List Nat
  | 0 => [(2305843009750564864 * 18446744073709551616 + 2305843009750564864), (2449958197289549824 * 18446744073709551616 + 2449958197289549824), (2449958197859975168 * 18446744073709551616 + 0)]
  | _ => []
def Sd27_25_wireAt (i : Nat) : Nat := (Sd27_25_dictT (i / 64)).getD (i % 64) 0
def Sd27_25_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_25_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_25_stT : Nat → Nat → List (List Nat)
  | 2 => Sd27_25_stT_L2
  | 3 => Sd27_25_stT_L3
  | _ => fun _ => []
def Sd27_25_SS (s j : Nat) : List Nat := ((Sd27_25_stT s (j / 64)).getD (j % 64) []).map Sd27_25_wireAt
def Sd27_25_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd27_25_SS s j).map (fun w => (w, projBit Sd27_25_r1sG w, projBit Sd27_25_r2sG w))
theorem Sd27_25_SD_eq (s j : Nat) :
    Sd27_25_SD s j = (Sd27_25_SS s j).map (fun w => (w, projBit Sd27_25_r1sG w, projBit Sd27_25_r2sG w)) := rfl
def Sd27_25_htAt (s i : Nat) : Nat := hk 0 (Sd27_25_SS s i)
def Sd27_25_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd27_25_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_25_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_25_btT : Nat → Nat → List Nat
  | 2 => Sd27_25_btT_L2
  | 3 => Sd27_25_btT_L3
  | _ => fun _ => []
def Sd27_25_btAt (s b : Nat) : Nat := (Sd27_25_btT s (b / 64)).getD (b % 64) 0
def Sd27_25_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd27_25_htAt s) (Sd27_25_NN s) h1 4 (Sd27_25_btAt s (h1 % Sd27_25_BM s))
def Sd27_25_idx (s : Nat) (zs : List Nat) : Nat := Sd27_25_idxH s (hk 0 zs)
def Sd27_25_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd27_25_CM : Nat → Nat
  | _ => 1
def Sd27_25_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_25_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_25_cbAt (s b : Nat) : Nat := (Sd27_25_cbT s (b / 64)).getD (b % 64) 0
def Sd27_25_cpAt (s i : Nat) : Nat := (Sd27_25_cpT s (i / 64)).getD (i % 64) 0
def Sd27_25_cvAt (k : Nat) : Nat :=
  let e := (Sd27_25_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd27_25_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd27_25_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd27_25_cpAt s) (fun k => Sd27_25_checkCutByIdx s ws (Sd27_25_cvAt k)) (h1 / Sd27_25_CM s) 12
    (Sd27_25_cbAt s (h1 % Sd27_25_CM s)) (Sd27_25_cbAt s (h1 % Sd27_25_CM s + 1))
def Sd27_25_cutHit (s : Nat) (ws : List Nat) : Bool := Sd27_25_cutHitH s (hk 0 ws) ws
theorem Sd27_25_cutHitH_sound {u ys} (h : Sd27_25_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d27_25 Sd27_25_goalM u ys := by
  unfold Sd27_25_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd27_25_checkCutByIdx u ys (Sd27_25_cvAt k) = true := hk1
  unfold Sd27_25_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd27_25_cutHit_sound {u ys} (h : Sd27_25_cutHit u ys = true) : ¬ RunD dom_d27_25 Sd27_25_goalM u ys := Sd27_25_cutHitH_sound h
def Sd27_25_symsG : List (List (Nat × Nat)) := []
theorem Sd27_25_symsG_ok : Sd27_25_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d27_25 == dom_d27_25) && (applyMoves ms Sd27_25_goalM == Sd27_25_goalM)) = true := by decide +kernel
def Sd27_25_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28), (1, 2, 18446744069414584320, 32), (0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd27_25_xsG : List Nat := [(2305843009750564864 * 18446744073709551616 + 2305843009750564864), (2449958197289549824 * 18446744073709551616 + 2449958197289549824), (2449958197859975168 * 18446744073709551616 + 0)]
def Sd27_25_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd27_25_symsG cz (hk 0 cz)
def Sd27_25_oriC (zs : List Nat) : List Nat := capply dom_d27_25 Sd27_25_goalM (csel (ckeys Sd27_25_xsG Sd27_25_goalM zs) Sd27_25_netG) zs
def Sd27_25_ori (zs : List Nat) : List Nat := Sd27_25_oriP (Sd27_25_oriC zs)
theorem Sd27_25_ori_ok {u ys} (h : RunD dom_d27_25 Sd27_25_goalM u ys) : RunD dom_d27_25 Sd27_25_goalM u (Sd27_25_ori ys) :=
  pickMin_runD 0 (Sd27_25_oriC ys) (capply_runD (csel (ckeys Sd27_25_xsG Sd27_25_goalM ys) Sd27_25_netG) ys h) Sd27_25_symsG (Sd27_25_oriC ys) (hk 0 (Sd27_25_oriC ys)) Sd27_25_symsG_ok (capply_runD (csel (ckeys Sd27_25_xsG Sd27_25_goalM ys) Sd27_25_netG) ys h)
def Sd27_25_Z (s : Nat) := bar dom_d27_25 Sd27_25_goalM Sd27_25_pairsG Sd27_25_r1sG Sd27_25_r2sG Sd27_25_mpG Sd27_25_SD Sd27_25_SS Sd27_25_NN Sd27_25_htAt Sd27_25_idxH Sd27_25_ori 0 Sd27_25_pool6G Sd27_25_cutHitH s
theorem Sd27_25_z0 : ∀ i, 0 ≤ i → i < 0 → Sd27_25_Z 0 i = true := by omega
theorem Sd27_25_z1 : ∀ i, 0 ≤ i → i < 0 → Sd27_25_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_25_z2 : ∀ i, 0 ≤ i → i < 1 → Sd27_25_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd27_25_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_25_z3 : ∀ i, 0 ≤ i → i < 1 → Sd27_25_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd27_25_Z 3) 1 0 = true)
theorem Sd27_25_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd27_25_NN s, Sd27_25_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd27_25_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_25_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_25_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_25_z3 i (Nat.zero_le i) hi
def Sd27_25_RootG (s : Nat) : Bool :=
  scr dom_d27_25 Sd27_25_goalM s Sd27_25_pool6G Sd27_25_xsM || Sd27_25_cutHit s (Sd27_25_ori Sd27_25_xsM) || found Sd27_25_SS Sd27_25_NN Sd27_25_idx s (Sd27_25_ori Sd27_25_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_25_rootChecked : span Sd27_25_RootG 2 2 = true := by decide +kernel
theorem Sd27_25_proper_failG : ∀ zs ∈ Sd27_25_xsM.sublists, zs ≠ Sd27_25_xsM → unorientedCov Sd27_25_pairsG zs = false := by decide +kernel
theorem Sd27_25_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d27_25 Sd27_25_goalM s Sd27_25_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd27_25_rootChecked s hmin (by omega)
  unfold Sd27_25_RootG at hr
  rw [scr_no Sd27_25_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd27_25_cutHit_sound hcut (Sd27_25_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd27_25_SD_eq (by decide +kernel) Sd27_25_ori_ok Sd27_25_cutHitH_sound Sd27_25_checked s hs _ hf.1 (Run.perm hf.2 (Sd27_25_ori_ok h))
theorem Sd27_25_noCircuit : Lower dom_d27_25 roots_d27_25 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd27_25_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd27_25_proper_failG Sd27_25_noRunFull
theorem low_d27_25 : Lower dom_d27_25 roots_d27_25 goalT 4 := Sd27_25_noCircuit

def dom_d57_25 : Nat := (2852126720 * 18446744073709551616 + 2852126720)
set_option maxRecDepth 100000 in
def roots_d57_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_25 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30)]
theorem lowT_d57_25 : Lower dom_d27_25 roots_d27_25 (applyMoves isoMv_d57_25 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_25
theorem low_d57_25 : Lower dom_d57_25 roots_d57_25 goalT 4 :=
  lower_iso isoMv_d57_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_25

def dom_d89_25 : Nat := 12249790989299875840
set_option maxRecDepth 100000 in
def roots_d89_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d89_25 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62)]
theorem lowT_d89_25 : Lower dom_d27_25 roots_d27_25 (applyMoves isoMv_d89_25 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_25
theorem low_d89_25 : Lower dom_d89_25 roots_d89_25 goalT 4 :=
  lower_iso isoMv_d89_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d89_25

def dom_d25_25 : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
set_option maxRecDepth 100000 in
def roots_d25_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd25_25_pairsG : List (Nat × Nat) := [(27, 31), (27, 59), (27, 91), (29, 31), (29, 61), (29, 93), (57, 59), (57, 61), (57, 121), (89, 91), (89, 93), (89, 121)]
set_option maxRecDepth 100000 in
def Sd25_25_r1sG : List Nat := [27, 27, 27, 29, 29, 29, 57, 57, 57, 89, 89, 89]
set_option maxRecDepth 100000 in
def Sd25_25_r2sG : List Nat := [31, 59, 91, 31, 61, 93, 59, 61, 121, 91, 93, 121]
def Sd25_25_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd25_25_pool6G : List Nat := []
def Sd25_25_xsM : List Nat := roots_d25_25.map (· &&& dom_d25_25)
def Sd25_25_goalM : Nat := goalT &&& dom_d25_25
def Sd25_25_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd25_25_dictT : Nat → List Nat
  | 0 => [(9799832791439900672 * 18446744073709551616 + 9799832791439900672), (12249790989132103680 * 18446744073709551616 + 12249790989132103680), (12249790989299875840 * 18446744073709551616 + 11529215048752824320), (12249790989299875840 * 18446744073709551616 + 12249790986447749120), (11529215048752824320 * 18446744073709551616 + 11529215048752824320), (12249790986447749120 * 18446744073709551616 + 12249790986447749120), 2852126720, (12249790989299875840 * 18446744073709551616 + 0), (720575940547051520 * 18446744073709551616 + 720575940547051520), (2449958197859975168 * 18446744073709551616 + 2449958197859975168), (12249790989299875840 * 18446744073709551616 + 12249790989132103680)]
  | _ => []
def Sd25_25_wireAt (i : Nat) : Nat := (Sd25_25_dictT (i / 64)).getD (i % 64) 0
def Sd25_25_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd25_25_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [6, 0, 4, 5, 7], [8, 9, 5, 7], [0, 4, 5, 7, 10]]
  | _ => []
def Sd25_25_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7, 3], [9, 4, 5, 7], [0, 4, 5, 7]]
  | _ => []
def Sd25_25_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7]]
  | _ => []
def Sd25_25_stT : Nat → Nat → List (List Nat)
  | 3 => Sd25_25_stT_L3
  | 4 => Sd25_25_stT_L4
  | 5 => Sd25_25_stT_L5
  | 6 => Sd25_25_stT_L6
  | _ => fun _ => []
def Sd25_25_SS (s j : Nat) : List Nat := ((Sd25_25_stT s (j / 64)).getD (j % 64) []).map Sd25_25_wireAt
def Sd25_25_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_25_SS s j).map (fun w => (w, projBit Sd25_25_r1sG w, projBit Sd25_25_r2sG w))
theorem Sd25_25_SD_eq (s j : Nat) :
    Sd25_25_SD s j = (Sd25_25_SS s j).map (fun w => (w, projBit Sd25_25_r1sG w, projBit Sd25_25_r2sG w)) := rfl
def Sd25_25_htAt (s i : Nat) : Nat := hk 0 (Sd25_25_SS s i)
def Sd25_25_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd25_25_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_25_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 3, 3]
  | _ => []
def Sd25_25_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3]
  | _ => []
def Sd25_25_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_25_btT : Nat → Nat → List Nat
  | 3 => Sd25_25_btT_L3
  | 4 => Sd25_25_btT_L4
  | 5 => Sd25_25_btT_L5
  | 6 => Sd25_25_btT_L6
  | _ => fun _ => []
def Sd25_25_btAt (s b : Nat) : Nat := (Sd25_25_btT s (b / 64)).getD (b % 64) 0
def Sd25_25_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd25_25_htAt s) (Sd25_25_NN s) h1 4 (Sd25_25_btAt s (h1 % Sd25_25_BM s))
def Sd25_25_idx (s : Nat) (zs : List Nat) : Nat := Sd25_25_idxH s (hk 0 zs)
def Sd25_25_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd25_25_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd25_25_cpT_L2 : Nat → List Nat
  | 0 => [170397748428800]
  | _ => []
def Sd25_25_cpT_L3 : Nat → List Nat
  | 0 => [5826585559041, 14018520416256, 44990450696194, 27789179748354]
  | _ => []
def Sd25_25_cpT_L4 : Nat → List Nat
  | 0 => [1944384045056, 41053059743744, 19551901319168, 53080970559490, 15342221524992, 16673507835906, 46393109118977, 54562525478914]
  | _ => []
def Sd25_25_cpT_L5 : Nat → List Nat
  | 0 => [4860960112640, 136406313795586]
  | _ => []
def Sd25_25_cpT : Nat → Nat → List Nat
  | 2 => Sd25_25_cpT_L2
  | 3 => Sd25_25_cpT_L3
  | 4 => Sd25_25_cpT_L4
  | 5 => Sd25_25_cpT_L5
  | _ => fun _ => []
def Sd25_25_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_25_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd25_25_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 8, 8]
  | _ => []
def Sd25_25_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd25_25_cbT : Nat → Nat → List Nat
  | 2 => Sd25_25_cbT_L2
  | 3 => Sd25_25_cbT_L3
  | 4 => Sd25_25_cbT_L4
  | 5 => Sd25_25_cbT_L5
  | _ => fun _ => []
def Sd25_25_cbAt (s b : Nat) : Nat := (Sd25_25_cbT s (b / 64)).getD (b % 64) 0
def Sd25_25_cpAt (s i : Nat) : Nat := (Sd25_25_cpT s (i / 64)).getD (i % 64) 0
def Sd25_25_cvAt (k : Nat) : Nat :=
  let e := (Sd25_25_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_25_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d27_25 roots_d27_25 4 s ws hint
  | 1 => checkCutEntry dom_d57_25 roots_d57_25 4 s ws hint
  | 2 => checkCutEntry dom_d89_25 roots_d89_25 4 s ws hint
  | _ => false
def Sd25_25_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd25_25_cpAt s) (fun k => Sd25_25_checkCutByIdx s ws (Sd25_25_cvAt k)) (h1 / Sd25_25_CM s) 12
    (Sd25_25_cbAt s (h1 % Sd25_25_CM s)) (Sd25_25_cbAt s (h1 % Sd25_25_CM s + 1))
def Sd25_25_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_25_cutHitH s (hk 0 ws) ws
theorem Sd25_25_cutHitH_sound {u ys} (h : Sd25_25_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_25 Sd25_25_goalM u ys := by
  unfold Sd25_25_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd25_25_checkCutByIdx u ys (Sd25_25_cvAt k) = true := hk1
  unfold Sd25_25_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d89_25 _ hc
  · contradiction
theorem Sd25_25_cutHit_sound {u ys} (h : Sd25_25_cutHit u ys = true) : ¬ RunD dom_d25_25 Sd25_25_goalM u ys := Sd25_25_cutHitH_sound h
def Sd25_25_symsG : List (List (Nat × Nat)) := []
theorem Sd25_25_symsG_ok : Sd25_25_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d25_25 == dom_d25_25) && (applyMoves ms Sd25_25_goalM == Sd25_25_goalM)) = true := by decide +kernel
def Sd25_25_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (2, 3, 18446744069414584320, 32), (0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd25_25_xsG : List Nat := [(9799832791439900672 * 18446744073709551616 + 9799832791439900672), (11529215048752824320 * 18446744073709551616 + 11529215048752824320), (12249790986447749120 * 18446744073709551616 + 12249790986447749120), (12249790989299875840 * 18446744073709551616 + 0)]
def Sd25_25_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd25_25_symsG cz (hk 0 cz)
def Sd25_25_oriC (zs : List Nat) : List Nat := capply dom_d25_25 Sd25_25_goalM (csel (ckeys Sd25_25_xsG Sd25_25_goalM zs) Sd25_25_netG) zs
def Sd25_25_ori (zs : List Nat) : List Nat := Sd25_25_oriP (Sd25_25_oriC zs)
theorem Sd25_25_ori_ok {u ys} (h : RunD dom_d25_25 Sd25_25_goalM u ys) : RunD dom_d25_25 Sd25_25_goalM u (Sd25_25_ori ys) :=
  pickMin_runD 0 (Sd25_25_oriC ys) (capply_runD (csel (ckeys Sd25_25_xsG Sd25_25_goalM ys) Sd25_25_netG) ys h) Sd25_25_symsG (Sd25_25_oriC ys) (hk 0 (Sd25_25_oriC ys)) Sd25_25_symsG_ok (capply_runD (csel (ckeys Sd25_25_xsG Sd25_25_goalM ys) Sd25_25_netG) ys h)
def Sd25_25_Z (s : Nat) := bar dom_d25_25 Sd25_25_goalM Sd25_25_pairsG Sd25_25_r1sG Sd25_25_r2sG Sd25_25_mpG Sd25_25_SD Sd25_25_SS Sd25_25_NN Sd25_25_htAt Sd25_25_idxH Sd25_25_ori 0 Sd25_25_pool6G Sd25_25_cutHitH s
theorem Sd25_25_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_25_Z 0 i = true := by omega
theorem Sd25_25_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_25_Z 1 i = true := by omega
theorem Sd25_25_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_25_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_25_z3 : ∀ i, 0 ≤ i → i < 1 → Sd25_25_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_25_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_25_z4 : ∀ i, 0 ≤ i → i < 4 → Sd25_25_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd25_25_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_25_z5 : ∀ i, 0 ≤ i → i < 3 → Sd25_25_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd25_25_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_25_z6 : ∀ i, 0 ≤ i → i < 1 → Sd25_25_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd25_25_Z 6) 1 0 = true)
theorem Sd25_25_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd25_25_NN s, Sd25_25_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_25_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_25_z6 i (Nat.zero_le i) hi
def Sd25_25_RootG (s : Nat) : Bool :=
  scr dom_d25_25 Sd25_25_goalM s Sd25_25_pool6G Sd25_25_xsM || Sd25_25_cutHit s (Sd25_25_ori Sd25_25_xsM) || found Sd25_25_SS Sd25_25_NN Sd25_25_idx s (Sd25_25_ori Sd25_25_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_25_rootChecked : span Sd25_25_RootG 4 3 = true := by decide +kernel
theorem Sd25_25_proper_failG : ∀ zs ∈ Sd25_25_xsM.sublists, zs ≠ Sd25_25_xsM → unorientedCov Sd25_25_pairsG zs = false := by decide +kernel
theorem Sd25_25_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d25_25 Sd25_25_goalM s Sd25_25_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_25_rootChecked s hmin (by omega)
  unfold Sd25_25_RootG at hr
  rw [scr_no Sd25_25_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_25_cutHit_sound hcut (Sd25_25_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_25_SD_eq (by decide +kernel) Sd25_25_ori_ok Sd25_25_cutHitH_sound Sd25_25_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_25_ori_ok h))
theorem Sd25_25_noCircuit : Lower dom_d25_25 roots_d25_25 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd25_25_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd25_25_proper_failG Sd25_25_noRunFull
theorem low_d25_25 : Lower dom_d25_25 roots_d25_25 goalT 7 := Sd25_25_noCircuit

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249790989299875840 * 18446744073709551616 + 12249790989299875840), 15, 31)] (by decide +kernel) (by decide +kernel) low_d25_25

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_10 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d15_10 : Lower dom_d27_24 roots_d27_24 (applyMoves isoMv_d15_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_24
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  lower_iso isoMv_d15_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_10

def dom_d13_8 : Nat := (360293467831665920 * 18446744073709551616 + 360293467831665920)
set_option maxRecDepth 100000 in
def roots_d13_8 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_8 : Lower dom_d13_8 roots_d13_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774265332736 * 18446744073709551616 + 288234774265332736), 56, 58)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d29_25 : Nat := (720575940547051520 * 18446744073709551616 + 720575940547051520)
set_option maxRecDepth 100000 in
def roots_d29_25 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_25 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d29_25 : Lower dom_d27_25 roots_d27_25 (applyMoves isoMv_d29_25 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_25
theorem low_d29_25 : Lower dom_d29_25 roots_d29_25 goalT 4 :=
  lower_iso isoMv_d29_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_25

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720575940547051520 * 18446744073709551616 + 720575940547051520), 75, 91)] (by decide +kernel) (by decide +kernel) low_d29_25

def dom_d14_10 : Nat := (864704322795998208 * 18446744073709551616 + 864704322795998208)
set_option maxRecDepth 100000 in
def roots_d14_10 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d14_10 : Lower dom_d14_10 roots_d14_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 42, 43)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d29_24 : Nat := (360287970273525760 * 18446744073709551616 + 360287970273525760)
set_option maxRecDepth 100000 in
def roots_d29_24 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_24 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d29_24 : Lower dom_d27_24 roots_d27_24 (applyMoves isoMv_d29_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_24
theorem low_d29_24 : Lower dom_d29_24 roots_d29_24 goalT 4 :=
  lower_iso isoMv_d29_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_24

def dom_d12_8 : Nat := (1080880403494997760 * 18446744073709551616 + 1080880403494997760)
set_option maxRecDepth 100000 in
def roots_d12_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd12_8_pairsG : List (Nat × Nat) := [(11, 43), (26, 58), (26, 90), (27, 59), (27, 91), (40, 104), (41, 43), (41, 105), (42, 43), (42, 58), (42, 106), (56, 58), (56, 120), (57, 59), (57, 121), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (88, 90), (88, 120), (89, 91), (89, 121)]
set_option maxRecDepth 100000 in
def Sd12_8_r1sG : List Nat := [11, 26, 26, 27, 27, 40, 41, 41, 42, 42, 42, 56, 56, 57, 57, 72, 73, 74, 74, 75, 75, 88, 88, 89, 89]
set_option maxRecDepth 100000 in
def Sd12_8_r2sG : List Nat := [43, 58, 90, 59, 91, 104, 43, 105, 43, 58, 106, 58, 120, 59, 121, 104, 105, 90, 106, 91, 107, 90, 120, 91, 121]
def Sd12_8_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd12_8_pool6G : List Nat := []
def Sd12_8_xsM : List Nat := roots_d12_8.map (· &&& dom_d12_8)
def Sd12_8_goalM : Nat := goalT &&& dom_d12_8
def Sd12_8_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd12_8_dictT : Nat → List Nat
  | 0 => [(720586935663331840 * 18446744073709551616 + 720586935663331840), (864704322795998208 * 18446744073709551616 + 864704322594668544), (1080863910820577280 * 18446744073709551616 + 1080863910820577280), (1080880403243335680 * 18446744073709551616 + 0), (864704322795998208 * 18446744073709551616 + 864704322795998208), (1080880403494997760 * 18446744073709551616 + 1080880403243335680), (1080880403243335680 * 18446744073709551616 + 1080880403243335680), (1080880403494997760 * 18446744073709551616 + 0), (1080863910820577280 * 18446744073709551616 + 1080863910568919040), 1080880403494997760, (251662080 * 18446744073709551616 + 251662080)]
  | _ => []
def Sd12_8_wireAt (i : Nat) : Nat := (Sd12_8_dictT (i / 64)).getD (i % 64) 0
def Sd12_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd12_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 2, 3, 5], [0, 1, 2, 6, 7], [0, 4, 8, 6, 7]]
  | _ => []
def Sd12_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 4, 2, 6, 7], [9, 0, 4, 2, 6], [0, 4, 2, 6, 7, 5], [10, 0, 4, 2, 6, 7], [10, 0, 4, 2, 7], [0, 4, 2, 3, 6, 7]]
  | _ => []
def Sd12_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 2, 6, 7]]
  | _ => []
def Sd12_8_stT : Nat → Nat → List (List Nat)
  | 3 => Sd12_8_stT_L3
  | 4 => Sd12_8_stT_L4
  | 5 => Sd12_8_stT_L5
  | 6 => Sd12_8_stT_L6
  | _ => fun _ => []
def Sd12_8_SS (s j : Nat) : List Nat := ((Sd12_8_stT s (j / 64)).getD (j % 64) []).map Sd12_8_wireAt
def Sd12_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_8_SS s j).map (fun w => (w, projBit Sd12_8_r1sG w, projBit Sd12_8_r2sG w))
theorem Sd12_8_SD_eq (s j : Nat) :
    Sd12_8_SD s j = (Sd12_8_SS s j).map (fun w => (w, projBit Sd12_8_r1sG w, projBit Sd12_8_r2sG w)) := rfl
def Sd12_8_htAt (s i : Nat) : Nat := hk 0 (Sd12_8_SS s i)
def Sd12_8_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd12_8_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd12_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2]
  | _ => []
def Sd12_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 2, 3, 5, 5]
  | _ => []
def Sd12_8_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_8_btT : Nat → Nat → List Nat
  | 3 => Sd12_8_btT_L3
  | 4 => Sd12_8_btT_L4
  | 5 => Sd12_8_btT_L5
  | 6 => Sd12_8_btT_L6
  | _ => fun _ => []
def Sd12_8_btAt (s b : Nat) : Nat := (Sd12_8_btT s (b / 64)).getD (b % 64) 0
def Sd12_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd12_8_htAt s) (Sd12_8_NN s) h1 4 (Sd12_8_btAt s (h1 % Sd12_8_BM s))
def Sd12_8_idx (s : Nat) (zs : List Nat) : Nat := Sd12_8_idxH s (hk 0 zs)
def Sd12_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd12_8_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd12_8_cpT_L4 : Nat → List Nat
  | 0 => [66761880240129, 63076205658113, 17491783188480, 32746750017537, 41389798129666, 53034311745539, 61155617013762]
  | _ => []
def Sd12_8_cpT_L5 : Nat → List Nat
  | 0 => [13933037748226, 15283336380416, 4708045553667, 6287105523713, 9978205962241, 6343396163587, 13747607830529, 2332273737729, 11984888594435, 15060835368960, 16854934552578, 9792776044545, 14106846494720, 14568480243715, 8370941722627, 12900102766593, 15753030008833, 205496909825, 2003480477696, 4121468141568, 15976545386499, 603257372675, 5140863123459, 12137568665601, 4649060990977, 16365587922944, 694229204993, 8186687455233, 16527875571715, 4462439301121]
  | _ => []
def Sd12_8_cpT : Nat → Nat → List Nat
  | 4 => Sd12_8_cpT_L4
  | 5 => Sd12_8_cpT_L5
  | _ => fun _ => []
def Sd12_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 7]
  | _ => []
def Sd12_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 5, 7, 11, 14, 16, 17, 21, 24, 24, 26, 26, 29, 30]
  | _ => []
def Sd12_8_cbT : Nat → Nat → List Nat
  | 4 => Sd12_8_cbT_L4
  | 5 => Sd12_8_cbT_L5
  | _ => fun _ => []
def Sd12_8_cbAt (s b : Nat) : Nat := (Sd12_8_cbT s (b / 64)).getD (b % 64) 0
def Sd12_8_cpAt (s i : Nat) : Nat := (Sd12_8_cpT s (i / 64)).getD (i % 64) 0
def Sd12_8_cvAt (k : Nat) : Nat :=
  let e := (Sd12_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_8 roots_d13_8 5 s ws hint
  | 1 => checkCutEntry dom_d13_9 roots_d13_9 5 s ws hint
  | 2 => checkCutEntry dom_d14_10 roots_d14_10 5 s ws hint
  | 3 => checkCutEntry dom_d29_24 roots_d29_24 4 s ws hint
  | _ => false
def Sd12_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd12_8_cpAt s) (fun k => Sd12_8_checkCutByIdx s ws (Sd12_8_cvAt k)) (h1 / Sd12_8_CM s) 12
    (Sd12_8_cbAt s (h1 % Sd12_8_CM s)) (Sd12_8_cbAt s (h1 % Sd12_8_CM s + 1))
def Sd12_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_8_cutHitH s (hk 0 ws) ws
theorem Sd12_8_cutHitH_sound {u ys} (h : Sd12_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_8 Sd12_8_goalM u ys := by
  unfold Sd12_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd12_8_checkCutByIdx u ys (Sd12_8_cvAt k) = true := hk1
  unfold Sd12_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_24 _ hc
  · contradiction
theorem Sd12_8_cutHit_sound {u ys} (h : Sd12_8_cutHit u ys = true) : ¬ RunD dom_d12_8 Sd12_8_goalM u ys := Sd12_8_cutHitH_sound h
def Sd12_8_symsG : List (List (Nat × Nat)) := []
theorem Sd12_8_symsG_ok : Sd12_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d12_8 == dom_d12_8) && (applyMoves ms Sd12_8_goalM == Sd12_8_goalM)) = true := by decide +kernel
def Sd12_8_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd12_8_xsG : List Nat := []
def Sd12_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd12_8_symsG cz (hk 0 cz)
def Sd12_8_oriC (zs : List Nat) : List Nat := capply dom_d12_8 Sd12_8_goalM (csel (ckeys Sd12_8_xsG Sd12_8_goalM zs) Sd12_8_netG) zs
def Sd12_8_ori (zs : List Nat) : List Nat := Sd12_8_oriP (Sd12_8_oriC zs)
theorem Sd12_8_ori_ok {u ys} (h : RunD dom_d12_8 Sd12_8_goalM u ys) : RunD dom_d12_8 Sd12_8_goalM u (Sd12_8_ori ys) :=
  pickMin_runD 0 (Sd12_8_oriC ys) (capply_runD (csel (ckeys Sd12_8_xsG Sd12_8_goalM ys) Sd12_8_netG) ys h) Sd12_8_symsG (Sd12_8_oriC ys) (hk 0 (Sd12_8_oriC ys)) Sd12_8_symsG_ok (capply_runD (csel (ckeys Sd12_8_xsG Sd12_8_goalM ys) Sd12_8_netG) ys h)
def Sd12_8_Z (s : Nat) := bar dom_d12_8 Sd12_8_goalM Sd12_8_pairsG Sd12_8_r1sG Sd12_8_r2sG Sd12_8_mpG Sd12_8_SD Sd12_8_SS Sd12_8_NN Sd12_8_htAt Sd12_8_idxH Sd12_8_ori 0 Sd12_8_pool6G Sd12_8_cutHitH s
theorem Sd12_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 0 i = true := by omega
theorem Sd12_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 1 i = true := by omega
theorem Sd12_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd12_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd12_8_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_z4 : ∀ i, 0 ≤ i → i < 3 → Sd12_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd12_8_Z 4) 3 0 = true)
theorem Sd12_8_z5_0 : span (Sd12_8_Z 5) 4 0 = true := by decide +kernel
theorem Sd12_8_z5_1 : span (Sd12_8_Z 5) 2 4 = true := by decide +kernel
theorem Sd12_8_z5 : ∀ i, 0 ≤ i → i < 6 → Sd12_8_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd12_8_z5_0 i (by omega) (by omega) else span_ok Sd12_8_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_z6 : ∀ i, 0 ≤ i → i < 1 → Sd12_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd12_8_Z 6) 1 0 = true)
theorem Sd12_8_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd12_8_NN s, Sd12_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_8_z6 i (Nat.zero_le i) hi
def Sd12_8_RootG (s : Nat) : Bool :=
  scr dom_d12_8 Sd12_8_goalM s Sd12_8_pool6G Sd12_8_xsM || Sd12_8_cutHit s (Sd12_8_ori Sd12_8_xsM) || found Sd12_8_SS Sd12_8_NN Sd12_8_idx s (Sd12_8_ori Sd12_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_8_rootChecked : span Sd12_8_RootG 3 4 = true := by decide +kernel
theorem Sd12_8_proper_failG : ∀ zs ∈ Sd12_8_xsM.sublists, zs ≠ Sd12_8_xsM → unorientedCov Sd12_8_pairsG zs = false := by decide +kernel
theorem Sd12_8_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d12_8 Sd12_8_goalM s Sd12_8_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_8_rootChecked s hmin (by omega)
  unfold Sd12_8_RootG at hr
  rw [scr_no Sd12_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_8_cutHit_sound hcut (Sd12_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_8_SD_eq (by decide +kernel) Sd12_8_ori_ok Sd12_8_cutHitH_sound Sd12_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_8_ori_ok h))
theorem Sd12_8_noCircuit : Lower dom_d12_8 roots_d12_8 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd12_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd12_8_proper_failG Sd12_8_noRunFull
theorem low_d12_8 : Lower dom_d12_8 roots_d12_8 goalT 7 := Sd12_8_noCircuit

def dom_d72_8 : Nat := 18374966859414961920
set_option maxRecDepth 100000 in
def roots_d72_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d72_8 : List (Nat × Nat) := [(17361641481138401520, 60)]
theorem lowT_d72_8 : Lower dom_d12_8 roots_d12_8 (applyMoves isoMv_d72_8 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d12_8
theorem low_d72_8 : Lower dom_d72_8 roots_d72_8 goalT 7 :=
  lower_iso isoMv_d72_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d72_8

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224979098929987584 * 18446744073709551616 + 1224979098929987584), 76, 92)] (by decide +kernel) (by decide +kernel) low_d27_24

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 26, 30)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d10_10 : Nat := (14699973487531969536 * 18446744073709551616 + 14699973487531969536)
set_option maxRecDepth 100000 in
def roots_d10_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_10 : Lower dom_d10_10 roots_d10_10 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 42, 43)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d75_10 : Nat := 4899991162510656512
set_option maxRecDepth 100000 in
def roots_d75_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_10 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62)]
theorem lowT_d75_10 : Lower dom_d27_24 roots_d27_24 (applyMoves isoMv_d75_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_24
theorem low_d75_10 : Lower dom_d75_10 roots_d75_10 goalT 4 :=
  lower_iso isoMv_d75_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_10

def dom_d74_10 : Nat := 14699973487531969536
set_option maxRecDepth 100000 in
def roots_d74_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_10 : Lower dom_d74_10 roots_d74_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9799982325021313024, 42, 43)] (by decide +kernel) (by decide +kernel) low_d75_10

def dom_d41_8 : Nat := (1426085120 * 18446744073709551616 + 1426085120)
set_option maxRecDepth 100000 in
def roots_d41_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_8 : Lower dom_d41_8 roots_d41_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1426063360 * 18446744073709551616 + 1426063360), 14, 30)] (by decide +kernel) (by decide +kernel) low_d57_24

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd8_8_pairsG : List (Nat × Nat) := [(11, 43), (12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
set_option maxRecDepth 100000 in
def Sd8_8_r1sG : List Nat := [11, 12, 13, 14, 14, 15, 15, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 40, 40, 41, 41, 41, 42, 42, 42, 42, 56, 56, 56, 57, 57, 57, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 88, 88, 88, 89, 89, 89]
set_option maxRecDepth 100000 in
def Sd8_8_r2sG : List Nat := [43, 44, 45, 30, 46, 31, 47, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 44, 104, 43, 45, 105, 43, 46, 58, 106, 58, 60, 120, 59, 61, 121, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 90, 92, 120, 91, 93, 121]
def Sd8_8_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd8_8_pool6G : List Nat := []
def Sd8_8_xsM : List Nat := roots_d8_8.map (· &&& dom_d8_8)
def Sd8_8_goalM : Nat := goalT &&& dom_d8_8
def Sd8_8_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 27
  | 7 => 36
  | 8 => 10
  | 9 => 1
  | _ => 0
def Sd8_8_dictT : Nat → List Nat
  | 0 => [(12249977906276641280 * 18446744073709551616 + 12249977906276641280), (14699973487531969536 * 18446744073709551616 + 14699973487531969536), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (18374966859364564992 * 18446744073709551616 + 18374966859364564992), (18374966859414961920 * 18446744073709551616 + 18158513697557839872), (18374686483949813760 * 18446744073709551616 + 14699749187159851008), (18374950366488883200 * 18446744073709551616 + 18158777584375099392), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (18374966859414961920 * 18446744073709551616 + 0), (18374686483949813760 * 18446744073709551616 + 18158513701584371712), (14699973487531969536 * 18446744073709551616 + 14699973487330639872), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18374966855136706560 * 18446744073709551616 + 17294086451893370880), (18158513697557839872 * 18446744073709551616 + 18158513697557839872), (18374686483949813760 * 18446744073709551616 + 18374686483698155520), (4278255360 * 18446744073709551616 + 4278255360), (18374966859414961920 * 18446744073709551616 + 18374966859163299840), (18374966859414961920 * 18446744073709551616 + 17294086455919964160), (18374966859414896640 * 18446744073709551616 + 18374966858559258624), (18374966859414961920 * 18446744073709551616 + 18374966855136706560), (280375465148160 * 18446744073709551616 + 3675217672255110912), (18158790778514632704 * 18446744073709551616 + 18158790778514632704), 18374966859414961920, (1080880403494997760 * 18446744073709551616 + 1080880403494997760), (18374966859163299840 * 18446744073709551616 + 18374966859163299840), (18374686479671623680 * 18446744073709551616 + 14699749183737298944), (216176080900329216 * 18446744073709551616 + 216176080900329216), (18374966855136706560 * 18446744073709551616 + 18374966855388368640), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (4278255360 * 18446744073709551616 + 4026593280), 251662080, (17294086455919964160 * 18446744073709551616 + 17294086456171626240), (4227922944 * 18446744073709551616 + 4227922944), (216453157629263616 * 18446744073709551616 + 216453157629263616), (18374966859414961920 * 18446744073709551616 + 18158790778514632704), (3422604288 * 18446744073709551616 + 3422604288), (18374966859414961920 * 18446744073709551616 + 14699973487531969536), 1080880403494997760, (14699973484109365248 * 18446744073709551616 + 14699973484109365248), (14699973487531969536 * 18446744073709551616 + 13835269164735971328), 4278255360, (14699749183737298944 * 18446744073709551616 + 14699749183737298944), (18374966858559310848 * 18446744073709551616 + 18374966858559310848), (14699973487531969536 * 18446744073709551616 + 14699973484109365248)]
  | _ => []
def Sd8_8_wireAt (i : Nat) : Nat := (Sd8_8_dictT (i / 64)).getD (i % 64) 0
def Sd8_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd8_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7, 8], [0, 1, 2, 9, 7, 8], [0, 10, 2, 11, 12, 8], [0, 1, 2, 13, 3, 8], [0, 10, 2, 14, 7, 8]]
  | _ => []
def Sd8_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[15, 0, 1, 2, 5, 7, 8], [0, 1, 2, 11, 12, 8, 16], [0, 10, 2, 11, 7, 8, 17], [0, 1, 2, 5, 7, 18, 8], [0, 1, 2, 14, 7, 8, 17], [0, 1, 2, 14, 7, 8], [0, 1, 2, 14, 7, 8, 19], [0, 10, 2, 11, 7, 8, 19], [0, 1, 2, 11, 12, 17, 19], [20, 0, 1, 2, 5, 7, 8], [0, 1, 21, 11, 7, 8, 17], [22, 15, 23, 0, 1, 11], [0, 1, 11, 7, 24, 17, 19], [0, 10, 2, 11, 7, 8, 16], [0, 1, 2, 25, 5, 7, 8], [0, 1, 2, 14, 7, 8, 16], [26, 0, 1, 2, 11, 7, 8], [0, 1, 2, 11, 7, 27, 8], [22, 15, 28, 0, 2, 11], [15, 0, 1, 2, 5, 8], [29, 0, 1, 2, 11, 7, 8], [30, 0, 1, 2, 11, 7, 8], [22, 23, 28, 0, 11, 7], [0, 1, 2, 31, 11, 7, 8], [32, 0, 1, 2, 11, 7, 8], [33, 0, 1, 2, 7, 8], [0, 1, 2, 11, 7, 8, 34]]
  | _ => []
def Sd8_8_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 11, 7, 17, 19], [0, 1, 2, 11, 7, 24, 8, 19], [35, 15, 0, 1, 2, 11, 8], [0, 1, 2, 21, 11, 7, 8], [15, 0, 1, 2, 11, 7, 8, 36], [15, 28, 0, 2, 11, 8], [15, 28, 0, 1, 2, 11, 8], [22, 15, 0, 1, 2, 11], [37, 0, 1, 2, 11, 7, 8, 17], [22, 0, 38, 1, 2, 11, 7], [0, 39, 1, 2, 11, 7, 8, 17], [23, 0, 1, 11, 7, 8, 19], [22, 15, 0, 1, 2, 11, 7], [40, 0, 1, 2, 11, 7, 8], [28, 0, 2, 11, 7, 8, 19], [37, 0, 1, 2, 11, 7, 8], [15, 0, 1, 2, 11, 7, 8, 17], [0, 41, 38, 1, 2, 11, 7, 8], [15, 0, 1, 2, 11, 42, 8], [0, 1, 2, 11, 7, 8, 16], [40, 0, 1, 2, 11, 7, 8, 19], [22, 23, 0, 1, 11, 7], [0, 1, 2, 11, 12, 7, 8, 17], [15, 0, 1, 2, 11, 8, 17], [15, 0, 1, 2, 11, 8, 19], [0, 43, 1, 2, 11, 7, 8, 19], [22, 28, 0, 2, 11, 7], [0, 38, 1, 2, 11, 7, 8, 17], [0, 1, 2, 5, 7, 8], [15, 0, 1, 2, 11, 8, 36], [15, 28, 0, 2, 11, 7, 8], [0, 1, 2, 11, 7, 8, 17, 16], [15, 28, 0, 1, 2, 11, 7, 8], [0, 1, 2, 11, 7, 8, 19, 16], [0, 38, 2, 11, 42, 8], [28, 0, 2, 11, 7, 8, 17]]
  | _ => []
def Sd8_8_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 11, 7, 8, 36], [0, 1, 2, 11, 7, 42, 8], [15, 0, 1, 2, 11, 7, 8], [28, 0, 1, 2, 11, 7, 8], [22, 0, 1, 2, 11, 7], [0, 1, 2, 11, 7, 8, 17], [15, 0, 1, 2, 11, 8], [0, 38, 1, 2, 11, 7, 8], [0, 1, 2, 11, 7, 8, 19], [28, 0, 2, 11, 7, 8]]
  | _ => []
def Sd8_8_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 11, 7, 8]]
  | _ => []
def Sd8_8_stT : Nat → Nat → List (List Nat)
  | 4 => Sd8_8_stT_L4
  | 5 => Sd8_8_stT_L5
  | 6 => Sd8_8_stT_L6
  | 7 => Sd8_8_stT_L7
  | 8 => Sd8_8_stT_L8
  | 9 => Sd8_8_stT_L9
  | _ => fun _ => []
def Sd8_8_SS (s j : Nat) : List Nat := ((Sd8_8_stT s (j / 64)).getD (j % 64) []).map Sd8_8_wireAt
def Sd8_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w))
theorem Sd8_8_SD_eq (s j : Nat) :
    Sd8_8_SD s j = (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w)) := rfl
def Sd8_8_htAt (s i : Nat) : Nat := hk 0 (Sd8_8_SS s i)
def Sd8_8_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 41
  | 7 => 55
  | 8 => 16
  | 9 => 2
  | _ => 1
def Sd8_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 3, 4, 5]
  | _ => []
def Sd8_8_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 14, 14, 15, 16, 16, 16, 17, 19, 19, 19, 19, 20, 20, 20, 20, 21, 22, 22, 23, 23, 23, 26, 26, 26]
  | _ => []
def Sd8_8_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 3, 4, 5, 5, 5, 5, 6, 7, 8, 8, 9, 9, 11, 11, 11, 11, 11, 12, 12, 13, 14, 14, 15, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 23, 24, 24, 26, 27, 28, 29, 32, 33, 35]
  | _ => []
def Sd8_8_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 4, 6, 6, 6, 6, 6, 6, 7, 7, 10, 10]
  | _ => []
def Sd8_8_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_8_btT : Nat → Nat → List Nat
  | 4 => Sd8_8_btT_L4
  | 5 => Sd8_8_btT_L5
  | 6 => Sd8_8_btT_L6
  | 7 => Sd8_8_btT_L7
  | 8 => Sd8_8_btT_L8
  | 9 => Sd8_8_btT_L9
  | _ => fun _ => []
def Sd8_8_btAt (s b : Nat) : Nat := (Sd8_8_btT s (b / 64)).getD (b % 64) 0
def Sd8_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd8_8_htAt s) (Sd8_8_NN s) h1 4 (Sd8_8_btAt s (h1 % Sd8_8_BM s))
def Sd8_8_idx (s : Nat) (zs : List Nat) : Nat := Sd8_8_idxH s (hk 0 zs)
def Sd8_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(1152411292418, 0), (1684991185664, 0), (1, 0), (1376784897, 0), (1359811074, 0), (357302785, 0), (6, 0), (311556, 0), (1685041468161, 0), (1376801282, 0), (2, 0), (1360056834, 0), (1685024953089, 0), (933383901953, 0), (1650681729792, 0), (0, 0), (1376588290, 0), (5, 0), (1376784896, 0), (4, 0), (1376834050, 0), (790787, 0), (1685041468160, 0), (9, 0), (899041743617, 0), (1129366018, 0), (1650631447296, 0), (1684991185665, 0), (1650665214721, 0), (3, 0), (16645, 0), (810287617, 0), (1069312, 0), (1052929, 0), (807168, 0), (856320, 0), (93131264, 0), (340546048, 0), (8462849, 0), (8413697, 0), (856322, 0), (25223683, 0), (810287616, 0), (803074, 0), (73986, 0), (93344256, 0), (8446465, 0), (877679105, 0), (786688, 0), (1102082, 0), (25240064, 0), (76075523, 0), (803077, 0), (73984, 0), (57600, 0), (541590019, 0), (340263427, 0), (93344257, 0), (1364005376, 0), (8462848, 0), (295170, 0), (8449, 0), (7, 0), (57602, 0)]
  | 1 => [(1162609153, 0), (357302784, 0), (83943936, 0), (57601, 0), (1343246849, 0), (1414287872, 0), (8446464, 0), (524547, 0), (58794496, 0), (1069313, 0), (73988, 0), (340546049, 0), (1052928, 0), (332038, 0), (786689, 0), (1393578497, 0), (8446467, 0), (8, 0), (93131265, 0), (8430083, 0), (877679104, 0), (24834, 0), (621543936, 0), (1065218, 0), (25223681, 0), (827081218, 0), (93082112, 0), (1095778820, 0), (1414287873, 0), (790784, 0), (8448, 0), (1095291395, 0), (58794497, 0), (1097986, 0), (1342984704, 0), (856321, 0), (826855939, 0), (1397772801, 0), (1085700, 0), (25240065, 0), (76304899, 0), (1393054212, 0), (1364005377, 0), (807171, 0), (1065220, 0), (73985, 0), (93082113, 0), (42000899, 0), (92606977, 0), (577795, 0), (57603, 0), (545027, 0), (8451, 0), (41219, 0), (790785, 0), (315651, 0), (528643, 0), (24836, 0), (41220, 0), (1069314, 0), (24832, 0), (1069316, 0), (807170, 0), (332032, 0)]
  | 2 => [(24833, 0), (266496, 0), (24835, 0), (332033, 0)]
  | _ => []
def Sd8_8_CM : Nat → Nat
  | 4 => 1
  | 5 => 25
  | 6 => 140
  | 7 => 233
  | 8 => 14
  | _ => 1
def Sd8_8_cpT_L4 : Nat → List Nat
  | 0 => [267385241600000]
  | _ => []
def Sd8_8_cpT_L5 : Nat → List Nat
  | 0 => [2592206487553, 6001359192082, 8684695191573, 9032308752408, 7902478532624, 9761751040026, 4833382367249, 7523006480386, 3581422272525, 6934107127829, 10288568533007, 6749165715476, 6993484644354, 3575406985228, 5137880842258, 3813024006148, 7000260673553, 7791527591937, 10744951537692, 9131006230553, 4730241482768, 8087343333391, 2659711189003, 6909645684738, 10931959169054, 8798477418519, 5288894070786, 6659268870150, 54134374401, 640786956292, 4708671553551, 442927349763, 6041915228179, 10777650200599, 740925046790, 10916520198163, 685454655493, 6558691688466, 8765447929878, 1392547266568, 1516606783497, 10921544581149, 1108820885511, 10173867884571, 4675993403406, 6451377143811, 189683007490, 2202182615050, 5839513845779]
  | _ => []
def Sd8_8_cpT_L6 : Nat → List Nat
  | 0 => [386800484413, 731249049642, 890256687165, 1823290163307, 95660605478, 875909611537, 1576090664966, 27614576674, 937063284771, 1345958117382, 1559702995028, 1994137796662, 555641077829, 1025481769023, 1666481455166, 1276906110986, 1893312495621, 652297044035, 1836020400145, 125183459372, 435470467135, 622204878854, 1654394257478, 1885326147624, 201128607767, 121039880235, 876576768060, 1346064547882, 1726121115666, 890449821725, 1986994307184, 725066514477, 1240177573978, 534252683332, 931499999250, 376615075859, 546589376527, 1565898113043, 265597485107, 873353445455, 932997759020, 1010584911930, 772062707787, 1645035454566, 1937864785985, 1179583447130, 167360790538, 457510355009, 1612494405682, 1869504774187, 507658502211, 557625704469, 635413069833, 1613109723214, 268158959668, 663741136932, 1599981420551, 1853108649986, 1971128631338, 279285137461, 569384501269, 659278331913, 1720905105499, 910144634890]
  | 1 => [1190528286775, 1479019266137, 2001763237960, 651828199430, 770977366023, 1649572708434, 41089368081, 150003122191, 162079506455, 1752340758624, 608527515718, 1329582964817, 1590718300222, 855716397133, 953543098453, 1229944193042, 1906914426991, 411404468266, 1159491813461, 1559668064275, 250495041580, 1427029819488, 897812070418, 1377203978294, 78116552741, 1145615614041, 1199025553450, 1219039658047, 1680630808634, 1909182824513, 154298810374, 1055975079954, 1067837227050, 328516632594, 438880895040, 386535063612, 839608631346, 1024335544362, 1747991986221, 1869334708291, 1395385892931, 1804277448754, 1875716014122, 1100995297367, 1354504274014, 28892266531, 429373980695, 1178559316031, 384386203707, 409186795582, 944217456663, 1440096059489, 638064132106, 1622035988539, 1811956629546, 516119724093, 540260302853, 1313593491550, 298427744279, 597402910726, 1022858362961, 1053408755767, 520584495111, 1325370834949]
  | 2 => [1753447661623, 157153689618, 353867202616, 573524148255, 900549705809, 1975811833875, 643617194039, 1805285720070, 1584810754057, 1052157149202, 1300355350571, 505919701009, 1250747351107, 505253527618, 894228824137, 102383747111, 770084765699, 377613189127, 726691086390, 1639383564389, 1849088737361, 350839046199, 583446036498, 1469667672163, 801428078646, 1197354123355, 1341361356895, 1403186970666, 1634575777892, 658312986630, 1817528828010, 1873782898707, 930844770388, 576169246779, 1454457028706, 1600910589969, 177966088239, 1196377112579, 140080775186, 1470685053010, 860209217614, 1025536032838, 1269313568861, 1441001111617, 1962128506943, 1991984283701, 356111351855, 776113553454, 1942857842705, 930687221843, 381726687290, 970688757800, 1764946149395, 756455505993, 1086368514113, 1182177689643, 1866483826797, 1934405271608, 1937714577468, 450802614318, 708418207750, 1072515121208, 1250046509073, 1934588379145]
  | 3 => [854855450700, 1391100100626, 1959957102647, 608914112583, 1158250233937, 34882912292, 16470900769, 462889746495, 1392971612232, 1463812030522, 1914509983833, 810452779040, 104332591144, 128018808878, 191514411056, 1224703213589, 1523336871968, 2004031176707, 344443715602, 1646552547431, 1309112533010, 223265947654, 684952322121, 5582487583, 726556147735, 1050684227590, 1044883177558, 412207153181, 694332817461, 1461475737662, 1082443431955, 1110969155672, 1431148757044, 1480418721811, 1845603991592, 957374791698, 1831573454956, 1922043609106, 1426951831595, 1893396512814, 1576638218263, 210750406706, 1119133761581, 1946027163729, 620085837896, 893411721233, 1392106274872, 1632360661009, 1944193794063, 366255079481, 384186515496, 1249587167324, 1584754655304, 1822886002750, 311643340854, 721026351119, 840834154511, 115901595689, 1255409254415, 1659633860627, 1682177851409, 195590619185, 544400343097, 1402305118225]
  | 4 => [1993345531985, 401539334184, 1837025263645, 898328952912, 902743392338, 1658124894312, 118317908010, 409535053853, 125859659821, 311470915603, 418444345382, 443939946531, 730086178890, 1333957427215, 1679914696809, 1868340330511, 5924585504, 540307488800, 1728641171550, 455891484678, 1873529536622, 414463819831, 634115063862]
  | _ => []
def Sd8_8_cpT_L7 : Nat → List Nat
  | 0 => [903075266613, 999526629452, 1095599718415, 383385713, 583907934325, 1040239689782, 874632970369, 82755649590, 434323521635, 837962235998, 130721054791, 172031737862, 418364850269, 519855145014, 570996883488, 570280050782, 639055953949, 959717179415, 997488066614, 597331804183, 350167171078, 572473475188, 802048376926, 985267372126, 849896669301, 156765061214, 813865238622, 139044978736, 178718507027, 275169869843, 312940757068, 261637079055, 1010956370034, 1107407732757, 263830503540, 714285842553, 439299276893, 132423614527, 64810188810, 873811673162, 326159237174, 505222266895, 1149904224373, 707771105396, 894787911774, 407291232291, 869204099198, 1021836132362, 241639948323, 971331666033, 303585820689, 526493024304, 604216885315, 641773797489, 1160090681425, 1197403996175, 30615732338, 189264363539, 15905587262, 108234670090, 1056169197639, 63461523574, 163244081162, 216093556809]
  | 1 => [604709912692, 402991743092, 658723373141, 907013128194, 946356224019, 1153638662187, 469717090321, 1071320662033, 1163649745022, 76879888399, 927798198295, 238632501265, 350389534768, 210036391942, 1180346482812, 90254868499, 1032951234589, 209419370590, 290716975139, 399444344864, 694355689566, 750860828765, 903492861984, 420611227702, 105577513053, 258209546272, 323393486877, 853881520182, 577184596022, 1141225029749, 600952602672, 811667161205, 1140935163971, 470302916629, 19076350068, 109053476937, 459982438494, 736118964352, 1007686123555, 72882847797, 169334210636, 819019644945, 897081933918, 827168784405, 656583557240, 725540143221, 809215590507, 843600363613, 996232396832, 96673660991, 97263550504, 325944148091, 1145194938453, 576965312593, 460610338870, 708833706055, 31292456966, 231593476181, 553522364536, 706154397803, 351804194936, 502061531171, 504436228203, 607535825022]
  | 2 => [760167858186, 339452362813, 769450508411, 391119306815, 733480943723, 919609213027, 1172765147198, 10440933405, 498978193475, 1011189022730, 1084642951191, 1122413838384, 523722096684, 620173459579, 495419523091, 158231822429, 310863855648, 981443674173, 943569240194, 1110916268108, 303808708684, 795083341918, 551927742474, 752624599075, 797276766324, 267156914239, 905562488885, 370094571543, 798226448460, 1026851668062, 1128748810301, 116392329233, 381568352350, 1186377498678, 120520835179, 408794890333, 561426923552, 1098712809491, 725838659646, 818167742508, 822290022417, 914619105403, 998737444972, 46489206807, 541094182966, 845894385757, 998526419071, 1198194360374, 926026629229, 1022477991969, 71069925430, 310404710516, 541424025640, 858278264851, 253791371377, 441379913790, 671954894902, 820105838594, 967649919019, 996557914135, 218086047865, 405378826293, 501830189132, 1121883979793]
  | 3 => [66038726691, 1175935910008, 932574396532, 1119591202910, 566793601140, 860505702513, 954411384926, 996382015494, 1092100227189, 752874946685, 1188893950068, 1471873026, 88076845062, 922517962806, 1015796465670, 247602675735, 489195044879, 968142618677, 1064593981516, 258150629405, 311101554802, 407552917525, 498118361141, 594569723980, 829513203828, 627795034228, 883526664277, 851685146705, 1171159515155, 930256126070, 989039034485, 1082888159363, 787320864885, 1043052494911, 1117490184211, 10241966195, 1088091324464, 978807291952, 210465128565, 434222661726, 10683154467, 699454193683, 837837127774, 1150409441299, 167359348757, 208040362098, 235932090422, 304491724821, 593748492342, 6322192498, 102773555221, 122970832919, 358505185403, 1030399066229, 674651111486, 771102474246, 827283144723, 923734507539, 73363947574, 259217162360, 411849195627, 82291327095, 221599432747, 243879641204]
  | 4 => [684785729630, 1121885225054, 403405471861, 538728333344, 844311560246, 1171181469758, 248906711111, 644383703125, 828202811411, 903223836765, 1055855869984, 1061102813190, 112255696970, 1137706401912, 1020796928053, 1117248290892, 63312887861, 159764250700, 255837339663, 896088342543, 423715995665, 516045078571, 596863746124, 916642201615, 228413341715, 550128582671, 578914746431, 703413026933, 97227702385, 623903965262, 438678388759, 772650369078, 39717240838, 1049181683806, 157725687875, 1130479288355, 91697643614, 103256162352, 830453907570, 926905270293, 367834169468, 110511128582, 145504993341, 565440806922, 1206246965309, 1100516229143, 786649579613, 939281612832, 776731033610, 948815790112, 1123307552785, 373271429160, 481307000855, 666019954736, 247285350421, 280003346449, 545436008482, 924799991818, 8978890823, 195995697200, 341195620358, 92325543990, 244157775994, 514972975133]
  | 5 => [681225486369, 1047093313542, 199578746996, 535208001652, 551324418083, 205650133108, 807584006237, 130693398582, 593196155006, 745828188170, 1099156488211, 442889339001, 694733832309, 163606888454, 365175963765, 694443966531, 851810779155, 1116406415366, 127609471005, 575387992126, 613158879326, 667717074984, 791596892276, 775575961699, 1179214676062, 425620471827, 1182167138358, 103018201181, 372528447505, 894777753648, 74636525682, 537277694005, 10186522645, 254928158755, 1179407482897, 559699525638, 760464015454, 997994135645, 1150626168864, 1113964806215, 40510095453, 193142128672, 543164792895, 912246636615, 1143571021900, 1167978266667, 557741834293, 654193197132, 489482485881, 1121782268018, 888675762197, 14119141430, 451821043806, 772428398712, 718674264112, 817691951139, 160650887281, 347667693603, 198289719344, 1062640418910, 529295015957, 180839514165, 837610438719, 175784132629]
  | 6 => [945469325379, 995905765382, 176738140280, 148391198840, 301023232107, 528331243591, 969237332016, 149751988234, 360473624669, 303986049041, 424821522486, 57589694577, 446704386058, 647498563594, 111603154984, 441167577141, 537618939980, 841234186294, 524200443966, 561971331165, 676832477203, 714603364479, 46540980300, 244913733649, 518877610086, 869186994261, 65937866846, 1028712824895, 39498022922, 1063918633073, 1131650482199, 469552332894, 987585314870, 215221403755, 225463697462, 282651459662, 330544250997, 517561057334, 648519286801, 1158136725557, 1127266385937, 808045117463, 247714152492, 344165515387, 855955210284, 870346260515, 438294937725, 590926970899, 850445467683, 270193393712, 316500934750, 349961715747, 434193563768, 476026765366, 1144317870097, 92711682054, 123497807889, 227483058293, 25764888693, 281496518719, 335704883313, 1108941012998, 680003240049, 1120909328419]
  | 7 => [652512133173, 748963496012, 920391581781, 1166511177761, 504806637585, 527803547663, 133162598406, 181843787791, 255619170352, 6790119509, 761025658890, 819659604039, 424382038132, 490101735495, 625308860523, 114649006141, 656956260469]
  | _ => []
def Sd8_8_cpT_L8 : Nat → List Nat
  | 0 => [10747431944207, 12324680695823, 5587685670922, 1570233319453, 11197326360578, 18290215944221, 29320806429, 3009687060499, 4927399985181, 8211675742223, 10181245796362, 16494766063631, 5826338291722, 5068015534095, 14649891749917, 15286139813917, 6642632622109, 8807303282703, 9793305837583, 16876742705154, 18453991456783, 2518721363983, 8408342069263, 15081662644234, 17577673162767, 2677992456207, 9755126595599]
  | _ => []
def Sd8_8_cpT : Nat → Nat → List Nat
  | 4 => Sd8_8_cpT_L4
  | 5 => Sd8_8_cpT_L5
  | 6 => Sd8_8_cpT_L6
  | 7 => Sd8_8_cpT_L7
  | 8 => Sd8_8_cpT_L8
  | _ => fun _ => []
def Sd8_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd8_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 6, 8, 11, 13, 15, 19, 20, 22, 25, 26, 26, 28, 31, 34, 36, 37, 39, 39, 41, 42, 44, 46, 46, 49]
  | _ => []
def Sd8_8_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 4, 7, 12, 14, 15, 17, 18, 19, 24, 25, 29, 31, 33, 35, 38, 42, 42, 44, 45, 46, 50, 54, 59, 59, 61, 63, 65, 65, 67, 67, 70, 70, 74, 77, 81, 82, 84, 86, 88, 89, 94, 95, 95, 97, 99, 104, 107, 109, 112, 116, 119, 120, 122, 126, 129, 131, 133, 134, 136, 137, 139, 141]
  | 1 => [143, 144, 144, 145, 147, 149, 152, 154, 155, 157, 159, 160, 161, 162, 164, 164, 166, 168, 173, 173, 174, 175, 176, 177, 178, 181, 187, 190, 192, 195, 197, 197, 198, 201, 201, 203, 204, 206, 209, 210, 212, 213, 215, 216, 218, 219, 222, 226, 227, 227, 229, 230, 232, 232, 233, 235, 236, 236, 241, 246, 249, 251, 253, 254]
  | 2 => [257, 259, 261, 262, 264, 267, 270, 272, 273, 274, 275, 277, 279]
  | _ => []
def Sd8_8_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 7, 10, 12, 15, 19, 20, 22, 22, 24, 25, 25, 27, 31, 32, 34, 36, 37, 38, 40, 41, 43, 45, 48, 50, 55, 56, 58, 60, 61, 64, 64, 64, 65, 67, 70, 73, 75, 77, 79, 81, 82, 87, 87, 88, 92, 93, 94, 97, 97, 98, 101, 103, 107, 108, 113, 115, 115, 115, 116, 116]
  | 1 => [117, 117, 118, 118, 120, 124, 129, 131, 135, 135, 140, 142, 143, 146, 148, 150, 152, 153, 155, 158, 159, 159, 162, 166, 171, 176, 178, 181, 182, 188, 192, 194, 196, 198, 200, 201, 203, 204, 205, 207, 207, 211, 212, 217, 219, 221, 224, 227, 227, 229, 230, 232, 233, 236, 241, 245, 246, 250, 251, 251, 253, 257, 257, 258]
  | 2 => [261, 262, 262, 268, 269, 270, 272, 272, 275, 276, 280, 284, 286, 288, 290, 292, 296, 297, 297, 299, 301, 302, 304, 305, 306, 307, 308, 310, 314, 317, 318, 322, 322, 323, 325, 327, 331, 333, 338, 342, 343, 345, 347, 350, 352, 355, 357, 359, 360, 366, 366, 366, 368, 370, 371, 374, 376, 376, 378, 378, 380, 381, 383, 384]
  | 3 => [386, 387, 391, 393, 395, 398, 399, 402, 406, 408, 410, 410, 410, 412, 415, 417, 419, 424, 424, 425, 426, 430, 433, 435, 435, 437, 439, 440, 442, 445, 446, 448, 450, 450, 452, 454, 454, 456, 457, 460, 463, 465]
  | _ => []
def Sd8_8_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 6, 6, 12, 13, 14, 16, 18, 21, 23, 25, 27]
  | _ => []
def Sd8_8_cbT : Nat → Nat → List Nat
  | 4 => Sd8_8_cbT_L4
  | 5 => Sd8_8_cbT_L5
  | 6 => Sd8_8_cbT_L6
  | 7 => Sd8_8_cbT_L7
  | 8 => Sd8_8_cbT_L8
  | _ => fun _ => []
def Sd8_8_cbAt (s b : Nat) : Nat := (Sd8_8_cbT s (b / 64)).getD (b % 64) 0
def Sd8_8_cpAt (s i : Nat) : Nat := (Sd8_8_cpT s (i / 64)).getD (i % 64) 0
def Sd8_8_cvAt (k : Nat) : Nat :=
  let e := (Sd8_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_8 roots_d9_8 8 s ws hint
  | 1 => checkCutEntry dom_d9_9 roots_d9_9 8 s ws hint
  | 2 => checkCutEntry dom_d12_8 roots_d12_8 7 s ws hint
  | 3 => checkCutEntry dom_d25_24 roots_d25_24 7 s ws hint
  | 4 => checkCutEntry dom_d72_8 roots_d72_8 7 s ws hint
  | 5 => checkCutEntry dom_d11_8 roots_d11_8 5 s ws hint
  | 6 => checkCutEntry dom_d10_10 roots_d10_10 6 s ws hint
  | 7 => checkCutEntry dom_d74_10 roots_d74_10 5 s ws hint
  | 8 => checkCutEntry dom_d14_10 roots_d14_10 5 s ws hint
  | 9 => checkCutEntry dom_d41_8 roots_d41_8 5 s ws hint
  | _ => false
def Sd8_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd8_8_cpAt s) (fun k => Sd8_8_checkCutByIdx s ws (Sd8_8_cvAt k)) (h1 / Sd8_8_CM s) 12
    (Sd8_8_cbAt s (h1 % Sd8_8_CM s)) (Sd8_8_cbAt s (h1 % Sd8_8_CM s + 1))
def Sd8_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_8_cutHitH s (hk 0 ws) ws
theorem Sd8_8_cutHitH_sound {u ys} (h : Sd8_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := by
  unfold Sd8_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd8_8_checkCutByIdx u ys (Sd8_8_cvAt k) = true := hk1
  unfold Sd8_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_8 _ hc
  · contradiction
theorem Sd8_8_cutHit_sound {u ys} (h : Sd8_8_cutHit u ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := Sd8_8_cutHitH_sound h
def Sd8_8_symsG : List (List (Nat × Nat)) := []
theorem Sd8_8_symsG_ok : Sd8_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d8_8 == dom_d8_8) && (applyMoves ms Sd8_8_goalM == Sd8_8_goalM)) = true := by decide +kernel
def Sd8_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 17361641481138401520, 60)]
set_option maxRecDepth 100000 in
def Sd8_8_xsG : List Nat := [(17294086455919964160 * 18446744073709551616 + 17294086455919964160), (18374966859414961920 * 18446744073709551616 + 0)]
def Sd8_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd8_8_symsG cz (hk 0 cz)
def Sd8_8_oriC (zs : List Nat) : List Nat := capply dom_d8_8 Sd8_8_goalM (csel (ckeys Sd8_8_xsG Sd8_8_goalM zs) Sd8_8_netG) zs
def Sd8_8_ori (zs : List Nat) : List Nat := Sd8_8_oriP (Sd8_8_oriC zs)
theorem Sd8_8_ori_ok {u ys} (h : RunD dom_d8_8 Sd8_8_goalM u ys) : RunD dom_d8_8 Sd8_8_goalM u (Sd8_8_ori ys) :=
  pickMin_runD 0 (Sd8_8_oriC ys) (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h) Sd8_8_symsG (Sd8_8_oriC ys) (hk 0 (Sd8_8_oriC ys)) Sd8_8_symsG_ok (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h)
def Sd8_8_Z (s : Nat) := bar dom_d8_8 Sd8_8_goalM Sd8_8_pairsG Sd8_8_r1sG Sd8_8_r2sG Sd8_8_mpG Sd8_8_SD Sd8_8_SS Sd8_8_NN Sd8_8_htAt Sd8_8_idxH Sd8_8_ori 0 Sd8_8_pool6G Sd8_8_cutHitH s
theorem Sd8_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 0 i = true := by omega
theorem Sd8_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 1 i = true := by omega
theorem Sd8_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 2 i = true := by omega
theorem Sd8_8_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z4 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 4) 1 0 = true)
theorem Sd8_8_z5_0 : span (Sd8_8_Z 5) 4 0 = true := by decide +kernel
theorem Sd8_8_z5_1 : span (Sd8_8_Z 5) 1 4 = true := by decide +kernel
theorem Sd8_8_z5 : ∀ i, 0 ≤ i → i < 5 → Sd8_8_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd8_8_z5_0 i (by omega) (by omega) else span_ok Sd8_8_z5_1 i (by omega) (by omega))
theorem Sd8_8_z6_0 : span (Sd8_8_Z 6) 4 0 = true := by decide +kernel
theorem Sd8_8_z6_1 : span (Sd8_8_Z 6) 4 4 = true := by decide +kernel
theorem Sd8_8_z6_2 : span (Sd8_8_Z 6) 4 8 = true := by decide +kernel
theorem Sd8_8_z6_3 : span (Sd8_8_Z 6) 4 12 = true := by decide +kernel
theorem Sd8_8_z6_4 : span (Sd8_8_Z 6) 4 16 = true := by decide +kernel
theorem Sd8_8_z6_5 : span (Sd8_8_Z 6) 4 20 = true := by decide +kernel
theorem Sd8_8_z6_6 : span (Sd8_8_Z 6) 3 24 = true := by decide +kernel
theorem Sd8_8_z6 : ∀ i, 0 ≤ i → i < 27 → Sd8_8_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd8_8_z6_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd8_8_z6_1 i (by omega) (by omega) else span_ok Sd8_8_z6_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd8_8_z6_3 i (by omega) (by omega) else span_ok Sd8_8_z6_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd8_8_z6_5 i (by omega) (by omega) else span_ok Sd8_8_z6_6 i (by omega) (by omega))))
theorem Sd8_8_z7_0 : span (Sd8_8_Z 7) 4 0 = true := by decide +kernel
theorem Sd8_8_z7_1 : span (Sd8_8_Z 7) 4 4 = true := by decide +kernel
theorem Sd8_8_z7_2 : span (Sd8_8_Z 7) 4 8 = true := by decide +kernel
theorem Sd8_8_z7_3 : span (Sd8_8_Z 7) 4 12 = true := by decide +kernel
theorem Sd8_8_z7_4 : span (Sd8_8_Z 7) 4 16 = true := by decide +kernel
theorem Sd8_8_z7_5 : span (Sd8_8_Z 7) 4 20 = true := by decide +kernel
theorem Sd8_8_z7_6 : span (Sd8_8_Z 7) 4 24 = true := by decide +kernel
theorem Sd8_8_z7_7 : span (Sd8_8_Z 7) 4 28 = true := by decide +kernel
theorem Sd8_8_z7_8 : span (Sd8_8_Z 7) 4 32 = true := by decide +kernel
theorem Sd8_8_z7 : ∀ i, 0 ≤ i → i < 36 → Sd8_8_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd8_8_z7_0 i (by omega) (by omega) else span_ok Sd8_8_z7_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd8_8_z7_2 i (by omega) (by omega) else span_ok Sd8_8_z7_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd8_8_z7_4 i (by omega) (by omega) else span_ok Sd8_8_z7_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd8_8_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd8_8_z7_7 i (by omega) (by omega) else span_ok Sd8_8_z7_8 i (by omega) (by omega)))))
theorem Sd8_8_z8_0 : span (Sd8_8_Z 8) 4 0 = true := by decide +kernel
theorem Sd8_8_z8_1 : span (Sd8_8_Z 8) 4 4 = true := by decide +kernel
theorem Sd8_8_z8_2 : span (Sd8_8_Z 8) 2 8 = true := by decide +kernel
theorem Sd8_8_z8 : ∀ i, 0 ≤ i → i < 10 → Sd8_8_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd8_8_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd8_8_z8_1 i (by omega) (by omega) else span_ok Sd8_8_z8_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z9 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 9) 1 0 = true)
theorem Sd8_8_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd8_8_NN s, Sd8_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z9 i (Nat.zero_le i) hi
def Sd8_8_RootG (s : Nat) : Bool :=
  scr dom_d8_8 Sd8_8_goalM s Sd8_8_pool6G Sd8_8_xsM || Sd8_8_cutHit s (Sd8_8_ori Sd8_8_xsM) || found Sd8_8_SS Sd8_8_NN Sd8_8_idx s (Sd8_8_ori Sd8_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_rootChecked : span Sd8_8_RootG 5 5 = true := by decide +kernel
theorem Sd8_8_proper_failG : ∀ zs ∈ Sd8_8_xsM.sublists, zs ≠ Sd8_8_xsM → unorientedCov Sd8_8_pairsG zs = false := by decide +kernel
theorem Sd8_8_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d8_8 Sd8_8_goalM s Sd8_8_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_8_rootChecked s hmin (by omega)
  unfold Sd8_8_RootG at hr
  rw [scr_no Sd8_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_8_cutHit_sound hcut (Sd8_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_8_SD_eq (by decide +kernel) Sd8_8_ori_ok Sd8_8_cutHitH_sound Sd8_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_8_ori_ok h))
theorem Sd8_8_noCircuit : Lower dom_d8_8 roots_d8_8 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd8_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd8_8_proper_failG Sd8_8_noRunFull
theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 10 := Sd8_8_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 22, 30)] (by decide +kernel) (by decide +kernel) low_d8_8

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_114307__k11_aux

theorem PEqualNP.Outside.V_meta_114307__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005172748790900088557797376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005172748790900088557797376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_114307__k11_aux.upper, PEqualNP.Outside.V_meta_114307__k11_aux.lower⟩
