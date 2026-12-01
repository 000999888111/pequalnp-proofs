import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111180__k11_aux

def tabT : ℕ := 0xfffffffcffffffcc * 2 ^ 64 + 0xfffafff8ffa00000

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

def dom_d39_0 : Nat := (16843009 * 18446744073709551616 + 16843009)
set_option maxRecDepth 100000 in
def roots_d39_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_0_pairsG : List (Nat × Nat) := [(8, 24), (8, 72), (16, 24), (16, 80), (64, 72), (64, 80)]
set_option maxRecDepth 100000 in
def Sd39_0_r1sG : List Nat := [8, 8, 16, 16, 64, 64]
set_option maxRecDepth 100000 in
def Sd39_0_r2sG : List Nat := [24, 72, 24, 80, 72, 80]
def Sd39_0_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_0_pool6G : List Nat := []
def Sd39_0_xsM : List Nat := roots_d39_0.map (· &&& dom_d39_0)
def Sd39_0_goalM : Nat := goalT &&& dom_d39_0
def Sd39_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_0_dictT : Nat → List Nat
  | 0 => [(16777472 * 18446744073709551616 + 16777472), (16842752 * 18446744073709551616 + 16842752), (16843009 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_0_wireAt (i : Nat) : Nat := (Sd39_0_dictT (i / 64)).getD (i % 64) 0
def Sd39_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_0_stT_L2
  | 3 => Sd39_0_stT_L3
  | _ => fun _ => []
def Sd39_0_SS (s j : Nat) : List Nat := ((Sd39_0_stT s (j / 64)).getD (j % 64) []).map Sd39_0_wireAt
def Sd39_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_0_SS s j).map (fun w => (w, projBit Sd39_0_r1sG w, projBit Sd39_0_r2sG w))
theorem Sd39_0_SD_eq (s j : Nat) :
    Sd39_0_SD s j = (Sd39_0_SS s j).map (fun w => (w, projBit Sd39_0_r1sG w, projBit Sd39_0_r2sG w)) := rfl
def Sd39_0_htAt (s i : Nat) : Nat := hk 0 (Sd39_0_SS s i)
def Sd39_0_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_0_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_0_btT : Nat → Nat → List Nat
  | 2 => Sd39_0_btT_L2
  | 3 => Sd39_0_btT_L3
  | _ => fun _ => []
def Sd39_0_btAt (s b : Nat) : Nat := (Sd39_0_btT s (b / 64)).getD (b % 64) 0
def Sd39_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_0_htAt s) (Sd39_0_NN s) h1 4 (Sd39_0_btAt s (h1 % Sd39_0_BM s))
def Sd39_0_idx (s : Nat) (zs : List Nat) : Nat := Sd39_0_idxH s (hk 0 zs)
def Sd39_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_0_CM : Nat → Nat
  | _ => 1
def Sd39_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_0_cbAt (s b : Nat) : Nat := (Sd39_0_cbT s (b / 64)).getD (b % 64) 0
def Sd39_0_cpAt (s i : Nat) : Nat := (Sd39_0_cpT s (i / 64)).getD (i % 64) 0
def Sd39_0_cvAt (k : Nat) : Nat :=
  let e := (Sd39_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_0_cpAt s) (fun k => Sd39_0_checkCutByIdx s ws (Sd39_0_cvAt k)) (h1 / Sd39_0_CM s) 12
    (Sd39_0_cbAt s (h1 % Sd39_0_CM s)) (Sd39_0_cbAt s (h1 % Sd39_0_CM s + 1))
def Sd39_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_0_cutHitH s (hk 0 ws) ws
theorem Sd39_0_cutHitH_sound {u ys} (h : Sd39_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_0 Sd39_0_goalM u ys := by
  unfold Sd39_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_0_checkCutByIdx u ys (Sd39_0_cvAt k) = true := hk1
  unfold Sd39_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_0_cutHit_sound {u ys} (h : Sd39_0_cutHit u ys = true) : ¬ RunD dom_d39_0 Sd39_0_goalM u ys := Sd39_0_cutHitH_sound h
def Sd39_0_symsG : List (List (Nat × Nat)) := []
theorem Sd39_0_symsG_ok : Sd39_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_0 == dom_d39_0) && (applyMoves ms Sd39_0_goalM == Sd39_0_goalM)) = true := by decide +kernel
def Sd39_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_0_xsG : List Nat := [(16777472 * 18446744073709551616 + 16777472), (16842752 * 18446744073709551616 + 16842752), (16843009 * 18446744073709551616 + 0)]
def Sd39_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_0_symsG cz (hk 0 cz)
def Sd39_0_oriC (zs : List Nat) : List Nat := capply dom_d39_0 Sd39_0_goalM (csel (ckeys Sd39_0_xsG Sd39_0_goalM zs) Sd39_0_netG) zs
def Sd39_0_ori (zs : List Nat) : List Nat := Sd39_0_oriP (Sd39_0_oriC zs)
theorem Sd39_0_ori_ok {u ys} (h : RunD dom_d39_0 Sd39_0_goalM u ys) : RunD dom_d39_0 Sd39_0_goalM u (Sd39_0_ori ys) :=
  pickMin_runD 0 (Sd39_0_oriC ys) (capply_runD (csel (ckeys Sd39_0_xsG Sd39_0_goalM ys) Sd39_0_netG) ys h) Sd39_0_symsG (Sd39_0_oriC ys) (hk 0 (Sd39_0_oriC ys)) Sd39_0_symsG_ok (capply_runD (csel (ckeys Sd39_0_xsG Sd39_0_goalM ys) Sd39_0_netG) ys h)
def Sd39_0_Z (s : Nat) := bar dom_d39_0 Sd39_0_goalM Sd39_0_pairsG Sd39_0_r1sG Sd39_0_r2sG Sd39_0_mpG Sd39_0_SD Sd39_0_SS Sd39_0_NN Sd39_0_htAt Sd39_0_idxH Sd39_0_ori 0 Sd39_0_pool6G Sd39_0_cutHitH s
theorem Sd39_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_0_Z 0 i = true := by omega
theorem Sd39_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_0_Z 3) 1 0 = true)
theorem Sd39_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_0_NN s, Sd39_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_0_z3 i (Nat.zero_le i) hi
def Sd39_0_RootG (s : Nat) : Bool :=
  scr dom_d39_0 Sd39_0_goalM s Sd39_0_pool6G Sd39_0_xsM || Sd39_0_cutHit s (Sd39_0_ori Sd39_0_xsM) || found Sd39_0_SS Sd39_0_NN Sd39_0_idx s (Sd39_0_ori Sd39_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_0_rootChecked : span Sd39_0_RootG 2 2 = true := by decide +kernel
theorem Sd39_0_proper_failG : ∀ zs ∈ Sd39_0_xsM.sublists, zs ≠ Sd39_0_xsM → unorientedCov Sd39_0_pairsG zs = false := by decide +kernel
theorem Sd39_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_0 Sd39_0_goalM s Sd39_0_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_0_rootChecked s hmin (by omega)
  unfold Sd39_0_RootG at hr
  rw [scr_no Sd39_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_0_cutHit_sound hcut (Sd39_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_0_SD_eq (by decide +kernel) Sd39_0_ori_ok Sd39_0_cutHitH_sound Sd39_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_0_ori_ok h))
theorem Sd39_0_noCircuit : Lower dom_d39_0 roots_d39_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_0_proper_failG Sd39_0_noRunFull
theorem low_d39_0 : Lower dom_d39_0 roots_d39_0 goalT 4 := Sd39_0_noCircuit

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72340172821233664 * 18446744073709551616 + 72340172821233664), 8, 40)] (by decide +kernel) (by decide +kernel) low_d39_0

def dom_d39_4 : Nat := (269488144 * 18446744073709551616 + 269488144)
set_option maxRecDepth 100000 in
def roots_d39_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_4_pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (20, 28), (20, 84), (68, 76), (68, 84)]
set_option maxRecDepth 100000 in
def Sd39_4_r1sG : List Nat := [12, 12, 20, 20, 68, 68]
set_option maxRecDepth 100000 in
def Sd39_4_r2sG : List Nat := [28, 76, 28, 84, 76, 84]
def Sd39_4_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_4_pool6G : List Nat := []
def Sd39_4_xsM : List Nat := roots_d39_4.map (· &&& dom_d39_4)
def Sd39_4_goalM : Nat := goalT &&& dom_d39_4
def Sd39_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_4_dictT : Nat → List Nat
  | 0 => [(268439552 * 18446744073709551616 + 268439552), (269484032 * 18446744073709551616 + 269484032), (269488144 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_4_wireAt (i : Nat) : Nat := (Sd39_4_dictT (i / 64)).getD (i % 64) 0
def Sd39_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_4_stT_L2
  | 3 => Sd39_4_stT_L3
  | _ => fun _ => []
def Sd39_4_SS (s j : Nat) : List Nat := ((Sd39_4_stT s (j / 64)).getD (j % 64) []).map Sd39_4_wireAt
def Sd39_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_4_SS s j).map (fun w => (w, projBit Sd39_4_r1sG w, projBit Sd39_4_r2sG w))
theorem Sd39_4_SD_eq (s j : Nat) :
    Sd39_4_SD s j = (Sd39_4_SS s j).map (fun w => (w, projBit Sd39_4_r1sG w, projBit Sd39_4_r2sG w)) := rfl
def Sd39_4_htAt (s i : Nat) : Nat := hk 0 (Sd39_4_SS s i)
def Sd39_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_4_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd39_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd39_4_btT : Nat → Nat → List Nat
  | 2 => Sd39_4_btT_L2
  | 3 => Sd39_4_btT_L3
  | _ => fun _ => []
def Sd39_4_btAt (s b : Nat) : Nat := (Sd39_4_btT s (b / 64)).getD (b % 64) 0
def Sd39_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_4_htAt s) (Sd39_4_NN s) h1 4 (Sd39_4_btAt s (h1 % Sd39_4_BM s))
def Sd39_4_idx (s : Nat) (zs : List Nat) : Nat := Sd39_4_idxH s (hk 0 zs)
def Sd39_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_4_CM : Nat → Nat
  | _ => 1
def Sd39_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_4_cbAt (s b : Nat) : Nat := (Sd39_4_cbT s (b / 64)).getD (b % 64) 0
def Sd39_4_cpAt (s i : Nat) : Nat := (Sd39_4_cpT s (i / 64)).getD (i % 64) 0
def Sd39_4_cvAt (k : Nat) : Nat :=
  let e := (Sd39_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_4_cpAt s) (fun k => Sd39_4_checkCutByIdx s ws (Sd39_4_cvAt k)) (h1 / Sd39_4_CM s) 12
    (Sd39_4_cbAt s (h1 % Sd39_4_CM s)) (Sd39_4_cbAt s (h1 % Sd39_4_CM s + 1))
def Sd39_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_4_cutHitH s (hk 0 ws) ws
theorem Sd39_4_cutHitH_sound {u ys} (h : Sd39_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_4 Sd39_4_goalM u ys := by
  unfold Sd39_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_4_checkCutByIdx u ys (Sd39_4_cvAt k) = true := hk1
  unfold Sd39_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_4_cutHit_sound {u ys} (h : Sd39_4_cutHit u ys = true) : ¬ RunD dom_d39_4 Sd39_4_goalM u ys := Sd39_4_cutHitH_sound h
def Sd39_4_symsG : List (List (Nat × Nat)) := []
theorem Sd39_4_symsG_ok : Sd39_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_4 == dom_d39_4) && (applyMoves ms Sd39_4_goalM == Sd39_4_goalM)) = true := by decide +kernel
def Sd39_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_4_xsG : List Nat := [(268439552 * 18446744073709551616 + 268439552), (269484032 * 18446744073709551616 + 269484032), (269488144 * 18446744073709551616 + 0)]
def Sd39_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_4_symsG cz (hk 0 cz)
def Sd39_4_oriC (zs : List Nat) : List Nat := capply dom_d39_4 Sd39_4_goalM (csel (ckeys Sd39_4_xsG Sd39_4_goalM zs) Sd39_4_netG) zs
def Sd39_4_ori (zs : List Nat) : List Nat := Sd39_4_oriP (Sd39_4_oriC zs)
theorem Sd39_4_ori_ok {u ys} (h : RunD dom_d39_4 Sd39_4_goalM u ys) : RunD dom_d39_4 Sd39_4_goalM u (Sd39_4_ori ys) :=
  pickMin_runD 0 (Sd39_4_oriC ys) (capply_runD (csel (ckeys Sd39_4_xsG Sd39_4_goalM ys) Sd39_4_netG) ys h) Sd39_4_symsG (Sd39_4_oriC ys) (hk 0 (Sd39_4_oriC ys)) Sd39_4_symsG_ok (capply_runD (csel (ckeys Sd39_4_xsG Sd39_4_goalM ys) Sd39_4_netG) ys h)
def Sd39_4_Z (s : Nat) := bar dom_d39_4 Sd39_4_goalM Sd39_4_pairsG Sd39_4_r1sG Sd39_4_r2sG Sd39_4_mpG Sd39_4_SD Sd39_4_SS Sd39_4_NN Sd39_4_htAt Sd39_4_idxH Sd39_4_ori 0 Sd39_4_pool6G Sd39_4_cutHitH s
theorem Sd39_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_4_Z 0 i = true := by omega
theorem Sd39_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_4_Z 3) 1 0 = true)
theorem Sd39_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_4_NN s, Sd39_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_4_z3 i (Nat.zero_le i) hi
def Sd39_4_RootG (s : Nat) : Bool :=
  scr dom_d39_4 Sd39_4_goalM s Sd39_4_pool6G Sd39_4_xsM || Sd39_4_cutHit s (Sd39_4_ori Sd39_4_xsM) || found Sd39_4_SS Sd39_4_NN Sd39_4_idx s (Sd39_4_ori Sd39_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_4_rootChecked : span Sd39_4_RootG 2 2 = true := by decide +kernel
theorem Sd39_4_proper_failG : ∀ zs ∈ Sd39_4_xsM.sublists, zs ≠ Sd39_4_xsM → unorientedCov Sd39_4_pairsG zs = false := by decide +kernel
theorem Sd39_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_4 Sd39_4_goalM s Sd39_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_4_rootChecked s hmin (by omega)
  unfold Sd39_4_RootG at hr
  rw [scr_no Sd39_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_4_cutHit_sound hcut (Sd39_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_4_SD_eq (by decide +kernel) Sd39_4_ori_ok Sd39_4_cutHitH_sound Sd39_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_4_ori_ok h))
theorem Sd39_4_noCircuit : Lower dom_d39_4 roots_d39_4 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_4_proper_failG Sd39_4_noRunFull
theorem low_d39_4 : Lower dom_d39_4 roots_d39_4 goalT 4 := Sd39_4_noCircuit

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765139738624 * 18446744073709551616 + 1157442765139738624), 4, 36)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d19_0 : Nat := (18764712120593 * 18446744073709551616 + 18764712120593)
set_option maxRecDepth 100000 in
def roots_d19_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_0_pairsG : List (Nat × Nat) := [(4, 36), (8, 40), (8, 72), (12, 44), (12, 76), (32, 36), (32, 40), (64, 72), (68, 76), (68, 100), (96, 100), (96, 104)]
set_option maxRecDepth 100000 in
def Sd19_0_r1sG : List Nat := [4, 8, 8, 12, 12, 32, 32, 64, 68, 68, 96, 96]
set_option maxRecDepth 100000 in
def Sd19_0_r2sG : List Nat := [36, 40, 72, 44, 76, 36, 40, 72, 76, 100, 100, 104]
def Sd19_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_0_pool6G : List Nat := []
def Sd19_0_xsM : List Nat := roots_d19_0.map (· &&& dom_d19_0)
def Sd19_0_goalM : Nat := goalT &&& dom_d19_0
def Sd19_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_0_dictT : Nat → List Nat
  | 0 => [(17660905525264 * 18446744073709551616 + 17660905525264), (18691697676544 * 18446744073709551616 + 18691697676544), (18764712116224 * 18446744073709551616 + 18764712116224), (18764712120593 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_0_wireAt (i : Nat) : Nat := (Sd19_0_dictT (i / 64)).getD (i % 64) 0
def Sd19_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_0_stT_L3
  | _ => fun _ => []
def Sd19_0_SS (s j : Nat) : List Nat := ((Sd19_0_stT s (j / 64)).getD (j % 64) []).map Sd19_0_wireAt
def Sd19_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_0_SS s j).map (fun w => (w, projBit Sd19_0_r1sG w, projBit Sd19_0_r2sG w))
theorem Sd19_0_SD_eq (s j : Nat) :
    Sd19_0_SD s j = (Sd19_0_SS s j).map (fun w => (w, projBit Sd19_0_r1sG w, projBit Sd19_0_r2sG w)) := rfl
def Sd19_0_htAt (s i : Nat) : Nat := hk 0 (Sd19_0_SS s i)
def Sd19_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd19_0_btT : Nat → Nat → List Nat
  | 3 => Sd19_0_btT_L3
  | _ => fun _ => []
def Sd19_0_btAt (s b : Nat) : Nat := (Sd19_0_btT s (b / 64)).getD (b % 64) 0
def Sd19_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_0_htAt s) (Sd19_0_NN s) h1 4 (Sd19_0_btAt s (h1 % Sd19_0_BM s))
def Sd19_0_idx (s : Nat) (zs : List Nat) : Nat := Sd19_0_idxH s (hk 0 zs)
def Sd19_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_0_CM : Nat → Nat
  | _ => 1
def Sd19_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_0_cbAt (s b : Nat) : Nat := (Sd19_0_cbT s (b / 64)).getD (b % 64) 0
def Sd19_0_cpAt (s i : Nat) : Nat := (Sd19_0_cpT s (i / 64)).getD (i % 64) 0
def Sd19_0_cvAt (k : Nat) : Nat :=
  let e := (Sd19_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_0_cpAt s) (fun k => Sd19_0_checkCutByIdx s ws (Sd19_0_cvAt k)) (h1 / Sd19_0_CM s) 12
    (Sd19_0_cbAt s (h1 % Sd19_0_CM s)) (Sd19_0_cbAt s (h1 % Sd19_0_CM s + 1))
def Sd19_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_0_cutHitH s (hk 0 ws) ws
theorem Sd19_0_cutHitH_sound {u ys} (h : Sd19_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_0 Sd19_0_goalM u ys := by
  unfold Sd19_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_0_checkCutByIdx u ys (Sd19_0_cvAt k) = true := hk1
  unfold Sd19_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_0_cutHit_sound {u ys} (h : Sd19_0_cutHit u ys = true) : ¬ RunD dom_d19_0 Sd19_0_goalM u ys := Sd19_0_cutHitH_sound h
def Sd19_0_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd19_0_symsG_ok : Sd19_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_0 == dom_d19_0) && (applyMoves ms Sd19_0_goalM == Sd19_0_goalM)) = true := by decide +kernel
def Sd19_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_0_xsG : List Nat := []
def Sd19_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_0_symsG cz (hk 0 cz)
def Sd19_0_oriC (zs : List Nat) : List Nat := capply dom_d19_0 Sd19_0_goalM (csel (ckeys Sd19_0_xsG Sd19_0_goalM zs) Sd19_0_netG) zs
def Sd19_0_ori (zs : List Nat) : List Nat := Sd19_0_oriP (Sd19_0_oriC zs)
theorem Sd19_0_ori_ok {u ys} (h : RunD dom_d19_0 Sd19_0_goalM u ys) : RunD dom_d19_0 Sd19_0_goalM u (Sd19_0_ori ys) :=
  pickMin_runD 0 (Sd19_0_oriC ys) (capply_runD (csel (ckeys Sd19_0_xsG Sd19_0_goalM ys) Sd19_0_netG) ys h) Sd19_0_symsG (Sd19_0_oriC ys) (hk 0 (Sd19_0_oriC ys)) Sd19_0_symsG_ok (capply_runD (csel (ckeys Sd19_0_xsG Sd19_0_goalM ys) Sd19_0_netG) ys h)
def Sd19_0_Z (s : Nat) := bar dom_d19_0 Sd19_0_goalM Sd19_0_pairsG Sd19_0_r1sG Sd19_0_r2sG Sd19_0_mpG Sd19_0_SD Sd19_0_SS Sd19_0_NN Sd19_0_htAt Sd19_0_idxH Sd19_0_ori 0 Sd19_0_pool6G Sd19_0_cutHitH s
theorem Sd19_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_0_Z 0 i = true := by omega
theorem Sd19_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_0_Z 1 i = true := by omega
theorem Sd19_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_0_Z 3) 1 0 = true)
theorem Sd19_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_0_NN s, Sd19_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_0_z3 i (Nat.zero_le i) hi
def Sd19_0_RootG (s : Nat) : Bool :=
  scr dom_d19_0 Sd19_0_goalM s Sd19_0_pool6G Sd19_0_xsM || Sd19_0_cutHit s (Sd19_0_ori Sd19_0_xsM) || found Sd19_0_SS Sd19_0_NN Sd19_0_idx s (Sd19_0_ori Sd19_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_0_rootChecked : span Sd19_0_RootG 1 3 = true := by decide +kernel
theorem Sd19_0_proper_failG : ∀ zs ∈ Sd19_0_xsM.sublists, zs ≠ Sd19_0_xsM → unorientedCov Sd19_0_pairsG zs = false := by decide +kernel
theorem Sd19_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_0 Sd19_0_goalM s Sd19_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_0_rootChecked s hmin (by omega)
  unfold Sd19_0_RootG at hr
  rw [scr_no Sd19_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_0_cutHit_sound hcut (Sd19_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_0_SD_eq (by decide +kernel) Sd19_0_ori_ok Sd19_0_cutHitH_sound Sd19_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_0_ori_ok h))
theorem Sd19_0_noCircuit : Lower dom_d19_0 roots_d19_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_0_proper_failG Sd19_0_noRunFull
theorem low_d19_0 : Lower dom_d19_0 roots_d19_0 goalT 4 := Sd19_0_noCircuit

def dom_d67_0 : Nat := 1229782938247303441
set_option maxRecDepth 100000 in
def roots_d67_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d67_0 : List (Nat × Nat) := [(18446462603027742720, 48)]
theorem lowT_d67_0 : Lower dom_d19_0 roots_d19_0 (applyMoves isoMv_d67_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_0
theorem low_d67_0 : Lower dom_d67_0 roots_d67_0 goalT 4 :=
  lower_iso isoMv_d67_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d67_0

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_0_pairsG : List (Nat × Nat) := [(4, 36), (8, 24), (8, 40), (8, 72), (12, 28), (12, 44), (12, 76), (16, 24), (16, 80), (20, 28), (20, 52), (20, 84), (32, 36), (32, 40), (48, 52), (48, 56), (48, 112), (64, 72), (64, 80), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112)]
set_option maxRecDepth 100000 in
def Sd3_0_r1sG : List Nat := [4, 8, 8, 8, 12, 12, 12, 16, 16, 20, 20, 20, 32, 32, 48, 48, 48, 64, 64, 68, 68, 68, 96, 96, 96]
set_option maxRecDepth 100000 in
def Sd3_0_r2sG : List Nat := [36, 24, 40, 72, 28, 44, 76, 24, 80, 28, 52, 84, 36, 40, 52, 56, 112, 72, 80, 76, 84, 100, 100, 104, 112]
def Sd3_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_0_pool6G : List Nat := []
def Sd3_0_xsM : List Nat := roots_d3_0.map (· &&& dom_d3_0)
def Sd3_0_goalM : Nat := goalT &&& dom_d3_0
def Sd3_0_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_0_dictT : Nat → List Nat
  | 0 => [(4785147619639313 * 18446744073709551616 + 4785147619639313), (1157442765409226768 * 18446744073709551616 + 1157442765409226768), (1224997790627664128 * 18446744073709551616 + 1224997790627664128), (1229764173535182848 * 18446744073709551616 + 1229764173535182848), (1229782937960972288 * 18446744073709551616 + 1229782937960972288), (1229782938247303441 * 18446744073709551616 + 0), 1229782938247303441, (1229782938247303441 * 18446744073709551616 + 1224997790627664128), (1229782938247303441 * 18446744073709551616 + 1229764173535182848)]
  | _ => []
def Sd3_0_wireAt (i : Nat) : Nat := (Sd3_0_dictT (i / 64)).getD (i % 64) 0
def Sd3_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 3, 4, 5], [6, 1, 2, 3, 4], [1, 2, 3, 4, 5, 7], [1, 2, 3, 4, 5, 8]]
  | _ => []
def Sd3_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd3_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd3_0_stT_L5
  | 6 => Sd3_0_stT_L6
  | _ => fun _ => []
def Sd3_0_SS (s j : Nat) : List Nat := ((Sd3_0_stT s (j / 64)).getD (j % 64) []).map Sd3_0_wireAt
def Sd3_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_0_SS s j).map (fun w => (w, projBit Sd3_0_r1sG w, projBit Sd3_0_r2sG w))
theorem Sd3_0_SD_eq (s j : Nat) :
    Sd3_0_SD s j = (Sd3_0_SS s j).map (fun w => (w, projBit Sd3_0_r1sG w, projBit Sd3_0_r2sG w)) := rfl
def Sd3_0_htAt (s i : Nat) : Nat := hk 0 (Sd3_0_SS s i)
def Sd3_0_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 2, 3, 3]
  | _ => []
def Sd3_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_0_btT : Nat → Nat → List Nat
  | 5 => Sd3_0_btT_L5
  | 6 => Sd3_0_btT_L6
  | _ => fun _ => []
def Sd3_0_btAt (s b : Nat) : Nat := (Sd3_0_btT s (b / 64)).getD (b % 64) 0
def Sd3_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_0_htAt s) (Sd3_0_NN s) h1 4 (Sd3_0_btAt s (h1 % Sd3_0_BM s))
def Sd3_0_idx (s : Nat) (zs : List Nat) : Nat := Sd3_0_idxH s (hk 0 zs)
def Sd3_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (4, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd3_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_0_cpT_L4 : Nat → List Nat
  | 0 => [5027177955328, 53413030658048, 79780303142914, 85257633857538, 9606962151425]
  | _ => []
def Sd3_0_cpT_L5 : Nat → List Nat
  | 0 => [13829810683906, 17850861944832, 17934479261699, 18970685014016, 2390120923136, 12402426642432, 1371048509440, 5003561664514, 25140163510275, 6023728791555, 15535031451651, 12198848692224, 16501439266816, 21694909448192, 7561038921729, 8042134110212, 11950527741952, 18054439829504, 15035884634115, 19417044156418]
  | _ => []
def Sd3_0_cpT : Nat → Nat → List Nat
  | 4 => Sd3_0_cpT_L4
  | 5 => Sd3_0_cpT_L5
  | _ => fun _ => []
def Sd3_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5]
  | _ => []
def Sd3_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 4, 4, 6, 9, 11, 14, 14, 15, 18, 20]
  | _ => []
def Sd3_0_cbT : Nat → Nat → List Nat
  | 4 => Sd3_0_cbT_L4
  | 5 => Sd3_0_cbT_L5
  | _ => fun _ => []
def Sd3_0_cbAt (s b : Nat) : Nat := (Sd3_0_cbT s (b / 64)).getD (b % 64) 0
def Sd3_0_cpAt (s i : Nat) : Nat := (Sd3_0_cpT s (i / 64)).getD (i % 64) 0
def Sd3_0_cvAt (k : Nat) : Nat :=
  let e := (Sd3_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 1 => checkCutEntry dom_d7_4 roots_d7_4 5 s ws hint
  | 2 => checkCutEntry dom_d19_0 roots_d19_0 4 s ws hint
  | 3 => checkCutEntry dom_d39_0 roots_d39_0 4 s ws hint
  | 4 => checkCutEntry dom_d67_0 roots_d67_0 4 s ws hint
  | _ => false
def Sd3_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_0_cpAt s) (fun k => Sd3_0_checkCutByIdx s ws (Sd3_0_cvAt k)) (h1 / Sd3_0_CM s) 12
    (Sd3_0_cbAt s (h1 % Sd3_0_CM s)) (Sd3_0_cbAt s (h1 % Sd3_0_CM s + 1))
def Sd3_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_0_cutHitH s (hk 0 ws) ws
theorem Sd3_0_cutHitH_sound {u ys} (h : Sd3_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_0 Sd3_0_goalM u ys := by
  unfold Sd3_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_0_checkCutByIdx u ys (Sd3_0_cvAt k) = true := hk1
  unfold Sd3_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · contradiction
theorem Sd3_0_cutHit_sound {u ys} (h : Sd3_0_cutHit u ys = true) : ¬ RunD dom_d3_0 Sd3_0_goalM u ys := Sd3_0_cutHitH_sound h
def Sd3_0_symsG : List (List (Nat × Nat)) := []
theorem Sd3_0_symsG_ok : Sd3_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_0 == dom_d3_0) && (applyMoves ms Sd3_0_goalM == Sd3_0_goalM)) = true := by decide +kernel
def Sd3_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18446462603027742720, 48)]
set_option maxRecDepth 100000 in
def Sd3_0_xsG : List Nat := [(1229764173535182848 * 18446744073709551616 + 1229764173535182848), (1229782938247303441 * 18446744073709551616 + 0)]
def Sd3_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_0_symsG cz (hk 0 cz)
def Sd3_0_oriC (zs : List Nat) : List Nat := capply dom_d3_0 Sd3_0_goalM (csel (ckeys Sd3_0_xsG Sd3_0_goalM zs) Sd3_0_netG) zs
def Sd3_0_ori (zs : List Nat) : List Nat := Sd3_0_oriP (Sd3_0_oriC zs)
theorem Sd3_0_ori_ok {u ys} (h : RunD dom_d3_0 Sd3_0_goalM u ys) : RunD dom_d3_0 Sd3_0_goalM u (Sd3_0_ori ys) :=
  pickMin_runD 0 (Sd3_0_oriC ys) (capply_runD (csel (ckeys Sd3_0_xsG Sd3_0_goalM ys) Sd3_0_netG) ys h) Sd3_0_symsG (Sd3_0_oriC ys) (hk 0 (Sd3_0_oriC ys)) Sd3_0_symsG_ok (capply_runD (csel (ckeys Sd3_0_xsG Sd3_0_goalM ys) Sd3_0_netG) ys h)
def Sd3_0_Z (s : Nat) := bar dom_d3_0 Sd3_0_goalM Sd3_0_pairsG Sd3_0_r1sG Sd3_0_r2sG Sd3_0_mpG Sd3_0_SD Sd3_0_SS Sd3_0_NN Sd3_0_htAt Sd3_0_idxH Sd3_0_ori 0 Sd3_0_pool6G Sd3_0_cutHitH s
theorem Sd3_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 0 i = true := by omega
theorem Sd3_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 1 i = true := by omega
theorem Sd3_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 2 i = true := by omega
theorem Sd3_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 3 i = true := by omega
theorem Sd3_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 4 i = true := by omega
theorem Sd3_0_z5_0 : span (Sd3_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_0_z5_1 : span (Sd3_0_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_0_z5_0 i (by omega) (by omega) else span_ok Sd3_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_0_Z 6) 1 0 = true)
theorem Sd3_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_0_NN s, Sd3_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_0_z6 i (Nat.zero_le i) hi
def Sd3_0_RootG (s : Nat) : Bool :=
  scr dom_d3_0 Sd3_0_goalM s Sd3_0_pool6G Sd3_0_xsM || Sd3_0_cutHit s (Sd3_0_ori Sd3_0_xsM) || found Sd3_0_SS Sd3_0_NN Sd3_0_idx s (Sd3_0_ori Sd3_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_rootChecked : span Sd3_0_RootG 3 4 = true := by decide +kernel
theorem Sd3_0_proper_failG : ∀ zs ∈ Sd3_0_xsM.sublists, zs ≠ Sd3_0_xsM → unorientedCov Sd3_0_pairsG zs = false := by decide +kernel
theorem Sd3_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_0 Sd3_0_goalM s Sd3_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_0_rootChecked s hmin (by omega)
  unfold Sd3_0_RootG at hr
  rw [scr_no Sd3_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_0_cutHit_sound hcut (Sd3_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_0_SD_eq (by decide +kernel) Sd3_0_ori_ok Sd3_0_cutHitH_sound Sd3_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_0_ori_ok h))
theorem Sd3_0_noCircuit : Lower dom_d3_0 roots_d3_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_0_proper_failG Sd3_0_noRunFull
theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 7 := Sd3_0_noCircuit

def dom_d39_1 : Nat := (33686018 * 18446744073709551616 + 33686018)
set_option maxRecDepth 100000 in
def roots_d39_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_1 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d39_1 : Lower dom_d39_4 roots_d39_4 (applyMoves isoMv_d39_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_4
theorem low_d39_1 : Lower dom_d39_1 roots_d39_1 goalT 4 :=
  lower_iso isoMv_d39_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_1

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144680345642467328 * 18446744073709551616 + 144680345642467328), 9, 41)] (by decide +kernel) (by decide +kernel) low_d39_1

def dom_d71_1 : Nat := 144680345676153346
set_option maxRecDepth 100000 in
def roots_d71_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_1 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d71_1 : Lower dom_d39_4 roots_d39_4 (applyMoves isoMv_d71_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_4
theorem low_d71_1 : Lower dom_d71_1 roots_d71_1 goalT 4 :=
  lower_iso isoMv_d71_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_1

def dom_d67_1 : Nat := 2459565876494606882
set_option maxRecDepth 100000 in
def roots_d67_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_1 : Lower dom_d67_1 roots_d67_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2314885530818453536, 17, 21)] (by decide +kernel) (by decide +kernel) low_d71_1

def dom_d35_1 : Nat := (572662306 * 18446744073709551616 + 572662306)
set_option maxRecDepth 100000 in
def roots_d35_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_1 : Lower dom_d35_1 roots_d35_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((538976288 * 18446744073709551616 + 538976288), 17, 21)] (by decide +kernel) (by decide +kernel) low_d39_1

def dom_d75_1 : Nat := 9570295239278626
set_option maxRecDepth 100000 in
def roots_d75_1 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_1 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d75_1 : Lower dom_d39_4 roots_d39_4 (applyMoves isoMv_d75_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_4
theorem low_d75_1 : Lower dom_d75_1 roots_d75_1 goalT 4 :=
  lower_iso isoMv_d75_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_1

def dom_d11_1 : Nat := (9570295239278626 * 18446744073709551616 + 9570295239278626)
set_option maxRecDepth 100000 in
def roots_d11_1 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_1 : Lower dom_d11_1 roots_d11_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 0), 17, 81)] (by decide +kernel) (by decide +kernel) low_d75_1

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_1_pairsG : List (Nat × Nat) := [(5, 37), (9, 41), (9, 73), (13, 45), (13, 77), (33, 37), (33, 41), (65, 73), (69, 77), (69, 101), (97, 101), (97, 105)]
set_option maxRecDepth 100000 in
def Sd19_1_r1sG : List Nat := [5, 9, 9, 13, 13, 33, 33, 65, 69, 69, 97, 97]
set_option maxRecDepth 100000 in
def Sd19_1_r2sG : List Nat := [37, 41, 73, 45, 77, 37, 41, 73, 77, 101, 101, 105]
def Sd19_1_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_1_pool6G : List Nat := []
def Sd19_1_xsM : List Nat := roots_d19_1.map (· &&& dom_d19_1)
def Sd19_1_goalM : Nat := goalT &&& dom_d19_1
def Sd19_1_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_1_dictT : Nat → List Nat
  | 0 => [(35321811050528 * 18446744073709551616 + 35321811050528), (37383395353088 * 18446744073709551616 + 37383395353088), (37529424232448 * 18446744073709551616 + 37529424232448), (37529424241186 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_1_wireAt (i : Nat) : Nat := (Sd19_1_dictT (i / 64)).getD (i % 64) 0
def Sd19_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_1_stT_L3
  | _ => fun _ => []
def Sd19_1_SS (s j : Nat) : List Nat := ((Sd19_1_stT s (j / 64)).getD (j % 64) []).map Sd19_1_wireAt
def Sd19_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w))
theorem Sd19_1_SD_eq (s j : Nat) :
    Sd19_1_SD s j = (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w)) := rfl
def Sd19_1_htAt (s i : Nat) : Nat := hk 0 (Sd19_1_SS s i)
def Sd19_1_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_1_btT : Nat → Nat → List Nat
  | 3 => Sd19_1_btT_L3
  | _ => fun _ => []
def Sd19_1_btAt (s b : Nat) : Nat := (Sd19_1_btT s (b / 64)).getD (b % 64) 0
def Sd19_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_1_htAt s) (Sd19_1_NN s) h1 4 (Sd19_1_btAt s (h1 % Sd19_1_BM s))
def Sd19_1_idx (s : Nat) (zs : List Nat) : Nat := Sd19_1_idxH s (hk 0 zs)
def Sd19_1_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_1_CM : Nat → Nat
  | _ => 1
def Sd19_1_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_1_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_1_cbAt (s b : Nat) : Nat := (Sd19_1_cbT s (b / 64)).getD (b % 64) 0
def Sd19_1_cpAt (s i : Nat) : Nat := (Sd19_1_cpT s (i / 64)).getD (i % 64) 0
def Sd19_1_cvAt (k : Nat) : Nat :=
  let e := (Sd19_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_1_cpAt s) (fun k => Sd19_1_checkCutByIdx s ws (Sd19_1_cvAt k)) (h1 / Sd19_1_CM s) 12
    (Sd19_1_cbAt s (h1 % Sd19_1_CM s)) (Sd19_1_cbAt s (h1 % Sd19_1_CM s + 1))
def Sd19_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_1_cutHitH s (hk 0 ws) ws
theorem Sd19_1_cutHitH_sound {u ys} (h : Sd19_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_1 Sd19_1_goalM u ys := by
  unfold Sd19_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_1_checkCutByIdx u ys (Sd19_1_cvAt k) = true := hk1
  unfold Sd19_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_1_cutHit_sound {u ys} (h : Sd19_1_cutHit u ys = true) : ¬ RunD dom_d19_1 Sd19_1_goalM u ys := Sd19_1_cutHitH_sound h
def Sd19_1_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd19_1_symsG_ok : Sd19_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_1 == dom_d19_1) && (applyMoves ms Sd19_1_goalM == Sd19_1_goalM)) = true := by decide +kernel
def Sd19_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_1_xsG : List Nat := []
def Sd19_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_1_symsG cz (hk 0 cz)
def Sd19_1_oriC (zs : List Nat) : List Nat := capply dom_d19_1 Sd19_1_goalM (csel (ckeys Sd19_1_xsG Sd19_1_goalM zs) Sd19_1_netG) zs
def Sd19_1_ori (zs : List Nat) : List Nat := Sd19_1_oriP (Sd19_1_oriC zs)
theorem Sd19_1_ori_ok {u ys} (h : RunD dom_d19_1 Sd19_1_goalM u ys) : RunD dom_d19_1 Sd19_1_goalM u (Sd19_1_ori ys) :=
  pickMin_runD 0 (Sd19_1_oriC ys) (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h) Sd19_1_symsG (Sd19_1_oriC ys) (hk 0 (Sd19_1_oriC ys)) Sd19_1_symsG_ok (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h)
def Sd19_1_Z (s : Nat) := bar dom_d19_1 Sd19_1_goalM Sd19_1_pairsG Sd19_1_r1sG Sd19_1_r2sG Sd19_1_mpG Sd19_1_SD Sd19_1_SS Sd19_1_NN Sd19_1_htAt Sd19_1_idxH Sd19_1_ori 0 Sd19_1_pool6G Sd19_1_cutHitH s
theorem Sd19_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 0 i = true := by omega
theorem Sd19_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 1 i = true := by omega
theorem Sd19_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_1_Z 3) 1 0 = true)
theorem Sd19_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_1_NN s, Sd19_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z3 i (Nat.zero_le i) hi
def Sd19_1_RootG (s : Nat) : Bool :=
  scr dom_d19_1 Sd19_1_goalM s Sd19_1_pool6G Sd19_1_xsM || Sd19_1_cutHit s (Sd19_1_ori Sd19_1_xsM) || found Sd19_1_SS Sd19_1_NN Sd19_1_idx s (Sd19_1_ori Sd19_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_rootChecked : span Sd19_1_RootG 1 3 = true := by decide +kernel
theorem Sd19_1_proper_failG : ∀ zs ∈ Sd19_1_xsM.sublists, zs ≠ Sd19_1_xsM → unorientedCov Sd19_1_pairsG zs = false := by decide +kernel
theorem Sd19_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_1 Sd19_1_goalM s Sd19_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_1_rootChecked s hmin (by omega)
  unfold Sd19_1_RootG at hr
  rw [scr_no Sd19_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_1_cutHit_sound hcut (Sd19_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_1_SD_eq (by decide +kernel) Sd19_1_ori_ok Sd19_1_cutHitH_sound Sd19_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_1_ori_ok h))
theorem Sd19_1_noCircuit : Lower dom_d19_1 roots_d19_1 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_1_proper_failG Sd19_1_noRunFull
theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 4 := Sd19_1_noCircuit

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_1_pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (9, 25), (9, 41), (9, 73), (13, 29), (13, 45), (13, 77), (17, 21), (17, 25), (17, 49), (17, 81), (33, 37), (33, 41), (33, 49), (65, 73), (65, 81), (69, 77), (69, 85), (69, 101), (97, 101), (97, 105), (97, 113)]
set_option maxRecDepth 100000 in
def Sd3_1_r1sG : List Nat := [5, 5, 9, 9, 9, 13, 13, 13, 17, 17, 17, 17, 33, 33, 33, 65, 65, 69, 69, 69, 97, 97, 97]
set_option maxRecDepth 100000 in
def Sd3_1_r2sG : List Nat := [21, 37, 25, 41, 73, 29, 45, 77, 21, 25, 49, 81, 37, 41, 49, 73, 81, 77, 85, 101, 101, 105, 113]
def Sd3_1_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd3_1_pool6G : List Nat := []
def Sd3_1_xsM : List Nat := roots_d3_1.map (· &&& dom_d3_1)
def Sd3_1_goalM : Nat := goalT &&& dom_d3_1
def Sd3_1_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd3_1_dictT : Nat → List Nat
  | 0 => [(37529424241186 * 18446744073709551616 + 37529424241186), (2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494606882 * 18446744073709551616 + 0), (2459528347070365696 * 18446744073709551616 + 2459528347070365696)]
  | _ => []
def Sd3_1_wireAt (i : Nat) : Nat := (Sd3_1_dictT (i / 64)).getD (i % 64) 0
def Sd3_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 5, 3, 4]]
  | _ => []
def Sd3_1_stT : Nat → Nat → List (List Nat)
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
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd3_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT : Nat → Nat → List Nat
  | 5 => Sd3_1_btT_L5
  | 6 => Sd3_1_btT_L6
  | _ => fun _ => []
def Sd3_1_btAt (s b : Nat) : Nat := (Sd3_1_btT s (b / 64)).getD (b % 64) 0
def Sd3_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_1_htAt s) (Sd3_1_NN s) h1 4 (Sd3_1_btAt s (h1 % Sd3_1_BM s))
def Sd3_1_idx (s : Nat) (zs : List Nat) : Nat := Sd3_1_idxH s (hk 0 zs)
def Sd3_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (1, 0), (3, 0), (4, 0)]
  | _ => []
def Sd3_1_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd3_1_cpT_L4 : Nat → List Nat
  | 0 => [241511885373440]
  | _ => []
def Sd3_1_cpT_L5 : Nat → List Nat
  | 0 => [834109243393, 4116135804930, 2739310231552, 4767090868224, 17046444638210, 14191230976, 22476687540228, 20307516325891, 24151188504576, 24261939298304, 10026196533248, 18748919906304, 23424377159681, 817154293761, 2267766718465, 4295740751873, 6575393406976, 10442957324289, 15198075551746]
  | _ => []
def Sd3_1_cpT : Nat → Nat → List Nat
  | 4 => Sd3_1_cpT_L4
  | 5 => Sd3_1_cpT_L5
  | _ => fun _ => []
def Sd3_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 5, 7, 10, 13, 13, 15, 19]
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
  | 0 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 1 => checkCutEntry dom_d67_1 roots_d67_1 5 s ws hint
  | 2 => checkCutEntry dom_d35_1 roots_d35_1 5 s ws hint
  | 3 => checkCutEntry dom_d11_1 roots_d11_1 5 s ws hint
  | 4 => checkCutEntry dom_d19_1 roots_d19_1 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · contradiction
theorem Sd3_1_cutHit_sound {u ys} (h : Sd3_1_cutHit u ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := Sd3_1_cutHitH_sound h
def Sd3_1_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd3_1_symsG_ok : Sd3_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_1 == dom_d3_1) && (applyMoves ms Sd3_1_goalM == Sd3_1_goalM)) = true := by decide +kernel
def Sd3_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_1_xsG : List Nat := []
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
theorem Sd3_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z5 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 5) 1 0 = true)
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

def dom_d70_0 : Nat := 217020518514230019
set_option maxRecDepth 100000 in
def roots_d70_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_0 : Lower dom_d70_0 roots_d70_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(144680345676153346, 48, 49)] (by decide +kernel) (by decide +kernel) low_d71_1

def dom_d6_0 : Nat := (217020518514230019 * 18446744073709551616 + 217020518514230019)
set_option maxRecDepth 100000 in
def roots_d6_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd6_0_pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (16, 24), (16, 80), (17, 25), (17, 49), (17, 81), (32, 40), (33, 41), (33, 49), (48, 49), (48, 56), (48, 112), (64, 72), (64, 80), (65, 73), (65, 81), (96, 104), (96, 112), (97, 105), (97, 113)]
set_option maxRecDepth 100000 in
def Sd6_0_r1sG : List Nat := [8, 8, 8, 9, 9, 9, 16, 16, 17, 17, 17, 32, 33, 33, 48, 48, 48, 64, 64, 65, 65, 96, 96, 97, 97]
set_option maxRecDepth 100000 in
def Sd6_0_r2sG : List Nat := [24, 40, 72, 25, 41, 73, 24, 80, 25, 49, 81, 40, 41, 49, 49, 56, 112, 72, 80, 73, 81, 104, 112, 105, 113]
def Sd6_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd6_0_pool6G : List Nat := []
def Sd6_0_xsM : List Nat := roots_d6_0.map (· &&& dom_d6_0)
def Sd6_0_goalM : Nat := goalT &&& dom_d6_0
def Sd6_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd6_0_dictT : Nat → List Nat
  | 0 => [(144680345676153346 * 18446744073709551616 + 144680345676153346), (217020505629328128 * 18446744073709551616 + 217020505629328128), (217020518463700992 * 18446744073709551616 + 217020518463700992), (217020518514230019 * 18446744073709551616 + 216172782164115456), (216176080698999552 * 18446744073709551616 + 216176080698999552), (217017207094444032 * 18446744073709551616 + 217017207094444032), (217020518514032640 * 18446744073709551616 + 217020518514032640), (217020518514230019 * 18446744073709551616 + 0), (216172782164115456 * 18446744073709551616 + 216172782164115456), (844437815230467 * 18446744073709551616 + 844437815230467), (3311419785987 * 18446744073709551616 + 3311419785987)]
  | _ => []
def Sd6_0_wireAt (i : Nat) : Nat := (Sd6_0_dictT (i / 64)).getD (i % 64) 0
def Sd6_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd6_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 8, 1, 2, 7], [0, 4, 5, 2, 3]]
  | _ => []
def Sd6_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 4, 5, 2, 7], [0, 4, 5, 1, 2, 7], [10, 0, 4, 2, 7], [0, 8, 4, 5, 2, 7], [10, 0, 4, 5, 2, 7], [9, 0, 5, 2, 7]]
  | _ => []
def Sd6_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 7]]
  | _ => []
def Sd6_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd6_0_stT_L3
  | 4 => Sd6_0_stT_L4
  | 5 => Sd6_0_stT_L5
  | 6 => Sd6_0_stT_L6
  | _ => fun _ => []
def Sd6_0_SS (s j : Nat) : List Nat := ((Sd6_0_stT s (j / 64)).getD (j % 64) []).map Sd6_0_wireAt
def Sd6_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd6_0_SS s j).map (fun w => (w, projBit Sd6_0_r1sG w, projBit Sd6_0_r2sG w))
theorem Sd6_0_SD_eq (s j : Nat) :
    Sd6_0_SD s j = (Sd6_0_SS s j).map (fun w => (w, projBit Sd6_0_r1sG w, projBit Sd6_0_r2sG w)) := rfl
def Sd6_0_htAt (s i : Nat) : Nat := hk 0 (Sd6_0_SS s i)
def Sd6_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd6_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd6_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3]
  | _ => []
def Sd6_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 2, 3, 4, 4]
  | _ => []
def Sd6_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd6_0_btT : Nat → Nat → List Nat
  | 3 => Sd6_0_btT_L3
  | 4 => Sd6_0_btT_L4
  | 5 => Sd6_0_btT_L5
  | 6 => Sd6_0_btT_L6
  | _ => fun _ => []
def Sd6_0_btAt (s b : Nat) : Nat := (Sd6_0_btT s (b / 64)).getD (b % 64) 0
def Sd6_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd6_0_htAt s) (Sd6_0_NN s) h1 4 (Sd6_0_btAt s (h1 % Sd6_0_BM s))
def Sd6_0_idx (s : Nat) (zs : List Nat) : Nat := Sd6_0_idxH s (hk 0 zs)
def Sd6_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd6_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd6_0_cpT_L4 : Nat → List Nat
  | 0 => [19371689574400, 34877047177219, 50817484783619, 58748998647808, 63839974916096, 28627821461505, 33510447972354]
  | _ => []
def Sd6_0_cpT_L5 : Nat → List Nat
  | 0 => [278642753538, 1475793649664, 5304276221954, 7243137024000, 15343107768321, 1063818493954, 3125633548289, 4793851445249, 6117734744064, 4179754418179, 8188386869250, 10020674535425, 2403512287232, 8821695512579, 9510249758721, 15822106525696, 15854765473792, 5107473055744, 16444909027328, 966540197888, 3546209845249, 14687249629184, 9873179672578, 5662768955393, 13118329651202, 13383752482817, 11425650376706, 14343851737088, 9925775196160, 4539176189952]
  | _ => []
def Sd6_0_cpT : Nat → Nat → List Nat
  | 4 => Sd6_0_cpT_L4
  | 5 => Sd6_0_cpT_L5
  | _ => fun _ => []
def Sd6_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 5, 5, 6, 7]
  | _ => []
def Sd6_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 5, 9, 12, 15, 17, 19, 20, 22, 23, 26, 26, 28, 29, 29, 30]
  | _ => []
def Sd6_0_cbT : Nat → Nat → List Nat
  | 4 => Sd6_0_cbT_L4
  | 5 => Sd6_0_cbT_L5
  | _ => fun _ => []
def Sd6_0_cbAt (s b : Nat) : Nat := (Sd6_0_cbT s (b / 64)).getD (b % 64) 0
def Sd6_0_cpAt (s i : Nat) : Nat := (Sd6_0_cpT s (i / 64)).getD (i % 64) 0
def Sd6_0_cvAt (k : Nat) : Nat :=
  let e := (Sd6_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd6_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 1 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 2 => checkCutEntry dom_d39_0 roots_d39_0 4 s ws hint
  | 3 => checkCutEntry dom_d70_0 roots_d70_0 5 s ws hint
  | _ => false
def Sd6_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd6_0_cpAt s) (fun k => Sd6_0_checkCutByIdx s ws (Sd6_0_cvAt k)) (h1 / Sd6_0_CM s) 12
    (Sd6_0_cbAt s (h1 % Sd6_0_CM s)) (Sd6_0_cbAt s (h1 % Sd6_0_CM s + 1))
def Sd6_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd6_0_cutHitH s (hk 0 ws) ws
theorem Sd6_0_cutHitH_sound {u ys} (h : Sd6_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d6_0 Sd6_0_goalM u ys := by
  unfold Sd6_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd6_0_checkCutByIdx u ys (Sd6_0_cvAt k) = true := hk1
  unfold Sd6_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_0 _ hc
  · contradiction
theorem Sd6_0_cutHit_sound {u ys} (h : Sd6_0_cutHit u ys = true) : ¬ RunD dom_d6_0 Sd6_0_goalM u ys := Sd6_0_cutHitH_sound h
def Sd6_0_symsG : List (List (Nat × Nat)) := []
theorem Sd6_0_symsG_ok : Sd6_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d6_0 == dom_d6_0) && (applyMoves ms Sd6_0_goalM == Sd6_0_goalM)) = true := by decide +kernel
def Sd6_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd6_0_xsG : List Nat := []
def Sd6_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd6_0_symsG cz (hk 0 cz)
def Sd6_0_oriC (zs : List Nat) : List Nat := capply dom_d6_0 Sd6_0_goalM (csel (ckeys Sd6_0_xsG Sd6_0_goalM zs) Sd6_0_netG) zs
def Sd6_0_ori (zs : List Nat) : List Nat := Sd6_0_oriP (Sd6_0_oriC zs)
theorem Sd6_0_ori_ok {u ys} (h : RunD dom_d6_0 Sd6_0_goalM u ys) : RunD dom_d6_0 Sd6_0_goalM u (Sd6_0_ori ys) :=
  pickMin_runD 0 (Sd6_0_oriC ys) (capply_runD (csel (ckeys Sd6_0_xsG Sd6_0_goalM ys) Sd6_0_netG) ys h) Sd6_0_symsG (Sd6_0_oriC ys) (hk 0 (Sd6_0_oriC ys)) Sd6_0_symsG_ok (capply_runD (csel (ckeys Sd6_0_xsG Sd6_0_goalM ys) Sd6_0_netG) ys h)
def Sd6_0_Z (s : Nat) := bar dom_d6_0 Sd6_0_goalM Sd6_0_pairsG Sd6_0_r1sG Sd6_0_r2sG Sd6_0_mpG Sd6_0_SD Sd6_0_SS Sd6_0_NN Sd6_0_htAt Sd6_0_idxH Sd6_0_ori 0 Sd6_0_pool6G Sd6_0_cutHitH s
theorem Sd6_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 0 i = true := by omega
theorem Sd6_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 1 i = true := by omega
theorem Sd6_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd6_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd6_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd6_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd6_0_Z 4) 3 0 = true)
theorem Sd6_0_z5_0 : span (Sd6_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd6_0_z5_1 : span (Sd6_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd6_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd6_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd6_0_z5_0 i (by omega) (by omega) else span_ok Sd6_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd6_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd6_0_Z 6) 1 0 = true)
theorem Sd6_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd6_0_NN s, Sd6_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd6_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z6 i (Nat.zero_le i) hi
def Sd6_0_RootG (s : Nat) : Bool :=
  scr dom_d6_0 Sd6_0_goalM s Sd6_0_pool6G Sd6_0_xsM || Sd6_0_cutHit s (Sd6_0_ori Sd6_0_xsM) || found Sd6_0_SS Sd6_0_NN Sd6_0_idx s (Sd6_0_ori Sd6_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_rootChecked : span Sd6_0_RootG 3 4 = true := by decide +kernel
theorem Sd6_0_proper_failG : ∀ zs ∈ Sd6_0_xsM.sublists, zs ≠ Sd6_0_xsM → unorientedCov Sd6_0_pairsG zs = false := by decide +kernel
theorem Sd6_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d6_0 Sd6_0_goalM s Sd6_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd6_0_rootChecked s hmin (by omega)
  unfold Sd6_0_RootG at hr
  rw [scr_no Sd6_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd6_0_cutHit_sound hcut (Sd6_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd6_0_SD_eq (by decide +kernel) Sd6_0_ori_ok Sd6_0_cutHitH_sound Sd6_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd6_0_ori_ok h))
theorem Sd6_0_noCircuit : Lower dom_d6_0 roots_d6_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd6_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd6_0_proper_failG Sd6_0_noRunFull
theorem low_d6_0 : Lower dom_d6_0 roots_d6_0 goalT 7 := Sd6_0_noCircuit

def dom_d90_16 : Nat := 14355223815585792
set_option maxRecDepth 100000 in
def roots_d90_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d90_16 : List (Nat × Nat) := [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), (18446744069414584320, 32)]
theorem lowT_d90_16 : Lower dom_d39_4 roots_d39_4 (applyMoves isoMv_d90_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_4
theorem low_d90_16 : Lower dom_d90_16 roots_d90_16 goalT 4 :=
  lower_iso isoMv_d90_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d90_16

def dom_d82_16 : Nat := 3689292520605548544
set_option maxRecDepth 100000 in
def roots_d82_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d82_16 : Lower dom_d82_16 roots_d82_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(3674937296789962752, 16, 24)] (by decide +kernel) (by decide +kernel) low_d90_16

def dom_d74_0 : Nat := 14355442858917939
set_option maxRecDepth 100000 in
def roots_d74_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_0 : Lower dom_d74_0 roots_d74_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9570295239278626, 20, 21)] (by decide +kernel) (by decide +kernel) low_d75_1

def dom_d66_0 : Nat := 3689348814741910323
set_option maxRecDepth 100000 in
def roots_d66_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd66_0_pairsG : List (Nat × Nat) := [(4, 36), (5, 21), (5, 37), (8, 24), (8, 40), (9, 25), (9, 41), (12, 28), (12, 44), (13, 29), (13, 45), (16, 24), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (20, 52), (32, 36), (32, 40), (33, 37), (33, 41), (33, 49), (48, 49), (48, 52), (48, 56)]
set_option maxRecDepth 100000 in
def Sd66_0_r1sG : List Nat := [4, 5, 5, 8, 8, 9, 9, 12, 12, 13, 13, 16, 17, 17, 17, 20, 20, 20, 32, 32, 33, 33, 33, 48, 48, 48]
set_option maxRecDepth 100000 in
def Sd66_0_r2sG : List Nat := [36, 21, 37, 24, 40, 25, 41, 28, 44, 29, 45, 24, 21, 25, 49, 21, 28, 52, 36, 40, 37, 41, 49, 49, 52, 56]
def Sd66_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd66_0_pool6G : List Nat := []
def Sd66_0_xsM : List Nat := roots_d66_0.map (· &&& dom_d66_0)
def Sd66_0_goalM : Nat := goalT &&& dom_d66_0
def Sd66_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd66_0_dictT : Nat → List Nat
  | 0 => [858993459, 2459565876494606882, 3472328296227680304, 3674993371882992384, 3689292520605548544, 3689348813882916864]
  | _ => []
def Sd66_0_wireAt (i : Nat) : Nat := (Sd66_0_dictT (i / 64)).getD (i % 64) 0
def Sd66_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4]]
  | _ => []
def Sd66_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd66_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd66_0_stT_L5
  | 6 => Sd66_0_stT_L6
  | _ => fun _ => []
def Sd66_0_SS (s j : Nat) : List Nat := ((Sd66_0_stT s (j / 64)).getD (j % 64) []).map Sd66_0_wireAt
def Sd66_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd66_0_SS s j).map (fun w => (w, projBit Sd66_0_r1sG w, projBit Sd66_0_r2sG w))
theorem Sd66_0_SD_eq (s j : Nat) :
    Sd66_0_SD s j = (Sd66_0_SS s j).map (fun w => (w, projBit Sd66_0_r1sG w, projBit Sd66_0_r2sG w)) := rfl
def Sd66_0_htAt (s i : Nat) : Nat := hk 0 (Sd66_0_SS s i)
def Sd66_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd66_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2]
  | _ => []
def Sd66_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd66_0_btT : Nat → Nat → List Nat
  | 5 => Sd66_0_btT_L5
  | 6 => Sd66_0_btT_L6
  | _ => fun _ => []
def Sd66_0_btAt (s b : Nat) : Nat := (Sd66_0_btT s (b / 64)).getD (b % 64) 0
def Sd66_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd66_0_htAt s) (Sd66_0_NN s) h1 4 (Sd66_0_btAt s (h1 % Sd66_0_BM s))
def Sd66_0_idx (s : Nat) (zs : List Nat) : Nat := Sd66_0_idxH s (hk 0 zs)
def Sd66_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (2, 0), (1, 0)]
  | _ => []
def Sd66_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd66_0_cpT_L4 : Nat → List Nat
  | 0 => [111284344848384]
  | _ => []
def Sd66_0_cpT_L5 : Nat → List Nat
  | 0 => [12914270208001, 13691868545024, 1956136747011, 1733111840770, 2475428610050, 9119383093251, 12012930859011, 1190944243713, 6647610081283, 7255256268800, 7796883980291, 14730686955520, 12588888162304, 14695297515522, 15039048843265, 3163836907521, 14334227185664, 3075995140096, 4349225336835, 6761027403779, 10551425826816, 13234187141122, 3690385047552, 6799602221059, 12595445956610, 1634321104896, 9542447661058, 12741703041027, 14509077233664, 6546137874432, 3510882074624, 11672676794369]
  | _ => []
def Sd66_0_cpT : Nat → Nat → List Nat
  | 4 => Sd66_0_cpT_L4
  | 5 => Sd66_0_cpT_L5
  | _ => fun _ => []
def Sd66_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd66_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 7, 8, 12, 15, 17, 17, 22, 23, 24, 25, 29, 29, 30, 32]
  | _ => []
def Sd66_0_cbT : Nat → Nat → List Nat
  | 4 => Sd66_0_cbT_L4
  | 5 => Sd66_0_cbT_L5
  | _ => fun _ => []
def Sd66_0_cbAt (s b : Nat) : Nat := (Sd66_0_cbT s (b / 64)).getD (b % 64) 0
def Sd66_0_cpAt (s i : Nat) : Nat := (Sd66_0_cpT s (i / 64)).getD (i % 64) 0
def Sd66_0_cvAt (k : Nat) : Nat :=
  let e := (Sd66_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd66_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_1 roots_d67_1 5 s ws hint
  | 1 => checkCutEntry dom_d82_16 roots_d82_16 5 s ws hint
  | 2 => checkCutEntry dom_d70_0 roots_d70_0 5 s ws hint
  | 3 => checkCutEntry dom_d74_0 roots_d74_0 5 s ws hint
  | _ => false
def Sd66_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd66_0_cpAt s) (fun k => Sd66_0_checkCutByIdx s ws (Sd66_0_cvAt k)) (h1 / Sd66_0_CM s) 12
    (Sd66_0_cbAt s (h1 % Sd66_0_CM s)) (Sd66_0_cbAt s (h1 % Sd66_0_CM s + 1))
def Sd66_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd66_0_cutHitH s (hk 0 ws) ws
theorem Sd66_0_cutHitH_sound {u ys} (h : Sd66_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d66_0 Sd66_0_goalM u ys := by
  unfold Sd66_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd66_0_checkCutByIdx u ys (Sd66_0_cvAt k) = true := hk1
  unfold Sd66_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_0 _ hc
  · contradiction
theorem Sd66_0_cutHit_sound {u ys} (h : Sd66_0_cutHit u ys = true) : ¬ RunD dom_d66_0 Sd66_0_goalM u ys := Sd66_0_cutHitH_sound h
def Sd66_0_symsG : List (List (Nat × Nat)) := []
theorem Sd66_0_symsG_ok : Sd66_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d66_0 == dom_d66_0) && (applyMoves ms Sd66_0_goalM == Sd66_0_goalM)) = true := by decide +kernel
def Sd66_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd66_0_xsG : List Nat := []
def Sd66_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd66_0_symsG cz (hk 0 cz)
def Sd66_0_oriC (zs : List Nat) : List Nat := capply dom_d66_0 Sd66_0_goalM (csel (ckeys Sd66_0_xsG Sd66_0_goalM zs) Sd66_0_netG) zs
def Sd66_0_ori (zs : List Nat) : List Nat := Sd66_0_oriP (Sd66_0_oriC zs)
theorem Sd66_0_ori_ok {u ys} (h : RunD dom_d66_0 Sd66_0_goalM u ys) : RunD dom_d66_0 Sd66_0_goalM u (Sd66_0_ori ys) :=
  pickMin_runD 0 (Sd66_0_oriC ys) (capply_runD (csel (ckeys Sd66_0_xsG Sd66_0_goalM ys) Sd66_0_netG) ys h) Sd66_0_symsG (Sd66_0_oriC ys) (hk 0 (Sd66_0_oriC ys)) Sd66_0_symsG_ok (capply_runD (csel (ckeys Sd66_0_xsG Sd66_0_goalM ys) Sd66_0_netG) ys h)
def Sd66_0_Z (s : Nat) := bar dom_d66_0 Sd66_0_goalM Sd66_0_pairsG Sd66_0_r1sG Sd66_0_r2sG Sd66_0_mpG Sd66_0_SD Sd66_0_SS Sd66_0_NN Sd66_0_htAt Sd66_0_idxH Sd66_0_ori 0 Sd66_0_pool6G Sd66_0_cutHitH s
theorem Sd66_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 0 i = true := by omega
theorem Sd66_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 1 i = true := by omega
theorem Sd66_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 2 i = true := by omega
theorem Sd66_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 3 i = true := by omega
theorem Sd66_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd66_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd66_0_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd66_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd66_0_Z 6) 1 0 = true)
theorem Sd66_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd66_0_NN s, Sd66_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd66_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z6 i (Nat.zero_le i) hi
def Sd66_0_RootG (s : Nat) : Bool :=
  scr dom_d66_0 Sd66_0_goalM s Sd66_0_pool6G Sd66_0_xsM || Sd66_0_cutHit s (Sd66_0_ori Sd66_0_xsM) || found Sd66_0_SS Sd66_0_NN Sd66_0_idx s (Sd66_0_ori Sd66_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_rootChecked : span Sd66_0_RootG 3 4 = true := by decide +kernel
theorem Sd66_0_proper_failG : ∀ zs ∈ Sd66_0_xsM.sublists, zs ≠ Sd66_0_xsM → unorientedCov Sd66_0_pairsG zs = false := by decide +kernel
theorem Sd66_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d66_0 Sd66_0_goalM s Sd66_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd66_0_rootChecked s hmin (by omega)
  unfold Sd66_0_RootG at hr
  rw [scr_no Sd66_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd66_0_cutHit_sound hcut (Sd66_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd66_0_SD_eq (by decide +kernel) Sd66_0_ori_ok Sd66_0_cutHitH_sound Sd66_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd66_0_ori_ok h))
theorem Sd66_0_noCircuit : Lower dom_d66_0 roots_d66_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd66_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd66_0_proper_failG Sd66_0_noRunFull
theorem low_d66_0 : Lower dom_d66_0 roots_d66_0 goalT 7 := Sd66_0_noCircuit

def dom_d10_0 : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
set_option maxRecDepth 100000 in
def roots_d10_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_0 : Lower dom_d10_0 roots_d10_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 9570295239278626), 20, 21)] (by decide +kernel) (by decide +kernel) low_d11_1

def dom_d26_16 : Nat := (14355223815585792 * 18446744073709551616 + 14355223815585792)
set_option maxRecDepth 100000 in
def roots_d26_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_16 : Lower dom_d26_16 roots_d26_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14355223815585792 * 18446744073709551616 + 0), 16, 80)] (by decide +kernel) (by decide +kernel) low_d90_16

def dom_d18_16 : Nat := (3689292520605548544 * 18446744073709551616 + 3689292520605548544)
set_option maxRecDepth 100000 in
def roots_d18_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_16 : Lower dom_d18_16 roots_d18_16 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3674937296789962752 * 18446744073709551616 + 3674937296789962752), 16, 24)] (by decide +kernel) (by decide +kernel) low_d26_16

def dom_d34_0 : Nat := (858993459 * 18446744073709551616 + 858993459)
set_option maxRecDepth 100000 in
def roots_d34_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_0 : Lower dom_d34_0 roots_d34_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((572662306 * 18446744073709551616 + 572662306), 20, 21), ((808464432 * 18446744073709551616 + 808464432), 17, 21)] (by decide +kernel) (by decide +kernel) low_d39_0

def dom_d38_4 : Nat := (808464432 * 18446744073709551616 + 808464432)
set_option maxRecDepth 100000 in
def roots_d38_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d38_4 : Lower dom_d38_4 roots_d38_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((538976288 * 18446744073709551616 + 538976288), 20, 21)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_0_pairsG : List (Nat × Nat) := [(4, 36), (5, 21), (5, 37), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 24), (16, 80), (17, 21), (17, 25), (17, 49), (17, 81), (20, 21), (20, 28), (20, 52), (20, 84), (32, 36), (32, 40), (33, 37), (33, 41), (33, 49), (48, 49), (48, 52), (48, 56), (48, 112), (64, 72), (64, 80), (65, 73), (65, 81), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
set_option maxRecDepth 100000 in
def Sd2_0_r1sG : List Nat := [4, 5, 5, 8, 8, 8, 9, 9, 9, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 17, 20, 20, 20, 20, 32, 32, 33, 33, 33, 48, 48, 48, 48, 64, 64, 65, 65, 68, 68, 68, 69, 69, 69, 96, 96, 96, 97, 97, 97]
set_option maxRecDepth 100000 in
def Sd2_0_r2sG : List Nat := [36, 21, 37, 24, 40, 72, 25, 41, 73, 28, 44, 76, 29, 45, 77, 24, 80, 21, 25, 49, 81, 21, 28, 52, 84, 36, 40, 37, 41, 49, 49, 52, 56, 112, 72, 80, 73, 81, 76, 84, 100, 77, 85, 101, 100, 104, 112, 101, 105, 113]
def Sd2_0_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd2_0_pool6G : List Nat := []
def Sd2_0_xsM : List Nat := roots_d2_0.map (· &&& dom_d2_0)
def Sd2_0_goalM : Nat := goalT &&& dom_d2_0
def Sd2_0_NN : Nat → Nat
  | 5 => 10
  | 6 => 126
  | 7 => 151
  | 8 => 27
  | 9 => 1
  | _ => 0
def Sd2_0_dictT : Nat → List Nat
  | 0 => [(2459565876494606882 * 18446744073709551616 + 2459565876494606882), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (3674993371030683699 * 18446744073709551616 + 3674993371030683699), (3689292520605548544 * 18446744073709551616 + 3689292520605548544), (3689348814741910323 * 18446744073709551616 + 0), (3689348595698578176 * 18446744073709551616 + 3689348595698578176), (3689348813882916864 * 18446744073709551616 + 3689348813882916864), (3689348814691381296 * 18446744073709551616 + 3689348814691381296), (3689348814741910323 * 18446744073709551616 + 3674937296789962752), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (3689292520605548544 * 18446744073709551616 + 2459528347070365696), (3689348814741897216 * 18446744073709551616 + 3689348814455570432), (3689348814741910323 * 18446744073709551616 + 3689348813882916864), (4785293648527411 * 18446744073709551616 + 4785293648527411), (3688504376926679856 * 18446744073709551616 + 3688504376926679856), (217020518514230019 * 18446744073709551616 + 217020518514230019), (3684563521093382912 * 18446744073709551616 + 3684563521093382912), (3689348814738567936 * 18446744073709551616 + 3689348814738567936), (3689348814741910323 * 18446744073709551616 + 2459565876494606882), (858993459 * 18446744073709551616 + 858993459), 3689348814741910323, 858993459, (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (858980352 * 18446744073709551616 + 858980352), (14355442858917939 * 18446744073709551616 + 14355442858917939), (3674937296789962752 * 18446744073709551616 + 3674937296789962752), (56294136361779 * 18446744073709551616 + 56294136361779), (3342387 * 18446744073709551616 + 3342387), (3689348814738554880 * 18446744073709551616 + 3689348814738554880), (3684563667122271010 * 18446744073709551616 + 3684563667122271010), (3355443 * 18446744073709551616 + 3355443), (3689348814740796160 * 18446744073709551616 + 3689348814740796160), (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (3684507446000353280 * 18446744073709551616 + 3684507446000353280), (3689064028345348144 * 18446744073709551616 + 3689064028345348144), (3689348814741910323 * 18446744073709551616 + 2459528347070365696), (3689348814741910323 * 18446744073709551616 + 3689348814455570432), (3689345503322124336 * 18446744073709551616 + 3617006434290642992), (9570295239278626 * 18446744073709551616 + 9570295239278626), (3674993371886334720 * 18446744073709551616 + 3674993371886334720), (3689348814741910323 * 18446744073709551616 + 3689348814738567936), (56294136361779 * 18446744073709551616 + 1229820467671544627), (4841368741557043 * 18446744073709551616 + 4841368741557043), (900719066690355 * 18446744073709551616 + 900719066690355), (3689348814741712944 * 18446744073709551616 + 3689348814741712944), 56294995342131, (844437815230467 * 18446744073709551616 + 844437815230467), (3674993371027341312 * 18446744073709551616 + 3674993371027341312), (2459584641206727475 * 18446744073709551616 + 2459584641206727475), (3674993371882992384 * 18446744073709551616 + 3674993371886334771), (3689348814741910323 * 18446744073709551616 + 858980352), 1229820467671544627, 3342387, (858993459 * 18446744073709551616 + 858980352), (3689292520602206208 * 18446744073709551616 + 3689292520602206208), (3689348814740783104 * 18446744073709551616 + 3689348814740783104), (3689292520605548544 * 18446744073709551616 + 3689292519746568192), (13511005043687472 * 18446744073709551616 + 13511005043687472), (219046674483 * 18446744073709551616 + 219046674483), (3689348814741910323 * 18446744073709551616 + 3342387), (858993408 * 18446744073709551616 + 858993408), (3689348814741910323 * 18446744073709551616 + 3674993371027341312), (3689292519746568192 * 18446744073709551616 + 3689292519746568192), (3689348814741910323 * 18446744073709551616 + 3674993371882992384)]
  | 1 => [(3472331607647466291 * 18446744073709551616 + 3472331607647466291), (3689348814741897216 * 18446744073709551616 + 3689348814741897216), (3689348595698565120 * 18446744073709551616 + 3689348595698565120), (3688448095675219968 * 18446744073709551616 + 3688448095675219968), (3688501078391795760 * 18446744073709551616 + 3688501078391795760), (3689348595695235840 * 18446744073709551616 + 3689348595695235840), (3689348813882929971 * 18446744073709551616 + 3689348813882929971), (14355442855575552 * 18446744073709551616 + 14355442855575552), (3689348814741910323 * 18446744073709551616 + 3689292520605548544), (3689348814741910323 * 18446744073709551616 + 3472328296227680304), (3689348814741910323 * 18446744073709551616 + 3689292519746568192), (855651072 * 18446744073709551616 + 855651072), (3688504376876347440 * 18446744073709551616 + 3688504376876347440), (3689345503322124336 * 18446744073709551616 + 3689345503322124336)]
  | _ => []
def Sd2_0_wireAt (i : Nat) : Nat := (Sd2_0_dictT (i / 64)).getD (i % 64) 0
def Sd2_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 5, 6, 7, 8], [1, 9, 10, 3, 11, 12], [13, 14, 3, 6, 4], [15, 0, 5, 6, 8], [13, 16, 14, 3, 6, 4], [14, 3, 17, 18, 12], [19, 0, 1, 5, 8], [19, 0, 1, 5, 6, 8], [0, 1, 2, 3, 17, 4]]
  | _ => []
def Sd2_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[20, 19, 0, 9, 14, 3], [21, 1, 9, 3, 6, 18, 12], [20, 19, 22, 1, 9, 3], [23, 0, 1, 9, 5, 6, 4], [19, 24, 0, 1, 3, 4], [0, 1, 25, 5, 6, 7, 4], [26, 15, 9, 6, 4, 18], [27, 0, 9, 14, 3, 6, 4], [19, 26, 1, 9, 4, 18], [27, 22, 1, 9, 3, 6, 4], [15, 0, 9, 3, 28, 4], [20, 19, 1, 9, 29, 3], [21, 22, 1, 9, 3, 6, 4], [19, 0, 1, 25, 5, 6, 4], [20, 26, 15, 0, 9, 6], [21, 0, 9, 14, 3, 6, 4], [30, 0, 1, 9, 3, 6, 4], [1, 9, 16, 3, 6, 31, 4], [20, 19, 26, 0, 1, 9], [13, 1, 9, 3, 6, 4], [20, 26, 32, 1, 9, 6], [1, 9, 33, 34, 3, 6, 4], [1, 9, 3, 6, 4, 35, 36], [1, 16, 3, 6, 17, 4], [1, 9, 10, 3, 37, 6, 4], [19, 26, 15, 0, 9, 4], [1, 9, 10, 3, 6, 12], [27, 1, 9, 29, 3, 6, 4], [19, 26, 32, 1, 9, 4], [26, 15, 32, 9, 6, 4], [38, 24, 15, 3, 6, 4], [0, 1, 9, 39, 3, 6, 4], [19, 38, 24, 1, 3, 4], [1, 9, 3, 6, 35, 12], [0, 1, 9, 3, 6, 7, 8], [0, 14, 3, 6, 17, 4, 40], [21, 1, 9, 29, 3, 6, 4], [19, 26, 0, 1, 9, 4], [41, 1, 9, 3, 6, 4], [42, 1, 9, 3, 6, 4], [43, 0, 9, 14, 3, 6, 4], [27, 1, 9, 3, 6, 4, 18], [19, 0, 1, 9, 3, 6, 8], [0, 1, 9, 3, 28, 44, 4], [45, 0, 1, 9, 3, 6, 4], [20, 19, 15, 0, 9, 3], [29, 14, 3, 6, 17, 4], [1, 9, 3, 17, 18, 12], [26, 0, 14, 6, 17, 4], [20, 19, 32, 1, 9, 3], [0, 1, 9, 3, 7, 28, 4], [24, 1, 3, 6, 18, 12], [46, 24, 0, 3, 6, 4], [27, 0, 1, 47, 3, 17, 4], [19, 26, 48, 1, 9, 4], [0, 1, 9, 49, 3, 6, 4], [26, 15, 48, 9, 6, 4], [24, 15, 22, 3, 6, 4], [14, 3, 6, 17, 4, 18], [0, 1, 5, 6, 8], [13, 1, 9, 16, 3, 6, 4], [19, 24, 22, 1, 3, 4], [15, 9, 10, 3, 6, 4], [15, 9, 33, 3, 6, 4]]
  | 1 => [[0, 1, 9, 3, 6, 4, 50], [19, 0, 1, 9, 3, 28, 4], [19, 24, 0, 14, 3, 4], [51, 1, 9, 3, 6, 4], [19, 1, 9, 10, 3, 4], [19, 1, 9, 33, 3, 4], [52, 0, 1, 9, 3, 6, 4], [15, 9, 16, 3, 6, 4], [9, 14, 3, 6, 18, 12], [19, 1, 9, 16, 3, 4], [27, 0, 1, 9, 3, 6, 4], [1, 9, 3, 6, 18, 12, 40], [20, 0, 14, 3, 6, 17], [27, 0, 14, 3, 6, 17, 4], [53, 0, 1, 9, 3, 6, 4], [19, 1, 9, 3, 4, 35], [15, 9, 3, 6, 4, 35], [21, 1, 9, 3, 6, 18], [30, 0, 1, 9, 3, 28, 4], [24, 15, 29, 3, 6, 4], [26, 24, 15, 0, 6, 4], [19, 24, 1, 29, 3, 4], [19, 26, 24, 0, 1, 4], [0, 14, 3, 17, 4, 12], [26, 24, 32, 1, 6, 4], [0, 14, 54, 3, 6, 17, 4], [27, 0, 1, 47, 3, 4], [26, 1, 9, 6, 18, 12], [46, 9, 29, 3, 6, 4], [15, 0, 25, 5, 6, 4], [19, 0, 1, 25, 5, 4], [26, 46, 0, 9, 6, 4], [1, 9, 33, 3, 6, 55, 4], [24, 15, 3, 6, 4, 18], [30, 0, 1, 9, 3, 4], [19, 26, 22, 1, 9, 4], [19, 24, 1, 3, 4, 18], [26, 15, 22, 9, 6, 4], [19, 9, 29, 14, 3, 4], [19, 26, 0, 9, 14, 4], [1, 9, 56, 3, 6, 18, 12], [20, 24, 15, 0, 3, 6], [26, 32, 9, 14, 6, 4], [46, 9, 3, 6, 4, 18], [20, 19, 24, 0, 1, 3], [27, 0, 14, 3, 6, 4], [19, 57, 24, 0, 3, 4], [58, 0, 1, 9, 3, 6, 4], [19, 9, 14, 3, 4, 18], [19, 24, 15, 0, 3, 4], [20, 46, 0, 9, 3, 6], [19, 24, 32, 1, 3, 4], [0, 1, 9, 3, 6, 4, 59], [19, 26, 1, 9, 29, 4], [16, 14, 3, 6, 4], [24, 15, 32, 3, 6, 4], [19, 0, 1, 9, 3, 8], [26, 15, 9, 29, 6, 4], [60, 0, 1, 9, 3, 6, 4], [15, 0, 9, 3, 6, 8], [1, 9, 10, 3, 6, 11, 4], [20, 15, 22, 9, 3, 6]]
  | _ => []
def Sd2_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[19, 26, 0, 1, 9, 3, 4], [23, 0, 1, 9, 3, 6, 4], [24, 0, 1, 3, 6, 4, 12], [19, 26, 0, 1, 9, 6, 4], [1, 9, 16, 3, 6, 4], [0, 1, 9, 3, 6, 61], [23, 19, 0, 1, 9, 3, 4], [26, 0, 9, 14, 6, 4], [32, 9, 14, 3, 6, 4], [0, 1, 9, 3, 6, 17, 4, 40], [26, 0, 1, 9, 62, 6, 4], [20, 0, 1, 9, 14, 3, 6], [0, 1, 9, 3, 17, 4, 12], [15, 9, 3, 6, 4, 18], [24, 15, 0, 9, 3, 6, 4], [32, 1, 9, 3, 5, 6, 4], [19, 32, 1, 9, 3, 4], [20, 0, 1, 9, 62, 3, 6], [20, 19, 0, 1, 9, 3], [26, 0, 1, 9, 3, 6, 7, 4], [0, 1, 9, 3, 6, 17, 4], [15, 0, 9, 3, 6, 4, 63], [15, 0, 9, 3, 5, 6, 4], [19, 15, 0, 9, 3, 4], [26, 0, 1, 64, 9, 6, 4], [0, 9, 14, 3, 6, 17, 4], [19, 0, 1, 25, 9, 3, 4], [19, 0, 1, 9, 3, 17, 4], [32, 1, 9, 3, 6, 65, 4], [19, 26, 0, 1, 9, 3, 6, 4], [26, 0, 1, 9, 6, 4, 12], [26, 24, 0, 1, 6, 4], [32, 1, 9, 3, 6, 4, 12], [1, 9, 3, 6, 4, 35], [20, 0, 1, 9, 3, 6, 7], [24, 32, 1, 3, 6, 4], [0, 1, 9, 66, 6, 4], [9, 14, 3, 6, 4, 18], [1, 9, 14, 3, 6, 4, 18], [19, 0, 1, 9, 3, 4], [0, 1, 47, 3, 17, 4], [26, 1, 9, 29, 6, 4], [19, 1, 9, 3, 4, 18], [0, 1, 9, 56, 3, 6, 4, 12], [19, 24, 0, 1, 9, 3, 4], [0, 1, 9, 67, 3, 6, 4], [0, 1, 25, 9, 3, 6, 7, 4], [19, 0, 1, 9, 3, 4, 63], [0, 1, 9, 3, 6, 17, 4, 12], [15, 9, 29, 3, 6, 4], [19, 0, 1, 9, 3, 5, 4], [24, 0, 1, 3, 6, 17, 4], [0, 9, 67, 14, 3, 6, 4], [20, 19, 0, 1, 9, 3, 6], [0, 9, 68, 3, 6, 4], [0, 1, 9, 3, 69, 6, 4], [46, 0, 9, 3, 6, 4], [0, 1, 9, 3, 6, 70, 4], [1, 9, 29, 3, 6, 17, 4], [20, 0, 9, 14, 3, 6], [19, 0, 1, 25, 9, 3, 6, 4], [24, 0, 1, 9, 3, 6, 7, 4], [26, 22, 1, 9, 6, 4], [0, 1, 9, 3, 6, 7, 4, 63]]
  | 1 => [[0, 1, 25, 5, 6, 4], [0, 1, 9, 3, 5, 6, 7, 4], [1, 9, 33, 3, 6, 4], [20, 22, 1, 9, 3, 6], [0, 1, 9, 3, 6, 4, 40], [0, 1, 9, 3, 6, 8], [15, 22, 9, 3, 6, 4], [1, 9, 29, 14, 3, 6, 4], [0, 1, 9, 3, 6, 28, 4], [71, 24, 0, 1, 3, 6, 4], [19, 24, 0, 1, 9, 3, 6, 4], [22, 1, 9, 3, 6, 17, 4], [19, 0, 1, 9, 3, 6, 4, 63], [0, 9, 14, 3, 6, 4], [15, 0, 9, 3, 6, 65, 4], [19, 0, 1, 9, 3, 5, 6, 4], [20, 24, 0, 1, 3, 6], [32, 1, 9, 3, 6, 4, 72], [0, 1, 9, 3, 28, 4], [15, 0, 9, 3, 6, 4, 12], [24, 15, 0, 3, 6, 4], [15, 0, 9, 3, 6, 4, 72], [38, 24, 1, 3, 6, 4], [20, 1, 9, 29, 3, 6], [19, 0, 9, 14, 3, 4], [0, 1, 9, 62, 65, 4], [24, 0, 1, 3, 6, 4, 73], [27, 0, 1, 9, 3, 6, 17, 4], [1, 9, 3, 6, 18, 12], [0, 14, 3, 6, 17, 4], [26, 32, 1, 9, 3, 6, 4], [0, 1, 9, 3, 6, 63, 12], [19, 22, 1, 9, 3, 4], [0, 1, 9, 3, 6, 4, 74], [24, 0, 1, 3, 6, 4], [24, 1, 3, 6, 4, 18], [19, 0, 1, 9, 3, 65, 4], [0, 9, 14, 3, 6, 4, 12], [24, 0, 14, 3, 6, 4], [24, 0, 1, 14, 3, 6, 4], [26, 32, 1, 9, 6, 4], [19, 0, 1, 9, 3, 4, 12], [24, 0, 1, 62, 3, 6, 4], [19, 24, 0, 1, 3, 4], [20, 26, 0, 1, 9, 6], [19, 0, 1, 9, 3, 4, 72], [9, 29, 14, 3, 6, 4], [26, 15, 0, 9, 6, 4], [57, 24, 0, 3, 6, 4], [15, 32, 9, 3, 6, 4], [21, 0, 1, 9, 3, 6, 4], [19, 1, 9, 29, 3, 4], [26, 0, 1, 9, 6, 4, 73], [26, 0, 1, 9, 6, 17, 4], [32, 1, 9, 3, 6, 17, 4], [20, 0, 1, 9, 3, 6, 17], [75, 19, 0, 1, 9, 3, 4], [15, 0, 9, 3, 6, 17, 4], [0, 1, 9, 54, 3, 6, 17, 4], [24, 0, 1, 3, 6, 7, 4], [0, 1, 9, 3, 6, 7, 4, 72], [26, 0, 1, 9, 6, 4], [26, 1, 9, 6, 4, 18], [1, 9, 29, 3, 6, 4, 12]]
  | 2 => [[22, 9, 14, 3, 6, 4], [24, 1, 29, 3, 6, 4], [26, 0, 1, 9, 14, 6, 4], [0, 1, 9, 3, 6, 4, 12, 40], [0, 1, 9, 54, 3, 6, 4], [19, 26, 0, 1, 9, 4], [0, 1, 9, 56, 3, 6, 4], [26, 15, 0, 9, 3, 6, 4], [19, 24, 0, 1, 3, 6, 4], [27, 0, 1, 9, 3, 6, 4], [21, 0, 1, 9, 3, 6, 4, 12], [19, 0, 1, 9, 3, 6, 4, 72], [1, 9, 10, 3, 6, 4], [1, 9, 3, 6, 17, 4, 18], [20, 32, 1, 9, 3, 6], [26, 0, 1, 9, 6, 70, 4], [26, 0, 1, 9, 6, 7, 4], [22, 1, 9, 3, 6, 4, 12], [20, 15, 0, 9, 3, 6], [24, 22, 1, 3, 6, 4], [26, 48, 1, 9, 6, 4], [0, 9, 76, 3, 6, 4], [15, 0, 25, 9, 3, 6, 4]]
  | _ => []
def Sd2_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 3, 6, 7, 4], [26, 0, 1, 9, 6, 4], [15, 0, 9, 3, 6, 4], [20, 0, 1, 9, 3, 6], [32, 1, 9, 3, 6, 4], [1, 9, 3, 6, 4, 18], [0, 1, 9, 14, 3, 6, 4], [0, 1, 9, 3, 6, 4, 72], [22, 1, 9, 3, 6, 4], [0, 1, 9, 3, 77, 6, 4], [1, 9, 29, 3, 6, 4], [19, 0, 1, 9, 3, 4], [0, 1, 9, 3, 6, 4, 12], [0, 1, 9, 3, 6, 4, 63], [24, 0, 1, 9, 3, 6, 4], [24, 0, 1, 3, 6, 4], [0, 1, 9, 3, 6, 4, 73], [0, 1, 9, 3, 6, 4], [0, 1, 25, 9, 3, 6, 4], [0, 9, 14, 3, 6, 4], [0, 1, 9, 3, 5, 6, 4], [0, 1, 47, 9, 3, 6, 4], [19, 0, 1, 9, 3, 6, 4], [0, 1, 9, 62, 3, 6, 4], [26, 0, 1, 9, 3, 6, 4], [0, 1, 9, 3, 6, 17, 4], [0, 1, 9, 3, 6, 65, 4]]
  | _ => []
def Sd2_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 3, 6, 4]]
  | _ => []
def Sd2_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd2_0_stT_L5
  | 6 => Sd2_0_stT_L6
  | 7 => Sd2_0_stT_L7
  | 8 => Sd2_0_stT_L8
  | 9 => Sd2_0_stT_L9
  | _ => fun _ => []
def Sd2_0_SS (s j : Nat) : List Nat := ((Sd2_0_stT s (j / 64)).getD (j % 64) []).map Sd2_0_wireAt
def Sd2_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w))
theorem Sd2_0_SD_eq (s j : Nat) :
    Sd2_0_SD s j = (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w)) := rfl
def Sd2_0_htAt (s i : Nat) : Nat := hk 0 (Sd2_0_SS s i)
def Sd2_0_BM : Nat → Nat
  | 5 => 16
  | 6 => 190
  | 7 => 242
  | 8 => 41
  | 9 => 2
  | _ => 1
def Sd2_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 4, 6, 7, 8, 8]
  | _ => []
def Sd2_0_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 3, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 8, 8, 10, 10, 10, 10, 10, 10, 11, 11, 12, 12, 14, 15, 15, 15, 16, 19, 20, 21, 23, 23, 24, 24, 24, 25, 27, 28, 28, 28, 28, 28, 29, 29, 30, 32, 32, 32, 32, 35, 36, 36, 36, 37, 37, 37]
  | 1 => [38, 38, 38, 39, 40, 40, 41, 42, 43, 43, 44, 44, 44, 44, 46, 46, 46, 48, 49, 49, 50, 51, 51, 51, 51, 52, 53, 53, 53, 54, 54, 55, 55, 57, 58, 58, 58, 59, 62, 62, 64, 65, 67, 68, 70, 71, 71, 72, 73, 73, 73, 75, 77, 78, 78, 79, 79, 80, 80, 81, 82, 82, 82, 82]
  | 2 => [83, 84, 85, 85, 85, 86, 87, 87, 89, 89, 90, 91, 94, 94, 94, 94, 95, 95, 95, 96, 97, 99, 99, 99, 99, 101, 101, 102, 103, 105, 105, 105, 105, 105, 105, 105, 106, 107, 108, 108, 109, 110, 110, 110, 110, 111, 112, 112, 113, 114, 114, 114, 114, 115, 115, 117, 118, 120, 122, 122, 124, 126]
  | _ => []
def Sd2_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 2, 4, 4, 4, 5, 6, 6, 6, 6, 6, 7, 7, 8, 8, 8, 10, 11, 13, 14, 15, 18, 19, 19, 20, 22, 22, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 29, 30, 30, 31, 32, 32, 33, 36, 37, 37, 38, 40, 40, 41, 42, 43, 45, 46]
  | 1 => [46, 47, 47, 48, 49, 52, 53, 53, 54, 54, 55, 56, 57, 57, 57, 59, 59, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62, 63, 65, 65, 67, 68, 69, 69, 69, 69, 71, 72, 73, 73, 74, 74, 75, 75, 75, 75, 76, 77, 79, 80, 81, 81, 82, 82, 84, 85, 85, 85, 86, 87, 90, 92]
  | 2 => [92, 92, 92, 92, 92, 94, 94, 94, 94, 95, 95, 96, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 100, 101, 102, 103, 104, 104, 104, 107, 109, 109, 109, 110, 110, 112, 112, 112, 114, 114, 116, 117, 117, 117, 117, 118, 118, 118, 119, 120, 120, 121, 121, 121, 122, 123, 123, 124, 124, 124, 125, 126, 126]
  | 3 => [126, 126, 127, 127, 128, 130, 131, 132, 133, 133, 134, 135, 135, 138, 138, 138, 140, 140, 140, 140, 141, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 144, 144, 144, 144, 144, 146, 148, 149, 149, 149, 150, 150, 150, 150, 150, 150, 150, 150]
  | _ => []
def Sd2_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 3, 4, 4, 4, 6, 7, 9, 9, 9, 9, 10, 12, 12, 14, 15, 16, 17, 18, 18, 18, 19, 21, 22, 22, 22, 22, 23, 24, 24, 24, 24, 25, 26, 26, 26]
  | _ => []
def Sd2_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd2_0_btT : Nat → Nat → List Nat
  | 5 => Sd2_0_btT_L5
  | 6 => Sd2_0_btT_L6
  | 7 => Sd2_0_btT_L7
  | 8 => Sd2_0_btT_L8
  | 9 => Sd2_0_btT_L9
  | _ => fun _ => []
def Sd2_0_btAt (s b : Nat) : Nat := (Sd2_0_btT s (b / 64)).getD (b % 64) 0
def Sd2_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd2_0_htAt s) (Sd2_0_NN s) h1 4 (Sd2_0_btAt s (h1 % Sd2_0_BM s))
def Sd2_0_idx (s : Nat) (zs : List Nat) : Nat := Sd2_0_idxH s (hk 0 zs)
def Sd2_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1207440003840, 0), (1129320962, 0), (1156722987778, 0), (1129091585, 0), (266496, 0), (14, 0), (1207440003842, 0), (558371333, 0), (893927936, 0), (1376784898, 0), (571856388867, 0), (1085701, 0), (1162347010, 0), (790795, 0), (1207440003841, 0), (558383618, 0), (0, 0), (823560, 0), (9, 0), (12, 0), (357040642, 0), (7, 0), (1128534529, 0), (8, 0), (11, 0), (1102080, 0), (10, 0), (826544640, 0), (1112035843, 0), (1129320965, 0), (266506, 0), (15, 0), (3, 0), (1162363392, 0), (4, 0), (2, 0), (621023746, 0), (558383616, 0), (1129075201, 0), (1102082, 0), (1052930, 0), (893927938, 0), (1081600, 0), (843584005, 0), (843846155, 0), (827081216, 0), (540928, 0), (843584007, 0), (843600389, 0), (1162363394, 0), (17, 0), (1156508549890, 0), (823553, 0), (1156172747521, 0), (826544641, 0), (16, 0), (558371331, 0), (266498, 0), (1102081, 0), (823557, 0), (1162625536, 0), (41217, 0), (73987, 0), (1346912768, 0)]
  | 1 => [(1, 0), (625754624, 0), (1364230659, 0), (41216, 0), (1112572419, 0), (1052932, 0), (545027, 0), (6, 0), (889721347, 0), (49411, 0), (5, 0), (545030, 0), (827081217, 0), (1052933, 0), (57602, 0), (24834, 0), (528646, 0), (528645, 0), (57601, 0), (24833, 0), (73985, 0), (545029, 0), (1347174913, 0), (24832, 0), (545026, 0), (1085699, 0), (625738243, 0), (807168, 0), (266497, 0), (1162641921, 0), (41218, 0), (1363968515, 0), (625754626, 0), (524546, 0), (18, 0), (73986, 0), (786691, 0), (524548, 0), (8449, 0), (1052934, 0), (843874817, 0), (790785, 0), (1347174912, 0), (558383617, 0), (528643, 0), (8448, 0), (843874816, 0), (57600, 0), (1097987, 0), (1346912769, 0), (73984, 0), (1085698, 0), (823559, 0), (893927937, 0), (1069314, 0), (1162625538, 0), (894468611, 0), (24835, 0), (843874818, 0), (57603, 0), (843874819, 0), (558629379, 0), (8451, 0), (1129337346, 0)]
  | 2 => [(545024, 0), (41219, 0), (790784, 0), (827081218, 0), (1129366019, 0), (807170, 0), (1128792578, 0), (1102085, 0), (13, 0), (1162625537, 0), (786694, 0), (807169, 0), (1162363393, 0), (8450, 0), (1085696, 0), (823563, 0), (1069312, 0), (625754625, 0), (540930, 0), (823552, 0), (1069315, 0), (1162641923, 0), (1128534530, 0), (1363968513, 0), (528647, 0), (1052928, 0), (19, 0), (819456, 0), (1102083, 0), (803074, 0), (545025, 0), (1081603, 0), (819459, 0), (823554, 0), (528640, 0), (540929, 0), (1085697, 0), (819457, 0), (1069313, 0), (807171, 0), (1052929, 0), (803072, 0), (528641, 0), (803073, 0), (823555, 0), (819458, 0)]
  | _ => []
def Sd2_0_CM : Nat → Nat
  | 4 => 5
  | 5 => 84
  | 6 => 734
  | 7 => 571
  | 8 => 11
  | _ => 1
def Sd2_0_cpT_L4 : Nat → List Nat
  | 0 => [8179517423617, 28088015257600, 42317509492742, 20839998685186, 600895258624, 23103433211907, 28857955909636, 34798200487941]
  | _ => []
def Sd2_0_cpT_L5 : Nat → List Nat
  | 0 => [2865051598864, 678235668497, 2170373603379, 1156227072039, 3043135389707, 154849837069, 410798325783, 1041449222181, 1419811749922, 3009526562848, 867074703392, 1197501972497, 1847909351431, 954420887568, 1079260676117, 1315261972504, 2677587312677, 141342736395, 187418804240, 2660662378525, 2540356632587, 89703317513, 1806303494174, 974858289183, 1454074953759, 63753289736, 1734297387056, 1778507776008, 2791438942239, 2933778677766, 2980565876741, 446694293511, 999200325667, 1282266038312, 1636384374789, 1670544097291, 2134149890066, 637406740485, 2029712179231, 2435680043064, 3315722813471, 1090030207000, 1375204343813, 3143452917781, 2910696964124, 2055036338193, 1399614341125, 332355796998, 450245034009, 114392104970, 303296479251, 1461710028841, 173688422415, 1005128056868, 443921399829, 2549549891602, 2008738299914, 2226740002869, 3214042988565, 188182691857, 525560119306, 1521227661340, 322487386133, 1142929883171]
  | 1 => [2591075205120, 187172519943, 37094424583, 287326470162, 1763886497797, 350119985157, 1410300510224, 1786384023553, 1144640569382, 705590460421, 1002159734789, 1729322942511, 2433133248530, 1593906626564, 2361400098871, 382913806358, 3128349949980, 1698407317549, 626204606493, 888646139937, 2417957797926, 2603400626209, 2866743017496, 884531134464, 1130551050244, 3073640562712, 614034243612, 973851852814, 1955896688664, 1144131878916, 1942273458202, 177621303301, 1423514796053, 1629293379588, 2368847675422, 2664244838400, 1207654350853, 14920318981, 2190701101074, 308418641940, 971210227723, 1630201118763, 1851513241650, 2718829117476, 445927587845, 940094128128, 3211634868256, 951468425250, 868474355719, 1717582102574, 1813807235096, 2170594328628, 2866711429125, 159556763662, 415196512280, 498549325850, 2247465500726, 569068421147, 3116813320203, 2196231094302, 2313950199858, 2726605684738, 1471568609308, 1735639826481]
  | 2 => [2631262208021, 2807303438350, 152560074764, 1851960524816, 2421715238923, 3305472393230, 1594300956678, 2035866075145, 1035155668997, 1275079294981, 1641190653996, 2094830321685, 1510652969002, 2300285943815, 3025488183350, 3285841739780, 573146464266, 2830010941445, 3199670353925, 273428905989, 1218761785362, 2306293301272, 2941223436345, 727403397146, 1627352793098, 2865473126422, 3216894459933, 636981936139, 773703860255, 1214325587968, 3106549792772, 3120463282199, 3189500543034, 2563902537744, 52253491208, 2986639425547, 1536742653958, 709890211870]
  | _ => []
def Sd2_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [313575211029, 362883842187, 369029611541, 182545743957, 209546444871, 85218295832, 124122562637, 265063039030, 324978409586, 228344725575, 293586272315, 57389154328, 260177657901, 372083458145, 172884885528, 199783546969, 348459761753, 140454527010, 347715403858, 12034637901, 41890152452, 5159256131, 6459359288, 96283066387, 269684178970, 35922313314, 179615236128, 249076842514, 84982300693, 184090492962, 126470717514, 133351538795, 169683976196, 36510695461, 201653551253, 302057455648, 312435212322, 315645558802, 375470686270, 357049499653, 64115310666, 169992650876, 315943420026, 184466079789, 330124754968, 197099847711, 374817292370, 26185171002, 35303325793, 291020472350, 169053323288, 267365056623, 175893184612, 7070089243, 147956891715, 67169615984, 251415363669, 380515516440, 266300751890, 307306102866, 311023566864, 380737814660, 173071007767, 246015393797]
  | 1 => [261036048402, 264479178838, 329303654510, 54661677061, 127301976098, 341120254023, 235254054986, 86721757202, 346005438498, 370530385965, 101834424377, 82167070781, 91487666262, 145880449045, 267851071509, 316731686932, 92816736305, 94299947042, 191500320831, 84769701989, 307801423978, 60128297032, 110449655883, 235172397148, 297545695247, 162469838882, 67718086733, 139292114965, 312546492434, 324571955257, 88303272010, 256235470931, 311398170681, 630718480, 4414439487, 58403979319, 102497910816, 13073645640, 263917928474, 156436398216, 28948234311, 383171297285, 66731442238, 206514028579, 212411547672, 247438508151, 303146139672, 22734766101, 124703866915, 258031419505, 15476523042, 104244707360, 112676896828, 278476554314, 134587940869, 136554807314, 236886818821, 33660141661, 65270644771, 160583516255, 238214512652, 151053271130, 282130645114, 310235365501]
  | 2 => [205823213589, 59982544917, 160565690439, 171940380812, 215369187426, 383455854704, 187681341476, 284066709575, 86309404706, 155716616197, 222019846283, 76779159576, 146754371681, 169372024866, 70444253282, 91020460143, 153401819170, 179207995529, 268969443351, 312103469196, 336401203312, 28783542345, 78462386210, 215262625825, 172182339693, 249057575064, 276561068058, 203677827179, 204046729351, 376766464056, 235883790360, 176366813327, 185824313378, 176294068305, 242383781893, 286299914264, 90153877509, 113336713220, 183937269794, 220489973781, 272099966981, 364856344603, 7485980706, 33111212051, 69768446066, 213285470265, 20653604898, 153126895631, 259433955356, 181045559333, 260709416984, 327526645794, 303582806116, 50731679778, 202129670211, 347498938500, 73736388693, 74337943571, 141138395154, 186166214730, 11462115393, 64206143569, 85698281499, 315588673555]
  | 3 => [340238139415, 253499801604, 270577827983, 138009903196, 156658958340, 302414888994, 107000889378, 274815713284, 362832658466, 290140913734, 163795042325, 246108454961, 255857786944, 207471902741, 147885588535, 363068391529, 102602637338, 220423127061, 339684556821, 222523359237, 318916395034, 229231230981, 237594935381, 243086262342, 228064690257, 143829368855, 152229380150, 37762433029, 43262541860, 355043508249, 360143126551, 365464584294, 10082517010, 38414778468, 54781476892, 347089272895, 31274041349, 236853395490, 369366401058, 277953839205, 9423224907, 188696166478, 175830728736, 244888043614, 65306755093, 209851187216, 279212261410, 286954225685, 4330946565, 187044200466, 297103786019, 53312290827, 134722879604, 315543257122, 375537926199, 151273799698, 248405884933, 104293531666, 216789549102, 245901950991, 166235209752, 104945877100, 130934505499, 272834428949]
  | 4 => [213228060746, 69818187800, 80022274072, 208244899951, 344484937762, 55140941829, 129235419237, 157830479890, 230259294229, 258187591762, 289547812869, 221781360702, 57891225708, 253575299106, 368815308834, 12682068047, 201253978131, 301843284002, 370279776277, 171861737493, 271388901440, 338557927486, 94444650554, 241933287482, 206337212450, 342984228885, 233996681318, 271301279762, 290386018324, 211961577584, 89561301016, 177695621194, 331878826033, 7249133589, 136349286424, 137757327428, 180391641188, 195766517794, 27421507661, 95430049879, 136037597220, 148176896081, 224307773464, 249188450368, 208799006807, 270466351258, 172392775809, 323826089988, 371978797090, 48500637717, 373992521799, 38970392597, 131792896024, 323101327444, 327499055196, 221092839543, 252055322640, 122582859794, 368417308696, 166498992152, 370716966976, 133430181955, 140770869282, 307729072149]
  | 5 => [359226146832, 192028803146, 241287233563, 294555287576, 74651402264, 308313915520, 187250442274, 206861565953, 301128286232, 261286658118, 3282174013, 365284556895, 270020640786, 355754311770, 378393854023, 101708136482, 253702897669, 117101690889, 359592951831, 350694867036, 125627465760, 196225990803, 182316040337, 251603517474, 169607227, 37002412037, 184647155736, 225262108706, 53742403608, 303461498914, 84868137080, 120388255767, 367659384858, 374841016420, 43094245380, 94198562832, 109220790343, 112824877073, 165624545354, 295586758726, 336702013461, 6688014406, 363286954005, 378488619042, 136898871370, 290932981794, 39900479514, 227661447180, 281402736664, 13968015384, 23569498152, 262261899322, 10594025506, 72559231000, 360084537486, 367982674032, 13219135520, 21764178008, 196562518080, 200643051555, 220740452419, 160156286981, 324198924373, 35087646809]
  | 6 => [40128872482, 42020962338, 341119205408, 217473876119, 209206837351, 33344520284, 110108934178, 257878589463, 311782735890, 359756726290, 364820103297, 203429969944, 212109557794, 111889481760, 77538459765, 320334659605, 351415238680, 75710726160, 116913340522, 117323595858, 29941694555, 66423947269, 209288757357, 221492215832, 287271551037, 355447865376, 183233216536, 366018822157, 167039402095, 112258121749, 114989924387, 39937572888, 197706711063, 212962836535, 346321387612, 217701548149, 120860704776, 231479705659, 45974683704, 93590323234, 131187540018, 313720701074, 181456338948, 17062428698, 73534799987, 254342660245, 69760319580, 259482517532, 230576619533, 126973378615, 270796324984, 333003030562, 177028268132, 323472785509, 76007211082, 249764315166, 329990602884, 142282784789, 295630405637, 207288008853, 303869329479, 135801274389, 161069596690, 242093391906]
  | 7 => [243631980579, 246862250045, 350650761234, 35473457244, 232563146770, 236054511640, 199115341894, 199648280581, 153307709523, 358380470289, 271373893697, 67250290762, 356850270239, 12017401927, 230899974194, 307522240623, 353158103111, 176580657157, 326725599250, 20725956662, 69099126884, 51813810281, 113015259155, 184284610594, 243559366764, 254179606562, 24374542369, 170990239874, 174754365541, 300596199458, 128953417752, 173527728185, 313206177796, 313267388514, 10879238212, 367740059787, 44017516645, 154241990674, 381895704617, 60017475693, 111546597402, 163269967906, 305730158671, 355554295827, 16337600546, 111933128816, 218719912046, 328216150025, 52882505835, 54210003046, 96254165015, 173386432621, 353532772373, 100344070156, 231731822718, 295086260258, 86277488661, 144260202618, 144292184122, 131779592247, 185962791001, 68484268053, 105461186594, 147890372648]
  | _ => []
def Sd2_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [75549769844, 285198581909, 110548615202, 185486934147, 70349750296, 235391942730, 33943519237, 101331435525, 224200884320, 288931709080, 325276794898, 354417115215, 379225899082, 138908139609, 197283086371, 252531245130, 298528800838, 362924474493, 38906888276, 282270892087, 206806909020, 361177022556, 22862495833, 242877857808, 31753633826, 162537734217, 22223388693, 223818022936, 15563685911, 72766783560, 152935727122, 180515897345, 315869823101, 227200991266, 340242464783, 365451346006, 381501898826, 88263622661, 288027836533, 203290706012, 316035367004, 239912484887, 241804574789, 136291352594, 188813869074, 82206785557, 102966231107, 127808176257, 250322288729, 261479727135, 337816911898, 29108928569, 228370153506, 264610578508, 237476905001, 50392334440, 187778531405, 358354190371, 17120428050, 382400921656, 124251602967, 266706092142, 225488404498, 78482571298]
  | 1 => [143822946375, 191927484490, 289569177720, 356271915108, 91619065932, 12332367896, 267499667522, 381110583300, 43503714407, 307932823597, 132925489156, 164803117156, 11589648417, 286011621450, 7452753943, 329407529081, 378087735331, 75690606669, 148737884190, 204205326341, 267020271637, 328010825747, 84551467013, 181020917834, 309217263716, 341559214155, 216318607397, 263527989303, 44672876567, 51420528696, 85465628696, 349886677054, 7295991842, 29079633991, 260986634263, 231634436236, 110657273935, 215217602594, 34492776543, 24962531418, 154597785618, 284745138181, 184241881150, 231334215788, 352542720081, 355856679026, 219647967270, 239549153353, 364582994064, 50950963291, 333551370274, 171532615706, 170268950613, 238282407960, 228752162840, 121270632469, 151996727330, 157861937234, 281582567511, 67863838832, 245176336389, 299409276997, 121883983929, 134023282709]
  | 2 => [349251764228, 381247946810, 59223375942, 172835930253, 186236731447, 228771954814, 306774212695, 330251960361, 342391259195, 238232272958, 320206274618, 351276236805, 371083837532, 200641937502, 166066520195, 117895135334, 109593624650, 314902315072, 277411004487, 174481473560, 222137876551, 373977382916, 48700325900, 60839624781, 159458984007, 92616458362, 124556083282, 152515575828, 334070218757, 189043703882, 217164677141, 306390302738, 311707435026, 311057842315, 340855881751, 133843189891, 145982488600, 356266147911, 78033256566, 107413307463, 365692846150, 85320990812, 217153339396, 270133362749, 321928232985, 694157336, 233727131771, 257287651362, 206255357973, 372834041935, 247041228858, 202136748050, 241012572194, 312581160986, 336411099170, 301870481417, 166378012706, 291418734615, 358662340627, 83222397047, 115877806084, 368370319485, 79471575045, 135040139371]
  | 3 => [213602664551, 20224475215, 154243235844, 273446076568, 241184473104, 134718488616, 314977353747, 22196650055, 215096557703, 241169465457, 339406159884, 15744106570, 121544704040, 324051468436, 322829484121, 73704079394, 108569231394, 147937362054, 327417659492, 50454855699, 292445487175, 84226539591, 120257446015, 22558081029, 68177952881, 182408904796, 146002673682, 204000788571, 344628658287, 381332553841, 64884244497, 132480368715, 201535848453, 284491710527, 326447661177, 287486181381, 306039750661, 354370650130, 175311749141, 278845718541, 82275205201, 102725255259, 162346041481, 214333784085, 80434692151, 345584304198, 8096776212, 276766982231, 367238774857, 109225246736, 214468460694, 72819015780, 92395602041, 358963806272, 376535973922, 5638520850, 116735148037, 289310441506, 370919014495, 361388769370, 361619980312, 382033199105, 34551496728, 35770204254]
  | 4 => [240793550880, 301458260002, 48776937496, 264421638287, 3622305854, 18619957259, 194368110626, 302509129865, 157961879570, 205668286524, 34220736517, 186912997446, 191565529122, 248350310434, 4851368000, 169256353931, 309298724994, 99354279941, 112609394766, 242642321466, 16997941330, 292887199749, 30636507157, 23432003624, 70413254660, 206888960033, 308838072344, 239745761421, 344195792963, 311694917741, 209823989765, 294952304658, 6156058642, 109927727136, 125735206931, 360772010139, 30861885471, 253290479769, 112561422359, 195357376623, 353774796883, 111062220804, 189549903954, 135367426102, 280798035989, 308726333551, 271492513850, 272320102462, 295461847080, 322276753500, 110487142506, 375369170968, 377897484362, 111311126583, 375332536391, 122541375573, 98137341970, 100871831572, 113011130449, 272036659234, 273057120277, 98789687366, 129269366845, 97392984094]
  | 5 => [250245218338, 275530514486, 178689671195, 33076674619, 197426479250, 281037766695, 312171626524, 371545079819, 30646337559, 51735035974, 53300101136, 229754798135, 73405956170, 143133311000, 351317852181, 97100759061, 103501070357, 216362188870, 24209326111, 334957248535, 43717951512, 108820889692, 223717359674, 265116975132, 368816881719, 187838300192, 262957039620, 334959869976, 276294860936, 56319344675, 295258292259, 29547561006, 188070035548, 244047609929, 361160441875, 120448024647, 130193096728, 253609967637, 52212990058, 55085498386, 154631471173, 296374370336, 31453937739, 179569295391, 243032260700, 90797834315, 209664409624, 226540585067, 269895598185, 51102744657, 62607982675, 313453510664, 379589165061, 17948344353, 63721832518, 106364010620, 110521352263, 118882041959, 250192986130, 319468011587, 137232515189, 186238828567, 191363809425, 200320942145]
  | 6 => [376364269602, 81535434816, 323105849349, 60195864594, 222677303333, 272291790950, 339519143970, 66836365338, 192128745618, 194340519952, 75818008686, 136480751621, 86330441824, 322284486775, 5913051205, 140656443463, 216267423815, 170926997538, 234385047560, 134520766482, 161396752400, 295834157075, 310295986247, 124990521349, 184658034801, 221623615512, 42645454849, 169255108632, 21557018711, 215665672286, 22370648142, 78306672702, 128128122905, 37702008931, 376745558050, 106117857394, 270127530018, 311757701175, 290958606351, 345600295010, 149881421843, 374676979731, 80079552536, 118947184674, 154782466119, 241354408045, 306271027274, 361503195160, 115349979152, 121071927424, 33707851781, 92103573538, 132474863638, 33744289847, 213645262866, 361408495657, 339719028747, 345856802870, 183671128156, 69728600082, 117609594914, 214809968746, 379644018722, 146610651170]
  | 7 => [253235036242, 305617174673, 363929731104, 25190334485, 208776331329, 290637283360, 379557773399, 197273780248, 297043099733, 177805918234, 254110400583, 342258286712, 283317370935, 334620459125, 365309919250, 63553929327, 118106816616, 362413097031, 10386997272, 250266583114, 253457268879, 281115361365, 281341067350, 297920954457, 300668616712, 172842549390, 292890804248, 223884738652, 318362222694, 163292119099, 183893164098, 159200968778, 131740729349, 257571487825, 136423669824, 63033114734, 65124958263, 317617471516, 85911076919, 109619052578, 13576503301, 76380831775, 279038918677, 194699526234, 257032781873, 315128545284, 104259846189, 25070796834, 36446994505, 122271170593, 346834272393, 97418084413, 110701903933, 200876556309, 329976709125, 164746166364, 194908520482, 283077902440, 136833400942, 209133961250, 162471870576, 231995932730, 288645578892, 226238267466]
  | _ => []
def Sd2_0_cpT_L6_g2 : Nat → List Nat
  | 0 => [240236625946, 132755095625, 324304633932, 97299660835, 7087652935, 342825566212, 345570017304, 36631805973, 64560103506, 99108192293, 222693359690, 246952099971, 257862336547, 182744776768, 237403177030, 60096970787, 64169443360, 188802269324, 368520200196, 97046036551, 93603627071, 59910848542, 63667503108, 198182502424, 274889900115, 34686697568, 188652257304, 355839311906, 167437664343, 22512009237, 40369193062, 89280479310, 131031433234, 180047642640, 227735502910, 143641411698, 296083325052, 101363744862, 164000038921, 181862793278, 287117344789, 351897387044, 3141009427, 119935402085, 293416599568, 17080254498, 170834395266, 224178929714, 257010368626, 48591011859, 154328891397, 260904583186, 5113315394, 24150802514, 44238962709, 53705900064, 104392425506, 14780203068, 130198601732, 267151671320, 375943463057, 119359078424, 37535023136, 173230588013]
  | 1 => [370398920810, 24915410963, 32750698566, 116595163170, 290451226658, 292343316514, 353648443413, 94394843160, 261671223360, 114708119586, 165370265632, 233527902234, 325392531552, 39281819680, 292456038426, 186218971208, 259664117872, 313404031047, 109185138780, 353507147797, 4507238411, 333682769954, 281707544577, 94042456098, 108903727108, 111944859672, 57991495714, 182876831836, 258042953749, 353581596693, 381509894255, 10825236556, 12283740238, 217397919762, 320082673728, 172061098000, 58805387282, 168365785099, 211459768401, 19581239305, 354801614882, 99330949144, 357318983789, 7592738889, 278819962885, 372873232457, 105860235323, 239602106438, 247952048144, 319602950208, 237868351548, 333779435524, 89224249426, 99371843665, 369667080227, 8755216458, 15579349072, 102069895292, 304598089732, 208400679023, 70221234258, 71810285639, 192547455046, 349948018722]
  | 2 => [335910207558, 109762117702, 88720932887, 225178026054, 105046999127, 346386530389, 93212311675, 88069439559, 172391333912, 1995309116, 219256455172, 138157359123, 263230390353, 281450709026, 7439122504, 86178398232, 354471116819, 173024739420, 194693169176, 367381774407, 207303147587, 367155150888, 345120047109, 124617424960, 222040096905, 230687113265, 325872124020, 36949131288, 43815206986, 245317107771, 320672104515, 334088110101, 35998531679, 47202500666, 257255276618, 284265873531, 112356294665, 124495593549, 162689253453, 256857014363, 177341005968, 201519071316, 129628897410, 143697903639, 382346920028, 243710558229, 318358880320, 363589926987, 341957476386, 360011661333, 282075988114, 305551245330, 314242629666, 74707304540, 79871410250, 88768774223, 313746980898, 18290507847, 178457018391, 187946041380, 239477325926, 10195697735, 191394480186, 202823499808]
  | 3 => [376694308975, 132025090157, 137024765968, 148265173127, 119532224599, 48908337176, 116649230391, 161422770288, 353941520483, 43036377109, 139231428628, 281466961944, 234856382498, 102522617948, 35893936162, 188133539856, 310241656866, 164887134232, 325551718436, 85870379034, 185788858440, 158260199507, 121853968513, 213422899257, 34122367070, 329384460373, 371282477083, 374573957207, 57409863681, 307027312648, 338167726098, 130500460578, 136392081442, 170160881669, 217917227084, 264048214051, 162630860841, 17888247873, 27869249544, 73567895557, 222736351272, 223078776903, 231418232866, 254060724261, 74136092691, 206928740386, 267472863255, 363968200725, 210747850822, 138201268298, 221703831586, 255888064535, 308002029600, 49250369552, 264305508386, 301742882924, 237451739206, 76119015509, 329720987672, 353898922069, 356312678434, 82809323614, 172881215552, 361415573626]
  | 4 => [5196152900, 136474984521, 42809819157, 215239295034, 237260177472, 330991468549, 93441622037, 265403039778, 26608992291, 228286070839, 342365306910, 73970745379, 94400348277, 37564514403, 46284996642, 48177086498, 278791192632, 137908518962, 245047951430, 176273948805, 208869195780, 60664578080, 123362607122, 153784746055, 172462964754, 163100164130, 120097472576, 207594258466, 8841068608, 327941226551, 218784006218, 19117768738, 365162004514, 248927682634, 133225054297, 346000588835, 346316472338, 235255431173, 316568436760, 207575515141, 147235078223, 345624150039, 347246362701, 76707725410, 340995211368, 138740367460, 22193242146, 260131848247, 315511406632, 327650705429, 263773880354, 265180807229, 283154514020, 20306198562, 236364497048, 316208775186, 39250690149, 349991600231, 369212981272, 370275319832, 381410345058, 172864241698, 280162205712, 319767707666]
  | 5 => [105542254718, 301786529818, 147639500933, 263784103970, 266900930630, 356374806544, 94582865954, 210182144062, 265412870231, 25467224149, 55063281698, 205271466092, 366200160272, 5103353921, 15936979025, 308570488943, 361461907518, 115055460386, 337743773753, 36734828565, 316013019154, 105781788706, 205170212898, 87865294874, 131267035210, 312476172436, 203810799637, 314149765154, 17396203603, 137067560976, 73963864123, 105534259325, 132423286876, 225148141713, 357773869120, 363234787352, 365126877285, 13298958410, 114260574278, 185515704325, 194770239546, 55133601849, 68259938328, 294143524922, 83203653702, 132074176576, 358638485605, 264560115724, 183458201608, 314872365177, 32598130706, 31260147736, 377125863543, 267728846866, 18505269332, 349702979715, 56451792930, 72952774730, 189433511955, 229359550489, 288392019984, 214941368365, 302828748952, 165606850695]
  | 6 => [166826016906, 172065357880, 109873725531, 64579895388, 76505874493, 87177429055, 114179506200, 200821768340, 376036327516, 380433334421, 40099643397, 130775056469, 339630096454, 95188156450, 200136720389, 209920065637, 247315693603, 86441394297, 352627589141, 382176067588, 97791246370, 240245735528, 302755152008, 346709164143, 20714029080, 21161312342, 306159222818, 319960449124, 98881699940, 101226250334, 203217961081, 207594848343, 239681273979, 142797832324, 57802424386, 18687131733, 19810942981, 233357115426, 172168773693, 210479939608, 184024563780, 383480758290, 8354005052, 197306155042, 208099409939, 24607588357, 136285192233, 345955237984, 68523720728, 156268101724, 181126561808, 228849483884, 10747772994, 36096573501, 261592055879, 317289005111, 142478737479, 234526277666, 281184239727]
  | _ => []
def Sd2_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd2_0_cpT_L6_g0 (c % 8)
  | 1 => Sd2_0_cpT_L6_g1 (c % 8)
  | 2 => Sd2_0_cpT_L6_g2 (c % 8)
  | _ => []
def Sd2_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [40080244810, 125478174754, 151705223203, 32410632213, 103053000792, 134002835488, 157603856419, 278796959776, 96607535143, 102506168325, 109739245602, 420645306403, 174374518866, 100130291786, 216003379216, 332140904512, 113597153299, 153163268112, 72566833186, 118939058270, 128783155339, 274064343127, 360955838485, 486149062677, 489321988238, 302162837565, 465869078599, 136953594020, 196375085198, 294950862935, 89816957002, 138612572165, 293277073440, 313308872738, 432938549282, 457441017956, 81420353560, 136619622573, 153740116042, 483439607879, 102319915137, 492651413520, 347850801168, 324008083472, 347044839566, 205442580485, 278675193890, 273065771040, 341424799906, 125779443786, 459320787041, 64020742208, 48477896866, 181800337442, 330377658400, 359198949433, 342408167583, 320392200300, 305235755078, 344456626200, 345275957303, 65258192970, 378688962584, 14765916317]
  | 1 => [199147651234, 321637253154, 333893664839, 487808303122, 222617010194, 492624609448, 43642781811, 60218998948, 435432390739, 190193270858, 344257527812, 15345123486, 98877767684, 211092832288, 309861810192, 376150032416, 19797377183, 82645745738, 213709422615, 364374392906, 405453930598, 171018158126, 478457954361, 197285642319, 264246263966, 31231180861, 135811432530, 481450459157, 49125523567, 158478893185, 265411887136, 416076857376, 204300025989, 222720622706, 365785186434, 383030263980, 455973208098, 280132321341, 485969690645, 111706636362, 120405426306, 254595432510, 263739015202, 310687498265, 63485509706, 65307738137, 395980308512, 42190831634, 114494144535, 174511751239, 398885847059, 419270230068, 478691721363, 486123045033, 216477204554, 398916321403, 50036670499, 236641714210, 384910032984, 448950632452, 460662046781, 472059936789, 57638912024, 125227499525]
  | 2 => [256475201614, 275892469834, 82536235075, 215444881442, 316544647247, 192705986594, 268179668997, 415890014376, 404206387235, 358697795667, 119014752425, 182470574114, 400796090462, 208849141794, 293635555486, 417968488512, 49889083503, 81842339844, 199738916928, 192044400672, 227595452450, 444771401763, 124493234247, 384739246115, 449026654240, 33913634837, 1212547107, 127995281482, 181874851858, 393322823754, 116212432960, 467569082446, 288378191984, 313952043175, 404138098722, 175384887414, 347163066494, 419156525077, 35563896992, 135735869555, 66786164771, 289199620207, 95263522851, 220379480080, 342193143842, 342535634996, 32227655714, 19520815245, 22740205603, 448113803334, 164231708690, 173844332702, 450894495779, 467470712848, 388457824413, 45409501266, 228561190930, 120471552035, 90801832038, 277230518293, 313294651466, 334658666551, 349651075231, 351285411875]
  | 3 => [150214541344, 420793483351, 189730390077, 93022322817, 407448125504, 4960813130, 68425089107, 127846580311, 293109628992, 312478662726, 469641461908, 482007318698, 51246661696, 201911632036, 209585832057, 345802145866, 482909421642, 85494333461, 305666326551, 414543773728, 46140424263, 354474590279, 9076604963, 189113696327, 40899444771, 62290395141, 141999210531, 487666745378, 62085136400, 86901522471, 137540927658, 159247630354, 372813070371, 470737223696, 491406884899, 173829324805, 278516334679, 326738772002, 380111880263, 424658534446, 45769621522, 295502151819, 406617063458, 434214666319, 179278774318, 298392617034, 403828310050, 323024060480, 470833168458, 470544416803, 457759195170, 476360999026, 94672388160, 356058595417, 76860162204, 141238796352, 230981238898, 243104743488, 413262151698, 121219186722, 379861205074, 423327694864, 344745771013, 7329415187]
  | 4 => [153745358910, 12113215543, 87677010086, 216310939667, 287553552408, 428144721991, 492005883968, 90152435776, 201795239968, 373047033927, 414802968597, 90845216802, 207156346885, 390972309525, 104347926549, 300686245920, 336578150566, 224720388100, 336176611395, 259435528208, 405272723626, 418052505761, 90796851267, 341178777634, 455362150432, 295845888034, 369277272088, 323185410069, 29706616896, 82443239428, 246248046722, 271391391818, 347548352530, 238141571107, 422154993735, 448771063840, 399900774, 112248619079, 142956560455, 191150358553, 457241919606, 129970798610, 393212723341, 408539234378, 45546733639, 81613553810, 259597271211, 287277449290, 319018762409, 396326469706, 131135176768, 136829468704, 190979440672, 287494438944, 170486005933, 267891638343, 297460236399, 354405974142, 42806804640, 199618134050, 222424858716, 281846349828, 479248777248, 99603447840]
  | 5 => [166851379216, 466383667221, 103970898050, 207363964952, 309464989715, 133316018275, 229120671801, 48873209881, 228263526529, 27019575457, 469688516777, 455356710982, 304665002058, 49358897280, 125075259427, 478021812264, 42518904856, 408011931669, 432516104196, 25192759385, 108714786850, 139597250727, 151954653219, 411371962389, 82459557912, 99772792866, 200872558738, 437201403968, 65244954691, 32322355235, 376976244752, 412245688391, 151898554386, 302549041168, 334851604582, 460593430567, 476884369556, 27072528517, 171301339171, 227625926756, 331360698373, 482025668682, 43071897621, 288669433984, 421786681376, 67207364687, 202925867034, 160234602607, 246176219302, 480789594147, 257891041296, 421941870624, 61406642208, 182862676139, 377092440138, 264097234978, 432899620885, 459735114, 304555491395, 440032886907, 66202763282, 145690263644, 154991263765, 487018070050]
  | 6 => [71412482083, 122840088747, 11290869784, 112390635614, 115936395338, 334128480330, 406029140003, 449845657634, 117905227808, 199795015758, 478752669751, 205693648915, 238166409349, 82778128549, 160988266558, 159180390479, 350014537802, 186129186840, 118287826976, 83903053859, 60148678727, 156865069120, 331679269029, 466063458325, 222882037795, 80980344864, 94652596295, 305121394734, 368577216546, 398536146968, 467789414474, 450463268976, 12174491694, 46952153104, 417077657632, 274863292450, 217954254903, 319054020686, 359885438994, 361363734552, 356823859314, 484641407059, 137079357458, 4455465044, 211094011978, 365302906972, 424724398084, 153215172780, 243500777490, 320103186496, 452343038125, 24780341310, 162844246062, 335304785982, 21501575328, 125071917127, 464546955280, 11364925504, 193515618472, 320322797632, 462134050880, 136323399763, 169101230203, 239481913363]
  | 7 => [364447793168, 267953307683, 413111418991, 18937282600, 63311118370, 169602252915, 214546710642, 216639471683, 322143912082, 3506962506, 312299618336, 114690687008, 117501984814, 258379546781, 380879241324, 255107399809, 386830565481, 446252056706, 35331244053, 115225002093, 331732877370, 343723278360, 391154368537, 487907917848, 133632950444, 171881463882, 221207134243, 117579382800, 233036513354, 474562560064, 115166478352, 293246926922, 150458531979, 6236274752, 314179387427, 388385538122, 468658356256, 74362323011, 256987168847, 111718432802, 357971591242, 21705064483, 172266815527, 399359672459, 120161239092, 74546020376, 491772968983, 83670335523, 160684048419, 273675583585, 288568311900, 86048440394, 127604490264, 340795850787, 423302856815, 487481278535, 69369266192, 218965934209, 296930050176, 413874978927, 234868834404, 238945239196, 70934462546, 130355953775]
  | _ => []
def Sd2_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [168495218799, 214290530339, 245096316944, 121690783888, 241277337765, 231876263954, 56507760714, 486082543710, 7907049497, 364643614784, 446975639578, 312816107587, 363880316960, 443659911239, 468081049679, 154791444498, 220296445987, 447275794555, 240825008289, 310095970409, 123084734555, 281025708143, 160867483715, 254998282298, 223364317200, 371777929251, 403692584992, 291834822677, 361001320592, 392934588513, 79620735031, 91691876426, 263402946578, 365760086051, 279635165248, 283280670791, 492072140858, 81894375588, 103113687208, 45921468499, 143394340869, 413497163810, 176965288035, 475447492726, 50013405292, 330795516068, 216788828194, 274485608512, 451918889121, 313362481173, 191705645130, 233778118727, 406460366872, 429383221272, 22892838982, 298914545696, 412178776083, 449579515936, 105097592906, 165649317993, 230985171097, 51893174329, 142245953570, 263134445709]
  | 1 => [162614476832, 199264829528, 332783157282, 23850451018, 470671753221, 70829998158, 330734043170, 375628693520, 193504673824, 160458080428, 182898327722, 120888229959, 300794314792, 308957741195, 445703913635, 451459285107, 29759307828, 32023248958, 3237740643, 124188164120, 215150887006, 232111734805, 302229815370, 364085182499, 44420497556, 301682327719, 176344137851, 437565391016, 111558918176, 410138116255, 154694385680, 380373172307, 368865378413, 427164893258, 28661121040, 248557338768, 100846272547, 123485618285, 262987055161, 372965703750, 338824396874, 225547059232, 376442585176, 217424068632, 275518390293, 318523834456, 303562096675, 385612840995, 88989237267, 190089003086, 120519786517, 330515152935, 55107387547, 85975957536, 275521404944, 463759474759, 357221990461, 416643481667, 334409891934, 79839756457, 282565869584, 243691749410, 355040296995, 206339768382]
  | 2 => [461665796160, 65730314274, 364211011636, 110516895815, 183854039045, 447412961296, 368969318563, 479859179575, 55419207751, 101073748047, 189954523170, 200660746245, 309564014608, 116791902363, 769916980, 143468527640, 240393584804, 476234514503, 481391411216, 270585167946, 489146089488, 69716738126, 123646640132, 184050319394, 420671782996, 439062102071, 149892562970, 325595824163, 208795664416, 125704994880, 146877906962, 171164827722, 17580556371, 147114295405, 223979503680, 369261936784, 398793703450, 56187814045, 356102439067, 95086772259, 307044089872, 92496396458, 372235829272, 437648556114, 364966903882, 280487395389, 422772670592, 67892740167, 294337839215, 375796858914, 406504800280, 70404276382, 129825767552, 360241430562, 79272280223, 1390936175, 2153644176, 90247200842, 285124001871, 11728912520, 29445390352, 438658728003, 473719504900, 42099867718]
  | 3 => [225526218826, 401561485386, 461772292112, 86290333757, 145711824963, 252241444938, 421070503957, 472721653881, 260630052896, 280495521920, 411295023136, 1242955811, 81152049309, 217938788505, 365972815927, 414893015166, 103293845664, 120340414485, 152060690543, 154831618119, 226593865783, 290413543495, 354102804504, 160746569815, 377176522768, 43979636771, 283753906250, 422173605923, 485829050402, 385214972066, 126353473600, 296381579331, 487150780498, 184472305755, 243724320803, 269628997666, 470723002400, 13365870675, 437853814803, 399331426388, 418396438549, 426948100266, 444486189202, 177429479442, 263397834787, 375150870586, 21576482832, 30208950288, 206205616152, 262267011155, 65507295267, 141200785500, 292245930141, 271596716150, 479574753436, 14811922555, 187275673605, 220648177776, 255073517603, 337940643914, 423782842459, 431224913939, 63309611072, 144584409235]
  | 4 => [232789966880, 381051011201, 453569609792, 125406937123, 482273722400, 143597305953, 297825075234, 9555738685, 136483700752, 263375552624, 480989413402, 312210751552, 382886740035, 392562343957, 462875721760, 188805218322, 269519486992, 171921113109, 313711132696, 349527539717, 382930780239, 180827652167, 356004266078, 55659659298, 295434715207, 344048664631, 469241888792, 190043455562, 80600957070, 289755955218, 390855721078, 417814020160, 491273650268, 383965659171, 431457501248, 82484527136, 249328238701, 115908149390, 25292308609, 96786448458, 221475307582, 189785309205, 314978533411, 179151437895, 209343152202, 413724901400, 84027179134, 149008810008, 141979025463, 329011691648, 66193915996, 203830591509, 169433563210, 256185925664, 364363055259, 397909950496, 355218686094, 184977915974, 415523930144, 85906948237, 372753760350, 204538052779, 288328581209, 1111621656]
  | 5 => [9130147996, 87721574505, 40987787282, 60710584391, 32623886394, 167365640284, 250218086461, 26893418530, 70586794048, 171865079891, 186857685027, 69186551896, 157075505168, 453439193259, 3815374869, 104915140643, 206505574548, 250012762117, 400677732426, 134065225760, 168734031877, 207321497762, 305844453440, 471579164825, 148120666199, 151407886368, 416266780764, 226199404697, 414386946135, 479964561529, 85072609374, 118629662794, 169007186007, 434920357970, 176792600608, 234958553211, 297000829069, 187365195810, 58363674787, 142736162982, 202157654160, 480930168856, 208385343523, 428360335384, 99564191815, 149161902154, 153287655463, 308683538514, 37104124003, 397951565859, 26077036565, 114483003424, 246831841314, 461475348496, 352827408528, 274096980042, 479796920394, 59501051975, 266697834669, 398224785555, 92568485922, 432043458651, 152845025427, 69099454496]
  | 6 => [219764424736, 227891085424, 487852670992, 117319991312, 295355875428, 342766518290, 419479224355, 256893583376, 364381536295, 431325446168, 101822103646, 195693576226, 361864626181, 367380267072, 78317224104, 205951271026, 277780103184, 183906336794, 486620594334, 296138113058, 64935166043, 358185762898, 74736992277, 66001567910, 425709207630, 71867236519, 128534183971, 284857073683, 385956839597, 71341965391, 77657735202, 269790150677, 370156961826, 89727434784, 32535216257, 155502510246, 363037261995, 103583121486, 27602714647, 107954307106, 178267684882, 269412139032, 12376997962, 392565555271, 325864849500, 421859426336, 489887105098, 45742686229, 141095272472, 361452273695, 116625309760, 306384732231, 69268078597, 146594922659, 251287044167, 394347216930, 310243688540, 363479302286, 449332248685, 304466493474, 143524167763, 208865263621, 355168813091, 146693423139]
  | 7 => [247793188899, 29893263430, 129897922624, 190600970319, 265378922656, 334378238085, 478607048739, 55179804833, 473688834064, 30370496536, 281675038744, 85947646026, 295571488857, 450838200336, 16373055644, 220945121452, 384722731082, 47379644503, 92510289982, 180084670637, 180114882595, 331771347049, 452329406538, 458027171874, 460961874082, 66100723744, 215582113954, 267258691730, 276673658938, 168221081635, 141308133408, 404945436802, 80480305186, 113123393568, 236831178875, 58112999485, 25907822613, 62016192528, 490205675675, 318961156195, 466408308770, 476746481698, 8827109411, 137837281445, 197258772635, 255872598087, 278194421794, 97323384848, 329381445655, 352537477175, 453637243013, 480046415890, 73339043864, 174438809761, 176896999547, 286690181207, 379966128198, 433702633550, 141518438518, 64932151360, 313176162406, 357292638243, 198274121763, 299373887523]
  | _ => []
def Sd2_0_cpT_L7_g2 : Nat → List Nat
  | 0 => [478352572562, 347928527003, 412062711882, 15875244114, 171646845002, 178776768606, 388283957280, 86344073287, 470421930058, 374065135635, 94866702355, 115149111336, 265814081651, 27903918104, 332149227544, 352042025113, 39769014277, 264776384594, 315624652832, 294849806423, 59095122073, 76342362144, 227007332384, 418723791013, 431362408522, 460584321095, 294693634122, 304405348384, 1902903383, 40604794944, 177463689313, 362598563861, 147715391562, 219801780259, 313149227116, 383560384574, 423411908632, 10743382021, 164704092192, 56192991395, 13680246858, 77488521352, 386967339042, 419628712010, 361723068440, 209764876441, 280479072277, 389870649438, 61102686373, 117916893219, 152572657751, 107895455828, 468742897756, 385440153678, 396126126154, 79110144167, 234408116264, 283973320728, 385073086579, 84785102880, 90617085956, 152014880842, 365258080280, 93501718563]
  | 1 => [172043272266, 278687645843, 472237342781, 238551826601, 205517684875, 264939176027, 35125395477, 47500689529, 151235920001, 201379414020, 233915940880, 253458186311, 271652487202, 403622723600, 467078545442, 490270556265, 190490214474, 154836008979, 435172868154, 51254329360, 64369197087, 110675820560, 112144744578, 456977809531, 10882908181, 99738320928, 136076132387, 231278117011, 237175898147, 250403291168, 317332521034, 57047056409, 106083778693, 415608930395, 136410497171, 390644695203, 477862363305, 288266125401, 296744190030, 227094429714, 421552128148, 470495985688, 276776157258, 356213194768, 440689950724, 169902211106, 343091576853, 231444774928, 250729398290, 261345574928, 120002904096, 442347159636]
  | _ => []
def Sd2_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd2_0_cpT_L7_g0 (c % 8)
  | 1 => Sd2_0_cpT_L7_g1 (c % 8)
  | 2 => Sd2_0_cpT_L7_g2 (c % 8)
  | _ => []
def Sd2_0_cpT_L8 : Nat → List Nat
  | 0 => [18986275176483, 20951691952144, 24265980313664, 25391130804288, 13990513868816, 5745084530704, 10475008229408, 7335179714592, 8030046715968, 1568121356304, 2660568924224, 4355332440099, 18888697970720, 2597358403619, 9349602738211, 13566214537232, 14419315326992, 6959206498336, 12722728468544, 15540229373987]
  | _ => []
def Sd2_0_cpT : Nat → Nat → List Nat
  | 4 => Sd2_0_cpT_L4
  | 5 => Sd2_0_cpT_L5
  | 6 => Sd2_0_cpT_L6
  | 7 => Sd2_0_cpT_L7
  | 8 => Sd2_0_cpT_L8
  | _ => fun _ => []
def Sd2_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 6, 8]
  | _ => []
def Sd2_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 4, 5, 10, 13, 13, 16, 17, 17, 20, 20, 21, 23, 23, 25, 31, 32, 37, 41, 43, 44, 45, 46, 47, 49, 52, 54, 56, 57, 57, 59, 62, 65, 65, 66, 69, 72, 73, 77, 79, 80, 81, 82, 87, 87, 87, 88, 90, 92, 93, 94, 95, 96, 100, 101, 103, 108, 111, 112, 117, 118]
  | 1 => [121, 122, 123, 126, 126, 130, 134, 136, 136, 140, 144, 147, 151, 155, 156, 156, 161, 162, 164, 165, 166]
  | _ => []
def Sd2_0_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 5, 9, 9, 11, 13, 14, 15, 15, 17, 17, 17, 19, 21, 22, 25, 28, 30, 33, 37, 39, 40, 43, 45, 47, 50, 52, 53, 55, 58, 58, 60, 62, 66, 67, 70, 71, 71, 72, 74, 75, 80, 83, 85, 87, 87, 89, 90, 94, 96, 97, 101, 103, 104, 105, 106, 111, 114, 118, 119, 121]
  | 1 => [125, 128, 129, 131, 132, 134, 134, 136, 139, 142, 143, 145, 147, 149, 152, 155, 158, 159, 161, 162, 163, 164, 166, 170, 174, 177, 180, 181, 184, 188, 193, 195, 198, 198, 201, 202, 205, 206, 206, 208, 209, 211, 213, 216, 217, 219, 219, 223, 224, 228, 228, 231, 232, 234, 236, 239, 240, 243, 246, 247, 249, 249, 252, 253]
  | 2 => [255, 256, 257, 261, 263, 267, 268, 268, 271, 273, 275, 278, 280, 282, 285, 286, 287, 289, 292, 294, 299, 299, 299, 300, 300, 302, 305, 307, 311, 313, 315, 317, 321, 321, 324, 326, 326, 326, 329, 330, 332, 335, 335, 337, 339, 340, 342, 342, 344, 348, 348, 350, 352, 354, 361, 364, 366, 369, 372, 372, 376, 377, 381, 383]
  | 3 => [383, 387, 388, 388, 389, 390, 395, 396, 397, 398, 401, 402, 404, 410, 412, 413, 413, 415, 419, 420, 422, 426, 427, 430, 431, 432, 433, 436, 438, 441, 443, 445, 451, 453, 454, 456, 458, 459, 461, 465, 467, 469, 471, 474, 478, 482, 484, 487, 492, 496, 496, 499, 499, 501, 501, 501, 504, 507, 509, 512, 514, 514, 516, 518]
  | 4 => [519, 525, 530, 532, 534, 536, 538, 540, 544, 544, 545, 545, 547, 549, 551, 553, 555, 556, 556, 557, 563, 566, 566, 567, 570, 572, 574, 575, 580, 581, 584, 586, 588, 590, 593, 598, 602, 603, 603, 604, 607, 608, 611, 612, 614, 615, 618, 620, 622, 625, 627, 628, 629, 630, 631, 634, 635, 638, 642, 643, 649, 653, 654, 655]
  | 5 => [656, 658, 659, 662, 662, 665, 669, 669, 673, 673, 675, 678, 681, 681, 685, 688, 690, 691, 695, 696, 699, 702, 705, 708, 709, 709, 709, 711, 715, 718, 719, 721, 723, 725, 727, 728, 730, 734, 739, 742, 742, 744, 744, 744, 748, 750, 753, 755, 759, 763, 766, 770, 772, 776, 778, 779, 781, 781, 782, 785, 786, 788, 790, 791]
  | 6 => [792, 795, 796, 797, 798, 800, 804, 806, 808, 809, 809, 811, 811, 814, 816, 818, 821, 823, 824, 829, 829, 831, 834, 835, 835, 835, 839, 840, 841, 844, 846, 847, 850, 852, 857, 860, 861, 863, 867, 870, 871, 871, 872, 874, 877, 881, 885, 885, 892, 894, 897, 899, 901, 901, 903, 906, 908, 910, 910, 913, 915, 919, 922, 922]
  | 7 => [924, 926, 929, 931, 932, 934, 934, 936, 938, 940, 944, 946, 949, 949, 952, 952, 953, 954, 955, 958, 959, 959, 959, 959, 961, 963, 965, 967, 969, 972, 975, 975, 978, 981, 984, 985, 987, 989, 991, 991, 992, 994, 994, 994, 995, 998, 1000, 1003, 1003, 1006, 1007, 1010, 1011, 1013, 1015, 1018, 1020, 1022, 1023, 1025, 1027, 1028, 1031, 1037]
  | _ => []
def Sd2_0_cbT_L6_g1 : Nat → List Nat
  | 0 => [1039, 1040, 1043, 1044, 1045, 1049, 1052, 1053, 1059, 1060, 1061, 1066, 1066, 1069, 1073, 1073, 1075, 1076, 1078, 1081, 1085, 1086, 1086, 1089, 1094, 1094, 1095, 1096, 1097, 1101, 1103, 1103, 1104, 1106, 1108, 1110, 1111, 1111, 1111, 1113, 1114, 1114, 1116, 1117, 1119, 1119, 1119, 1123, 1124, 1126, 1127, 1129, 1129, 1131, 1131, 1134, 1134, 1137, 1138, 1138, 1140, 1143, 1147, 1148]
  | 1 => [1148, 1152, 1153, 1154, 1156, 1158, 1158, 1159, 1161, 1163, 1163, 1166, 1168, 1169, 1170, 1170, 1172, 1174, 1175, 1179, 1180, 1181, 1184, 1188, 1192, 1194, 1197, 1200, 1202, 1204, 1205, 1208, 1209, 1213, 1217, 1220, 1221, 1225, 1228, 1229, 1229, 1230, 1233, 1234, 1234, 1235, 1237, 1238, 1240, 1244, 1247, 1249, 1250, 1252, 1252, 1253, 1254, 1257, 1260, 1262, 1264, 1265, 1269, 1272]
  | 2 => [1273, 1277, 1280, 1282, 1282, 1286, 1288, 1291, 1293, 1294, 1296, 1297, 1299, 1299, 1301, 1305, 1306, 1308, 1310, 1310, 1311, 1313, 1314, 1317, 1319, 1319, 1320, 1323, 1325, 1326, 1330, 1330, 1330, 1333, 1333, 1336, 1337, 1341, 1344, 1346, 1350, 1351, 1353, 1353, 1357, 1359, 1359, 1360, 1361, 1363, 1365, 1367, 1370, 1372, 1374, 1381, 1385, 1385, 1388, 1391, 1392, 1394, 1395, 1397]
  | 3 => [1398, 1398, 1400, 1405, 1407, 1407, 1410, 1411, 1418, 1421, 1422, 1425, 1428, 1428, 1432, 1434, 1436, 1441, 1442, 1443, 1444, 1446, 1448, 1450, 1453, 1456, 1460, 1463, 1464, 1464, 1467]
  | _ => []
def Sd2_0_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd2_0_cbT_L6_g0 (c % 8)
  | 1 => Sd2_0_cbT_L6_g1 (c % 8)
  | _ => []
def Sd2_0_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 3, 8, 9, 10, 12, 13, 16, 18, 20, 25, 25, 27, 30, 30, 34, 36, 40, 40, 42, 43, 43, 44, 45, 47, 49, 51, 52, 54, 54, 54, 56, 57, 57, 57, 58, 61, 63, 65, 68, 69, 70, 70, 73, 75, 76, 78, 79, 80, 85, 87, 89, 90, 91, 92, 94, 96, 101, 103, 108, 108, 111, 113, 118]
  | 1 => [120, 121, 122, 126, 126, 130, 133, 136, 137, 138, 141, 141, 141, 144, 147, 148, 150, 153, 153, 154, 156, 158, 160, 161, 163, 166, 168, 170, 171, 174, 175, 176, 176, 178, 179, 179, 182, 183, 185, 186, 186, 192, 194, 195, 197, 202, 204, 209, 212, 214, 216, 216, 220, 221, 227, 232, 236, 237, 239, 241, 242, 243, 244, 246]
  | 2 => [251, 254, 255, 257, 261, 262, 263, 267, 269, 270, 273, 275, 278, 279, 279, 280, 281, 283, 283, 283, 283, 283, 284, 284, 289, 292, 297, 297, 298, 298, 300, 306, 310, 312, 314, 319, 322, 325, 327, 329, 330, 331, 332, 333, 336, 339, 341, 343, 343, 344, 348, 349, 352, 356, 356, 357, 362, 365, 367, 370, 372, 375, 377, 377]
  | 3 => [380, 383, 383, 384, 384, 386, 389, 392, 395, 397, 397, 397, 399, 399, 401, 402, 403, 404, 407, 408, 408, 409, 413, 415, 416, 419, 420, 424, 424, 426, 427, 427, 431, 432, 435, 438, 441, 445, 445, 446, 449, 451, 457, 459, 463, 466, 467, 472, 475, 478, 479, 480, 481, 483, 485, 487, 489, 490, 492, 493, 495, 498, 499, 504]
  | 4 => [508, 510, 515, 517, 518, 520, 523, 524, 527, 530, 530, 532, 534, 536, 538, 539, 542, 545, 546, 546, 549, 550, 551, 551, 554, 554, 556, 558, 561, 562, 565, 566, 566, 570, 572, 572, 573, 576, 579, 581, 584, 585, 587, 592, 594, 600, 601, 601, 602, 604, 606, 608, 610, 612, 616, 617, 619, 622, 624, 626, 628, 631, 632, 634]
  | 5 => [635, 637, 639, 640, 641, 641, 641, 643, 646, 648, 653, 654, 659, 659, 661, 664, 666, 668, 669, 672, 672, 672, 673, 677, 679, 681, 681, 684, 685, 687, 687, 691, 694, 695, 699, 699, 703, 705, 707, 710, 710, 712, 715, 720, 727, 728, 729, 733, 734, 736, 737, 740, 741, 743, 746, 746, 747, 749, 750, 754, 757, 759, 759, 759]
  | 6 => [766, 771, 773, 773, 775, 779, 779, 783, 785, 786, 786, 789, 791, 792, 795, 796, 800, 801, 803, 805, 806, 809, 811, 812, 814, 814, 816, 818, 820, 820, 820, 823, 824, 825, 826, 827, 828, 828, 829, 830, 831, 834, 836, 839, 843, 846, 848, 851, 856, 859, 862, 862, 866, 869, 870, 874, 874, 875, 876, 880, 880, 882, 883, 886]
  | 7 => [886, 887, 889, 889, 889, 891, 892, 894, 895, 899, 903, 903, 906, 906, 910, 913, 915, 916, 918, 918, 919, 921, 921, 921, 925, 925, 926, 929, 930, 930, 933, 934, 938, 940, 943, 944, 946, 948, 948, 952, 955, 956, 959, 961, 963, 967, 969, 971, 971, 974, 975, 977, 978, 985, 986, 989, 990, 992, 995, 996, 999, 999, 1002, 1007]
  | _ => []
def Sd2_0_cbT_L7_g1 : Nat → List Nat
  | 0 => [1012, 1018, 1018, 1018, 1019, 1020, 1021, 1022, 1025, 1027, 1029, 1031, 1033, 1034, 1037, 1040, 1043, 1044, 1050, 1052, 1056, 1059, 1061, 1063, 1064, 1066, 1068, 1069, 1072, 1074, 1075, 1077, 1079, 1083, 1086, 1087, 1087, 1091, 1092, 1094, 1095, 1097, 1099, 1099, 1104, 1105, 1107, 1112, 1119, 1122, 1123, 1125, 1125, 1127, 1130, 1133, 1135, 1138, 1140, 1140]
  | _ => []
def Sd2_0_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd2_0_cbT_L7_g0 (c % 8)
  | 1 => Sd2_0_cbT_L7_g1 (c % 8)
  | _ => []
def Sd2_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 0, 4, 5, 5, 7, 8, 9, 11, 13, 17, 20]
  | _ => []
def Sd2_0_cbT : Nat → Nat → List Nat
  | 4 => Sd2_0_cbT_L4
  | 5 => Sd2_0_cbT_L5
  | 6 => Sd2_0_cbT_L6
  | 7 => Sd2_0_cbT_L7
  | 8 => Sd2_0_cbT_L8
  | _ => fun _ => []
def Sd2_0_cbAt (s b : Nat) : Nat := (Sd2_0_cbT s (b / 64)).getD (b % 64) 0
def Sd2_0_cpAt (s i : Nat) : Nat := (Sd2_0_cpT s (i / 64)).getD (i % 64) 0
def Sd2_0_cvAt (k : Nat) : Nat :=
  let e := (Sd2_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 7 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 7 s ws hint
  | 2 => checkCutEntry dom_d6_0 roots_d6_0 7 s ws hint
  | 3 => checkCutEntry dom_d66_0 roots_d66_0 7 s ws hint
  | 4 => checkCutEntry dom_d10_0 roots_d10_0 6 s ws hint
  | 5 => checkCutEntry dom_d18_16 roots_d18_16 6 s ws hint
  | 6 => checkCutEntry dom_d34_0 roots_d34_0 6 s ws hint
  | 7 => checkCutEntry dom_d7_4 roots_d7_4 5 s ws hint
  | 8 => checkCutEntry dom_d11_1 roots_d11_1 5 s ws hint
  | 9 => checkCutEntry dom_d75_1 roots_d75_1 4 s ws hint
  | 10 => checkCutEntry dom_d35_1 roots_d35_1 5 s ws hint
  | 11 => checkCutEntry dom_d26_16 roots_d26_16 5 s ws hint
  | 12 => checkCutEntry dom_d39_1 roots_d39_1 4 s ws hint
  | 13 => checkCutEntry dom_d71_1 roots_d71_1 4 s ws hint
  | 14 => checkCutEntry dom_d90_16 roots_d90_16 4 s ws hint
  | 15 => checkCutEntry dom_d39_0 roots_d39_0 4 s ws hint
  | 16 => checkCutEntry dom_d38_4 roots_d38_4 5 s ws hint
  | 17 => checkCutEntry dom_d39_4 roots_d39_4 4 s ws hint
  | 18 => checkCutEntry dom_d19_0 roots_d19_0 4 s ws hint
  | 19 => checkCutEntry dom_d67_0 roots_d67_0 4 s ws hint
  | _ => false
def Sd2_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd2_0_cpAt s) (fun k => Sd2_0_checkCutByIdx s ws (Sd2_0_cvAt k)) (h1 / Sd2_0_CM s) 12
    (Sd2_0_cbAt s (h1 % Sd2_0_CM s)) (Sd2_0_cbAt s (h1 % Sd2_0_CM s + 1))
def Sd2_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_0_cutHitH s (hk 0 ws) ws
theorem Sd2_0_cutHitH_sound {u ys} (h : Sd2_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := by
  unfold Sd2_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd2_0_checkCutByIdx u ys (Sd2_0_cvAt k) = true := hk1
  unfold Sd2_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d71_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d90_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d38_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · contradiction
theorem Sd2_0_cutHit_sound {u ys} (h : Sd2_0_cutHit u ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := Sd2_0_cutHitH_sound h
def Sd2_0_symsG : List (List (Nat × Nat)) := []
theorem Sd2_0_symsG_ok : Sd2_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d2_0 == dom_d2_0) && (applyMoves ms Sd2_0_goalM == Sd2_0_goalM)) = true := by decide +kernel
def Sd2_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd2_0_xsG : List Nat := []
def Sd2_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd2_0_symsG cz (hk 0 cz)
def Sd2_0_oriC (zs : List Nat) : List Nat := capply dom_d2_0 Sd2_0_goalM (csel (ckeys Sd2_0_xsG Sd2_0_goalM zs) Sd2_0_netG) zs
def Sd2_0_ori (zs : List Nat) : List Nat := Sd2_0_oriP (Sd2_0_oriC zs)
theorem Sd2_0_ori_ok {u ys} (h : RunD dom_d2_0 Sd2_0_goalM u ys) : RunD dom_d2_0 Sd2_0_goalM u (Sd2_0_ori ys) :=
  pickMin_runD 0 (Sd2_0_oriC ys) (capply_runD (csel (ckeys Sd2_0_xsG Sd2_0_goalM ys) Sd2_0_netG) ys h) Sd2_0_symsG (Sd2_0_oriC ys) (hk 0 (Sd2_0_oriC ys)) Sd2_0_symsG_ok (capply_runD (csel (ckeys Sd2_0_xsG Sd2_0_goalM ys) Sd2_0_netG) ys h)
def Sd2_0_Z (s : Nat) := bar dom_d2_0 Sd2_0_goalM Sd2_0_pairsG Sd2_0_r1sG Sd2_0_r2sG Sd2_0_mpG Sd2_0_SD Sd2_0_SS Sd2_0_NN Sd2_0_htAt Sd2_0_idxH Sd2_0_ori 0 Sd2_0_pool6G Sd2_0_cutHitH s
theorem Sd2_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 0 i = true := by omega
theorem Sd2_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 1 i = true := by omega
theorem Sd2_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 2 i = true := by omega
theorem Sd2_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 3 i = true := by omega
theorem Sd2_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 4 i = true := by omega
theorem Sd2_0_z5_0 : span (Sd2_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd2_0_z5_1 : span (Sd2_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd2_0_z5_2 : span (Sd2_0_Z 5) 2 8 = true := by decide +kernel
theorem Sd2_0_z5 : ∀ i, 0 ≤ i → i < 10 → Sd2_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd2_0_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd2_0_z5_1 i (by omega) (by omega) else span_ok Sd2_0_z5_2 i (by omega) (by omega)))
theorem Sd2_0_z6_0 : span (Sd2_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd2_0_z6_1 : span (Sd2_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd2_0_z6_2 : span (Sd2_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd2_0_z6_3 : span (Sd2_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd2_0_z6_4 : span (Sd2_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd2_0_z6_5 : span (Sd2_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd2_0_z6_6 : span (Sd2_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd2_0_z6_7 : span (Sd2_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd2_0_z6_8 : span (Sd2_0_Z 6) 4 32 = true := by decide +kernel
theorem Sd2_0_z6_9 : span (Sd2_0_Z 6) 4 36 = true := by decide +kernel
theorem Sd2_0_z6_10 : span (Sd2_0_Z 6) 4 40 = true := by decide +kernel
theorem Sd2_0_z6_11 : span (Sd2_0_Z 6) 4 44 = true := by decide +kernel
theorem Sd2_0_z6_12 : span (Sd2_0_Z 6) 4 48 = true := by decide +kernel
theorem Sd2_0_z6_13 : span (Sd2_0_Z 6) 4 52 = true := by decide +kernel
theorem Sd2_0_z6_14 : span (Sd2_0_Z 6) 4 56 = true := by decide +kernel
theorem Sd2_0_z6_15 : span (Sd2_0_Z 6) 4 60 = true := by decide +kernel
theorem Sd2_0_z6_16 : span (Sd2_0_Z 6) 4 64 = true := by decide +kernel
theorem Sd2_0_z6_17 : span (Sd2_0_Z 6) 4 68 = true := by decide +kernel
theorem Sd2_0_z6_18 : span (Sd2_0_Z 6) 4 72 = true := by decide +kernel
theorem Sd2_0_z6_19 : span (Sd2_0_Z 6) 4 76 = true := by decide +kernel
theorem Sd2_0_z6_20 : span (Sd2_0_Z 6) 4 80 = true := by decide +kernel
theorem Sd2_0_z6_21 : span (Sd2_0_Z 6) 4 84 = true := by decide +kernel
theorem Sd2_0_z6_22 : span (Sd2_0_Z 6) 4 88 = true := by decide +kernel
theorem Sd2_0_z6_23 : span (Sd2_0_Z 6) 4 92 = true := by decide +kernel
theorem Sd2_0_z6_24 : span (Sd2_0_Z 6) 4 96 = true := by decide +kernel
theorem Sd2_0_z6_25 : span (Sd2_0_Z 6) 4 100 = true := by decide +kernel
theorem Sd2_0_z6_26 : span (Sd2_0_Z 6) 4 104 = true := by decide +kernel
theorem Sd2_0_z6_27 : span (Sd2_0_Z 6) 4 108 = true := by decide +kernel
theorem Sd2_0_z6_28 : span (Sd2_0_Z 6) 4 112 = true := by decide +kernel
theorem Sd2_0_z6_29 : span (Sd2_0_Z 6) 4 116 = true := by decide +kernel
theorem Sd2_0_z6_30 : span (Sd2_0_Z 6) 4 120 = true := by decide +kernel
theorem Sd2_0_z6_31 : span (Sd2_0_Z 6) 2 124 = true := by decide +kernel
theorem Sd2_0_z6 : ∀ i, 0 ≤ i → i < 126 → Sd2_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 64 then (if h1 : i < 32 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok Sd2_0_z6_0 i (by omega) (by omega) else span_ok Sd2_0_z6_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok Sd2_0_z6_2 i (by omega) (by omega) else span_ok Sd2_0_z6_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok Sd2_0_z6_4 i (by omega) (by omega) else span_ok Sd2_0_z6_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok Sd2_0_z6_6 i (by omega) (by omega) else span_ok Sd2_0_z6_7 i (by omega) (by omega)))) else (if h2 : i < 48 then (if h3 : i < 40 then (if h4 : i < 36 then span_ok Sd2_0_z6_8 i (by omega) (by omega) else span_ok Sd2_0_z6_9 i (by omega) (by omega)) else (if h4 : i < 44 then span_ok Sd2_0_z6_10 i (by omega) (by omega) else span_ok Sd2_0_z6_11 i (by omega) (by omega))) else (if h3 : i < 56 then (if h4 : i < 52 then span_ok Sd2_0_z6_12 i (by omega) (by omega) else span_ok Sd2_0_z6_13 i (by omega) (by omega)) else (if h4 : i < 60 then span_ok Sd2_0_z6_14 i (by omega) (by omega) else span_ok Sd2_0_z6_15 i (by omega) (by omega))))) else (if h1 : i < 96 then (if h2 : i < 80 then (if h3 : i < 72 then (if h4 : i < 68 then span_ok Sd2_0_z6_16 i (by omega) (by omega) else span_ok Sd2_0_z6_17 i (by omega) (by omega)) else (if h4 : i < 76 then span_ok Sd2_0_z6_18 i (by omega) (by omega) else span_ok Sd2_0_z6_19 i (by omega) (by omega))) else (if h3 : i < 88 then (if h4 : i < 84 then span_ok Sd2_0_z6_20 i (by omega) (by omega) else span_ok Sd2_0_z6_21 i (by omega) (by omega)) else (if h4 : i < 92 then span_ok Sd2_0_z6_22 i (by omega) (by omega) else span_ok Sd2_0_z6_23 i (by omega) (by omega)))) else (if h2 : i < 112 then (if h3 : i < 104 then (if h4 : i < 100 then span_ok Sd2_0_z6_24 i (by omega) (by omega) else span_ok Sd2_0_z6_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok Sd2_0_z6_26 i (by omega) (by omega) else span_ok Sd2_0_z6_27 i (by omega) (by omega))) else (if h3 : i < 120 then (if h4 : i < 116 then span_ok Sd2_0_z6_28 i (by omega) (by omega) else span_ok Sd2_0_z6_29 i (by omega) (by omega)) else (if h4 : i < 124 then span_ok Sd2_0_z6_30 i (by omega) (by omega) else span_ok Sd2_0_z6_31 i (by omega) (by omega))))))
theorem Sd2_0_z7_0 : span (Sd2_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd2_0_z7_1 : span (Sd2_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd2_0_z7_2 : span (Sd2_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd2_0_z7_3 : span (Sd2_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd2_0_z7_4 : span (Sd2_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd2_0_z7_5 : span (Sd2_0_Z 7) 4 20 = true := by decide +kernel
theorem Sd2_0_z7_6 : span (Sd2_0_Z 7) 4 24 = true := by decide +kernel
theorem Sd2_0_z7_7 : span (Sd2_0_Z 7) 4 28 = true := by decide +kernel
theorem Sd2_0_z7_8 : span (Sd2_0_Z 7) 4 32 = true := by decide +kernel
theorem Sd2_0_z7_9 : span (Sd2_0_Z 7) 4 36 = true := by decide +kernel
theorem Sd2_0_z7_10 : span (Sd2_0_Z 7) 4 40 = true := by decide +kernel
theorem Sd2_0_z7_11 : span (Sd2_0_Z 7) 4 44 = true := by decide +kernel
theorem Sd2_0_z7_12 : span (Sd2_0_Z 7) 4 48 = true := by decide +kernel
theorem Sd2_0_z7_13 : span (Sd2_0_Z 7) 4 52 = true := by decide +kernel
theorem Sd2_0_z7_14 : span (Sd2_0_Z 7) 4 56 = true := by decide +kernel
theorem Sd2_0_z7_15 : span (Sd2_0_Z 7) 4 60 = true := by decide +kernel
theorem Sd2_0_z7_16 : span (Sd2_0_Z 7) 4 64 = true := by decide +kernel
theorem Sd2_0_z7_17 : span (Sd2_0_Z 7) 4 68 = true := by decide +kernel
theorem Sd2_0_z7_18 : span (Sd2_0_Z 7) 4 72 = true := by decide +kernel
theorem Sd2_0_z7_19 : span (Sd2_0_Z 7) 4 76 = true := by decide +kernel
theorem Sd2_0_z7_20 : span (Sd2_0_Z 7) 4 80 = true := by decide +kernel
theorem Sd2_0_z7_21 : span (Sd2_0_Z 7) 4 84 = true := by decide +kernel
theorem Sd2_0_z7_22 : span (Sd2_0_Z 7) 4 88 = true := by decide +kernel
theorem Sd2_0_z7_23 : span (Sd2_0_Z 7) 4 92 = true := by decide +kernel
theorem Sd2_0_z7_24 : span (Sd2_0_Z 7) 4 96 = true := by decide +kernel
theorem Sd2_0_z7_25 : span (Sd2_0_Z 7) 4 100 = true := by decide +kernel
theorem Sd2_0_z7_26 : span (Sd2_0_Z 7) 4 104 = true := by decide +kernel
theorem Sd2_0_z7_27 : span (Sd2_0_Z 7) 4 108 = true := by decide +kernel
theorem Sd2_0_z7_28 : span (Sd2_0_Z 7) 4 112 = true := by decide +kernel
theorem Sd2_0_z7_29 : span (Sd2_0_Z 7) 4 116 = true := by decide +kernel
theorem Sd2_0_z7_30 : span (Sd2_0_Z 7) 4 120 = true := by decide +kernel
theorem Sd2_0_z7_31 : span (Sd2_0_Z 7) 4 124 = true := by decide +kernel
theorem Sd2_0_z7_32 : span (Sd2_0_Z 7) 4 128 = true := by decide +kernel
theorem Sd2_0_z7_33 : span (Sd2_0_Z 7) 4 132 = true := by decide +kernel
theorem Sd2_0_z7_34 : span (Sd2_0_Z 7) 4 136 = true := by decide +kernel
theorem Sd2_0_z7_35 : span (Sd2_0_Z 7) 4 140 = true := by decide +kernel
theorem Sd2_0_z7_36 : span (Sd2_0_Z 7) 4 144 = true := by decide +kernel
theorem Sd2_0_z7_37 : span (Sd2_0_Z 7) 3 148 = true := by decide +kernel
theorem Sd2_0_z7 : ∀ i, 0 ≤ i → i < 151 → Sd2_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 76 then (if h1 : i < 36 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok Sd2_0_z7_0 i (by omega) (by omega) else span_ok Sd2_0_z7_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok Sd2_0_z7_2 i (by omega) (by omega) else span_ok Sd2_0_z7_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok Sd2_0_z7_4 i (by omega) (by omega) else span_ok Sd2_0_z7_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok Sd2_0_z7_6 i (by omega) (by omega) else (if h5 : i < 32 then span_ok Sd2_0_z7_7 i (by omega) (by omega) else span_ok Sd2_0_z7_8 i (by omega) (by omega))))) else (if h2 : i < 56 then (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd2_0_z7_9 i (by omega) (by omega) else span_ok Sd2_0_z7_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd2_0_z7_11 i (by omega) (by omega) else (if h5 : i < 52 then span_ok Sd2_0_z7_12 i (by omega) (by omega) else span_ok Sd2_0_z7_13 i (by omega) (by omega)))) else (if h3 : i < 64 then (if h4 : i < 60 then span_ok Sd2_0_z7_14 i (by omega) (by omega) else span_ok Sd2_0_z7_15 i (by omega) (by omega)) else (if h4 : i < 68 then span_ok Sd2_0_z7_16 i (by omega) (by omega) else (if h5 : i < 72 then span_ok Sd2_0_z7_17 i (by omega) (by omega) else span_ok Sd2_0_z7_18 i (by omega) (by omega)))))) else (if h1 : i < 112 then (if h2 : i < 92 then (if h3 : i < 84 then (if h4 : i < 80 then span_ok Sd2_0_z7_19 i (by omega) (by omega) else span_ok Sd2_0_z7_20 i (by omega) (by omega)) else (if h4 : i < 88 then span_ok Sd2_0_z7_21 i (by omega) (by omega) else span_ok Sd2_0_z7_22 i (by omega) (by omega))) else (if h3 : i < 100 then (if h4 : i < 96 then span_ok Sd2_0_z7_23 i (by omega) (by omega) else span_ok Sd2_0_z7_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok Sd2_0_z7_25 i (by omega) (by omega) else (if h5 : i < 108 then span_ok Sd2_0_z7_26 i (by omega) (by omega) else span_ok Sd2_0_z7_27 i (by omega) (by omega))))) else (if h2 : i < 132 then (if h3 : i < 120 then (if h4 : i < 116 then span_ok Sd2_0_z7_28 i (by omega) (by omega) else span_ok Sd2_0_z7_29 i (by omega) (by omega)) else (if h4 : i < 124 then span_ok Sd2_0_z7_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok Sd2_0_z7_31 i (by omega) (by omega) else span_ok Sd2_0_z7_32 i (by omega) (by omega)))) else (if h3 : i < 140 then (if h4 : i < 136 then span_ok Sd2_0_z7_33 i (by omega) (by omega) else span_ok Sd2_0_z7_34 i (by omega) (by omega)) else (if h4 : i < 144 then span_ok Sd2_0_z7_35 i (by omega) (by omega) else (if h5 : i < 148 then span_ok Sd2_0_z7_36 i (by omega) (by omega) else span_ok Sd2_0_z7_37 i (by omega) (by omega)))))))
theorem Sd2_0_z8_0 : span (Sd2_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd2_0_z8_1 : span (Sd2_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd2_0_z8_2 : span (Sd2_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd2_0_z8_3 : span (Sd2_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd2_0_z8_4 : span (Sd2_0_Z 8) 4 16 = true := by decide +kernel
theorem Sd2_0_z8_5 : span (Sd2_0_Z 8) 4 20 = true := by decide +kernel
theorem Sd2_0_z8_6 : span (Sd2_0_Z 8) 3 24 = true := by decide +kernel
theorem Sd2_0_z8 : ∀ i, 0 ≤ i → i < 27 → Sd2_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd2_0_z8_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd2_0_z8_1 i (by omega) (by omega) else span_ok Sd2_0_z8_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd2_0_z8_3 i (by omega) (by omega) else span_ok Sd2_0_z8_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd2_0_z8_5 i (by omega) (by omega) else span_ok Sd2_0_z8_6 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z9 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 9) 1 0 = true)
theorem Sd2_0_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd2_0_NN s, Sd2_0_Z s i = true := by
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
  · exact fun i hi => Sd2_0_z9 i (Nat.zero_le i) hi
def Sd2_0_RootG (s : Nat) : Bool :=
  scr dom_d2_0 Sd2_0_goalM s Sd2_0_pool6G Sd2_0_xsM || Sd2_0_cutHit s (Sd2_0_ori Sd2_0_xsM) || found Sd2_0_SS Sd2_0_NN Sd2_0_idx s (Sd2_0_ori Sd2_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_rootChecked : span Sd2_0_RootG 5 5 = true := by decide +kernel
theorem Sd2_0_proper_failG : ∀ zs ∈ Sd2_0_xsM.sublists, zs ≠ Sd2_0_xsM → unorientedCov Sd2_0_pairsG zs = false := by decide +kernel
theorem Sd2_0_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d2_0 Sd2_0_goalM s Sd2_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_0_rootChecked s hmin (by omega)
  unfold Sd2_0_RootG at hr
  rw [scr_no Sd2_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_0_cutHit_sound hcut (Sd2_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_0_SD_eq (by decide +kernel) Sd2_0_ori_ok Sd2_0_cutHitH_sound Sd2_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_0_ori_ok h))
theorem Sd2_0_noCircuit : Lower dom_d2_0 roots_d2_0 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd2_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd2_0_proper_failG Sd2_0_noRunFull
theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 10 := Sd2_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14757395258967641292 * 18446744073709551616 + 14757395258967641292), 33, 35)] (by decide +kernel) (by decide +kernel) low_d2_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_111180__k11_aux

theorem PEqualNP.Outside.V_meta_111180__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253974979796239486994612224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253974979796239486994612224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_111180__k11_aux.upper, PEqualNP.Outside.V_meta_111180__k11_aux.lower⟩
