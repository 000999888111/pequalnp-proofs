import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101974__k11_aux

def tabT : ℕ := 0xffeefaaaeccc0000 * 2 ^ 64 + 0xf000f00000000000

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

def dom_d74_72 : Nat := (3674993371882992384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_72 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd74_72_pairsG : List (Nat × Nat) := [(73, 105), (76, 108), (77, 93), (77, 109), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (104, 105), (104, 108), (104, 120)]
set_option maxRecDepth 100000 in
def Sd74_72_r1sG : List Nat := [73, 76, 77, 77, 88, 89, 89, 92, 92, 104, 104, 104]
set_option maxRecDepth 100000 in
def Sd74_72_r2sG : List Nat := [105, 108, 93, 109, 120, 93, 121, 93, 124, 105, 108, 120]
def Sd74_72_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd74_72_pool6G : List Nat := []
def Sd74_72_xsM : List Nat := roots_d74_72.map (· &&& dom_d74_72)
def Sd74_72_goalM : Nat := goalT &&& dom_d74_72
def Sd74_72_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd74_72_dictT : Nat → List Nat
  | 0 => [(2449995581255328256 * 18446744073709551616 + 0), (3458817291183992832 * 18446744073709551616 + 0), (3674937295934324736 * 18446744073709551616 + 0), (3674993371882979328 * 18446744073709551616 + 0), (3674937296739631104 * 18446744073709551616 + 0), (3674993371027341312 * 18446744073709551616 + 0), (3674937296789962752 * 18446744073709551616 + 0), (3458764514625847296 * 18446744073709551616 + 0), (3674990073348108288 * 18446744073709551616 + 0), (3674974680185307136 * 18446744073709551616 + 0), (56075093029632 * 18446744073709551616 + 0), (855651072 * 18446744073709551616 + 0), (3674993371597775360 * 18446744073709551616 + 0)]
  | _ => []
def Sd74_72_wireAt (i : Nat) : Nat := (Sd74_72_dictT (i / 64)).getD (i % 64) 0
def Sd74_72_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 5], [0, 1, 6, 5], [0, 7, 8, 5], [0, 1, 9, 5]]
  | _ => []
def Sd74_72_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 7, 1, 6, 5], [0, 1, 6, 5], [10, 0, 1, 5], [11, 0, 1, 6, 5], [0, 1, 6, 8, 5], [11, 0, 1, 6], [10, 0, 1, 6, 5], [0, 1, 6, 5, 12], [0, 1, 2, 6, 5]]
  | _ => []
def Sd74_72_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 5]]
  | _ => []
def Sd74_72_stT : Nat → Nat → List (List Nat)
  | 3 => Sd74_72_stT_L3
  | 4 => Sd74_72_stT_L4
  | 5 => Sd74_72_stT_L5
  | _ => fun _ => []
def Sd74_72_SS (s j : Nat) : List Nat := ((Sd74_72_stT s (j / 64)).getD (j % 64) []).map Sd74_72_wireAt
def Sd74_72_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd74_72_SS s j).map (fun w => (w, projBit Sd74_72_r1sG w, projBit Sd74_72_r2sG w))
theorem Sd74_72_SD_eq (s j : Nat) :
    Sd74_72_SD s j = (Sd74_72_SS s j).map (fun w => (w, projBit Sd74_72_r1sG w, projBit Sd74_72_r2sG w)) := rfl
def Sd74_72_htAt (s i : Nat) : Nat := hk 0 (Sd74_72_SS s i)
def Sd74_72_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd74_72_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 3, 4, 4, 4, 5]
  | _ => []
def Sd74_72_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 4, 4, 4, 5, 6, 6, 7, 7, 7, 8]
  | _ => []
def Sd74_72_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd74_72_btT : Nat → Nat → List Nat
  | 3 => Sd74_72_btT_L3
  | 4 => Sd74_72_btT_L4
  | 5 => Sd74_72_btT_L5
  | _ => fun _ => []
def Sd74_72_btAt (s b : Nat) : Nat := (Sd74_72_btT s (b / 64)).getD (b % 64) 0
def Sd74_72_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd74_72_htAt s) (Sd74_72_NN s) h1 4 (Sd74_72_btAt s (h1 % Sd74_72_BM s))
def Sd74_72_idx (s : Nat) (zs : List Nat) : Nat := Sd74_72_idxH s (hk 0 zs)
def Sd74_72_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd74_72_CM : Nat → Nat
  | _ => 1
def Sd74_72_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd74_72_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd74_72_cbAt (s b : Nat) : Nat := (Sd74_72_cbT s (b / 64)).getD (b % 64) 0
def Sd74_72_cpAt (s i : Nat) : Nat := (Sd74_72_cpT s (i / 64)).getD (i % 64) 0
def Sd74_72_cvAt (k : Nat) : Nat :=
  let e := (Sd74_72_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd74_72_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd74_72_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd74_72_cpAt s) (fun k => Sd74_72_checkCutByIdx s ws (Sd74_72_cvAt k)) (h1 / Sd74_72_CM s) 12
    (Sd74_72_cbAt s (h1 % Sd74_72_CM s)) (Sd74_72_cbAt s (h1 % Sd74_72_CM s + 1))
def Sd74_72_cutHit (s : Nat) (ws : List Nat) : Bool := Sd74_72_cutHitH s (hk 0 ws) ws
theorem Sd74_72_cutHitH_sound {u ys} (h : Sd74_72_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d74_72 Sd74_72_goalM u ys := by
  unfold Sd74_72_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd74_72_checkCutByIdx u ys (Sd74_72_cvAt k) = true := hk1
  unfold Sd74_72_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd74_72_cutHit_sound {u ys} (h : Sd74_72_cutHit u ys = true) : ¬ RunD dom_d74_72 Sd74_72_goalM u ys := Sd74_72_cutHitH_sound h
def Sd74_72_symsG : List (List (Nat × Nat)) := []
theorem Sd74_72_symsG_ok : Sd74_72_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d74_72 == dom_d74_72) && (applyMoves ms Sd74_72_goalM == Sd74_72_goalM)) = true := by decide +kernel
def Sd74_72_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (1, 2, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (0, 1, (723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
set_option maxRecDepth 100000 in
def Sd74_72_xsG : List Nat := [(2449995581255328256 * 18446744073709551616 + 0), (3458817291183992832 * 18446744073709551616 + 0), (3674937296789962752 * 18446744073709551616 + 0)]
def Sd74_72_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd74_72_symsG cz (hk 0 cz)
def Sd74_72_oriC (zs : List Nat) : List Nat := capply dom_d74_72 Sd74_72_goalM (csel (ckeys Sd74_72_xsG Sd74_72_goalM zs) Sd74_72_netG) zs
def Sd74_72_ori (zs : List Nat) : List Nat := Sd74_72_oriP (Sd74_72_oriC zs)
theorem Sd74_72_ori_ok {u ys} (h : RunD dom_d74_72 Sd74_72_goalM u ys) : RunD dom_d74_72 Sd74_72_goalM u (Sd74_72_ori ys) :=
  pickMin_runD 0 (Sd74_72_oriC ys) (capply_runD (csel (ckeys Sd74_72_xsG Sd74_72_goalM ys) Sd74_72_netG) ys h) Sd74_72_symsG (Sd74_72_oriC ys) (hk 0 (Sd74_72_oriC ys)) Sd74_72_symsG_ok (capply_runD (csel (ckeys Sd74_72_xsG Sd74_72_goalM ys) Sd74_72_netG) ys h)
def Sd74_72_Z (s : Nat) := bar dom_d74_72 Sd74_72_goalM Sd74_72_pairsG Sd74_72_r1sG Sd74_72_r2sG Sd74_72_mpG Sd74_72_SD Sd74_72_SS Sd74_72_NN Sd74_72_htAt Sd74_72_idxH Sd74_72_ori 0 Sd74_72_pool6G Sd74_72_cutHitH s
theorem Sd74_72_z0 : ∀ i, 0 ≤ i → i < 0 → Sd74_72_Z 0 i = true := by omega
theorem Sd74_72_z1 : ∀ i, 0 ≤ i → i < 0 → Sd74_72_Z 1 i = true := by omega
theorem Sd74_72_z2 : ∀ i, 0 ≤ i → i < 0 → Sd74_72_Z 2 i = true := by omega
theorem Sd74_72_z3_0 : span (Sd74_72_Z 3) 4 0 = true := by decide +kernel
theorem Sd74_72_z3_1 : span (Sd74_72_Z 3) 1 4 = true := by decide +kernel
theorem Sd74_72_z3 : ∀ i, 0 ≤ i → i < 5 → Sd74_72_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd74_72_z3_0 i (by omega) (by omega) else span_ok Sd74_72_z3_1 i (by omega) (by omega))
theorem Sd74_72_z4_0 : span (Sd74_72_Z 4) 4 0 = true := by decide +kernel
theorem Sd74_72_z4_1 : span (Sd74_72_Z 4) 4 4 = true := by decide +kernel
theorem Sd74_72_z4_2 : span (Sd74_72_Z 4) 1 8 = true := by decide +kernel
theorem Sd74_72_z4 : ∀ i, 0 ≤ i → i < 9 → Sd74_72_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd74_72_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd74_72_z4_1 i (by omega) (by omega) else span_ok Sd74_72_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd74_72_z5 : ∀ i, 0 ≤ i → i < 1 → Sd74_72_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd74_72_Z 5) 1 0 = true)
theorem Sd74_72_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd74_72_NN s, Sd74_72_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd74_72_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd74_72_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd74_72_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd74_72_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd74_72_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd74_72_z5 i (Nat.zero_le i) hi
def Sd74_72_RootG (s : Nat) : Bool :=
  scr dom_d74_72 Sd74_72_goalM s Sd74_72_pool6G Sd74_72_xsM || Sd74_72_cutHit s (Sd74_72_ori Sd74_72_xsM) || found Sd74_72_SS Sd74_72_NN Sd74_72_idx s (Sd74_72_ori Sd74_72_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd74_72_rootChecked : span Sd74_72_RootG 3 3 = true := by decide +kernel
theorem Sd74_72_proper_failG : ∀ zs ∈ Sd74_72_xsM.sublists, zs ≠ Sd74_72_xsM → unorientedCov Sd74_72_pairsG zs = false := by decide +kernel
theorem Sd74_72_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d74_72 Sd74_72_goalM s Sd74_72_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd74_72_rootChecked s hmin (by omega)
  unfold Sd74_72_RootG at hr
  rw [scr_no Sd74_72_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd74_72_cutHit_sound hcut (Sd74_72_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd74_72_SD_eq (by decide +kernel) Sd74_72_ori_ok Sd74_72_cutHitH_sound Sd74_72_checked s hs _ hf.1 (Run.perm hf.2 (Sd74_72_ori_ok h))
theorem Sd74_72_noCircuit : Lower dom_d74_72 roots_d74_72 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd74_72_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd74_72_proper_failG Sd74_72_noRunFull
theorem low_d74_72 : Lower dom_d74_72 roots_d74_72 goalT 6 := Sd74_72_noCircuit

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

def dom_d26_24 : Nat := (3674937296789962752 * 18446744073709551616 + 3674937296789962752)
set_option maxRecDepth 100000 in
def roots_d26_24 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_24 : Lower dom_d26_24 roots_d26_24 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449958197859975168 * 18446744073709551616 + 2449958197859975168), 92, 93)] (by decide +kernel) (by decide +kernel) low_d27_25

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449958197859975168 * 18446744073709551616 + 2449958197859975168), 77, 93)] (by decide +kernel) (by decide +kernel) low_d27_25

def dom_d10_8 : Nat := (3674993371882992384 * 18446744073709551616 + 3674993371882992384)
set_option maxRecDepth 100000 in
def roots_d10_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd10_8_pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (28, 60), (29, 61), (29, 93), (40, 44), (41, 45), (41, 105), (56, 60), (56, 120), (57, 61), (57, 121), (73, 105), (76, 108), (77, 93), (77, 109), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (104, 105), (104, 108), (104, 120)]
set_option maxRecDepth 100000 in
def Sd10_8_r1sG : List Nat := [12, 13, 28, 29, 29, 40, 41, 41, 56, 56, 57, 57, 73, 76, 77, 77, 88, 89, 89, 92, 92, 104, 104, 104]
set_option maxRecDepth 100000 in
def Sd10_8_r2sG : List Nat := [44, 45, 60, 61, 93, 44, 45, 105, 60, 120, 61, 121, 105, 108, 93, 109, 120, 93, 121, 93, 124, 105, 108, 120]
def Sd10_8_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd10_8_pool6G : List Nat := []
def Sd10_8_xsM : List Nat := roots_d10_8.map (· &&& dom_d10_8)
def Sd10_8_goalM : Nat := goalT &&& dom_d10_8
def Sd10_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd10_8_dictT : Nat → List Nat
  | 0 => [(2449995581221773312 * 18446744073709551616 + 0), (3458817290378674176 * 18446744073709551616 + 3458817290378674176), (3674937296739631104 * 18446744073709551616 + 0), (2449995581221773312 * 18446744073709551616 + 2449995581221773312), (3674937296739631104 * 18446744073709551616 + 3674937296739631104), (3674993371882992384 * 18446744073709551616 + 0), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (3674937296789962752 * 18446744073709551616 + 3674937296789962752), (3674993371564220416 * 18446744073709551616 + 0), (3602934678048219648 * 18446744073709551616 + 3602934678048219648), (3674993371832659968 * 18446744073709551616 + 0), (3458817291183992832 * 18446744073709551616 + 3458817291183992832), (3674993371027341312 * 18446744073709551616 + 3674993371027341312), (37383965778432 * 18446744073709551616 + 37383965778432), (2305878194122661888 * 18446744073709551616 + 2305878194122661888), (3602934678283104256 * 18446744073709551616 + 3602934678283104256), (3674993371832659968 * 18446744073709551616 + 3674993371832659968), (2449995580684894208 * 18446744073709551616 + 2449995580684894208), (3674993371564220416 * 18446744073709551616 + 3674993371564220416), (3674993371832647680 * 18446744073709551616 + 3674993371832647680), (216176081504318208 * 18446744073709551616 + 0), (144117387669545472 * 18446744073709551616 + 144117387669545472), (2449995581221765120 * 18446744073709551616 + 2449995581221765120), (1369115177760330496 * 18446744073709551616 + 1369115177760330496), (56075093029632 * 18446744073709551616 + 56075093029632), (216176080698999552 * 18446744073709551616 + 216176080698999552), (3674993371077673728 * 18446744073709551616 + 3674993371077673728), (50332416 * 18446744073709551616 + 50332416), (216176081504318208 * 18446744073709551616 + 216176081504318208), (855651072 * 18446744073709551616 + 855651072), (144117387132666368 * 18446744073709551616 + 144117387132666368), (56075948667648 * 18446744073709551616 + 56075948667648), (216176080648667136 * 18446744073709551616 + 216176080648667136), (3458817291234325248 * 18446744073709551616 + 3458817291234325248), (3674990073297776640 * 18446744073709551616 + 3674990073297776640), (805318656 * 18446744073709551616 + 805318656), (3458764513820540928 * 18446744073709551616 + 3458764513820540928), (570434048 * 18446744073709551616 + 570434048)]
  | _ => []
def Sd10_8_wireAt (i : Nat) : Nat := (Sd10_8_dictT (i / 64)).getD (i % 64) 0
def Sd10_8_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd10_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 1, 4, 5], [6, 1, 7, 8], [1, 9, 7, 10], [6, 1, 4, 10], [6, 1, 2, 10], [0, 11, 2, 12]]
  | _ => []
def Sd10_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 11, 7, 12, 8], [13, 11, 7, 12, 5], [14, 15, 7, 12, 5], [6, 1, 4, 12, 5], [6, 1, 4, 16, 5], [6, 1, 11, 7, 10], [17, 11, 7, 18, 5], [6, 1, 7, 10, 16], [6, 1, 7, 19, 5], [1, 9, 7, 16, 5], [20, 6, 11, 7, 12], [6, 11, 4, 12, 10], [21, 11, 7, 12, 5], [6, 11, 4, 12, 5], [6, 11, 2, 12, 10], [6, 1, 7, 10], [6, 1, 7, 12, 10], [22, 11, 7, 12, 5], [3, 11, 4, 12, 5]]
  | _ => []
def Sd10_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[23, 6, 11, 7, 12, 5], [24, 25, 6, 12, 5], [6, 11, 7, 12, 26, 5], [27, 6, 11, 7, 12, 5], [6, 11, 7, 12, 10], [14, 6, 1, 7, 12, 5], [28, 6, 11, 7, 12, 5], [29, 24, 6, 11, 5], [1, 11, 9, 7, 12, 5], [30, 6, 11, 7, 12, 5], [6, 11, 4, 12, 16, 5], [31, 6, 11, 7, 12, 5], [6, 1, 7, 16, 5], [29, 25, 6, 7, 5], [32, 6, 11, 7, 12, 5], [6, 11, 33, 7, 12, 5], [14, 17, 11, 7, 12, 5], [6, 1, 7, 12, 16, 5], [6, 1, 11, 7, 16, 5], [6, 11, 7, 34, 12, 5], [6, 11, 7, 12, 10, 16], [35, 6, 11, 7, 12, 5], [6, 11, 4, 7, 12, 5], [6, 11, 4, 12, 5], [6, 36, 11, 7, 12, 5], [37, 6, 11, 7, 12, 5], [6, 11, 7, 12, 19, 5]]
  | _ => []
def Sd10_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[17, 6, 11, 7, 12, 5], [29, 6, 11, 7, 5], [29, 6, 11, 7, 12, 5], [25, 6, 7, 12, 5], [6, 1, 11, 7, 12, 5], [24, 6, 11, 12, 5], [25, 6, 11, 7, 12, 5], [6, 11, 7, 12, 16, 5], [14, 6, 11, 7, 12, 5]]
  | _ => []
def Sd10_8_stT_L7 : Nat → List (List Nat)
  | 0 => [[6, 11, 7, 12, 5]]
  | _ => []
def Sd10_8_stT : Nat → Nat → List (List Nat)
  | 2 => Sd10_8_stT_L2
  | 3 => Sd10_8_stT_L3
  | 4 => Sd10_8_stT_L4
  | 5 => Sd10_8_stT_L5
  | 6 => Sd10_8_stT_L6
  | 7 => Sd10_8_stT_L7
  | _ => fun _ => []
def Sd10_8_SS (s j : Nat) : List Nat := ((Sd10_8_stT s (j / 64)).getD (j % 64) []).map Sd10_8_wireAt
def Sd10_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd10_8_SS s j).map (fun w => (w, projBit Sd10_8_r1sG w, projBit Sd10_8_r2sG w))
theorem Sd10_8_SD_eq (s j : Nat) :
    Sd10_8_SD s j = (Sd10_8_SS s j).map (fun w => (w, projBit Sd10_8_r1sG w, projBit Sd10_8_r2sG w)) := rfl
def Sd10_8_htAt (s i : Nat) : Nat := hk 0 (Sd10_8_SS s i)
def Sd10_8_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd10_8_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd10_8_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 4, 5, 5, 6, 6]
  | _ => []
def Sd10_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 3, 3, 3, 3, 5, 6, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 12, 13, 13, 13, 15, 16, 16, 17]
  | _ => []
def Sd10_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 3, 3, 7, 10, 11, 11, 13, 14, 14, 15, 16, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 21, 22, 22, 22, 23, 25, 25, 25, 26, 26]
  | _ => []
def Sd10_8_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 5, 6, 6, 7, 8, 8, 9, 9]
  | _ => []
def Sd10_8_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd10_8_btT : Nat → Nat → List Nat
  | 2 => Sd10_8_btT_L2
  | 3 => Sd10_8_btT_L3
  | 4 => Sd10_8_btT_L4
  | 5 => Sd10_8_btT_L5
  | 6 => Sd10_8_btT_L6
  | 7 => Sd10_8_btT_L7
  | _ => fun _ => []
def Sd10_8_btAt (s b : Nat) : Nat := (Sd10_8_btT s (b / 64)).getD (b % 64) 0
def Sd10_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd10_8_htAt s) (Sd10_8_NN s) h1 4 (Sd10_8_btAt s (h1 % Sd10_8_BM s))
def Sd10_8_idx (s : Nat) (zs : List Nat) : Nat := Sd10_8_idxH s (hk 0 zs)
def Sd10_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(827081216, 0), (2, 0), (0, 0), (1108103680, 0), (1, 0), (262401, 0), (3, 0), (1078739456, 0), (41216, 0), (24832, 0), (807168, 0), (57600, 0), (803072, 0), (295168, 0), (786688, 0), (262400, 0), (819456, 0)]
  | _ => []
def Sd10_8_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd10_8_cpT_L3 : Nat → List Nat
  | 0 => [104675610394624]
  | _ => []
def Sd10_8_cpT_L4 : Nat → List Nat
  | 0 => [27033410535426, 13374187438082, 8440236933120, 335315206144, 22822433718275, 25741636009991, 17579139399684, 22675746193409, 30287315992576, 4293225218049, 19395890118662, 26008476319748, 17614296317957, 22679176544258, 14291533955075, 24828959981572]
  | _ => []
def Sd10_8_cpT_L5 : Nat → List Nat
  | 0 => [4058361561089, 4534535847950, 5435160526857, 5493084323855, 7283901857794, 1798715867148, 2188957908994, 5259130568705, 7507929595906, 8054504751114, 8345882787841, 2965616590850, 4197644435457, 7165405233163, 3354268729345, 4609634336776, 4113098866694, 1447051788300, 1576535457794, 3227953659910, 3232153796609, 9477632884745, 4833665155087, 6496109199368, 8141449789445, 2214685704204, 3683911532550, 8689310498818, 3335631994886, 4721772134401, 5357431095307, 1361434378251, 5256633581579, 4097175846913, 5127493058568, 5193954951182, 8972894666753, 7169930035206, 904492679177, 2195347341314, 4052205174796, 7470727102466, 8640491290625, 2694795362305, 2806315876361, 6085338267649, 6701515079689, 1032229289994, 2070199074817, 3122932809739, 3123674939393, 567161913352, 9620514275344, 2903740383244, 3722181214221]
  | _ => []
def Sd10_8_cpT_L6 : Nat → List Nat
  | 0 => [9034434281474, 23008862535681, 16779389632514, 852325629954, 24594525585410, 25218545614850, 28087503421442, 9684970962946, 22736382263300, 23024685285377, 2630736281602, 21262217183236, 18908850749446, 30412586811394, 20463040069634]
  | _ => []
def Sd10_8_cpT : Nat → Nat → List Nat
  | 3 => Sd10_8_cpT_L3
  | 4 => Sd10_8_cpT_L4
  | 5 => Sd10_8_cpT_L5
  | 6 => Sd10_8_cpT_L6
  | _ => fun _ => []
def Sd10_8_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd10_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 6, 9, 9, 12, 14, 16]
  | _ => []
def Sd10_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 5, 6, 8, 11, 14, 16, 17, 17, 22, 22, 24, 25, 28, 29, 31, 33, 37, 38, 42, 43, 44, 47, 49, 51, 52, 53, 55]
  | _ => []
def Sd10_8_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 7, 10, 12, 14, 15, 15]
  | _ => []
def Sd10_8_cbT : Nat → Nat → List Nat
  | 3 => Sd10_8_cbT_L3
  | 4 => Sd10_8_cbT_L4
  | 5 => Sd10_8_cbT_L5
  | 6 => Sd10_8_cbT_L6
  | _ => fun _ => []
def Sd10_8_cbAt (s b : Nat) : Nat := (Sd10_8_cbT s (b / 64)).getD (b % 64) 0
def Sd10_8_cpAt (s i : Nat) : Nat := (Sd10_8_cpT s (i / 64)).getD (i % 64) 0
def Sd10_8_cvAt (k : Nat) : Nat :=
  let e := (Sd10_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd10_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d74_72 roots_d74_72 6 s ws hint
  | 1 => checkCutEntry dom_d26_24 roots_d26_24 5 s ws hint
  | 2 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 3 => checkCutEntry dom_d27_25 roots_d27_25 4 s ws hint
  | _ => false
def Sd10_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd10_8_cpAt s) (fun k => Sd10_8_checkCutByIdx s ws (Sd10_8_cvAt k)) (h1 / Sd10_8_CM s) 12
    (Sd10_8_cbAt s (h1 % Sd10_8_CM s)) (Sd10_8_cbAt s (h1 % Sd10_8_CM s + 1))
def Sd10_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd10_8_cutHitH s (hk 0 ws) ws
theorem Sd10_8_cutHitH_sound {u ys} (h : Sd10_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d10_8 Sd10_8_goalM u ys := by
  unfold Sd10_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd10_8_checkCutByIdx u ys (Sd10_8_cvAt k) = true := hk1
  unfold Sd10_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_25 _ hc
  · contradiction
theorem Sd10_8_cutHit_sound {u ys} (h : Sd10_8_cutHit u ys = true) : ¬ RunD dom_d10_8 Sd10_8_goalM u ys := Sd10_8_cutHitH_sound h
def Sd10_8_symsG : List (List (Nat × Nat)) := []
theorem Sd10_8_symsG_ok : Sd10_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d10_8 == dom_d10_8) && (applyMoves ms Sd10_8_goalM == Sd10_8_goalM)) = true := by decide +kernel
def Sd10_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (187647121205930 * 18446744073709551616 + 187647121205930), 15)]
set_option maxRecDepth 100000 in
def Sd10_8_xsG : List Nat := [(2449995581255328256 * 18446744073709551616 + 2449995581255328256), (3674937296789962752 * 18446744073709551616 + 3674937296789962752)]
def Sd10_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd10_8_symsG cz (hk 0 cz)
def Sd10_8_oriC (zs : List Nat) : List Nat := capply dom_d10_8 Sd10_8_goalM (csel (ckeys Sd10_8_xsG Sd10_8_goalM zs) Sd10_8_netG) zs
def Sd10_8_ori (zs : List Nat) : List Nat := Sd10_8_oriP (Sd10_8_oriC zs)
theorem Sd10_8_ori_ok {u ys} (h : RunD dom_d10_8 Sd10_8_goalM u ys) : RunD dom_d10_8 Sd10_8_goalM u (Sd10_8_ori ys) :=
  pickMin_runD 0 (Sd10_8_oriC ys) (capply_runD (csel (ckeys Sd10_8_xsG Sd10_8_goalM ys) Sd10_8_netG) ys h) Sd10_8_symsG (Sd10_8_oriC ys) (hk 0 (Sd10_8_oriC ys)) Sd10_8_symsG_ok (capply_runD (csel (ckeys Sd10_8_xsG Sd10_8_goalM ys) Sd10_8_netG) ys h)
def Sd10_8_Z (s : Nat) := bar dom_d10_8 Sd10_8_goalM Sd10_8_pairsG Sd10_8_r1sG Sd10_8_r2sG Sd10_8_mpG Sd10_8_SD Sd10_8_SS Sd10_8_NN Sd10_8_htAt Sd10_8_idxH Sd10_8_ori 0 Sd10_8_pool6G Sd10_8_cutHitH s
theorem Sd10_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd10_8_Z 0 i = true := by omega
theorem Sd10_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd10_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd10_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd10_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd10_8_Z 2) 1 0 = true)
theorem Sd10_8_z3_0 : span (Sd10_8_Z 3) 4 0 = true := by decide +kernel
theorem Sd10_8_z3_1 : span (Sd10_8_Z 3) 2 4 = true := by decide +kernel
theorem Sd10_8_z3 : ∀ i, 0 ≤ i → i < 6 → Sd10_8_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd10_8_z3_0 i (by omega) (by omega) else span_ok Sd10_8_z3_1 i (by omega) (by omega))
theorem Sd10_8_z4_0 : span (Sd10_8_Z 4) 4 0 = true := by decide +kernel
theorem Sd10_8_z4_1 : span (Sd10_8_Z 4) 4 4 = true := by decide +kernel
theorem Sd10_8_z4_2 : span (Sd10_8_Z 4) 4 8 = true := by decide +kernel
theorem Sd10_8_z4_3 : span (Sd10_8_Z 4) 4 12 = true := by decide +kernel
theorem Sd10_8_z4_4 : span (Sd10_8_Z 4) 3 16 = true := by decide +kernel
theorem Sd10_8_z4 : ∀ i, 0 ≤ i → i < 19 → Sd10_8_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd10_8_z4_0 i (by omega) (by omega) else span_ok Sd10_8_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd10_8_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd10_8_z4_3 i (by omega) (by omega) else span_ok Sd10_8_z4_4 i (by omega) (by omega))))
theorem Sd10_8_z5_0 : span (Sd10_8_Z 5) 4 0 = true := by decide +kernel
theorem Sd10_8_z5_1 : span (Sd10_8_Z 5) 4 4 = true := by decide +kernel
theorem Sd10_8_z5_2 : span (Sd10_8_Z 5) 4 8 = true := by decide +kernel
theorem Sd10_8_z5_3 : span (Sd10_8_Z 5) 4 12 = true := by decide +kernel
theorem Sd10_8_z5_4 : span (Sd10_8_Z 5) 4 16 = true := by decide +kernel
theorem Sd10_8_z5_5 : span (Sd10_8_Z 5) 4 20 = true := by decide +kernel
theorem Sd10_8_z5_6 : span (Sd10_8_Z 5) 3 24 = true := by decide +kernel
theorem Sd10_8_z5 : ∀ i, 0 ≤ i → i < 27 → Sd10_8_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd10_8_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd10_8_z5_1 i (by omega) (by omega) else span_ok Sd10_8_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd10_8_z5_3 i (by omega) (by omega) else span_ok Sd10_8_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd10_8_z5_5 i (by omega) (by omega) else span_ok Sd10_8_z5_6 i (by omega) (by omega))))
theorem Sd10_8_z6_0 : span (Sd10_8_Z 6) 4 0 = true := by decide +kernel
theorem Sd10_8_z6_1 : span (Sd10_8_Z 6) 4 4 = true := by decide +kernel
theorem Sd10_8_z6_2 : span (Sd10_8_Z 6) 1 8 = true := by decide +kernel
theorem Sd10_8_z6 : ∀ i, 0 ≤ i → i < 9 → Sd10_8_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd10_8_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd10_8_z6_1 i (by omega) (by omega) else span_ok Sd10_8_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd10_8_z7 : ∀ i, 0 ≤ i → i < 1 → Sd10_8_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd10_8_Z 7) 1 0 = true)
theorem Sd10_8_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd10_8_NN s, Sd10_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd10_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd10_8_z7 i (Nat.zero_le i) hi
def Sd10_8_RootG (s : Nat) : Bool :=
  scr dom_d10_8 Sd10_8_goalM s Sd10_8_pool6G Sd10_8_xsM || Sd10_8_cutHit s (Sd10_8_ori Sd10_8_xsM) || found Sd10_8_SS Sd10_8_NN Sd10_8_idx s (Sd10_8_ori Sd10_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd10_8_rootChecked : span Sd10_8_RootG 4 4 = true := by decide +kernel
theorem Sd10_8_proper_failG : ∀ zs ∈ Sd10_8_xsM.sublists, zs ≠ Sd10_8_xsM → unorientedCov Sd10_8_pairsG zs = false := by decide +kernel
theorem Sd10_8_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d10_8 Sd10_8_goalM s Sd10_8_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd10_8_rootChecked s hmin (by omega)
  unfold Sd10_8_RootG at hr
  rw [scr_no Sd10_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd10_8_cutHit_sound hcut (Sd10_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd10_8_SD_eq (by decide +kernel) Sd10_8_ori_ok Sd10_8_cutHitH_sound Sd10_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd10_8_ori_ok h))
theorem Sd10_8_noCircuit : Lower dom_d10_8 roots_d10_8 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd10_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd10_8_proper_failG Sd10_8_noRunFull
theorem low_d10_8 : Lower dom_d10_8 roots_d10_8 goalT 8 := Sd10_8_noCircuit

def dom_d66_64 : Nat := (3689348814741910323 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d66_64 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18374966859414961920, 56)]
theorem lowT_d66_64 : Lower dom_d10_8 roots_d10_8 (applyMoves isoMv_d66_64 goalT) 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d10_8
theorem low_d66_64 : Lower dom_d66_64 roots_d66_64 goalT 8 :=
  lower_iso isoMv_d66_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d66_64

def dom_d23_21 : Nat := (2314850209007403008 * 18446744073709551616 + 2314850209007403008)
set_option maxRecDepth 100000 in
def roots_d23_21 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_21 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d23_21 : Lower dom_d27_25 roots_d27_25 (applyMoves isoMv_d23_21 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_25
theorem low_d23_21 : Lower dom_d23_21 roots_d23_21 goalT 4 :=
  lower_iso isoMv_d23_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_21

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 57, 61)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d22_20 : Nat := (3472275313511104512 * 18446744073709551616 + 3472275313511104512)
set_option maxRecDepth 100000 in
def roots_d22_20 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d22_20 : Lower dom_d22_20 roots_d22_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 92, 93)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d50_48 : Nat := (3689292519746568192 * 18446744073709551616 + 3689292519746568192)
set_option maxRecDepth 100000 in
def roots_d50_48 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def Sd50_48_pairsG : List (Nat × Nat) := [(49, 113), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (112, 113), (112, 120), (116, 117), (116, 124)]
set_option maxRecDepth 100000 in
def Sd50_48_r1sG : List Nat := [49, 52, 53, 53, 56, 56, 57, 57, 112, 112, 116, 116]
set_option maxRecDepth 100000 in
def Sd50_48_r2sG : List Nat := [113, 60, 61, 117, 60, 120, 61, 121, 113, 120, 117, 124]
def Sd50_48_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd50_48_pool6G : List Nat := []
def Sd50_48_xsM : List Nat := roots_d50_48.map (· &&& dom_d50_48)
def Sd50_48_goalM : Nat := goalT &&& dom_d50_48
def Sd50_48_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd50_48_dictT : Nat → List Nat
  | 0 => [(2459528346497712128 * 18446744073709551616 + 2459528346497712128), (3472275312702652416 * 18446744073709551616 + 3472275312702652416), (3674937295934324736 * 18446744073709551616 + 3674937295934324736), (3689292519746568192 * 18446744073709551616 + 0)]
  | _ => []
def Sd50_48_wireAt (i : Nat) : Nat := (Sd50_48_dictT (i / 64)).getD (i % 64) 0
def Sd50_48_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd50_48_stT : Nat → Nat → List (List Nat)
  | 3 => Sd50_48_stT_L3
  | _ => fun _ => []
def Sd50_48_SS (s j : Nat) : List Nat := ((Sd50_48_stT s (j / 64)).getD (j % 64) []).map Sd50_48_wireAt
def Sd50_48_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd50_48_SS s j).map (fun w => (w, projBit Sd50_48_r1sG w, projBit Sd50_48_r2sG w))
theorem Sd50_48_SD_eq (s j : Nat) :
    Sd50_48_SD s j = (Sd50_48_SS s j).map (fun w => (w, projBit Sd50_48_r1sG w, projBit Sd50_48_r2sG w)) := rfl
def Sd50_48_htAt (s i : Nat) : Nat := hk 0 (Sd50_48_SS s i)
def Sd50_48_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd50_48_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd50_48_btT : Nat → Nat → List Nat
  | 3 => Sd50_48_btT_L3
  | _ => fun _ => []
def Sd50_48_btAt (s b : Nat) : Nat := (Sd50_48_btT s (b / 64)).getD (b % 64) 0
def Sd50_48_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd50_48_htAt s) (Sd50_48_NN s) h1 4 (Sd50_48_btAt s (h1 % Sd50_48_BM s))
def Sd50_48_idx (s : Nat) (zs : List Nat) : Nat := Sd50_48_idxH s (hk 0 zs)
def Sd50_48_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd50_48_CM : Nat → Nat
  | _ => 1
def Sd50_48_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd50_48_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd50_48_cbAt (s b : Nat) : Nat := (Sd50_48_cbT s (b / 64)).getD (b % 64) 0
def Sd50_48_cpAt (s i : Nat) : Nat := (Sd50_48_cpT s (i / 64)).getD (i % 64) 0
def Sd50_48_cvAt (k : Nat) : Nat :=
  let e := (Sd50_48_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd50_48_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd50_48_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd50_48_cpAt s) (fun k => Sd50_48_checkCutByIdx s ws (Sd50_48_cvAt k)) (h1 / Sd50_48_CM s) 12
    (Sd50_48_cbAt s (h1 % Sd50_48_CM s)) (Sd50_48_cbAt s (h1 % Sd50_48_CM s + 1))
def Sd50_48_cutHit (s : Nat) (ws : List Nat) : Bool := Sd50_48_cutHitH s (hk 0 ws) ws
theorem Sd50_48_cutHitH_sound {u ys} (h : Sd50_48_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d50_48 Sd50_48_goalM u ys := by
  unfold Sd50_48_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd50_48_checkCutByIdx u ys (Sd50_48_cvAt k) = true := hk1
  unfold Sd50_48_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd50_48_cutHit_sound {u ys} (h : Sd50_48_cutHit u ys = true) : ¬ RunD dom_d50_48 Sd50_48_goalM u ys := Sd50_48_cutHitH_sound h
def Sd50_48_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18374966859414961920, 56)]]
theorem Sd50_48_symsG_ok : Sd50_48_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d50_48 == dom_d50_48) && (applyMoves ms Sd50_48_goalM == Sd50_48_goalM)) = true := by decide +kernel
def Sd50_48_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd50_48_xsG : List Nat := []
def Sd50_48_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd50_48_symsG cz (hk 0 cz)
def Sd50_48_oriC (zs : List Nat) : List Nat := capply dom_d50_48 Sd50_48_goalM (csel (ckeys Sd50_48_xsG Sd50_48_goalM zs) Sd50_48_netG) zs
def Sd50_48_ori (zs : List Nat) : List Nat := Sd50_48_oriP (Sd50_48_oriC zs)
theorem Sd50_48_ori_ok {u ys} (h : RunD dom_d50_48 Sd50_48_goalM u ys) : RunD dom_d50_48 Sd50_48_goalM u (Sd50_48_ori ys) :=
  pickMin_runD 0 (Sd50_48_oriC ys) (capply_runD (csel (ckeys Sd50_48_xsG Sd50_48_goalM ys) Sd50_48_netG) ys h) Sd50_48_symsG (Sd50_48_oriC ys) (hk 0 (Sd50_48_oriC ys)) Sd50_48_symsG_ok (capply_runD (csel (ckeys Sd50_48_xsG Sd50_48_goalM ys) Sd50_48_netG) ys h)
def Sd50_48_Z (s : Nat) := bar dom_d50_48 Sd50_48_goalM Sd50_48_pairsG Sd50_48_r1sG Sd50_48_r2sG Sd50_48_mpG Sd50_48_SD Sd50_48_SS Sd50_48_NN Sd50_48_htAt Sd50_48_idxH Sd50_48_ori 0 Sd50_48_pool6G Sd50_48_cutHitH s
theorem Sd50_48_z0 : ∀ i, 0 ≤ i → i < 0 → Sd50_48_Z 0 i = true := by omega
theorem Sd50_48_z1 : ∀ i, 0 ≤ i → i < 0 → Sd50_48_Z 1 i = true := by omega
theorem Sd50_48_z2 : ∀ i, 0 ≤ i → i < 0 → Sd50_48_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd50_48_z3 : ∀ i, 0 ≤ i → i < 1 → Sd50_48_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd50_48_Z 3) 1 0 = true)
theorem Sd50_48_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd50_48_NN s, Sd50_48_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd50_48_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_48_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_48_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd50_48_z3 i (Nat.zero_le i) hi
def Sd50_48_RootG (s : Nat) : Bool :=
  scr dom_d50_48 Sd50_48_goalM s Sd50_48_pool6G Sd50_48_xsM || Sd50_48_cutHit s (Sd50_48_ori Sd50_48_xsM) || found Sd50_48_SS Sd50_48_NN Sd50_48_idx s (Sd50_48_ori Sd50_48_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd50_48_rootChecked : span Sd50_48_RootG 1 3 = true := by decide +kernel
theorem Sd50_48_proper_failG : ∀ zs ∈ Sd50_48_xsM.sublists, zs ≠ Sd50_48_xsM → unorientedCov Sd50_48_pairsG zs = false := by decide +kernel
theorem Sd50_48_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d50_48 Sd50_48_goalM s Sd50_48_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd50_48_rootChecked s hmin (by omega)
  unfold Sd50_48_RootG at hr
  rw [scr_no Sd50_48_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd50_48_cutHit_sound hcut (Sd50_48_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd50_48_SD_eq (by decide +kernel) Sd50_48_ori_ok Sd50_48_cutHitH_sound Sd50_48_checked s hs _ hf.1 (Run.perm hf.2 (Sd50_48_ori_ok h))
theorem Sd50_48_noCircuit : Lower dom_d50_48 roots_d50_48 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd50_48_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd50_48_proper_failG Sd50_48_noRunFull
theorem low_d50_48 : Lower dom_d50_48 roots_d50_48 goalT 4 := Sd50_48_noCircuit

def dom_d18_16 : Nat := (3689292520605548544 * 18446744073709551616 + 3689292520605548544)
set_option maxRecDepth 100000 in
def roots_d18_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd18_16_pairsG : List (Nat × Nat) := [(28, 60), (29, 61), (29, 93), (49, 113), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (81, 113), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (112, 113), (112, 120), (116, 117), (116, 124)]
set_option maxRecDepth 100000 in
def Sd18_16_r1sG : List Nat := [28, 29, 29, 49, 52, 53, 53, 56, 56, 57, 57, 81, 85, 85, 88, 89, 89, 92, 92, 112, 112, 116, 116]
set_option maxRecDepth 100000 in
def Sd18_16_r2sG : List Nat := [60, 61, 93, 113, 60, 61, 117, 60, 120, 61, 121, 113, 93, 117, 120, 93, 121, 93, 124, 113, 120, 117, 124]
def Sd18_16_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd18_16_pool6G : List Nat := []
def Sd18_16_xsM : List Nat := roots_d18_16.map (· &&& dom_d18_16)
def Sd18_16_goalM : Nat := goalT &&& dom_d18_16
def Sd18_16_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd18_16_dictT : Nat → List Nat
  | 0 => [(858980352 * 18446744073709551616 + 858980352), (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (3472275313511104512 * 18446744073709551616 + 3472275313511104512), (3674937296789962752 * 18446744073709551616 + 3674937296789962752), (3689292520605548544 * 18446744073709551616 + 0), (3689292519746568192 * 18446744073709551616 + 3689292519746568192)]
  | _ => []
def Sd18_16_wireAt (i : Nat) : Nat := (Sd18_16_dictT (i / 64)).getD (i % 64) 0
def Sd18_16_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd18_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 5, 4]]
  | _ => []
def Sd18_16_stT : Nat → Nat → List (List Nat)
  | 5 => Sd18_16_stT_L5
  | 6 => Sd18_16_stT_L6
  | _ => fun _ => []
def Sd18_16_SS (s j : Nat) : List Nat := ((Sd18_16_stT s (j / 64)).getD (j % 64) []).map Sd18_16_wireAt
def Sd18_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd18_16_SS s j).map (fun w => (w, projBit Sd18_16_r1sG w, projBit Sd18_16_r2sG w))
theorem Sd18_16_SD_eq (s j : Nat) :
    Sd18_16_SD s j = (Sd18_16_SS s j).map (fun w => (w, projBit Sd18_16_r1sG w, projBit Sd18_16_r2sG w)) := rfl
def Sd18_16_htAt (s i : Nat) : Nat := hk 0 (Sd18_16_SS s i)
def Sd18_16_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd18_16_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd18_16_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd18_16_btT : Nat → Nat → List Nat
  | 5 => Sd18_16_btT_L5
  | 6 => Sd18_16_btT_L6
  | _ => fun _ => []
def Sd18_16_btAt (s b : Nat) : Nat := (Sd18_16_btT s (b / 64)).getD (b % 64) 0
def Sd18_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd18_16_htAt s) (Sd18_16_NN s) h1 4 (Sd18_16_btAt s (h1 % Sd18_16_BM s))
def Sd18_16_idx (s : Nat) (zs : List Nat) : Nat := Sd18_16_idxH s (hk 0 zs)
def Sd18_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd18_16_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd18_16_cpT_L4 : Nat → List Nat
  | 0 => [269105325473792]
  | _ => []
def Sd18_16_cpT_L5 : Nat → List Nat
  | 0 => [2227708297217, 3576498356224, 9116654305281, 17707543691264, 26224247635971, 9798348767233, 4091577499650, 12225920237570, 5156092116994, 21607032487936, 25862570377217, 14334427136, 9716005601282, 17991016120322, 3896441569282, 26910532501504, 12785540530176, 14466791112706, 10739061489665]
  | _ => []
def Sd18_16_cpT : Nat → Nat → List Nat
  | 4 => Sd18_16_cpT_L4
  | 5 => Sd18_16_cpT_L5
  | _ => fun _ => []
def Sd18_16_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd18_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 8, 9, 11, 14, 16, 18, 19]
  | _ => []
def Sd18_16_cbT : Nat → Nat → List Nat
  | 4 => Sd18_16_cbT_L4
  | 5 => Sd18_16_cbT_L5
  | _ => fun _ => []
def Sd18_16_cbAt (s b : Nat) : Nat := (Sd18_16_cbT s (b / 64)).getD (b % 64) 0
def Sd18_16_cpAt (s i : Nat) : Nat := (Sd18_16_cpT s (i / 64)).getD (i % 64) 0
def Sd18_16_cvAt (k : Nat) : Nat :=
  let e := (Sd18_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd18_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_17 roots_d19_17 5 s ws hint
  | 1 => checkCutEntry dom_d22_20 roots_d22_20 5 s ws hint
  | 2 => checkCutEntry dom_d26_24 roots_d26_24 5 s ws hint
  | 3 => checkCutEntry dom_d50_48 roots_d50_48 4 s ws hint
  | _ => false
def Sd18_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd18_16_cpAt s) (fun k => Sd18_16_checkCutByIdx s ws (Sd18_16_cvAt k)) (h1 / Sd18_16_CM s) 12
    (Sd18_16_cbAt s (h1 % Sd18_16_CM s)) (Sd18_16_cbAt s (h1 % Sd18_16_CM s + 1))
def Sd18_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd18_16_cutHitH s (hk 0 ws) ws
theorem Sd18_16_cutHitH_sound {u ys} (h : Sd18_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d18_16 Sd18_16_goalM u ys := by
  unfold Sd18_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd18_16_checkCutByIdx u ys (Sd18_16_cvAt k) = true := hk1
  unfold Sd18_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_48 _ hc
  · contradiction
theorem Sd18_16_cutHit_sound {u ys} (h : Sd18_16_cutHit u ys = true) : ¬ RunD dom_d18_16 Sd18_16_goalM u ys := Sd18_16_cutHitH_sound h
def Sd18_16_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18374966859414961920, 56)]]
theorem Sd18_16_symsG_ok : Sd18_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d18_16 == dom_d18_16) && (applyMoves ms Sd18_16_goalM == Sd18_16_goalM)) = true := by decide +kernel
def Sd18_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd18_16_xsG : List Nat := []
def Sd18_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd18_16_symsG cz (hk 0 cz)
def Sd18_16_oriC (zs : List Nat) : List Nat := capply dom_d18_16 Sd18_16_goalM (csel (ckeys Sd18_16_xsG Sd18_16_goalM zs) Sd18_16_netG) zs
def Sd18_16_ori (zs : List Nat) : List Nat := Sd18_16_oriP (Sd18_16_oriC zs)
theorem Sd18_16_ori_ok {u ys} (h : RunD dom_d18_16 Sd18_16_goalM u ys) : RunD dom_d18_16 Sd18_16_goalM u (Sd18_16_ori ys) :=
  pickMin_runD 0 (Sd18_16_oriC ys) (capply_runD (csel (ckeys Sd18_16_xsG Sd18_16_goalM ys) Sd18_16_netG) ys h) Sd18_16_symsG (Sd18_16_oriC ys) (hk 0 (Sd18_16_oriC ys)) Sd18_16_symsG_ok (capply_runD (csel (ckeys Sd18_16_xsG Sd18_16_goalM ys) Sd18_16_netG) ys h)
def Sd18_16_Z (s : Nat) := bar dom_d18_16 Sd18_16_goalM Sd18_16_pairsG Sd18_16_r1sG Sd18_16_r2sG Sd18_16_mpG Sd18_16_SD Sd18_16_SS Sd18_16_NN Sd18_16_htAt Sd18_16_idxH Sd18_16_ori 0 Sd18_16_pool6G Sd18_16_cutHitH s
theorem Sd18_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd18_16_Z 0 i = true := by omega
theorem Sd18_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd18_16_Z 1 i = true := by omega
theorem Sd18_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd18_16_Z 2 i = true := by omega
theorem Sd18_16_z3 : ∀ i, 0 ≤ i → i < 0 → Sd18_16_Z 3 i = true := by omega
theorem Sd18_16_z4 : ∀ i, 0 ≤ i → i < 0 → Sd18_16_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_16_z5 : ∀ i, 0 ≤ i → i < 1 → Sd18_16_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd18_16_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd18_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd18_16_Z 6) 1 0 = true)
theorem Sd18_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd18_16_NN s, Sd18_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd18_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_16_z6 i (Nat.zero_le i) hi
def Sd18_16_RootG (s : Nat) : Bool :=
  scr dom_d18_16 Sd18_16_goalM s Sd18_16_pool6G Sd18_16_xsM || Sd18_16_cutHit s (Sd18_16_ori Sd18_16_xsM) || found Sd18_16_SS Sd18_16_NN Sd18_16_idx s (Sd18_16_ori Sd18_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_16_rootChecked : span Sd18_16_RootG 3 4 = true := by decide +kernel
theorem Sd18_16_proper_failG : ∀ zs ∈ Sd18_16_xsM.sublists, zs ≠ Sd18_16_xsM → unorientedCov Sd18_16_pairsG zs = false := by decide +kernel
theorem Sd18_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d18_16 Sd18_16_goalM s Sd18_16_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd18_16_rootChecked s hmin (by omega)
  unfold Sd18_16_RootG at hr
  rw [scr_no Sd18_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd18_16_cutHit_sound hcut (Sd18_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd18_16_SD_eq (by decide +kernel) Sd18_16_ori_ok Sd18_16_cutHitH_sound Sd18_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd18_16_ori_ok h))
theorem Sd18_16_noCircuit : Lower dom_d18_16 roots_d18_16 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd18_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd18_16_proper_failG Sd18_16_noRunFull
theorem low_d18_16 : Lower dom_d18_16 roots_d18_16 goalT 7 := Sd18_16_noCircuit

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 77, 93)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d6_4 : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
set_option maxRecDepth 100000 in
def roots_d6_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_4 : Lower dom_d6_4 roots_d6_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 92, 93)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d34_32 : Nat := (3689348813882916864 * 18446744073709551616 + 3689348813882916864)
set_option maxRecDepth 100000 in
def roots_d34_32 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_32 : Lower dom_d34_32 roots_d34_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3689292519746568192 * 18446744073709551616 + 3689292519746568192), 104, 120)] (by decide +kernel) (by decide +kernel) low_d50_48

def dom_d86_84 : Nat := (3472275313511104512 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d86_84 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d86_84 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d86_84 : Lower dom_d27_25 roots_d27_25 (applyMoves isoMv_d86_84 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_25
theorem low_d86_84 : Lower dom_d86_84 roots_d86_84 goalT 4 :=
  lower_iso isoMv_d86_84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d86_84

def dom_d70_68 : Nat := (3472328296227680304 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_68 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_68 : Lower dom_d70_68 roots_d70_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3472275313511104512 * 18446744073709551616 + 0), 77, 93)] (by decide +kernel) (by decide +kernel) low_d86_84

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_0_pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (28, 60), (29, 61), (29, 93), (33, 97), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (41, 105), (49, 113), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (69, 101), (73, 105), (76, 108), (77, 93), (77, 109), (81, 113), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (96, 97), (100, 101), (100, 108), (104, 105), (104, 108), (104, 120), (112, 113), (112, 120), (116, 117), (116, 124)]
set_option maxRecDepth 100000 in
def Sd2_0_r1sG : List Nat := [12, 13, 28, 29, 29, 33, 36, 37, 37, 40, 41, 41, 49, 52, 53, 53, 56, 56, 57, 57, 65, 69, 73, 76, 77, 77, 81, 85, 85, 88, 89, 89, 92, 92, 96, 100, 100, 104, 104, 104, 112, 112, 116, 116]
set_option maxRecDepth 100000 in
def Sd2_0_r2sG : List Nat := [44, 45, 60, 61, 93, 97, 44, 45, 101, 44, 45, 105, 113, 60, 61, 117, 60, 120, 61, 121, 97, 101, 105, 108, 93, 109, 113, 93, 117, 120, 93, 121, 93, 124, 97, 101, 108, 105, 108, 120, 113, 120, 117, 124]
def Sd2_0_mpG : Nat := 2 ^ 44 - 1
set_option maxRecDepth 100000 in
def Sd2_0_pool6G : List Nat := []
def Sd2_0_xsM : List Nat := roots_d2_0.map (· &&& dom_d2_0)
def Sd2_0_goalM : Nat := goalT &&& dom_d2_0
def Sd2_0_NN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 34
  | 7 => 52
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd2_0_dictT : Nat → List Nat
  | 0 => [(217017207902896128 * 18446744073709551616 + 217017207902896128), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (3472328295419215872 * 18446744073709551616 + 3472328295419215872), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (3689348814691381296 * 18446744073709551616 + 0), (1229782938533634594 * 18446744073709551616 + 1229782938533634594), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (3689292520605548544 * 18446744073709551616 + 3689292520605548544), (3689348814741910323 * 18446744073709551616 + 0), (3689348814691381296 * 18446744073709551616 + 3689348814691381296), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494598144 * 18446744073709551616 + 0), (3689330050029780992 * 18446744073709551616 + 0), (3689348813882916864 * 18446744073709551616 + 3689348813882916864), (1229764174107836416 * 18446744073709551616 + 1229764174107836416), (217020519322694451 * 18446744073709551616 + 217020519322694451), (3674990073348096000 * 18446744073709551616 + 3674990073348096000), (3689292520319221760 * 18446744073709551616 + 0), (3689348814455579170 * 18446744073709551616 + 0), (72339069873618944 * 18446744073709551616 + 72339069873618944), (1374442312137113600 * 18446744073709551616 + 1374442312137113600), (14355442909250355 * 18446744073709551616 + 14355442909250355), (3472275313511104512 * 18446744073709551616 + 3472275313511104512), (3689292519746568192 * 18446744073709551616 + 3689292519746568192), (858993459 * 18446744073709551616 + 858993459), (3674993371832659968 * 18446744073709551616 + 3674993371832659968), (1374463284462433075 * 18446744073709551616 + 1374463284462433075), (72340173680227123 * 18446744073709551616 + 72340173680227123), (286331153 * 18446744073709551616 + 3689348814741910323), (3674993371597775360 * 18446744073709551616 + 3674993371597775360), (144680346215129634 * 18446744073709551616 + 144680346215129634), (3472328295958192160 * 18446744073709551616 + 3472328295958192160), (572662306 * 18446744073709551616 + 572662306), (2459565876780938035 * 18446744073709551616 + 2459565876780938035), (2314885530818453536 * 18446744073709551616 + 2314885530818453536), (3617008641903833650 * 18446744073709551616 + 3617008641903833650), (217073502039257907 * 18446744073709551616 + 217073502039257907), (2459565876460920864 * 18446744073709551616 + 2459565876460920864), (217020518514230019 * 18446744073709551616 + 217020518514230019), (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (2459584640634073907 * 18446744073709551616 + 2459584640634073907), (3689292520319221760 * 18446744073709551616 + 3689292520319221760), (3689292520555020288 * 18446744073709551616 + 3689292520555020288), (1229782938819965747 * 18446744073709551616 + 1229782938819965747), (3689330050029780992 * 18446744073709551616 + 3689330050029780992), (3617008641061683200 * 18446744073709551616 + 3617008641061683200), (56294136361779 * 18446744073709551616 + 56294136361779), (858980352 * 18446744073709551616 + 858980352), (3472275312702652416 * 18446744073709551616 + 3472275312702652416), (2459528346497712128 * 18446744073709551616 + 2459528346497712128), (3472328296278209331 * 18446744073709551616 + 3472328296278209331), (3689348814169248017 * 18446744073709551616 + 3689348814169248017), (3689348813933445891 * 18446744073709551616 + 3689348813933445891), (3689348814455579170 * 18446744073709551616 + 3689348814455579170), (56294995342131 * 18446744073709551616 + 56294995342131), (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (2314885530279477248 * 18446744073709551616 + 2314885530279477248)]
  | _ => []
def Sd2_0_wireAt (i : Nat) : Nat := (Sd2_0_dictT (i / 64)).getD (i % 64) 0
def Sd2_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd2_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 3, 7, 8], [0, 1, 2, 3, 9, 8], [10, 11, 6, 3, 12, 13], [14, 1, 6, 3, 13, 8], [15, 1, 6, 16, 13, 8], [15, 1, 3, 7, 4], [15, 1, 2, 3, 7, 4], [10, 6, 3, 17, 13, 18], [5, 10, 6, 3, 7, 8], [19, 1, 6, 3, 13, 8], [20, 1, 6, 3, 13, 8]]
  | _ => []
def Sd2_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[15, 1, 3, 7, 9, 8], [21, 1, 6, 7, 13, 8], [0, 15, 1, 6, 3, 13, 8], [1, 22, 2, 3, 23, 13, 8], [10, 6, 3, 7, 13, 18], [14, 1, 6, 3, 7, 13, 8], [24, 1, 6, 25, 7, 8], [24, 1, 6, 3, 7, 4], [26, 1, 6, 3, 7, 13, 8], [27, 1, 6, 3, 7, 13, 8], [28, 1, 6, 3, 7, 13, 18], [10, 6, 29, 7, 8], [30, 1, 6, 3, 7, 13, 8], [10, 6, 29, 7, 13, 8], [15, 1, 6, 3, 7, 13, 8], [1, 6, 3, 17, 13, 18], [24, 1, 31, 3, 7, 8], [32, 33, 6, 3, 7, 8], [24, 34, 35, 3, 7, 8], [36, 1, 6, 3, 7, 13, 8], [24, 34, 35, 3, 7, 13, 8], [37, 2, 3, 7, 13, 8], [34, 10, 2, 3, 7, 13, 8], [24, 38, 39, 3, 7, 8], [14, 1, 6, 3, 13, 8], [1, 2, 6, 16, 13, 8], [0, 1, 2, 6, 3, 13, 8], [1, 40, 6, 3, 13, 8], [10, 6, 3, 41, 13, 8], [24, 1, 6, 3, 42, 8], [43, 1, 6, 3, 44, 13, 8], [15, 1, 2, 3, 7, 9, 8], [34, 45, 3, 7, 13, 8], [24, 46, 39, 6, 3, 8]]
  | _ => []
def Sd2_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[47, 1, 6, 3, 7, 13, 8], [24, 1, 22, 6, 3, 7, 8], [1, 48, 6, 3, 7, 13, 8], [24, 1, 2, 6, 3, 7, 8], [24, 1, 6, 35, 3, 7, 13, 8], [49, 1, 6, 3, 23, 7, 13, 8], [24, 1, 6, 35, 3, 7, 8], [24, 1, 6, 50, 3, 7, 8], [1, 31, 3, 7, 13, 8], [24, 39, 6, 3, 7, 8], [1, 6, 3, 42, 13, 8], [38, 10, 1, 3, 7, 13, 8], [1, 22, 2, 3, 7, 13, 8], [49, 10, 1, 6, 3, 7, 13, 8], [1, 6, 3, 7, 13, 4], [34, 35, 3, 7, 13, 8], [39, 6, 3, 7, 13, 51, 8], [15, 1, 6, 3, 7, 13, 8], [1, 2, 6, 3, 23, 7, 13, 8], [24, 1, 2, 6, 3, 7, 13, 8], [43, 10, 1, 6, 3, 7, 13, 8], [24, 1, 6, 50, 3, 7, 13, 8], [1, 6, 3, 7, 13, 52, 8], [39, 6, 3, 23, 7, 13, 8], [24, 46, 1, 6, 3, 8], [1, 6, 45, 3, 7, 13, 8], [24, 1, 6, 3, 7, 53, 8], [38, 39, 3, 7, 13, 8], [1, 2, 3, 7, 9, 8], [24, 34, 1, 6, 3, 7, 8], [24, 38, 1, 6, 3, 7, 13, 8], [24, 39, 1, 6, 3, 7, 8], [10, 1, 6, 3, 44, 13, 8], [54, 1, 6, 3, 7, 13, 8], [32, 24, 1, 6, 3, 7, 8], [24, 55, 1, 6, 3, 7, 13, 8], [24, 38, 1, 3, 7, 13, 8], [56, 1, 2, 6, 3, 7, 13, 8], [38, 1, 2, 3, 7, 13, 8], [10, 6, 3, 7, 13, 53, 8], [24, 46, 1, 6, 3, 13, 8], [1, 6, 25, 7, 13, 8], [34, 10, 6, 3, 7, 13, 8], [47, 24, 1, 6, 3, 7, 8], [10, 1, 2, 6, 3, 7, 13, 8], [55, 1, 6, 3, 23, 13, 8], [32, 1, 6, 3, 7, 13, 8], [56, 1, 6, 3, 7, 13, 8], [24, 34, 1, 6, 3, 7, 13, 8], [46, 1, 2, 6, 3, 13, 8], [24, 1, 6, 3, 23, 7, 8], [46, 39, 6, 3, 13, 8]]
  | _ => []
def Sd2_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[24, 1, 6, 3, 7, 13, 8], [1, 2, 6, 3, 7, 13, 8], [34, 1, 6, 3, 7, 13, 8], [24, 1, 6, 3, 7, 8], [39, 6, 3, 7, 13, 8], [1, 6, 35, 3, 7, 13, 8], [1, 6, 3, 7, 13, 53, 8], [39, 1, 6, 3, 7, 13, 8], [1, 6, 3, 23, 7, 13, 8], [46, 1, 6, 3, 13, 8], [1, 22, 6, 3, 7, 13, 8]]
  | _ => []
def Sd2_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[1, 6, 3, 7, 13, 8]]
  | _ => []
def Sd2_0_stT : Nat → Nat → List (List Nat)
  | 4 => Sd2_0_stT_L4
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
  | 4 => 2
  | 5 => 19
  | 6 => 52
  | 7 => 79
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd2_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd2_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 5, 5, 6, 7, 8, 9, 9, 10]
  | _ => []
def Sd2_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 4, 5, 5, 6, 7, 7, 7, 10, 12, 12, 12, 12, 12, 12, 14, 14, 14, 16, 19, 19, 19, 20, 20, 20, 21, 22, 23, 24, 26, 26, 26, 27, 28, 28, 28, 28, 28, 28, 28, 28, 29, 31, 31, 31, 32, 32]
  | _ => []
def Sd2_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 5, 6, 6, 7, 8, 8, 9, 11, 12, 14, 14, 14, 14, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 19, 19, 20, 21, 21, 21, 22, 24, 24, 25, 26, 26, 28, 29, 30, 30, 30, 30, 30, 30, 31, 31, 32, 32, 32, 34, 36, 36, 37, 37, 38, 38, 38]
  | 1 => [38, 40, 41, 44, 45, 46, 47, 49, 50, 50, 50, 50, 50, 50, 51]
  | _ => []
def Sd2_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11, 11]
  | _ => []
def Sd2_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd2_0_btT : Nat → Nat → List Nat
  | 4 => Sd2_0_btT_L4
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
  | 0 => [(1667073065728, 0), (1701886034689, 0), (810287616, 0), (7, 0), (653914014465, 0), (827081216, 0), (2, 0), (5, 0), (4, 0), (927806276353, 0), (1359745536, 0), (653930808065, 0), (1684706165505, 0), (653729481473, 0), (621564416, 0), (9, 0), (890245633, 0), (1158418946, 0), (653645316866, 0), (1718813999872, 0), (1410093568, 0), (807168, 0), (1701902828289, 0), (1118034744065, 0), (1095778817, 0), (1202611831553, 0), (1667257598720, 0), (1203216581376, 0), (1684437467906, 0), (928334762753, 0), (1684437467904, 0), (6, 0), (3, 0), (843156574976, 0), (1667526296321, 0), (1376539136, 0), (872714756, 0), (1203401130752, 0), (1203417924354, 0), (8, 0), (652928107264, 0), (1078985217, 0), (927806259969, 0), (1684454261504, 0), (1203417924352, 0), (67408388, 0), (272892416, 0), (625754624, 0), (0, 0), (653993448192, 0), (1161847297, 0), (621564418, 0), (1360007681, 0), (8446464, 0), (93061632, 0), (1342984706, 0), (1158418944, 0), (621826561, 0), (57602, 0), (83960321, 0), (1376784897, 0), (893411840, 0), (42000896, 0), (1, 0)]
  | 1 => [(1124860417, 0), (24834, 0), (1376522754, 0), (8430080, 0), (1157644801, 0), (1342984704, 0), (786690, 0), (8448, 0), (93323777, 0), (839385600, 0), (1376522752, 0), (1393578497, 0), (625738240, 0), (1091322369, 0), (822100480, 0), (1074528769, 0), (25240065, 0), (790784, 0), (93094400, 0), (266496, 0), (83943936, 0), (1393562113, 0), (810287618, 0), (25223681, 0), (1343246849, 0), (827081218, 0), (894452225, 0), (889209344, 0), (805569024, 0), (8413696, 0), (8462849, 0), (1158431233, 0), (1161830913, 0), (822624768, 0), (889266689, 0), (540928, 0), (8446465, 0), (352379392, 0), (803074, 0), (272892418, 0), (20988417, 0), (1124876801, 0), (889733632, 0), (893395456, 0), (93340161, 0), (1157894657, 0), (1410093570, 0), (889717248, 0), (299268, 0), (1090535937, 0), (25223680, 0), (889459200, 0), (25207296, 0), (8413697, 0), (803072, 0), (93078016, 0), (58794497, 0), (894435841, 0), (1158414849, 0), (352395777, 0), (262400, 0), (93372929, 0), (57600, 0), (577795, 0)]
  | 2 => [(1157648897, 0), (1359745538, 0), (839401984, 0), (41216, 0), (819456, 0), (24833, 0), (73985, 0), (524544, 0), (16641, 0), (1048833, 0), (20737, 0), (1065217, 0), (803073, 0), (262402, 0), (1069313, 0), (8449, 0), (1052929, 0), (786688, 0), (24832, 0), (790786, 0), (807170, 0), (8450, 0), (1097985, 0), (262401, 0), (20736, 0), (16640, 0), (786689, 0), (266498, 0), (57601, 0), (16642, 0)]
  | _ => []
def Sd2_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 59
  | 6 => 247
  | 7 => 218
  | 8 => 10
  | _ => 1
def Sd2_0_cpT_L4 : Nat → List Nat
  | 0 => [18596595040257, 44946666029058, 70756849680387, 1865662922752, 51065453871104]
  | _ => []
def Sd2_0_cpT_L5 : Nat → List Nat
  | 0 => [1532452601860, 2078615797774, 2309005705255, 338914967559, 3471811543047, 1166651883542, 1283783327776, 3337584705543, 4362113318913, 229122899980, 2151392542724, 2911901581320, 3492737122312, 3391315574791, 90162855942, 903273578508, 3199295684615, 284224913422, 685018775575, 3091799670829, 2624500727815, 1031122452507, 2741714550826, 3573646557231, 2174935695368, 378267959304, 491396530183, 1054028529670, 1683473694738, 117026127879, 1666993881102, 2352507256855, 1295414788129, 2325355888680, 2703108276236, 3472731537440, 325090017295, 1118089510941, 1677746110475, 1786227392516, 1480332279832, 3782999539761, 293891145735, 3650301984816, 688337518600, 2801722654752, 2817050738732, 2935527702572, 456765997073, 801234419736, 1539457089560, 301784170509, 482364620819, 3997124722721, 762356432904, 255488163853, 1909122924557, 2065953914887, 3412555202606, 1632374620196, 3913759457288, 331428200463, 528382427144, 1969145380872]
  | 1 => [3201240924184, 173758087177, 2615732273159, 646123880469, 85428994053, 197308317707, 507834859540, 1408429654023, 2597983682568, 2884700405804, 251185856516, 361658384392, 1033787015175, 358017138704, 2121709125639, 3998695292966, 3992588910639, 2697527300, 2298719633446, 3770745683976, 123060027400, 779806965767, 2312830648326, 3114817617924, 1842639798287, 3369849061383, 475805712402, 594520834063, 986880737306, 507871035405, 1190001836062, 680710438934, 1889231437833, 2761996042283, 1227768004639, 3805701013511, 1076306182172, 1457282220066, 1973848703013, 3123370459143, 1832505442308, 2156743294980, 2696309702664, 119409868808, 123749662725, 183848402954, 834567864345, 660936458248, 4094102929423, 1149752115225, 1615467380771, 2037272936456, 2444250185769]
  | _ => []
def Sd2_0_cpT_L6 : Nat → List Nat
  | 0 => [92626026504, 934614859784, 231888388101, 54525886531, 176342630407, 388035051528, 662980853816, 770882732079, 198213566472, 206021394507, 207328116824, 482585280518, 303297921134, 357881806856, 504198332423, 1072091824260, 66639888392, 368530161733, 80545644619, 276852441173, 501081112583, 47206891561, 624698785799, 150633119836, 779591024648, 55137665092, 778053877812, 229142823001, 453836210217, 280488312840, 382887854183, 536542117896, 157779689504, 222259970108, 615038255106, 1069259423747, 184341168218, 711389872136, 385880883232, 819628605486, 174319796244, 196273832024, 43915214856, 442383728672, 113281597522, 232969076799, 806439944255, 30363484168, 237909770328, 357787959304, 156586999849, 206209024070, 30793531400, 332683804728, 726781001733, 69835358279, 216151883878, 319188828166, 359489011744, 674099757064, 1096351754, 197715558466, 507431878688, 151501471752]
  | 1 => [165574344724, 124909322247, 316904570882, 79841722442, 136009220186, 183210410008, 43699404808, 73730097160, 242029559860, 272096821298, 770281439240, 171729420343, 547028205576, 646964183048, 243282739208, 489615589443, 133242486815, 144250044448, 323938353208, 33196539911, 381092823048, 64675774469, 416161267720, 47743959072, 279250731013, 820882702344, 1013480816647, 35711680570, 162294923358, 37875351584, 326754762815, 896138870791, 38172491837, 410338001011, 717554057344, 42483974206, 134426066979, 828622569582, 257198063623, 376330387463, 400532111370, 415536250886, 154340556858, 207297904741, 411481210961, 911227289632, 5649203208, 556008276089, 29191962656, 93725130757, 104594145288, 16756572201, 197793742948, 317521788959, 135883063313, 127945408544, 235331387399, 3964862472, 528725311568, 692779876384, 708916805713, 515668967501, 11897602056, 304520822895]
  | 2 => [331430690928, 157204742190, 175771418698, 907509956640, 64300908552, 118486859859, 563689947182, 70547406920, 255006081030, 50290032705, 374194241542, 572663463944, 221694197766, 575348015150, 375199629320, 246600564821, 532597571586, 964932075527, 121085296724, 111722430545, 358168789094, 427870388232, 69237932102, 87805395013, 309485633596, 321462009863, 597363130403, 963688071176, 121701204053, 107494572095, 373972140040, 255397462026, 283499495512, 334313488386, 823135961169, 689958223904, 431541911615, 220563439623, 837059936258, 496427925568, 45975535680, 526327218279, 129736704008, 488906555400, 790796828746, 190528880646, 51959038008, 132641193991, 22071279651, 87153180680, 149531721736, 189905305621, 223163711495, 253134438446, 405190606922, 1026627010606, 202636722184, 578293203012, 804422746177, 49889935416, 55815766079, 402637979656, 897361641546, 97067597831]
  | 3 => [189763616846, 332345573461, 602939457556, 44415778879, 97677017167, 243977486441, 277693923403, 146228510752, 355143450699, 608000213024, 618540499029, 871934459952, 137005694984, 416379043958, 13177782324, 538926252034, 992149512, 917429747838, 24194842678, 76112068649, 375482482723, 761303466040, 148447166466, 537649414165, 82375475257, 110015938566, 459960942650, 487603961975, 683556339833, 517278400533, 557512917114, 90565836878, 333592985632, 812134105186, 847564505090, 182441476104, 269166968938, 772008050720, 952928567427, 266639638603, 400881352821, 639880331391, 784407330920, 108285788167, 88184848394, 266848632840, 418026749958, 238466302046, 89217826873, 340805484552, 537494552696, 938104061959, 206348484615, 573177856052, 81542905864, 619296063614, 746715676731, 705002143846, 305947475973, 196483350536, 1039520432136, 123599847481, 749569572896, 207352365077]
  | 4 => [311524786208, 549430820866, 859414396974, 91187576893, 288640270445, 601717342210, 766168268810, 751233073281, 598253764698, 603561459744, 633197035595, 118109765664, 160998883348, 270194638955, 746558390280, 129746534408, 389763235955, 73177366601, 564940570747, 161641660476, 540464447520, 35096035385, 36054630459, 446523834376, 668799729688, 1088866549767, 897069875220, 7813791749, 99811524688, 912236478534, 36165910588, 86755180621, 496956407921, 758571335727, 878154743860, 904922398776, 60100313093, 135655522392, 834128052232, 129766195286, 157799743495, 746969038910, 125319053382, 135966228569, 543900368920, 624487497736, 682587324485, 1012818116623, 135310344279, 833743290376, 1012004290568, 132860936224, 152781717535, 243500712040, 305427775520, 322738847746, 382163615785, 502510321672, 615218872327, 633670926344, 278625779770, 583116914694, 10533732384, 11449597959]
  | 5 => [106728456238, 269878165608, 861655138355, 10551623731, 293776195635, 586038181895, 48863445024, 358779125873, 756417626205, 36238786621, 446441193577, 244072513543, 470002302984, 1020028387360, 45483884551, 613931548680, 32186826798, 67032121402, 881329831942, 111217410080, 315109277704, 353611546708, 603102380040, 894797348959, 1000517992454, 650255859720, 106467688456, 377553354828, 988576809017, 277967536135, 357613371473, 156102098979, 754544738328, 772295557128, 289123139616, 317085188103, 373994422280, 21042692116, 935809384508, 1015302062087, 88862752799, 136115126349, 616039252093, 140168265819, 915043385474, 11899633716, 153839009885, 533382168584, 795980791900, 909823246424, 62876614687, 306025660451, 407960485951, 649961209926, 766467702815, 147461898295, 683766317088, 798918508552, 525549961226, 94912774176, 202298753031, 184136302687, 354494578695, 103852277838]
  | 6 => [309384708127, 672131907653, 361795551346, 711052427305, 728987729927, 783129182312, 64060194885, 225568424039, 239966748704, 253276782600, 404954873959, 844149620794, 101400182791, 383127912454, 263394230313, 517113643016, 218520420376, 383220318306, 600428118048, 224986529863, 723391348822, 160676249632, 310568288258, 446295834659, 996947984491, 83476217932, 105051979784, 211118850124, 314863517703, 397294370932, 417996996666, 486474842120, 27030257695, 122321698873, 152842272774, 477921542164, 256721092662, 6156910642, 205334183944, 807034552327, 198850576423, 720130211959, 309441789984, 74040213562, 96662913031, 186570440801, 286408769644, 635972026389, 636285550648, 896030146623, 16596140034, 52683604034, 28213837880, 185163972704, 199412154416, 264793227334, 501693218922, 621479657482, 98395226177, 26697465911, 779874533492, 807331758159, 42948034568, 1034274472011]
  | 7 => [436836565000, 440381997133, 396925534216, 440364105734, 212404731952, 222935122002, 425575055395, 31589793800, 193962115171, 390759645192, 604163342460, 68070146079, 83609387018, 273205559382, 550237831234, 215474044936, 669168893962, 130806710279, 226965258246, 374391767110, 386268594207, 505329025126, 909375111243, 190689837154, 12779522, 20982726662, 79072985119, 188767666184, 197821464615, 567409442868, 160090947592, 6438715424, 19027001397, 220853239871, 70841925673, 432446439509, 417983168543, 1005094502451, 504616779796, 49342840852, 986298777607, 233314189372, 479871696903, 348642213927]
  | _ => []
def Sd2_0_cpT_L7 : Nat → List Nat
  | 0 => [233086582910, 633702383624, 941294747774, 267983192203, 443791704070, 1016404901920, 44299059343, 340221034629, 194316468376, 1060659986464, 71829815422, 174901821448, 455344586833, 759567220768, 817909071878, 13347782688, 144530735206, 305074733127, 307292405909, 448683835525, 3176005750, 15978725516, 160044351494, 229766267022, 711384170614, 1059582312529, 909312458823, 163155148932, 357843140740, 911317532679, 59303919751, 83877494918, 401175347208, 456268906502, 16527589517, 254399479815, 88141332617, 263346061320, 264143306758, 19197722766, 24401870854, 42913824800, 644989190152, 835444277381, 436897644679, 1179883208854, 147184549969, 450160492625, 680605777952, 987844182162, 177829249030, 299890638919, 162288173207, 631969611783, 307971752007, 929804320900, 94028431425, 549714198586, 665405030534, 1283578724384, 669668868233, 101156651154, 498652741765, 499694698503]
  | 1 => [654631043104, 758186835976, 424188117116, 533886664736, 547031482494, 625878237205, 495339110458, 521620684957, 435494453387, 503740104712, 702732435464, 139192959047, 696237949067, 148008927382, 349190160523, 375283122184, 1225264988166, 47760605308, 144840196177, 225013268488, 242309202054, 673117831314, 1121424965653, 192581468291, 216817991812, 242272764051, 246573039753, 1257155002501, 84892057621, 92002910357, 203518574600, 317718200341, 444233482380, 1045324824730, 97185693836, 666853179526, 513042546787, 118939582495, 611101376643, 1165072859219, 12398624907, 119299047550, 168376926216, 416774291582, 339990347783, 340237353023, 711242219674, 53473902734, 184407621715, 436942602379, 257391657023, 404624769168, 788645347411, 152360321150, 380001648773, 186863714422, 598578888830, 500673675418, 545816772640, 184938135692, 549430165640, 256549191745, 412806414484, 712234958906]
  | 2 => [115194462354, 570880229502, 679954350163, 1279088394366, 672603373713, 125861101576, 909261668384, 328474230930, 590713257990, 361032646663, 998319259792, 270082244752, 376478236790, 848049406095, 119812391055, 148395065352, 293737070600, 682557374607, 981153415174, 194774761613, 1028233756704, 395535974556, 766010917009, 421671141510, 59562655776, 276453392524, 330310352904, 523169366022, 773822218390, 385331560480, 621388300433, 104346157088, 129284112455, 131501785237, 405545287728, 799194153095, 28139913347, 377491357829, 515622895622, 222827905155, 547073818780, 776302297095, 716229443667, 547512909957, 734649450528, 244185104391, 279832035427, 440615895182, 461208617093, 1025302003720, 1044867973276, 612069802117, 935659503771, 155849195523, 496954376199, 892635054198, 124100018247, 794789085315, 767914344455, 132181131335, 305909137415, 307643023366, 401501257861, 124417081477]
  | 3 => [182606758014, 280395382792, 602133692424, 979776241685, 402651611207, 85960491156, 159017271428, 1004646826118, 1235191398543, 257794113674, 1047461896, 145157718150, 420422287495, 358376931474, 457092694142, 754567938174, 49222647816, 81802756227, 125815685259, 149421555849, 261237571738, 775213023239, 70744997896, 357295521933, 215940792473, 924148957308, 329254895622, 1118836949145, 201400058000, 51130204303, 311731290247, 1286775701536, 463066955926, 541038608391, 692463927446, 1078371680337, 75071160463, 77947601043, 670198530079, 751838232702, 644801036369, 494531182663, 700021735570, 839489028177, 988688482444, 538305626195, 689219174471, 1086524555272, 1086715265167, 289034141702, 954363871364, 5729484936, 36598317064, 41581609086, 66731704456, 595357008008, 89552060551, 437375139903, 744645918727, 1098180264091, 171581112352, 521927655542, 956825534616, 6647447584]
  | 4 => [25007357984, 447942033553, 577936359556, 928463257603, 185270599728, 269923188835, 648259240072, 797998710915, 226017411079, 547038429247, 397356302368, 697677381778, 469245362308, 516743561334, 171692785696, 179433898118, 807616446602, 178320834566, 183697735817, 328761213067, 368911319184, 567436443654, 777730064522, 218641465487, 479384961167, 184640274438, 264739094627, 282607026320, 132337172623, 266699276294, 321249869970, 225163411592, 441333842046, 446548213766, 333620641891, 676040605704, 73963274247, 247972167743, 538766409786, 1284149149704, 247066132612, 777252110367, 1058522595336, 3255697541, 79125348423, 543030247494, 145057710112, 649707389064, 212558872722, 195756163104, 243113000992, 543290687587, 64906330238, 101793792008, 441866190880, 211423264886, 399628501116, 69170167953, 308855832678, 237834141829, 846085947424, 370359468176, 370753274011, 218753794111]
  | 5 => [220089614479, 359159234714, 170893901831, 373864071251, 539444969614, 689614028924, 181696593928, 568552063128, 1122026455072, 120280580177, 29628760182, 27265597573, 319919554566, 532525547528, 653057064967, 724950515718, 842124558343, 656230645899, 960662077595, 842678534152, 170082566279, 692408680456, 853409661082, 116349141134, 217887080550, 566575890566, 225193951374, 593390534802, 570839728265, 729957203974, 1089631879294, 132686610440, 134070141009, 588602474631, 706652274836, 1139264913456, 468264026177, 557448691868, 1064902328459, 97974354058, 336665313419, 1061991677960, 11670061194, 315629764757, 701679468670, 1110000074897, 325786075282, 427526914131, 191967854655, 211920486458, 318740561991, 819348635779, 216184324166, 409259999239, 439393386650, 92541943829, 223932383295, 174960410632, 157545398330, 327596638340, 760670388231, 61541777541, 442921123971, 517227544710]
  | 6 => [734043897862, 259986817157, 13011058720, 648843427848, 887471276038, 99422503050, 163504062535, 746116546692, 934616629402, 334230126723, 779127488638, 420874289217, 876560056378, 3643277446, 635787018261, 15308423174, 2530213894, 7907115145, 70910148754, 754237243525, 42850844815, 5641011335, 303594340495, 128011927688, 200329003143, 311532978182, 402699976830, 597825093786, 753803395080, 59232551056, 1194527424577, 372403404871, 596907458710, 630784786497, 489430057106, 1182138630176, 301651656712, 623293235248, 584057749510, 702709825682, 987925708848, 260785176702, 294008979582, 474455474184, 498166726787, 565770256519, 298272817297, 324185620487, 374441246778, 734692442236]
  | _ => []
def Sd2_0_cpT_L8 : Nat → List Nat
  | 0 => [442156384304, 2197721710640, 15861246918704, 22630242451504, 10860036030470, 11321455738928, 15325848076336, 21536781828144, 2857094283312, 7655127187504, 18591523733567, 26760393719856, 8068697686079, 10151828062271, 17985276870662, 20777567780927, 5285663473712, 14402988802054]
  | _ => []
def Sd2_0_cpT : Nat → Nat → List Nat
  | 4 => Sd2_0_cpT_L4
  | 5 => Sd2_0_cpT_L5
  | 6 => Sd2_0_cpT_L6
  | 7 => Sd2_0_cpT_L7
  | 8 => Sd2_0_cpT_L8
  | _ => fun _ => []
def Sd2_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 5]
  | _ => []
def Sd2_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 9, 9, 13, 14, 17, 20, 20, 21, 24, 25, 25, 29, 31, 32, 36, 36, 40, 42, 44, 48, 51, 54, 55, 55, 56, 59, 60, 61, 63, 65, 67, 68, 69, 69, 70, 74, 75, 75, 77, 80, 81, 83, 84, 88, 90, 90, 93, 95, 96, 98, 100, 104, 107, 111, 112, 113, 117]
  | _ => []
def Sd2_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 8, 12, 16, 16, 18, 21, 23, 25, 27, 29, 32, 34, 36, 37, 38, 40, 40, 42, 44, 45, 47, 50, 51, 52, 54, 54, 55, 57, 60, 63, 65, 67, 70, 70, 75, 78, 80, 83, 85, 87, 88, 91, 91, 93, 96, 99, 99, 102, 106, 106, 110, 112, 115, 118, 118, 119, 121, 122, 125, 126, 127]
  | 1 => [129, 132, 135, 137, 140, 142, 143, 146, 147, 150, 152, 152, 153, 153, 153, 156, 157, 159, 162, 163, 163, 164, 165, 165, 167, 168, 169, 170, 173, 174, 176, 184, 186, 186, 187, 191, 192, 192, 195, 199, 202, 204, 206, 208, 210, 214, 216, 221, 223, 223, 224, 224, 227, 227, 231, 232, 235, 236, 238, 239, 240, 244, 246, 249]
  | 2 => [250, 250, 251, 253, 255, 255, 257, 259, 261, 262, 263, 264, 264, 267, 269, 271, 273, 275, 277, 282, 283, 286, 292, 293, 295, 298, 298, 298, 303, 304, 304, 307, 313, 316, 318, 322, 323, 326, 329, 331, 334, 334, 334, 336, 339, 345, 346, 349, 350, 351, 354, 355, 357, 360, 363, 365, 367, 368, 368, 370, 375, 376, 378, 379]
  | 3 => [381, 383, 383, 383, 386, 390, 392, 394, 396, 397, 398, 400, 403, 405, 409, 416, 417, 420, 421, 424, 426, 427, 429, 429, 434, 436, 438, 441, 441, 442, 443, 446, 448, 450, 452, 452, 455, 459, 459, 463, 465, 471, 472, 476, 478, 479, 480, 480, 482, 484, 486, 487, 489, 490, 491, 492]
  | _ => []
def Sd2_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 3, 3, 6, 8, 10, 12, 15, 20, 26, 27, 28, 30, 34, 36, 39, 44, 46, 50, 52, 54, 56, 59, 60, 61, 61, 66, 70, 70, 72, 72, 75, 77, 77, 81, 86, 87, 92, 97, 98, 100, 101, 101, 104, 108, 109, 110, 111, 112, 114, 114, 117, 119, 121, 123, 125, 125, 128, 132, 133, 135, 137, 139]
  | 1 => [142, 143, 145, 145, 147, 147, 149, 151, 152, 154, 157, 159, 159, 164, 167, 170, 171, 172, 172, 173, 179, 179, 181, 184, 186, 187, 190, 190, 190, 191, 196, 196, 196, 197, 199, 201, 202, 202, 205, 208, 214, 216, 218, 220, 221, 224, 225, 227, 228, 232, 233, 237, 241, 242, 243, 248, 250, 252, 255, 256, 256, 256, 260, 261]
  | 2 => [264, 266, 266, 267, 268, 270, 272, 273, 279, 280, 281, 284, 287, 290, 292, 296, 299, 302, 304, 305, 308, 311, 313, 314, 315, 317, 319, 322, 326, 329, 330, 331, 337, 337, 338, 339, 339, 340, 343, 343, 343, 346, 348, 351, 356, 356, 357, 357, 357, 359, 361, 362, 362, 366, 368, 371, 372, 375, 377, 378, 378, 378, 380, 381]
  | 3 => [385, 386, 387, 389, 392, 393, 393, 395, 395, 397, 399, 400, 404, 405, 407, 413, 415, 418, 420, 422, 422, 425, 427, 430, 432, 432, 434]
  | _ => []
def Sd2_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 4, 4, 8, 9, 12, 14, 16, 18, 18, 18]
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
  | 0 => checkCutEntry dom_d10_8 roots_d10_8 8 s ws hint
  | 1 => checkCutEntry dom_d66_64 roots_d66_64 8 s ws hint
  | 2 => checkCutEntry dom_d18_16 roots_d18_16 7 s ws hint
  | 3 => checkCutEntry dom_d6_4 roots_d6_4 6 s ws hint
  | 4 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 5 => checkCutEntry dom_d23_21 roots_d23_21 4 s ws hint
  | 6 => checkCutEntry dom_d34_32 roots_d34_32 5 s ws hint
  | 7 => checkCutEntry dom_d50_48 roots_d50_48 4 s ws hint
  | 8 => checkCutEntry dom_d70_68 roots_d70_68 5 s ws hint
  | 9 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · contradiction
theorem Sd2_0_cutHit_sound {u ys} (h : Sd2_0_cutHit u ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := Sd2_0_cutHitH_sound h
def Sd2_0_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18374966859414961920, 56)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z4 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 4) 1 0 = true)
theorem Sd2_0_z5_0 : span (Sd2_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd2_0_z5_1 : span (Sd2_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd2_0_z5_2 : span (Sd2_0_Z 5) 3 8 = true := by decide +kernel
theorem Sd2_0_z5 : ∀ i, 0 ≤ i → i < 11 → Sd2_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd2_0_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd2_0_z5_1 i (by omega) (by omega) else span_ok Sd2_0_z5_2 i (by omega) (by omega)))
theorem Sd2_0_z6_0 : span (Sd2_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd2_0_z6_1 : span (Sd2_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd2_0_z6_2 : span (Sd2_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd2_0_z6_3 : span (Sd2_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd2_0_z6_4 : span (Sd2_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd2_0_z6_5 : span (Sd2_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd2_0_z6_6 : span (Sd2_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd2_0_z6_7 : span (Sd2_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd2_0_z6_8 : span (Sd2_0_Z 6) 2 32 = true := by decide +kernel
theorem Sd2_0_z6 : ∀ i, 0 ≤ i → i < 34 → Sd2_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd2_0_z6_0 i (by omega) (by omega) else span_ok Sd2_0_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd2_0_z6_2 i (by omega) (by omega) else span_ok Sd2_0_z6_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd2_0_z6_4 i (by omega) (by omega) else span_ok Sd2_0_z6_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd2_0_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd2_0_z6_7 i (by omega) (by omega) else span_ok Sd2_0_z6_8 i (by omega) (by omega)))))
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
theorem Sd2_0_z7 : ∀ i, 0 ≤ i → i < 52 → Sd2_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd2_0_z7_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd2_0_z7_1 i (by omega) (by omega) else span_ok Sd2_0_z7_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd2_0_z7_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd2_0_z7_4 i (by omega) (by omega) else span_ok Sd2_0_z7_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd2_0_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd2_0_z7_7 i (by omega) (by omega) else span_ok Sd2_0_z7_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd2_0_z7_9 i (by omega) (by omega) else span_ok Sd2_0_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd2_0_z7_11 i (by omega) (by omega) else span_ok Sd2_0_z7_12 i (by omega) (by omega)))))
theorem Sd2_0_z8_0 : span (Sd2_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd2_0_z8_1 : span (Sd2_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd2_0_z8_2 : span (Sd2_0_Z 8) 3 8 = true := by decide +kernel
theorem Sd2_0_z8 : ∀ i, 0 ≤ i → i < 11 → Sd2_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd2_0_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd2_0_z8_1 i (by omega) (by omega) else span_ok Sd2_0_z8_2 i (by omega) (by omega)))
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
    [((14757395258967641292 * 18446744073709551616 + 14757395258967641292), 80, 82)] (by decide +kernel) (by decide +kernel) low_d2_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101974__k11_aux

theorem PEqualNP.Outside.V_meta_101974__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193989721958460110937343235717070848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193989721958460110937343235717070848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101974__k11_aux.upper, PEqualNP.Outside.V_meta_101974__k11_aux.lower⟩
