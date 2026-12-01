import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112040__k11_aux

def tabT : ℕ := 0xfffffffffffff0f0 * 2 ^ 64 + 0xffc0fac0fa000000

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

def dom_d15_8 : Nat := (72058693566333184 * 18446744073709551616 + 72058693566333184)
set_option maxRecDepth 100000 in
def roots_d15_8 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_8_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd15_8_r1sG : List Nat := [24, 24, 40, 40, 72, 72]
set_option maxRecDepth 100000 in
def Sd15_8_r2sG : List Nat := [56, 88, 56, 104, 88, 104]
def Sd15_8_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_8_pool6G : List Nat := []
def Sd15_8_xsM : List Nat := roots_d15_8.map (· &&& dom_d15_8)
def Sd15_8_goalM : Nat := goalT &&& dom_d15_8
def Sd15_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_8_dictT : Nat → List Nat
  | 0 => [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_8_wireAt (i : Nat) : Nat := (Sd15_8_dictT (i / 64)).getD (i % 64) 0
def Sd15_8_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_8_stT_L2
  | 3 => Sd15_8_stT_L3
  | _ => fun _ => []
def Sd15_8_SS (s j : Nat) : List Nat := ((Sd15_8_stT s (j / 64)).getD (j % 64) []).map Sd15_8_wireAt
def Sd15_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w))
theorem Sd15_8_SD_eq (s j : Nat) :
    Sd15_8_SD s j = (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w)) := rfl
def Sd15_8_htAt (s i : Nat) : Nat := hk 0 (Sd15_8_SS s i)
def Sd15_8_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_8_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT : Nat → Nat → List Nat
  | 2 => Sd15_8_btT_L2
  | 3 => Sd15_8_btT_L3
  | _ => fun _ => []
def Sd15_8_btAt (s b : Nat) : Nat := (Sd15_8_btT s (b / 64)).getD (b % 64) 0
def Sd15_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_8_htAt s) (Sd15_8_NN s) h1 4 (Sd15_8_btAt s (h1 % Sd15_8_BM s))
def Sd15_8_idx (s : Nat) (zs : List Nat) : Nat := Sd15_8_idxH s (hk 0 zs)
def Sd15_8_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_8_CM : Nat → Nat
  | _ => 1
def Sd15_8_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbAt (s b : Nat) : Nat := (Sd15_8_cbT s (b / 64)).getD (b % 64) 0
def Sd15_8_cpAt (s i : Nat) : Nat := (Sd15_8_cpT s (i / 64)).getD (i % 64) 0
def Sd15_8_cvAt (k : Nat) : Nat :=
  let e := (Sd15_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_8_cpAt s) (fun k => Sd15_8_checkCutByIdx s ws (Sd15_8_cvAt k)) (h1 / Sd15_8_CM s) 12
    (Sd15_8_cbAt s (h1 % Sd15_8_CM s)) (Sd15_8_cbAt s (h1 % Sd15_8_CM s + 1))
def Sd15_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_8_cutHitH s (hk 0 ws) ws
theorem Sd15_8_cutHitH_sound {u ys} (h : Sd15_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := by
  unfold Sd15_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_8_checkCutByIdx u ys (Sd15_8_cvAt k) = true := hk1
  unfold Sd15_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_8_cutHit_sound {u ys} (h : Sd15_8_cutHit u ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := Sd15_8_cutHitH_sound h
def Sd15_8_symsG : List (List (Nat × Nat)) := []
theorem Sd15_8_symsG_ok : Sd15_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_8 == dom_d15_8) && (applyMoves ms Sd15_8_goalM == Sd15_8_goalM)) = true := by decide +kernel
def Sd15_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_8_xsG : List Nat := [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
def Sd15_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_8_symsG cz (hk 0 cz)
def Sd15_8_oriC (zs : List Nat) : List Nat := capply dom_d15_8 Sd15_8_goalM (csel (ckeys Sd15_8_xsG Sd15_8_goalM zs) Sd15_8_netG) zs
def Sd15_8_ori (zs : List Nat) : List Nat := Sd15_8_oriP (Sd15_8_oriC zs)
theorem Sd15_8_ori_ok {u ys} (h : RunD dom_d15_8 Sd15_8_goalM u ys) : RunD dom_d15_8 Sd15_8_goalM u (Sd15_8_ori ys) :=
  pickMin_runD 0 (Sd15_8_oriC ys) (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h) Sd15_8_symsG (Sd15_8_oriC ys) (hk 0 (Sd15_8_oriC ys)) Sd15_8_symsG_ok (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h)
def Sd15_8_Z (s : Nat) := bar dom_d15_8 Sd15_8_goalM Sd15_8_pairsG Sd15_8_r1sG Sd15_8_r2sG Sd15_8_mpG Sd15_8_SD Sd15_8_SS Sd15_8_NN Sd15_8_htAt Sd15_8_idxH Sd15_8_ori 0 Sd15_8_pool6G Sd15_8_cutHitH s
theorem Sd15_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 0 i = true := by omega
theorem Sd15_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 3) 1 0 = true)
theorem Sd15_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_8_NN s, Sd15_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z3 i (Nat.zero_le i) hi
def Sd15_8_RootG (s : Nat) : Bool :=
  scr dom_d15_8 Sd15_8_goalM s Sd15_8_pool6G Sd15_8_xsM || Sd15_8_cutHit s (Sd15_8_ori Sd15_8_xsM) || found Sd15_8_SS Sd15_8_NN Sd15_8_idx s (Sd15_8_ori Sd15_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_rootChecked : span Sd15_8_RootG 2 2 = true := by decide +kernel
theorem Sd15_8_proper_failG : ∀ zs ∈ Sd15_8_xsM.sublists, zs ≠ Sd15_8_xsM → unorientedCov Sd15_8_pairsG zs = false := by decide +kernel
theorem Sd15_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_8 Sd15_8_goalM s Sd15_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_8_rootChecked s hmin (by omega)
  unfold Sd15_8_RootG at hr
  rw [scr_no Sd15_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_8_cutHit_sound hcut (Sd15_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_8_SD_eq (by decide +kernel) Sd15_8_ori_ok Sd15_8_cutHitH_sound Sd15_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_8_ori_ok h))
theorem Sd15_8_noCircuit : Lower dom_d15_8 roots_d15_8 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_8_proper_failG Sd15_8_noRunFull
theorem low_d15_8 : Lower dom_d15_8 roots_d15_8 goalT 4 := Sd15_8_noCircuit

def dom_d43_8 : Nat := (285217024 * 18446744073709551616 + 285217024)
set_option maxRecDepth 100000 in
def roots_d43_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d43_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d43_8 : Lower dom_d43_8 roots_d43_8 goalT 4 :=
  lower_iso isoMv_d43_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_8

def dom_d75_8 : Nat := 1224997790627664128
set_option maxRecDepth 100000 in
def roots_d75_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d75_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d75_8 : Lower dom_d75_8 roots_d75_8 goalT 4 :=
  lower_iso isoMv_d75_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_8

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_8_pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (12, 76), (24, 28), (24, 56), (24, 88), (40, 44), (40, 56), (40, 104), (72, 76), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd11_8_r1sG : List Nat := [12, 12, 12, 24, 24, 24, 40, 40, 40, 72, 72, 72]
set_option maxRecDepth 100000 in
def Sd11_8_r2sG : List Nat := [28, 44, 76, 28, 56, 88, 44, 56, 104, 76, 88, 104]
def Sd11_8_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_8_pool6G : List Nat := []
def Sd11_8_xsM : List Nat := roots_d11_8.map (· &&& dom_d11_8)
def Sd11_8_goalM : Nat := goalT &&& dom_d11_8
def Sd11_8_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd11_8_dictT : Nat → List Nat
  | 0 => [(1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1224997790627659776 * 18446744073709551616 + 1224997790627659776), (1224997790627664128 * 18446744073709551616 + 1224979098929987584), (1224997790627664128 * 18446744073709551616 + 1224997790342447104), (1224979098929987584 * 18446744073709551616 + 1224979098929987584), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1224997790627664128 * 18446744073709551616 + 0), (1224997790627664128 * 18446744073709551616 + 1224997790627659776), (18691697676544 * 18446744073709551616 + 18691697676544), (72058693566333184 * 18446744073709551616 + 72058693566333184), 285217024]
  | _ => []
def Sd11_8_wireAt (i : Nat) : Nat := (Sd11_8_dictT (i / 64)).getD (i % 64) 0
def Sd11_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 4, 5, 2, 3], [8, 9, 5, 6], [10, 0, 4, 5, 6]]
  | _ => []
def Sd11_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6], [9, 4, 5, 6], [0, 4, 5, 6, 3]]
  | _ => []
def Sd11_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6]]
  | _ => []
def Sd11_8_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_8_stT_L3
  | 4 => Sd11_8_stT_L4
  | 5 => Sd11_8_stT_L5
  | 6 => Sd11_8_stT_L6
  | _ => fun _ => []
def Sd11_8_SS (s j : Nat) : List Nat := ((Sd11_8_stT s (j / 64)).getD (j % 64) []).map Sd11_8_wireAt
def Sd11_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_8_SS s j).map (fun w => (w, projBit Sd11_8_r1sG w, projBit Sd11_8_r2sG w))
theorem Sd11_8_SD_eq (s j : Nat) :
    Sd11_8_SD s j = (Sd11_8_SS s j).map (fun w => (w, projBit Sd11_8_r1sG w, projBit Sd11_8_r2sG w)) := rfl
def Sd11_8_htAt (s i : Nat) : Nat := hk 0 (Sd11_8_SS s i)
def Sd11_8_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd11_8_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 3, 4]
  | _ => []
def Sd11_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2]
  | _ => []
def Sd11_8_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_8_btT : Nat → Nat → List Nat
  | 3 => Sd11_8_btT_L3
  | 4 => Sd11_8_btT_L4
  | 5 => Sd11_8_btT_L5
  | 6 => Sd11_8_btT_L6
  | _ => fun _ => []
def Sd11_8_btAt (s b : Nat) : Nat := (Sd11_8_btT s (b / 64)).getD (b % 64) 0
def Sd11_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_8_htAt s) (Sd11_8_NN s) h1 4 (Sd11_8_btAt s (h1 % Sd11_8_BM s))
def Sd11_8_idx (s : Nat) (zs : List Nat) : Nat := Sd11_8_idxH s (hk 0 zs)
def Sd11_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd11_8_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd11_8_cpT_L2 : Nat → List Nat
  | 0 => [172463072215040]
  | _ => []
def Sd11_8_cpT_L3 : Nat → List Nat
  | 0 => [24636787064833, 34495168708609, 82242840428546, 89764048863232]
  | _ => []
def Sd11_8_cpT_L4 : Nat → List Nat
  | 0 => [14782072225793, 38659315662849, 41846233825280, 10685471326208, 37074687950850, 50241816887297, 54709450375168, 26008385224704]
  | _ => []
def Sd11_8_cpT_L5 : Nat → List Nat
  | 0 => [96648289189889, 136773626036224]
  | _ => []
def Sd11_8_cpT : Nat → Nat → List Nat
  | 2 => Sd11_8_cpT_L2
  | 3 => Sd11_8_cpT_L3
  | 4 => Sd11_8_cpT_L4
  | 5 => Sd11_8_cpT_L5
  | _ => fun _ => []
def Sd11_8_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_8_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd11_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 4, 7, 8]
  | _ => []
def Sd11_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd11_8_cbT : Nat → Nat → List Nat
  | 2 => Sd11_8_cbT_L2
  | 3 => Sd11_8_cbT_L3
  | 4 => Sd11_8_cbT_L4
  | 5 => Sd11_8_cbT_L5
  | _ => fun _ => []
def Sd11_8_cbAt (s b : Nat) : Nat := (Sd11_8_cbT s (b / 64)).getD (b % 64) 0
def Sd11_8_cpAt (s i : Nat) : Nat := (Sd11_8_cpT s (i / 64)).getD (i % 64) 0
def Sd11_8_cvAt (k : Nat) : Nat :=
  let e := (Sd11_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_8 roots_d15_8 4 s ws hint
  | 1 => checkCutEntry dom_d43_8 roots_d43_8 4 s ws hint
  | 2 => checkCutEntry dom_d75_8 roots_d75_8 4 s ws hint
  | _ => false
def Sd11_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_8_cpAt s) (fun k => Sd11_8_checkCutByIdx s ws (Sd11_8_cvAt k)) (h1 / Sd11_8_CM s) 12
    (Sd11_8_cbAt s (h1 % Sd11_8_CM s)) (Sd11_8_cbAt s (h1 % Sd11_8_CM s + 1))
def Sd11_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_8_cutHitH s (hk 0 ws) ws
theorem Sd11_8_cutHitH_sound {u ys} (h : Sd11_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_8 Sd11_8_goalM u ys := by
  unfold Sd11_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_8_checkCutByIdx u ys (Sd11_8_cvAt k) = true := hk1
  unfold Sd11_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_8 _ hc
  · contradiction
theorem Sd11_8_cutHit_sound {u ys} (h : Sd11_8_cutHit u ys = true) : ¬ RunD dom_d11_8 Sd11_8_goalM u ys := Sd11_8_cutHitH_sound h
def Sd11_8_symsG : List (List (Nat × Nat)) := []
theorem Sd11_8_symsG_ok : Sd11_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_8 == dom_d11_8) && (applyMoves ms Sd11_8_goalM == Sd11_8_goalM)) = true := by decide +kernel
def Sd11_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd11_8_xsG : List Nat := [(1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1224979098929987584 * 18446744073709551616 + 1224979098929987584), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1224997790627664128 * 18446744073709551616 + 0)]
def Sd11_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_8_symsG cz (hk 0 cz)
def Sd11_8_oriC (zs : List Nat) : List Nat := capply dom_d11_8 Sd11_8_goalM (csel (ckeys Sd11_8_xsG Sd11_8_goalM zs) Sd11_8_netG) zs
def Sd11_8_ori (zs : List Nat) : List Nat := Sd11_8_oriP (Sd11_8_oriC zs)
theorem Sd11_8_ori_ok {u ys} (h : RunD dom_d11_8 Sd11_8_goalM u ys) : RunD dom_d11_8 Sd11_8_goalM u (Sd11_8_ori ys) :=
  pickMin_runD 0 (Sd11_8_oriC ys) (capply_runD (csel (ckeys Sd11_8_xsG Sd11_8_goalM ys) Sd11_8_netG) ys h) Sd11_8_symsG (Sd11_8_oriC ys) (hk 0 (Sd11_8_oriC ys)) Sd11_8_symsG_ok (capply_runD (csel (ckeys Sd11_8_xsG Sd11_8_goalM ys) Sd11_8_netG) ys h)
def Sd11_8_Z (s : Nat) := bar dom_d11_8 Sd11_8_goalM Sd11_8_pairsG Sd11_8_r1sG Sd11_8_r2sG Sd11_8_mpG Sd11_8_SD Sd11_8_SS Sd11_8_NN Sd11_8_htAt Sd11_8_idxH Sd11_8_ori 0 Sd11_8_pool6G Sd11_8_cutHitH s
theorem Sd11_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 0 i = true := by omega
theorem Sd11_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 1 i = true := by omega
theorem Sd11_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z4 : ∀ i, 0 ≤ i → i < 4 → Sd11_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z5 : ∀ i, 0 ≤ i → i < 3 → Sd11_8_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z6 : ∀ i, 0 ≤ i → i < 1 → Sd11_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 6) 1 0 = true)
theorem Sd11_8_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd11_8_NN s, Sd11_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z6 i (Nat.zero_le i) hi
def Sd11_8_RootG (s : Nat) : Bool :=
  scr dom_d11_8 Sd11_8_goalM s Sd11_8_pool6G Sd11_8_xsM || Sd11_8_cutHit s (Sd11_8_ori Sd11_8_xsM) || found Sd11_8_SS Sd11_8_NN Sd11_8_idx s (Sd11_8_ori Sd11_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_rootChecked : span Sd11_8_RootG 4 3 = true := by decide +kernel
theorem Sd11_8_proper_failG : ∀ zs ∈ Sd11_8_xsM.sublists, zs ≠ Sd11_8_xsM → unorientedCov Sd11_8_pairsG zs = false := by decide +kernel
theorem Sd11_8_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d11_8 Sd11_8_goalM s Sd11_8_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_8_rootChecked s hmin (by omega)
  unfold Sd11_8_RootG at hr
  rw [scr_no Sd11_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_8_cutHit_sound hcut (Sd11_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_8_SD_eq (by decide +kernel) Sd11_8_ori_ok Sd11_8_cutHitH_sound Sd11_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_8_ori_ok h))
theorem Sd11_8_noCircuit : Lower dom_d11_8 roots_d11_8 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd11_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_8_proper_failG Sd11_8_noRunFull
theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 7 := Sd11_8_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 1224997790627664128), 20, 28)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_10_pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (42, 106), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd15_10_r1sG : List Nat := [26, 26, 42, 42, 74, 74]
set_option maxRecDepth 100000 in
def Sd15_10_r2sG : List Nat := [58, 90, 58, 106, 90, 106]
def Sd15_10_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_10_pool6G : List Nat := []
def Sd15_10_xsM : List Nat := roots_d15_10.map (· &&& dom_d15_10)
def Sd15_10_goalM : Nat := goalT &&& dom_d15_10
def Sd15_10_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_10_dictT : Nat → List Nat
  | 0 => [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_10_wireAt (i : Nat) : Nat := (Sd15_10_dictT (i / 64)).getD (i % 64) 0
def Sd15_10_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_10_stT_L2
  | 3 => Sd15_10_stT_L3
  | _ => fun _ => []
def Sd15_10_SS (s j : Nat) : List Nat := ((Sd15_10_stT s (j / 64)).getD (j % 64) []).map Sd15_10_wireAt
def Sd15_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w))
theorem Sd15_10_SD_eq (s j : Nat) :
    Sd15_10_SD s j = (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w)) := rfl
def Sd15_10_htAt (s i : Nat) : Nat := hk 0 (Sd15_10_SS s i)
def Sd15_10_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_10_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT : Nat → Nat → List Nat
  | 2 => Sd15_10_btT_L2
  | 3 => Sd15_10_btT_L3
  | _ => fun _ => []
def Sd15_10_btAt (s b : Nat) : Nat := (Sd15_10_btT s (b / 64)).getD (b % 64) 0
def Sd15_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_10_htAt s) (Sd15_10_NN s) h1 4 (Sd15_10_btAt s (h1 % Sd15_10_BM s))
def Sd15_10_idx (s : Nat) (zs : List Nat) : Nat := Sd15_10_idxH s (hk 0 zs)
def Sd15_10_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_10_CM : Nat → Nat
  | _ => 1
def Sd15_10_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbAt (s b : Nat) : Nat := (Sd15_10_cbT s (b / 64)).getD (b % 64) 0
def Sd15_10_cpAt (s i : Nat) : Nat := (Sd15_10_cpT s (i / 64)).getD (i % 64) 0
def Sd15_10_cvAt (k : Nat) : Nat :=
  let e := (Sd15_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_10_cpAt s) (fun k => Sd15_10_checkCutByIdx s ws (Sd15_10_cvAt k)) (h1 / Sd15_10_CM s) 12
    (Sd15_10_cbAt s (h1 % Sd15_10_CM s)) (Sd15_10_cbAt s (h1 % Sd15_10_CM s + 1))
def Sd15_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_10_cutHitH s (hk 0 ws) ws
theorem Sd15_10_cutHitH_sound {u ys} (h : Sd15_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := by
  unfold Sd15_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_10_checkCutByIdx u ys (Sd15_10_cvAt k) = true := hk1
  unfold Sd15_10_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_10_cutHit_sound {u ys} (h : Sd15_10_cutHit u ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := Sd15_10_cutHitH_sound h
def Sd15_10_symsG : List (List (Nat × Nat)) := []
theorem Sd15_10_symsG_ok : Sd15_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_10 == dom_d15_10) && (applyMoves ms Sd15_10_goalM == Sd15_10_goalM)) = true := by decide +kernel
def Sd15_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_10_xsG : List Nat := [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
def Sd15_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_10_symsG cz (hk 0 cz)
def Sd15_10_oriC (zs : List Nat) : List Nat := capply dom_d15_10 Sd15_10_goalM (csel (ckeys Sd15_10_xsG Sd15_10_goalM zs) Sd15_10_netG) zs
def Sd15_10_ori (zs : List Nat) : List Nat := Sd15_10_oriP (Sd15_10_oriC zs)
theorem Sd15_10_ori_ok {u ys} (h : RunD dom_d15_10 Sd15_10_goalM u ys) : RunD dom_d15_10 Sd15_10_goalM u (Sd15_10_ori ys) :=
  pickMin_runD 0 (Sd15_10_oriC ys) (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h) Sd15_10_symsG (Sd15_10_oriC ys) (hk 0 (Sd15_10_oriC ys)) Sd15_10_symsG_ok (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h)
def Sd15_10_Z (s : Nat) := bar dom_d15_10 Sd15_10_goalM Sd15_10_pairsG Sd15_10_r1sG Sd15_10_r2sG Sd15_10_mpG Sd15_10_SD Sd15_10_SS Sd15_10_NN Sd15_10_htAt Sd15_10_idxH Sd15_10_ori 0 Sd15_10_pool6G Sd15_10_cutHitH s
theorem Sd15_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 0 i = true := by omega
theorem Sd15_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 3) 1 0 = true)
theorem Sd15_10_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_10_NN s, Sd15_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z3 i (Nat.zero_le i) hi
def Sd15_10_RootG (s : Nat) : Bool :=
  scr dom_d15_10 Sd15_10_goalM s Sd15_10_pool6G Sd15_10_xsM || Sd15_10_cutHit s (Sd15_10_ori Sd15_10_xsM) || found Sd15_10_SS Sd15_10_NN Sd15_10_idx s (Sd15_10_ori Sd15_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_rootChecked : span Sd15_10_RootG 2 2 = true := by decide +kernel
theorem Sd15_10_proper_failG : ∀ zs ∈ Sd15_10_xsM.sublists, zs ≠ Sd15_10_xsM → unorientedCov Sd15_10_pairsG zs = false := by decide +kernel
theorem Sd15_10_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_10 Sd15_10_goalM s Sd15_10_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_10_rootChecked s hmin (by omega)
  unfold Sd15_10_RootG at hr
  rw [scr_no Sd15_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_10_cutHit_sound hcut (Sd15_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_10_SD_eq (by decide +kernel) Sd15_10_ori_ok Sd15_10_cutHitH_sound Sd15_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_10_ori_ok h))
theorem Sd15_10_noCircuit : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_10_proper_failG Sd15_10_noRunFull
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 := Sd15_10_noCircuit

def dom_d43_10 : Nat := (1140868096 * 18446744073709551616 + 1140868096)
set_option maxRecDepth 100000 in
def roots_d43_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_10 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_10 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d43_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d43_10 : Lower dom_d43_10 roots_d43_10 goalT 4 :=
  lower_iso isoMv_d43_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_10

def dom_d75_10 : Nat := 4899991162510656512
set_option maxRecDepth 100000 in
def roots_d75_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_10 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_10 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d75_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d75_10 : Lower dom_d75_10 roots_d75_10 goalT 4 :=
  lower_iso isoMv_d75_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_10

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_10_pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (14, 78), (26, 30), (26, 58), (26, 90), (42, 46), (42, 58), (42, 106), (74, 78), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd11_10_r1sG : List Nat := [14, 14, 14, 26, 26, 26, 42, 42, 42, 74, 74, 74]
set_option maxRecDepth 100000 in
def Sd11_10_r2sG : List Nat := [30, 46, 78, 30, 58, 90, 46, 58, 106, 78, 90, 106]
def Sd11_10_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_10_pool6G : List Nat := []
def Sd11_10_xsM : List Nat := roots_d11_10.map (· &&& dom_d11_10)
def Sd11_10_goalM : Nat := goalT &&& dom_d11_10
def Sd11_10_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd11_10_dictT : Nat → List Nat
  | 0 => [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4899991162510639104 * 18446744073709551616 + 4899991162510639104), (4899991162510656512 * 18446744073709551616 + 4899916395719950336), (4899991162510656512 * 18446744073709551616 + 4899991161369788416), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), 1140868096, (4899991162510656512 * 18446744073709551616 + 0), (4899991162510656512 * 18446744073709551616 + 4899991162510639104), (74766790706176 * 18446744073709551616 + 74766790706176), (288234774265332736 * 18446744073709551616 + 288234774265332736)]
  | _ => []
def Sd11_10_wireAt (i : Nat) : Nat := (Sd11_10_dictT (i / 64)).getD (i % 64) 0
def Sd11_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_10_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [6, 0, 4, 5, 7], [0, 4, 5, 7, 8], [9, 10, 5, 7]]
  | _ => []
def Sd11_10_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7], [10, 4, 5, 7], [0, 4, 5, 7, 3]]
  | _ => []
def Sd11_10_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7]]
  | _ => []
def Sd11_10_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_10_stT_L3
  | 4 => Sd11_10_stT_L4
  | 5 => Sd11_10_stT_L5
  | 6 => Sd11_10_stT_L6
  | _ => fun _ => []
def Sd11_10_SS (s j : Nat) : List Nat := ((Sd11_10_stT s (j / 64)).getD (j % 64) []).map Sd11_10_wireAt
def Sd11_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_10_SS s j).map (fun w => (w, projBit Sd11_10_r1sG w, projBit Sd11_10_r2sG w))
theorem Sd11_10_SD_eq (s j : Nat) :
    Sd11_10_SD s j = (Sd11_10_SS s j).map (fun w => (w, projBit Sd11_10_r1sG w, projBit Sd11_10_r2sG w)) := rfl
def Sd11_10_htAt (s i : Nat) : Nat := hk 0 (Sd11_10_SS s i)
def Sd11_10_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd11_10_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_10_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 4, 4]
  | _ => []
def Sd11_10_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3]
  | _ => []
def Sd11_10_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_10_btT : Nat → Nat → List Nat
  | 3 => Sd11_10_btT_L3
  | 4 => Sd11_10_btT_L4
  | 5 => Sd11_10_btT_L5
  | 6 => Sd11_10_btT_L6
  | _ => fun _ => []
def Sd11_10_btAt (s b : Nat) : Nat := (Sd11_10_btT s (b / 64)).getD (b % 64) 0
def Sd11_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_10_htAt s) (Sd11_10_NN s) h1 4 (Sd11_10_btAt s (h1 % Sd11_10_BM s))
def Sd11_10_idx (s : Nat) (zs : List Nat) : Nat := Sd11_10_idxH s (hk 0 zs)
def Sd11_10_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd11_10_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd11_10_cpT_L2 : Nat → List Nat
  | 0 => [29987554197504]
  | _ => []
def Sd11_10_cpT_L3 : Nat → List Nat
  | 0 => [25539928260610, 23155034947585, 38507140612096, 41575424065538]
  | _ => []
def Sd11_10_cpT_L4 : Nat → List Nat
  | 0 => [24945254465538, 49419854413824, 15985071030272, 23524899422210, 55538378342400, 618894196737, 6398985764864, 36194274508802]
  | _ => []
def Sd11_10_cpT_L5 : Nat → List Nat
  | 0 => [90485686403074, 123549636034560]
  | _ => []
def Sd11_10_cpT : Nat → Nat → List Nat
  | 2 => Sd11_10_cpT_L2
  | 3 => Sd11_10_cpT_L3
  | 4 => Sd11_10_cpT_L4
  | 5 => Sd11_10_cpT_L5
  | _ => fun _ => []
def Sd11_10_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_10_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 4]
  | _ => []
def Sd11_10_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 8]
  | _ => []
def Sd11_10_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd11_10_cbT : Nat → Nat → List Nat
  | 2 => Sd11_10_cbT_L2
  | 3 => Sd11_10_cbT_L3
  | 4 => Sd11_10_cbT_L4
  | 5 => Sd11_10_cbT_L5
  | _ => fun _ => []
def Sd11_10_cbAt (s b : Nat) : Nat := (Sd11_10_cbT s (b / 64)).getD (b % 64) 0
def Sd11_10_cpAt (s i : Nat) : Nat := (Sd11_10_cpT s (i / 64)).getD (i % 64) 0
def Sd11_10_cvAt (k : Nat) : Nat :=
  let e := (Sd11_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_10 roots_d15_10 4 s ws hint
  | 1 => checkCutEntry dom_d43_10 roots_d43_10 4 s ws hint
  | 2 => checkCutEntry dom_d75_10 roots_d75_10 4 s ws hint
  | _ => false
def Sd11_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_10_cpAt s) (fun k => Sd11_10_checkCutByIdx s ws (Sd11_10_cvAt k)) (h1 / Sd11_10_CM s) 12
    (Sd11_10_cbAt s (h1 % Sd11_10_CM s)) (Sd11_10_cbAt s (h1 % Sd11_10_CM s + 1))
def Sd11_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_10_cutHitH s (hk 0 ws) ws
theorem Sd11_10_cutHitH_sound {u ys} (h : Sd11_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_10 Sd11_10_goalM u ys := by
  unfold Sd11_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_10_checkCutByIdx u ys (Sd11_10_cvAt k) = true := hk1
  unfold Sd11_10_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_10 _ hc
  · contradiction
theorem Sd11_10_cutHit_sound {u ys} (h : Sd11_10_cutHit u ys = true) : ¬ RunD dom_d11_10 Sd11_10_goalM u ys := Sd11_10_cutHitH_sound h
def Sd11_10_symsG : List (List (Nat × Nat)) := []
theorem Sd11_10_symsG_ok : Sd11_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_10 == dom_d11_10) && (applyMoves ms Sd11_10_goalM == Sd11_10_goalM)) = true := by decide +kernel
def Sd11_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd11_10_xsG : List Nat := [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4899991162510656512 * 18446744073709551616 + 0)]
def Sd11_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_10_symsG cz (hk 0 cz)
def Sd11_10_oriC (zs : List Nat) : List Nat := capply dom_d11_10 Sd11_10_goalM (csel (ckeys Sd11_10_xsG Sd11_10_goalM zs) Sd11_10_netG) zs
def Sd11_10_ori (zs : List Nat) : List Nat := Sd11_10_oriP (Sd11_10_oriC zs)
theorem Sd11_10_ori_ok {u ys} (h : RunD dom_d11_10 Sd11_10_goalM u ys) : RunD dom_d11_10 Sd11_10_goalM u (Sd11_10_ori ys) :=
  pickMin_runD 0 (Sd11_10_oriC ys) (capply_runD (csel (ckeys Sd11_10_xsG Sd11_10_goalM ys) Sd11_10_netG) ys h) Sd11_10_symsG (Sd11_10_oriC ys) (hk 0 (Sd11_10_oriC ys)) Sd11_10_symsG_ok (capply_runD (csel (ckeys Sd11_10_xsG Sd11_10_goalM ys) Sd11_10_netG) ys h)
def Sd11_10_Z (s : Nat) := bar dom_d11_10 Sd11_10_goalM Sd11_10_pairsG Sd11_10_r1sG Sd11_10_r2sG Sd11_10_mpG Sd11_10_SD Sd11_10_SS Sd11_10_NN Sd11_10_htAt Sd11_10_idxH Sd11_10_ori 0 Sd11_10_pool6G Sd11_10_cutHitH s
theorem Sd11_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 0 i = true := by omega
theorem Sd11_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 1 i = true := by omega
theorem Sd11_10_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z4 : ∀ i, 0 ≤ i → i < 4 → Sd11_10_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z5 : ∀ i, 0 ≤ i → i < 3 → Sd11_10_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z6 : ∀ i, 0 ≤ i → i < 1 → Sd11_10_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 6) 1 0 = true)
theorem Sd11_10_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd11_10_NN s, Sd11_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z6 i (Nat.zero_le i) hi
def Sd11_10_RootG (s : Nat) : Bool :=
  scr dom_d11_10 Sd11_10_goalM s Sd11_10_pool6G Sd11_10_xsM || Sd11_10_cutHit s (Sd11_10_ori Sd11_10_xsM) || found Sd11_10_SS Sd11_10_NN Sd11_10_idx s (Sd11_10_ori Sd11_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_rootChecked : span Sd11_10_RootG 4 3 = true := by decide +kernel
theorem Sd11_10_proper_failG : ∀ zs ∈ Sd11_10_xsM.sublists, zs ≠ Sd11_10_xsM → unorientedCov Sd11_10_pairsG zs = false := by decide +kernel
theorem Sd11_10_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d11_10 Sd11_10_goalM s Sd11_10_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_10_rootChecked s hmin (by omega)
  unfold Sd11_10_RootG at hr
  rw [scr_no Sd11_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_10_cutHit_sound hcut (Sd11_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_10_SD_eq (by decide +kernel) Sd11_10_ori_ok Sd11_10_cutHitH_sound Sd11_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_10_ori_ok h))
theorem Sd11_10_noCircuit : Lower dom_d11_10 roots_d11_10 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd11_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_10_proper_failG Sd11_10_noRunFull
theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 7 := Sd11_10_noCircuit

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 22, 30)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d67_0 : Nat := 1229782938247303441
set_option maxRecDepth 100000 in
def roots_d67_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_0 : Lower dom_d67_0 roots_d67_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1224997790627664128, 20, 28)] (by decide +kernel) (by decide +kernel) low_d75_8

def dom_d67_2 : Nat := 4919131752989213764
set_option maxRecDepth 100000 in
def roots_d67_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_2 : Lower dom_d67_2 roots_d67_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4899991162510656512, 22, 30)] (by decide +kernel) (by decide +kernel) low_d75_10

def dom_d97_32 : Nat := 6148914689804861440
set_option maxRecDepth 100000 in
def roots_d97_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd97_32_pairsG : List (Nat × Nat) := [(34, 38), (36, 38), (36, 44), (40, 44), (40, 56), (42, 46), (42, 58), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
set_option maxRecDepth 100000 in
def Sd97_32_r1sG : List Nat := [34, 36, 36, 40, 40, 42, 42, 48, 50, 50, 52, 52]
set_option maxRecDepth 100000 in
def Sd97_32_r2sG : List Nat := [38, 38, 44, 44, 56, 46, 58, 56, 54, 58, 54, 60]
def Sd97_32_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd97_32_pool6G : List Nat := []
def Sd97_32_xsM : List Nat := roots_d97_32.map (· &&& dom_d97_32)
def Sd97_32_goalM : Nat := goalT &&& dom_d97_32
def Sd97_32_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd97_32_dictT : Nat → List Nat
  | 0 => [4919131751843889152, 5787213825698693120, 6124988951712235520, 6148820866244280320]
  | _ => []
def Sd97_32_wireAt (i : Nat) : Nat := (Sd97_32_dictT (i / 64)).getD (i % 64) 0
def Sd97_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd97_32_stT : Nat → Nat → List (List Nat)
  | 3 => Sd97_32_stT_L3
  | _ => fun _ => []
def Sd97_32_SS (s j : Nat) : List Nat := ((Sd97_32_stT s (j / 64)).getD (j % 64) []).map Sd97_32_wireAt
def Sd97_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd97_32_SS s j).map (fun w => (w, projBit Sd97_32_r1sG w, projBit Sd97_32_r2sG w))
theorem Sd97_32_SD_eq (s j : Nat) :
    Sd97_32_SD s j = (Sd97_32_SS s j).map (fun w => (w, projBit Sd97_32_r1sG w, projBit Sd97_32_r2sG w)) := rfl
def Sd97_32_htAt (s i : Nat) : Nat := hk 0 (Sd97_32_SS s i)
def Sd97_32_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd97_32_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd97_32_btT : Nat → Nat → List Nat
  | 3 => Sd97_32_btT_L3
  | _ => fun _ => []
def Sd97_32_btAt (s b : Nat) : Nat := (Sd97_32_btT s (b / 64)).getD (b % 64) 0
def Sd97_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd97_32_htAt s) (Sd97_32_NN s) h1 4 (Sd97_32_btAt s (h1 % Sd97_32_BM s))
def Sd97_32_idx (s : Nat) (zs : List Nat) : Nat := Sd97_32_idxH s (hk 0 zs)
def Sd97_32_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd97_32_CM : Nat → Nat
  | _ => 1
def Sd97_32_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_32_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_32_cbAt (s b : Nat) : Nat := (Sd97_32_cbT s (b / 64)).getD (b % 64) 0
def Sd97_32_cpAt (s i : Nat) : Nat := (Sd97_32_cpT s (i / 64)).getD (i % 64) 0
def Sd97_32_cvAt (k : Nat) : Nat :=
  let e := (Sd97_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd97_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd97_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd97_32_cpAt s) (fun k => Sd97_32_checkCutByIdx s ws (Sd97_32_cvAt k)) (h1 / Sd97_32_CM s) 12
    (Sd97_32_cbAt s (h1 % Sd97_32_CM s)) (Sd97_32_cbAt s (h1 % Sd97_32_CM s + 1))
def Sd97_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd97_32_cutHitH s (hk 0 ws) ws
theorem Sd97_32_cutHitH_sound {u ys} (h : Sd97_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d97_32 Sd97_32_goalM u ys := by
  unfold Sd97_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd97_32_checkCutByIdx u ys (Sd97_32_cvAt k) = true := hk1
  unfold Sd97_32_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd97_32_cutHit_sound {u ys} (h : Sd97_32_cutHit u ys = true) : ¬ RunD dom_d97_32 Sd97_32_goalM u ys := Sd97_32_cutHitH_sound h
def Sd97_32_symsG : List (List (Nat × Nat)) := [[((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]]
theorem Sd97_32_symsG_ok : Sd97_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d97_32 == dom_d97_32) && (applyMoves ms Sd97_32_goalM == Sd97_32_goalM)) = true := by decide +kernel
def Sd97_32_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd97_32_xsG : List Nat := []
def Sd97_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd97_32_symsG cz (hk 0 cz)
def Sd97_32_oriC (zs : List Nat) : List Nat := capply dom_d97_32 Sd97_32_goalM (csel (ckeys Sd97_32_xsG Sd97_32_goalM zs) Sd97_32_netG) zs
def Sd97_32_ori (zs : List Nat) : List Nat := Sd97_32_oriP (Sd97_32_oriC zs)
theorem Sd97_32_ori_ok {u ys} (h : RunD dom_d97_32 Sd97_32_goalM u ys) : RunD dom_d97_32 Sd97_32_goalM u (Sd97_32_ori ys) :=
  pickMin_runD 0 (Sd97_32_oriC ys) (capply_runD (csel (ckeys Sd97_32_xsG Sd97_32_goalM ys) Sd97_32_netG) ys h) Sd97_32_symsG (Sd97_32_oriC ys) (hk 0 (Sd97_32_oriC ys)) Sd97_32_symsG_ok (capply_runD (csel (ckeys Sd97_32_xsG Sd97_32_goalM ys) Sd97_32_netG) ys h)
def Sd97_32_Z (s : Nat) := bar dom_d97_32 Sd97_32_goalM Sd97_32_pairsG Sd97_32_r1sG Sd97_32_r2sG Sd97_32_mpG Sd97_32_SD Sd97_32_SS Sd97_32_NN Sd97_32_htAt Sd97_32_idxH Sd97_32_ori 0 Sd97_32_pool6G Sd97_32_cutHitH s
theorem Sd97_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 0 i = true := by omega
theorem Sd97_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 1 i = true := by omega
theorem Sd97_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd97_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd97_32_Z 3) 1 0 = true)
theorem Sd97_32_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd97_32_NN s, Sd97_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd97_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z3 i (Nat.zero_le i) hi
def Sd97_32_RootG (s : Nat) : Bool :=
  scr dom_d97_32 Sd97_32_goalM s Sd97_32_pool6G Sd97_32_xsM || Sd97_32_cutHit s (Sd97_32_ori Sd97_32_xsM) || found Sd97_32_SS Sd97_32_NN Sd97_32_idx s (Sd97_32_ori Sd97_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_32_rootChecked : span Sd97_32_RootG 1 3 = true := by decide +kernel
theorem Sd97_32_proper_failG : ∀ zs ∈ Sd97_32_xsM.sublists, zs ≠ Sd97_32_xsM → unorientedCov Sd97_32_pairsG zs = false := by decide +kernel
theorem Sd97_32_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d97_32 Sd97_32_goalM s Sd97_32_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd97_32_rootChecked s hmin (by omega)
  unfold Sd97_32_RootG at hr
  rw [scr_no Sd97_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd97_32_cutHit_sound hcut (Sd97_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd97_32_SD_eq (by decide +kernel) Sd97_32_ori_ok Sd97_32_cutHitH_sound Sd97_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd97_32_ori_ok h))
theorem Sd97_32_noCircuit : Lower dom_d97_32 roots_d97_32 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd97_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd97_32_proper_failG Sd97_32_noRunFull
theorem low_d97_32 : Lower dom_d97_32 roots_d97_32 goalT 4 := Sd97_32_noCircuit

def dom_d83_18 : Nat := 4919056694140731392
set_option maxRecDepth 100000 in
def roots_d83_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d83_18 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d83_18 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d83_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d83_18 : Lower dom_d83_18 roots_d83_18 goalT 4 :=
  lower_iso isoMv_d83_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d83_18

def dom_d81_16 : Nat := 6148820867675914240
set_option maxRecDepth 100000 in
def roots_d81_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_16 : Lower dom_d81_16 roots_d81_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919056694140731392, 52, 54)] (by decide +kernel) (by decide +kernel) low_d83_18

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_0_pairsG : List (Nat × Nat) := [(6, 38), (12, 28), (12, 44), (14, 30), (14, 46), (20, 28), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (34, 38), (36, 38), (36, 44), (40, 44), (40, 56), (42, 46), (42, 58), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
set_option maxRecDepth 100000 in
def Sd65_0_r1sG : List Nat := [6, 12, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 34, 36, 36, 40, 40, 42, 42, 48, 50, 50, 52, 52]
set_option maxRecDepth 100000 in
def Sd65_0_r2sG : List Nat := [38, 28, 44, 30, 46, 28, 30, 54, 28, 56, 30, 58, 38, 38, 44, 44, 56, 46, 58, 56, 54, 58, 54, 60]
def Sd65_0_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd65_0_pool6G : List Nat := []
def Sd65_0_xsM : List Nat := roots_d65_0.map (· &&& dom_d65_0)
def Sd65_0_goalM : Nat := goalT &&& dom_d65_0
def Sd65_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd65_0_dictT : Nat → List Nat
  | 0 => [4919131752989213764, 5787213825698693120, 5787213827046133840, 6124988953138320640, 6148820867675914240, 6148914689804861440, 1431655765]
  | _ => []
def Sd65_0_wireAt (i : Nat) : Nat := (Sd65_0_dictT (i / 64)).getD (i % 64) 0
def Sd65_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 2, 3, 4]]
  | _ => []
def Sd65_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 2, 3, 4, 5]]
  | _ => []
def Sd65_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd65_0_stT_L5
  | 6 => Sd65_0_stT_L6
  | _ => fun _ => []
def Sd65_0_SS (s j : Nat) : List Nat := ((Sd65_0_stT s (j / 64)).getD (j % 64) []).map Sd65_0_wireAt
def Sd65_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w))
theorem Sd65_0_SD_eq (s j : Nat) :
    Sd65_0_SD s j = (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w)) := rfl
def Sd65_0_htAt (s i : Nat) : Nat := hk 0 (Sd65_0_SS s i)
def Sd65_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd65_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1]
  | _ => []
def Sd65_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_0_btT : Nat → Nat → List Nat
  | 5 => Sd65_0_btT_L5
  | 6 => Sd65_0_btT_L6
  | _ => fun _ => []
def Sd65_0_btAt (s b : Nat) : Nat := (Sd65_0_btT s (b / 64)).getD (b % 64) 0
def Sd65_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_0_htAt s) (Sd65_0_NN s) h1 4 (Sd65_0_btAt s (h1 % Sd65_0_BM s))
def Sd65_0_idx (s : Nat) (zs : List Nat) : Nat := Sd65_0_idxH s (hk 0 zs)
def Sd65_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (4, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd65_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd65_0_cpT_L4 : Nat → List Nat
  | 0 => [4617218686976, 88530773671938, 6025995157504, 16085866315777]
  | _ => []
def Sd65_0_cpT_L5 : Nat → List Nat
  | 0 => [13946687586306, 17688195956739, 1579601362947, 16953544409088, 10583800545282, 13707884036097, 14949941706754, 20655717023744, 2402515419140, 3496753496064, 6303196184576, 8551167164419, 21434360856576, 10597645811712, 13404088500224, 182139420674, 13196980322304, 19741940908033, 8239345958915, 167489765376, 1065511944192, 2219379851267, 10940176203779, 11318874931201]
  | _ => []
def Sd65_0_cpT : Nat → Nat → List Nat
  | 4 => Sd65_0_cpT_L4
  | 5 => Sd65_0_cpT_L5
  | _ => fun _ => []
def Sd65_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd65_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 7, 8, 8, 13, 15, 17, 18, 19, 24]
  | _ => []
def Sd65_0_cbT : Nat → Nat → List Nat
  | 4 => Sd65_0_cbT_L4
  | 5 => Sd65_0_cbT_L5
  | _ => fun _ => []
def Sd65_0_cbAt (s b : Nat) : Nat := (Sd65_0_cbT s (b / 64)).getD (b % 64) 0
def Sd65_0_cpAt (s i : Nat) : Nat := (Sd65_0_cpT s (i / 64)).getD (i % 64) 0
def Sd65_0_cvAt (k : Nat) : Nat :=
  let e := (Sd65_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_0 roots_d67_0 5 s ws hint
  | 1 => checkCutEntry dom_d67_2 roots_d67_2 5 s ws hint
  | 2 => checkCutEntry dom_d97_32 roots_d97_32 4 s ws hint
  | 3 => checkCutEntry dom_d75_8 roots_d75_8 4 s ws hint
  | 4 => checkCutEntry dom_d81_16 roots_d81_16 5 s ws hint
  | _ => false
def Sd65_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_0_cpAt s) (fun k => Sd65_0_checkCutByIdx s ws (Sd65_0_cvAt k)) (h1 / Sd65_0_CM s) 12
    (Sd65_0_cbAt s (h1 % Sd65_0_CM s)) (Sd65_0_cbAt s (h1 % Sd65_0_CM s + 1))
def Sd65_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_0_cutHitH s (hk 0 ws) ws
theorem Sd65_0_cutHitH_sound {u ys} (h : Sd65_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := by
  unfold Sd65_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_0_checkCutByIdx u ys (Sd65_0_cvAt k) = true := hk1
  unfold Sd65_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_16 _ hc
  · contradiction
theorem Sd65_0_cutHit_sound {u ys} (h : Sd65_0_cutHit u ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := Sd65_0_cutHitH_sound h
def Sd65_0_symsG : List (List (Nat × Nat)) := []
theorem Sd65_0_symsG_ok : Sd65_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_0 == dom_d65_0) && (applyMoves ms Sd65_0_goalM == Sd65_0_goalM)) = true := by decide +kernel
def Sd65_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd65_0_xsG : List Nat := [5787213827046133840, 6148914689804861440]
def Sd65_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_0_symsG cz (hk 0 cz)
def Sd65_0_oriC (zs : List Nat) : List Nat := capply dom_d65_0 Sd65_0_goalM (csel (ckeys Sd65_0_xsG Sd65_0_goalM zs) Sd65_0_netG) zs
def Sd65_0_ori (zs : List Nat) : List Nat := Sd65_0_oriP (Sd65_0_oriC zs)
theorem Sd65_0_ori_ok {u ys} (h : RunD dom_d65_0 Sd65_0_goalM u ys) : RunD dom_d65_0 Sd65_0_goalM u (Sd65_0_ori ys) :=
  pickMin_runD 0 (Sd65_0_oriC ys) (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h) Sd65_0_symsG (Sd65_0_oriC ys) (hk 0 (Sd65_0_oriC ys)) Sd65_0_symsG_ok (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h)
def Sd65_0_Z (s : Nat) := bar dom_d65_0 Sd65_0_goalM Sd65_0_pairsG Sd65_0_r1sG Sd65_0_r2sG Sd65_0_mpG Sd65_0_SD Sd65_0_SS Sd65_0_NN Sd65_0_htAt Sd65_0_idxH Sd65_0_ori 0 Sd65_0_pool6G Sd65_0_cutHitH s
theorem Sd65_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 0 i = true := by omega
theorem Sd65_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 1 i = true := by omega
theorem Sd65_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 2 i = true := by omega
theorem Sd65_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 3 i = true := by omega
theorem Sd65_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd65_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd65_0_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_0_Z 6) 1 0 = true)
theorem Sd65_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_0_NN s, Sd65_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z6 i (Nat.zero_le i) hi
def Sd65_0_RootG (s : Nat) : Bool :=
  scr dom_d65_0 Sd65_0_goalM s Sd65_0_pool6G Sd65_0_xsM || Sd65_0_cutHit s (Sd65_0_ori Sd65_0_xsM) || found Sd65_0_SS Sd65_0_NN Sd65_0_idx s (Sd65_0_ori Sd65_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_rootChecked : span Sd65_0_RootG 3 4 = true := by decide +kernel
theorem Sd65_0_proper_failG : ∀ zs ∈ Sd65_0_xsM.sublists, zs ≠ Sd65_0_xsM → unorientedCov Sd65_0_pairsG zs = false := by decide +kernel
theorem Sd65_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_0 Sd65_0_goalM s Sd65_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_0_rootChecked s hmin (by omega)
  unfold Sd65_0_RootG at hr
  rw [scr_no Sd65_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_0_cutHit_sound hcut (Sd65_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_0_SD_eq (by decide +kernel) Sd65_0_ori_ok Sd65_0_cutHitH_sound Sd65_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_0_ori_ok h))
theorem Sd65_0_noCircuit : Lower dom_d65_0 roots_d65_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd65_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_0_proper_failG Sd65_0_noRunFull
theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 7 := Sd65_0_noCircuit

def dom_d35_0 : Nat := (286331153 * 18446744073709551616 + 286331153)
set_option maxRecDepth 100000 in
def roots_d35_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_0 : Lower dom_d35_0 roots_d35_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((285217024 * 18446744073709551616 + 285217024), 20, 28)] (by decide +kernel) (by decide +kernel) low_d43_8

def dom_d27_8 : Nat := (18691697676544 * 18446744073709551616 + 18691697676544)
set_option maxRecDepth 100000 in
def roots_d27_8 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d27_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d27_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d27_8 : Lower dom_d27_8 roots_d27_8 goalT 4 :=
  lower_iso isoMv_d27_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_8

def dom_d19_0 : Nat := (18764712120593 * 18446744073709551616 + 18764712120593)
set_option maxRecDepth 100000 in
def roots_d19_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_0 : Lower dom_d19_0 roots_d19_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18691697676544 * 18446744073709551616 + 18691697676544), 36, 44)] (by decide +kernel) (by decide +kernel) low_d27_8

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848482372 * 18446744073709551616 + 75058848482372), 36, 38)] (by decide +kernel) (by decide +kernel) low_d19_0

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72058693566333184 * 18446744073709551616 + 72058693566333184), 48, 56)] (by decide +kernel) (by decide +kernel) low_d15_8

def dom_d69_4 : Nat := 5787213827046133840
set_option maxRecDepth 100000 in
def roots_d69_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d69_4 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d69_4 : Lower dom_d97_32 roots_d97_32 (applyMoves isoMv_d69_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d97_32
theorem low_d69_4 : Lower dom_d69_4 roots_d69_4 goalT 4 :=
  lower_iso isoMv_d69_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d69_4

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787213827046133840 * 18446744073709551616 + 0), 4, 68)] (by decide +kernel) (by decide +kernel) low_d69_4

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148914689804861440 * 18446744073709551616 + 0), 32, 96)] (by decide +kernel) (by decide +kernel) low_d97_32

def dom_d27_2 : Nat := (292057776196 * 18446744073709551616 + 292057776196)
set_option maxRecDepth 100000 in
def roots_d27_2 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_2 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d27_2 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d27_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d27_2 : Lower dom_d27_2 roots_d27_2 goalT 4 :=
  lower_iso isoMv_d27_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_2

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140298420781056 * 18446744073709551616 + 19140298420781056), 66, 82)] (by decide +kernel) (by decide +kernel) low_d27_2

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590478557252 * 18446744073709551616 + 19140590478557252), 36, 38)] (by decide +kernel) (by decide +kernel) low_d11_2

def dom_d25_0 : Nat := (365072220245 * 18446744073709551616 + 365072220245)
set_option maxRecDepth 100000 in
def roots_d25_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_0 : Lower dom_d25_0 roots_d25_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((292057776196 * 18446744073709551616 + 292057776196), 36, 38)] (by decide +kernel) (by decide +kernel) low_d27_2

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(4, 68), (6, 38), (6, 70), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 80), (18, 82), (20, 28), (20, 84), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 38), (34, 98), (36, 38), (36, 44), (36, 100), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 68), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [4, 6, 6, 12, 12, 12, 14, 14, 14, 16, 18, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 34, 36, 36, 36, 40, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 52, 52, 52, 64, 64, 64, 66, 66, 66, 72, 72, 72, 74, 74, 74]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [68, 38, 70, 28, 44, 76, 30, 46, 78, 80, 82, 28, 84, 30, 54, 86, 28, 56, 88, 30, 58, 90, 96, 38, 98, 38, 44, 100, 44, 56, 104, 46, 58, 106, 56, 112, 54, 58, 114, 54, 60, 116, 68, 80, 96, 70, 82, 98, 76, 88, 104, 78, 90, 106]
def Sd1_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 22
  | 7 => 50
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (5787213825782908165 * 18446744073709551616 + 5787213825782908165), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914691236517205 * 18446744073709551616 + 0), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6148914691152302160 * 18446744073709551616 + 6148820867591700480), 361789168718009685, (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6124988953054433280 * 18446744073709551616 + 6124988953054433280), (6148914691152302160 * 18446744073709551616 + 6148914691152302160), (1431655765 * 18446744073709551616 + 1431655765), (6124983455580180480 * 18446744073709551616 + 6124983455580180480), (93823560602965 * 18446744073709551616 + 93823560602965), (84215045 * 18446744073709551616 + 84215045), 361700865537824085, (361700864190383365 * 18446744073709551616 + 361700864190383365), (6124988953138298880 * 18446744073709551616 + 6124988953138298880), (6148914691236517205 * 18446744073709551616 + 5787213825698693120), 6148914691236517205, (6148914691236517205 * 18446744073709551616 + 6124988953054433280), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (6148909172203540560 * 18446744073709551616 + 6148909172203540560), (6148820867591700480 * 18446744073709551616 + 6148820867591700480), (6148914691236517205 * 18446744073709551616 + 6148820867675914240), (6148914691236517205 * 18446744073709551616 + 6148914689804861440), 1431655765, (361700864106168320 * 18446744073709551616 + 361700864106168320), (6148914691236517205 * 18446744073709551616 + 5787213827046133840), (6148914691236517205 * 18446744073709551616 + 6148820866244280320), (6148914691236495360 * 18446744073709551616 + 6148914691236495360), (1431633920 * 18446744073709551616 + 1431633920), (6148909172203520000 * 18446744073709551616 + 6148909172203520000), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), (6148820867675914240 * 18446744073709551616 + 5787125522518507520), (6148914691236517205 * 18446744073709551616 + 6148914691152302160), (6148909172119326800 * 18446744073709551616 + 6148909172119326800)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 5, 2, 3, 6, 4]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[7, 0, 8, 2, 3, 9, 4], [0, 5, 10, 3, 11, 4], [12, 0, 8, 13, 3, 9, 4], [14, 0, 5, 2, 11, 4], [15, 0, 5, 2, 3, 4], [16, 0, 8, 2, 3, 9, 4], [17, 0, 18, 3, 9, 4], [0, 8, 2, 3, 9, 6, 4], [12, 0, 8, 10, 3, 4], [0, 2, 3, 11, 4, 19], [12, 0, 8, 18, 3, 4], [20, 12, 17, 0, 2, 3], [0, 8, 3, 9, 4, 21], [14, 0, 5, 2, 3, 11, 4], [12, 0, 22, 2, 23, 9, 4], [12, 14, 17, 0, 2, 4], [12, 0, 22, 2, 23, 4], [20, 0, 8, 10, 3, 9], [0, 5, 2, 24, 3, 11, 4], [20, 12, 14, 0, 8, 2], [0, 5, 2, 3, 11, 4, 25], [20, 0, 5, 2, 3, 11]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[12, 14, 0, 8, 2, 9, 4], [14, 0, 8, 2, 3, 9, 11, 4], [0, 8, 2, 24, 3, 9, 11, 4], [15, 0, 8, 2, 3, 9, 4], [0, 22, 2, 23, 9, 4], [12, 0, 8, 2, 3, 11, 4], [0, 8, 18, 3, 9, 4], [0, 22, 8, 2, 3, 9, 4, 26], [27, 0, 8, 2, 3, 9, 4], [28, 17, 0, 2, 3, 9, 4], [12, 14, 0, 8, 2, 4], [0, 2, 3, 9, 11, 4, 29], [12, 0, 8, 2, 3, 4, 25], [0, 8, 2, 3, 9, 4, 30], [0, 8, 10, 3, 9, 4], [14, 0, 5, 8, 2, 9, 4], [12, 14, 0, 8, 2, 3, 9, 4], [12, 0, 8, 2, 3, 31, 4], [0, 5, 8, 2, 3, 9, 4, 25], [12, 0, 8, 2, 3, 9, 4, 29], [12, 0, 22, 8, 2, 3, 9, 4], [0, 5, 2, 3, 11, 4], [12, 14, 0, 8, 2, 3, 4], [20, 0, 8, 2, 3, 9, 11], [12, 0, 8, 2, 3, 23, 9, 4], [12, 0, 8, 2, 3, 4, 29], [12, 0, 22, 8, 2, 3, 4], [14, 0, 5, 8, 2, 3, 9, 4], [12, 0, 8, 2, 3, 9, 4, 25], [32, 12, 0, 8, 2, 3, 4], [20, 14, 0, 8, 2, 9], [0, 8, 2, 33, 9, 4], [12, 17, 0, 8, 2, 3, 9, 4], [12, 0, 8, 2, 3, 4, 26], [12, 0, 8, 2, 3, 23, 4], [20, 12, 0, 8, 2, 3, 9], [12, 17, 0, 2, 3, 9, 4], [0, 34, 8, 2, 3, 9, 4, 26], [0, 8, 2, 35, 3, 9, 4, 29], [0, 8, 2, 3, 9, 4, 36], [0, 8, 2, 3, 37, 9, 4], [20, 12, 0, 8, 2, 3], [20, 0, 22, 8, 2, 3, 9], [0, 8, 2, 3, 9, 4, 19], [12, 17, 0, 2, 3, 4], [14, 0, 8, 2, 9, 4, 29], [20, 0, 5, 8, 2, 3, 9], [14, 0, 8, 2, 9, 11, 4], [0, 8, 2, 3, 9, 11, 4, 25], [0, 8, 10, 3, 9, 11, 4]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 8, 2, 3, 23, 9, 4], [14, 0, 8, 2, 9, 4], [0, 8, 2, 3, 9, 4, 29], [0, 8, 2, 3, 9, 11, 4], [0, 8, 2, 3, 9, 4, 25], [0, 22, 8, 2, 3, 9, 4], [20, 0, 8, 2, 3, 9], [0, 5, 8, 2, 3, 9, 4], [12, 0, 8, 2, 3, 9, 4], [14, 0, 8, 2, 3, 9, 4], [12, 0, 8, 2, 3, 4]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 8, 2, 3, 9, 4]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd1_0_stT_L5
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | 8 => Sd1_0_stT_L8
  | 9 => Sd1_0_stT_L9
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 34
  | 7 => 76
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 10, 10, 10, 11, 14, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 20, 21, 22]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 5, 6, 6, 7, 7, 7, 8, 8, 10, 11, 12, 13, 14, 14, 17, 18, 19, 19, 20, 21, 21, 21, 21, 21, 21, 24, 24, 25, 25, 26, 28, 28, 30, 31, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 46, 46, 46, 47, 48, 48, 49]
  | 1 => [49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 6, 7, 8, 8, 9, 10]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | 9 => Sd1_0_btT_L9
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(928808715011, 0), (915365434114, 0), (1, 0), (7, 0), (1207691907840, 0), (1359483393, 0), (0, 0), (1207691907841, 0), (819461, 0), (541590017, 0), (12, 0), (1208245555968, 0), (1359745536, 0), (1091588611, 0), (11, 0), (1667257598720, 0), (541590016, 0), (810287616, 0), (1095778819, 0), (16644, 0), (3, 0), (1208245555969, 0), (1667257598721, 0), (1359532544, 0), (890262019, 0), (1684722959107, 0), (88654336, 0), (1343279616, 0), (272892418, 0), (6, 0), (93377025, 0), (625738240, 0), (4, 0), (41216, 0), (1085696, 0), (42000897, 0), (93065729, 0), (76321282, 0), (876904962, 0), (8, 0), (25223682, 0), (827081219, 0), (541590018, 0), (1376801283, 0), (42000896, 0), (76026370, 0), (877134338, 0), (340263426, 0), (1069315, 0), (1162396160, 0), (8430082, 0), (5, 0), (1085697, 0), (620814848, 0), (1052928, 0), (1376588291, 0), (2, 0), (311555, 0), (1162613248, 0), (58794497, 0), (8449, 0), (625000960, 0), (540932, 0), (625738241, 0)]
  | 1 => [(8448, 0), (1162609153, 0), (9, 0), (73987, 0), (524544, 0), (25207298, 0), (57603, 0), (852227, 0), (1162609152, 0), (1359745537, 0), (42017280, 0), (299266, 0), (528640, 0), (57601, 0), (528642, 0), (73984, 0), (57600, 0), (10, 0), (1162396161, 0), (8446465, 0), (8430080, 0), (803075, 0), (894452227, 0), (58794496, 0), (93377024, 0), (1359008256, 0), (1359532545, 0), (93065728, 0), (71598594, 0), (266498, 0), (88654337, 0), (1078727168, 0), (24835, 0), (93327872, 0), (524545, 0), (608436738, 0), (786688, 0), (1162613249, 0), (1078727169, 0), (42000898, 0), (790784, 0), (1065219, 0), (42017281, 0), (41217, 0), (327939, 0), (810287617, 0), (877138434, 0), (8462848, 0), (810029570, 0), (1376522752, 0), (1376539139, 0), (1052929, 0), (1376784896, 0), (8446464, 0), (876872194, 0), (528641, 0), (889201152, 0), (73985, 0), (524550, 0), (786689, 0), (41218, 0), (24834, 0), (577792, 0), (524546, 0)]
  | 2 => [(790785, 0), (262402, 0), (807170, 0), (1102080, 0), (790786, 0), (57602, 0), (295170, 0), (856323, 0), (823554, 0), (573696, 0), (807171, 0), (49408, 0), (53504, 0), (8450, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 235
  | 7 => 258
  | 8 => 14
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [209225083125760]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [9454615134215, 4079081357325, 3049884418059, 8648454111251, 9632282968086, 1147706802182, 4271685238798, 7861521285138, 633939689474, 6243091087367, 13858975514649, 4572383936527, 4603461632001, 8732292546580, 9157521309717, 10982166953999, 2374234079242, 2186915807240, 12268371509270, 2342409076745, 3145260793860, 6606057963536, 12664640765973, 4993922957316, 11875590930433, 13508471685123, 8569631932430, 863247597571, 9701968904215, 543279087617, 896281214980, 7210761715729, 8394631086093, 2182485770247, 3772385787916, 12787645480970, 1052249686021, 11505810210840]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [497017618486, 607610667050, 847263629344, 7282753562, 677276221460, 1184283557905, 174309244945, 899546480672, 916957429799, 341564325967, 228387913748, 688197599235, 894945001566, 232836694082, 389266473016, 773879955536, 814154645555, 539697938525, 703758270493, 948283768912, 495893479432, 62328209450, 130942894136, 550806487117, 629356888081, 1142435086387, 565913256001, 1054649548839, 1188911579148, 891655815180, 275770376195, 643069247535, 828411740196, 497511891032, 512958529559, 441424871463, 171894702119, 565374222370, 1143802495019, 10521935901, 366760362023, 497126342658, 1192781480011, 285875240983, 309039267914, 1113543278673, 209257758737, 936384135203, 1017778077738, 588890701909, 893406609440, 1046752526350, 565150285890, 303764078665, 755903234155, 111542075446, 117790998583, 777419030531, 1008285646949, 150845128707, 467780501538, 178524651582, 975316123676, 455050920020]
  | 1 => [596060602465, 1054815092775, 1056563069002, 752747085875, 22393454608, 307590791185, 397872988211, 613216223244, 830478549048, 948456980567, 88412651570, 310942498891, 416501661779, 725964554282, 234718363716, 552283734019, 695715889203, 1005639172168, 27157856275, 225607090205, 266389618720, 888331829279, 1044345847891, 791860019231, 329638871117, 980910800938, 983043997771, 1068223103092, 1180407955479, 333623590990, 441442238523, 1094468632693, 632014700573, 409755451439, 491565023319, 97705197619, 812079710251, 1106795036678, 326627229772, 14963048460, 622920794211, 758944301085, 77603668007, 517856755798, 1157929041984, 733034840093, 809172336748, 165762105361, 916926169104, 568173199456, 1167475605614, 272820207671, 464665837623, 524321947729, 130578251827, 654574682193, 877919076464, 1161744875600, 80822861870, 264593866822, 739103211537, 1195294392378, 231175356467, 442692010031]
  | 2 => [713310535697, 721149624359, 53702950953, 885968142364, 83938050095, 544006340614, 1023550881804, 14224785437, 492650758186, 820739768429, 351413403687, 1057862778883, 478540202046, 351365496863, 1139210387495, 356002693191, 1114859044873, 562338201642, 904011579459, 1073391796271, 1118766956577, 144378036238, 291448487968, 757964013616, 131319398457, 925957160972, 224580403247, 446475468812, 717529612394, 958638981171, 77651705900, 970828415015, 389606998097, 615802601539, 620884459558, 833290960944, 1044173291523, 1136648126571, 1189013946490, 528112025673, 11936137246, 366550450208, 7425949723, 323333652519, 549298372671, 934161809489, 975704031258, 1070372552746, 549361549406, 1133491978291, 333417414659, 562414354527, 1025521877043, 213549252672, 470411903013, 837311070240, 1160697741430, 567003906129, 1176466423929, 7040008198, 97677148166, 283773435921, 483698409492, 489758785587]
  | 3 => [875614109807, 233655369795, 220329803841, 10864033820, 577892712464, 1017461997670, 641270153248, 238664351762, 482828288036, 703651971177, 864514474015, 1000245231642, 421275369495, 810911465515, 19860750370, 40789671939, 271038283792, 871645118483, 1171114164255, 898296774728, 787937230854, 819405389910, 908667125833, 868180820024, 1160795258971, 262711672901, 590800683043, 1177208619018, 500026835033, 519608401943, 920969281649, 480371081267, 1142592700455, 1149503406100, 12332040223, 662702194789, 966313902108, 88780701737, 438737698842, 580680548393, 14112391200, 445995483142, 765028859936, 807249117204, 1165983350807, 9043378204, 25585385509, 839234420801, 94363058179, 669112664076, 946444173427, 760427380818, 517789581328, 823375560755, 256126615568, 1064563572775, 137049341955, 674500378652, 775678787600, 525122928654, 837327257606, 664306712643, 1084415410232, 100960305155]
  | 4 => [113807065108, 400753229871, 942274248818, 965940674603, 695873568800, 1117815570488, 783483666513, 949918105603, 529276534816, 602773258338, 649023389735, 1166978515064, 791775019011, 1028996268113, 596361609233, 273811374151, 1122033860713, 951120822295, 1003667521603, 1101118505077, 1161529327735, 108939706415, 1055131369484, 498214895703, 1171660668947, 889667649587, 1177102647327, 661287206944, 676211982365, 853538504770, 1017310740510, 1032757379162, 622542127154, 670847205409, 774275989543, 302268088392, 686206156851, 865618755616, 945901404199, 971648925699, 5484380166, 565611135002, 1079447322636, 687639035920, 844687212610, 108198756368, 499147276291, 238712455184, 621520289859, 300360925190, 441186582556, 769275592713, 1098886217746, 165128306718, 103691583517, 458082811989, 779260723220, 1043367591938, 18594791457, 1048982847511, 104544010243, 274475188263, 611107078154, 1133015072841]
  | 5 => [43857149992, 1111265378385, 334918975491, 387848273953, 601560055840, 679021182979, 108346736693, 122078363679, 156914090013, 662426878003, 691141083156, 691157401614, 768143720476, 327582679079, 1031923367987, 1084309504023, 275336986662, 406250848285, 203714920511, 658012504144, 1049913131082, 1168155344924, 459398643744, 495791046679, 198535282711, 281379536899, 683274862695, 702580195432, 1004672188439, 1128654831619, 510314610719, 84413382704, 1026780233770, 1027265986640, 1095394918456, 1114395836428, 42464641063, 162366226435, 363247501330, 281953239043, 23694934052, 450681962551, 881681891359, 965636980804, 59114192924, 226735947824, 1173758017559, 560418783312, 762085048403, 232309260304, 550004129795, 671878545510, 1157925830744, 741190402064, 159181439035, 505183797338, 581604147260, 946674728983, 36456497181, 506401259611, 8313110540, 86505160753, 1029768282120, 715822465105]
  | 6 => [187200176169, 486514360406, 98924822570, 100111482927, 447651840066, 964563566604, 70619758635, 547248013343, 627905200179, 673904590887, 29562634266, 286419910685, 75722260525, 359134593027, 755402014812, 975479701543, 683192942608, 968390279185, 1069586579495, 1122762227807, 42023190566, 1051592097825, 1087728189469, 175629729853, 1066951049267, 648268152932, 1154317746227, 1150271160348, 1155210805254, 536714084444, 711275511825, 1010582224977, 291443769376, 589833175086, 414843928658, 512661651488, 1045274230813, 344715558943, 426370269230, 565921316887, 711997915175, 1091410395215, 408335089742, 688868753453, 806104793127, 160411680828, 1104162783264, 60802531346, 709443190842, 20878983203, 399339683873, 1092810899505, 655220080691, 675762536460, 976433250346, 1166323155053, 200725823527, 71001767980, 1074960859231, 213022539838, 459601018952, 68528373763, 104916713524, 826561593361]
  | 7 => [1004536987687, 418647769100, 560353968199, 796841148485, 865727610929, 142903279674, 360658108496, 448123895853, 792003477574, 149993226257, 439157981263, 868742660206, 301745963041, 450707390476, 240544120871, 738344566889, 544897433616, 839564328999, 1045274886190, 1195802755111]
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [274846187553, 136583446567, 290072166429, 265153282087, 295338639439, 669693509671, 125674455091, 181098578052, 692618133584, 924968353919, 632000807005, 1063730806804, 154981105696, 469670559876, 713837314128, 760570642562, 817243422796, 1022838374475, 945813258274, 704717258852, 411749711948, 690384732292, 722192367648, 913564041316, 1080973525025, 80945348647, 540319547426, 620596494412, 740228071457, 800884195447, 600749244484, 749166329890, 916731199612, 929454030900, 340484817025, 1046911910026, 107250057340, 427653726211, 486163349629, 486873038978, 1087999639628, 292492673104, 1068152389730, 203871420548, 1033309585441, 95845744720, 276133445709, 893830758468, 1088092897331, 522161160259, 852443922464, 189248110626, 701399564422, 88274894975, 298537844871, 563248889936, 1043776143393, 317456121912, 610160607283, 1043388891168, 282871660550, 686951890976, 997463687201, 318784995384]
  | 1 => [885292204038, 442415120463, 671585206292, 723718897796, 948015267891, 231655145552, 845264912416, 1033732292687, 355086172264, 210566709299, 669977018495, 977987240016, 377009471581, 699058290765, 505579307138, 958549000319, 371797459019, 547786326036, 665581453405, 624170958952, 794151288962, 1011966345248, 88969510918, 463097495676, 524736659536, 886295625821, 1014865461378, 1016603738163, 15367733374, 318446960672, 477870227588, 121609060479, 688995106836, 849442373634, 861576888359, 140830703740, 169380020350, 692749860991, 399782314077, 528352149634, 609337671805, 361544876156, 627872104579, 794580287521, 902804930630, 271576334440, 274789171326, 300286672952, 389086576673, 542427381891, 597933359137, 645606277253, 778221060203, 830848893007, 1024248774726, 1068087312455, 264616214582, 530919260180, 1065336504353, 634201964623, 814489665657, 839085654084, 1075179683860, 86885269609]
  | 2 => [42203021439, 418628501558, 943246999676, 919629791325, 182487941220, 1048199626882, 1065429762099, 424283930656, 973937508432, 5334368276, 491940937804, 1082345193604, 238026162196, 802163785731, 1036664766569, 480259604547, 743697219722, 513596063776, 872267055124, 42229694467, 394879041660, 304976691254, 139415978004, 966019842172, 966748668031, 68692934760, 673781121117, 681223913572, 802350956674, 955967078439, 507870576772, 884906000522, 52333707392, 218946469955, 584736899196, 1013475835924, 354346336381, 938929488009, 217595117672, 298361421872, 480235356287, 187267809373, 614446399621, 642918318205, 315837644930, 339449151592, 149030371452, 375692787841, 390614941829, 863632490621, 360155250755, 339542409245, 753494655115, 18042257459, 460527108172, 288874627104, 589096943650, 974438596686, 60889694247, 377119178877, 907506942052, 614539395148, 734170972193, 177863000070]
  | 3 => [594692145220, 743109230626, 754187501672, 874448748610, 757605793896, 838372098127, 963034284136, 149763391618, 728840601704, 413387784325, 1001150283827, 139360796797, 1003255758881, 863776931908, 44134170704, 514198536198, 1058396045346, 89788645456, 290197667955, 507207614503, 741290344477, 6598688892, 603105722397, 115876036662, 161529069699, 310138175491, 896966656125, 227334946836, 438708011028, 753505337468, 64473792637, 584946876543, 996749017215, 137745137742, 264825471110, 703781470301, 263358054439, 832351305858, 880254976039, 650661134369, 933235261573, 179943571533, 511182307396, 716775751700, 1062945554464, 721034084422, 225598046288, 913782800438, 1026764636240, 343757553703, 401931894804, 498462359584, 1061642960975, 627127222304, 179030720636, 651117985917, 494682832976, 727985487947, 719447261262, 862242865222, 884586971260, 1008019243086, 847509585959, 575410208832]
  | 4 => [1000174583840, 164604674173, 912261578784, 749973864499, 1045905932368, 311672963172, 18705416268, 508268904480, 1067125112912, 147275251746, 171079303246, 200873279621, 562554863752, 966002409475, 44357386272, 142088208464, 262535118973, 437863972897, 504947474510, 742220103758, 779076108411, 882324406292, 123056291969, 305688412192, 447777734689, 486108561527, 308298907716, 431491186708, 614678396980, 1055925076046, 42284023841, 591876259873, 604754477156, 799016615965, 251130806305, 311786930252, 431418507371, 474132578383, 111651979332, 291939680354, 440356765730, 634618904615, 1063097860135, 677446221894, 537967394901, 628144865359, 718533951521, 579055124548, 136355512368, 274265866272, 572827238493, 718627209267, 283401125894, 287475040295, 1080936824871, 1040239689760, 515470983207, 681118335101, 993793474628, 1086135009328, 323743645716, 584942944336, 873465249824, 384667484163]
  | 5 => [416371048533, 717386940549, 179716554852, 1016218910798, 1052346089549, 168873295939, 818419335301, 666673283092, 7543783549, 209961025616, 605085564960, 771968860166, 878024458320, 969585393789, 296115765373, 156636938369, 529705599054, 608417022008, 516829937789, 377351110785, 917736259617, 844950470780, 924678160423, 455212728456, 1030193086544, 288460898307, 360345108560, 802964897932, 624699375696, 1044306133071, 30316626045, 833546158160, 1013833859149, 463445426283, 956977184872, 32310886479, 411838316592, 511408734334, 959053234305, 289123794977, 483385933875, 721286397958, 611955769395, 658477219966, 271128592390, 372046430288, 85822210102, 299590352929, 325392400463, 519654539303, 688726343812, 858900004915, 648224374804, 8257011836, 550164103293, 1031524581507, 1087030558753, 410685276289, 419382624312, 652575965187, 83439517752, 764299837571, 805075419175, 833547403331]
  | 6 => [951848992788, 970360225870, 981826076801, 2843672652, 203829477427, 838560055431, 1046219259982, 374231531590, 907725701174, 234752704597, 914736218118, 337038409865, 589959135356, 304315433085, 938024697980, 164836606081, 824479842336, 878531117180, 526357692450, 50466127904, 272417947699, 318593433620, 510399938592, 515440312390, 375961485397, 654565703810, 784378953828, 265462349856, 731859583009, 808659517565, 432515448899, 405493645436, 41591177340, 305615863908, 939771297933, 12648317004, 20528955412, 98687909939, 141218152482, 158619140166, 612731977852, 361143205992, 672523157533, 824215863350, 91061420065, 574700650596, 281733103692, 410302939170, 828546351232, 884637237341, 245073707041, 725988212775, 105594880068, 822883844152, 287816351783, 654224719976, 819954253856, 848486858755, 239743336552, 113713676294, 667686731805, 908790399101, 6867386435, 769311572097]
  | 7 => [25101271046, 359886487676, 215470768224, 146886492284, 222106026084, 640889454721, 496991404071, 57708314658, 323736109088, 633838305312, 743827177511, 17952800819, 1042570870852, 956646883395, 533231370317, 334315782269, 436089847940, 642933456947, 1032426553449, 194836955265, 578885845072, 621332463670, 779754012678, 886730784892, 215838752822, 417245954099, 543710314623, 424685535286, 604973236339, 650626269315, 847970631760, 86541271091, 614331514948, 851000950804, 863746785360, 892088680502, 1026575040544, 400217473148, 1020126756940, 964605050955, 1082931347524, 58770063380, 892181938205, 19222626404, 86312943680, 426127065224, 321494646835, 325806718996, 486218465300, 570933706785, 673476771920, 2863399035, 495376007248, 781834584144, 248891113577, 827489058896, 163247358008, 48502014020, 84493402132, 289978843236, 304897392776, 26253787215, 116642873451, 259069968417]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [844718014496, 125581131810]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [12464463347732, 15450000523284, 1348849172486, 4643766665222, 1639581155334, 16495356411910, 7803781578808, 7593616408582, 9862187188244, 10916061184002, 3104655671352, 14956389466118, 8422625050680, 13104373104696, 16207188656134, 3744868532230, 5115196473346, 8573733371960, 16606979686406, 3524326654008, 7481993068550, 9126597099576, 11217538318342, 12490071932984, 19713343553592, 1902697840646]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 5, 8, 11, 16, 17, 19, 19, 23, 26, 27, 29, 31, 33, 36, 36, 37, 38]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 3, 6, 8, 9, 10, 13, 17, 18, 19, 20, 20, 21, 21, 25, 25, 26, 29, 30, 30, 33, 35, 36, 39, 40, 43, 43, 44, 46, 49, 52, 53, 55, 59, 61, 62, 63, 67, 68, 74, 78, 78, 79, 82, 84, 87, 88, 93, 96, 97, 97, 99, 102, 103, 103, 106, 106, 109, 111, 113, 115, 116, 118]
  | 1 => [120, 120, 122, 126, 130, 130, 132, 135, 138, 140, 141, 143, 145, 146, 149, 152, 153, 153, 154, 158, 159, 159, 160, 167, 168, 170, 172, 173, 176, 178, 180, 181, 185, 187, 187, 187, 189, 192, 193, 194, 195, 198, 199, 204, 206, 207, 210, 211, 212, 215, 215, 217, 220, 220, 223, 226, 229, 232, 233, 237, 240, 243, 244, 245]
  | 2 => [245, 246, 248, 251, 251, 253, 255, 259, 260, 262, 264, 265, 266, 268, 270, 271, 273, 277, 279, 279, 281, 283, 288, 289, 291, 294, 294, 296, 299, 301, 303, 303, 304, 305, 309, 310, 311, 314, 316, 319, 320, 321, 322, 326, 333, 335, 336, 338, 338, 342, 342, 344, 350, 351, 356, 359, 360, 364, 364, 367, 368, 368, 369, 373]
  | 3 => [374, 378, 380, 383, 384, 386, 390, 394, 396, 396, 397, 399, 400, 404, 407, 409, 411, 413, 416, 418, 421, 421, 424, 424, 426, 429, 431, 433, 436, 440, 441, 443, 445, 449, 453, 454, 457, 458, 460, 462, 464, 466, 468, 468]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 10, 12, 18, 19, 20, 25, 30, 34, 36, 36, 41, 43, 44, 44, 45, 49, 49, 51, 53, 57, 57, 58, 60, 63, 63, 65, 69, 71, 72, 73, 76, 78, 80, 83, 86, 89, 90, 92, 95, 95, 96, 99, 102, 103, 105, 109, 109, 111, 113, 117, 118, 120, 122, 123, 127, 128, 131, 132, 135, 135]
  | 1 => [137, 140, 141, 143, 145, 147, 149, 150, 153, 155, 157, 158, 160, 164, 166, 169, 172, 174, 176, 178, 178, 179, 181, 183, 186, 186, 189, 191, 196, 199, 201, 203, 205, 206, 209, 209, 211, 213, 214, 215, 219, 222, 225, 228, 231, 233, 237, 238, 241, 245, 245, 246, 248, 250, 251, 252, 254, 255, 257, 259, 259, 261, 262, 265]
  | 2 => [270, 271, 278, 282, 286, 286, 290, 294, 299, 300, 301, 303, 304, 304, 304, 307, 308, 308, 309, 311, 312, 312, 314, 316, 319, 320, 320, 322, 325, 325, 327, 328, 334, 334, 335, 338, 338, 339, 341, 343, 345, 345, 348, 350, 353, 353, 355, 357, 357, 359, 362, 364, 364, 366, 367, 372, 373, 373, 377, 380, 383, 387, 391, 391]
  | 3 => [391, 393, 395, 396, 396, 397, 399, 402, 403, 408, 409, 411, 414, 415, 416, 419, 422, 425, 427, 428, 430, 431, 434, 434, 436, 438, 442, 443, 443, 446, 448, 450, 451, 454, 455, 459, 460, 461, 462, 463, 467, 471, 471, 472, 475, 478, 479, 482, 482, 485, 487, 488, 489, 490, 491, 494, 498, 499, 499, 502, 502, 504, 505, 509]
  | 4 => [513, 514, 514]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 7, 10, 11, 12, 14, 15, 19, 19, 22, 25, 26]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 4 => Sd1_0_cbT_L4
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | 7 => Sd1_0_cbT_L7
  | 8 => Sd1_0_cbT_L8
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 8 s ws hint
  | 1 => checkCutEntry dom_d3_2 roots_d3_2 8 s ws hint
  | 2 => checkCutEntry dom_d11_8 roots_d11_8 7 s ws hint
  | 3 => checkCutEntry dom_d65_0 roots_d65_0 7 s ws hint
  | 4 => checkCutEntry dom_d35_0 roots_d35_0 5 s ws hint
  | 5 => checkCutEntry dom_d17_0 roots_d17_0 6 s ws hint
  | 6 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 7 => checkCutEntry dom_d5_4 roots_d5_4 5 s ws hint
  | 8 => checkCutEntry dom_d81_16 roots_d81_16 5 s ws hint
  | 9 => checkCutEntry dom_d33_32 roots_d33_32 5 s ws hint
  | 10 => checkCutEntry dom_d9_0 roots_d9_0 6 s ws hint
  | 11 => checkCutEntry dom_d25_0 roots_d25_0 5 s ws hint
  | 12 => checkCutEntry dom_d69_4 roots_d69_4 4 s ws hint
  | _ => false
def Sd1_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_0_cpAt s) (fun k => Sd1_0_checkCutByIdx s ws (Sd1_0_cvAt k)) (h1 / Sd1_0_CM s) 12
    (Sd1_0_cbAt s (h1 % Sd1_0_CM s)) (Sd1_0_cbAt s (h1 % Sd1_0_CM s + 1))
def Sd1_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_0_cutHitH s (hk 0 ws) ws
theorem Sd1_0_cutHitH_sound {u ys} (h : Sd1_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := by
  unfold Sd1_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_0_checkCutByIdx u ys (Sd1_0_cvAt k) = true := hk1
  unfold Sd1_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_4 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := [(5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6148914689804861440 * 18446744073709551616 + 6148914689804861440)]
def Sd1_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_0_symsG cz (hk 0 cz)
def Sd1_0_oriC (zs : List Nat) : List Nat := capply dom_d1_0 Sd1_0_goalM (csel (ckeys Sd1_0_xsG Sd1_0_goalM zs) Sd1_0_netG) zs
def Sd1_0_ori (zs : List Nat) : List Nat := Sd1_0_oriP (Sd1_0_oriC zs)
theorem Sd1_0_ori_ok {u ys} (h : RunD dom_d1_0 Sd1_0_goalM u ys) : RunD dom_d1_0 Sd1_0_goalM u (Sd1_0_ori ys) :=
  pickMin_runD 0 (Sd1_0_oriC ys) (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h) Sd1_0_symsG (Sd1_0_oriC ys) (hk 0 (Sd1_0_oriC ys)) Sd1_0_symsG_ok (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h)
def Sd1_0_Z (s : Nat) := bar dom_d1_0 Sd1_0_goalM Sd1_0_pairsG Sd1_0_r1sG Sd1_0_r2sG Sd1_0_mpG Sd1_0_SD Sd1_0_SS Sd1_0_NN Sd1_0_htAt Sd1_0_idxH Sd1_0_ori 0 Sd1_0_pool6G Sd1_0_cutHitH s
theorem Sd1_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 0 i = true := by omega
theorem Sd1_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 1 i = true := by omega
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 2 i = true := by omega
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 3 i = true := by omega
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 5) 2 0 = true)
theorem Sd1_0_z6_0 : span (Sd1_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_0_z6_1 : span (Sd1_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_0_z6_2 : span (Sd1_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_0_z6_3 : span (Sd1_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_0_z6_4 : span (Sd1_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_0_z6_5 : span (Sd1_0_Z 6) 2 20 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 22 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_0_z6_4 i (by omega) (by omega) else span_ok Sd1_0_z6_5 i (by omega) (by omega))))
theorem Sd1_0_z7_0 : span (Sd1_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_0_z7_1 : span (Sd1_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_0_z7_2 : span (Sd1_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_0_z7_3 : span (Sd1_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_0_z7_4 : span (Sd1_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_0_z7_5 : span (Sd1_0_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_0_z7_6 : span (Sd1_0_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_0_z7_7 : span (Sd1_0_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_0_z7_8 : span (Sd1_0_Z 7) 4 32 = true := by decide +kernel
theorem Sd1_0_z7_9 : span (Sd1_0_Z 7) 4 36 = true := by decide +kernel
theorem Sd1_0_z7_10 : span (Sd1_0_Z 7) 4 40 = true := by decide +kernel
theorem Sd1_0_z7_11 : span (Sd1_0_Z 7) 4 44 = true := by decide +kernel
theorem Sd1_0_z7_12 : span (Sd1_0_Z 7) 2 48 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 50 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_0_z7_1 i (by omega) (by omega) else span_ok Sd1_0_z7_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_0_z7_4 i (by omega) (by omega) else span_ok Sd1_0_z7_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_0_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else span_ok Sd1_0_z7_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_0_z7_9 i (by omega) (by omega) else span_ok Sd1_0_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_0_z7_11 i (by omega) (by omega) else span_ok Sd1_0_z7_12 i (by omega) (by omega)))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 3 8 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 11 → Sd1_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_0_z8_1 i (by omega) (by omega) else span_ok Sd1_0_z8_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z9 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 9) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z9 i (Nat.zero_le i) hi
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 5 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd1_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_0_proper_failG Sd1_0_noRunFull
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 10 := Sd1_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 24, 25)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112040__k11_aux

theorem PEqualNP.Outside.V_meta_112040__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351158464589672218624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351158464589672218624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112040__k11_aux.upper, PEqualNP.Outside.V_meta_112040__k11_aux.lower⟩
