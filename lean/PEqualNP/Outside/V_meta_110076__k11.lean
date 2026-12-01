import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110076__k11_aux

def tabT : ℕ := 0xfffffffffff8cc00 * 2 ^ 64 + 0xfafa000000000000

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

def dom_d15_3 : Nat := (2251834173947912 * 18446744073709551616 + 2251834173947912)
set_option maxRecDepth 100000 in
def roots_d15_3 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_3_pairsG : List (Nat × Nat) := [(19, 51), (19, 83), (35, 51), (35, 99), (67, 83), (67, 99)]
set_option maxRecDepth 100000 in
def Sd15_3_r1sG : List Nat := [19, 19, 35, 35, 67, 67]
set_option maxRecDepth 100000 in
def Sd15_3_r2sG : List Nat := [51, 83, 51, 99, 83, 99]
def Sd15_3_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_3_pool6G : List Nat := []
def Sd15_3_xsM : List Nat := roots_d15_3.map (· &&& dom_d15_3)
def Sd15_3_goalM : Nat := goalT &&& dom_d15_3
def Sd15_3_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_3_dictT : Nat → List Nat
  | 0 => [(2251799814209536 * 18446744073709551616 + 2251799814209536), (2251834173423616 * 18446744073709551616 + 2251834173423616), (2251834173947912 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_3_wireAt (i : Nat) : Nat := (Sd15_3_dictT (i / 64)).getD (i % 64) 0
def Sd15_3_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_3_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_3_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_3_stT_L2
  | 3 => Sd15_3_stT_L3
  | _ => fun _ => []
def Sd15_3_SS (s j : Nat) : List Nat := ((Sd15_3_stT s (j / 64)).getD (j % 64) []).map Sd15_3_wireAt
def Sd15_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_3_SS s j).map (fun w => (w, projBit Sd15_3_r1sG w, projBit Sd15_3_r2sG w))
theorem Sd15_3_SD_eq (s j : Nat) :
    Sd15_3_SD s j = (Sd15_3_SS s j).map (fun w => (w, projBit Sd15_3_r1sG w, projBit Sd15_3_r2sG w)) := rfl
def Sd15_3_htAt (s i : Nat) : Nat := hk 0 (Sd15_3_SS s i)
def Sd15_3_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_3_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_3_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_3_btT : Nat → Nat → List Nat
  | 2 => Sd15_3_btT_L2
  | 3 => Sd15_3_btT_L3
  | _ => fun _ => []
def Sd15_3_btAt (s b : Nat) : Nat := (Sd15_3_btT s (b / 64)).getD (b % 64) 0
def Sd15_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_3_htAt s) (Sd15_3_NN s) h1 4 (Sd15_3_btAt s (h1 % Sd15_3_BM s))
def Sd15_3_idx (s : Nat) (zs : List Nat) : Nat := Sd15_3_idxH s (hk 0 zs)
def Sd15_3_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_3_CM : Nat → Nat
  | _ => 1
def Sd15_3_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_3_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_3_cbAt (s b : Nat) : Nat := (Sd15_3_cbT s (b / 64)).getD (b % 64) 0
def Sd15_3_cpAt (s i : Nat) : Nat := (Sd15_3_cpT s (i / 64)).getD (i % 64) 0
def Sd15_3_cvAt (k : Nat) : Nat :=
  let e := (Sd15_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_3_cpAt s) (fun k => Sd15_3_checkCutByIdx s ws (Sd15_3_cvAt k)) (h1 / Sd15_3_CM s) 12
    (Sd15_3_cbAt s (h1 % Sd15_3_CM s)) (Sd15_3_cbAt s (h1 % Sd15_3_CM s + 1))
def Sd15_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_3_cutHitH s (hk 0 ws) ws
theorem Sd15_3_cutHitH_sound {u ys} (h : Sd15_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_3 Sd15_3_goalM u ys := by
  unfold Sd15_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_3_checkCutByIdx u ys (Sd15_3_cvAt k) = true := hk1
  unfold Sd15_3_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_3_cutHit_sound {u ys} (h : Sd15_3_cutHit u ys = true) : ¬ RunD dom_d15_3 Sd15_3_goalM u ys := Sd15_3_cutHitH_sound h
def Sd15_3_symsG : List (List (Nat × Nat)) := []
theorem Sd15_3_symsG_ok : Sd15_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_3 == dom_d15_3) && (applyMoves ms Sd15_3_goalM == Sd15_3_goalM)) = true := by decide +kernel
def Sd15_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_3_xsG : List Nat := [(2251799814209536 * 18446744073709551616 + 2251799814209536), (2251834173423616 * 18446744073709551616 + 2251834173423616), (2251834173947912 * 18446744073709551616 + 0)]
def Sd15_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_3_symsG cz (hk 0 cz)
def Sd15_3_oriC (zs : List Nat) : List Nat := capply dom_d15_3 Sd15_3_goalM (csel (ckeys Sd15_3_xsG Sd15_3_goalM zs) Sd15_3_netG) zs
def Sd15_3_ori (zs : List Nat) : List Nat := Sd15_3_oriP (Sd15_3_oriC zs)
theorem Sd15_3_ori_ok {u ys} (h : RunD dom_d15_3 Sd15_3_goalM u ys) : RunD dom_d15_3 Sd15_3_goalM u (Sd15_3_ori ys) :=
  pickMin_runD 0 (Sd15_3_oriC ys) (capply_runD (csel (ckeys Sd15_3_xsG Sd15_3_goalM ys) Sd15_3_netG) ys h) Sd15_3_symsG (Sd15_3_oriC ys) (hk 0 (Sd15_3_oriC ys)) Sd15_3_symsG_ok (capply_runD (csel (ckeys Sd15_3_xsG Sd15_3_goalM ys) Sd15_3_netG) ys h)
def Sd15_3_Z (s : Nat) := bar dom_d15_3 Sd15_3_goalM Sd15_3_pairsG Sd15_3_r1sG Sd15_3_r2sG Sd15_3_mpG Sd15_3_SD Sd15_3_SS Sd15_3_NN Sd15_3_htAt Sd15_3_idxH Sd15_3_ori 0 Sd15_3_pool6G Sd15_3_cutHitH s
theorem Sd15_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_3_Z 0 i = true := by omega
theorem Sd15_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_3_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_3_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_3_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_3_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_3_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_3_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_3_Z 3) 1 0 = true)
theorem Sd15_3_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_3_NN s, Sd15_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_3_z3 i (Nat.zero_le i) hi
def Sd15_3_RootG (s : Nat) : Bool :=
  scr dom_d15_3 Sd15_3_goalM s Sd15_3_pool6G Sd15_3_xsM || Sd15_3_cutHit s (Sd15_3_ori Sd15_3_xsM) || found Sd15_3_SS Sd15_3_NN Sd15_3_idx s (Sd15_3_ori Sd15_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_3_rootChecked : span Sd15_3_RootG 2 2 = true := by decide +kernel
theorem Sd15_3_proper_failG : ∀ zs ∈ Sd15_3_xsM.sublists, zs ≠ Sd15_3_xsM → unorientedCov Sd15_3_pairsG zs = false := by decide +kernel
theorem Sd15_3_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_3 Sd15_3_goalM s Sd15_3_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_3_rootChecked s hmin (by omega)
  unfold Sd15_3_RootG at hr
  rw [scr_no Sd15_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_3_cutHit_sound hcut (Sd15_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_3_SD_eq (by decide +kernel) Sd15_3_ori_ok Sd15_3_cutHitH_sound Sd15_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_3_ori_ok h))
theorem Sd15_3_noCircuit : Lower dom_d15_3 roots_d15_3 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_3_proper_failG Sd15_3_noRunFull
theorem low_d15_3 : Lower dom_d15_3 roots_d15_3 goalT 4 := Sd15_3_noCircuit

def dom_d13_1 : Nat := (2814792717434890 * 18446744073709551616 + 2814792717434890)
set_option maxRecDepth 100000 in
def roots_d13_1 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_1 : Lower dom_d13_1 roots_d13_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2251834173947912 * 18446744073709551616 + 2251834173947912), 81, 83)] (by decide +kernel) (by decide +kernel) low_d15_3

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 67, 75)] (by decide +kernel) (by decide +kernel) low_d15_3

def dom_d15_9 : Nat := (144117387132666368 * 18446744073709551616 + 144117387132666368)
set_option maxRecDepth 100000 in
def roots_d15_9 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_9 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d15_9 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d15_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d15_9 : Lower dom_d15_9 roots_d15_9 goalT 4 :=
  lower_iso isoMv_d15_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_9

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144117387132666368 * 18446744073709551616 + 144117387132666368), 81, 89)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 73, 75)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d101_65 : Nat := (168430090 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d101_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d101_65 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), (14757395258967641292, 62), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d101_65 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d101_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d101_65 : Lower dom_d101_65 roots_d101_65 goalT 4 :=
  lower_iso isoMv_d101_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d101_65

def dom_d37_1 : Nat := (168430090 * 18446744073709551616 + 168430090)
set_option maxRecDepth 100000 in
def roots_d37_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_1 : Lower dom_d37_1 roots_d37_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((168430090 * 18446744073709551616 + 0), 11, 75)] (by decide +kernel) (by decide +kernel) low_d101_65

def dom_d69_65 : Nat := (723401728380766730 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_65 : Lower dom_d69_65 roots_d69_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728212336640 * 18446744073709551616 + 0), 65, 97)] (by decide +kernel) (by decide +kernel) low_d101_65

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_1_pairsG : List (Nat × Nat) := [(11, 75), (17, 49), (19, 51), (19, 83), (25, 57), (25, 89), (27, 59), (27, 91), (33, 49), (33, 97), (35, 51), (35, 99), (41, 57), (41, 105), (43, 59), (43, 107), (65, 97), (67, 75), (67, 83), (67, 99), (73, 75), (73, 89), (73, 105), (81, 83), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd5_1_r1sG : List Nat := [11, 17, 19, 19, 25, 25, 27, 27, 33, 33, 35, 35, 41, 41, 43, 43, 65, 67, 67, 67, 73, 73, 73, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd5_1_r2sG : List Nat := [75, 49, 51, 83, 57, 89, 59, 91, 49, 97, 51, 99, 57, 105, 59, 107, 97, 75, 83, 99, 75, 89, 105, 83, 89, 113]
def Sd5_1_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd5_1_pool6G : List Nat := []
def Sd5_1_xsM : List Nat := roots_d5_1.map (· &&& dom_d5_1)
def Sd5_1_goalM : Nat := goalT &&& dom_d5_1
def Sd5_1_NN : Nat → Nat
  | 5 => 15
  | 6 => 10
  | 7 => 1
  | _ => 0
def Sd5_1_dictT : Nat → List Nat
  | 0 => [723401728380766730, (11038065953290 * 18446744073709551616 + 11038065953290), (578721382704613384 * 18446744073709551616 + 578721382704613384), (720586935663331840 * 18446744073709551616 + 720586935663331840), (723401728212336640 * 18446744073709551616 + 723401728212336640), (144680345676153346 * 18446744073709551616 + 144680345676153346), (723401728380766730 * 18446744073709551616 + 0), (11038065953290 * 18446744073709551616 + 723401728380766730), (723390690314813440 * 18446744073709551616 + 723390690314813440), (578721382704613384 * 18446744073709551616 + 0), (723401728347080712 * 18446744073709551616 + 723401728347080712), (723401728212339210 * 18446744073709551616 + 723401728212339210), (168430090 * 18446744073709551616 + 168430090), (2570 * 18446744073709551616 + 2570), (11038065953290 * 18446744073709551616 + 0), (723390690314813440 * 18446744073709551616 + 0), (723401728380764160 * 18446744073709551616 + 723401728380764160)]
  | _ => []
def Sd5_1_wireAt (i : Nat) : Nat := (Sd5_1_dictT (i / 64)).getD (i % 64) 0
def Sd5_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [1, 5, 3, 4, 6], [7, 2, 3, 8, 4, 6], [1, 9, 3, 8, 4, 6], [1, 3, 4, 10, 6], [2, 3, 8, 4, 11, 6], [0, 5, 3, 8, 4], [12, 1, 2, 3, 6], [13, 2, 3, 8, 4, 6], [1, 2, 3, 8, 4, 6], [1, 9, 3, 4, 6], [12, 5, 3, 8, 6], [14, 2, 3, 8, 4, 6], [1, 2, 3, 4, 6], [1, 3, 8, 4, 10, 6]]
  | _ => []
def Sd5_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[2, 3, 15, 8, 4, 6], [9, 3, 8, 4, 6], [5, 3, 8, 4, 6], [3, 8, 4, 10, 6], [12, 2, 3, 8, 6], [1, 2, 3, 8, 4, 6], [2, 3, 8, 4, 6], [0, 2, 3, 8, 4], [1, 2, 3, 4, 6], [2, 3, 8, 4, 16, 6]]
  | _ => []
def Sd5_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[2, 3, 8, 4, 6]]
  | _ => []
def Sd5_1_stT : Nat → Nat → List (List Nat)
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
  | 5 => 23
  | 6 => 16
  | 7 => 2
  | _ => 1
def Sd5_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 4, 6, 6, 8, 9, 9, 9, 10, 12, 12, 13, 13, 13, 13, 13, 14, 15, 15]
  | _ => []
def Sd5_1_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 3, 4, 4, 5, 5, 7, 7, 9, 9, 9, 9]
  | _ => []
def Sd5_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT : Nat → Nat → List Nat
  | 5 => Sd5_1_btT_L5
  | 6 => Sd5_1_btT_L6
  | 7 => Sd5_1_btT_L7
  | _ => fun _ => []
def Sd5_1_btAt (s b : Nat) : Nat := (Sd5_1_btT s (b / 64)).getD (b % 64) 0
def Sd5_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_1_htAt s) (Sd5_1_NN s) h1 4 (Sd5_1_btAt s (h1 % Sd5_1_BM s))
def Sd5_1_idx (s : Nat) (zs : List Nat) : Nat := Sd5_1_idxH s (hk 0 zs)
def Sd5_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(528640, 0), (786688, 0), (0, 0), (1, 0), (528642, 0), (4, 0), (2, 0), (5, 0), (528643, 0), (790789, 0), (786692, 0), (819460, 0), (786691, 0), (786690, 0), (7, 0), (6, 0), (3, 0), (823557, 0)]
  | _ => []
def Sd5_1_CM : Nat → Nat
  | 4 => 2
  | 5 => 54
  | 6 => 8
  | _ => 1
def Sd5_1_cpT_L4 : Nat → List Nat
  | 0 => [56380586721281, 21799108739072, 112466921783298]
  | _ => []
def Sd5_1_cpT_L5 : Nat → List Nat
  | 0 => [1604805394440, 4028934848528, 452339433477, 2057297788942, 5057685094414, 1015332732933, 1186341453826, 1313368113157, 2885600870412, 721204936708, 2920516485136, 3061614706703, 5204033404931, 2356888666125, 638348361733, 1577691840523, 2863927656451, 342322118664, 2701159301135, 2869765144581, 3167800524805, 5024436912133, 1919143837710, 3664481026062, 3586052718595, 808797274114, 1623117594636, 4150560620554, 4448596000782, 1300800012295, 4062724423685, 149052129287, 3258801324033, 4962872524802, 478550425606, 3528774909954, 2663229685768, 96410468357, 3155232423945, 3924962770949, 4723521617927, 2787682418695, 3944025161740, 505036865538, 818726633482, 847705800711, 3784898248705, 4436027899911, 1768366931974, 3996415492101, 248561795072, 4096969474064, 1950842880005, 3556797251590, 3700389249026, 1005379780615, 323330048005, 1529357271041, 2226323783687, 2702138212366, 3231638355975, 4539912814606, 3020824051729, 1480684339206]
  | 1 => [842916888583, 3003812544515, 3982933688327, 2448625238019, 3301973295107, 418038611977, 807374356483, 2177762459653, 4080756195342, 2895998287877, 5099349737486, 1698834087943, 2088169832454, 3458557935626, 3683464839172, 27609006084, 3896056086534, 1663292735501, 1645781843975, 3606628925442, 421503172611, 2687970836482, 4750430699525, 130215575558, 3322185056272, 2043354087429, 3710562271236, 3155374964751, 1514124083205, 4626427674626, 14455144451, 4181086175238, 1658297057285, 4533358821379, 2555161739271, 2794919559183, 3081680781328, 3776105742343, 4165441486850, 2529478770691, 4430603288583, 1945453854722]
  | _ => []
def Sd5_1_cpT_L6 : Nat → List Nat
  | 0 => [97572618246, 5459381714960, 33499389689872, 13131813945346, 25488714170375, 2182478036997, 6853495947269, 8780400164871, 20275734904838, 24977627611152, 30600172404742, 24344745541634, 650770776071, 19547988688901, 31228387131395]
  | _ => []
def Sd5_1_cpT : Nat → Nat → List Nat
  | 4 => Sd5_1_cpT_L4
  | 5 => Sd5_1_cpT_L5
  | 6 => Sd5_1_cpT_L6
  | _ => fun _ => []
def Sd5_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd5_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 4, 5, 9, 11, 13, 14, 15, 17, 22, 24, 25, 29, 31, 33, 33, 34, 36, 37, 41, 41, 43, 48, 50, 52, 55, 56, 59, 62, 63, 64, 67, 69, 73, 73, 75, 79, 80, 81, 82, 84, 87, 89, 91, 92, 94, 96, 98, 100, 103, 105, 106]
  | _ => []
def Sd5_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 5, 6, 6, 11, 12, 15]
  | _ => []
def Sd5_1_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d13_1 roots_d13_1 5 s ws hint
  | 1 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 2 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 3 => checkCutEntry dom_d13_9 roots_d13_9 5 s ws hint
  | 4 => checkCutEntry dom_d37_1 roots_d37_1 5 s ws hint
  | 5 => checkCutEntry dom_d69_65 roots_d69_65 5 s ws hint
  | 6 => checkCutEntry dom_d15_9 roots_d15_9 4 s ws hint
  | 7 => checkCutEntry dom_d101_65 roots_d101_65 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d101_65 _ hc
  · contradiction
theorem Sd5_1_cutHit_sound {u ys} (h : Sd5_1_cutHit u ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := Sd5_1_cutHitH_sound h
def Sd5_1_symsG : List (List (Nat × Nat)) := []
theorem Sd5_1_symsG_ok : Sd5_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_1 == dom_d5_1) && (applyMoves ms Sd5_1_goalM == Sd5_1_goalM)) = true := by decide +kernel
def Sd5_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd5_1_xsG : List Nat := [(578721382704613384 * 18446744073709551616 + 578721382704613384), (720586935663331840 * 18446744073709551616 + 720586935663331840)]
def Sd5_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_1_symsG cz (hk 0 cz)
def Sd5_1_oriC (zs : List Nat) : List Nat := capply dom_d5_1 Sd5_1_goalM (csel (ckeys Sd5_1_xsG Sd5_1_goalM zs) Sd5_1_netG) zs
def Sd5_1_ori (zs : List Nat) : List Nat := Sd5_1_oriP (Sd5_1_oriC zs)
theorem Sd5_1_ori_ok {u ys} (h : RunD dom_d5_1 Sd5_1_goalM u ys) : RunD dom_d5_1 Sd5_1_goalM u (Sd5_1_ori ys) :=
  pickMin_runD 0 (Sd5_1_oriC ys) (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h) Sd5_1_symsG (Sd5_1_oriC ys) (hk 0 (Sd5_1_oriC ys)) Sd5_1_symsG_ok (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h)
def Sd5_1_Z (s : Nat) := bar dom_d5_1 Sd5_1_goalM Sd5_1_pairsG Sd5_1_r1sG Sd5_1_r2sG Sd5_1_mpG Sd5_1_SD Sd5_1_SS Sd5_1_NN Sd5_1_htAt Sd5_1_idxH Sd5_1_ori 0 Sd5_1_pool6G Sd5_1_cutHitH s
theorem Sd5_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 0 i = true := by omega
theorem Sd5_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 1 i = true := by omega
theorem Sd5_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 2 i = true := by omega
theorem Sd5_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 3 i = true := by omega
theorem Sd5_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 4 i = true := by omega
theorem Sd5_1_z5_0 : span (Sd5_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_1_z5_1 : span (Sd5_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_1_z5_2 : span (Sd5_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd5_1_z5_3 : span (Sd5_1_Z 5) 3 12 = true := by decide +kernel
theorem Sd5_1_z5 : ∀ i, 0 ≤ i → i < 15 → Sd5_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd5_1_z5_0 i (by omega) (by omega) else span_ok Sd5_1_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd5_1_z5_2 i (by omega) (by omega) else span_ok Sd5_1_z5_3 i (by omega) (by omega)))
theorem Sd5_1_z6_0 : span (Sd5_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_1_z6_1 : span (Sd5_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd5_1_z6_2 : span (Sd5_1_Z 6) 2 8 = true := by decide +kernel
theorem Sd5_1_z6 : ∀ i, 0 ≤ i → i < 10 → Sd5_1_Z 6 i = true := fun i _ hi =>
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

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 11574427654092267680), 81, 85)] (by decide +kernel) (by decide +kernel) low_d5_1

def dom_d15_4 : Nat := (4503668347895824 * 18446744073709551616 + 4503668347895824)
set_option maxRecDepth 100000 in
def roots_d15_4 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_4_pairsG : List (Nat × Nat) := [(20, 52), (20, 84), (36, 52), (36, 100), (68, 84), (68, 100)]
set_option maxRecDepth 100000 in
def Sd15_4_r1sG : List Nat := [20, 20, 36, 36, 68, 68]
set_option maxRecDepth 100000 in
def Sd15_4_r2sG : List Nat := [52, 84, 52, 100, 84, 100]
def Sd15_4_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_4_pool6G : List Nat := []
def Sd15_4_xsM : List Nat := roots_d15_4.map (· &&& dom_d15_4)
def Sd15_4_goalM : Nat := goalT &&& dom_d15_4
def Sd15_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_4_dictT : Nat → List Nat
  | 0 => [(4503599628419072 * 18446744073709551616 + 4503599628419072), (4503668346847232 * 18446744073709551616 + 4503668346847232), (4503668347895824 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_4_wireAt (i : Nat) : Nat := (Sd15_4_dictT (i / 64)).getD (i % 64) 0
def Sd15_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_4_stT_L2
  | 3 => Sd15_4_stT_L3
  | _ => fun _ => []
def Sd15_4_SS (s j : Nat) : List Nat := ((Sd15_4_stT s (j / 64)).getD (j % 64) []).map Sd15_4_wireAt
def Sd15_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_4_SS s j).map (fun w => (w, projBit Sd15_4_r1sG w, projBit Sd15_4_r2sG w))
theorem Sd15_4_SD_eq (s j : Nat) :
    Sd15_4_SD s j = (Sd15_4_SS s j).map (fun w => (w, projBit Sd15_4_r1sG w, projBit Sd15_4_r2sG w)) := rfl
def Sd15_4_htAt (s i : Nat) : Nat := hk 0 (Sd15_4_SS s i)
def Sd15_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_4_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_4_btT : Nat → Nat → List Nat
  | 2 => Sd15_4_btT_L2
  | 3 => Sd15_4_btT_L3
  | _ => fun _ => []
def Sd15_4_btAt (s b : Nat) : Nat := (Sd15_4_btT s (b / 64)).getD (b % 64) 0
def Sd15_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_4_htAt s) (Sd15_4_NN s) h1 4 (Sd15_4_btAt s (h1 % Sd15_4_BM s))
def Sd15_4_idx (s : Nat) (zs : List Nat) : Nat := Sd15_4_idxH s (hk 0 zs)
def Sd15_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_4_CM : Nat → Nat
  | _ => 1
def Sd15_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_4_cbAt (s b : Nat) : Nat := (Sd15_4_cbT s (b / 64)).getD (b % 64) 0
def Sd15_4_cpAt (s i : Nat) : Nat := (Sd15_4_cpT s (i / 64)).getD (i % 64) 0
def Sd15_4_cvAt (k : Nat) : Nat :=
  let e := (Sd15_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_4_cpAt s) (fun k => Sd15_4_checkCutByIdx s ws (Sd15_4_cvAt k)) (h1 / Sd15_4_CM s) 12
    (Sd15_4_cbAt s (h1 % Sd15_4_CM s)) (Sd15_4_cbAt s (h1 % Sd15_4_CM s + 1))
def Sd15_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_4_cutHitH s (hk 0 ws) ws
theorem Sd15_4_cutHitH_sound {u ys} (h : Sd15_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_4 Sd15_4_goalM u ys := by
  unfold Sd15_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_4_checkCutByIdx u ys (Sd15_4_cvAt k) = true := hk1
  unfold Sd15_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_4_cutHit_sound {u ys} (h : Sd15_4_cutHit u ys = true) : ¬ RunD dom_d15_4 Sd15_4_goalM u ys := Sd15_4_cutHitH_sound h
def Sd15_4_symsG : List (List (Nat × Nat)) := []
theorem Sd15_4_symsG_ok : Sd15_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_4 == dom_d15_4) && (applyMoves ms Sd15_4_goalM == Sd15_4_goalM)) = true := by decide +kernel
def Sd15_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_4_xsG : List Nat := [(4503599628419072 * 18446744073709551616 + 4503599628419072), (4503668346847232 * 18446744073709551616 + 4503668346847232), (4503668347895824 * 18446744073709551616 + 0)]
def Sd15_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_4_symsG cz (hk 0 cz)
def Sd15_4_oriC (zs : List Nat) : List Nat := capply dom_d15_4 Sd15_4_goalM (csel (ckeys Sd15_4_xsG Sd15_4_goalM zs) Sd15_4_netG) zs
def Sd15_4_ori (zs : List Nat) : List Nat := Sd15_4_oriP (Sd15_4_oriC zs)
theorem Sd15_4_ori_ok {u ys} (h : RunD dom_d15_4 Sd15_4_goalM u ys) : RunD dom_d15_4 Sd15_4_goalM u (Sd15_4_ori ys) :=
  pickMin_runD 0 (Sd15_4_oriC ys) (capply_runD (csel (ckeys Sd15_4_xsG Sd15_4_goalM ys) Sd15_4_netG) ys h) Sd15_4_symsG (Sd15_4_oriC ys) (hk 0 (Sd15_4_oriC ys)) Sd15_4_symsG_ok (capply_runD (csel (ckeys Sd15_4_xsG Sd15_4_goalM ys) Sd15_4_netG) ys h)
def Sd15_4_Z (s : Nat) := bar dom_d15_4 Sd15_4_goalM Sd15_4_pairsG Sd15_4_r1sG Sd15_4_r2sG Sd15_4_mpG Sd15_4_SD Sd15_4_SS Sd15_4_NN Sd15_4_htAt Sd15_4_idxH Sd15_4_ori 0 Sd15_4_pool6G Sd15_4_cutHitH s
theorem Sd15_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_4_Z 0 i = true := by omega
theorem Sd15_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_4_Z 3) 1 0 = true)
theorem Sd15_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_4_NN s, Sd15_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_4_z3 i (Nat.zero_le i) hi
def Sd15_4_RootG (s : Nat) : Bool :=
  scr dom_d15_4 Sd15_4_goalM s Sd15_4_pool6G Sd15_4_xsM || Sd15_4_cutHit s (Sd15_4_ori Sd15_4_xsM) || found Sd15_4_SS Sd15_4_NN Sd15_4_idx s (Sd15_4_ori Sd15_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_4_rootChecked : span Sd15_4_RootG 2 2 = true := by decide +kernel
theorem Sd15_4_proper_failG : ∀ zs ∈ Sd15_4_xsM.sublists, zs ≠ Sd15_4_xsM → unorientedCov Sd15_4_pairsG zs = false := by decide +kernel
theorem Sd15_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_4 Sd15_4_goalM s Sd15_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_4_rootChecked s hmin (by omega)
  unfold Sd15_4_RootG at hr
  rw [scr_no Sd15_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_4_cutHit_sound hcut (Sd15_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_4_SD_eq (by decide +kernel) Sd15_4_ori_ok Sd15_4_cutHitH_sound Sd15_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_4_ori_ok h))
theorem Sd15_4_noCircuit : Lower dom_d15_4 roots_d15_4 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_4_proper_failG Sd15_4_noRunFull
theorem low_d15_4 : Lower dom_d15_4 roots_d15_4 goalT 4 := Sd15_4_noCircuit

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4503668347895824 * 18446744073709551616 + 4503668347895824), 48, 52)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d27_16 : Nat := (4785074605195264 * 18446744073709551616 + 4785074605195264)
set_option maxRecDepth 100000 in
def roots_d27_16 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_16 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d27_16 : Lower dom_d15_4 roots_d15_4 (applyMoves isoMv_d27_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_4
theorem low_d27_16 : Lower dom_d27_16 roots_d27_16 goalT 4 :=
  lower_iso isoMv_d27_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_16

def dom_d19_16 : Nat := (1229764173535182848 * 18446744073709551616 + 1229764173535182848)
set_option maxRecDepth 100000 in
def roots_d19_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_16 : Lower dom_d19_16 roots_d19_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224979098929987584 * 18446744073709551616 + 1224979098929987584), 80, 88)] (by decide +kernel) (by decide +kernel) low_d27_16

def dom_d15_12 : Nat := (1152939097061330944 * 18446744073709551616 + 1152939097061330944)
set_option maxRecDepth 100000 in
def roots_d15_12 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_12 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d15_12 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d15_12 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d15_12 : Lower dom_d15_12 roots_d15_12 goalT 4 :=
  lower_iso isoMv_d15_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_12

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152939097061330944 * 18446744073709551616 + 1152939097061330944), 56, 60)] (by decide +kernel) (by decide +kernel) low_d15_12

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_0_pairsG : List (Nat × Nat) := [(20, 52), (20, 84), (24, 88), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 104), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
set_option maxRecDepth 100000 in
def Sd3_0_r1sG : List Nat := [20, 20, 24, 28, 28, 32, 36, 36, 40, 44, 44, 48, 48, 56, 56, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
set_option maxRecDepth 100000 in
def Sd3_0_r2sG : List Nat := [52, 84, 88, 60, 92, 96, 52, 100, 104, 60, 108, 52, 112, 60, 120, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def Sd3_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_0_pool6G : List Nat := []
def Sd3_0_xsM : List Nat := roots_d3_0.map (· &&& dom_d3_0)
def Sd3_0_goalM : Nat := goalT &&& dom_d3_0
def Sd3_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd3_0_dictT : Nat → List Nat
  | 0 => [(1157442765409226768 * 18446744073709551616 + 1157442765409226768), (1224997790627664128 * 18446744073709551616 + 1224997790627664128), (1229764173535182848 * 18446744073709551616 + 1229764173248856064), (1229782937960972288 * 18446744073709551616 + 0), (1229782937960972288 * 18446744073709551616 + 1229782937960972288), (1229782938247303441 * 18446744073709551616 + 0), (1157442765409226768 * 18446744073709551616 + 1157442765139738624), (1229764173535182848 * 18446744073709551616 + 1229764173535182848), (1229782938247303441 * 18446744073709551616 + 1229782937960972288), (286331153 * 18446744073709551616 + 286331153), 1229782938247303441]
  | _ => []
def Sd3_0_wireAt (i : Nat) : Nat := (Sd3_0_dictT (i / 64)).getD (i % 64) 0
def Sd3_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd3_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [6, 1, 7, 4, 5], [0, 1, 7, 3, 8]]
  | _ => []
def Sd3_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 7, 5], [0, 1, 7, 3, 4, 5], [0, 1, 7, 4, 5, 8], [10, 0, 1, 7, 4, 5], [9, 0, 1, 7, 4, 5], [10, 0, 1, 7, 4]]
  | _ => []
def Sd3_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 4, 5]]
  | _ => []
def Sd3_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd3_0_stT_L3
  | 4 => Sd3_0_stT_L4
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
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd3_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_0_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2]
  | _ => []
def Sd3_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 2, 4, 5, 5]
  | _ => []
def Sd3_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_0_btT : Nat → Nat → List Nat
  | 3 => Sd3_0_btT_L3
  | 4 => Sd3_0_btT_L4
  | 5 => Sd3_0_btT_L5
  | 6 => Sd3_0_btT_L6
  | _ => fun _ => []
def Sd3_0_btAt (s b : Nat) : Nat := (Sd3_0_btT s (b / 64)).getD (b % 64) 0
def Sd3_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_0_htAt s) (Sd3_0_NN s) h1 4 (Sd3_0_btAt s (h1 % Sd3_0_BM s))
def Sd3_0_idx (s : Nat) (zs : List Nat) : Nat := Sd3_0_idxH s (hk 0 zs)
def Sd3_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (3, 0), (1, 0)]
  | _ => []
def Sd3_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd3_0_cpT_L4 : Nat → List Nat
  | 0 => [3770383466497, 60908664586242, 742146637824, 49451584782338, 60357617057795, 62734254735361, 4656696655873]
  | _ => []
def Sd3_0_cpT_L5 : Nat → List Nat
  | 0 => [3439948660736, 17283862429696, 12875953143811, 13349217894400, 4141313556481, 7234530967553, 12272467574787, 3148553781249, 10970458226688, 11344739500035, 8526668300291, 942595833857, 1643208114177, 2111132794881, 11843569909763, 6243012640771, 15230498570240, 8215987814403, 10333683908608, 13593971982337, 14915250225153, 15374058520578, 9507994796033, 13042345902083, 10680334090241, 3421465149441, 8386708439043, 8470573809665, 8937584132096, 14416622649345]
  | _ => []
def Sd3_0_cpT : Nat → Nat → List Nat
  | 4 => Sd3_0_cpT_L4
  | 5 => Sd3_0_cpT_L5
  | _ => fun _ => []
def Sd3_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 6, 7]
  | _ => []
def Sd3_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 5, 7, 10, 10, 11, 15, 16, 17, 22, 24, 25, 25, 30]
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
  | 0 => checkCutEntry dom_d11_0 roots_d11_0 5 s ws hint
  | 1 => checkCutEntry dom_d15_4 roots_d15_4 4 s ws hint
  | 2 => checkCutEntry dom_d19_16 roots_d19_16 5 s ws hint
  | 3 => checkCutEntry dom_d11_8 roots_d11_8 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · contradiction
theorem Sd3_0_cutHit_sound {u ys} (h : Sd3_0_cutHit u ys = true) : ¬ RunD dom_d3_0 Sd3_0_goalM u ys := Sd3_0_cutHitH_sound h
def Sd3_0_symsG : List (List (Nat × Nat)) := []
theorem Sd3_0_symsG_ok : Sd3_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_0 == dom_d3_0) && (applyMoves ms Sd3_0_goalM == Sd3_0_goalM)) = true := by decide +kernel
def Sd3_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_0_xsG : List Nat := []
def Sd3_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_0_symsG cz (hk 0 cz)
def Sd3_0_oriC (zs : List Nat) : List Nat := capply dom_d3_0 Sd3_0_goalM (csel (ckeys Sd3_0_xsG Sd3_0_goalM zs) Sd3_0_netG) zs
def Sd3_0_ori (zs : List Nat) : List Nat := Sd3_0_oriP (Sd3_0_oriC zs)
theorem Sd3_0_ori_ok {u ys} (h : RunD dom_d3_0 Sd3_0_goalM u ys) : RunD dom_d3_0 Sd3_0_goalM u (Sd3_0_ori ys) :=
  pickMin_runD 0 (Sd3_0_oriC ys) (capply_runD (csel (ckeys Sd3_0_xsG Sd3_0_goalM ys) Sd3_0_netG) ys h) Sd3_0_symsG (Sd3_0_oriC ys) (hk 0 (Sd3_0_oriC ys)) Sd3_0_symsG_ok (capply_runD (csel (ckeys Sd3_0_xsG Sd3_0_goalM ys) Sd3_0_netG) ys h)
def Sd3_0_Z (s : Nat) := bar dom_d3_0 Sd3_0_goalM Sd3_0_pairsG Sd3_0_r1sG Sd3_0_r2sG Sd3_0_mpG Sd3_0_SD Sd3_0_SS Sd3_0_NN Sd3_0_htAt Sd3_0_idxH Sd3_0_ori 0 Sd3_0_pool6G Sd3_0_cutHitH s
theorem Sd3_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 0 i = true := by omega
theorem Sd3_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 1 i = true := by omega
theorem Sd3_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd3_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd3_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd3_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_0_Z 4) 3 0 = true)
theorem Sd3_0_z5_0 : span (Sd3_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_0_z5_1 : span (Sd3_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd3_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd3_0_Z 5 i = true := fun i _ hi =>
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

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 48, 49)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728380766730 * 18446744073709551616 + 723401728380766730), 48, 49)] (by decide +kernel) (by decide +kernel) low_d5_1

def dom_d10_0 : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
set_option maxRecDepth 100000 in
def roots_d10_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d10_0 : List (Nat × Nat) := [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d10_0 : Lower dom_d3_0 roots_d3_0 (applyMoves isoMv_d10_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d3_0
theorem low_d10_0 : Lower dom_d10_0 roots_d10_0 goalT 7 :=
  lower_iso isoMv_d10_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d10_0

def dom_d26_16 : Nat := (14355223815585792 * 18446744073709551616 + 14355223815585792)
set_option maxRecDepth 100000 in
def roots_d26_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_16 : Lower dom_d26_16 roots_d26_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570149210390528 * 18446744073709551616 + 9570149210390528), 48, 49)] (by decide +kernel) (by decide +kernel) low_d27_16

def dom_d30_18 : Nat := (3377699721314304 * 18446744073709551616 + 3377699721314304)
set_option maxRecDepth 100000 in
def roots_d30_18 : List Nat := [xs256.getD 0 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d30_18 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d30_18 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d30_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d30_18 : Lower dom_d30_18 roots_d30_18 goalT 4 :=
  lower_iso isoMv_d30_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d30_18

def dom_d28_16 : Nat := (4222124651642880 * 18446744073709551616 + 4222124651642880)
set_option maxRecDepth 100000 in
def roots_d28_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d28_16 : Lower dom_d28_16 roots_d28_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3377699721314304 * 18446744073709551616 + 3377699721314304), 81, 83)] (by decide +kernel) (by decide +kernel) low_d30_18

def dom_d27_18 : Nat := (19140298420781056 * 18446744073709551616 + 19140298420781056)
set_option maxRecDepth 100000 in
def roots_d27_18 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_18 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d27_18 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d27_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d27_18 : Lower dom_d27_18 roots_d27_18 goalT 4 :=
  lower_iso isoMv_d27_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_18

def dom_d26_18 : Nat := (57420895262343168 * 18446744073709551616 + 57420895262343168)
set_option maxRecDepth 100000 in
def roots_d26_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_18 : Lower dom_d26_18 roots_d26_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38280596841562112 * 18446744073709551616 + 38280596841562112), 50, 51)] (by decide +kernel) (by decide +kernel) low_d27_18

def dom_d24_16 : Nat := (71776119077928960 * 18446744073709551616 + 71776119077928960)
set_option maxRecDepth 100000 in
def roots_d24_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd24_16_pairsG : List (Nat × Nat) := [(17, 49), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (48, 49), (48, 52), (48, 112), (50, 51), (50, 54), (50, 114), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (82, 83), (82, 86), (82, 114)]
set_option maxRecDepth 100000 in
def Sd24_16_r1sG : List Nat := [17, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 48, 48, 48, 50, 50, 50, 80, 80, 81, 81, 81, 82, 82, 82]
set_option maxRecDepth 100000 in
def Sd24_16_r2sG : List Nat := [49, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 49, 52, 112, 51, 54, 114, 84, 112, 83, 85, 113, 83, 86, 114]
def Sd24_16_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd24_16_pool6G : List Nat := []
def Sd24_16_xsM : List Nat := roots_d24_16.map (· &&& dom_d24_16)
def Sd24_16_goalM : Nat := goalT &&& dom_d24_16
def Sd24_16_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd24_16_dictT : Nat → List Nat
  | 0 => [(47850746051952640 * 18446744073709551616 + 47850746051952640), (57420895262343168 * 18446744073709551616 + 57420895262343168), (71776119076945920 * 18446744073709551616 + 67553994426286080), (71776119077928960 * 18446744073709551616 + 71776119061217280), (67553994426286080 * 18446744073709551616 + 67553994426286080), (71776119061217280 * 18446744073709551616 + 0), (71776119061217280 * 18446744073709551616 + 71776119061217280), (71776119072358400 * 18446744073709551616 + 47850746051952640), (71776119077928960 * 18446744073709551616 + 0), (16711680 * 18446744073709551616 + 16711680), 71776119077928960]
  | _ => []
def Sd24_16_wireAt (i : Nat) : Nat := (Sd24_16_dictT (i / 64)).getD (i % 64) 0
def Sd24_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd24_16_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 5, 3], [1, 4, 6, 7, 8], [0, 1, 6, 2, 8]]
  | _ => []
def Sd24_16_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 4, 6, 8], [0, 1, 4, 5, 6, 8], [10, 0, 1, 4, 6, 8], [0, 1, 4, 6, 8, 3], [9, 0, 1, 4, 8], [10, 0, 1, 4, 6]]
  | _ => []
def Sd24_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 6, 8]]
  | _ => []
def Sd24_16_stT : Nat → Nat → List (List Nat)
  | 3 => Sd24_16_stT_L3
  | 4 => Sd24_16_stT_L4
  | 5 => Sd24_16_stT_L5
  | 6 => Sd24_16_stT_L6
  | _ => fun _ => []
def Sd24_16_SS (s j : Nat) : List Nat := ((Sd24_16_stT s (j / 64)).getD (j % 64) []).map Sd24_16_wireAt
def Sd24_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd24_16_SS s j).map (fun w => (w, projBit Sd24_16_r1sG w, projBit Sd24_16_r2sG w))
theorem Sd24_16_SD_eq (s j : Nat) :
    Sd24_16_SD s j = (Sd24_16_SS s j).map (fun w => (w, projBit Sd24_16_r1sG w, projBit Sd24_16_r2sG w)) := rfl
def Sd24_16_htAt (s i : Nat) : Nat := hk 0 (Sd24_16_SS s i)
def Sd24_16_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd24_16_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd24_16_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3]
  | _ => []
def Sd24_16_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 3, 3, 4, 4, 4]
  | _ => []
def Sd24_16_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd24_16_btT : Nat → Nat → List Nat
  | 3 => Sd24_16_btT_L3
  | 4 => Sd24_16_btT_L4
  | 5 => Sd24_16_btT_L5
  | 6 => Sd24_16_btT_L6
  | _ => fun _ => []
def Sd24_16_btAt (s b : Nat) : Nat := (Sd24_16_btT s (b / 64)).getD (b % 64) 0
def Sd24_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd24_16_htAt s) (Sd24_16_NN s) h1 4 (Sd24_16_btAt s (h1 % Sd24_16_BM s))
def Sd24_16_idx (s : Nat) (zs : List Nat) : Nat := Sd24_16_idxH s (hk 0 zs)
def Sd24_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd24_16_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd24_16_cpT_L4 : Nat → List Nat
  | 0 => [24428176932865, 39405154467840, 22348198772736, 47042595717121, 24814346829826, 40571804844035, 41671328989185]
  | _ => []
def Sd24_16_cpT_L5 : Nat → List Nat
  | 0 => [8156248014849, 10034107121665, 12085690630146, 15591549370369, 4884730085378, 13334572695554, 13617795301377, 15303876476931, 8805785796610, 10771520552963, 11849925132290, 16488804450305, 9437383360513, 13094360186880, 6887704100867, 5486717763587, 7568169828353, 662044409859, 8488122122242, 219758329859, 4339601637379, 6107044184065, 10610983829506, 14310413959169, 14375495532545, 17010774507521, 8168839446529, 8849305174017, 10633716629506, 5606947422211]
  | _ => []
def Sd24_16_cpT : Nat → Nat → List Nat
  | 4 => Sd24_16_cpT_L4
  | 5 => Sd24_16_cpT_L5
  | _ => fun _ => []
def Sd24_16_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7]
  | _ => []
def Sd24_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 4, 7, 8, 9, 12, 13, 14, 15, 17, 19, 21, 26, 27, 29, 30]
  | _ => []
def Sd24_16_cbT : Nat → Nat → List Nat
  | 4 => Sd24_16_cbT_L4
  | 5 => Sd24_16_cbT_L5
  | _ => fun _ => []
def Sd24_16_cbAt (s b : Nat) : Nat := (Sd24_16_cbT s (b / 64)).getD (b % 64) 0
def Sd24_16_cpAt (s i : Nat) : Nat := (Sd24_16_cpT s (i / 64)).getD (i % 64) 0
def Sd24_16_cvAt (k : Nat) : Nat :=
  let e := (Sd24_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd24_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d26_16 roots_d26_16 5 s ws hint
  | 1 => checkCutEntry dom_d27_16 roots_d27_16 4 s ws hint
  | 2 => checkCutEntry dom_d28_16 roots_d28_16 5 s ws hint
  | 3 => checkCutEntry dom_d26_18 roots_d26_18 5 s ws hint
  | _ => false
def Sd24_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd24_16_cpAt s) (fun k => Sd24_16_checkCutByIdx s ws (Sd24_16_cvAt k)) (h1 / Sd24_16_CM s) 12
    (Sd24_16_cbAt s (h1 % Sd24_16_CM s)) (Sd24_16_cbAt s (h1 % Sd24_16_CM s + 1))
def Sd24_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd24_16_cutHitH s (hk 0 ws) ws
theorem Sd24_16_cutHitH_sound {u ys} (h : Sd24_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d24_16 Sd24_16_goalM u ys := by
  unfold Sd24_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd24_16_checkCutByIdx u ys (Sd24_16_cvAt k) = true := hk1
  unfold Sd24_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_18 _ hc
  · contradiction
theorem Sd24_16_cutHit_sound {u ys} (h : Sd24_16_cutHit u ys = true) : ¬ RunD dom_d24_16 Sd24_16_goalM u ys := Sd24_16_cutHitH_sound h
def Sd24_16_symsG : List (List (Nat × Nat)) := []
theorem Sd24_16_symsG_ok : Sd24_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d24_16 == dom_d24_16) && (applyMoves ms Sd24_16_goalM == Sd24_16_goalM)) = true := by decide +kernel
def Sd24_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd24_16_xsG : List Nat := []
def Sd24_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd24_16_symsG cz (hk 0 cz)
def Sd24_16_oriC (zs : List Nat) : List Nat := capply dom_d24_16 Sd24_16_goalM (csel (ckeys Sd24_16_xsG Sd24_16_goalM zs) Sd24_16_netG) zs
def Sd24_16_ori (zs : List Nat) : List Nat := Sd24_16_oriP (Sd24_16_oriC zs)
theorem Sd24_16_ori_ok {u ys} (h : RunD dom_d24_16 Sd24_16_goalM u ys) : RunD dom_d24_16 Sd24_16_goalM u (Sd24_16_ori ys) :=
  pickMin_runD 0 (Sd24_16_oriC ys) (capply_runD (csel (ckeys Sd24_16_xsG Sd24_16_goalM ys) Sd24_16_netG) ys h) Sd24_16_symsG (Sd24_16_oriC ys) (hk 0 (Sd24_16_oriC ys)) Sd24_16_symsG_ok (capply_runD (csel (ckeys Sd24_16_xsG Sd24_16_goalM ys) Sd24_16_netG) ys h)
def Sd24_16_Z (s : Nat) := bar dom_d24_16 Sd24_16_goalM Sd24_16_pairsG Sd24_16_r1sG Sd24_16_r2sG Sd24_16_mpG Sd24_16_SD Sd24_16_SS Sd24_16_NN Sd24_16_htAt Sd24_16_idxH Sd24_16_ori 0 Sd24_16_pool6G Sd24_16_cutHitH s
theorem Sd24_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd24_16_Z 0 i = true := by omega
theorem Sd24_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd24_16_Z 1 i = true := by omega
theorem Sd24_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd24_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd24_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd24_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd24_16_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd24_16_z4 : ∀ i, 0 ≤ i → i < 3 → Sd24_16_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd24_16_Z 4) 3 0 = true)
theorem Sd24_16_z5_0 : span (Sd24_16_Z 5) 4 0 = true := by decide +kernel
theorem Sd24_16_z5_1 : span (Sd24_16_Z 5) 2 4 = true := by decide +kernel
theorem Sd24_16_z5 : ∀ i, 0 ≤ i → i < 6 → Sd24_16_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd24_16_z5_0 i (by omega) (by omega) else span_ok Sd24_16_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd24_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd24_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd24_16_Z 6) 1 0 = true)
theorem Sd24_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd24_16_NN s, Sd24_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd24_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd24_16_z6 i (Nat.zero_le i) hi
def Sd24_16_RootG (s : Nat) : Bool :=
  scr dom_d24_16 Sd24_16_goalM s Sd24_16_pool6G Sd24_16_xsM || Sd24_16_cutHit s (Sd24_16_ori Sd24_16_xsM) || found Sd24_16_SS Sd24_16_NN Sd24_16_idx s (Sd24_16_ori Sd24_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd24_16_rootChecked : span Sd24_16_RootG 3 4 = true := by decide +kernel
theorem Sd24_16_proper_failG : ∀ zs ∈ Sd24_16_xsM.sublists, zs ≠ Sd24_16_xsM → unorientedCov Sd24_16_pairsG zs = false := by decide +kernel
theorem Sd24_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d24_16 Sd24_16_goalM s Sd24_16_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd24_16_rootChecked s hmin (by omega)
  unfold Sd24_16_RootG at hr
  rw [scr_no Sd24_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd24_16_cutHit_sound hcut (Sd24_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd24_16_SD_eq (by decide +kernel) Sd24_16_ori_ok Sd24_16_cutHitH_sound Sd24_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd24_16_ori_ok h))
theorem Sd24_16_noCircuit : Lower dom_d24_16 roots_d24_16 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd24_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd24_16_proper_failG Sd24_16_noRunFull
theorem low_d24_16 : Lower dom_d24_16 roots_d24_16 goalT 7 := Sd24_16_noCircuit

def dom_d16_16 : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
set_option maxRecDepth 100000 in
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374686483949813760 * 18446744073709551616 + 18374686483949813760), 80, 88)] (by decide +kernel) (by decide +kernel) low_d24_16

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 72, 74)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d15_6 : Nat := (18014673391583296 * 18446744073709551616 + 18014673391583296)
set_option maxRecDepth 100000 in
def roots_d15_6 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_6 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d15_6 : Lower dom_d15_3 roots_d15_3 (applyMoves isoMv_d15_6 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_3
theorem low_d15_6 : Lower dom_d15_6 roots_d15_6 goalT 4 :=
  lower_iso isoMv_d15_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_6

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 70, 78)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 50, 54)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 50, 51)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d97_65 : Nat := (2863311530 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_65 : Lower dom_d97_65 roots_d97_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2694881440 * 18446744073709551616 + 0), 81, 85)] (by decide +kernel) (by decide +kernel) low_d101_65

def dom_d96_64 : Nat := (4294967295 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d96_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d96_64 : Lower dom_d96_64 roots_d96_64 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2863311530 * 18446744073709551616 + 0), 82, 83)] (by decide +kernel) (by decide +kernel) low_d97_65

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899916395719950336 * 18446744073709551616 + 4899916395719950336), 82, 90)] (by decide +kernel) (by decide +kernel) low_d27_18

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 50, 51)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 72, 74)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977906276641280 * 18446744073709551616 + 12249977906276641280), 56, 57)] (by decide +kernel) (by decide +kernel) low_d9_8

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 76, 78), ((5764695485306654720 * 18446744073709551616 + 5764695485306654720), 70, 78)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d10_8 : Nat := (3674993371882992384 * 18446744073709551616 + 3674993371882992384)
set_option maxRecDepth 100000 in
def roots_d10_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_8 : Lower dom_d10_8 roots_d10_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 2449995581255328256), 56, 57)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 50, 54)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d10_2 : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
set_option maxRecDepth 100000 in
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 38281180957114504), 50, 51)] (by decide +kernel) (by decide +kernel) low_d11_2

def dom_d95_82 : Nat := (1125899907104768 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_82 : List Nat := [xs256.getD 5 0]

theorem low_d95_82 : Lower dom_d95_82 roots_d95_82 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d87_82 : Nat := (289356276125925376 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d87_82 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d87_82 : Lower dom_d87_82 roots_d87_82 goalT 1 := lower_base (by decide +kernel)

def dom_d83_82 : Nat := (4919056694140731392 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d83_82 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d83_82 : Lower dom_d83_82 roots_d83_82 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 0), 82, 86)] (by decide +kernel) (by decide +kernel) low_d87_82

def dom_d82_82 : Nat := (14757170082422194176 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d82_82 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d82_82 : Lower dom_d82_82 roots_d82_82 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 0), 82, 83)] (by decide +kernel) (by decide +kernel) low_d83_82

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 76, 78)] (by decide +kernel) (by decide +kernel) low_d15_12

def dom_d95_72 : Nat := (1099511628032 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_72 : List Nat := [xs256.getD 5 0]

theorem low_d95_72 : Lower dom_d95_72 roots_d95_72 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d93_72 : Nat := (5497558140160 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d93_72 : List Nat := [xs256.getD 1 0, xs256.getD 5 0]

theorem low_d93_72 : Lower dom_d93_72 roots_d93_72 goalT 1 := lower_base (by decide +kernel)

def dom_d79_72 : Nat := (72058693566333184 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d79_72 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d79_72 : Lower dom_d79_72 roots_d79_72 goalT 1 := lower_base (by decide +kernel)

def dom_d77_72 : Nat := (360293467831665920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d77_72 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d77_72 : Lower dom_d77_72 roots_d77_72 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774265332736 * 18446744073709551616 + 0), 72, 74)] (by decide +kernel) (by decide +kernel) low_d79_72

def dom_d36_0 : Nat := (252645135 * 18446744073709551616 + 252645135)
set_option maxRecDepth 100000 in
def roots_d36_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_0 : Lower dom_d36_0 roots_d36_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((168430090 * 18446744073709551616 + 168430090), 82, 83)] (by decide +kernel) (by decide +kernel) low_d37_1

def dom_d63_40 : Nat := (1099511627776 * 18446744073709551616 + 1099511627776)
set_option maxRecDepth 100000 in
def roots_d63_40 : List Nat := [xs256.getD 6 0]

theorem low_d63_40 : Lower dom_d63_40 roots_d63_40 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_8 : Nat := (1099511628032 * 18446744073709551616 + 1099511628032)
set_option maxRecDepth 100000 in
def roots_d31_8 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_8 : Lower dom_d31_8 roots_d31_8 goalT 1 := lower_base (by decide +kernel)

def dom_d63_34 : Nat := (17179869184 * 18446744073709551616 + 17179869184)
set_option maxRecDepth 100000 in
def roots_d63_34 : List Nat := [xs256.getD 6 0]

theorem low_d63_34 : Lower dom_d63_34 roots_d63_34 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_2 : Nat := (17179869188 * 18446744073709551616 + 17179869188)
set_option maxRecDepth 100000 in
def roots_d31_2 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_2 : Lower dom_d31_2 roots_d31_2 goalT 1 := lower_base (by decide +kernel)

def dom_d63_24 : Nat := (16777216 * 18446744073709551616 + 16777216)
set_option maxRecDepth 100000 in
def roots_d63_24 : List Nat := [xs256.getD 6 0]

theorem low_d63_24 : Lower dom_d63_24 roots_d63_24 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d47_8 : Nat := (16777472 * 18446744073709551616 + 16777472)
set_option maxRecDepth 100000 in
def roots_d47_8 : List Nat := [xs256.getD 4 0, xs256.getD 6 0]

theorem low_d47_8 : Lower dom_d47_8 roots_d47_8 goalT 1 := lower_base (by decide +kernel)

def dom_d39_0 : Nat := (16843009 * 18446744073709551616 + 16843009)
set_option maxRecDepth 100000 in
def roots_d39_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d39_0 : Lower dom_d39_0 roots_d39_0 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((16777472 * 18446744073709551616 + 16777472), 80, 88)] (by decide +kernel) (by decide +kernel) low_d47_8

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (14, 78), (15, 79), (17, 49), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (33, 49), (35, 51), (36, 52), (37, 53), (38, 54), (39, 55), (41, 57), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 49), (48, 52), (50, 51), (50, 54), (56, 57), (56, 60), (58, 59), (58, 62), (64, 96), (66, 74), (67, 75), (67, 83), (70, 78), (71, 79), (72, 74), (73, 75), (76, 78), (77, 79), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (82, 83), (82, 86), (82, 90)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [10, 11, 14, 15, 17, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 48, 50, 50, 56, 56, 58, 58, 64, 66, 67, 67, 70, 71, 72, 73, 76, 77, 80, 80, 81, 81, 81, 82, 82, 82]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [74, 75, 78, 79, 49, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 60, 61, 62, 63, 49, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 49, 52, 51, 54, 57, 60, 59, 62, 96, 74, 75, 83, 78, 79, 74, 75, 78, 79, 84, 88, 83, 85, 89, 83, 86, 90]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [39789369649520, 34214907307616, 30001326994264, 44165991522408, 49775675009337, 33278033869140, 12345018179945, 52030431325291, 88314414849394, 83649474292821, 80480393979994, 12280256821835, 34412220737611, 42082784261730, 49779868644196, 83687964306784, 61775293461592, 55217077769840, 41923868581986, 84967861337709, 73994877561419, 79466783205739, 88314482342768, 90375158188906, 89375255451740, 73766855467351, 80557788124001, 72856827285090, 49681068745275, 48508641239357, 40880340809313, 84861313897572, 44264322913354, 15685981976404, 46262373602612, 79492550062180]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 39
  | 6 => 150
  | 7 => 278
  | 8 => 133
  | 9 => 21
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(18084767257836650496 * 18446744073709551616 + 18084767257836650496), (18446744072850558156 * 18446744073709551616 + 18446744072850558156), (18446744073709092608 * 18446744073709551616 + 18446744069414584320), (18445335603608878848 * 18446744073709551616 + 18445335603608878848), (18446744073709551615 * 18446744073709551616 + 18084767253659648000), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18084767257836650496 * 18446744073709551616 + 18084767253659648000), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744073709551615 * 18446744073709551616 + 0), (18085043209485482232 * 18446744073709551616 + 18085043209485482232), (18446462603027742720 * 18446744073709551616 + 18446462598732840960), (18446744072850558156 * 18446744073709551616 + 0), (18446744073692839680 * 18446744073709551616 + 18446744073692839680), (18084767253659648000 * 18446744073709551616 + 18084767253659648000), (361976815872901119 * 18446744073709551616 + 361976815872901119), 4294967295, (18445335603608878848 * 18446744073709551616 + 0), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (12297829382472990720 * 18446744073709551616 + 12297829379609722880), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744073692839680 * 18446744073709551616 + 0), (18446744073709486080 * 18446744073709551616 + 18446744069414584320), (3689348814741910323 * 18446744073709551616 + 3689348814741910323), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (18446744073708568560 * 18446744073709551616 + 17361641481138401520), 18446744073709551615, (14757395258967641292 * 18446744073709551616 + 18446744073709551615), (17940089119807373312 * 18446744073709551616 + 18084767257870336000), (18085043209485482232 * 18446744073709551616 + 18085043205308416000), (16711935 * 18446744073709551616 + 18446744073709551615), (16711935 * 18446744073709551616 + 4294967295), (281470681808895 * 18446744073709551616 + 281474976710655), (18446744073692839680 * 18446744073709551616 + 18446744069414584320), (71777214294589695 * 18446744073709551616 + 71777214294589695), (18446744072850558156 * 18446744073709551616 + 18446744069414584320), (4294967295 * 18446744073709551616 + 4294967295), (12297641735351828480 * 18446744073709551616 + 12297641732488560640), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (858993459 * 18446744073709551616 + 18446744073709551615), (18446462602168762368 * 18446744073709551616 + 18446462598732840960), (18446744073709538508 * 18446744073709551616 + 18446744069414584320), (12297829381900372104 * 18446744073709551616 + 12297829381900372104), (858993459 * 18446744073709551616 + 4294967295), (18446462603011031040 * 18446744073709551616 + 18446462603011031040), (281470681808895 * 18446744073709551616 + 281470681808895), (14757395258967641292 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 18446744073709551615), (14757395258967641292 * 18446744073709551616 + 14757395255531667456), (858993459 * 18446744073709551616 + 858993459), (18446744072277852160 * 18446744073709551616 + 12297641735351828480), (18374966859414961920 * 18446744073709551616 + 18374966855136706560), (71777214294589695 * 18446744073709551616 + 0), (16711935 * 18446744073709551616 + 16711935), (18446462603027742720 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446462598732840960), (17361658038237331455 * 18446744073709551616 + 17361658038489972735), (18446687779569847500 * 18446744073709551616 + 18446687779569847500), (18374966859414961920 * 18446744073709551616 + 0), (18446744073703980800 * 18446744073709551616 + 12297641735351828480), (18446462602168762368 * 18446744073709551616 + 18446462602168762368), (18446744069431296255 * 18446744073709551616 + 18446744069414584320), (71777214294589695 * 18446744073709551616 + 71777214277877760)]
  | 1 => [(16711935 * 18446744073709551616 + 0), (18446744070273577779 * 18446744073709551616 + 18446744069414584320), (3689348814741910323 * 18446744073709551616 + 0), (18446744073692839680 * 18446744073709551616 + 18374966859414961920), (18446462603026759680 * 18446744073709551616 + 17361376567555522560), (18446462603027755827 * 18446744073709551616 + 18446462603027808255), (3689348814741910323 * 18446744073709551616 + 3689348813882916864), (18446687779569847500 * 18446744073709551616 + 0), (65535 * 18446744073709551616 + 4294967295), (18446744073709551360 * 18446744073709551616 + 18446462603027742720), (17940362863843014904 * 18446744073709551616 + 18085043209519168250), (281471540789247 * 18446744073709551616 + 281474976710655), (12297829382473034410 * 18446744073709551616 + 12297829379609722880), (18446744073456906480 * 18446744073709551616 + 17361641481138401520), (858993459 * 18446744073709551616 + 0), (18446687779569847500 * 18446744073709551616 + 14757395258967641292), (18446687779573189836 * 18446744073709551616 + 18446687778714209484), (4294967295 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 18446744073709551615), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (9838263505978427528 * 18446744073709551616 + 12297829382473034410), (18446744069414584320 * 18446744073709551616 + 18446744073709551615), (18446744069414649855 * 18446744073709551616 + 281470681808895), (4294901760 * 18446744073709551616 + 4294901760), (18446462603011031040 * 18446744073709551616 + 0), (18446744073706209228 * 18446744073709551616 + 14757395258967641292), (18446742978492890880 * 18446744073709551616 + 18446742978476179200), (281470698520575 * 18446744073709551616 + 281470698520575), (18446744069414584320 * 18446744073709551616 + 0), (18446744072850558156 * 18446744073709551616 + 14757395258967641292), (18446462602168762368 * 18446744073709551616 + 0), (18446744073706209228 * 18446744073709551616 + 18374966859414961920), (18446744069414649855 * 18446744073709551616 + 18446744073709551615), (14757170082422194176 * 18446744073709551616 + 18446462603027742720), (3435973836 * 18446744073709551616 + 3435973836), (18446742978476179200 * 18446744073709551616 + 18446742978476179200), (18446687778714209484 * 18446744073709551616 + 18446687778714209484), (4278255360 * 18446744073709551616 + 4278255360), (18446744073709551615 * 18446744073709551616 + 14757395258967641292), (18446744073709551615 * 18446744073709551616 + 18374966859414961920)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2], [3, 1, 4]]
  | _ => []
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 3, 1, 5], [6, 7, 1, 8], [9, 7, 10, 11], [0, 1, 12, 5], [13, 3, 1, 8], [14, 7, 1, 5], [6, 7, 1, 5], [15, 0, 7, 1], [0, 16, 17, 1], [0, 7, 11, 5], [0, 7, 1, 4]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 17, 1, 12, 8], [0, 7, 17, 11, 8], [0, 7, 1, 5], [18, 19, 20, 21, 22, 23], [24, 25, 20, 10, 22], [14, 7, 17, 1, 8], [0, 7, 1, 8, 5], [0, 3, 17, 1, 8], [9, 7, 10, 1, 5], [25, 19, 10, 22, 26], [27, 28, 29, 7, 17], [13, 0, 7, 1, 8], [30, 7, 21, 1, 5], [25, 19, 21, 22, 26, 23], [31, 25, 19, 20, 10], [32, 25, 19, 20, 10], [33, 25, 19, 20, 34], [33, 25, 19, 20, 22], [35, 25, 20, 10, 11], [33, 25, 20, 7, 11], [9, 21, 1, 12, 5], [15, 9, 7, 21, 1], [9, 7, 21, 11, 5], [33, 25, 20, 7, 36], [37, 0, 7, 1, 8], [38, 19, 20, 10, 34], [39, 19, 20, 10, 22], [38, 19, 20, 10, 22], [39, 20, 7, 10, 11], [38, 20, 7, 10, 11], [40, 25, 20, 7, 10], [25, 20, 7, 41, 42], [0, 7, 17, 1, 5], [9, 7, 10, 1, 8], [43, 20, 7, 10, 11], [30, 7, 21, 1, 8], [44, 25, 20, 7, 10], [25, 19, 20, 45, 22, 23], [27, 0, 7, 17, 1]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[25, 20, 7, 21, 11, 23], [15, 43, 20, 7, 21, 1], [46, 25, 47, 20, 12, 5], [33, 25, 19, 20, 12, 5], [48, 25, 20, 7, 21, 36], [24, 25, 20, 21, 22, 5], [9, 7, 21, 1, 5], [46, 25, 49, 20, 12, 5], [50, 25, 20, 7, 10, 8], [25, 47, 20, 10, 12], [35, 25, 20, 10, 1, 8], [19, 20, 7, 21, 51, 5], [25, 20, 52, 10, 1], [18, 19, 20, 21, 12, 23, 8], [53, 25, 20, 21, 1, 5], [32, 25, 19, 20, 21, 5], [9, 7, 21, 17, 1, 5], [25, 19, 20, 10, 22], [54, 25, 19, 20, 10, 5], [44, 25, 20, 7, 21, 5], [25, 20, 7, 10, 21, 11], [46, 25, 20, 7, 36, 5], [25, 20, 55, 21, 36, 12], [54, 25, 19, 20, 21, 56], [38, 20, 7, 10, 1, 8], [25, 20, 7, 41, 36, 56], [38, 20, 7, 10, 1, 5], [25, 19, 20, 10, 34, 12], [25, 49, 20, 10, 12], [50, 25, 20, 7, 10, 5], [35, 25, 20, 10, 1, 5], [0, 7, 17, 1, 8], [25, 19, 57, 7, 10, 17, 8], [25, 19, 20, 7, 10, 11], [54, 25, 20, 21, 1, 5], [25, 20, 21, 58, 12, 5], [25, 19, 20, 7, 10, 22], [25, 20, 7, 10, 36], [39, 19, 20, 12, 56], [33, 25, 47, 20, 7, 17], [25, 19, 20, 10, 34], [25, 19, 20, 21, 22, 12, 23], [25, 20, 59, 10, 1], [44, 25, 20, 7, 41, 8], [33, 25, 49, 20, 7, 17], [54, 46, 25, 19, 20, 5], [15, 39, 20, 7, 21, 1], [25, 19, 20, 21, 22, 23], [19, 20, 21, 17, 22, 60, 8], [25, 20, 7, 61, 36, 5], [25, 19, 55, 21, 17, 22, 26], [15, 46, 25, 20, 7, 1], [25, 20, 21, 62, 1, 8], [25, 47, 20, 21, 12, 23], [15, 54, 25, 19, 20, 21], [32, 25, 20, 21, 1, 8], [38, 19, 20, 52, 10, 17], [63, 25, 20, 21, 1, 5], [25, 19, 20, 45, 55, 17, 22], [37, 9, 7, 21, 1, 8], [25, 19, 20, 10, 21, 22], [25, 19, 20, 45, 12, 23, 8], [31, 25, 19, 20, 21, 5], [39, 19, 20, 10, 12, 8]]
  | 1 => [[24, 25, 20, 10, 12, 8], [15, 50, 25, 20, 7, 21], [15, 25, 20, 7, 61, 1], [15, 35, 25, 20, 21, 1], [44, 46, 25, 20, 7, 8], [25, 20, 7, 21, 36, 23], [43, 20, 21, 1, 12, 5], [33, 25, 20, 7, 1, 8], [39, 19, 20, 10, 12, 5], [27, 25, 20, 7, 41, 36], [43, 20, 7, 21, 11, 5], [25, 19, 20, 61, 12, 5], [64, 32, 25, 19, 20, 21], [25, 20, 7, 41, 11, 8], [24, 25, 20, 10, 12, 5], [25, 20, 21, 65, 12, 8], [66, 25, 20, 21, 12, 5], [25, 20, 7, 10, 21, 36], [33, 25, 20, 7, 1, 5], [24, 25, 20, 21, 12, 56], [38, 19, 20, 59, 10, 17], [25, 20, 7, 41, 55, 36], [27, 32, 25, 19, 20, 21], [27, 9, 7, 21, 17, 1], [46, 25, 19, 20, 67, 5], [25, 19, 20, 55, 21, 22, 23], [27, 44, 25, 20, 7, 21], [25, 20, 7, 10, 11, 1], [40, 25, 20, 7, 21, 5], [27, 46, 25, 20, 7, 36], [38, 19, 20, 10, 12, 8], [9, 7, 21, 1, 8, 5], [38, 19, 20, 10, 12, 5], [25, 19, 68, 21, 17, 22, 8], [39, 20, 21, 1, 12, 5], [44, 25, 20, 7, 69, 8], [25, 20, 7, 41, 1, 8], [70, 25, 20, 21, 12, 5], [33, 25, 19, 20, 52, 17], [43, 20, 7, 10, 1, 8], [46, 25, 20, 1, 12, 5], [25, 47, 20, 7, 10, 23], [39, 20, 7, 21, 11, 5], [25, 19, 21, 22, 26, 5], [25, 20, 7, 41, 1, 5], [25, 49, 20, 7, 10, 23], [46, 25, 20, 7, 11, 5], [44, 25, 20, 7, 55, 21], [25, 20, 21, 71, 17, 12, 8], [25, 20, 41, 36, 12, 8], [46, 24, 25, 20, 12, 5], [15, 39, 19, 20, 21, 12], [15, 24, 25, 20, 21, 12], [43, 20, 7, 10, 1, 5], [50, 25, 20, 21, 12, 5], [39, 20, 7, 1, 56], [72, 25, 47, 20, 7, 21], [15, 46, 25, 19, 20, 12], [25, 20, 7, 10, 11], [9, 21, 17, 1, 12, 8], [25, 19, 17, 26, 73, 8], [25, 20, 7, 21, 36, 42], [27, 28, 74, 7, 21, 17], [44, 25, 20, 21, 12, 8]]
  | 2 => [[9, 7, 21, 17, 11, 8], [25, 20, 61, 1, 12, 5], [46, 25, 20, 36, 12, 8], [75, 25, 20, 7, 36, 8], [33, 25, 19, 20, 59, 17], [46, 76, 19, 20, 12, 5], [46, 25, 19, 7, 77, 5], [25, 20, 7, 61, 11, 5], [35, 25, 20, 21, 11, 5], [33, 25, 19, 20, 12, 8], [25, 20, 21, 58, 17, 22, 8], [78, 44, 25, 20, 7, 21], [25, 20, 7, 10, 36, 1], [39, 20, 7, 10, 1, 8], [39, 19, 20, 21, 22, 5], [39, 20, 7, 10, 1, 5], [46, 25, 19, 20, 22, 5], [25, 20, 7, 41, 36, 5], [25, 20, 21, 79, 17, 22, 8], [54, 25, 19, 20, 10, 8], [25, 20, 41, 21, 36, 12, 8], [25, 19, 20, 10, 22, 12]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[46, 25, 19, 7, 17, 77, 8], [25, 20, 7, 61, 1, 8, 5], [25, 20, 7, 10, 1, 8], [39, 20, 21, 17, 1, 12, 8], [25, 49, 20, 7, 10, 17], [25, 20, 7, 55, 21, 17, 36], [37, 35, 25, 20, 21, 1, 8], [39, 20, 7, 21, 17, 11, 8], [37, 46, 25, 19, 20, 7, 5], [46, 25, 19, 20, 12, 8, 5], [63, 25, 19, 20, 21, 17, 5], [39, 19, 20, 21, 12, 5], [43, 20, 7, 21, 1, 5], [25, 20, 7, 41, 36, 8], [46, 25, 20, 7, 17, 1, 5], [25, 20, 7, 21, 11, 36, 8], [53, 25, 20, 21, 17, 1, 8], [25, 19, 20, 7, 10, 80, 17, 8], [81, 35, 25, 19, 20, 21, 17], [25, 19, 21, 17, 22, 26, 8], [27, 46, 25, 19, 20, 82, 17], [27, 37, 39, 19, 20, 7, 21], [46, 24, 25, 20, 17, 12, 8], [46, 25, 47, 20, 7, 17, 5], [25, 19, 20, 61, 17, 12, 8], [48, 25, 47, 20, 7, 21, 17, 8], [76, 19, 20, 21, 12, 5], [39, 19, 20, 7, 10, 17, 8], [27, 39, 20, 7, 21, 17, 1], [50, 25, 20, 7, 21, 5], [24, 25, 20, 7, 21, 23, 8], [25, 19, 20, 45, 55, 17, 12, 8], [25, 19, 20, 21, 12, 56], [15, 25, 19, 20, 21, 12], [32, 25, 19, 20, 21, 17, 34, 8], [25, 20, 7, 21, 1, 12, 5], [24, 25, 20, 83, 21, 12, 8], [25, 49, 20, 21, 12, 5], [25, 20, 45, 21, 17, 1, 12, 8], [25, 20, 7, 61, 17, 11, 8], [25, 19, 20, 17, 22, 73, 8], [25, 19, 20, 10, 21, 12, 5], [27, 84, 28, 20, 7, 21, 17], [37, 24, 25, 20, 7, 21, 5], [24, 25, 20, 21, 12, 8, 5], [25, 19, 20, 21, 22, 12, 5], [25, 19, 20, 21, 22, 5], [25, 47, 20, 55, 21, 17, 12], [25, 20, 7, 55, 21, 17, 11], [48, 25, 20, 7, 21, 17, 1, 8], [35, 25, 20, 21, 1, 5], [25, 19, 20, 55, 21, 12, 23, 8], [37, 46, 25, 47, 20, 7, 8], [46, 25, 19, 20, 7, 17, 85], [25, 19, 20, 7, 17, 86, 8], [27, 54, 25, 19, 20, 21, 17], [27, 46, 24, 25, 20, 7, 17], [81, 37, 46, 25, 19, 20, 7], [87, 25, 19, 20, 21, 12, 8], [27, 24, 25, 20, 82, 21, 17], [40, 25, 20, 7, 21, 17, 11, 8], [81, 46, 25, 19, 20, 7, 17], [25, 20, 21, 36, 12, 8], [27, 25, 19, 20, 7, 61, 17]]
  | 1 => [[25, 20, 61, 17, 1, 12, 8], [24, 25, 20, 7, 21, 17, 85], [32, 25, 19, 20, 21, 17, 8], [37, 39, 19, 20, 7, 21, 5], [81, 37, 24, 25, 20, 7, 21], [39, 19, 20, 21, 12, 8, 5], [37, 46, 25, 20, 7, 1, 8], [43, 20, 7, 21, 1, 8, 5], [25, 19, 20, 10, 21, 12, 8], [25, 19, 20, 21, 22, 34, 8], [25, 19, 20, 52, 10, 17], [25, 19, 20, 10, 12, 5], [39, 20, 7, 21, 17, 1, 5], [25, 19, 20, 45, 21, 12, 5], [25, 19, 20, 88, 21, 17, 22, 8], [25, 19, 20, 21, 17, 22, 89, 8], [25, 19, 20, 7, 10, 90, 17, 8], [66, 25, 20, 21, 17, 12, 8], [15, 35, 25, 19, 20, 21, 17], [27, 39, 19, 20, 82, 21, 17], [46, 25, 19, 20, 17, 22, 8], [25, 19, 20, 21, 12, 23, 8], [25, 19, 20, 59, 10, 17], [39, 19, 20, 7, 21, 17, 85], [25, 47, 20, 7, 10, 21, 17], [72, 25, 19, 20, 7, 21, 17, 8], [50, 25, 20, 7, 21, 8, 5], [27, 25, 20, 7, 21, 36], [39, 19, 20, 83, 12, 8], [25, 19, 20, 7, 10, 23, 5], [27, 25, 20, 7, 61, 17, 1], [31, 25, 19, 20, 7, 21, 17, 8], [91, 25, 19, 20, 21, 17, 12, 8], [35, 25, 19, 20, 21, 92, 5], [27, 25, 19, 20, 21, 34], [81, 24, 25, 20, 7, 21, 17], [25, 47, 20, 7, 21, 17, 23], [54, 25, 19, 20, 21, 17, 5], [46, 24, 25, 20, 7, 17, 5], [25, 20, 7, 55, 21, 36], [25, 20, 7, 21, 93, 5], [35, 76, 19, 20, 21, 17, 5], [27, 46, 25, 19, 20, 17, 12], [25, 19, 20, 7, 61, 17, 5], [44, 25, 20, 7, 21, 17, 8], [70, 25, 20, 7, 21, 17, 5], [25, 20, 7, 21, 17, 65, 8], [35, 25, 20, 21, 1, 8, 5], [25, 19, 20, 55, 21, 12, 5], [25, 47, 20, 7, 55, 21, 23], [31, 25, 19, 20, 21, 17, 22, 8], [25, 20, 7, 94, 21, 17, 11, 8], [27, 66, 25, 20, 7, 21, 17], [25, 20, 7, 21, 36, 1, 5], [27, 25, 19, 20, 7, 21, 23], [46, 25, 20, 7, 1, 5], [43, 20, 7, 21, 17, 11, 8], [81, 37, 39, 19, 20, 7, 21], [15, 25, 19, 20, 7, 21, 1], [81, 39, 19, 20, 7, 21, 17], [25, 47, 20, 7, 10, 17], [24, 25, 20, 21, 17, 22, 8], [25, 19, 20, 21, 1, 12, 5], [25, 19, 20, 7, 10, 23, 8]]
  | 2 => [[25, 20, 7, 21, 17, 11, 95, 8], [46, 25, 19, 20, 82, 17, 8], [54, 37, 25, 19, 20, 21, 8], [25, 20, 45, 21, 58, 17, 12, 8], [25, 19, 20, 7, 21, 11, 5], [33, 25, 19, 20, 7, 10, 17, 8], [37, 39, 20, 7, 21, 1, 8], [25, 19, 20, 10, 12, 8], [25, 20, 7, 55, 21, 36, 8], [18, 19, 20, 7, 21, 17, 23, 8], [32, 25, 19, 20, 21, 34, 8], [46, 25, 19, 20, 7, 92, 5], [25, 20, 7, 21, 11, 1, 5], [43, 20, 21, 17, 1, 12, 8], [27, 35, 25, 28, 20, 21, 17], [25, 20, 7, 21, 36, 5], [25, 20, 7, 61, 17, 1, 5], [15, 25, 19, 20, 7, 21, 12], [25, 19, 20, 21, 34, 12, 5], [25, 19, 20, 21, 34, 5], [27, 24, 25, 20, 21, 17, 12], [46, 76, 19, 20, 7, 17, 5], [39, 19, 20, 21, 17, 22, 8], [15, 46, 25, 19, 20, 7, 17], [15, 25, 20, 7, 21, 1], [46, 25, 20, 7, 1, 8, 5], [35, 25, 19, 20, 10, 17, 5], [39, 20, 7, 21, 1, 5], [46, 25, 49, 20, 7, 17, 5], [46, 25, 19, 20, 17, 12, 5], [40, 25, 19, 20, 7, 21, 17, 8], [37, 25, 47, 20, 7, 55, 21], [37, 46, 24, 25, 20, 7, 8], [50, 25, 20, 21, 17, 12, 8], [24, 25, 20, 7, 21, 17, 56], [15, 24, 25, 20, 7, 21, 17], [66, 25, 20, 7, 21, 17, 5], [40, 25, 20, 7, 21, 17, 1, 8], [37, 25, 19, 20, 7, 61, 8], [25, 19, 20, 7, 10, 1, 5], [54, 25, 20, 21, 17, 1, 8], [32, 25, 19, 20, 21, 8], [37, 25, 20, 7, 61, 1, 8], [27, 39, 19, 20, 21, 17, 12], [27, 43, 20, 7, 21, 17, 1], [27, 37, 35, 25, 19, 20, 21], [76, 20, 7, 21, 1, 5], [25, 47, 20, 7, 21, 23], [54, 25, 19, 20, 21, 5], [46, 25, 20, 7, 17, 36, 8], [24, 25, 20, 7, 21, 92, 5], [25, 20, 7, 21, 1, 56], [25, 20, 21, 1, 12, 5], [35, 25, 19, 20, 10, 17, 8], [44, 25, 20, 7, 21, 8], [25, 19, 20, 7, 21, 22, 5], [35, 25, 20, 21, 17, 11, 8], [25, 20, 7, 41, 21, 17, 36, 8], [27, 53, 25, 19, 20, 21, 17], [25, 20, 7, 10, 21, 1, 5], [38, 19, 20, 7, 10, 17, 5], [48, 25, 19, 20, 21, 17, 12, 8], [44, 25, 20, 7, 21, 17, 36, 8], [25, 47, 20, 21, 12, 5]]
  | 3 => [[25, 19, 20, 55, 21, 17, 22, 12], [25, 20, 7, 21, 11, 5], [25, 19, 20, 45, 21, 17, 22, 8], [25, 19, 20, 55, 21, 17, 22], [27, 50, 25, 20, 7, 21, 17], [24, 25, 20, 21, 17, 12, 5], [72, 25, 19, 20, 7, 21, 8], [9, 7, 21, 17, 1, 8], [25, 19, 20, 21, 67, 5], [39, 19, 20, 7, 21, 92, 5], [87, 25, 20, 7, 21, 1, 8], [25, 19, 20, 88, 21, 17, 12, 8], [27, 46, 25, 28, 20, 7, 17], [37, 46, 25, 19, 20, 12, 8], [25, 20, 21, 1, 34, 8], [27, 35, 25, 20, 21, 17, 1], [38, 19, 20, 7, 10, 21, 17, 8], [18, 19, 20, 7, 21, 23, 8], [54, 46, 25, 19, 20, 17, 8], [15, 39, 19, 20, 7, 21, 17], [40, 25, 20, 7, 21, 17, 8], [25, 19, 20, 7, 10, 12, 5], [39, 20, 7, 21, 1, 8, 5], [39, 19, 20, 21, 17, 12, 5], [37, 66, 25, 20, 7, 21, 8], [25, 20, 7, 61, 1, 5], [87, 81, 25, 19, 20, 7, 21], [25, 20, 7, 10, 21, 1, 8], [43, 20, 7, 21, 17, 1, 5], [46, 25, 20, 17, 1, 12, 8], [25, 20, 7, 41, 17, 36, 8], [37, 24, 25, 20, 21, 12, 8], [25, 49, 20, 7, 10, 21, 17], [25, 19, 20, 7, 10, 1, 8], [25, 20, 7, 10, 1, 5], [25, 20, 21, 58, 17, 12, 8], [46, 25, 47, 20, 17, 12, 8], [46, 25, 20, 7, 17, 11, 8], [54, 25, 19, 20, 83, 21, 8], [25, 19, 20, 7, 21, 17, 96, 8], [33, 25, 19, 20, 7, 21, 17, 8], [25, 20, 7, 21, 1, 23, 8], [19, 20, 7, 21, 17, 51, 8], [27, 25, 97, 28, 20, 7, 17], [24, 25, 20, 7, 10, 17, 5], [33, 25, 19, 20, 7, 17, 5], [53, 25, 19, 20, 21, 17, 5], [98, 37, 46, 25, 20, 7, 8], [46, 25, 19, 20, 17, 67, 8], [25, 47, 20, 7, 21, 23, 8], [54, 25, 19, 20, 21, 8, 5], [39, 20, 7, 83, 1, 8], [50, 25, 20, 7, 21, 17, 5], [25, 19, 7, 21, 77, 5], [27, 37, 46, 25, 19, 20, 7], [31, 25, 19, 20, 21, 17, 12, 8], [25, 19, 20, 21, 17, 62, 8], [31, 25, 19, 20, 21, 17, 8], [27, 39, 28, 20, 7, 21, 17], [25, 19, 20, 7, 10, 12, 8], [38, 19, 20, 7, 10, 17, 8], [39, 19, 20, 7, 17, 56], [37, 43, 20, 7, 21, 1, 8], [37, 35, 25, 19, 20, 21, 5]]
  | 4 => [[27, 46, 25, 20, 7, 17, 1], [48, 25, 47, 20, 7, 21, 17], [46, 25, 20, 7, 36, 8], [27, 37, 24, 25, 20, 7, 21], [39, 19, 20, 7, 10, 17, 5], [46, 25, 19, 20, 12, 5], [25, 20, 7, 55, 21, 1, 5], [35, 25, 20, 21, 17, 1, 5], [27, 46, 25, 47, 20, 7, 17], [25, 20, 52, 21, 1, 5], [25, 20, 7, 41, 21, 36, 8], [37, 53, 25, 19, 20, 21, 8], [24, 25, 20, 7, 10, 17, 8], [33, 25, 19, 20, 7, 17, 8], [44, 25, 20, 7, 21, 36, 8], [35, 25, 19, 20, 21, 17, 85], [50, 37, 25, 20, 7, 21, 8], [24, 25, 20, 21, 12, 5], [27, 25, 97, 19, 20, 7, 17], [25, 20, 59, 21, 1, 5], [37, 39, 19, 20, 21, 12, 8], [81, 37, 35, 25, 19, 20, 21]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[35, 25, 19, 20, 21, 92, 17, 8], [27, 24, 25, 20, 7, 21, 17], [76, 19, 20, 7, 21, 17, 5], [24, 25, 20, 7, 21, 17, 8, 5], [25, 19, 20, 52, 21, 17, 5], [46, 25, 47, 20, 7, 17, 8], [25, 19, 20, 55, 21, 17, 12, 8], [39, 19, 20, 21, 17, 12, 8], [25, 19, 20, 7, 21, 1, 5], [27, 39, 19, 20, 7, 21, 17, 8], [25, 19, 20, 7, 21, 17, 85], [25, 20, 7, 21, 17, 11, 1, 8], [25, 20, 7, 61, 17, 1, 8], [25, 19, 20, 7, 21, 17, 1, 5], [46, 25, 20, 7, 17, 1, 8], [25, 20, 21, 17, 1, 12, 8], [25, 19, 20, 21, 99, 17, 8], [25, 20, 7, 21, 17, 1, 12, 8], [25, 20, 7, 21, 100, 17, 8], [24, 25, 20, 21, 17, 12, 8], [25, 19, 20, 21, 12, 5], [25, 19, 20, 21, 17, 22, 12, 8], [37, 46, 25, 19, 20, 7, 8], [24, 25, 20, 7, 55, 21, 17, 8], [25, 19, 20, 21, 17, 12, 5], [27, 35, 25, 19, 20, 21, 17, 8], [37, 46, 25, 19, 20, 7, 17, 8], [48, 25, 19, 20, 7, 21, 17, 8], [39, 19, 20, 7, 83, 17, 8], [25, 19, 20, 83, 21, 12, 8], [25, 19, 20, 7, 55, 21, 17, 5], [25, 19, 20, 7, 21, 17, 11, 8], [25, 19, 20, 7, 21, 1, 8, 5], [39, 19, 20, 7, 21, 17, 5], [27, 25, 19, 20, 7, 82, 21, 17], [37, 25, 47, 20, 7, 21, 8], [50, 25, 20, 7, 21, 17, 8], [27, 46, 25, 19, 20, 7, 17], [25, 19, 20, 21, 12, 8, 5], [37, 25, 20, 7, 21, 1, 8], [24, 25, 20, 7, 21, 17, 5], [27, 25, 19, 20, 7, 21, 17, 12], [39, 19, 20, 7, 21, 92, 17, 8], [43, 20, 7, 21, 17, 1, 8], [25, 28, 20, 7, 21, 17, 8], [37, 35, 25, 19, 20, 21, 8], [27, 25, 47, 20, 7, 21, 17], [25, 47, 20, 7, 55, 21, 17], [25, 19, 20, 21, 17, 67, 8], [53, 25, 19, 20, 21, 17, 8], [39, 19, 20, 7, 21, 17, 8, 5], [25, 19, 20, 21, 17, 34, 8], [25, 19, 20, 7, 10, 21, 17, 5], [54, 25, 19, 20, 21, 17, 8], [24, 25, 20, 7, 83, 21, 17, 8], [37, 35, 25, 19, 20, 21, 17, 8], [25, 19, 20, 7, 10, 17, 8], [27, 25, 28, 20, 7, 21, 17], [25, 19, 20, 21, 17, 22, 8], [81, 37, 25, 19, 20, 7, 21], [24, 25, 20, 7, 21, 92, 17, 8], [37, 25, 19, 20, 59, 21, 8], [46, 25, 19, 20, 17, 12, 8], [25, 19, 20, 7, 21, 92, 5]]
  | 1 => [[48, 25, 19, 20, 7, 55, 21, 17, 8], [25, 19, 20, 7, 21, 17, 22, 8], [27, 25, 20, 7, 21, 17, 1], [25, 19, 20, 7, 55, 21, 23, 8], [25, 49, 20, 7, 21, 17, 5], [27, 46, 25, 19, 20, 7, 17, 8], [25, 19, 20, 7, 10, 21, 17, 8], [25, 19, 20, 7, 55, 21, 17, 23, 8], [27, 35, 25, 19, 20, 21, 17], [66, 25, 20, 7, 21, 17, 8], [81, 25, 19, 20, 7, 21, 17], [35, 25, 19, 20, 21, 17, 8, 5], [25, 47, 20, 21, 17, 12, 8], [27, 37, 25, 19, 20, 7, 21], [25, 47, 20, 7, 55, 21, 17, 8], [98, 37, 25, 20, 7, 21, 8], [27, 25, 19, 20, 59, 21, 17], [37, 25, 19, 20, 7, 21, 1, 8], [46, 24, 25, 20, 7, 17, 8], [25, 20, 7, 21, 17, 93, 8], [25, 19, 20, 7, 21, 12, 5], [25, 20, 7, 55, 21, 17, 1, 8], [27, 24, 25, 20, 7, 21, 17, 8], [39, 20, 7, 21, 17, 1, 8], [46, 25, 19, 20, 7, 17, 5], [25, 19, 20, 82, 21, 17, 8], [87, 37, 25, 19, 20, 7, 21, 8], [25, 19, 20, 7, 21, 17, 12, 5], [37, 25, 19, 20, 21, 12, 8], [27, 25, 19, 28, 20, 7, 21, 17], [37, 25, 19, 20, 7, 21, 12, 8], [27, 25, 19, 20, 82, 21, 17], [25, 47, 20, 7, 21, 17, 5], [27, 25, 19, 20, 7, 21, 17, 1], [37, 25, 19, 20, 7, 55, 21, 8], [25, 19, 20, 7, 21, 23, 8], [25, 19, 20, 7, 61, 17, 8], [37, 39, 19, 20, 7, 21, 8], [87, 25, 19, 20, 7, 21, 17, 8], [25, 19, 20, 7, 21, 17, 23, 8], [37, 39, 19, 20, 7, 21, 17, 8], [46, 25, 19, 20, 7, 92, 17, 8], [25, 20, 7, 21, 1, 5], [35, 25, 20, 21, 17, 1, 8], [101, 37, 25, 19, 20, 21, 8], [15, 25, 19, 20, 7, 21, 17], [25, 20, 7, 21, 17, 1, 5], [25, 19, 20, 7, 21, 12, 8, 5], [27, 25, 19, 20, 21, 17, 12], [25, 19, 20, 7, 10, 17, 5], [46, 25, 19, 20, 7, 17, 8, 5], [25, 19, 7, 21, 17, 77, 8], [25, 20, 7, 83, 21, 1, 8], [25, 19, 20, 7, 21, 17, 56], [37, 24, 25, 20, 7, 21, 8], [25, 20, 59, 21, 17, 1, 8], [35, 25, 19, 20, 21, 17, 5], [27, 25, 19, 20, 7, 55, 21, 17], [25, 19, 20, 21, 17, 1, 12, 8], [27, 39, 19, 20, 7, 21, 17], [25, 19, 20, 21, 34, 8], [37, 24, 25, 20, 7, 21, 17, 8], [37, 25, 19, 20, 7, 21, 5], [25, 19, 20, 45, 21, 17, 12, 8]]
  | 2 => [[25, 20, 7, 21, 36, 8], [25, 19, 20, 59, 21, 17, 5], [25, 20, 7, 21, 17, 36, 8], [25, 20, 7, 21, 17, 11, 8], [25, 20, 7, 21, 1, 8, 5]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[25, 19, 20, 7, 21, 17, 12, 8], [25, 19, 20, 7, 21, 92, 17, 8], [25, 19, 20, 7, 21, 17, 5], [25, 19, 20, 7, 21, 17, 8, 102], [27, 25, 19, 20, 7, 21, 17], [25, 19, 20, 21, 17, 12, 8], [24, 25, 20, 7, 21, 17, 8], [35, 25, 19, 20, 21, 17, 8], [25, 19, 20, 7, 21, 17, 1, 8], [25, 19, 20, 7, 21, 17, 8, 103], [25, 47, 20, 7, 21, 17, 8], [37, 25, 19, 20, 7, 21, 17, 8], [37, 25, 19, 20, 7, 21, 8], [25, 20, 7, 21, 17, 1, 8], [25, 19, 20, 7, 83, 21, 17, 8], [25, 19, 20, 59, 21, 17, 8], [25, 19, 20, 7, 55, 21, 17, 8], [39, 19, 20, 7, 21, 17, 8], [25, 19, 20, 7, 21, 17, 8, 5], [27, 25, 19, 20, 7, 21, 17, 8], [46, 25, 19, 20, 7, 17, 8]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[25, 19, 20, 7, 21, 17, 8]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 3 => S127_stT_L3
  | 4 => S127_stT_L4
  | 5 => S127_stT_L5
  | 6 => S127_stT_L6
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | 10 => S127_stT_L10
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 3 => 4
  | 4 => 17
  | 5 => 59
  | 6 => 226
  | 7 => 445
  | 8 => 200
  | 9 => 32
  | 10 => 2
  | _ => 1
def S127_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 2]
  | _ => []
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 10]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 4, 4, 5, 7, 7, 8, 9, 9, 12, 14, 14, 14, 15, 15, 16, 17, 17, 19, 19, 20, 21, 22, 22, 23, 23, 23, 23, 23, 23, 23, 25, 25, 26, 27, 28, 29, 30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 34, 34, 35, 36, 37, 38, 39]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 3, 5, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 11, 13, 15, 17, 17, 17, 19, 20, 20, 20, 22, 22, 23, 24, 25, 25, 25, 25, 25, 25, 25, 28, 30, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 42, 43, 44, 44]
  | 1 => [46, 47, 49, 50, 50, 50, 52, 52, 52, 52, 52, 52, 54, 54, 56, 56, 57, 58, 58, 58, 58, 59, 60, 60, 60, 62, 63, 63, 63, 64, 66, 69, 69, 69, 69, 71, 73, 73, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 77, 77, 77, 77, 78, 79, 80, 81, 81, 81, 82, 83, 85, 85, 85, 86]
  | 2 => [88, 90, 90, 90, 92, 92, 92, 94, 94, 95, 95, 95, 96, 96, 96, 96, 98, 100, 100, 101, 101, 102, 106, 108, 108, 108, 109, 109, 111, 112, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 118, 119, 120, 120, 122, 122, 122, 122, 122, 122, 122, 122, 124, 124, 124, 127, 128, 128, 130]
  | 3 => [132, 132, 134, 135, 135, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 139, 139, 139, 139, 140, 142, 142, 143, 143, 143, 143, 143, 147, 147, 147, 147, 147, 147, 148]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 9, 9, 10, 11, 12, 12, 12, 12, 13, 14, 14, 14, 14, 14, 14, 15, 16, 17, 18, 18, 18, 19, 19, 21, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26, 27, 29]
  | 1 => [30, 31, 31, 32, 33, 34, 35, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 40, 40, 42, 43, 44, 44, 45, 45, 46, 47, 47, 49, 51, 53, 53, 53, 54, 54, 56, 57, 57, 57, 57, 57, 58, 58, 59, 60, 64, 64, 64, 64, 65, 66, 66, 66, 66, 67, 67, 67, 67, 69, 69, 70, 70, 71, 71]
  | 2 => [72, 72, 73, 73, 73, 74, 75, 75, 76, 77, 77, 78, 79, 79, 80, 80, 83, 84, 84, 84, 86, 86, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 92, 93, 93, 94, 95, 95, 97, 97, 98, 99, 100, 100, 100, 102, 103, 104, 104, 104, 105, 105, 105, 106, 106, 108, 108, 108, 109, 109, 111, 112, 112, 112]
  | 3 => [113, 114, 114, 117, 117, 118, 118, 119, 119, 120, 121, 122, 123, 123, 123, 124, 125, 127, 128, 128, 130, 130, 130, 130, 131, 131, 132, 132, 132, 134, 134, 134, 135, 135, 135, 137, 137, 137, 137, 138, 141, 141, 144, 144, 144, 144, 145, 145, 146, 146, 147, 148, 149, 150, 151, 151, 151, 151, 151, 151, 153, 154, 154, 156]
  | 4 => [156, 158, 159, 159, 160, 161, 161, 161, 161, 161, 162, 162, 163, 166, 167, 168, 168, 168, 168, 169, 169, 169, 169, 169, 170, 172, 172, 172, 172, 173, 173, 174, 174, 175, 175, 177, 178, 179, 179, 180, 180, 180, 180, 180, 180, 181, 182, 182, 183, 184, 184, 186, 186, 186, 189, 191, 191, 195, 196, 196, 196, 197, 198, 199]
  | 5 => [199, 199, 199, 199, 199, 199, 199, 200, 201, 201, 202, 202, 202, 202, 203, 203, 203, 203, 203, 203, 204, 204, 205, 205, 206, 207, 208, 208, 209, 211, 213, 215, 215, 215, 215, 216, 218, 220, 220, 222, 223, 225, 226, 227, 227, 227, 227, 227, 227, 228, 228, 231, 232, 232, 232, 234, 234, 234, 235, 235, 237, 238, 238, 238]
  | 6 => [239, 240, 241, 243, 244, 244, 244, 245, 246, 246, 246, 249, 251, 251, 252, 252, 252, 253, 255, 255, 255, 256, 256, 256, 256, 256, 259, 259, 260, 260, 260, 260, 260, 261, 261, 263, 264, 264, 266, 266, 266, 267, 267, 269, 270, 271, 271, 271, 271, 271, 273, 273, 274, 275, 276, 276, 276, 276, 278, 278, 278]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 3, 4, 4, 6, 6, 7, 8, 8, 8, 8, 9, 9, 9, 11, 11, 13, 13, 14, 14, 14, 16, 16, 16, 17, 17, 18, 19, 19, 19, 20, 21, 21, 21, 22, 22, 22, 23, 26, 26, 26, 26, 26, 26, 28, 29, 32, 34, 34, 35, 35, 36, 36, 37, 37, 37, 37, 37, 37, 37]
  | 1 => [37, 37, 37, 37, 37, 38, 38, 39, 40, 40, 43, 43, 44, 44, 44, 45, 45, 45, 46, 47, 48, 48, 50, 53, 53, 56, 56, 57, 57, 58, 59, 59, 60, 62, 64, 66, 67, 68, 69, 69, 69, 70, 70, 70, 72, 72, 75, 76, 77, 77, 77, 77, 78, 78, 78, 78, 79, 80, 80, 80, 80, 82, 82, 82]
  | 2 => [82, 82, 83, 83, 83, 83, 83, 83, 85, 87, 90, 90, 90, 91, 91, 92, 92, 93, 94, 94, 94, 94, 95, 95, 97, 99, 102, 103, 103, 103, 103, 103, 103, 106, 108, 108, 108, 109, 109, 109, 110, 111, 111, 111, 112, 113, 115, 115, 116, 120, 120, 121, 121, 122, 124, 124, 126, 127, 127, 127, 128, 128, 129, 129]
  | 3 => [129, 129, 130, 130, 130, 132, 133, 133]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 5, 5, 5, 7, 8, 8, 8, 10, 10, 12, 15, 17, 18, 18, 18, 19, 19, 19, 20, 21]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 3 => S127_btT_L3
  | 4 => S127_btT_L4
  | 5 => S127_btT_L5
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | 10 => S127_btT_L10
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT_g0 : Nat → List (Nat × Nat)
  | 0 => [(26, 0), (2077033920467984, 0), (1736295322384, 0), (739757747021878530, 1), (1155967226640, 0), (1684755714832, 0), (1448847889156, 0), (1448310215432, 0), (1128792582, 0), (1376834054, 0), (27, 0), (1220223127573508, 0), (17, 0), (20, 0), (1203216057097, 0), (945267147521, 0), (19, 0), (1483088178729986, 0), (451527370870166786, 1), (1162641932, 0), (1048841, 0), (1413747208, 0), (625213961, 0), (1376834051, 0), (1102090, 0), (1272462814778368, 0), (266506, 0), (1964243997444, 0), (1102087, 0), (9, 0), (1549235020698626, 0), (1449070494464, 0), (24, 0), (15, 0), (1549252200567810, 0), (827380231, 0), (1191149851396, 0), (1149815947072514, 0), (1553662565155842, 0), (847485391622, 0), (946504487682, 0), (1167408133116930, 0), (1553662581933058, 0), (18, 0), (1272462814778370, 0), (1830727177278466, 0), (1167407650751490, 0), (1139828658945, 0), (1149592591995906, 0), (1128534544, 0), (1149867239179266, 0), (1125175815, 0), (1167184761263106, 0), (843321866, 0), (1483637418361858, 0), (1207725478662, 0), (894435849, 0), (1132275053134848, 0), (1167459425190912, 0), (1483637435139074, 0), (1091342870, 0), (1977128882946, 0), (1500068713221, 0), (327945, 0)]
  | 1 => [(1500068745989, 0), (621023760, 0), (1830709997409282, 0), (1102086, 0), (1162641926, 0), (1376834062, 0), (1549252200567808, 0), (1139346244357, 0), (1483280936076290, 0), (906236424, 0), (1191149884164, 0), (1482817595790340, 0), (1448847921924, 0), (1376834064, 0), (1725960040027138, 0), (1444485063316482, 0), (1128534538, 0), (1414550020, 0), (1484174603846658, 0), (1549217840829440, 0), (1414582788, 0), (1156526129924, 0), (823567, 0), (1167459425207298, 0), (1148714883552258, 0), (1830727177278464, 0), (1166307069596674, 0), (1129075207, 0), (1132000405951488, 0), (2116286449488898, 0), (675921548036, 0), (1167184744485888, 0), (374342145, 0), (1347469831, 0), (1448499479298, 0), (653192332035, 0), (1448516256514, 0), (1830692817540096, 0), (894468614, 0), (1449020162816, 0), (1447514116866, 0), (1649738240, 0), (856329, 0), (1447514116864, 0), (1449036940032, 0), (1139346244352, 0), (1179927044, 0), (1225459258114, 0), (130028946178, 0), (1500068446978, 0), (1500068729602, 0), (1360129, 0), (2032929604354, 0), (1447514100482, 0), (1380619, 0), (1225459516162, 0), (1443910148, 0), (1, 0), (1225459274498, 0), (1447514084096, 0), (1122598458114, 0), (1976864883458, 0), (1500068745986, 0), (73987, 0)]
  | 2 => [(1449015661316, 0), (1102094, 0), (357302787, 0), (2028639113986, 0), (3, 0), (1225459258116, 0), (1163149828, 0), (1443942916, 0), (1139778327298, 0), (2028639097600, 0), (1225442480898, 0), (1097991, 0), (73991, 0), (1448847905536, 0), (1998603719424, 0), (1102083, 0), (1380612, 0), (1102096, 0), (823561, 0), (1414533637, 0), (1611747844, 0), (807175, 0), (1179910656, 0), (1443893765, 0), (1129337348, 0), (1662325253, 0), (1449015661314, 0), (1158435334, 0), (1925807674114, 0), (1414566401, 0), (1662325249, 0), (1479130747648, 0), (262409, 0), (1121096897282, 0), (1662325250, 0), (1413489152, 0), (1380608, 0), (1129075206, 0), (1179943424, 0), (1449065992962, 0), (1139778016002, 0), (1048833, 0), (1102084, 0), (1138276766466, 0), (1413521920, 0), (383057486594, 0), (130028929792, 0), (823574, 0), (1925325308674, 0), (807174, 0), (1702452597504, 0), (1977099780864, 0), (1380609, 0), (1225425994498, 0), (1702419043072, 0), (1179959809, 0), (1976864867072, 0), (1179910661, 0), (266504, 0), (1414566405, 0), (1122648789762, 0), (1495744119554, 0), (1224158741250, 0), (823570, 0)]
  | 3 => [(1632686596, 0), (1097987, 0), (1448847889154, 0), (1102092, 0), (57603, 0), (877416967, 0), (1179943432, 0), (1448847905538, 0), (1998603719426, 0), (1139828658946, 0), (1225441501954, 0), (1162891780, 0), (1052928, 0), (1702435820290, 0), (1495760896770, 0), (1977099764482, 0), (819459, 0), (1225407914752, 0), (894468611, 0), (1162924548, 0), (110187012, 0), (1085696, 0), (1129366019, 0), (1121791845122, 0), (1103917028096, 0), (2, 0), (827097606, 0), (1413505540, 0), (1500068713216, 0), (1981423850240, 0), (1138971714306, 0), (1138276766464, 0), (824744153858, 0), (73990, 0), (10, 0), (1500068745984, 0), (1414550018, 0), (1225409217280, 0), (1134856, 0), (1139346260738, 0), (41219, 0), (819468, 0), (1947064111873, 0), (1414566402, 0), (641819136, 0), (130028962562, 0), (1998603703044, 0), (1105468920576, 0), (2028639130370, 0), (0, 0), (1448516797186, 0), (1134859, 0), (1662325248, 0), (1976864916224, 0), (1448481972992, 0), (1611682308, 0), (1081603, 0), (1448498750210, 0), (12, 0), (1139828658944, 0), (786691, 0), (1448515527424, 0), (1448515527426, 0), (1666515456, 0)]
  | 4 => [(7, 0), (1097990, 0), (1122632012546, 0), (1448500036354, 0), (1085697, 0), (1977099780866, 0), (1448133125, 0), (824709309186, 0), (1448516539138, 0), (1134852, 0), (1139795104514, 0), (1097985, 0), (1112543749, 0), (1414808068, 0), (1225424724738, 0), (1179959808, 0), (1448498733826, 0), (1616183812, 0), (1448515494658, 0), (1449053717250, 0), (826076635906, 0), (1628770820, 0), (1414267394, 0), (1085704, 0), (1976864916226, 0), (1414533632, 0), (1448483259136, 0), (1443926528, 0), (1500068745985, 0), (5, 0), (130028962560, 0), (1449036940034, 0), (1448516780800, 0), (1414566400, 0), (57606, 0), (524547, 0), (16, 0), (1112801792, 0), (1998603735812, 0), (819462, 0), (1448209359618, 0), (1449065976576, 0), (14, 0), (790796, 0), (374346240, 0), (1448814052098, 0), (1413538304, 0), (104948224, 0), (823575, 0), (266512, 0), (1380616, 0), (1947282215682, 0), (1495761470208, 0), (1085698, 0), (1500068446977, 0), (11, 0), (1122111324930, 0), (1947064111872, 0), (1981423850242, 0), (1139291194114, 0), (1158435335, 0), (1129366023, 0), (1079034373, 0), (1156957885188, 0)]
  | 5 => [(1611993604, 0), (1225459499776, 0), (1139261833986, 0), (786689, 0), (1977099748096, 0), (1495744692994, 0), (1112588805, 0), (1414857218, 0), (41217, 0), (1632961024, 0), (1225442464512, 0), (1225424691970, 0), (1495761470210, 0), (1443926530, 0), (1930102346496, 0), (41222, 0), (1096094212, 0), (1129648644, 0), (1161847300, 0), (57607, 0), (856330, 0), (1081606, 0), (1085701, 0), (1702452597506, 0), (93131271, 0), (1376513, 0), (1495727915776, 0), (1448847872768, 0), (1225441501952, 0), (1179927051, 0), (1443893760, 0), (1443926533, 0), (1343033863, 0), (1121791861506, 0), (1443926529, 0), (1138971730690, 0), (807181, 0), (1102093, 0), (2028639130368, 0), (25, 0), (786690, 0), (8, 0), (1414857220, 0), (528652, 0), (1225459241728, 0), (1105452143360, 0), (1998603703042, 0), (657935393538, 0), (1977099223810, 0), (1225459274496, 0), (1479080432386, 0), (1448516522752, 0), (1139778327296, 0), (1225407947520, 0), (1448481956608, 0), (1448515478272, 0), (1449053717248, 0), (1413538308, 0), (57601, 0), (1179959812, 0), (1649738242, 0), (1112818178, 0), (1179927042, 0), (1649459712, 0)]
  | 6 => [(1413521922, 0), (1443910146, 0), (1094771202, 0), (90372, 0), (1069316, 0), (1129595396, 0), (1380613, 0), (1442865666, 0), (1179943426, 0), (110105088, 0), (1615905280, 0), (1111548418, 0), (90373, 0), (1649459713, 0), (641819137, 0), (373383682, 0), (1376514, 0), (25223682, 0), (1649738241, 0), (641819138, 0), (1179959810, 0), (1662030338, 0), (1096073732, 0), (1376517, 0), (1342235136, 0), (1632961026, 0), (1616183808, 0), (1632961025, 0), (1095500290, 0), (373383684, 0), (90369, 0), (1124860418, 0), (1649459714, 0), (1359028738, 0), (57600, 0), (73985, 0), (1096057346, 0), (1178690050, 0), (1052933, 0), (1414857216, 0), (1442914816, 0), (1112277505, 0), (1112277506, 0), (1632682498, 0), (637608448, 0), (1611993602, 0), (58794496, 0), (1112560130, 0), (4, 0), (1448133121, 0), (90368, 0), (856327, 0), (1666515460, 0), (1376512, 0), (1111499264, 0), (1393820160, 0), (1097989, 0), (1069323, 0), (1662013954, 0), (8453, 0), (1094754818, 0), (1649738244, 0), (1111515650, 0), (1632961028, 0)]
  | 7 => [(41221, 0), (1094787586, 0), (1375805954, 0), (1079296512, 0), (13, 0), (58810882, 0), (1111564802, 0), (110432770, 0), (1112850944, 0), (1327364, 0), (1448133122, 0), (110137858, 0), (25240066, 0), (1611682306, 0), (1661997568, 0), (1376516, 0), (42017282, 0), (1179943425, 0), (24836, 0), (1342251520, 0), (1096073730, 0), (110121474, 0), (73988, 0), (73984, 0), (1375805952, 0), (805396994, 0), (1079280128, 0), (1094803970, 0), (1375822338, 0), (1112850946, 0), (839385603, 0), (1112543744, 0), (1359045122, 0), (1079034368, 0), (1111581186, 0), (1069314, 0), (1079022080, 0), (1360130, 0), (73989, 0), (25256450, 0), (910254596, 0), (1077977600, 0), (1077993984, 0), (1413538306, 0), (42033666, 0), (823562, 0), (1414857217, 0), (1078010368, 0), (57604, 0), (1645548032, 0), (1111548416, 0), (1414824448, 0), (75588098, 0), (1611993600, 0), (1111564800, 0), (1364247043, 0), (110137856, 0), (1124860417, 0), (1095811586, 0), (1442914818, 0), (57602, 0), (1645548034, 0), (1414824450, 0), (1112588802, 0)]
  | _ => []
def S127_hdT_g1 : Nat → List (Nat × Nat)
  | 0 => [(1628770818, 0), (1112871424, 0), (1414808066, 0), (1342267904, 0), (1078026752, 0), (1375822336, 0), (1413505538, 0), (1111581184, 0), (1162641923, 0), (8479232, 0), (637608450, 0), (1413554690, 0), (42033664, 0), (906043906, 0), (805380610, 0), (1442882050, 0), (1662030337, 0), (76284418, 0), (8448, 0), (369172994, 0), (786699, 0), (41216, 0), (906043904, 0), (1662030336, 0), (1448133120, 0), (57605, 0), (1359012354, 0), (1410073090, 0), (1662325252, 0), (1414840836, 0), (100737536, 0), (1393836546, 0), (1112588800, 0), (58794498, 0), (1079316992, 0), (110432768, 0), (110412290, 0), (1442849280, 0), (8446464, 0), (1343537664, 0), (1327371, 0), (6, 0), (1178690048, 0), (93061634, 0), (110412288, 0), (1112588801, 0), (1327362, 0), (1097984, 0), (58810880, 0), (1343752, 0), (1414791680, 0), (8462848, 0), (21, 0), (1310976, 0), (42017280, 0), (1380610, 0), (786696, 0), (1360133, 0), (110432772, 0), (75588096, 0), (1360128, 0), (24834, 0), (1413554688, 0), (41218, 0)]
  | 1 => [(1442882048, 0), (1343263232, 0), (1347840, 0), (1315072, 0), (1331458, 0), (1343744, 0), (1343745, 0), (1097986, 0), (73986, 0), (90370, 0), (1347841, 0), (1347842, 0), (1343746, 0), (1360132, 0), (1331460, 0), (1364228, 0)]
  | _ => []
def S127_hdT (c : Nat) : List (Nat × Nat) :=
  match c / 8 with
  | 0 => S127_hdT_g0 (c % 8)
  | 1 => S127_hdT_g1 (c % 8)
  | _ => []
def S127_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 12
  | 5 => 90
  | 6 => 507
  | 7 => 1344
  | 8 => 687
  | 9 => 23
  | _ => 1
def S127_cpT_L2 : Nat → List Nat
  | 0 => [266801403527168]
  | _ => []
def S127_cpT_L3 : Nat → List Nat
  | 0 => [79691879940096, 31269118869504, 82766903640065, 82931638992897]
  | _ => []
def S127_cpT_L4 : Nat → List Nat
  | 0 => [5673334603784, 8929381908492, 20385466286096, 3023205564421, 3831723130886, 2431674351620, 11398692143117, 20756369965070, 1928527151106, 6856327299083, 11868333408270, 2982021693445, 5141036204039, 6521986678794, 3482322272260, 17070841856015, 2390490480644, 6264865751049, 19602325438478, 23295634505746, 1959361314819, 1969710956546, 20524301090833]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [644308205614, 1875720470528, 52875558932, 1211712012333, 2005773189142, 1019214102588, 2906154991703, 529866817580, 1476903698504, 1133791346711, 2244849041437, 777238806537, 980080590906, 1510718373961, 2288153788432, 1489431363607, 1970550997033, 192112230427, 929048690722, 2141048078348, 2602142400604, 397774815270, 2438514147419, 2572108562471, 450883354665, 301320241185, 954070138905, 1753727238178, 737455177776, 2363179663369, 2460593881177, 1071493611581, 1111194337343, 1470922948679, 1715046645802, 1229125255236, 1765395267659, 759477174295, 2992398401637, 1145988972608, 1323857674309, 595906658349, 1149470113857, 931967139897, 2177930559558, 2290349637719, 742060785713, 2426685227035, 2436323344474, 2088779645012, 2482495291405, 1870229274624, 1909793816613, 382532386852, 263078805533, 2924046844003, 313243336738, 390126174245, 657534681135, 1790973050946, 2164853309525, 2214664798288, 2564931977309, 1027537109050]
  | 1 => [1960337211471, 2907010826303, 3103125536870, 433382948903, 922759462968, 1654289465382, 2615651598402, 138545266711, 1456926621705, 1268986871852, 1769663758412, 677554225181, 977435820046, 1085231792190, 1622558048262, 1303815192605, 2375566164056, 345017417763, 2028022464593, 3039854919781, 150571843598, 3055471230996, 2231275946070, 2648542543967, 3118596620335, 1945095962646, 3062674423863, 295623983136, 854198714421, 907414011958, 1175167696962, 1930958274637, 62515380245, 2051364552787, 2560177012793, 2699440947296, 2768467460160, 1447117193268, 1734962905101, 1818953711690, 2815264882785, 793176113203, 1179773304899, 1954846015566, 1246134468617, 2024125431830, 2992319627333, 3049218441307, 2125612318733, 2898695225444, 1113070764071, 2919426752598, 849939202078, 1232394059819, 1358751662130, 52606337043, 160727695385, 887638327345, 1012933918736, 2297540116520, 339526221859, 476001009707, 1019098300458, 1519963668554]
  | 2 => [2695999062111, 3054985478221, 1674617749534, 2049329987666, 1024705232956, 2187538726932, 2707710279742, 197977702428, 434320572456, 831311839284, 1892420681767, 63344934934, 1925467078733, 1384588116038, 665864503324, 1108800176149, 2098821070931, 2607633530937, 1382924615709, 2554685816924, 2837938045026, 1631777914942, 234133848094, 742946308146, 142880538648, 362106060822, 483240443910, 1964085936160, 2413137297497, 458531930154, 958341120038, 986523435067, 1994274373712, 2574028111966, 232531165213, 1131308384270, 2870593847395, 1289556459585, 1353260466224, 2126781546516, 2352616636439, 182929391642, 242592972831, 284709027866, 747551916081, 912755130423, 2130473975878, 2405278548050, 2639482716183, 3049494282317]
  | _ => []
def S127_cpT_L6_g0 : Nat → List Nat
  | 0 => [543267422427, 379510325562, 85895872575, 119753277526, 270041022765, 282463174816, 355358081087, 531301859700, 120999837906, 296150696065, 201545941193, 44971393167, 273533173841, 494343553173, 447970541588, 337549721739, 423898054962, 447662653562, 23276224633, 154444103709, 448852525085, 453102731293, 506675724422, 227171041296, 325169905684, 149648113829, 474108461165, 379100659888, 411802402845, 448028082205, 395716526421, 228280762391, 336259645757, 345479643458, 434186748039, 468881244483, 17825661043, 314492256408, 133934678235, 234597056668, 294272303237, 473604948240, 11514806381, 174235648248, 241132241000, 296817852497, 514640904557, 55626367005, 524621971476, 242783879459, 308383514934, 225586380863, 370096668701, 528725966948, 478523359341, 313332990106, 116119896271, 187232682068, 317384556857, 123047313620, 343703748689, 467856458058, 378241417342, 67522265111]
  | 1 => [163151937773, 202465018076, 47325773970, 208760733719, 312903270429, 485626150936, 137895805137, 75124768831, 145934909668, 384367198396, 177868505245, 233306456182, 425127313662, 138078257317, 246174056468, 344721850689, 448331579684, 502715121817, 2626027624, 30106124308, 231169785885, 375471145296, 415168528452, 433718165851, 241997054242, 525706854592, 93842440302, 348578251078, 389069603154, 363327324321, 468156416262, 109864157328, 447041503538, 80884859057, 81895030962, 134863978716, 323806167194, 439337025677, 552263680357, 75031248987, 481427456029, 331423940631, 493873725800, 39031210114, 189557375231, 522041098350, 132352049219, 121417302107, 202915578070, 181749874934, 304062464305, 383118868661, 440949670067, 529693606031, 186621100286, 200992882950, 264509587580, 206689075465, 453291081828, 467946831901, 189253353492, 394011541801, 442305413230, 403407831069]
  | 2 => [511176409201, 89153667135, 186070466583, 334844330004, 226504605977, 381448552606, 274346016991, 341658304521, 260200202269, 377156927664, 550685049119, 410753433629, 100859052061, 489513943398, 80043180206, 348363096367, 176616636667, 538589397267, 211471040695, 308641988852, 12904628335, 83324371124, 158686183444, 243549405472, 472772903039, 26003374204, 528230645789, 50956337302, 518123749519, 2041315357, 156670820496, 533269053472, 183227777203, 57741148315, 41740402708, 177938235644, 364585550011, 59565932701, 99910090941, 177785012253, 496105816403, 101851594936, 182257254653, 328308752413, 358415794370, 432593240412, 520472690952, 406420914519, 15411445789, 226395488285, 787939352, 179704430774, 365803208820, 223797903495, 428787433617, 473879347229, 29542514818, 101730484417, 449866825757, 500800028978, 97422016699, 248759845065, 424945778794, 74790731924]
  | 3 => [226128560408, 436675018781, 263377912107, 423876428087, 94991155298, 537437143377, 447129452868, 61909237895, 96290340892, 411572699260, 39183974428, 131498377236, 172969099511, 363889033236, 935198740, 503725949208, 271960834095, 234013786399, 478770626703, 48274014353, 324734550330, 222374002965, 390669860948, 392323989695, 221918134547, 72095432864, 258295333051, 437854142772, 263145980062, 171639373944, 465147789663, 470175711480, 56833278105, 394935468179, 49217994899, 168247034098, 209081073805, 509701587203, 39369638028, 198498254877, 505443254301, 82882396325, 113261608989, 174255571183, 491287085085, 71643889693, 31805014114, 141520470239, 269493927965, 303086239773, 259609133352, 367266168978, 203801428232, 199567474919, 534525181981, 204515246100, 504495931754, 26549223549, 123260895445, 240356688075, 485193613341, 430768171, 170130276381, 282716012577]
  | 4 => [395547312238, 276938031408, 59279147126, 368762683414, 12826968174, 489199698006, 496839426152, 97869430804, 161441906924, 272408838173, 43190059150, 222356570388, 257157234805, 268203655459, 451566764273, 247519313940, 14723186717, 61324329120, 191352340737, 380980690973, 381833642142, 197636325636, 391983923539, 71312539813, 202688430343, 371827081423, 178047877352, 234404839584, 449594392891, 41899982989, 139827085533, 37910413450, 201946038419, 346122616945, 52904198173, 153469321245, 275223937053, 453124620317, 131252158613, 282353664067, 306931237005, 345744932884, 348850553159, 453129470235, 16964321387, 371722420253, 410330136599, 60872786063, 505701532005, 270209712324, 362551771468, 193030324483, 540483060086, 18651021429, 96442253359, 54651584541, 120184897565, 154073497827, 477841522893, 142032371936, 329005596694, 47488106525, 168767062259, 98953199804]
  | 5 => [518523322569, 75353227424, 200959394045, 240558407842, 383927320662, 91402272914, 384632487965, 534775726342, 66547482647, 225432961249, 230030049566, 12269387805, 80338223248, 221254844526, 280742002700, 503306387622, 366053818659, 520216772732, 451245310191, 456116535497, 78165442589, 139159404760, 269732806956, 344144740672, 3491561485, 33910816901, 121317163219, 150955426022, 343747657836, 49431511188, 108224577687, 334973829436, 336397729912, 343452286996, 552927691128, 182223437970, 246442229784, 101633097920, 158950949093, 244279607428, 303154200855, 465601691748, 521611116749, 537683951716, 321616019662, 269756006531, 147259457627, 372357464093, 381071720666, 228404363548, 490471751703, 217112379502, 189186834461, 19694092317, 128342360093, 142003667152, 534810984819, 59840069791, 166136250377, 194463727645, 451185737757, 512179700076, 199732822277, 409048449143]
  | 6 => [476776431639, 21832335380, 78771126398, 93929472185, 236708626461, 326053265723, 480763248995, 486262178148, 13995081841, 267947278450, 445631430769, 29524623389, 31249793155, 212835303694, 349002727444, 530928697428, 52778762269, 307161137309, 309496512823, 24155783197, 383369937107, 429959610452, 405860254036, 487281524759, 222699782168, 518944260463, 227776004116, 258429878478, 56460574740, 139445272777, 406123511995, 112220700861, 10843717652, 16063004692, 97658601501, 129471545553, 536957616402, 182252994738, 212020756749, 269585678360, 63857033377, 368919970122, 367519596877, 368430743762, 489720971551, 32384417924, 281956122644, 481847345458, 174226276502, 425293906267, 141376225502, 477625319699, 2162884689, 26291667053, 50338857109, 306635931677, 425403220108, 83648577717, 333250298132, 397079019685, 524039880986, 27701084286, 262600524068, 416671793296]
  | 7 => [59791835294, 9845866599, 371971719312, 541178527894, 205458767963, 336757391388, 261310447913, 463206416577, 232275837048, 417720434833, 525387759882, 214184427549, 395801723222, 255381209383, 459508613384, 548215717901, 47299231889, 342060564580, 436877328495, 45689471073, 117925675212, 189708697856, 325232951586, 218769981713, 401247109204, 214983180311, 335572762823, 43915542557, 537753550877, 103752073412, 164120756401, 546433466397, 452505698389, 496251502673, 235125145888, 508726804738, 197523472413, 220286353682, 512864419957, 517940641890, 235298553885, 389333909530, 438935814173, 226584297754, 437283783005, 103554351204, 174803517619, 367456092274, 309591146753, 411406238041, 56736940055, 87770661046, 293617598602, 394003546316, 154486636777, 199195951127, 199522713629, 93427335352, 485029576780, 32989315195, 414341988601, 228620632349, 464227205149, 235388731412]
  | _ => []
def S127_cpT_L6_g1 : Nat → List Nat
  | 0 => [68764893204, 448737509635, 490536108391, 47866118264, 337792926014, 168391672007, 359363903517, 543844860277, 208716497162, 237585170721, 487311999061, 514556100849, 433422926023, 438705193284, 489246032229, 313759236369, 494593376285, 156267512042, 357540102473, 273929273646, 312635293808, 400694247580, 104987820061, 315537162268, 409208750281, 470454829307, 105757999132, 421964415212, 447823544565, 336525000716, 423811023194, 151523098855, 175835775225, 431165276295, 442505756770, 176328147194, 178468028436, 343321936058, 59898003599, 388097441959, 525914734962, 539907784727, 37960351883, 245952151728, 258582052899, 535133946154, 192055542018, 199103021304, 486386171933, 80493740207, 263560691928, 99218489373, 240144679050, 359077052551, 481374765325, 71694155918, 90073727005, 335497658528, 483599843568, 515937665053, 4665966698, 165831311599, 172396511261, 284318433364]
  | 1 => [500228358450, 520482062365, 525463191683, 412296544461, 100221452478, 170493935811, 503842013213, 523986993179, 542577983521, 70404079780, 216602312945, 279195025713, 335955165204, 473485017234, 164752130286, 101249646783, 88204378268, 452275535898, 539629256730, 22136488055, 536387912050, 45481590793, 376932728855, 307603112020, 392059814228, 81323032710, 353800224915, 45588086921, 21775188086, 63878463517, 147523502165, 48719724673, 171471929590, 461254819972, 116751663303, 388341235865, 184550227997, 354489008212, 468542488846, 485725306909, 36206280839, 429131038749, 463094022173, 10109255788, 213250277603, 226689417499, 274112577556, 487935311935, 86636691603, 221947035791, 237974519996, 439086350686, 468046905650, 551295910263, 503287709840, 156720169195, 395152457929, 71426179239, 509428040043, 526651818320, 348508651845, 472940609797, 8540061803, 479391842330]
  | 2 => [330313302181, 248800084260, 386256404817, 424688419067, 168774074612, 209317396748, 551947927930, 167002767469, 325184061460, 374112583851, 71809761309, 312480563310, 145649238243, 166928580848, 379884535889, 37149868161, 49997938833, 154383024157, 453658411166, 276805321007, 403919995025, 434812944702, 237132513510, 104714404038, 287465144503, 141638828167, 192535134461, 275294847112, 298173530421, 167531380977, 539726053748, 64122322973, 474954203165, 34476785745, 237289865505, 71961739433, 130735145176, 143030419682, 214658580751, 248917590309, 379962130542, 516710203653, 110007877834, 195964764303, 460143722525, 462013595668, 482532655213, 10958012445, 197039882454, 307572900029, 544503431544, 112475570380, 383218614407, 361870721159, 469539225879, 150526689509, 338916999433, 523065098605, 23689887866, 522727194992, 36788633736, 517640618180, 435606913319, 195110371357]
  | 3 => [261623513117, 400433610938, 478869651540, 484078649438, 80786489520, 117155823636, 475993538834, 204483985499, 236733988884, 335782608924, 272168845324, 437142618141, 480645677123, 522449584277, 71394001045, 287232294941, 416745652369, 418699149435, 482943369459, 487225688215, 71398850726, 64659849378, 130992439513, 438809067832, 73141387409, 526386725235, 383298240541, 237180747805, 353146044737, 462622163181, 450820243603, 551679885341, 72423112727, 166830342156, 170511630562, 214008397847, 244386758845, 93258514615, 163375480856, 473538429282, 517416812566, 34564931718, 85656928414, 344764842140, 534568960272, 105776414820, 143288172764, 447761219725, 275971047446, 312978637056, 374661316943, 422357958792, 510279876724, 151279829187, 266532094217, 297024094516, 464423682314, 468767146336, 293882888221, 345611239747, 374297002138, 53969682584, 153180438760, 158371020829]
  | 4 => [507737997500, 173828735154, 190174068982, 209032118539, 478020894740, 86865936526, 294811795469, 311688560784, 55762157591, 186152386589, 360495710538, 36968726552, 402435735849, 104514846917, 106384720021, 137417719828, 292592812061, 303691137250, 274608685255, 407230284007, 246973857821, 445331210428, 29505618049, 181664809167, 262411059343, 437564276910, 211885293721, 447762727170, 515615621402, 103728218307, 110531838155, 497938137446, 88467374254, 372177174862, 185040830715, 274268225568, 1421607015, 33908260873, 343099375935, 278756065524, 42590273636, 130201419990, 454816366690, 526898626658, 249792495910, 179357024284, 199290519581, 500506689562, 215300505620, 318792597662, 109065666753, 186518929432, 251141947603, 296263548991, 18288541812, 108717670600, 459877253214, 85740159119, 295927545962, 277843673207, 536953749872, 17935761437, 217897697552, 257607270435]
  | 5 => [362063659339, 441017434460, 473185189917, 485411389469, 107427594439, 188128624822, 225434403023, 109557448737, 113953145038, 392618901551, 11047010324, 57625739418, 67985801330, 82869747891, 225923301405, 315267940664, 372458848455, 469977923937, 353757364455, 515666018499, 52339736727, 122436321420, 520143372369, 372584612043, 449535868948, 109270990998, 122392019035, 400303783965, 77484982444, 261615583260, 28819456127, 45675249684, 128659947708, 338617106727, 395338186899, 30635196439, 345317965945, 501992587625, 502556917913, 117136228560, 187045183511, 24565055611, 158288183439, 375957946391, 513208614941, 204529401884, 426753916996, 157343350997, 431016444022, 346771423556, 419379806402, 422635766000, 13165002864, 130590900439, 296874803507, 109738459337, 410154959192, 535420600693, 306004099101, 16915759218, 475050606931, 23054647325, 515339124759, 531002032264]
  | 6 => [227623305236, 462030569723, 149944664287, 471965827415, 551664025977, 456287911965, 467717259506, 177491345510, 275430965543, 468431077385, 169828942069, 199117701187, 254957125656, 354237546516, 386943811604, 79130198189, 331275239522, 365715062986, 462312898569, 487433371668, 490640375837, 541868556409, 72292761770, 232480309276, 407395631365, 165735432212, 112826253517, 499037700327, 552092368925, 390461784145, 441671549067, 119193600209, 157590880442, 33130217501, 137958457367, 402945212561, 56566677547, 326019448957, 189540204573, 195427500061, 300825378845, 538308575367, 199972093981, 229211046130, 283118665734, 551342178460, 30479351837, 40158691356, 181659435156, 183331848221, 142196998369, 190766317678, 449120501992, 473979420701, 23202955293, 522964959601, 393298116818, 92769026146, 449931051161, 515735421271, 96609763357, 508197404949, 544467910799, 102708543682]
  | 7 => [37163827337, 278732537982, 355503636808, 366481768477, 517697765742, 46175682704, 22163161208, 84514111517, 133640749274, 183440244827, 354072133790, 548907254134, 69088313507, 253218914372, 71830077608, 195231678633, 224110182678, 333227098413, 238561263636, 94404739258, 165215141917, 23168286744, 261942411562, 65440186397, 134227951645, 230326141019, 356309664050, 542871650679, 108443861021, 442587807889, 74642292907, 238454243614, 133644288029, 224348537111, 70054182936, 503440670915, 66397405213, 94202495005, 153206521884, 244533035157, 398423425212, 398675542045, 459669504239, 282315850034, 408665719106, 12948144212, 59350843548, 29424746624, 174885699678, 180609679480, 3118399593, 128619446468, 525836943545]
  | _ => []
def S127_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L6_g0 (c % 8)
  | 1 => S127_cpT_L6_g1 (c % 8)
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [52729807247, 83999916061, 44469387407, 94087086232, 182304047133, 157989142649, 31937528147, 158740709542, 90527498672, 189335535645, 30837178616, 8521777423, 190326964507, 209363533974, 74960535935, 79158771741, 12920619421, 28108718373, 50619941302, 184834851228, 34749153641, 69549162640, 97946304541, 179458343207, 177433084139, 38155977119, 72530657750, 193370849786, 67903226100, 89124110797, 119946805738, 176877077033, 39024590871, 94829740061, 94904057885, 111617638683, 27540783133, 188763799956, 151154262148, 36140875920, 17129144591, 157031662047, 160366067741, 186402341278, 192862683377, 78419591295, 81553391881, 192488669213, 13950779796, 49742217636, 87711744271, 28227404202, 129954218013, 175892922530, 65723760761, 83321618721, 168022769868, 121088508066, 139925979615, 105143992603, 175828304268, 19468779798, 17564303526, 42398253438]
  | 1 => [9933029782, 81709367537, 92117860502, 126664900953, 160055427339, 167306395677, 26006913404, 136083734672, 146331796015, 43290460304, 80537190429, 127676383615, 173821133222, 201951871005, 118730260861, 192274039025, 193020297245, 104528609751, 161484308813, 209403576897, 46784643234, 57065537686, 35164389586, 114231214542, 193087209604, 19511968177, 47163310543, 55866687517, 118232908168, 31938248932, 41795846288, 70181126173, 92442591458, 92990210566, 93273784383, 60033991071, 144775446741, 64459047273, 39300235733, 1453981987, 17128620440, 108799918484, 57607782685, 74261594499, 77009059869, 119102308863, 167594688532, 55517511970, 120029577678, 105464463389, 163837378963, 46235844637, 198187810845, 33939980569, 36143366607, 148933313007, 40032206969, 130067399208, 131640656089, 149379023258, 41279160653, 62595465724, 117448310934, 127484756224]
  | 2 => [46557626851, 164036870566, 172240601449, 178832605672, 84375110097, 86039331304, 195765535053, 56441373174, 118160032067, 16746938397, 89533514131, 160864665629, 87460872427, 95221186723, 182604988445, 65872789670, 98615558173, 116892565730, 156958458082, 41718120477, 194706735413, 109557514269, 168699036009, 170885251265, 86417867144, 109781385366, 197369594404, 126678859908, 128645136695, 178625511955, 18589548809, 79517450269, 170353557644, 7430275101, 11435508045, 19121308071, 40223506499, 111758541215, 142972551510, 48504242603, 5739250025, 171102699647, 207102673207, 39312621592, 113713741982, 13228769563, 43228069908, 91598094365, 103199539212, 173461340621, 82853364004, 124290990250, 145830838516, 59200241900, 181850538192, 31819235784, 89691848993, 90983629081, 138987634820, 142847442964, 193480884609, 86363799710, 111983198754, 186129908096]
  | 3 => [105629614561, 68805328925, 127892521458, 157877075997, 190387323128, 208036298764, 25450643688, 27165720596, 186024788401, 18843238532, 71068090651, 163331506690, 171592778120, 13137674410, 53466104286, 25995640861, 155276804572, 192479363504, 138013573675, 51241222602, 104164950159, 180757135743, 3220439217, 189376692388, 85307031796, 134843072737, 9502458261, 42772070689, 134134169883, 145912823948, 43595596195, 126165451302, 138870849729, 167087768067, 57463800218, 107406950761, 131442606502, 60773302675, 79399551502, 125186998654, 129112670606, 148270678186, 177021256196, 25189745085, 25666388257, 42003529911, 68412637657, 8275952008, 70382584190, 22488023275, 35089219926, 96248987937, 117290500125, 155664908852, 13969916048, 17461019043, 10198122829, 99344973853, 135199457824, 30491672742, 8191148258, 69171544093, 85377810542, 31631016265]
  | 4 => [109291176335, 36320772488, 114573377685, 101726618070, 114363335088, 197248352662, 170262790635, 101363417520, 110384185705, 182789537962, 5160763421, 128055902444, 13791855008, 57045090333, 186283721130, 201345990800, 46200848865, 169319399851, 52031520797, 206884634767, 43635376518, 195365765140, 21146370485, 163222913232, 202599366685, 25136136605, 31312314822, 156267839838, 162862137494, 20967457101, 158447567236, 60725985757, 155827962162, 189448257842, 41191407966, 159179538831, 108419481629, 50606637441, 71028638025, 27965915526, 96157696384, 147167379682, 44799230114, 84212449309, 130375680553, 196075717136, 82206327226, 155151958579, 183671586982, 26715160824, 113406574621, 132048093572, 172493766958, 99424206975, 11639848989, 162088353931, 35051995401, 170429514009, 88841912703, 190219485428, 69055938788, 99080732865, 140667453469, 100154278178]
  | 5 => [179844743396, 36014063966, 19222364281, 30390616516, 28811526276, 115776159940, 162353709416, 199773651011, 63779308030, 65202487705, 181116993780, 97350189379, 10398073241, 44797133013, 70999146516, 98388672684, 91596194306, 108819513748, 118462677162, 56329568276, 94457430489, 174802600172, 99080142877, 82288443421, 87548101011, 93456695339, 175759491100, 35745300730, 43132322269, 124293349602, 25393299903, 39019544681, 78993424505, 89046712598, 116593262953, 131035234575, 146585813124, 36697997700, 98209497231, 131742892325, 67535569413, 185069207581, 56862507348, 124910567453, 202697343337, 8611234194, 97215447060, 158321672699, 46503559471, 83934052706, 51643482233, 52067041309, 23506780453, 53257896221, 95787221325, 9016115490, 164095721668, 179371835791, 58963066909, 181437530140, 75618976122, 98723954948, 151686414365, 174245937181]
  | 6 => [175299231773, 54209478866, 70946914454, 80983359744, 112812556578, 34601107606, 65553956893, 37873713617, 46370193890, 86057222173, 100484382749, 158853300557, 839975105, 75913560587, 122333495476, 144784687133, 114363269149, 32787136906, 94649909504, 136103591965, 19371393190, 156179759606, 175244771357, 208778166555, 98159100066, 23461888443, 57782567218, 1513881928, 44101664911, 57662374177, 80177463428, 129102315549, 182038167787, 56720556502, 91735392361, 153249382947, 50540773533, 138010558604, 43515970010, 136829338012, 184458740005, 130078081167, 148126826516, 125827743773, 139978998195, 169666674932, 27386249348, 96580600224, 207073771982, 141765509149, 41776185760, 98345615639, 8025866410, 97578582045, 8763342877, 93171089552, 93625843855, 108302827549, 71606468879, 152466555042, 12758679964, 20657537167, 67093070211, 56771412138]
  | 7 => [139340349633, 185303433507, 199871824342, 10880090347, 135274627468, 209220337693, 140907970963, 79523807759, 199840432575, 602079571, 75390517770, 1157628287, 87896687078, 156383772799, 62200348834, 79326872031, 126889689117, 71059570717, 164666212818, 100221452316, 173337346077, 59293696121, 88718508566, 206417494176, 112876061216, 125633757377, 59878015481, 65628078592, 14419362002, 95903023515, 177365385472, 13081313694, 80401662297, 85798617117, 184298308010, 96668287005, 158842290558, 171189993501, 181748367742, 85063893443, 162193145885, 194753659453, 493551997, 37805752464, 194602139913, 66627567645, 81736630498, 117036155132, 181526921487, 122359775492, 134069486061, 137216196740, 151784587293, 179110674461, 25333137679, 67238691166, 78685602174, 137341501675, 143325200564, 188699836432, 138417275063, 155816821149, 193048740179, 23881187710]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [123710079426, 152625938495, 183575380161, 19746259378, 137476964906, 158319444534, 60448702896, 42232709465, 124662055105, 14767161493, 60394701028, 78608924701, 101691949594, 110237909236, 206625374378, 38225707435, 85994373524, 125292249215, 159547195789, 38876414062, 32259309597, 107970035991, 189685825556, 24062328852, 63244599504, 68071981205, 150252159005, 180721025289, 200781005374, 205127850, 87062675747, 82812338196, 194222686237, 117356757227, 3408855332, 63494422754, 173221281821, 146169397495, 77528826189, 171470815412, 54162883012, 130033647645, 207356166543, 35294019867, 139572478241, 192728072212, 136244428958, 185398264270, 46421311892, 100278534276, 171174854813, 131129212995, 144816144489, 7051477389, 24490279356, 62494343330, 109181206671, 155883929988, 193029799965, 82750996509, 129558118813, 44600132057, 26191528219, 152986779884]
  | 1 => [3275882886, 133052301711, 157608837252, 204715458589, 73152135197, 9957212567, 103684636999, 194922348976, 62746722447, 142134345757, 112329687290, 38975438980, 127417188685, 179957137437, 31260017000, 102537167264, 205053034673, 6303580340, 30833639545, 100734468633, 146420727837, 47453176190, 158736515276, 55224631757, 142884667412, 204391252544, 40468742164, 5994709375, 53652881698, 81778835605, 92395864375, 208071426077, 9656008720, 121763856793, 118293266905, 125599875101, 125623009506, 142148501653, 204368576932, 1176371229, 7549681693, 70708101636, 200154350075, 44956778722, 64725319924, 15415706015, 118960750742, 28959113245, 112130916737, 184934728009, 146166055377, 24497750036, 36872519860, 70574211453, 126570529174, 26629374400, 102070222915, 111918645414, 115901005853, 166961021108, 111954231727, 14469693801, 57370345676, 79860793872]
  | 2 => [105112994253, 170432790649, 7977173059, 103797227663, 139146756125, 6743785616, 65093370179, 112629711089, 114132648286, 80143712545, 87544037659, 158514413700, 171652219289, 74341351850, 108108972535, 127335399659, 164041916445, 165785108509, 186820460573, 7948861469, 5565644829, 53636431999, 74859610232, 1847067009, 19116589486, 24256118977, 171425005910, 506069135, 96620773772, 204656410893, 50298552349, 81324409362, 202806067671, 52222558468, 170934992925, 106741301380, 7188906382, 14741209371, 42308075870, 73402482920, 150610116891, 180812316907, 190773789105, 72151728489, 52900921449, 147609485645, 182409560281, 104292090255, 145624269093, 172631458206, 148229324996, 156034531545, 197058494596, 204097716305, 131085172964, 158808539165, 22956605583, 13950714264, 73669083165, 153794970019, 196257644948, 40000684242, 81304616989, 49492656616]
  | 3 => [163745300509, 193878491165, 94782095389, 150902211060, 45171540257, 51222085764, 54294872093, 90743570861, 123628028227, 13712425287, 66171109889, 82600919069, 153141969312, 52582678772, 59531985046, 80368173316, 146954518685, 110907163007, 125505962313, 171176296798, 49404313762, 93477601715, 197921145407, 82996298191, 90928906260, 171574690095, 204677972413, 10429530441, 160308461597, 143516762141, 47058387384, 125305291213, 58976240026, 65204322815, 101804671359, 43340792220, 189258268756, 191844516249, 86036185250, 159502369327, 55366778998, 138927341846, 192795443542, 148090126479, 158547902647, 15943401895, 20793524659, 31990677664, 60296724640, 68318855671, 198353617308, 5252186141, 25938100452, 98529902621, 142593622397, 108843696157, 126835949597, 22894477544, 174638301327, 181458043241, 201567043613, 37363187947, 66234352035, 94529585284]
  | 4 => [83859603767, 96464666903, 99963699591, 130863988992, 192316768667, 197749440644, 32404144516, 34798829778, 35942760477, 39297220637, 63411585533, 180061143401, 44476924068, 48886382621, 68683759901, 112340894078, 135246971262, 81423958273, 110730150037, 153279922737, 194147713476, 88657559581, 104836759833, 27469545876, 90840105195, 161082311044, 113456709884, 60639609212, 5835194748, 153362956669, 51766689812, 98558542205, 107543003425, 18846777760, 45621772468, 131066888591, 150266380719, 105104212509, 147048759466, 148367147240, 76926747145, 124054470791, 153879708210, 173104824513, 20830421428, 39594164513, 103939113385, 189859627443, 49928995306, 185135333758, 202015309934, 113553768837, 181069807644, 20760494469, 51238338954, 92293890308, 140734234644, 205509493118, 1273037106, 16993026208, 90354352511, 93529899201, 24254677373, 33336721437]
  | 5 => [83532251165, 93071081761, 157003874665, 19653787929, 60760719595, 146242863274, 151128900049, 75517853725, 124617425185, 158596989346, 7500202345, 39982530991, 71181860893, 12351373451, 13430292895, 151596695580, 15895167398, 189003792533, 29580919087, 19008258477, 143516827780, 175593816397, 29331882437, 38541000862, 105519513629, 112920625181, 22801154409, 101750276343, 158214062109, 205270811056, 150102081564, 189157408797, 4277534877, 44283527491, 128079298980, 112959947217, 168289501631, 190589042823, 9254994191, 25621561373, 97795768455, 133455740957, 71225704700, 182506750095, 70284476445, 101289951565, 951779710, 73724985373, 84491895317, 119440080925, 86514925839, 110371995677, 137764929729, 93258121359, 123606204818, 146098749636, 193703510178, 103954186634, 48537927823, 1876754582, 126673093066, 89251053918, 208094036429, 72459354262]
  | 6 => [182109995147, 1276444999, 153289621965, 99664658897, 180493680806, 77457064094, 110275330276, 205327630718, 60494774301, 65417248934, 67619717542, 152744034333, 30925586815, 168284848375, 57617351126, 75491574007, 99853729820, 133491130792, 184426758543, 197439390207, 42237952467, 78985757133, 124015346162, 112013017220, 142030799295, 88067801248, 114910364031, 140319064093, 51315867865, 131177054323, 145524982169, 195627647518, 168774467613, 76796526621, 161825423389, 164434608157, 34185019687, 154607026586, 11970478198, 196557209629, 17745314218, 35897606276, 39415120342, 60239904900, 134022758683, 139980964262, 160613859460, 11470832027, 36252024984, 93900177911, 196913332459, 25194201530, 54327509491, 137975234921, 106952982805, 34276245567, 182858154376, 191954289028, 195492905196, 199667613866, 204027068580, 62777065765, 119904338052, 151535354390]
  | 7 => [43325653295, 72226701444, 107293573662, 132223533321, 26735935517, 38622790098, 125389832503, 140869108066, 6470303888, 36006789355, 37628870685, 125907304909, 153831800861, 154199327280, 13030588566, 90187431965, 161713291603, 170843635916, 89587449885, 111718564139, 145586848123, 24080351261, 97015365661, 178257788957, 125470769181, 49143939433, 67259924892, 108067029113, 151950852163, 153001853430, 194927329446, 19322765744, 37842780189, 73640706346, 139812339995, 50559975620, 50626167093, 144273047714, 168105410902, 80094233100, 165960810767, 173408911530, 129578303946, 157034938762, 40338063834, 196505567535, 34396897668, 111326855577, 176903094688, 77541736692, 138764091618, 166488768756, 68799562078, 171133108484, 203895865806, 181772615812, 185985138717, 46779924964, 50386698383, 52269416477, 155271430619, 165370528131, 124548481412, 168616591662]
  | _ => []
def S127_cpT_L7_g2 : Nat → List Nat
  | 0 => [100633346077, 203524079998, 141955498518, 151248044164, 184918147460, 22269264253, 201474769406, 112759734581, 205560676484, 19172688303, 89663012887, 95898239172, 103863615517, 160783466836, 117200978300, 167934427653, 74966171753, 98412003838, 68260462724, 187021918611, 89881313490, 102200967529, 178624004125, 184047370650, 77624049975, 125658726557, 188213166198, 208088072335, 16695558425, 95052169505, 104175501341, 116051739137, 158983193143, 92150104196, 109698155040, 156930736157, 209237639404, 44097733053, 98580627817, 14034075913, 21927428536, 65863680105, 108138594723, 195372122635, 110813053077, 16521232554, 102038110237, 143358230963, 203393073561, 98630238237, 155513913454, 168537423901, 11547836694, 46325891238, 51806011885, 76461244445, 180839711081, 203540856861, 30509826489, 99304538445, 159008096638, 56176280053, 173131431964, 118023717298]
  | 1 => [175432531997, 191282872452, 168090140701, 93817339933, 113044619396, 104627503569, 74373464185, 107060003060, 144467100110, 73301360669, 82164515347, 136662221017, 181089796615, 129186267268, 197603099198, 137924837737, 65119715722, 116525433335, 139629232533, 82770657603, 140414419273, 66458550737, 33255064011, 42067034403, 73651978680, 77000344013, 143539569049, 175323808168, 19130024360, 49872896023, 158227300381, 39430062109, 75629134205, 132068475200, 61113630749, 90829750421, 149808873708, 191740903556, 57842991562, 66870510082, 88169840897, 41931374953, 23208788410, 34732441836, 51851427869, 54413361257, 45473137030, 63773933796, 162516107434, 173870809246, 147136708901, 187281637756, 13993377821, 19637927979, 54867132560, 43868946636, 151930339795, 120059265053, 123287961881, 163938042049, 201213346368, 120847204580, 42053599261, 59075592521]
  | 2 => [67706683785, 203323539968, 146028298269, 206546862109, 67530195460, 93967024157, 138850337071, 207070363919, 14706409577, 132236050460, 170276946084, 82704007211, 103700431270, 114323030473, 115782844566, 122273071133, 152664408397, 32412991517, 51764461960, 135671972239, 29555097629, 159526552014, 174498054433, 121062490141, 168501313548, 37978636317, 73124479211, 201477324828, 40082604061, 42821419249, 49759519149, 79461548061, 114112462980, 205171065015, 203545968931, 17402626460, 46765703518, 65295810786, 26632519940, 57595724137, 53850144911, 136356757896, 161490076135, 197530484886, 104736490012, 41318285651, 75502190787, 127308202535, 176769663259, 40217936120, 142527627293, 72858403243, 25391333822, 93356229030, 167002112183, 174917681568, 18053988779, 24519442461, 92392653228, 169422684416, 207031960094, 101981814916, 130360213965, 176003809561]
  | 3 => [11563303195, 152054923667, 189137747997, 111912747393, 128979107869, 91095761308, 196899439001, 33049215364, 43963515147, 87707943205, 99085451643, 82983387217, 76473958429, 78969372701, 124726608004, 148425932966, 202624663581, 106130768257, 171692720157, 180544405674, 186286473769, 18476499088, 149734359068, 69127176604, 78119305741, 107100438548, 73431711773, 110848180388, 140712214660, 56354078870, 207117353104, 191737954866, 181057683571, 33106952649, 148076233166, 163531456851, 26438926468, 75133157497, 81542578260, 195251077259, 27599569257, 61851107446, 185029427550, 48170205327, 55798333850, 100216078356, 164743217435, 62915084317, 157022683518, 4197187777, 31193825438, 29732896797, 52378141144, 145834049565, 137943253283, 89179750636, 162187771933, 179875414180, 10834739491, 21759066244, 47800582630, 182104162569, 126801281441, 195672408093]
  | 4 => [16827220394, 61860676091, 40357069050, 29744562607, 123704705473, 139007426692, 156214952479, 208395632669, 20323500419, 81465704809, 2240348521, 45648707716, 73153118728, 126305304753, 128590479821, 22111125644, 35246637417, 75454218263, 203712430109, 3367043268, 41926983908, 55536713757, 99846455646, 114635964697, 182260138556, 52128841757, 139468079133, 207125414123, 69992579590, 127657443357, 137467920820, 184083218692, 208978248090, 140962103676, 144781475972, 39967981956, 73942696334, 199629013257, 200066728063, 53959786993, 150044147817, 180993261597, 161760674153, 64742096925, 89132433864, 165945409959, 88647467470, 73748840969, 131922788612, 64960725408, 50868978087, 183343317406, 62054989853, 35773743502, 118203089023, 16746545172, 18945343842, 84901167583, 190347345949, 87176446335, 18751160545, 18835701937, 64463241451, 82677465117]
  | 5 => [192353468828, 109713949095, 138621288991, 155136557345, 189856284692, 191231295696, 1938686247, 10073538968, 47154528741, 80401007098, 86982132195, 110628831425, 8745254941, 146415353885, 171892474217, 190467998081, 61249093767, 108758302934, 19272761373, 82615402525, 144038166889, 175539355805, 20080951489, 92185756147, 164657562092, 44184043919, 74245668893, 113545707663, 173694910493, 39750795490, 62119280868, 62923079842, 208129163646, 131268988, 106290020381, 141859160544, 198059229572, 61428465942, 83147030557, 82692604031, 7931232606, 167904346546, 186728120744, 110398996765, 100368056591, 103567655203, 180541260178, 184025677853, 170903208080, 182616719748, 191302533259, 200755642397, 201107046909, 2689204612, 61229957578, 69281448086, 167688405560, 5263065480, 25651773584, 27249082818, 135831945527, 140916032045, 68267803012, 10289545337]
  | 6 => [107087986971, 6815351074, 64777093286, 123954135189, 207720349839, 24157159568, 27747680639, 105671950739, 2134376834, 74776642055, 103909622093, 137169338649, 39060046291, 50285183399, 129419772331, 47699197981, 179484491881, 29025042658, 62393287095, 73355624708, 84720615453, 170692903337, 173116293507, 73663709213, 203270586397, 191271534937, 58218512404, 61438886101, 122921287936, 174501331204, 193873117213, 15185084687, 24748294276, 68400644584, 30559174685, 185412288639, 140710379669, 208131588279, 121968460020, 129923350988, 93472227357, 132523950505, 137981919711, 40733900932, 80979624371, 179308134827, 81605427661, 151323017626, 19103875484, 95016910877, 137668133034, 63874007069, 78225211524, 167691813403, 104747761808, 148144652697, 6493569420, 94558486925, 114336923676, 117492940966, 91934228509, 151021421104, 9852682390, 21370634678]
  | 7 => [103796965804, 208166256724, 17663197341, 162877079581, 48003809476, 38564266065, 73160065408, 103693353467, 167813840925, 101310922781, 136862236842, 163273376004, 15669920129, 41458597917, 94034526709, 294322291, 8039694479, 16413687837, 30976049551, 105806627220, 162063515768, 178301305057, 2640445610, 90718535709, 96888226142, 138976690556, 159281119353, 42306961884, 152699339094, 76916326924, 155537637503, 193327661359, 152116527576, 144908026084, 14963900714, 47409332650, 78251229487, 173476479172, 90103611620, 190818287644, 67147989507, 96436420868, 152270012885, 88801149209, 109457244543, 119773134877, 120126505496, 176874521017, 66362015991, 66632155530, 12217155966, 51910279662, 206179139613, 127001821674, 166800195613, 144063594752, 199500431787, 105098838097, 121359237646, 12305563729, 34533474665, 66049081622, 202422157738, 37490720797]
  | _ => []
def S127_cpT_L7_g3 : Nat → List Nat
  | 0 => [120763646062, 159965184140, 15799746788, 201109602332, 130214068253, 7831093647, 16003825993, 136140554367, 34624176356, 119577837818, 46066696671, 106185818261, 68357128336, 128020775367, 134491865117, 36472684714, 54441214452, 123312341021, 52896727529, 84087931350, 108905300257, 153281167720, 149359755699, 151591321629, 48574300617, 75263640026, 165150851242, 78636515673, 82987581897, 8424522039, 201414344948, 91860566281, 131423207508, 131962372450, 93270573535, 75529847275, 135922975152, 159731417117, 8353022353, 205010174410, 207249342493, 170573693094, 53997535730, 47703130451, 207874621620, 9982837075, 72153497727, 99891871887, 140736922074, 147721355603, 5341577245, 192336560508, 7203389834, 196237000733, 203480629598, 164806131862, 200091762721, 71262535830, 101892620700, 138087235840, 206095581727, 23722328353, 131346334057, 197300584838]
  | 1 => [47088206236, 121808486727, 149933654148, 161627767166, 71991754892, 123804778525, 125334847511, 1424753024, 6939607172, 91188167050, 108560252957, 146929025272, 54935814372, 154267550025, 105417343005, 3502702983, 102009471005, 194739044496, 26525041001, 62083432836, 78749106316, 184945148064, 15952118184, 8038056079, 26933919876, 55378903220, 179198230557, 29019734396, 106419978269, 28356051140, 112248357285, 133090836944, 68341596189, 137524281373, 30253515102, 130494038468, 137132900740, 3608412552, 75195940893, 15037300803, 74353016861, 111714107569, 134042812609, 173743079827, 8350531984, 51235455081, 175945417092, 139446386717, 143958802725, 121852854686, 53805384111, 18275696806, 168083718271, 132698538287, 145420845264, 12789612836, 54322135321, 75220451738, 149142241665, 159491621145, 64528777609, 69084578121, 88407802026, 164706123857]
  | 2 => [114343870699, 204244386214, 13996195992, 39014957362, 205017186593, 27646820548, 38219218973, 111758409969, 179308659259, 47808380957, 76174589981, 80501080093, 164462919700, 163176054904, 198778356045, 5330501776, 62614929526, 36598120900, 56285462983, 78658470054, 171255726100, 136277262365, 204415369321, 5517148309, 149686714756, 133220467238, 125681008758, 11278025114, 13229162628, 79937733030, 111317483739, 153180897707, 7140606122, 162262941725, 43937956201, 70991544486, 203854053918, 136588361877, 144168321217, 186329072130, 208215801999, 209077600585, 196022829226, 39496712354, 110477181289, 161721876607, 76857606579, 176473768214, 72231289217, 74738827288, 194497806365, 84530037029, 184397201625, 26476282026, 29996482910, 51076268393, 73472540964, 116771979524, 150708420758, 16191783190, 62500110596, 86733357446, 128625148335, 13814333668]
  | 3 => [128370147877, 164478255300, 176749085182, 59305230740, 91818033649, 134513230185, 167329595421, 20893991262, 207427207641, 159822643396, 180308148760, 156315353155, 185015599446, 201469395172, 118819258639, 159234588953, 192063013413, 44085281246, 84860666147, 145488675230, 188560048690, 122119651713, 148690501652, 71328465322, 144898326990, 208597745796, 28083814549, 119384506674, 145531076729, 78425686242, 89884918038, 108099141652, 208082698269, 132652138658, 185913704597, 161565311259, 84212187392, 101727141917, 138762780937, 150132097305, 183272472865, 54751199375, 161516683468, 161940242461, 194450489373, 202455646366, 38465437866, 46488879387, 58617495954, 206668169656, 19050528797, 74262249582, 109112197609, 60448440700, 86001844460, 209255268518, 86397157768, 33248182528, 49381441746, 159339971042, 31592743304, 179350733161, 203259248683, 82665603604]
  | 4 => [166723780996, 175427158045, 188986687658, 14767292834, 45301628957, 100921246132, 112505585785, 164375429149, 207633645860, 68388979167, 76964168084, 202921738383, 124211626369, 172178276484, 46587969915, 104378204353, 149190738319, 90161545348, 41311535133, 171535106319, 151519494435, 193862369401, 141004702166, 31723422084, 81703075984, 61357555741, 145665032749, 205800341914, 33599914445, 153842090192, 165637455901, 191703286154, 90723910042, 9443672414, 60540780707, 120896487567, 124072296614, 192022708535, 142311948673, 33112129565, 49955340420, 67174203620, 111919432093, 35056779531, 85469561294, 118636544029, 201311518872, 4238213364, 75938856980, 86776873470, 158453989788, 33117307338, 190359077399, 82074009852, 189673505129, 24761139350, 67313074390, 91585839360, 117113159940, 186445463778, 188360294922, 32275235048, 48997335069, 117424324770]
  | 5 => [138681778457, 146203148708, 148613234881, 77303382045, 31093620748, 85546565993, 137910550557, 47045279859, 111929327909, 2192638015, 115929710870, 123960295453, 148237648016, 149363753425, 87371350045, 91357249825, 178597855744, 199854456861, 173876969960, 180094697501, 208342352284, 178235441181, 207633187158, 11957305483, 172869222532, 89007849971, 186089275507, 206541488157, 80326361117, 208236118319, 2512388253, 114484969849, 14365556971, 22479896836, 65147044221, 45585137693, 173364478180, 96479871511, 151195484587, 34964963790, 37458280852, 188964602139, 59029455327, 7534411805, 183550214568, 67842474219, 120954028580, 122102022527, 28992012740, 56058249236, 146115133998, 169234530873, 33999683613, 207688040966, 127356502305, 12658475311, 64823230604, 24158798236, 123412283915, 132023779356, 32157073574, 192375423108, 79253012761, 102628917787]
  | 6 => [28946661661, 55757177192, 71598735879, 99515171170, 192741310814, 209115021508, 142182318413, 144174415901, 159482839068, 97931821218, 107768971606, 137460056508, 49709514781, 47874638235, 107373985936, 116924678173, 158123229595, 163237789725, 40306737388, 118756933752, 192129401097, 21471166890, 128629735564, 27156938772, 85699133794, 157984752152, 177123885076, 57918685327, 169345679930, 2281439261, 88232362177, 36916428829, 140706840780, 158288576682, 99095937259, 135220035733, 149005140400, 80976085136, 88625644032, 14804976035, 89128632349, 104207024278, 163526082580, 177856053391, 192493977629, 23985848464, 30658134045, 135821590772, 42167238962, 47530180962, 129959526593, 180072349985, 191540756751, 22393586025, 57650577812, 34622931087, 69170692456, 151440064738, 164887003165, 180827259076, 10978459677, 106775183776, 137813360942, 170296279425]
  | 7 => [83067142541, 93042901021, 95164301738, 47579136479, 80671211805, 111563047172, 124967125015, 100619059628, 52372767215, 179027050958, 192662274077, 14620623159, 20501692445, 39880163667, 44194398486, 185291505784, 204555354539, 92498231416, 83392266468, 88099848221, 162096349316, 28799991943, 63476334903, 95992414593, 99029680249, 50231968166, 50769166802, 73195717034, 90856620533, 105074458653, 50807701532, 87132799005, 103280935415, 63708266668, 175860482574, 80396878353, 138903945638, 40393113981, 107655332092, 142958526856, 178570461420, 50638618868, 63922962730, 206595424371, 100723720358, 108985909670, 18097045903, 132700635407, 38209585479, 174194557121, 192154829236, 39895761288, 104284618772, 148938621400, 98555986456, 120222384516, 80009887876, 27750629827, 38921503081, 85623243033, 91621228710, 133957026131, 55559258338, 63454249354]
  | _ => []
def S127_cpT_L7_g4 : Nat → List Nat
  | 0 => [69195005981, 86573435, 53863776464, 123823915498, 184376623214, 49739202589, 166256312349, 203713348013, 3121807749, 173915701483, 168035680791, 184078565801, 18658230421, 66072412438, 127773245894, 136613986694, 117428388173, 135755268322, 61661512184, 204979634564, 93387489516, 128725221405, 45995524331, 118704505121, 15109456292, 23582474269, 99800383631, 174455062819, 26171605422, 49718821353, 72135147549, 141260161186, 25071255991, 60901032186, 189400744419, 193238466820, 118568976931, 21597782297, 81820713201, 161312276877, 80157081735, 139765547286, 194646376587, 203248893981, 18419417316, 31020614054, 34095563017, 61650174244, 92180381977, 135571571033, 208276292137, 41469411728, 49121394924, 167162085737, 92568879356, 131130851809, 188643410185, 27984593113, 72890908804, 95124193741, 8663335304, 94567006237, 3570991314, 72398012565]
  | 1 => [87417815069, 102862356945, 156892397720, 64624918776, 144886792405, 123143324045, 132767678613, 161663418777, 147144245808, 176381362685, 178720932228, 52011401595, 177412112845, 4025483658, 126367826052, 182215115164, 22671524281, 80170909862, 80821616784, 84469547519, 184009032083, 204600312016, 134514803038, 140439323028, 191297159188, 150483894301, 198530760733, 27243708865, 75108712591, 85634908564, 96114835485, 119207625065, 146925486610, 57852887287, 69856461060, 85115666582, 604569629, 56657379796, 138800005149, 177026564613, 154082738404, 85268693301, 124392112575, 176473768219, 194173075599, 100630135049, 208431743407, 7836860681, 39906705880, 163186933904, 18789761452, 66187821291, 80143843357, 11331043732, 113741136301, 148030619677, 176958210076, 82081022409, 20413087773, 53797781942, 108690866243, 130633695384, 202127769770, 1472266476]
  | 2 => [22391947505, 32525779332, 110313013706, 136598847517, 172374491659, 44955992196, 113945936260, 143209922589, 1179254813, 148847526038, 182251815273, 187677671556, 129520632111, 156313714969, 52876738816, 85458026709, 154931495138, 3414032519, 145628004617, 176130753083, 11624382724, 14666170612, 53936652784, 6202917259, 113140040068, 141237879073, 172840976816, 193041531296, 39063716308, 197136089231, 20742144166, 60603629847, 94007001473, 113422500129, 203405918391, 69524848802, 126003184142, 161091551261, 194262008222, 201237463145, 34474688656, 77732249629, 44063850931, 104726921472, 130042561062, 136754954269, 197941657629, 86161031273, 86409150973, 36019372225, 104320008481, 175984738831, 178884378917, 18235457565, 192990937574, 155770224810, 45398163936, 46541504541, 25131155866, 42301587931, 97540767773, 57415041053, 38639370361, 90554237310]
  | 3 => [123603648541, 23172415914, 50910199991, 138464395293, 171086709241, 199696318990, 152111153647, 165257478287, 184621400503, 59438923897, 205430325816, 30044913908, 80983687197, 158978933130, 186600128841, 131052208375, 125192241701, 173707034884, 185074515997, 108125815241, 115885867152, 124915875869, 125384720554, 155800568235, 158749229200, 46472167604, 88640127473, 129359086094, 175146533246, 89468961150, 96457130376, 111619998239, 138207232235, 144058220564, 9210954131, 15119548749, 42632806484, 98399027363, 120363942293, 121759137821, 54222323878, 99590144029, 140553814572, 168110588298, 120702042141, 78532182045, 157254615184, 12369788957, 49853432079, 94277009801, 131413705065, 12108234895, 31109677359, 135039484100, 138986324200, 45119832230, 3216179590, 77008011547, 167128793252, 125229662433, 137875226734, 3237806109, 116851147174, 157343088919]
  | 4 => [163225469307, 148976566507, 29428678814, 51053199389, 147366871425, 21315191209, 33462354380, 94172152043, 102333481258, 166719652232, 50804163051, 203747098768, 92869689633, 180943061496, 134107365508, 175801696285, 108807455201, 14076346671, 131070362098, 56509268351, 65792245789, 109167378516, 16374104148, 150092972565, 180229702044, 87995056573, 134136004740, 19868287211, 24520491287, 200145568071, 92593783049, 3778019721, 147715981341, 133272895716, 30569726361, 57470484983, 154272792820, 83561611379, 83825525039, 161774895657, 177192173730, 100688330780, 185645007235, 72177549710, 74596941853, 136386379908, 170265608707, 202556768644, 6265766238, 155659862045, 9345630612, 48065609757, 72870461872, 193066959341, 21625700376, 71984939311, 143272706359, 174216315124, 95191826858, 142143455261, 183805476893, 78743732244, 113288151268, 5510005115]
  | 5 => [185465896980, 197000692116, 81688723682, 132142465455, 189863297156, 110027276317, 154765885711, 156927853109, 199452459140, 33669513382, 133023662480, 135503872281, 148227948770, 154529628605, 61736354237, 84834975767, 166537789832, 12747800772, 31672697097, 85261091220, 122242072784, 208405790749, 167106248884, 38614270102, 41255764431, 65230537104, 197021663468, 145663394063, 33440923937, 74312581449, 107972526324, 43352588409, 80837935578, 105278996946, 117345812509, 124343746970, 126764646467, 194302181617, 105961161130, 25996099613, 190379589737, 206298808785, 206988640500, 51156746666, 7583629604, 58678116495, 101529223197, 120968511849, 159445680478, 78135361968, 125371285906, 186199506973, 59004354795, 74122854692, 48520233447, 73463103517, 31559778759, 66151973034, 193264025852, 68700340450, 15209529373, 59447443613, 110488518685, 157130162715]
  | 6 => [204002820125, 102346129558, 158329799219, 61947838880, 72410136605, 121531269149, 175671607598, 76026151125, 87202333074, 136626635043, 205242040486, 122251640996, 24890507293, 120109662611, 150276866343, 146224841163, 60173844509, 97963343901, 58390675745, 122359906665, 55322870122, 62705500564, 168774664276, 6816399372, 76075106585, 101566513324, 23023452322, 99432661135, 110734934561, 179606061226, 58225524992, 136906277167, 167356400038, 87041572887, 109634585119, 31032410564, 25347490119, 134213075215, 104809693595, 168927756713, 70713410053, 176743710948, 56757452829, 182264266781, 72397226344, 92073361535, 15723593741, 57717489929, 154806845976, 13647806809, 104419819746, 194087092356, 60844540289, 44052840830, 138619191446, 90715848848, 125347692971, 18887999631, 94199283741, 131961651657, 139721703568, 182585065616, 189406708211, 15787360677]
  | 7 => [36629840336, 72911814818, 153194922510, 39956120025, 52314505245, 173766738355, 103566868630, 176872161412, 202072784925, 18933940618, 114178523203, 55951556728, 65772323219, 102368018461, 103752925513, 164734239112, 13831438753, 178948669684, 23537516780, 142885912756, 16432038313, 180717748530, 42967564670, 44401230303, 157100540284, 133918687706, 29394731028, 155301249428, 123510390813, 39876624855, 171805769740, 62693179824, 88435327005, 2684813699, 14435025132, 17882874091, 61135716858, 149486502296, 56332582941, 105207890052, 156427223587, 166979567914, 196177559808, 86533537913, 139495997604, 185189662801, 194522120584, 101432230037, 69761761573, 188726837670, 34129051780, 205537935595, 138361110974, 40084766961, 163303129377, 63248269341, 119829234100, 180865204491, 116724072827, 177450647823, 74784309519, 120218255752, 150616736105, 178146574714]
  | _ => []
def S127_cpT_L7_g5 : Nat → List Nat
  | 0 => [23270391837, 87605969028, 129300299805, 132919198088, 156282716310, 77697384665, 128685572474, 154200637729, 162040512969, 101790450014, 116429619229, 11498619222, 44991054127, 153836716494, 158769086729, 203278778912, 19290849309, 192221741123, 28880011293, 98612085121, 65214087553, 93104111778, 20060242355, 32665305428, 169729917326, 177688936759, 36542087197, 42401660957, 57384566980, 100790829239, 86771499236, 123528675639, 133542838416, 140771786781, 170792321194, 179495698461, 96706298288, 189200335108, 185488965764, 58483606008, 94940233757, 193050378585, 54580478280, 99084796258, 28095545373, 81345118456, 89884983428, 43582357914, 99474145412, 142980153732, 37698535453, 51687719404, 208665379145, 52063174939, 83249398025, 137702342913, 7699038370, 22993699246, 59639005354, 159178489885, 142313980074, 2984706284, 140654805546, 161497285174]
  | 1 => [16521232413, 21893349815, 160495370519, 42003464666, 63525879837, 135852982675, 152951062660, 199562887497, 107272864283, 168154169588, 66392490282, 127447924962, 89002475801, 112074358804, 131808362740, 171046338843, 53096808838, 113548984845, 143720382678, 62019207364, 71242744043, 26549027161, 41124954490, 98379825546, 113997840499, 153444352256, 118662627536, 140025069781, 162522530218, 20568277097, 91187970442, 164889755791, 169345941644, 100933828637, 113291624741, 52321255556, 54777282952, 70844416029, 23075881137, 60529312055, 94892916765, 142750318881, 159797412305, 206357397908, 208928948, 124548153373, 203355390499, 135809532293, 182962356742, 76993003686, 180965999131, 26604273967, 44576735705, 22205890942, 96298205594, 152823136383, 156269150416, 82822103432, 93202481540, 111361064989, 194200862900, 201782395258]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | 2 => S127_cpT_L7_g2 (c % 8)
  | 3 => S127_cpT_L7_g3 (c % 8)
  | 4 => S127_cpT_L7_g4 (c % 8)
  | 5 => S127_cpT_L7_g5 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [189949935748, 267707810376, 361105391925, 12319523398, 66916385129, 173247168930, 302168080964, 337699733813, 377053446729, 400569598116, 39770980565, 379597881911, 100778639794, 145290035467, 226354266360, 344448238140, 405870215752, 283736342692, 102697861300, 216340955599, 219542782531, 285348397623, 255094096076, 372974944285, 100686495871, 123762180676, 311620731464, 218780467634, 207076655225, 389875433604, 20879049276, 39725564322, 129306133063, 318606934148, 339312443826, 111166423401, 158273962398, 144478240797, 240838509111, 301342982361, 325372215826, 32854245954, 35154362397, 259541368861, 245391425565, 329679503389, 50290884849, 311164993924, 35090399817, 46680834607, 86021177923, 87793533060, 253418340569, 22189965871, 290322120847, 162529214994, 219053621391, 21693399172, 316594454724, 245325955268, 29256188341, 318484578627, 385367343634, 75524931797]
  | 1 => [385814495445, 395011228080, 161511244341, 309896872354, 1316159973, 54335242807, 326179553717, 406188195961, 80626385152, 269343457667, 372448297173, 385274544308, 216450531449, 147302187581, 153021710468, 202769891449, 271115682005, 356192485955, 79049785476, 220312568293, 366393360640, 61957931172, 106151018676, 188955165247, 383082561565, 88230265303, 94644798025, 310952526224, 366420230173, 376459755724, 143169552413, 148799488361, 161727119774, 276057161936, 357221269813, 187559379065, 90167116343, 79819178447, 393187688580, 183330538031, 239736979577, 368144024135, 126087921834, 263615873145, 280493752898, 96159269451, 145743217225, 7541817508, 69435064878, 214393619013, 217341296669, 193558282269, 239827026176, 241802674749, 347874001028, 14697431307, 321678672042, 386417623400, 97945452573, 349546414664, 63117918642, 220325740976, 292168139112, 394498474556]
  | 2 => [17125802455, 409150751285, 47093055620, 324346053195, 405453013392, 46548713501, 19287900281, 146980012341, 268830704050, 284383576547, 293536202781, 297650159820, 190134092259, 231655473724, 176735650376, 392692040259, 158430527773, 309597438116, 343943544861, 390014107852, 105987703218, 225600537008, 241850187908, 260107600304, 297141862691, 335869772247, 225873363235, 393775284812, 328825831858, 57870123037, 175750054020, 182899507509, 274735497245, 328037630275, 356604314184, 234812932424, 79306424757, 391584350738, 28993650944, 144191520932, 216428446181, 271896150045, 319607603321, 10465509909, 184856478179, 125575168213, 195107815556, 123839316100, 142296875037, 254170693764, 301496074372, 90760675913, 146228379677, 168569208861, 270319550585, 378490257717, 406532849905, 138906239202, 154419265565, 199767622066, 238707343389, 380224930372, 244270301655, 394822156821]
  | 3 => [102469074973, 117414625860, 157713695205, 265136636490, 132599185540, 200688009245, 370451218553, 139301552565, 289015529604, 321165918421, 120524505268, 154444103971, 167221723573, 72522465484, 181186723984, 99034202544, 185570296021, 209995366429, 112761110649, 83287212466, 123716960809, 192706445341, 322747892149, 31134515614, 211415007353, 97457602992, 396278759453, 50144674351, 158322917589, 236762825091, 396755993047, 207362982471, 297226207261, 25354305777, 184941740164, 254324965602, 381161046229, 1768685987, 2972844164, 33521533060, 25647579332, 310928933349, 341584970147, 399189016990, 123590541897, 59090075852, 110608122256, 185261163081, 310797992503, 394562633757, 197672894493, 323049816642, 73238708345, 143095890229, 151312400745, 198563594269, 229112283447, 381453074864, 294240321716, 302745977407, 403764937277, 256949682757, 140773032140, 318119215247]
  | 4 => [320512655779, 752091165, 331482137129, 344391549124, 41303933436, 135581532732, 349313630789, 209664737625, 399450439844, 357521031364, 174508802252, 255933481220, 219105329181, 379787084154, 25701646365, 59681866199, 403297796228, 185773195396, 210256134731, 408057086386, 155439661474, 158394024247, 303867166924, 42005627189, 279570350212, 18245943440, 59895185437, 152045814231, 239797731521, 338440028281, 66602271031, 44777472572, 54882468370, 58318586000, 155035304368, 201735275075, 395850875467, 335042838962, 353984774455, 168223965751, 237596377397, 352153501860, 1801977885, 97922122306, 214383132876, 329750741580, 378425835991, 29212082432, 389360779385, 109843448274, 144350511570, 3540320377, 31821988421, 113894687107, 149116616960, 338913133102, 218532807093, 16202399940, 223800066633, 408227348612, 83016483072, 253220749579, 264801550549, 149425291490]
  | 5 => [251691795005, 28873327151, 224802832413, 132482925128, 195966074909, 273493787087, 308000850383, 159850627313, 270454030724, 47082569757, 145518559669, 239359820343, 319762530474, 343173627933, 354269593770, 354430157188, 226579120693, 199565443555, 265632154184, 191787303125, 270617018800, 308674035855, 408608964729, 309079179385, 40045314180, 108564185449, 206411006330, 277773615657, 334946369732, 351479333448, 203747950621, 336011854397, 211768508580, 179731497443, 100164960473, 382246322308, 65338737001, 127025807524, 387378053333, 115140657267, 315280851065, 353470644732, 153298141655, 172374163941, 369802805826, 69431001475, 287526552022, 186858274845, 270133690946, 298270851602, 347223425609, 12685410468, 211172851844, 399766258244, 404898840937, 269404668338, 301060063555, 329266823746, 324938957091, 69512528004, 122910015701, 263166689861, 15446245405, 102458589213]
  | 6 => [382449025053, 342125511215, 358444368104, 5697634882, 151793500416, 280882708825, 287175868648, 321153794631, 199026016377, 214081732788, 250612810147, 366468268599, 205815742493, 327151452420, 222904909956, 395325603955, 226904310343, 318500765909, 124008727100, 27538096489, 28742058105, 65898873303, 157699146128, 339829850244, 404739981444, 24404689017, 333471481988, 269657833886, 353917403340, 203967889717, 232745533973, 41990685237, 45310411186, 313037488324, 374090956964, 178969706928, 213476770224, 241840226736, 362822238679, 50994479676, 134354633269, 324966809841, 16366567545, 41808101636, 53301936515, 87808999811, 191074402508, 240276537487, 379829813839, 358370508964, 399558639925, 266548871364, 320818053605, 231878033616, 384642843095, 160609534160, 313729679949, 65444970628, 185019465954, 373787197572, 195150283337, 235708940633, 256939196620, 34801320100]
  | 7 => [176375792195, 347595211336, 403062915101, 205131153995, 327584252121, 61073654231, 98041004565, 25880690820, 90189529232, 349303144652, 139031020108, 175847375331, 231315079289, 246179561832, 261863768196, 116461863382, 405138112997, 49834360964, 315493777699, 104701624893, 284335866201, 375250944434, 54178545693, 289602732175, 279470342729, 302986494116, 372983071253, 194101969028, 330604609796, 50676170965, 282014777911, 3513844271, 230200967197, 278896640121, 5626003856, 144145514979, 13099074101, 187765293623, 333788152366, 51894747445, 213459730564, 268351963536, 367397110332, 408933499024, 58453131293, 64134250857, 186358628467, 249769295901, 285586554909, 15238431287, 38003999228, 105637150890, 140144214186, 337590878793, 314620707125, 41510765128, 14436728861, 148202324209, 241729339826, 60690858398, 243341394505, 329740255715, 344895389725, 63175066085]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [185726665141, 31811502284, 247485497653, 84299612740, 89946063248, 234234839607, 334822244784, 13707444345, 231995408597, 369365156272, 260507173448, 379317060162, 136214806837, 270347862499, 377719685538, 112775790621, 192739016847, 57179308153, 121470517391, 313216926277, 373982888184, 291274162308, 153635651613, 110616838727, 175352447261, 216474059330, 52205060533, 188273459441, 248315117695, 331805557045, 177046618239, 388329766941, 98473803989, 196554392022, 88604344898, 115949109719, 210419122432, 247168106628, 301931954205, 373212054085, 332324995637, 110601437545, 48207692341, 144318988544, 158726029842, 31388336437, 231652917778, 294064554197, 395420238258, 73435250717, 113026072836, 191061950493, 201247031883, 247096279331, 256714735748, 275301597717, 343267541406, 394876092548, 251153351215, 189811785843, 345131057717, 165240439375, 303503245893, 135146897996]
  | 1 => [175944237527, 190614601860, 215418077616, 408420745380, 19314114589, 367665545749, 211986022685, 322376368565, 379086373224, 19950928306, 64144015774, 215222517892, 226979086645, 178394365981, 4196401356, 362586833028, 368645112021, 145062232196, 195721232516, 173827883493, 263156203724, 78969700484, 245577744548, 83852787968, 222065328324, 271850078679, 48160113225, 329904030254, 378872856605, 385371734137, 153743262041, 17752654080, 393427222960, 91202585148, 359371571663, 155729264907, 200012005636, 78376272304, 98770682313, 236749717625, 274560450692, 405640315012, 43435753689, 340825014301, 357110382621, 370719064549, 348102656575, 362362569082, 295747519051, 230350717495, 285818421277, 386241462504, 50173903381, 22058172776, 256623051336, 312090755101, 395602755844, 212509786141, 216958238961, 229647385164, 101368398080, 408658182265, 216426742071, 25489703382]
  | 2 => [397120242096, 116479230212, 246307422627, 241054581096, 302462664733, 313719193988, 8355316291, 158854480355, 212014334116, 32379568712, 74559586425, 112956473373, 328030880029, 17875140772, 139228807197, 172795036234, 100495327541, 350717477192, 139020534243, 235796234507, 267590435250, 379710406777, 259675128016, 227852288572, 17870029013, 44713771037, 250371965360, 324851204663, 255112052953, 14299169347, 351123538504, 382712610937, 348586902076, 29596058178, 102184518066, 182758474301, 101206196480, 379429061189, 400981819513, 159857508608, 238080032797, 255175492055, 100289871901, 98257928757, 331123523613, 18203803780, 22941401268, 284348776704, 59219181683, 83427655884, 112412262429, 162707931268, 236503433679, 264847491504, 281518604821, 307482067452, 310136472022, 344643535318, 346408812944, 158681006109, 282772177028, 376796283112, 173370769437, 182161244631]
  | 3 => [209901846557, 392677556533, 139179721091, 138388636036, 172895699332, 293709414959, 158253056565, 353777680964, 358298681476, 10413408460, 24976949719, 2974613922, 238573781277, 122581090812, 313206440140, 354271756317, 381564027267, 386073362991, 180750712964, 246390587524, 280236982755, 324818436260, 213214888503, 246342549936, 280849613232, 100089790493, 105734078596, 180245823609, 58699743396, 388319281181, 150363439308, 241443668547, 84972077527, 154519732437, 196657217716, 180915733063, 220536111247, 373201567948, 99959243338, 155665891357, 237170458984, 292638163497, 225148141929, 250229948624, 7939948573, 332081594864, 364557042147, 33859109446, 164747477021, 252233318814, 6037111216, 276112212095, 391609647692, 366510473799, 68581720623, 135136412131, 190604116329, 191514935466, 221152805225, 317525393827, 357443436978, 157382935103, 222662558284, 22820946041]
  | 4 => [63992103044, 119776215472, 326816039116, 145777557625, 328146027026, 52547551817, 385379533017, 194341831240, 320233603433, 230606569783, 170180804637, 323519643677, 14688387630, 17888182301, 141979353520, 254570397860, 22593995235, 300391268911, 108827312706, 251884732901, 17742168093, 358279020676, 392266580313, 16311583107, 193030717854, 331670946152, 346934345892, 388625465874, 42727178821, 93410361561, 129062928564, 205491798301, 10559619490, 126216962633, 167919157685, 310146498994, 90941751779, 155335262627, 307920437277, 35785277657, 107338334237, 163788292687, 198295355983, 402322555024, 214187901141, 354694398084, 35813065282, 102903775353, 102923567522, 286106583296, 402510447026, 97688158797, 132195222093, 145380147229, 56855233091, 229636899299, 141776716343, 305636639307, 115998130297, 131092054448, 237484311093, 69758615673, 211090931855, 149219181123]
  | 5 => [156323545373, 239536505420, 331568841237, 197352817225, 391975076258, 181832450256, 292445290953, 320978551203, 326952354249, 327371457079, 233898246276, 266667032703, 299926422063, 13128302713, 29442703524, 164470063669, 137930997924, 389956698699, 149230715001, 17642684848, 42268688968, 164203332055, 391946567709, 83360678396, 218460389503, 278722314807, 382947557961, 391563969045, 240151363613, 296549286461, 323856564812, 388502585465, 13375766660, 68646797482, 304994648648, 85018804658, 162670903552, 337024122909, 31513051377, 178552176949, 192891977872, 227399041168, 202299802173, 31745442224, 154492076061, 171821564338, 219164312022, 253671375318, 64916750500, 133246812643, 129656291449, 302357086716, 91189084631, 294194184221, 352215695938, 171177214538, 222369350103, 153498812991, 208966516868, 334740324919, 379418575052, 126588748360, 361012658760, 105077080646]
  | 6 => [365950140816, 50621513932, 348652700228, 47993651787, 108232638493, 195122561265, 297742499955, 27180138628, 350489412016, 73395077692, 207273525380, 136005025924, 172074729886, 333406208579, 88847745495, 36104569088, 358801473668, 62794826088, 196038754425, 222770888836, 356791419140, 175790752327, 370923864257, 402864275588, 115815285047, 299655364801, 142693433487, 176650650158, 260787404964, 332083954098, 182861627792, 345924108420, 354984067357, 67923018199, 135882670403, 381319381156, 200280899764, 247999300159, 387023241245, 407591715287, 198269534335, 226553233827, 344528191971, 16776626594, 316363506098, 16780689634, 28819194116, 359019053527, 387653763654, 77097337399, 242061279261, 338421547575, 346700382783, 33848623225, 103369671240, 174630371914, 313699991970, 63072240195, 132084072580, 187271217356, 391599161827, 174260945471, 108530238022, 135202144789]
  | 7 => [142559674805, 369246797853, 386666987991, 192019628175, 354190229625, 59967995933, 224409944324, 254660444281, 188828418261, 313601884373, 190385947043, 359995605571, 62521557, 3245998441, 158646469195, 169048670440, 197498961949, 252057813576, 365675545061, 396014256598, 130752840270, 243767705732, 18638110841, 92546335308, 126391091229, 311350395024, 349976658479, 271426060773, 298472964604, 353940668642, 387610378269, 86494151241, 224266420356, 240007774793, 384419168469, 51938787689, 76021170754, 104577237248, 360270856313, 145758290505, 397780976149, 199711719856, 234218783152, 366926496131, 9921036869, 194105311819, 24577507886, 187133657647, 330008166564, 344768578116, 42716692684, 43647042117, 136651735607, 287303467566, 203734057140, 341560066408, 401842897296, 113635230286, 181078720944, 119236985250, 230006391203, 97677672836, 132184736132, 192227836489]
  | _ => []
def S127_cpT_L8_g2 : Nat → List Nat
  | 0 => [276399784184, 205131284728, 50483495312, 69018452329, 279717085743, 96752238901, 108897567278, 150732013695, 226548843026, 322927067719, 79463514239, 171906630215, 187750154807, 227374333981, 239526019555, 214022488648, 2502754613, 392973451772, 105124855972, 292342989109, 314924335133, 346322763805, 390199181749, 9344254519, 131397190103, 71156564533, 35616588360, 59248279684, 198093504821, 184437178729, 48035594812, 212670874178, 323846078947, 310837641380, 351385813124, 207100641603, 52211024200, 103600881973, 146570740293, 7476478084, 102974882018, 127788515895, 149054947357, 273146118614, 144676094084, 222898618397, 246760538233, 383051498056, 149761622487, 66826863010, 366413742514, 60841852957, 83917078888, 101398282361, 142666039556, 269167362180, 44037767754, 147994640548, 156798484509, 265859170436, 211303662051, 266407117383, 286105075916, 341666693481]
  | 1 => [105066594425, 249666076804, 203067228292, 370832769188, 131798728836, 341327872565, 113122476611, 203570741682, 357690638768, 78042693764, 126821990818, 187974222407, 259527278621, 319257575784, 351555616797, 132767613495, 163569860637, 188235317277, 324377247985, 397824360580, 50230788579, 61079093781, 241774559396, 333896417497, 48740368821, 173117604419, 268046893527, 378323075204, 273633443972, 188343714377, 243811418141, 296216100996, 99476504789, 116040073712, 150547137008, 161725350020, 252002304029, 278274637853, 73141452980, 15373369373, 210553798979, 324543381533, 99413787043, 278769762448, 295675101756, 374842065241, 161085653576, 257888420415, 56365613177, 305042096598, 387643277433, 398720958657, 255656495, 170007331250, 70949470237, 401829659205, 148523909252, 191053365380, 194569896296, 108519751801, 104291303453, 262971719709, 31364677661, 227268100663]
  | 2 => [128374538496, 197185175930, 12575965401, 221173580361, 342208479807, 378168345047, 269104906770, 19816972648, 62274404608, 2706767901, 16163996008, 87453729053, 92535849443, 126797938820, 204561842647, 282844201545, 236703318603, 257161429113, 361468854802, 243480789113, 60697804932, 32814006476, 170603184716, 26751795413, 9910550732, 29552935492, 123428995400, 193527415356, 314912080304, 156311224893, 8745124420, 230893552050, 245432895, 131363766301, 222342545621, 225625440388, 341831582057, 24098767266, 70618841355, 253793665309, 397151830450, 206053245346, 365360316974, 202079797828, 392113094777, 123868151940, 377049776292, 115828981904, 319961563536, 183750557725, 262049431778, 43977212434, 366230307125, 389275779265, 252348858947, 31810453533, 155901624464, 133038997922, 280317984883, 55041982493, 58082787357, 95171707433, 139283857938, 182173958614]
  | 3 => [265807004215, 304196878584, 16692740530, 292079338056, 346312278045, 154650214814, 307309838926, 341816902222, 207627551157, 178529108095, 245408464925, 179334611523, 253896294613, 266223223032, 406005678408, 402592825928, 79486911023, 325094474211, 146560254156, 305090789632, 346020708484, 79961194819, 348504195328, 220278227527, 230844989923, 285589504432, 310521037232, 126882152776, 134447890864, 168954954160, 156787998749, 72597700637, 394504765572, 6472663599, 61328195851, 282561086026, 266956505520, 338231165500, 11394679044, 58213663298, 98581020701, 110898250303, 183555457412, 216460952134, 276296237639, 35273572484, 95447613854, 407566549188, 31479824564, 336298049732, 159909413445, 212563394994, 110418001949, 268403147130, 389230363191, 286739202304, 235818713220, 157227942020, 164550213764, 28272951829, 206985429252, 275321913874, 304927343026, 87055925662]
  | 4 => [230864322692, 376470176325, 19193135523, 67641082097, 145219584508, 314698760313, 328342700392, 360616297031, 82429542429, 225437483493, 320878280897, 294751699192, 99769713225, 191515198020, 367147024516, 23039115701, 179202359767, 398627177033, 169083928703, 318951784880, 69307859157, 311664771252, 287196185047, 40347893924, 115403063733, 322875294255, 337937105315, 7454523596, 13284278393, 87317348516, 113103471164, 141836812555, 169627615402, 206485455285, 295035863401, 113589682647, 120877285503, 161671807189, 181139210807, 285364453961, 195603529843, 164297966000, 401819173068, 239441018909, 95308873872, 95923995058, 129815937168, 264898609365, 18653250119, 194557247920, 311059808688, 325884903890, 350494130763, 162721366448, 365218365610, 193229357085, 272626745704, 284530376733, 357262557397, 113949606009, 145664966685, 256244646475, 284393996876, 11500060804]
  | 5 => [150884974979, 185392038275, 237157220919, 66606924208, 271856304506, 330799120640, 164922655253, 22909747634, 25828393092, 181483929804, 151186244157, 60687319428, 95840174480, 272973365277, 292733321801, 170592698851, 142108918069, 152104927541, 318151917689, 87126180424, 215219699916, 255872401916, 221419143300, 321477280311, 137312469124, 314836582800, 39442055748, 261218369668, 384901644846]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | 2 => S127_cpT_L8_g2 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [3210566107268, 500794786224, 6401691549913, 7699862388977, 11708126265776, 588959711449, 885439398020, 2380278661252, 3411648250073, 11554542452953, 251519565956, 2928442802308, 4227155493105, 8249390792921, 1648024420569, 5098328490225, 5923149578672, 9801580216441, 4774669189361, 7885561856241, 10066465652977, 12031974637689, 704976584921, 3707032240345, 9740731678961, 2497313898617, 8131230498937, 4412854960369, 5907833946353, 7797182103793, 1043784335601, 2231715627225, 2956024152305, 11928830214265, 858057277657, 6986026451185, 3017776103545, 6225635770585, 9086560698609, 2035216220592, 5046906716377, 8554658595057, 10603240948144, 930185543921]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 2 => S127_cpT_L2
  | 3 => S127_cpT_L3
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | 9 => S127_cpT_L9
  | _ => fun _ => []
def S127_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def S127_cbT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 4]
  | _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 5, 8, 10, 10, 11, 14, 16, 20, 23]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 9, 11, 11, 15, 17, 21, 24, 25, 27, 27, 28, 31, 35, 37, 39, 39, 41, 43, 46, 49, 51, 53, 54, 56, 60, 63, 64, 67, 69, 71, 71, 73, 75, 78, 79, 80, 81, 84, 86, 89, 90, 91, 94, 95, 95, 96, 96, 96, 101, 102, 105, 108, 111, 112, 112, 114, 116, 116, 119, 119]
  | 1 => [124, 126, 130, 132, 132, 135, 135, 136, 139, 141, 142, 146, 149, 149, 149, 150, 150, 152, 157, 162, 163, 165, 168, 169, 172, 175, 178]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 6, 8, 10, 11, 14, 15, 18, 22, 23, 25, 27, 30, 31, 36, 38, 42, 47, 49, 51, 54, 55, 56, 59, 62, 63, 63, 66, 67, 70, 71, 74, 77, 78, 82, 84, 84, 88, 90, 93, 95, 97, 103, 104, 105, 107, 110, 111, 113, 118, 121, 124, 126, 127, 129, 132, 133, 134, 136, 139]
  | 1 => [140, 140, 142, 144, 146, 146, 148, 153, 155, 156, 156, 157, 159, 160, 161, 162, 163, 165, 165, 169, 175, 176, 178, 180, 181, 184, 188, 191, 194, 195, 196, 198, 199, 202, 206, 208, 209, 211, 211, 213, 214, 216, 217, 220, 221, 223, 223, 224, 226, 226, 230, 232, 233, 236, 237, 238, 242, 244, 245, 247, 248, 248, 249, 252]
  | 2 => [253, 257, 258, 260, 260, 263, 266, 271, 272, 277, 279, 282, 284, 285, 287, 290, 294, 300, 301, 302, 303, 305, 307, 307, 309, 311, 315, 315, 315, 317, 318, 319, 321, 325, 328, 331, 333, 336, 338, 339, 340, 344, 344, 344, 346, 346, 349, 355, 355, 357, 361, 364, 365, 366, 366, 369, 371, 371, 372, 372, 373, 375, 376, 377]
  | 3 => [382, 384, 384, 385, 385, 392, 395, 400, 403, 406, 408, 408, 410, 412, 415, 416, 417, 421, 422, 424, 426, 429, 432, 432, 434, 434, 436, 440, 441, 445, 448, 448, 449, 449, 450, 452, 454, 456, 457, 459, 460, 461, 464, 467, 470, 470, 471, 473, 475, 477, 479, 479, 480, 482, 484, 487, 488, 488, 489, 491, 493, 496, 498, 501]
  | 4 => [501, 502, 505, 507, 509, 511, 512, 513, 515, 515, 515, 517, 520, 522, 524, 527, 529, 531, 534, 538, 541, 543, 545, 547, 550, 553, 554, 558, 561, 562, 563, 566, 567, 567, 570, 572, 576, 579, 580, 581, 585, 590, 591, 592, 595, 597, 598, 599, 601, 603, 604, 607, 610, 612, 613, 615, 616, 619, 624, 628, 630, 631, 633, 636]
  | 5 => [638, 640, 640, 641, 644, 646, 647, 650, 652, 655, 656, 656, 659, 662, 663, 665, 667, 669, 671, 672, 672, 672, 673, 675, 679, 682, 682, 687, 688, 688, 691, 693, 695, 698, 700, 701, 702, 703, 708, 711, 714, 715, 718, 724, 725, 728, 730, 730, 731, 732, 734, 736, 740, 740, 740, 741, 745, 749, 752, 754, 757, 762, 764, 765]
  | 6 => [769, 773, 776, 779, 781, 786, 788, 788, 790, 791, 794, 794, 797, 797, 800, 802, 804, 807, 808, 812, 813, 816, 816, 817, 818, 818, 822, 825, 827, 829, 829, 832, 836, 836, 837, 839, 842, 850, 852, 855, 855, 857, 858, 860, 860, 862, 867, 867, 869, 871, 873, 877, 877, 879, 881, 882, 882, 884, 887, 890, 891, 891, 893, 895]
  | 7 => [895, 896, 898, 898, 901, 903, 903, 906, 908, 909, 911, 918, 921, 922, 925, 927, 929, 932, 934, 935, 937, 937, 938, 942, 943, 946, 950, 952, 953, 956, 959, 960, 960, 965, 966, 968, 972, 974, 974, 978, 979, 981, 983, 988, 989, 989, 990, 992, 994, 996, 996, 1003, 1005, 1005, 1007, 1010, 1010, 1013, 1013, 1013]
  | _ => []
def S127_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 2, 5, 6, 7, 8, 10, 11, 14, 16, 18, 20, 24, 25, 26, 28, 29, 30, 32, 36, 37, 38, 39, 40, 45, 47, 48, 51, 52, 54, 57, 59, 61, 62, 63, 64, 68, 70, 73, 78, 81, 84, 86, 87, 89, 93, 99, 101, 102, 103, 105, 106, 111, 113, 115, 116, 117, 120, 124, 128, 128, 132, 135, 135]
  | 1 => [137, 140, 140, 143, 147, 149, 149, 152, 155, 158, 159, 161, 167, 168, 168, 168, 171, 171, 173, 175, 178, 180, 181, 183, 189, 192, 193, 197, 197, 198, 201, 203, 205, 206, 207, 210, 211, 213, 214, 216, 216, 218, 222, 225, 226, 227, 228, 229, 235, 239, 241, 241, 246, 248, 251, 251, 252, 255, 255, 257, 259, 262, 263, 266]
  | 2 => [268, 269, 272, 274, 276, 278, 281, 285, 287, 287, 290, 291, 292, 293, 295, 297, 298, 302, 305, 309, 310, 310, 311, 312, 314, 316, 319, 321, 322, 324, 325, 325, 328, 328, 331, 332, 336, 339, 342, 343, 346, 347, 350, 357, 357, 360, 362, 365, 368, 370, 372, 375, 378, 380, 381, 385, 386, 386, 389, 389, 391, 393, 396, 400]
  | 3 => [401, 402, 404, 408, 409, 410, 411, 412, 417, 420, 422, 425, 427, 430, 433, 434, 435, 436, 438, 442, 444, 445, 447, 451, 452, 452, 454, 455, 457, 459, 462, 464, 465, 467, 469, 472, 474, 475, 476, 479, 479, 483, 487, 490, 493, 497, 502, 508, 511, 515, 516, 518, 519, 521, 527, 531, 532, 535, 536, 541, 543, 545, 546, 549]
  | 4 => [550, 550, 552, 555, 558, 560, 560, 563, 565, 565, 571, 573, 574, 576, 580, 581, 584, 586, 587, 590, 593, 597, 597, 599, 602, 603, 605, 608, 610, 615, 619, 621, 623, 626, 627, 628, 628, 631, 636, 637, 637, 642, 642, 645, 649, 653, 656, 659, 660, 663, 667, 669, 670, 673, 675, 676, 682, 683, 684, 687, 687, 690, 694, 696]
  | 5 => [697, 701, 703, 706, 708, 713, 715, 716, 717, 721, 723, 724, 727, 731, 732, 733, 734, 736, 738, 739, 741, 742, 744, 747, 747, 748, 749, 752, 752, 754, 755, 758, 759, 761, 761, 765, 768, 768, 774, 774, 780, 785, 785, 789, 791, 791, 794, 795, 796, 796, 798, 798, 801, 805, 808, 811, 812, 816, 819, 821, 824, 826, 830, 831]
  | 6 => [831, 831, 833, 835, 839, 842, 845, 848, 850, 851, 854, 858, 859, 862, 864, 867, 868, 870, 874, 874, 876, 878, 882, 882, 885, 889, 890, 891, 893, 893, 895, 897, 899, 901, 904, 904, 904, 908, 908, 910, 916, 917, 917, 919, 921, 921, 924, 928, 929, 932, 934, 936, 937, 938, 943, 943, 947, 950, 951, 951, 955, 957, 959, 960]
  | 7 => [964, 967, 967, 967, 968, 969, 969, 974, 975, 977, 978, 978, 981, 981, 981, 983, 984, 985, 991, 991, 995, 996, 999, 999, 1002, 1004, 1006, 1009, 1012, 1015, 1017, 1019, 1019, 1019, 1022, 1024, 1026, 1029, 1030, 1031, 1033, 1038, 1040, 1040, 1042, 1044, 1048, 1052, 1052, 1055, 1057, 1061, 1063, 1068, 1069, 1069, 1073, 1076, 1082, 1083, 1085, 1087, 1090, 1091]
  | _ => []
def S127_cbT_L7_g1 : Nat → List Nat
  | 0 => [1091, 1091, 1093, 1094, 1095, 1096, 1097, 1099, 1100, 1101, 1103, 1104, 1107, 1107, 1109, 1110, 1110, 1112, 1114, 1114, 1114, 1114, 1116, 1116, 1119, 1122, 1122, 1123, 1125, 1126, 1129, 1130, 1134, 1138, 1139, 1140, 1142, 1143, 1145, 1149, 1149, 1150, 1151, 1154, 1156, 1160, 1163, 1169, 1172, 1175, 1177, 1180, 1180, 1185, 1186, 1187, 1190, 1192, 1192, 1196, 1197, 1198, 1200, 1201]
  | 1 => [1203, 1204, 1208, 1213, 1214, 1216, 1216, 1219, 1221, 1223, 1224, 1227, 1227, 1227, 1228, 1229, 1230, 1233, 1237, 1238, 1239, 1242, 1243, 1245, 1246, 1247, 1248, 1249, 1252, 1253, 1256, 1259, 1259, 1263, 1263, 1265, 1265, 1265, 1266, 1267, 1270, 1271, 1274, 1275, 1278, 1280, 1282, 1283, 1288, 1290, 1295, 1299, 1300, 1300, 1300, 1305, 1307, 1308, 1312, 1313, 1313, 1315, 1319, 1320]
  | 2 => [1321, 1322, 1323, 1324, 1326, 1327, 1329, 1330, 1332, 1333, 1335, 1335, 1339, 1340, 1340, 1345, 1350, 1355, 1355, 1356, 1359, 1360, 1360, 1362, 1363, 1364, 1365, 1366, 1369, 1370, 1373, 1377, 1377, 1377, 1378, 1380, 1381, 1381, 1382, 1383, 1384, 1384, 1387, 1388, 1392, 1397, 1401, 1406, 1406, 1407, 1407, 1407, 1409, 1413, 1416, 1420, 1421, 1422, 1422, 1423, 1425, 1425, 1426, 1431]
  | 3 => [1433, 1434, 1439, 1439, 1440, 1440, 1442, 1444, 1446, 1448, 1448, 1451, 1454, 1455, 1456, 1459, 1462, 1464, 1467, 1468, 1468, 1468, 1470, 1474, 1476, 1476, 1477, 1479, 1481, 1484, 1484, 1485, 1487, 1487, 1492, 1494, 1499, 1501, 1501, 1502, 1503, 1504, 1504, 1505, 1506, 1510, 1512, 1515, 1520, 1522, 1525, 1527, 1529, 1531, 1533, 1535, 1538, 1540, 1541, 1543, 1544, 1546, 1548, 1549]
  | 4 => [1551, 1552, 1554, 1554, 1555, 1558, 1560, 1563, 1565, 1567, 1569, 1569, 1569, 1570, 1571, 1574, 1577, 1577, 1578, 1579, 1580, 1581, 1586, 1588, 1588, 1588, 1591, 1593, 1597, 1600, 1604, 1607, 1608, 1612, 1614, 1615, 1618, 1621, 1622, 1623, 1627, 1629, 1632, 1634, 1637, 1639, 1644, 1646, 1647, 1649, 1650, 1651, 1652, 1652, 1653, 1655, 1657, 1660, 1664, 1666, 1669, 1669, 1673, 1674]
  | 5 => [1677, 1679, 1681, 1681, 1682, 1684, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1696, 1696, 1696, 1698, 1701, 1701, 1706, 1707, 1709, 1710, 1712, 1715, 1717, 1719, 1723, 1726, 1727, 1727, 1731, 1732, 1735, 1735, 1737, 1739, 1742, 1743, 1745, 1749, 1751, 1754, 1754, 1757, 1761, 1763, 1764, 1769, 1769, 1774, 1778, 1778, 1779, 1781, 1781, 1784, 1785, 1788, 1791, 1794, 1795, 1801]
  | 6 => [1804, 1804, 1806, 1809, 1810, 1812, 1814, 1814, 1815, 1817, 1820, 1820, 1820, 1824, 1825, 1826, 1826, 1830, 1831, 1835, 1838, 1839, 1843, 1844, 1845, 1847, 1847, 1853, 1857, 1859, 1860, 1863, 1863, 1865, 1865, 1870, 1873, 1874, 1876, 1877, 1877, 1879, 1881, 1884, 1885, 1886, 1887, 1888, 1890, 1891, 1891, 1891, 1893, 1895, 1895, 1898, 1899, 1901, 1904, 1905, 1908, 1908, 1908, 1910]
  | 7 => [1911, 1913, 1913, 1916, 1918, 1920, 1926, 1929, 1932, 1933, 1933, 1937, 1938, 1939, 1941, 1941, 1941, 1943, 1945, 1947, 1949, 1951, 1954, 1954, 1954, 1957, 1959, 1965, 1966, 1968, 1973, 1975, 1980, 1984, 1987, 1989, 1989, 1991, 1992, 1995, 2001, 2002, 2005, 2006, 2009, 2009, 2012, 2014, 2016, 2017, 2019, 2021, 2025, 2028, 2030, 2032, 2035, 2036, 2038, 2038, 2040, 2040, 2041, 2046]
  | _ => []
def S127_cbT_L7_g2 : Nat → List Nat
  | 0 => [2049, 2049, 2053, 2056, 2058, 2058, 2059, 2059, 2060, 2064, 2066, 2068, 2069, 2070, 2070, 2070, 2072, 2075, 2076, 2080, 2080, 2080, 2084, 2085, 2088, 2088, 2092, 2099, 2102, 2105, 2105, 2107, 2108, 2110, 2115, 2117, 2120, 2120, 2123, 2124, 2125, 2128, 2134, 2135, 2137, 2139, 2143, 2145, 2148, 2152, 2152, 2153, 2157, 2159, 2162, 2163, 2165, 2168, 2169, 2170, 2173, 2175, 2175, 2176]
  | 1 => [2176, 2181, 2183, 2184, 2187, 2188, 2189, 2189, 2190, 2190, 2191, 2191, 2193, 2196, 2198, 2199, 2204, 2206, 2206, 2209, 2209, 2211, 2211, 2211, 2216, 2218, 2220, 2223, 2225, 2226, 2229, 2231, 2232, 2234, 2235, 2235, 2237, 2238, 2240, 2241, 2244, 2246, 2249, 2250, 2251, 2255, 2256, 2259, 2265, 2269, 2269, 2274, 2280, 2284, 2285, 2287, 2291, 2291, 2291, 2292, 2293, 2295, 2296, 2299]
  | 2 => [2300, 2301, 2303, 2304, 2305, 2306, 2309, 2314, 2316, 2318, 2320, 2321, 2323, 2323, 2326, 2327, 2329, 2331, 2334, 2334, 2335, 2337, 2338, 2338, 2341, 2341, 2344, 2345, 2347, 2352, 2353, 2354, 2358, 2360, 2362, 2365, 2366, 2367, 2370, 2373, 2377, 2378, 2378, 2382, 2385, 2390, 2391, 2395, 2395, 2396, 2398, 2399, 2406, 2407, 2411, 2412, 2417, 2417, 2420, 2421, 2422, 2424, 2427, 2428]
  | 3 => [2429, 2430, 2433, 2435, 2439, 2439, 2443, 2444, 2445, 2445, 2445, 2445, 2447, 2447, 2447, 2448, 2450, 2452, 2453, 2455, 2457, 2458, 2458, 2462, 2462, 2465, 2467, 2468, 2470, 2470, 2472, 2474, 2476, 2478, 2481, 2484, 2485, 2487, 2489, 2495, 2499, 2502, 2502, 2505, 2505, 2507, 2512, 2514, 2516, 2518, 2521, 2522, 2524, 2525, 2527, 2527, 2529, 2534, 2539, 2543, 2543, 2544, 2546, 2548]
  | 4 => [2549, 2551, 2554, 2556, 2556, 2557, 2558, 2560, 2560, 2565, 2569, 2571, 2576, 2578, 2580, 2580, 2582, 2584, 2586, 2589, 2590, 2591, 2596, 2597, 2598, 2599, 2602, 2604, 2607, 2610, 2613, 2613, 2613, 2616, 2620, 2621, 2624, 2627, 2628, 2632, 2634, 2636, 2640, 2643, 2645, 2650, 2650, 2653, 2656, 2657, 2659, 2662, 2665, 2668, 2671, 2672, 2673, 2675, 2677, 2679, 2681, 2682, 2686, 2686]
  | 5 => [2686]
  | _ => []
def S127_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L7_g0 (c % 8)
  | 1 => S127_cbT_L7_g1 (c % 8)
  | 2 => S127_cbT_L7_g2 (c % 8)
  | _ => []
def S127_cbT_L8_g0 : Nat → List Nat
  | 0 => [0, 1, 3, 8, 8, 10, 11, 12, 15, 17, 18, 22, 24, 27, 28, 29, 30, 35, 37, 41, 44, 44, 46, 46, 48, 53, 53, 55, 57, 59, 60, 63, 63, 63, 64, 66, 68, 71, 72, 72, 76, 77, 80, 81, 82, 84, 85, 88, 89, 90, 91, 94, 94, 94, 99, 100, 101, 103, 105, 106, 109, 109, 110, 111]
  | 1 => [115, 116, 116, 116, 119, 122, 124, 126, 126, 127, 128, 129, 130, 133, 134, 139, 139, 139, 140, 142, 144, 144, 145, 148, 149, 154, 156, 157, 157, 163, 163, 164, 166, 171, 173, 175, 177, 179, 185, 185, 190, 192, 196, 199, 202, 205, 207, 210, 210, 211, 215, 217, 219, 223, 225, 226, 229, 230, 232, 236, 237, 237, 239, 239]
  | 2 => [242, 243, 244, 250, 250, 253, 254, 257, 258, 260, 262, 263, 265, 266, 267, 268, 270, 273, 276, 279, 280, 281, 285, 286, 286, 287, 289, 293, 295, 298, 300, 303, 305, 307, 312, 313, 315, 316, 319, 320, 321, 323, 327, 329, 330, 336, 337, 339, 343, 344, 350, 350, 350, 352, 353, 354, 356, 359, 362, 365, 365, 365, 365, 367]
  | 3 => [369, 371, 375, 378, 378, 379, 379, 382, 383, 385, 387, 391, 392, 396, 398, 400, 402, 403, 409, 411, 413, 415, 416, 419, 423, 423, 423, 426, 428, 433, 435, 437, 439, 441, 442, 444, 445, 447, 451, 453, 455, 455, 458, 463, 465, 465, 467, 470, 472, 475, 477, 479, 482, 484, 484, 487, 492, 497, 502, 503, 504, 507, 510, 511]
  | 4 => [513, 515, 519, 522, 524, 526, 527, 529, 532, 533, 534, 535, 537, 538, 542, 543, 544, 546, 546, 549, 552, 553, 554, 556, 557, 558, 561, 570, 571, 573, 575, 580, 582, 585, 589, 590, 593, 595, 597, 597, 599, 601, 602, 606, 607, 609, 611, 613, 614, 618, 619, 622, 624, 625, 628, 629, 633, 636, 636, 637, 638, 639, 641, 643]
  | 5 => [646, 647, 648, 649, 653, 654, 656, 656, 658, 658, 661, 662, 663, 663, 663, 664, 668, 669, 672, 673, 676, 679, 682, 683, 685, 688, 689, 693, 696, 699, 701, 702, 706, 707, 710, 710, 713, 715, 717, 722, 724, 725, 726, 726, 729, 730, 732, 734, 736, 739, 740, 742, 746, 748, 751, 751, 754, 754, 757, 758, 758, 758, 764, 765]
  | 6 => [766, 767, 771, 773, 775, 777, 777, 778, 780, 784, 786, 788, 789, 791, 796, 800, 804, 807, 812, 813, 814, 819, 821, 822, 824, 826, 827, 829, 831, 835, 835, 835, 836, 837, 842, 845, 846, 848, 850, 851, 855, 860, 864, 867, 870, 874, 875, 880, 882, 884, 887, 889, 893, 894, 895, 897, 898, 899, 901, 903, 903, 905, 907, 908]
  | 7 => [910, 911, 912, 913, 915, 915, 917, 920, 922, 923, 926, 928, 929, 932, 934, 936, 939, 941, 941, 941, 945, 946, 949, 953, 953, 957, 958, 963, 965, 968, 970, 972, 978, 980, 981, 982, 987, 991, 994, 995, 999, 999, 1001, 1004, 1006, 1010, 1013, 1013, 1014, 1014, 1017, 1019, 1021, 1025, 1026, 1027, 1028, 1029, 1034, 1038, 1039, 1040, 1041, 1042]
  | _ => []
def S127_cbT_L8_g1 : Nat → List Nat
  | 0 => [1042, 1042, 1042, 1047, 1047, 1049, 1050, 1053, 1054, 1057, 1057, 1059, 1060, 1063, 1068, 1068, 1072, 1073, 1075, 1080, 1084, 1088, 1090, 1092, 1093, 1094, 1095, 1096, 1097, 1097, 1099, 1102, 1103, 1103, 1107, 1108, 1112, 1113, 1116, 1117, 1117, 1120, 1120, 1125, 1125, 1126, 1126, 1127, 1130, 1134, 1136, 1140, 1141, 1141, 1142, 1143, 1144, 1147, 1148, 1150, 1152, 1152, 1154, 1158]
  | 1 => [1159, 1159, 1161, 1168, 1168, 1171, 1172, 1173, 1174, 1175, 1176, 1178, 1180, 1181, 1181, 1181, 1182, 1182, 1184, 1189, 1193, 1195, 1196, 1197, 1199, 1201, 1201, 1203, 1206, 1207, 1209, 1211, 1217, 1218, 1221, 1221, 1224, 1225, 1227, 1228, 1229, 1231, 1232, 1234, 1237, 1239, 1240, 1243, 1244, 1244, 1246, 1247, 1249, 1252, 1252, 1254, 1256, 1261, 1264, 1266, 1268, 1271, 1272, 1273]
  | 2 => [1275, 1279, 1280, 1282, 1285, 1286, 1288, 1290, 1290, 1291, 1292, 1292, 1295, 1296, 1298, 1300, 1302, 1303, 1307, 1314, 1315, 1320, 1321, 1323, 1324, 1328, 1330, 1333, 1335, 1335, 1339, 1343, 1347, 1350, 1351, 1354, 1354, 1355, 1358, 1359, 1360, 1363, 1366, 1366, 1367, 1368, 1370, 1373]
  | _ => []
def S127_cbT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L8_g0 (c % 8)
  | 1 => S127_cbT_L8_g1 (c % 8)
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 5, 10, 10, 14, 18, 19, 22, 25, 27, 30, 34, 35, 36, 36, 39, 40, 41, 43, 44]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 2 => S127_cbT_L2
  | 3 => S127_cbT_L3
  | 4 => S127_cbT_L4
  | 5 => S127_cbT_L5
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | 9 => S127_cbT_L9
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_1 roots_d1_1 9 s ws hint
  | 1 => checkCutEntry dom_d2_0 roots_d2_0 8 s ws hint
  | 2 => checkCutEntry dom_d4_0 roots_d4_0 9 s ws hint
  | 3 => checkCutEntry dom_d10_0 roots_d10_0 7 s ws hint
  | 4 => checkCutEntry dom_d16_16 roots_d16_16 8 s ws hint
  | 5 => checkCutEntry dom_d1_0 roots_d1_0 8 s ws hint
  | 6 => checkCutEntry dom_d3_0 roots_d3_0 7 s ws hint
  | 7 => checkCutEntry dom_d24_16 roots_d24_16 7 s ws hint
  | 8 => checkCutEntry dom_d2_2 roots_d2_2 7 s ws hint
  | 9 => checkCutEntry dom_d96_64 roots_d96_64 6 s ws hint
  | 10 => checkCutEntry dom_d18_18 roots_d18_18 6 s ws hint
  | 11 => checkCutEntry dom_d8_8 roots_d8_8 7 s ws hint
  | 12 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 13 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 14 => checkCutEntry dom_d10_8 roots_d10_8 6 s ws hint
  | 15 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 16 => checkCutEntry dom_d10_2 roots_d10_2 6 s ws hint
  | 17 => checkCutEntry dom_d82_82 roots_d82_82 3 s ws hint
  | 18 => checkCutEntry dom_d13_12 roots_d13_12 5 s ws hint
  | 19 => checkCutEntry dom_d93_72 roots_d93_72 1 s ws hint
  | 20 => checkCutEntry dom_d77_72 roots_d77_72 2 s ws hint
  | 21 => checkCutEntry dom_d36_0 roots_d36_0 6 s ws hint
  | 22 => checkCutEntry dom_d11_2 roots_d11_2 5 s ws hint
  | 23 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
  | 24 => checkCutEntry dom_d31_8 roots_d31_8 1 s ws hint
  | 25 => checkCutEntry dom_d15_4 roots_d15_4 4 s ws hint
  | 26 => checkCutEntry dom_d31_2 roots_d31_2 1 s ws hint
  | 27 => checkCutEntry dom_d39_0 roots_d39_0 2 s ws hint
  | _ => false
def S127_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (S127_cpAt s) (fun k => S127_checkCutByIdx s ws (S127_cvAt k)) (h1 / S127_CM s) 12
    (S127_cbAt s (h1 % S127_CM s)) (S127_cbAt s (h1 % S127_CM s + 1))
def S127_cutHit (s : Nat) (ws : List Nat) : Bool := S127_cutHitH s (hk 0 ws) ws
theorem S127_cutHitH_sound {u ys} (h : S127_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 S127_goalM u ys := by
  unfold S127_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : S127_checkCutByIdx u ys (S127_cvAt k) = true := hk1
  unfold S127_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_82 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d93_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d77_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d31_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d31_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_0 _ hc
  · contradiction
theorem S127_cutHit_sound {u ys} (h : S127_cutHit u ys = true) : ¬ RunD dom_127 S127_goalM u ys := S127_cutHitH_sound h
def S127_symsG : List (List (Nat × Nat)) := []
theorem S127_symsG_ok : S127_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms S127_goalM == S127_goalM)) = true := by decide +kernel
def S127_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def S127_xsG : List Nat := []
def S127_oriP (cz : List Nat) : List Nat := pickMin 0 cz S127_symsG cz (hk 0 cz)
def S127_oriC (zs : List Nat) : List Nat := capply dom_127 S127_goalM (csel (ckeys S127_xsG S127_goalM zs) S127_netG) zs
def S127_ori (zs : List Nat) : List Nat := S127_oriP (S127_oriC zs)
theorem S127_ori_ok {u ys} (h : RunD dom_127 S127_goalM u ys) : RunD dom_127 S127_goalM u (S127_ori ys) :=
  pickMin_runD 0 (S127_oriC ys) (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h) S127_symsG (S127_oriC ys) (hk 0 (S127_oriC ys)) S127_symsG_ok (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h)
def S127_Z (s : Nat) := bar dom_127 S127_goalM S127_pairsG S127_r1sG S127_r2sG S127_mpG S127_SD S127_SS S127_NN S127_htAt S127_idxH S127_ori 0 S127_pool6G S127_cutHitH s
theorem S127_z0 : ∀ i, 0 ≤ i → i < 0 → S127_Z 0 i = true := by omega
theorem S127_z1 : ∀ i, 0 ≤ i → i < 0 → S127_Z 1 i = true := by omega
theorem S127_z2 : ∀ i, 0 ≤ i → i < 0 → S127_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z3 : ∀ i, 0 ≤ i → i < 2 → S127_Z 3 i = true :=
  span_ok (by decide +kernel : span (S127_Z 3) 2 0 = true)
theorem S127_z4_0 : span (S127_Z 4) 4 0 = true := by decide +kernel
theorem S127_z4_1 : span (S127_Z 4) 4 4 = true := by decide +kernel
theorem S127_z4_2 : span (S127_Z 4) 3 8 = true := by decide +kernel
theorem S127_z4 : ∀ i, 0 ≤ i → i < 11 → S127_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z4_1 i (by omega) (by omega) else span_ok S127_z4_2 i (by omega) (by omega)))
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 4 8 = true := by decide +kernel
theorem S127_z5_3 : span (S127_Z 5) 4 12 = true := by decide +kernel
theorem S127_z5_4 : span (S127_Z 5) 4 16 = true := by decide +kernel
theorem S127_z5_5 : span (S127_Z 5) 4 20 = true := by decide +kernel
theorem S127_z5_6 : span (S127_Z 5) 4 24 = true := by decide +kernel
theorem S127_z5_7 : span (S127_Z 5) 4 28 = true := by decide +kernel
theorem S127_z5_8 : span (S127_Z 5) 4 32 = true := by decide +kernel
theorem S127_z5_9 : span (S127_Z 5) 3 36 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 39 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else span_ok S127_z5_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok S127_z5_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok S127_z5_3 i (by omega) (by omega) else span_ok S127_z5_4 i (by omega) (by omega)))) else (if h1 : i < 28 then (if h2 : i < 24 then span_ok S127_z5_5 i (by omega) (by omega) else span_ok S127_z5_6 i (by omega) (by omega)) else (if h2 : i < 32 then span_ok S127_z5_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok S127_z5_8 i (by omega) (by omega) else span_ok S127_z5_9 i (by omega) (by omega)))))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 4 8 = true := by decide +kernel
theorem S127_z6_3 : span (S127_Z 6) 4 12 = true := by decide +kernel
theorem S127_z6_4 : span (S127_Z 6) 4 16 = true := by decide +kernel
theorem S127_z6_5 : span (S127_Z 6) 4 20 = true := by decide +kernel
theorem S127_z6_6 : span (S127_Z 6) 4 24 = true := by decide +kernel
theorem S127_z6_7 : span (S127_Z 6) 4 28 = true := by decide +kernel
theorem S127_z6_8 : span (S127_Z 6) 4 32 = true := by decide +kernel
theorem S127_z6_9 : span (S127_Z 6) 4 36 = true := by decide +kernel
theorem S127_z6_10 : span (S127_Z 6) 4 40 = true := by decide +kernel
theorem S127_z6_11 : span (S127_Z 6) 4 44 = true := by decide +kernel
theorem S127_z6_12 : span (S127_Z 6) 4 48 = true := by decide +kernel
theorem S127_z6_13 : span (S127_Z 6) 4 52 = true := by decide +kernel
theorem S127_z6_14 : span (S127_Z 6) 4 56 = true := by decide +kernel
theorem S127_z6_15 : span (S127_Z 6) 4 60 = true := by decide +kernel
theorem S127_z6_16 : span (S127_Z 6) 4 64 = true := by decide +kernel
theorem S127_z6_17 : span (S127_Z 6) 4 68 = true := by decide +kernel
theorem S127_z6_18 : span (S127_Z 6) 4 72 = true := by decide +kernel
theorem S127_z6_19 : span (S127_Z 6) 4 76 = true := by decide +kernel
theorem S127_z6_20 : span (S127_Z 6) 4 80 = true := by decide +kernel
theorem S127_z6_21 : span (S127_Z 6) 4 84 = true := by decide +kernel
theorem S127_z6_22 : span (S127_Z 6) 4 88 = true := by decide +kernel
theorem S127_z6_23 : span (S127_Z 6) 4 92 = true := by decide +kernel
theorem S127_z6_24 : span (S127_Z 6) 4 96 = true := by decide +kernel
theorem S127_z6_25 : span (S127_Z 6) 4 100 = true := by decide +kernel
theorem S127_z6_26 : span (S127_Z 6) 4 104 = true := by decide +kernel
theorem S127_z6_27 : span (S127_Z 6) 4 108 = true := by decide +kernel
theorem S127_z6_28 : span (S127_Z 6) 4 112 = true := by decide +kernel
theorem S127_z6_29 : span (S127_Z 6) 4 116 = true := by decide +kernel
theorem S127_z6_30 : span (S127_Z 6) 4 120 = true := by decide +kernel
theorem S127_z6_31 : span (S127_Z 6) 4 124 = true := by decide +kernel
theorem S127_z6_32 : span (S127_Z 6) 4 128 = true := by decide +kernel
theorem S127_z6_33 : span (S127_Z 6) 4 132 = true := by decide +kernel
theorem S127_z6_34 : span (S127_Z 6) 4 136 = true := by decide +kernel
theorem S127_z6_35 : span (S127_Z 6) 4 140 = true := by decide +kernel
theorem S127_z6_36 : span (S127_Z 6) 4 144 = true := by decide +kernel
theorem S127_z6_37 : span (S127_Z 6) 2 148 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 150 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 76 then (if h1 : i < 36 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else span_ok S127_z6_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z6_2 i (by omega) (by omega) else span_ok S127_z6_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok S127_z6_4 i (by omega) (by omega) else span_ok S127_z6_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok S127_z6_6 i (by omega) (by omega) else (if h5 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else span_ok S127_z6_8 i (by omega) (by omega))))) else (if h2 : i < 56 then (if h3 : i < 44 then (if h4 : i < 40 then span_ok S127_z6_9 i (by omega) (by omega) else span_ok S127_z6_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok S127_z6_11 i (by omega) (by omega) else (if h5 : i < 52 then span_ok S127_z6_12 i (by omega) (by omega) else span_ok S127_z6_13 i (by omega) (by omega)))) else (if h3 : i < 64 then (if h4 : i < 60 then span_ok S127_z6_14 i (by omega) (by omega) else span_ok S127_z6_15 i (by omega) (by omega)) else (if h4 : i < 68 then span_ok S127_z6_16 i (by omega) (by omega) else (if h5 : i < 72 then span_ok S127_z6_17 i (by omega) (by omega) else span_ok S127_z6_18 i (by omega) (by omega)))))) else (if h1 : i < 112 then (if h2 : i < 92 then (if h3 : i < 84 then (if h4 : i < 80 then span_ok S127_z6_19 i (by omega) (by omega) else span_ok S127_z6_20 i (by omega) (by omega)) else (if h4 : i < 88 then span_ok S127_z6_21 i (by omega) (by omega) else span_ok S127_z6_22 i (by omega) (by omega))) else (if h3 : i < 100 then (if h4 : i < 96 then span_ok S127_z6_23 i (by omega) (by omega) else span_ok S127_z6_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok S127_z6_25 i (by omega) (by omega) else (if h5 : i < 108 then span_ok S127_z6_26 i (by omega) (by omega) else span_ok S127_z6_27 i (by omega) (by omega))))) else (if h2 : i < 132 then (if h3 : i < 120 then (if h4 : i < 116 then span_ok S127_z6_28 i (by omega) (by omega) else span_ok S127_z6_29 i (by omega) (by omega)) else (if h4 : i < 124 then span_ok S127_z6_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok S127_z6_31 i (by omega) (by omega) else span_ok S127_z6_32 i (by omega) (by omega)))) else (if h3 : i < 140 then (if h4 : i < 136 then span_ok S127_z6_33 i (by omega) (by omega) else span_ok S127_z6_34 i (by omega) (by omega)) else (if h4 : i < 144 then span_ok S127_z6_35 i (by omega) (by omega) else (if h5 : i < 148 then span_ok S127_z6_36 i (by omega) (by omega) else span_ok S127_z6_37 i (by omega) (by omega)))))))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 4 32 = true := by decide +kernel
theorem S127_z7_9 : span (S127_Z 7) 4 36 = true := by decide +kernel
theorem S127_z7_10 : span (S127_Z 7) 4 40 = true := by decide +kernel
theorem S127_z7_11 : span (S127_Z 7) 4 44 = true := by decide +kernel
theorem S127_z7_12 : span (S127_Z 7) 4 48 = true := by decide +kernel
theorem S127_z7_13 : span (S127_Z 7) 4 52 = true := by decide +kernel
theorem S127_z7_14 : span (S127_Z 7) 4 56 = true := by decide +kernel
theorem S127_z7_15 : span (S127_Z 7) 4 60 = true := by decide +kernel
theorem S127_z7_16 : span (S127_Z 7) 4 64 = true := by decide +kernel
theorem S127_z7_17 : span (S127_Z 7) 4 68 = true := by decide +kernel
theorem S127_z7_18 : span (S127_Z 7) 4 72 = true := by decide +kernel
theorem S127_z7_19 : span (S127_Z 7) 4 76 = true := by decide +kernel
theorem S127_z7_20 : span (S127_Z 7) 4 80 = true := by decide +kernel
theorem S127_z7_21 : span (S127_Z 7) 4 84 = true := by decide +kernel
theorem S127_z7_22 : span (S127_Z 7) 4 88 = true := by decide +kernel
theorem S127_z7_23 : span (S127_Z 7) 4 92 = true := by decide +kernel
theorem S127_z7_24 : span (S127_Z 7) 4 96 = true := by decide +kernel
theorem S127_z7_25 : span (S127_Z 7) 4 100 = true := by decide +kernel
theorem S127_z7_26 : span (S127_Z 7) 4 104 = true := by decide +kernel
theorem S127_z7_27 : span (S127_Z 7) 4 108 = true := by decide +kernel
theorem S127_z7_28 : span (S127_Z 7) 4 112 = true := by decide +kernel
theorem S127_z7_29 : span (S127_Z 7) 4 116 = true := by decide +kernel
theorem S127_z7_30 : span (S127_Z 7) 4 120 = true := by decide +kernel
theorem S127_z7_31 : span (S127_Z 7) 4 124 = true := by decide +kernel
theorem S127_z7_32 : span (S127_Z 7) 4 128 = true := by decide +kernel
theorem S127_z7_33 : span (S127_Z 7) 4 132 = true := by decide +kernel
theorem S127_z7_34 : span (S127_Z 7) 4 136 = true := by decide +kernel
theorem S127_z7_35 : span (S127_Z 7) 4 140 = true := by decide +kernel
theorem S127_z7_36 : span (S127_Z 7) 4 144 = true := by decide +kernel
theorem S127_z7_37 : span (S127_Z 7) 4 148 = true := by decide +kernel
theorem S127_z7_38 : span (S127_Z 7) 4 152 = true := by decide +kernel
theorem S127_z7_39 : span (S127_Z 7) 4 156 = true := by decide +kernel
theorem S127_z7_40 : span (S127_Z 7) 4 160 = true := by decide +kernel
theorem S127_z7_41 : span (S127_Z 7) 4 164 = true := by decide +kernel
theorem S127_z7_42 : span (S127_Z 7) 4 168 = true := by decide +kernel
theorem S127_z7_43 : span (S127_Z 7) 4 172 = true := by decide +kernel
theorem S127_z7_44 : span (S127_Z 7) 4 176 = true := by decide +kernel
theorem S127_z7_45 : span (S127_Z 7) 4 180 = true := by decide +kernel
theorem S127_z7_46 : span (S127_Z 7) 4 184 = true := by decide +kernel
theorem S127_z7_47 : span (S127_Z 7) 4 188 = true := by decide +kernel
theorem S127_z7_48 : span (S127_Z 7) 4 192 = true := by decide +kernel
theorem S127_z7_49 : span (S127_Z 7) 4 196 = true := by decide +kernel
theorem S127_z7_50 : span (S127_Z 7) 4 200 = true := by decide +kernel
theorem S127_z7_51 : span (S127_Z 7) 4 204 = true := by decide +kernel
theorem S127_z7_52 : span (S127_Z 7) 4 208 = true := by decide +kernel
theorem S127_z7_53 : span (S127_Z 7) 4 212 = true := by decide +kernel
theorem S127_z7_54 : span (S127_Z 7) 4 216 = true := by decide +kernel
theorem S127_z7_55 : span (S127_Z 7) 4 220 = true := by decide +kernel
theorem S127_z7_56 : span (S127_Z 7) 4 224 = true := by decide +kernel
theorem S127_z7_57 : span (S127_Z 7) 4 228 = true := by decide +kernel
theorem S127_z7_58 : span (S127_Z 7) 4 232 = true := by decide +kernel
theorem S127_z7_59 : span (S127_Z 7) 4 236 = true := by decide +kernel
theorem S127_z7_60 : span (S127_Z 7) 4 240 = true := by decide +kernel
theorem S127_z7_61 : span (S127_Z 7) 4 244 = true := by decide +kernel
theorem S127_z7_62 : span (S127_Z 7) 4 248 = true := by decide +kernel
theorem S127_z7_63 : span (S127_Z 7) 4 252 = true := by decide +kernel
theorem S127_z7_64 : span (S127_Z 7) 4 256 = true := by decide +kernel
theorem S127_z7_65 : span (S127_Z 7) 4 260 = true := by decide +kernel
theorem S127_z7_66 : span (S127_Z 7) 4 264 = true := by decide +kernel
theorem S127_z7_67 : span (S127_Z 7) 4 268 = true := by decide +kernel
theorem S127_z7_68 : span (S127_Z 7) 4 272 = true := by decide +kernel
theorem S127_z7_69 : span (S127_Z 7) 2 276 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 278 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 140 then (if h1 : i < 68 then (if h2 : i < 32 then (if h3 : i < 16 then (if h4 : i < 8 then (if h5 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h5 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else span_ok S127_z7_3 i (by omega) (by omega))) else (if h4 : i < 24 then (if h5 : i < 20 then span_ok S127_z7_4 i (by omega) (by omega) else span_ok S127_z7_5 i (by omega) (by omega)) else (if h5 : i < 28 then span_ok S127_z7_6 i (by omega) (by omega) else span_ok S127_z7_7 i (by omega) (by omega)))) else (if h3 : i < 48 then (if h4 : i < 40 then (if h5 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega)) else (if h5 : i < 44 then span_ok S127_z7_10 i (by omega) (by omega) else span_ok S127_z7_11 i (by omega) (by omega))) else (if h4 : i < 56 then (if h5 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else span_ok S127_z7_13 i (by omega) (by omega)) else (if h5 : i < 60 then span_ok S127_z7_14 i (by omega) (by omega) else (if h6 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else span_ok S127_z7_16 i (by omega) (by omega)))))) else (if h2 : i < 104 then (if h3 : i < 84 then (if h4 : i < 76 then (if h5 : i < 72 then span_ok S127_z7_17 i (by omega) (by omega) else span_ok S127_z7_18 i (by omega) (by omega)) else (if h5 : i < 80 then span_ok S127_z7_19 i (by omega) (by omega) else span_ok S127_z7_20 i (by omega) (by omega))) else (if h4 : i < 92 then (if h5 : i < 88 then span_ok S127_z7_21 i (by omega) (by omega) else span_ok S127_z7_22 i (by omega) (by omega)) else (if h5 : i < 96 then span_ok S127_z7_23 i (by omega) (by omega) else (if h6 : i < 100 then span_ok S127_z7_24 i (by omega) (by omega) else span_ok S127_z7_25 i (by omega) (by omega))))) else (if h3 : i < 120 then (if h4 : i < 112 then (if h5 : i < 108 then span_ok S127_z7_26 i (by omega) (by omega) else span_ok S127_z7_27 i (by omega) (by omega)) else (if h5 : i < 116 then span_ok S127_z7_28 i (by omega) (by omega) else span_ok S127_z7_29 i (by omega) (by omega))) else (if h4 : i < 128 then (if h5 : i < 124 then span_ok S127_z7_30 i (by omega) (by omega) else span_ok S127_z7_31 i (by omega) (by omega)) else (if h5 : i < 132 then span_ok S127_z7_32 i (by omega) (by omega) else (if h6 : i < 136 then span_ok S127_z7_33 i (by omega) (by omega) else span_ok S127_z7_34 i (by omega) (by omega))))))) else (if h1 : i < 208 then (if h2 : i < 172 then (if h3 : i < 156 then (if h4 : i < 148 then (if h5 : i < 144 then span_ok S127_z7_35 i (by omega) (by omega) else span_ok S127_z7_36 i (by omega) (by omega)) else (if h5 : i < 152 then span_ok S127_z7_37 i (by omega) (by omega) else span_ok S127_z7_38 i (by omega) (by omega))) else (if h4 : i < 164 then (if h5 : i < 160 then span_ok S127_z7_39 i (by omega) (by omega) else span_ok S127_z7_40 i (by omega) (by omega)) else (if h5 : i < 168 then span_ok S127_z7_41 i (by omega) (by omega) else span_ok S127_z7_42 i (by omega) (by omega)))) else (if h3 : i < 188 then (if h4 : i < 180 then (if h5 : i < 176 then span_ok S127_z7_43 i (by omega) (by omega) else span_ok S127_z7_44 i (by omega) (by omega)) else (if h5 : i < 184 then span_ok S127_z7_45 i (by omega) (by omega) else span_ok S127_z7_46 i (by omega) (by omega))) else (if h4 : i < 196 then (if h5 : i < 192 then span_ok S127_z7_47 i (by omega) (by omega) else span_ok S127_z7_48 i (by omega) (by omega)) else (if h5 : i < 200 then span_ok S127_z7_49 i (by omega) (by omega) else (if h6 : i < 204 then span_ok S127_z7_50 i (by omega) (by omega) else span_ok S127_z7_51 i (by omega) (by omega)))))) else (if h2 : i < 244 then (if h3 : i < 224 then (if h4 : i < 216 then (if h5 : i < 212 then span_ok S127_z7_52 i (by omega) (by omega) else span_ok S127_z7_53 i (by omega) (by omega)) else (if h5 : i < 220 then span_ok S127_z7_54 i (by omega) (by omega) else span_ok S127_z7_55 i (by omega) (by omega))) else (if h4 : i < 232 then (if h5 : i < 228 then span_ok S127_z7_56 i (by omega) (by omega) else span_ok S127_z7_57 i (by omega) (by omega)) else (if h5 : i < 236 then span_ok S127_z7_58 i (by omega) (by omega) else (if h6 : i < 240 then span_ok S127_z7_59 i (by omega) (by omega) else span_ok S127_z7_60 i (by omega) (by omega))))) else (if h3 : i < 260 then (if h4 : i < 252 then (if h5 : i < 248 then span_ok S127_z7_61 i (by omega) (by omega) else span_ok S127_z7_62 i (by omega) (by omega)) else (if h5 : i < 256 then span_ok S127_z7_63 i (by omega) (by omega) else span_ok S127_z7_64 i (by omega) (by omega))) else (if h4 : i < 268 then (if h5 : i < 264 then span_ok S127_z7_65 i (by omega) (by omega) else span_ok S127_z7_66 i (by omega) (by omega)) else (if h5 : i < 272 then span_ok S127_z7_67 i (by omega) (by omega) else (if h6 : i < 276 then span_ok S127_z7_68 i (by omega) (by omega) else span_ok S127_z7_69 i (by omega) (by omega))))))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 4 20 = true := by decide +kernel
theorem S127_z8_6 : span (S127_Z 8) 4 24 = true := by decide +kernel
theorem S127_z8_7 : span (S127_Z 8) 4 28 = true := by decide +kernel
theorem S127_z8_8 : span (S127_Z 8) 4 32 = true := by decide +kernel
theorem S127_z8_9 : span (S127_Z 8) 4 36 = true := by decide +kernel
theorem S127_z8_10 : span (S127_Z 8) 4 40 = true := by decide +kernel
theorem S127_z8_11 : span (S127_Z 8) 4 44 = true := by decide +kernel
theorem S127_z8_12 : span (S127_Z 8) 4 48 = true := by decide +kernel
theorem S127_z8_13 : span (S127_Z 8) 4 52 = true := by decide +kernel
theorem S127_z8_14 : span (S127_Z 8) 4 56 = true := by decide +kernel
theorem S127_z8_15 : span (S127_Z 8) 4 60 = true := by decide +kernel
theorem S127_z8_16 : span (S127_Z 8) 4 64 = true := by decide +kernel
theorem S127_z8_17 : span (S127_Z 8) 4 68 = true := by decide +kernel
theorem S127_z8_18 : span (S127_Z 8) 4 72 = true := by decide +kernel
theorem S127_z8_19 : span (S127_Z 8) 4 76 = true := by decide +kernel
theorem S127_z8_20 : span (S127_Z 8) 4 80 = true := by decide +kernel
theorem S127_z8_21 : span (S127_Z 8) 4 84 = true := by decide +kernel
theorem S127_z8_22 : span (S127_Z 8) 4 88 = true := by decide +kernel
theorem S127_z8_23 : span (S127_Z 8) 4 92 = true := by decide +kernel
theorem S127_z8_24 : span (S127_Z 8) 4 96 = true := by decide +kernel
theorem S127_z8_25 : span (S127_Z 8) 4 100 = true := by decide +kernel
theorem S127_z8_26 : span (S127_Z 8) 4 104 = true := by decide +kernel
theorem S127_z8_27 : span (S127_Z 8) 4 108 = true := by decide +kernel
theorem S127_z8_28 : span (S127_Z 8) 4 112 = true := by decide +kernel
theorem S127_z8_29 : span (S127_Z 8) 4 116 = true := by decide +kernel
theorem S127_z8_30 : span (S127_Z 8) 4 120 = true := by decide +kernel
theorem S127_z8_31 : span (S127_Z 8) 4 124 = true := by decide +kernel
theorem S127_z8_32 : span (S127_Z 8) 4 128 = true := by decide +kernel
theorem S127_z8_33 : span (S127_Z 8) 1 132 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 133 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 68 then (if h1 : i < 32 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else span_ok S127_z8_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok S127_z8_4 i (by omega) (by omega) else span_ok S127_z8_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok S127_z8_6 i (by omega) (by omega) else span_ok S127_z8_7 i (by omega) (by omega)))) else (if h2 : i < 48 then (if h3 : i < 40 then (if h4 : i < 36 then span_ok S127_z8_8 i (by omega) (by omega) else span_ok S127_z8_9 i (by omega) (by omega)) else (if h4 : i < 44 then span_ok S127_z8_10 i (by omega) (by omega) else span_ok S127_z8_11 i (by omega) (by omega))) else (if h3 : i < 56 then (if h4 : i < 52 then span_ok S127_z8_12 i (by omega) (by omega) else span_ok S127_z8_13 i (by omega) (by omega)) else (if h4 : i < 60 then span_ok S127_z8_14 i (by omega) (by omega) else (if h5 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else span_ok S127_z8_16 i (by omega) (by omega)))))) else (if h1 : i < 100 then (if h2 : i < 84 then (if h3 : i < 76 then (if h4 : i < 72 then span_ok S127_z8_17 i (by omega) (by omega) else span_ok S127_z8_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok S127_z8_19 i (by omega) (by omega) else span_ok S127_z8_20 i (by omega) (by omega))) else (if h3 : i < 92 then (if h4 : i < 88 then span_ok S127_z8_21 i (by omega) (by omega) else span_ok S127_z8_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok S127_z8_23 i (by omega) (by omega) else span_ok S127_z8_24 i (by omega) (by omega)))) else (if h2 : i < 116 then (if h3 : i < 108 then (if h4 : i < 104 then span_ok S127_z8_25 i (by omega) (by omega) else span_ok S127_z8_26 i (by omega) (by omega)) else (if h4 : i < 112 then span_ok S127_z8_27 i (by omega) (by omega) else span_ok S127_z8_28 i (by omega) (by omega))) else (if h3 : i < 124 then (if h4 : i < 120 then span_ok S127_z8_29 i (by omega) (by omega) else span_ok S127_z8_30 i (by omega) (by omega)) else (if h4 : i < 128 then span_ok S127_z8_31 i (by omega) (by omega) else (if h5 : i < 132 then span_ok S127_z8_32 i (by omega) (by omega) else span_ok S127_z8_33 i (by omega) (by omega)))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 4 12 = true := by decide +kernel
theorem S127_z9_4 : span (S127_Z 9) 4 16 = true := by decide +kernel
theorem S127_z9_5 : span (S127_Z 9) 1 20 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 21 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z9_1 i (by omega) (by omega) else span_ok S127_z9_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok S127_z9_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok S127_z9_4 i (by omega) (by omega) else span_ok S127_z9_5 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z10 : ∀ i, 0 ≤ i → i < 1 → S127_Z 10 i = true :=
  span_ok (by decide +kernel : span (S127_Z 10) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S127_NN s, S127_Z s i = true := by
  interval_cases s
  · exact fun i hi => S127_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z9 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z10 i (Nat.zero_le i) hi
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 5 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 11 :=
  noCircuit_gen (cap := 10) (pairs := S127_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) S127_proper_failG S127_noRunFull
theorem low_127 : Lower dom_127 roots_127 goalT 11 := S127_noCircuit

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_110076__k11_aux

theorem PEqualNP.Outside.V_meta_110076__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929755437664963059653804032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929755437664963059653804032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110076__k11_aux.upper, PEqualNP.Outside.V_meta_110076__k11_aux.lower⟩
