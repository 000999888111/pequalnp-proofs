import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110071__k11_aux

def tabT : ℕ := 0xfffffffffff0fff0 * 2 ^ 64 + 0xffffccccffe0c000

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

def dom_d77_4 : Nat := 22518341739479120
set_option maxRecDepth 100000 in
def roots_d77_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd77_4_pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (20, 22), (20, 52), (36, 38), (36, 52)]
set_option maxRecDepth 100000 in
def Sd77_4_r1sG : List Nat := [6, 6, 20, 20, 36, 36]
set_option maxRecDepth 100000 in
def Sd77_4_r2sG : List Nat := [22, 38, 22, 52, 38, 52]
def Sd77_4_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd77_4_pool6G : List Nat := []
def Sd77_4_xsM : List Nat := roots_d77_4.map (· &&& dom_d77_4)
def Sd77_4_goalM : Nat := goalT &&& dom_d77_4
def Sd77_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd77_4_dictT : Nat → List Nat
  | 0 => [18014673391583296, 22517998142095360, 22518341734236160]
  | _ => []
def Sd77_4_wireAt (i : Nat) : Nat := (Sd77_4_dictT (i / 64)).getD (i % 64) 0
def Sd77_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd77_4_stT_L2
  | 3 => Sd77_4_stT_L3
  | _ => fun _ => []
def Sd77_4_SS (s j : Nat) : List Nat := ((Sd77_4_stT s (j / 64)).getD (j % 64) []).map Sd77_4_wireAt
def Sd77_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd77_4_SS s j).map (fun w => (w, projBit Sd77_4_r1sG w, projBit Sd77_4_r2sG w))
theorem Sd77_4_SD_eq (s j : Nat) :
    Sd77_4_SD s j = (Sd77_4_SS s j).map (fun w => (w, projBit Sd77_4_r1sG w, projBit Sd77_4_r2sG w)) := rfl
def Sd77_4_htAt (s i : Nat) : Nat := hk 0 (Sd77_4_SS s i)
def Sd77_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd77_4_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd77_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd77_4_btT : Nat → Nat → List Nat
  | 2 => Sd77_4_btT_L2
  | 3 => Sd77_4_btT_L3
  | _ => fun _ => []
def Sd77_4_btAt (s b : Nat) : Nat := (Sd77_4_btT s (b / 64)).getD (b % 64) 0
def Sd77_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd77_4_htAt s) (Sd77_4_NN s) h1 4 (Sd77_4_btAt s (h1 % Sd77_4_BM s))
def Sd77_4_idx (s : Nat) (zs : List Nat) : Nat := Sd77_4_idxH s (hk 0 zs)
def Sd77_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd77_4_CM : Nat → Nat
  | _ => 1
def Sd77_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_4_cbAt (s b : Nat) : Nat := (Sd77_4_cbT s (b / 64)).getD (b % 64) 0
def Sd77_4_cpAt (s i : Nat) : Nat := (Sd77_4_cpT s (i / 64)).getD (i % 64) 0
def Sd77_4_cvAt (k : Nat) : Nat :=
  let e := (Sd77_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd77_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd77_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd77_4_cpAt s) (fun k => Sd77_4_checkCutByIdx s ws (Sd77_4_cvAt k)) (h1 / Sd77_4_CM s) 12
    (Sd77_4_cbAt s (h1 % Sd77_4_CM s)) (Sd77_4_cbAt s (h1 % Sd77_4_CM s + 1))
def Sd77_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd77_4_cutHitH s (hk 0 ws) ws
theorem Sd77_4_cutHitH_sound {u ys} (h : Sd77_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d77_4 Sd77_4_goalM u ys := by
  unfold Sd77_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd77_4_checkCutByIdx u ys (Sd77_4_cvAt k) = true := hk1
  unfold Sd77_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd77_4_cutHit_sound {u ys} (h : Sd77_4_cutHit u ys = true) : ¬ RunD dom_d77_4 Sd77_4_goalM u ys := Sd77_4_cutHitH_sound h
def Sd77_4_symsG : List (List (Nat × Nat)) := []
theorem Sd77_4_symsG_ok : Sd77_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d77_4 == dom_d77_4) && (applyMoves ms Sd77_4_goalM == Sd77_4_goalM)) = true := by decide +kernel
def Sd77_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd77_4_xsG : List Nat := [18014673391583296, 22517998142095360, 22518341734236160]
def Sd77_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd77_4_symsG cz (hk 0 cz)
def Sd77_4_oriC (zs : List Nat) : List Nat := capply dom_d77_4 Sd77_4_goalM (csel (ckeys Sd77_4_xsG Sd77_4_goalM zs) Sd77_4_netG) zs
def Sd77_4_ori (zs : List Nat) : List Nat := Sd77_4_oriP (Sd77_4_oriC zs)
theorem Sd77_4_ori_ok {u ys} (h : RunD dom_d77_4 Sd77_4_goalM u ys) : RunD dom_d77_4 Sd77_4_goalM u (Sd77_4_ori ys) :=
  pickMin_runD 0 (Sd77_4_oriC ys) (capply_runD (csel (ckeys Sd77_4_xsG Sd77_4_goalM ys) Sd77_4_netG) ys h) Sd77_4_symsG (Sd77_4_oriC ys) (hk 0 (Sd77_4_oriC ys)) Sd77_4_symsG_ok (capply_runD (csel (ckeys Sd77_4_xsG Sd77_4_goalM ys) Sd77_4_netG) ys h)
def Sd77_4_Z (s : Nat) := bar dom_d77_4 Sd77_4_goalM Sd77_4_pairsG Sd77_4_r1sG Sd77_4_r2sG Sd77_4_mpG Sd77_4_SD Sd77_4_SS Sd77_4_NN Sd77_4_htAt Sd77_4_idxH Sd77_4_ori 0 Sd77_4_pool6G Sd77_4_cutHitH s
theorem Sd77_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd77_4_Z 0 i = true := by omega
theorem Sd77_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd77_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd77_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd77_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd77_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd77_4_Z 3) 1 0 = true)
theorem Sd77_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd77_4_NN s, Sd77_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd77_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_4_z3 i (Nat.zero_le i) hi
def Sd77_4_RootG (s : Nat) : Bool :=
  scr dom_d77_4 Sd77_4_goalM s Sd77_4_pool6G Sd77_4_xsM || Sd77_4_cutHit s (Sd77_4_ori Sd77_4_xsM) || found Sd77_4_SS Sd77_4_NN Sd77_4_idx s (Sd77_4_ori Sd77_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_4_rootChecked : span Sd77_4_RootG 2 2 = true := by decide +kernel
theorem Sd77_4_proper_failG : ∀ zs ∈ Sd77_4_xsM.sublists, zs ≠ Sd77_4_xsM → unorientedCov Sd77_4_pairsG zs = false := by decide +kernel
theorem Sd77_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d77_4 Sd77_4_goalM s Sd77_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd77_4_rootChecked s hmin (by omega)
  unfold Sd77_4_RootG at hr
  rw [scr_no Sd77_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd77_4_cutHit_sound hcut (Sd77_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd77_4_SD_eq (by decide +kernel) Sd77_4_ori_ok Sd77_4_cutHitH_sound Sd77_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd77_4_ori_ok h))
theorem Sd77_4_noCircuit : Lower dom_d77_4 roots_d77_4 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd77_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd77_4_proper_failG Sd77_4_noRunFull
theorem low_d77_4 : Lower dom_d77_4 roots_d77_4 goalT 4 := Sd77_4_noCircuit

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((22518341739479120 * 18446744073709551616 + 0), 4, 68)] (by decide +kernel) (by decide +kernel) low_d77_4

def dom_d25_0 : Nat := (365072220245 * 18446744073709551616 + 365072220245)
set_option maxRecDepth 100000 in
def roots_d25_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd25_0_pairsG : List (Nat × Nat) := [(2, 34), (4, 68), (6, 38), (6, 70), (32, 34), (32, 96), (36, 38), (36, 100), (64, 68), (64, 96), (66, 70), (66, 98)]
set_option maxRecDepth 100000 in
def Sd25_0_r1sG : List Nat := [2, 4, 6, 6, 32, 32, 36, 36, 64, 64, 66, 66]
set_option maxRecDepth 100000 in
def Sd25_0_r2sG : List Nat := [34, 68, 38, 70, 34, 96, 38, 100, 68, 96, 70, 98]
def Sd25_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd25_0_pool6G : List Nat := []
def Sd25_0_xsM : List Nat := roots_d25_0.map (· &&& dom_d25_0)
def Sd25_0_goalM : Nat := goalT &&& dom_d25_0
def Sd25_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd25_0_dictT : Nat → List Nat
  | 0 => [(292057776196 * 18446744073709551616 + 292057776196), (343597383760 * 18446744073709551616 + 343597383760), (365072220160 * 18446744073709551616 + 365072220160), (365072220245 * 18446744073709551616 + 0)]
  | _ => []
def Sd25_0_wireAt (i : Nat) : Nat := (Sd25_0_dictT (i / 64)).getD (i % 64) 0
def Sd25_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd25_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd25_0_stT_L3
  | _ => fun _ => []
def Sd25_0_SS (s j : Nat) : List Nat := ((Sd25_0_stT s (j / 64)).getD (j % 64) []).map Sd25_0_wireAt
def Sd25_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_0_SS s j).map (fun w => (w, projBit Sd25_0_r1sG w, projBit Sd25_0_r2sG w))
theorem Sd25_0_SD_eq (s j : Nat) :
    Sd25_0_SD s j = (Sd25_0_SS s j).map (fun w => (w, projBit Sd25_0_r1sG w, projBit Sd25_0_r2sG w)) := rfl
def Sd25_0_htAt (s i : Nat) : Nat := hk 0 (Sd25_0_SS s i)
def Sd25_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd25_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd25_0_btT : Nat → Nat → List Nat
  | 3 => Sd25_0_btT_L3
  | _ => fun _ => []
def Sd25_0_btAt (s b : Nat) : Nat := (Sd25_0_btT s (b / 64)).getD (b % 64) 0
def Sd25_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd25_0_htAt s) (Sd25_0_NN s) h1 4 (Sd25_0_btAt s (h1 % Sd25_0_BM s))
def Sd25_0_idx (s : Nat) (zs : List Nat) : Nat := Sd25_0_idxH s (hk 0 zs)
def Sd25_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd25_0_CM : Nat → Nat
  | _ => 1
def Sd25_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_0_cbAt (s b : Nat) : Nat := (Sd25_0_cbT s (b / 64)).getD (b % 64) 0
def Sd25_0_cpAt (s i : Nat) : Nat := (Sd25_0_cpT s (i / 64)).getD (i % 64) 0
def Sd25_0_cvAt (k : Nat) : Nat :=
  let e := (Sd25_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd25_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd25_0_cpAt s) (fun k => Sd25_0_checkCutByIdx s ws (Sd25_0_cvAt k)) (h1 / Sd25_0_CM s) 12
    (Sd25_0_cbAt s (h1 % Sd25_0_CM s)) (Sd25_0_cbAt s (h1 % Sd25_0_CM s + 1))
def Sd25_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_0_cutHitH s (hk 0 ws) ws
theorem Sd25_0_cutHitH_sound {u ys} (h : Sd25_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_0 Sd25_0_goalM u ys := by
  unfold Sd25_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd25_0_checkCutByIdx u ys (Sd25_0_cvAt k) = true := hk1
  unfold Sd25_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd25_0_cutHit_sound {u ys} (h : Sd25_0_cutHit u ys = true) : ¬ RunD dom_d25_0 Sd25_0_goalM u ys := Sd25_0_cutHitH_sound h
def Sd25_0_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446744069414584320, 32)]]
theorem Sd25_0_symsG_ok : Sd25_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d25_0 == dom_d25_0) && (applyMoves ms Sd25_0_goalM == Sd25_0_goalM)) = true := by decide +kernel
def Sd25_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd25_0_xsG : List Nat := []
def Sd25_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd25_0_symsG cz (hk 0 cz)
def Sd25_0_oriC (zs : List Nat) : List Nat := capply dom_d25_0 Sd25_0_goalM (csel (ckeys Sd25_0_xsG Sd25_0_goalM zs) Sd25_0_netG) zs
def Sd25_0_ori (zs : List Nat) : List Nat := Sd25_0_oriP (Sd25_0_oriC zs)
theorem Sd25_0_ori_ok {u ys} (h : RunD dom_d25_0 Sd25_0_goalM u ys) : RunD dom_d25_0 Sd25_0_goalM u (Sd25_0_ori ys) :=
  pickMin_runD 0 (Sd25_0_oriC ys) (capply_runD (csel (ckeys Sd25_0_xsG Sd25_0_goalM ys) Sd25_0_netG) ys h) Sd25_0_symsG (Sd25_0_oriC ys) (hk 0 (Sd25_0_oriC ys)) Sd25_0_symsG_ok (capply_runD (csel (ckeys Sd25_0_xsG Sd25_0_goalM ys) Sd25_0_netG) ys h)
def Sd25_0_Z (s : Nat) := bar dom_d25_0 Sd25_0_goalM Sd25_0_pairsG Sd25_0_r1sG Sd25_0_r2sG Sd25_0_mpG Sd25_0_SD Sd25_0_SS Sd25_0_NN Sd25_0_htAt Sd25_0_idxH Sd25_0_ori 0 Sd25_0_pool6G Sd25_0_cutHitH s
theorem Sd25_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_0_Z 0 i = true := by omega
theorem Sd25_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_0_Z 1 i = true := by omega
theorem Sd25_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd25_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_0_Z 3) 1 0 = true)
theorem Sd25_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd25_0_NN s, Sd25_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_0_z3 i (Nat.zero_le i) hi
def Sd25_0_RootG (s : Nat) : Bool :=
  scr dom_d25_0 Sd25_0_goalM s Sd25_0_pool6G Sd25_0_xsM || Sd25_0_cutHit s (Sd25_0_ori Sd25_0_xsM) || found Sd25_0_SS Sd25_0_NN Sd25_0_idx s (Sd25_0_ori Sd25_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_0_rootChecked : span Sd25_0_RootG 1 3 = true := by decide +kernel
theorem Sd25_0_proper_failG : ∀ zs ∈ Sd25_0_xsM.sublists, zs ≠ Sd25_0_xsM → unorientedCov Sd25_0_pairsG zs = false := by decide +kernel
theorem Sd25_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d25_0 Sd25_0_goalM s Sd25_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_0_rootChecked s hmin (by omega)
  unfold Sd25_0_RootG at hr
  rw [scr_no Sd25_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_0_cutHit_sound hcut (Sd25_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_0_SD_eq (by decide +kernel) Sd25_0_ori_ok Sd25_0_cutHitH_sound Sd25_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_0_ori_ok h))
theorem Sd25_0_noCircuit : Lower dom_d25_0 roots_d25_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd25_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd25_0_proper_failG Sd25_0_noRunFull
theorem low_d25_0 : Lower dom_d25_0 roots_d25_0 goalT 4 := Sd25_0_noCircuit

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_0 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446744069414584320, 32)]
theorem lowT_d11_0 : Lower dom_d25_0 roots_d25_0 (applyMoves isoMv_d11_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d25_0
theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 4 :=
  lower_iso isoMv_d11_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_0

def dom_d73_0 : Nat := 23925738098196565
set_option maxRecDepth 100000 in
def roots_d73_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_0 : Lower dom_d73_0 roots_d73_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(22518341739479120, 18, 22)] (by decide +kernel) (by decide +kernel) low_d77_4

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_0_pairsG : List (Nat × Nat) := [(2, 34), (4, 68), (6, 22), (6, 38), (6, 70), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (20, 84), (32, 34), (32, 48), (32, 96), (36, 38), (36, 52), (36, 100), (64, 68), (64, 96), (66, 70), (66, 98), (80, 84), (80, 112), (82, 86), (82, 114)]
set_option maxRecDepth 100000 in
def Sd9_0_r1sG : List Nat := [2, 4, 6, 6, 6, 16, 18, 18, 20, 20, 20, 32, 32, 32, 36, 36, 36, 64, 64, 66, 66, 80, 80, 82, 82]
set_option maxRecDepth 100000 in
def Sd9_0_r2sG : List Nat := [34, 68, 22, 38, 70, 48, 22, 50, 22, 52, 84, 34, 48, 96, 38, 52, 100, 68, 96, 70, 98, 84, 112, 86, 114]
def Sd9_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd9_0_pool6G : List Nat := []
def Sd9_0_xsM : List Nat := roots_d9_0.map (· &&& dom_d9_0)
def Sd9_0_goalM : Nat := goalT &&& dom_d9_0
def Sd9_0_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd9_0_dictT : Nat → List Nat
  | 0 => [(5242960 * 18446744073709551616 + 5242960), (19140590478557252 * 18446744073709551616 + 19140590478557252), (23925373025976320 * 18446744073709551616 + 23925373025976320), (23925738092625920 * 18446744073709551616 + 23925738092625920), (23925738098196565 * 18446744073709551616 + 0), (22518341739479120 * 18446744073709551616 + 22518341739479120), (23925738097082436 * 18446744073709551616 + 23925738097082436), (5570645 * 18446744073709551616 + 5570645), (365072220245 * 18446744073709551616 + 365072220245), (23925665083752516 * 18446744073709551616 + 23925665083752516)]
  | _ => []
def Sd9_0_wireAt (i : Nat) : Nat := (Sd9_0_dictT (i / 64)).getD (i % 64) 0
def Sd9_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd9_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[1, 5, 2, 3, 6, 4], [7, 1, 5, 2, 3, 4], [8, 1, 5, 3, 4], [1, 5, 2, 9, 3, 4], [7, 1, 5, 2, 4]]
  | _ => []
def Sd9_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 5, 2, 3, 4]]
  | _ => []
def Sd9_0_stT : Nat → Nat → List (List Nat)
  | 4 => Sd9_0_stT_L4
  | 5 => Sd9_0_stT_L5
  | 6 => Sd9_0_stT_L6
  | _ => fun _ => []
def Sd9_0_SS (s j : Nat) : List Nat := ((Sd9_0_stT s (j / 64)).getD (j % 64) []).map Sd9_0_wireAt
def Sd9_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_0_SS s j).map (fun w => (w, projBit Sd9_0_r1sG w, projBit Sd9_0_r2sG w))
theorem Sd9_0_SD_eq (s j : Nat) :
    Sd9_0_SD s j = (Sd9_0_SS s j).map (fun w => (w, projBit Sd9_0_r1sG w, projBit Sd9_0_r2sG w)) := rfl
def Sd9_0_htAt (s i : Nat) : Nat := hk 0 (Sd9_0_SS s i)
def Sd9_0_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd9_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_0_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 4, 4, 4, 5]
  | _ => []
def Sd9_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_0_btT : Nat → Nat → List Nat
  | 4 => Sd9_0_btT_L4
  | 5 => Sd9_0_btT_L5
  | 6 => Sd9_0_btT_L6
  | _ => fun _ => []
def Sd9_0_btAt (s b : Nat) : Nat := (Sd9_0_btT s (b / 64)).getD (b % 64) 0
def Sd9_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_0_htAt s) (Sd9_0_NN s) h1 4 (Sd9_0_btAt s (h1 % Sd9_0_BM s))
def Sd9_0_idx (s : Nat) (zs : List Nat) : Nat := Sd9_0_idxH s (hk 0 zs)
def Sd9_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (1, 0), (3, 0)]
  | _ => []
def Sd9_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd9_0_cpT_L4 : Nat → List Nat
  | 0 => [59651987341313, 64036350394370, 24768834174976, 64754451677186]
  | _ => []
def Sd9_0_cpT_L5 : Nat → List Nat
  | 0 => [3029209972737, 16268723814401, 24746891280387, 24256614891521, 18165540454401, 15515597209603, 19773819977729, 3028042252291, 3616870236161, 14680113872897, 8408935759875, 9657918095362, 7691624316928, 5143996661761, 24635237203970, 1078709846019, 6384711761923, 23188378419201, 24540327116800, 25203285688321]
  | _ => []
def Sd9_0_cpT : Nat → Nat → List Nat
  | 4 => Sd9_0_cpT_L4
  | 5 => Sd9_0_cpT_L5
  | _ => fun _ => []
def Sd9_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 4]
  | _ => []
def Sd9_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 4, 5, 7, 10, 12, 13, 15, 20]
  | _ => []
def Sd9_0_cbT : Nat → Nat → List Nat
  | 4 => Sd9_0_cbT_L4
  | 5 => Sd9_0_cbT_L5
  | _ => fun _ => []
def Sd9_0_cbAt (s b : Nat) : Nat := (Sd9_0_cbT s (b / 64)).getD (b % 64) 0
def Sd9_0_cpAt (s i : Nat) : Nat := (Sd9_0_cpT s (i / 64)).getD (i % 64) 0
def Sd9_0_cvAt (k : Nat) : Nat :=
  let e := (Sd9_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 1 => checkCutEntry dom_d25_0 roots_d25_0 4 s ws hint
  | 2 => checkCutEntry dom_d11_0 roots_d11_0 4 s ws hint
  | 3 => checkCutEntry dom_d73_0 roots_d73_0 5 s ws hint
  | _ => false
def Sd9_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd9_0_cpAt s) (fun k => Sd9_0_checkCutByIdx s ws (Sd9_0_cvAt k)) (h1 / Sd9_0_CM s) 12
    (Sd9_0_cbAt s (h1 % Sd9_0_CM s)) (Sd9_0_cbAt s (h1 % Sd9_0_CM s + 1))
def Sd9_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_0_cutHitH s (hk 0 ws) ws
theorem Sd9_0_cutHitH_sound {u ys} (h : Sd9_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_0 Sd9_0_goalM u ys := by
  unfold Sd9_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd9_0_checkCutByIdx u ys (Sd9_0_cvAt k) = true := hk1
  unfold Sd9_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_0 _ hc
  · contradiction
theorem Sd9_0_cutHit_sound {u ys} (h : Sd9_0_cutHit u ys = true) : ¬ RunD dom_d9_0 Sd9_0_goalM u ys := Sd9_0_cutHitH_sound h
def Sd9_0_symsG : List (List (Nat × Nat)) := []
theorem Sd9_0_symsG_ok : Sd9_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_0 == dom_d9_0) && (applyMoves ms Sd9_0_goalM == Sd9_0_goalM)) = true := by decide +kernel
def Sd9_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd9_0_xsG : List Nat := [(19140590478557252 * 18446744073709551616 + 19140590478557252), (23925373025976320 * 18446744073709551616 + 23925373025976320)]
def Sd9_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_0_symsG cz (hk 0 cz)
def Sd9_0_oriC (zs : List Nat) : List Nat := capply dom_d9_0 Sd9_0_goalM (csel (ckeys Sd9_0_xsG Sd9_0_goalM zs) Sd9_0_netG) zs
def Sd9_0_ori (zs : List Nat) : List Nat := Sd9_0_oriP (Sd9_0_oriC zs)
theorem Sd9_0_ori_ok {u ys} (h : RunD dom_d9_0 Sd9_0_goalM u ys) : RunD dom_d9_0 Sd9_0_goalM u (Sd9_0_ori ys) :=
  pickMin_runD 0 (Sd9_0_oriC ys) (capply_runD (csel (ckeys Sd9_0_xsG Sd9_0_goalM ys) Sd9_0_netG) ys h) Sd9_0_symsG (Sd9_0_oriC ys) (hk 0 (Sd9_0_oriC ys)) Sd9_0_symsG_ok (capply_runD (csel (ckeys Sd9_0_xsG Sd9_0_goalM ys) Sd9_0_netG) ys h)
def Sd9_0_Z (s : Nat) := bar dom_d9_0 Sd9_0_goalM Sd9_0_pairsG Sd9_0_r1sG Sd9_0_r2sG Sd9_0_mpG Sd9_0_SD Sd9_0_SS Sd9_0_NN Sd9_0_htAt Sd9_0_idxH Sd9_0_ori 0 Sd9_0_pool6G Sd9_0_cutHitH s
theorem Sd9_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 0 i = true := by omega
theorem Sd9_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 1 i = true := by omega
theorem Sd9_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 2 i = true := by omega
theorem Sd9_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_0_z4 : ∀ i, 0 ≤ i → i < 1 → Sd9_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd9_0_Z 4) 1 0 = true)
theorem Sd9_0_z5_0 : span (Sd9_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd9_0_z5_1 : span (Sd9_0_Z 5) 1 4 = true := by decide +kernel
theorem Sd9_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd9_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd9_0_z5_0 i (by omega) (by omega) else span_ok Sd9_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd9_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd9_0_Z 6) 1 0 = true)
theorem Sd9_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd9_0_NN s, Sd9_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_0_z6 i (Nat.zero_le i) hi
def Sd9_0_RootG (s : Nat) : Bool :=
  scr dom_d9_0 Sd9_0_goalM s Sd9_0_pool6G Sd9_0_xsM || Sd9_0_cutHit s (Sd9_0_ori Sd9_0_xsM) || found Sd9_0_SS Sd9_0_NN Sd9_0_idx s (Sd9_0_ori Sd9_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_0_rootChecked : span Sd9_0_RootG 3 4 = true := by decide +kernel
theorem Sd9_0_proper_failG : ∀ zs ∈ Sd9_0_xsM.sublists, zs ≠ Sd9_0_xsM → unorientedCov Sd9_0_pairsG zs = false := by decide +kernel
theorem Sd9_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d9_0 Sd9_0_goalM s Sd9_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_0_rootChecked s hmin (by omega)
  unfold Sd9_0_RootG at hr
  rw [scr_no Sd9_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_0_cutHit_sound hcut (Sd9_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_0_SD_eq (by decide +kernel) Sd9_0_ori_ok Sd9_0_cutHitH_sound Sd9_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_0_ori_ok h))
theorem Sd9_0_noCircuit : Lower dom_d9_0 roots_d9_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd9_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd9_0_proper_failG Sd9_0_noRunFull
theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 7 := Sd9_0_noCircuit

def dom_d51_2 : Nat := (17476 * 18446744073709551616 + 17476)
set_option maxRecDepth 100000 in
def roots_d51_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_2 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]
theorem lowT_d51_2 : Lower dom_d77_4 roots_d77_4 (applyMoves isoMv_d51_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_4
theorem low_d51_2 : Lower dom_d51_2 roots_d51_2 goalT 4 :=
  lower_iso isoMv_d51_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_2

def dom_d19_2 : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
set_option maxRecDepth 100000 in
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848464896 * 18446744073709551616 + 75058848464896), 2, 34)] (by decide +kernel) (by decide +kernel) low_d51_2

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056694140731392 * 18446744073709551616 + 4919056694140731392), 6, 22)] (by decide +kernel) (by decide +kernel) low_d19_2

def dom_d35_2 : Nat := (1145324612 * 18446744073709551616 + 1145324612)
set_option maxRecDepth 100000 in
def roots_d35_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_2 : Lower dom_d35_2 roots_d35_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1145307136 * 18446744073709551616 + 1145307136), 6, 22)] (by decide +kernel) (by decide +kernel) low_d51_2

def dom_d101_4 : Nat := 1347440720
set_option maxRecDepth 100000 in
def roots_d101_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d101_4 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d101_4 : Lower dom_d77_4 roots_d77_4 (applyMoves isoMv_d101_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_4
theorem low_d101_4 : Lower dom_d101_4 roots_d101_4 goalT 4 :=
  lower_iso isoMv_d101_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d101_4

def dom_d37_4 : Nat := (1347440720 * 18446744073709551616 + 1347440720)
set_option maxRecDepth 100000 in
def roots_d37_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_4 : Lower dom_d37_4 roots_d37_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1347440720 * 18446744073709551616 + 0), 4, 68)] (by decide +kernel) (by decide +kernel) low_d101_4

def dom_d49_0 : Nat := (21845 * 18446744073709551616 + 21845)
set_option maxRecDepth 100000 in
def roots_d49_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_0 : Lower dom_d49_0 roots_d49_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17476 * 18446744073709551616 + 17476), 12, 14)] (by decide +kernel) (by decide +kernel) low_d51_2

def dom_d99_2 : Nat := 1145324612
set_option maxRecDepth 100000 in
def roots_d99_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d99_2 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d99_2 : Lower dom_d77_4 roots_d77_4 (applyMoves isoMv_d99_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_4
theorem low_d99_2 : Lower dom_d99_2 roots_d99_2 goalT 4 :=
  lower_iso isoMv_d99_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d99_2

def dom_d97_0 : Nat := 1431655765
set_option maxRecDepth 100000 in
def roots_d97_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_0 : Lower dom_d97_0 roots_d97_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1145324612, 12, 14)] (by decide +kernel) (by decide +kernel) low_d99_2

def dom_d33_0 : Nat := (1431655765 * 18446744073709551616 + 1431655765)
set_option maxRecDepth 100000 in
def roots_d33_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_0_pairsG : List (Nat × Nat) := [(4, 68), (6, 14), (6, 22), (6, 70), (8, 24), (8, 72), (10, 14), (10, 26), (10, 74), (12, 14), (12, 28), (12, 76), (16, 24), (18, 22), (18, 26), (20, 22), (20, 28), (20, 84), (64, 68), (64, 72), (66, 70), (66, 74), (80, 84), (80, 88), (82, 86), (82, 90)]
set_option maxRecDepth 100000 in
def Sd33_0_r1sG : List Nat := [4, 6, 6, 6, 8, 8, 10, 10, 10, 12, 12, 12, 16, 18, 18, 20, 20, 20, 64, 64, 66, 66, 80, 80, 82, 82]
set_option maxRecDepth 100000 in
def Sd33_0_r2sG : List Nat := [68, 14, 22, 70, 24, 72, 14, 26, 74, 14, 28, 76, 24, 22, 26, 22, 28, 84, 68, 72, 70, 74, 84, 88, 86, 90]
def Sd33_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd33_0_pool6G : List Nat := []
def Sd33_0_xsM : List Nat := roots_d33_0.map (· &&& dom_d33_0)
def Sd33_0_goalM : Nat := goalT &&& dom_d33_0
def Sd33_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd33_0_dictT : Nat → List Nat
  | 0 => [(5570645 * 18446744073709551616 + 5570645), (1145324612 * 18446744073709551616 + 1145324612), (1347440720 * 18446744073709551616 + 1347440720), (1431633920 * 18446744073709551616 + 1431633920), (1431655765 * 18446744073709551616 + 0), (1426085120 * 18446744073709551616 + 1426085120)]
  | _ => []
def Sd33_0_wireAt (i : Nat) : Nat := (Sd33_0_dictT (i / 64)).getD (i % 64) 0
def Sd33_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 2, 5, 3, 4]]
  | _ => []
def Sd33_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 5, 3, 4]]
  | _ => []
def Sd33_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd33_0_stT_L5
  | 6 => Sd33_0_stT_L6
  | _ => fun _ => []
def Sd33_0_SS (s j : Nat) : List Nat := ((Sd33_0_stT s (j / 64)).getD (j % 64) []).map Sd33_0_wireAt
def Sd33_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_0_SS s j).map (fun w => (w, projBit Sd33_0_r1sG w, projBit Sd33_0_r2sG w))
theorem Sd33_0_SD_eq (s j : Nat) :
    Sd33_0_SD s j = (Sd33_0_SS s j).map (fun w => (w, projBit Sd33_0_r1sG w, projBit Sd33_0_r2sG w)) := rfl
def Sd33_0_htAt (s i : Nat) : Nat := hk 0 (Sd33_0_SS s i)
def Sd33_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd33_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0]
  | _ => []
def Sd33_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd33_0_btT : Nat → Nat → List Nat
  | 5 => Sd33_0_btT_L5
  | 6 => Sd33_0_btT_L6
  | _ => fun _ => []
def Sd33_0_btAt (s b : Nat) : Nat := (Sd33_0_btT s (b / 64)).getD (b % 64) 0
def Sd33_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_0_htAt s) (Sd33_0_NN s) h1 4 (Sd33_0_btAt s (h1 % Sd33_0_BM s))
def Sd33_0_idx (s : Nat) (zs : List Nat) : Nat := Sd33_0_idxH s (hk 0 zs)
def Sd33_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (2, 0), (1, 0)]
  | _ => []
def Sd33_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd33_0_cpT_L4 : Nat → List Nat
  | 0 => [135321833373696]
  | _ => []
def Sd33_0_cpT_L5 : Nat → List Nat
  | 0 => [1711387246593, 2980717789186, 12742248562689, 6408817410051, 10043927166977, 5580352061443, 9857882849283, 1159842824192, 1253066997761, 12622415331328, 3368299200512, 10421984493571, 14938162593794, 5287873216515, 12116690337794, 7658932338688, 10287488434176, 7960107810816, 15918800175107, 13380059856899, 6370524463106, 14854748110848, 2991212920832, 6223032811521, 6058542366720, 5755745402880, 10593522876419, 4066971746306, 15913089302528, 2120270217216, 3128209375234, 3306897801219]
  | _ => []
def Sd33_0_cpT : Nat → Nat → List Nat
  | 4 => Sd33_0_cpT_L4
  | 5 => Sd33_0_cpT_L5
  | _ => fun _ => []
def Sd33_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 3, 5, 7, 9, 10, 13, 15, 17, 19, 20, 22, 24, 25, 27, 29, 32]
  | _ => []
def Sd33_0_cbT : Nat → Nat → List Nat
  | 4 => Sd33_0_cbT_L4
  | 5 => Sd33_0_cbT_L5
  | _ => fun _ => []
def Sd33_0_cbAt (s b : Nat) : Nat := (Sd33_0_cbT s (b / 64)).getD (b % 64) 0
def Sd33_0_cpAt (s i : Nat) : Nat := (Sd33_0_cpT s (i / 64)).getD (i % 64) 0
def Sd33_0_cvAt (k : Nat) : Nat :=
  let e := (Sd33_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_2 roots_d35_2 5 s ws hint
  | 1 => checkCutEntry dom_d37_4 roots_d37_4 5 s ws hint
  | 2 => checkCutEntry dom_d49_0 roots_d49_0 5 s ws hint
  | 3 => checkCutEntry dom_d97_0 roots_d97_0 5 s ws hint
  | _ => false
def Sd33_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_0_cpAt s) (fun k => Sd33_0_checkCutByIdx s ws (Sd33_0_cvAt k)) (h1 / Sd33_0_CM s) 12
    (Sd33_0_cbAt s (h1 % Sd33_0_CM s)) (Sd33_0_cbAt s (h1 % Sd33_0_CM s + 1))
def Sd33_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_0_cutHitH s (hk 0 ws) ws
theorem Sd33_0_cutHitH_sound {u ys} (h : Sd33_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_0 Sd33_0_goalM u ys := by
  unfold Sd33_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_0_checkCutByIdx u ys (Sd33_0_cvAt k) = true := hk1
  unfold Sd33_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_0 _ hc
  · contradiction
theorem Sd33_0_cutHit_sound {u ys} (h : Sd33_0_cutHit u ys = true) : ¬ RunD dom_d33_0 Sd33_0_goalM u ys := Sd33_0_cutHitH_sound h
def Sd33_0_symsG : List (List (Nat × Nat)) := []
theorem Sd33_0_symsG_ok : Sd33_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_0 == dom_d33_0) && (applyMoves ms Sd33_0_goalM == Sd33_0_goalM)) = true := by decide +kernel
def Sd33_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd33_0_xsG : List Nat := []
def Sd33_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_0_symsG cz (hk 0 cz)
def Sd33_0_oriC (zs : List Nat) : List Nat := capply dom_d33_0 Sd33_0_goalM (csel (ckeys Sd33_0_xsG Sd33_0_goalM zs) Sd33_0_netG) zs
def Sd33_0_ori (zs : List Nat) : List Nat := Sd33_0_oriP (Sd33_0_oriC zs)
theorem Sd33_0_ori_ok {u ys} (h : RunD dom_d33_0 Sd33_0_goalM u ys) : RunD dom_d33_0 Sd33_0_goalM u (Sd33_0_ori ys) :=
  pickMin_runD 0 (Sd33_0_oriC ys) (capply_runD (csel (ckeys Sd33_0_xsG Sd33_0_goalM ys) Sd33_0_netG) ys h) Sd33_0_symsG (Sd33_0_oriC ys) (hk 0 (Sd33_0_oriC ys)) Sd33_0_symsG_ok (capply_runD (csel (ckeys Sd33_0_xsG Sd33_0_goalM ys) Sd33_0_netG) ys h)
def Sd33_0_Z (s : Nat) := bar dom_d33_0 Sd33_0_goalM Sd33_0_pairsG Sd33_0_r1sG Sd33_0_r2sG Sd33_0_mpG Sd33_0_SD Sd33_0_SS Sd33_0_NN Sd33_0_htAt Sd33_0_idxH Sd33_0_ori 0 Sd33_0_pool6G Sd33_0_cutHitH s
theorem Sd33_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 0 i = true := by omega
theorem Sd33_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 1 i = true := by omega
theorem Sd33_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 2 i = true := by omega
theorem Sd33_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 3 i = true := by omega
theorem Sd33_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd33_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd33_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd33_0_Z 5) 2 0 = true)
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
theorem Sd33_0_rootChecked : span Sd33_0_RootG 3 4 = true := by decide +kernel
theorem Sd33_0_proper_failG : ∀ zs ∈ Sd33_0_xsM.sublists, zs ≠ Sd33_0_xsM → unorientedCov Sd33_0_pairsG zs = false := by decide +kernel
theorem Sd33_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_0 Sd33_0_goalM s Sd33_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_0_rootChecked s hmin (by omega)
  unfold Sd33_0_RootG at hr
  rw [scr_no Sd33_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_0_cutHit_sound hcut (Sd33_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_0_SD_eq (by decide +kernel) Sd33_0_ori_ok Sd33_0_cutHitH_sound Sd33_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_0_ori_ok h))
theorem Sd33_0_noCircuit : Lower dom_d33_0 roots_d33_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_0_proper_failG Sd33_0_noRunFull
theorem low_d33_0 : Lower dom_d33_0 roots_d33_0 goalT 7 := Sd33_0_noCircuit

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d65_0 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]
theorem lowT_d65_0 : Lower dom_d33_0 roots_d33_0 (applyMoves isoMv_d65_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d33_0
theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 7 :=
  lower_iso isoMv_d65_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d65_0

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d17_0 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]
theorem lowT_d17_0 : Lower dom_d9_0 roots_d9_0 (applyMoves isoMv_d17_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d9_0
theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 7 :=
  lower_iso isoMv_d17_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d17_0

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 1224997790627664128), 16, 24)] (by decide +kernel) (by decide +kernel) low_d11_0

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(2, 34), (4, 68), (6, 14), (6, 22), (6, 38), (6, 70), (8, 24), (8, 72), (10, 14), (10, 26), (10, 42), (10, 74), (12, 14), (12, 28), (12, 76), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (20, 84), (32, 34), (32, 48), (32, 96), (36, 38), (36, 52), (36, 100), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 68), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [2, 4, 6, 6, 6, 6, 8, 8, 10, 10, 10, 10, 12, 12, 12, 16, 16, 18, 18, 18, 20, 20, 20, 20, 32, 32, 32, 36, 36, 36, 40, 40, 40, 44, 44, 44, 64, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [34, 68, 14, 22, 38, 70, 24, 72, 14, 26, 42, 74, 14, 28, 76, 24, 48, 22, 26, 50, 22, 28, 52, 84, 34, 48, 96, 38, 52, 100, 42, 56, 104, 46, 60, 108, 68, 72, 96, 70, 74, 98, 84, 88, 112, 86, 90, 114]
def Sd1_0_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(361700864190383365 * 18446744073709551616 + 361700864190383365), (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 0), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5787213827046133840 * 18446744073709551616 + 5787213827046133840)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 6, 2, 3, 4, 5], [7, 6, 8, 2, 3, 4, 5]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[6, 8, 2, 3, 4, 5]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | 8 => Sd1_0_stT_L8
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 6 => 2
  | 7 => 4
  | 8 => 2
  | _ => 1
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 1]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (8451, 0), (262402, 0), (262400, 0), (8450, 0), (24834, 0), (5, 0), (2, 0), (16643, 0), (8448, 0), (24836, 0), (8452, 0), (3, 0), (4, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 5 => 1
  | 6 => 11
  | 7 => 13
  | _ => 1
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [22954136305664]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [175601287169, 757838184450, 1575578828803, 2494943789060, 3375024242694, 20388621385729, 2086739640320, 5345013334023, 6634626351112, 7595583078401, 9664602701834, 17361712971788, 5433366282245, 14612057489417, 3094836805637, 7845546491904, 13946047102977, 8160514080774, 4333910687749, 9295193964553, 16402826461195]
  | _ => []
def Sd1_0_cpT_L7 : Nat → List Nat
  | 0 => [9070519320576, 20223864602638, 4473269256200, 2049059258368, 3343475343360, 8404072464384, 13423268200461, 2016337657869, 4032935362573, 8177740742657, 8456032288781, 12700489023496, 13450846732288, 1765702762496, 3952563912712, 6174432034829, 14859340414984, 16638462066701, 9828643045376, 1573335859213, 1452606750720, 3795428704256, 5801979740161, 14112401784832, 5508673110029]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | _ => fun _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 6, 11, 12, 14, 17, 18, 20, 21]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3, 7, 13, 15, 18, 19, 19, 20, 24, 25]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | 7 => Sd1_0_cbT_L7
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_0 roots_d9_0 7 s ws hint
  | 1 => checkCutEntry dom_d3_2 roots_d3_2 6 s ws hint
  | 2 => checkCutEntry dom_d33_0 roots_d33_0 7 s ws hint
  | 3 => checkCutEntry dom_d65_0 roots_d65_0 7 s ws hint
  | 4 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 5 => checkCutEntry dom_d3_0 roots_d3_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := []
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
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 7) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 8) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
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
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 4 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd1_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_0_proper_failG Sd1_0_noRunFull
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 9 := Sd1_0_noCircuit

def dom_d99_3 : Nat := 2290649224
set_option maxRecDepth 100000 in
def roots_d99_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd99_3_pairsG : List (Nat × Nat) := [(7, 15), (7, 23), (11, 15), (11, 27), (19, 23), (19, 27)]
set_option maxRecDepth 100000 in
def Sd99_3_r1sG : List Nat := [7, 7, 11, 11, 19, 19]
set_option maxRecDepth 100000 in
def Sd99_3_r2sG : List Nat := [15, 23, 15, 27, 23, 27]
def Sd99_3_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd99_3_pool6G : List Nat := []
def Sd99_3_xsM : List Nat := roots_d99_3.map (· &&& dom_d99_3)
def Sd99_3_goalM : Nat := goalT &&& dom_d99_3
def Sd99_3_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd99_3_dictT : Nat → List Nat
  | 0 => [2155905152, 2281736192, 2290614272]
  | _ => []
def Sd99_3_wireAt (i : Nat) : Nat := (Sd99_3_dictT (i / 64)).getD (i % 64) 0
def Sd99_3_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd99_3_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd99_3_stT : Nat → Nat → List (List Nat)
  | 2 => Sd99_3_stT_L2
  | 3 => Sd99_3_stT_L3
  | _ => fun _ => []
def Sd99_3_SS (s j : Nat) : List Nat := ((Sd99_3_stT s (j / 64)).getD (j % 64) []).map Sd99_3_wireAt
def Sd99_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd99_3_SS s j).map (fun w => (w, projBit Sd99_3_r1sG w, projBit Sd99_3_r2sG w))
theorem Sd99_3_SD_eq (s j : Nat) :
    Sd99_3_SD s j = (Sd99_3_SS s j).map (fun w => (w, projBit Sd99_3_r1sG w, projBit Sd99_3_r2sG w)) := rfl
def Sd99_3_htAt (s i : Nat) : Nat := hk 0 (Sd99_3_SS s i)
def Sd99_3_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd99_3_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd99_3_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd99_3_btT : Nat → Nat → List Nat
  | 2 => Sd99_3_btT_L2
  | 3 => Sd99_3_btT_L3
  | _ => fun _ => []
def Sd99_3_btAt (s b : Nat) : Nat := (Sd99_3_btT s (b / 64)).getD (b % 64) 0
def Sd99_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd99_3_htAt s) (Sd99_3_NN s) h1 4 (Sd99_3_btAt s (h1 % Sd99_3_BM s))
def Sd99_3_idx (s : Nat) (zs : List Nat) : Nat := Sd99_3_idxH s (hk 0 zs)
def Sd99_3_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd99_3_CM : Nat → Nat
  | _ => 1
def Sd99_3_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd99_3_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd99_3_cbAt (s b : Nat) : Nat := (Sd99_3_cbT s (b / 64)).getD (b % 64) 0
def Sd99_3_cpAt (s i : Nat) : Nat := (Sd99_3_cpT s (i / 64)).getD (i % 64) 0
def Sd99_3_cvAt (k : Nat) : Nat :=
  let e := (Sd99_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd99_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd99_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd99_3_cpAt s) (fun k => Sd99_3_checkCutByIdx s ws (Sd99_3_cvAt k)) (h1 / Sd99_3_CM s) 12
    (Sd99_3_cbAt s (h1 % Sd99_3_CM s)) (Sd99_3_cbAt s (h1 % Sd99_3_CM s + 1))
def Sd99_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd99_3_cutHitH s (hk 0 ws) ws
theorem Sd99_3_cutHitH_sound {u ys} (h : Sd99_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d99_3 Sd99_3_goalM u ys := by
  unfold Sd99_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd99_3_checkCutByIdx u ys (Sd99_3_cvAt k) = true := hk1
  unfold Sd99_3_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd99_3_cutHit_sound {u ys} (h : Sd99_3_cutHit u ys = true) : ¬ RunD dom_d99_3 Sd99_3_goalM u ys := Sd99_3_cutHitH_sound h
def Sd99_3_symsG : List (List (Nat × Nat)) := []
theorem Sd99_3_symsG_ok : Sd99_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d99_3 == dom_d99_3) && (applyMoves ms Sd99_3_goalM == Sd99_3_goalM)) = true := by decide +kernel
def Sd99_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd99_3_xsG : List Nat := [2155905152, 2281736192, 2290614272]
def Sd99_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd99_3_symsG cz (hk 0 cz)
def Sd99_3_oriC (zs : List Nat) : List Nat := capply dom_d99_3 Sd99_3_goalM (csel (ckeys Sd99_3_xsG Sd99_3_goalM zs) Sd99_3_netG) zs
def Sd99_3_ori (zs : List Nat) : List Nat := Sd99_3_oriP (Sd99_3_oriC zs)
theorem Sd99_3_ori_ok {u ys} (h : RunD dom_d99_3 Sd99_3_goalM u ys) : RunD dom_d99_3 Sd99_3_goalM u (Sd99_3_ori ys) :=
  pickMin_runD 0 (Sd99_3_oriC ys) (capply_runD (csel (ckeys Sd99_3_xsG Sd99_3_goalM ys) Sd99_3_netG) ys h) Sd99_3_symsG (Sd99_3_oriC ys) (hk 0 (Sd99_3_oriC ys)) Sd99_3_symsG_ok (capply_runD (csel (ckeys Sd99_3_xsG Sd99_3_goalM ys) Sd99_3_netG) ys h)
def Sd99_3_Z (s : Nat) := bar dom_d99_3 Sd99_3_goalM Sd99_3_pairsG Sd99_3_r1sG Sd99_3_r2sG Sd99_3_mpG Sd99_3_SD Sd99_3_SS Sd99_3_NN Sd99_3_htAt Sd99_3_idxH Sd99_3_ori 0 Sd99_3_pool6G Sd99_3_cutHitH s
theorem Sd99_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd99_3_Z 0 i = true := by omega
theorem Sd99_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd99_3_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_3_z2 : ∀ i, 0 ≤ i → i < 1 → Sd99_3_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd99_3_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_3_z3 : ∀ i, 0 ≤ i → i < 1 → Sd99_3_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd99_3_Z 3) 1 0 = true)
theorem Sd99_3_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd99_3_NN s, Sd99_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd99_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_3_z3 i (Nat.zero_le i) hi
def Sd99_3_RootG (s : Nat) : Bool :=
  scr dom_d99_3 Sd99_3_goalM s Sd99_3_pool6G Sd99_3_xsM || Sd99_3_cutHit s (Sd99_3_ori Sd99_3_xsM) || found Sd99_3_SS Sd99_3_NN Sd99_3_idx s (Sd99_3_ori Sd99_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_3_rootChecked : span Sd99_3_RootG 2 2 = true := by decide +kernel
theorem Sd99_3_proper_failG : ∀ zs ∈ Sd99_3_xsM.sublists, zs ≠ Sd99_3_xsM → unorientedCov Sd99_3_pairsG zs = false := by decide +kernel
theorem Sd99_3_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d99_3 Sd99_3_goalM s Sd99_3_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd99_3_rootChecked s hmin (by omega)
  unfold Sd99_3_RootG at hr
  rw [scr_no Sd99_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd99_3_cutHit_sound hcut (Sd99_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd99_3_SD_eq (by decide +kernel) Sd99_3_ori_ok Sd99_3_cutHitH_sound Sd99_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd99_3_ori_ok h))
theorem Sd99_3_noCircuit : Lower dom_d99_3 roots_d99_3 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd99_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd99_3_proper_failG Sd99_3_noRunFull
theorem low_d99_3 : Lower dom_d99_3 roots_d99_3 goalT 4 := Sd99_3_noCircuit

def dom_d97_1 : Nat := 2863311530
set_option maxRecDepth 100000 in
def roots_d97_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_1 : Lower dom_d97_1 roots_d97_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2290649224, 13, 15)] (by decide +kernel) (by decide +kernel) low_d99_3

def dom_d100_4 : Nat := 4042322160
set_option maxRecDepth 100000 in
def roots_d100_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d100_4 : Lower dom_d100_4 roots_d100_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2694881440, 20, 21)] (by decide +kernel) (by decide +kernel) low_d101_4

def dom_d96_0 : Nat := 4294967295
set_option maxRecDepth 100000 in
def roots_d96_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd96_0_pairsG : List (Nat × Nat) := [(5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 24), (9, 25), (10, 14), (10, 26), (11, 15), (11, 27), (12, 14), (12, 28), (13, 15), (13, 29), (16, 24), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (20, 28)]
set_option maxRecDepth 100000 in
def Sd96_0_r1sG : List Nat := [5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20]
set_option maxRecDepth 100000 in
def Sd96_0_r2sG : List Nat := [21, 14, 22, 15, 23, 24, 25, 14, 26, 15, 27, 14, 28, 15, 29, 24, 21, 25, 22, 26, 23, 27, 21, 22, 28]
def Sd96_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd96_0_pool6G : List Nat := []
def Sd96_0_xsM : List Nat := roots_d96_0.map (· &&& dom_d96_0)
def Sd96_0_goalM : Nat := goalT &&& dom_d96_0
def Sd96_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd96_0_dictT : Nat → List Nat
  | 0 => [2863311530, 3435973836, 4042321920, 4278190080, 4278255360, 4294901760, 3435973632, 4042322160, 4294967040, 16711935, 65535]
  | _ => []
def Sd96_0_wireAt (i : Nat) : Nat := (Sd96_0_dictT (i / 64)).getD (i % 64) 0
def Sd96_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd96_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [0, 6, 7, 4, 5], [0, 1, 7, 3, 8]]
  | _ => []
def Sd96_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 7, 5], [9, 0, 1, 7, 4, 5], [10, 0, 1, 7, 4], [10, 0, 1, 7, 4, 5], [0, 1, 7, 4, 5, 8], [0, 1, 7, 3, 4, 5]]
  | _ => []
def Sd96_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 4, 5]]
  | _ => []
def Sd96_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd96_0_stT_L3
  | 4 => Sd96_0_stT_L4
  | 5 => Sd96_0_stT_L5
  | 6 => Sd96_0_stT_L6
  | _ => fun _ => []
def Sd96_0_SS (s j : Nat) : List Nat := ((Sd96_0_stT s (j / 64)).getD (j % 64) []).map Sd96_0_wireAt
def Sd96_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd96_0_SS s j).map (fun w => (w, projBit Sd96_0_r1sG w, projBit Sd96_0_r2sG w))
theorem Sd96_0_SD_eq (s j : Nat) :
    Sd96_0_SD s j = (Sd96_0_SS s j).map (fun w => (w, projBit Sd96_0_r1sG w, projBit Sd96_0_r2sG w)) := rfl
def Sd96_0_htAt (s i : Nat) : Nat := hk 0 (Sd96_0_SS s i)
def Sd96_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd96_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd96_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd96_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 3, 3, 6, 6, 6]
  | _ => []
def Sd96_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd96_0_btT : Nat → Nat → List Nat
  | 3 => Sd96_0_btT_L3
  | 4 => Sd96_0_btT_L4
  | 5 => Sd96_0_btT_L5
  | 6 => Sd96_0_btT_L6
  | _ => fun _ => []
def Sd96_0_btAt (s b : Nat) : Nat := (Sd96_0_btT s (b / 64)).getD (b % 64) 0
def Sd96_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd96_0_htAt s) (Sd96_0_NN s) h1 4 (Sd96_0_btAt s (h1 % Sd96_0_BM s))
def Sd96_0_idx (s : Nat) (zs : List Nat) : Nat := Sd96_0_idxH s (hk 0 zs)
def Sd96_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd96_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd96_0_cpT_L4 : Nat → List Nat
  | 0 => [43172680040451, 5224834072577, 8545072513024, 22658365980674, 2495271469056, 53576825765888, 67438756823041]
  | _ => []
def Sd96_0_cpT_L5 : Nat → List Nat
  | 0 => [5951897272323, 3037986357248, 6157885964291, 16309023932416, 622081015811, 11514547339267, 2211840327680, 5930430562307, 7342392082433, 10844147286018, 12751355772928, 13460774322178, 15642170359810, 8737826537472, 9884140044288, 14789555585027, 7104222396417, 8752606150658, 917508194304, 15558791921667, 1434921074688, 2312942649344, 10081387413506, 679338508288, 2136268079104, 10396364374018, 2580277100546, 2072831131650, 3620870815744, 12602223230976]
  | _ => []
def Sd96_0_cpT : Nat → Nat → List Nat
  | 4 => Sd96_0_cpT_L4
  | 5 => Sd96_0_cpT_L5
  | _ => fun _ => []
def Sd96_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 7]
  | _ => []
def Sd96_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 6, 6, 13, 15, 16, 18, 20, 23, 23, 26, 27, 30]
  | _ => []
def Sd96_0_cbT : Nat → Nat → List Nat
  | 4 => Sd96_0_cbT_L4
  | 5 => Sd96_0_cbT_L5
  | _ => fun _ => []
def Sd96_0_cbAt (s b : Nat) : Nat := (Sd96_0_cbT s (b / 64)).getD (b % 64) 0
def Sd96_0_cpAt (s i : Nat) : Nat := (Sd96_0_cpT s (i / 64)).getD (i % 64) 0
def Sd96_0_cvAt (k : Nat) : Nat :=
  let e := (Sd96_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd96_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d97_0 roots_d97_0 5 s ws hint
  | 1 => checkCutEntry dom_d97_1 roots_d97_1 5 s ws hint
  | 2 => checkCutEntry dom_d99_2 roots_d99_2 4 s ws hint
  | 3 => checkCutEntry dom_d100_4 roots_d100_4 5 s ws hint
  | _ => false
def Sd96_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd96_0_cpAt s) (fun k => Sd96_0_checkCutByIdx s ws (Sd96_0_cvAt k)) (h1 / Sd96_0_CM s) 12
    (Sd96_0_cbAt s (h1 % Sd96_0_CM s)) (Sd96_0_cbAt s (h1 % Sd96_0_CM s + 1))
def Sd96_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd96_0_cutHitH s (hk 0 ws) ws
theorem Sd96_0_cutHitH_sound {u ys} (h : Sd96_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d96_0 Sd96_0_goalM u ys := by
  unfold Sd96_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd96_0_checkCutByIdx u ys (Sd96_0_cvAt k) = true := hk1
  unfold Sd96_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d100_4 _ hc
  · contradiction
theorem Sd96_0_cutHit_sound {u ys} (h : Sd96_0_cutHit u ys = true) : ¬ RunD dom_d96_0 Sd96_0_goalM u ys := Sd96_0_cutHitH_sound h
def Sd96_0_symsG : List (List (Nat × Nat)) := []
theorem Sd96_0_symsG_ok : Sd96_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d96_0 == dom_d96_0) && (applyMoves ms Sd96_0_goalM == Sd96_0_goalM)) = true := by decide +kernel
def Sd96_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd96_0_xsG : List Nat := []
def Sd96_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd96_0_symsG cz (hk 0 cz)
def Sd96_0_oriC (zs : List Nat) : List Nat := capply dom_d96_0 Sd96_0_goalM (csel (ckeys Sd96_0_xsG Sd96_0_goalM zs) Sd96_0_netG) zs
def Sd96_0_ori (zs : List Nat) : List Nat := Sd96_0_oriP (Sd96_0_oriC zs)
theorem Sd96_0_ori_ok {u ys} (h : RunD dom_d96_0 Sd96_0_goalM u ys) : RunD dom_d96_0 Sd96_0_goalM u (Sd96_0_ori ys) :=
  pickMin_runD 0 (Sd96_0_oriC ys) (capply_runD (csel (ckeys Sd96_0_xsG Sd96_0_goalM ys) Sd96_0_netG) ys h) Sd96_0_symsG (Sd96_0_oriC ys) (hk 0 (Sd96_0_oriC ys)) Sd96_0_symsG_ok (capply_runD (csel (ckeys Sd96_0_xsG Sd96_0_goalM ys) Sd96_0_netG) ys h)
def Sd96_0_Z (s : Nat) := bar dom_d96_0 Sd96_0_goalM Sd96_0_pairsG Sd96_0_r1sG Sd96_0_r2sG Sd96_0_mpG Sd96_0_SD Sd96_0_SS Sd96_0_NN Sd96_0_htAt Sd96_0_idxH Sd96_0_ori 0 Sd96_0_pool6G Sd96_0_cutHitH s
theorem Sd96_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd96_0_Z 0 i = true := by omega
theorem Sd96_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd96_0_Z 1 i = true := by omega
theorem Sd96_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd96_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd96_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd96_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd96_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd96_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd96_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd96_0_Z 4) 3 0 = true)
theorem Sd96_0_z5_0 : span (Sd96_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd96_0_z5_1 : span (Sd96_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd96_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd96_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd96_0_z5_0 i (by omega) (by omega) else span_ok Sd96_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd96_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd96_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd96_0_Z 6) 1 0 = true)
theorem Sd96_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd96_0_NN s, Sd96_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd96_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd96_0_z6 i (Nat.zero_le i) hi
def Sd96_0_RootG (s : Nat) : Bool :=
  scr dom_d96_0 Sd96_0_goalM s Sd96_0_pool6G Sd96_0_xsM || Sd96_0_cutHit s (Sd96_0_ori Sd96_0_xsM) || found Sd96_0_SS Sd96_0_NN Sd96_0_idx s (Sd96_0_ori Sd96_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd96_0_rootChecked : span Sd96_0_RootG 3 4 = true := by decide +kernel
theorem Sd96_0_proper_failG : ∀ zs ∈ Sd96_0_xsM.sublists, zs ≠ Sd96_0_xsM → unorientedCov Sd96_0_pairsG zs = false := by decide +kernel
theorem Sd96_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d96_0 Sd96_0_goalM s Sd96_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd96_0_rootChecked s hmin (by omega)
  unfold Sd96_0_RootG at hr
  rw [scr_no Sd96_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd96_0_cutHit_sound hcut (Sd96_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd96_0_SD_eq (by decide +kernel) Sd96_0_ori_ok Sd96_0_cutHitH_sound Sd96_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd96_0_ori_ok h))
theorem Sd96_0_noCircuit : Lower dom_d96_0 roots_d96_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd96_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd96_0_proper_failG Sd96_0_noRunFull
theorem low_d96_0 : Lower dom_d96_0 roots_d96_0 goalT 7 := Sd96_0_noCircuit

def dom_d36_4 : Nat := (4042322160 * 18446744073709551616 + 4042322160)
set_option maxRecDepth 100000 in
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2694881440 * 18446744073709551616 + 2694881440), 20, 21)] (by decide +kernel) (by decide +kernel) low_d37_4

def dom_d51_3 : Nat := (34952 * 18446744073709551616 + 34952)
set_option maxRecDepth 100000 in
def roots_d51_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_3 : List (Nat × Nat) := [((4294901760 * 18446744073709551616 + 4294901760), 16), (18446462603027742720, 48)]
theorem lowT_d51_3 : Lower dom_d99_3 roots_d99_3 (applyMoves isoMv_d51_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d99_3
theorem low_d51_3 : Lower dom_d51_3 roots_d51_3 goalT 4 :=
  lower_iso isoMv_d51_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_3

def dom_d49_1 : Nat := (43690 * 18446744073709551616 + 43690)
set_option maxRecDepth 100000 in
def roots_d49_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_1 : Lower dom_d49_1 roots_d49_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((34952 * 18446744073709551616 + 34952), 13, 15)] (by decide +kernel) (by decide +kernel) low_d51_3

def dom_d35_3 : Nat := (2290649224 * 18446744073709551616 + 2290649224)
set_option maxRecDepth 100000 in
def roots_d35_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_3 : Lower dom_d35_3 roots_d35_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2290614272 * 18446744073709551616 + 2290614272), 7, 23)] (by decide +kernel) (by decide +kernel) low_d51_3

def dom_d35_0 : Nat := (286331153 * 18446744073709551616 + 286331153)
set_option maxRecDepth 100000 in
def roots_d35_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d35_0 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (14757395258967641292, 62), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d35_0 : Lower dom_d25_0 roots_d25_0 (applyMoves isoMv_d35_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d25_0
theorem low_d35_0 : Lower dom_d35_0 roots_d35_0 goalT 4 :=
  lower_iso isoMv_d35_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d35_0

def dom_d34_0 : Nat := (858993459 * 18446744073709551616 + 858993459)
set_option maxRecDepth 100000 in
def roots_d34_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_0 : Lower dom_d34_0 roots_d34_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((572662306 * 18446744073709551616 + 572662306), 20, 21)] (by decide +kernel) (by decide +kernel) low_d35_0

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd32_0_pairsG : List (Nat × Nat) := [(4, 68), (5, 21), (5, 69), (6, 14), (6, 22), (6, 70), (7, 15), (7, 23), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 14), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (12, 14), (12, 28), (12, 76), (13, 15), (13, 29), (13, 77), (16, 24), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (20, 28), (20, 84), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (80, 84), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91)]
set_option maxRecDepth 100000 in
def Sd32_0_r1sG : List Nat := [4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 20, 64, 64, 65, 65, 66, 66, 67, 67, 80, 80, 81, 81, 82, 82, 83, 83]
set_option maxRecDepth 100000 in
def Sd32_0_r2sG : List Nat := [68, 21, 69, 14, 22, 70, 15, 23, 71, 24, 72, 25, 73, 14, 26, 74, 15, 27, 75, 14, 28, 76, 15, 29, 77, 24, 21, 25, 22, 26, 23, 27, 21, 22, 28, 84, 68, 72, 69, 73, 70, 74, 71, 75, 84, 88, 85, 89, 86, 90, 87, 91]
def Sd32_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd32_0_pool6G : List Nat := []
def Sd32_0_xsM : List Nat := roots_d32_0.map (· &&& dom_d32_0)
def Sd32_0_goalM : Nat := goalT &&& dom_d32_0
def Sd32_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 36
  | 7 => 12
  | 8 => 1
  | _ => 0
def Sd32_0_dictT : Nat → List Nat
  | 0 => [(3435973836 * 18446744073709551616 + 3435973836), (4042322160 * 18446744073709551616 + 4042322160), (4278255360 * 18446744073709551616 + 4278255360), (4292935648 * 18446744073709551616 + 4292935648), (4294901760 * 18446744073709551616 + 4294901760), (4294967295 * 18446744073709551616 + 0), (15728880 * 18446744073709551616 + 15728880), (2863311530 * 18446744073709551616 + 2863311530), (3233857728 * 18446744073709551616 + 3233857728), (3435973632 * 18446744073709551616 + 3435973632), (4294967040 * 18446744073709551616 + 4294967040), (16711935 * 18446744073709551616 + 16711935), (252645135 * 18446744073709551616 + 252645135), (4008636142 * 18446744073709551616 + 4008636142), (4289396650 * 18446744073709551616 + 4289396650), (858993459 * 18446744073709551616 + 858993459), (3422604288 * 18446744073709551616 + 3422604288), (3941264106 * 18446744073709551616 + 3941264106), (4294963200 * 18446744073709551616 + 4294963200), (4290838464 * 18446744073709551616 + 4290838464), (4037079200 * 18446744073709551616 + 4037079200), (4026593280 * 18446744073709551616 + 4026593280), (65535 * 18446744073709551616 + 65535), (4042321920 * 18446744073709551616 + 4042321920), (4205509290 * 18446744073709551616 + 4205509290), (4294902015 * 18446744073709551616 + 4294902015), (1061109567 * 18446744073709551616 + 1061109567), (3772834016 * 18446744073709551616 + 3772834016), (255 * 18446744073709551616 + 255), (4294951104 * 18446744073709551616 + 4294951104), (268374015 * 18446744073709551616 + 268374015)]
  | _ => []
def Sd32_0_wireAt (i : Nat) : Nat := (Sd32_0_dictT (i / 64)).getD (i % 64) 0
def Sd32_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 7, 8, 2, 4, 5]]
  | _ => []
def Sd32_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[7, 9, 1, 2, 4, 10, 5], [11, 12, 7, 0, 4, 5], [11, 0, 13, 1, 4, 5], [7, 9, 1, 2, 4, 5], [12, 0, 2, 14, 4, 5], [12, 15, 7, 2, 4, 5], [16, 13, 1, 2, 4, 5], [8, 17, 1, 2, 4, 5], [11, 7, 8, 1, 4, 5], [7, 0, 1, 2, 4, 18, 5], [8, 13, 1, 2, 4, 5], [7, 8, 1, 2, 19, 4, 5], [11, 0, 1, 2, 14, 4, 5], [7, 8, 1, 2, 4, 10, 5], [6, 7, 0, 1, 2, 4, 5], [0, 20, 1, 2, 4, 5], [0, 21, 1, 2, 14, 4, 5], [22, 11, 7, 0, 1, 5], [11, 7, 8, 1, 2, 4, 5], [22, 12, 7, 0, 2, 5], [7, 0, 23, 1, 2, 4, 5], [0, 21, 1, 24, 2, 4, 5], [12, 0, 13, 2, 4, 5], [11, 0, 1, 14, 4, 5], [11, 15, 7, 1, 4, 5], [22, 7, 8, 1, 2, 5], [7, 0, 1, 2, 4, 25, 5], [7, 0, 1, 2, 19, 4, 5], [11, 0, 13, 1, 2, 4, 5], [26, 7, 1, 2, 4, 5], [0, 27, 1, 2, 4, 5], [28, 7, 0, 1, 2, 4, 5], [0, 13, 21, 1, 2, 4, 5], [8, 1, 2, 14, 4, 5], [7, 8, 1, 2, 4, 29, 5], [30, 7, 0, 1, 2, 4, 5]]
  | _ => []
def Sd32_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 13, 1, 2, 4, 5], [15, 7, 1, 2, 4, 5], [22, 7, 0, 1, 2, 5], [7, 8, 1, 2, 4, 5], [7, 16, 0, 1, 2, 4, 5], [11, 7, 0, 1, 4, 5], [0, 1, 2, 14, 4, 5], [11, 7, 0, 1, 2, 4, 5], [7, 8, 0, 1, 2, 4, 5], [7, 0, 21, 1, 2, 4, 5], [12, 7, 0, 2, 4, 5], [7, 0, 1, 2, 4, 10, 5]]
  | _ => []
def Sd32_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[7, 0, 1, 2, 4, 5]]
  | _ => []
def Sd32_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd32_0_stT_L5
  | 6 => Sd32_0_stT_L6
  | 7 => Sd32_0_stT_L7
  | 8 => Sd32_0_stT_L8
  | _ => fun _ => []
def Sd32_0_SS (s j : Nat) : List Nat := ((Sd32_0_stT s (j / 64)).getD (j % 64) []).map Sd32_0_wireAt
def Sd32_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w))
theorem Sd32_0_SD_eq (s j : Nat) :
    Sd32_0_SD s j = (Sd32_0_SS s j).map (fun w => (w, projBit Sd32_0_r1sG w, projBit Sd32_0_r2sG w)) := rfl
def Sd32_0_htAt (s i : Nat) : Nat := hk 0 (Sd32_0_SS s i)
def Sd32_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 55
  | 7 => 19
  | 8 => 2
  | _ => 1
def Sd32_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2]
  | _ => []
def Sd32_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 3, 3, 3, 3, 4, 4, 8, 8, 8, 8, 8, 9, 12, 12, 12, 14, 14, 14, 15, 16, 18, 20, 20, 20, 20, 20, 20, 20, 20, 23, 23, 25, 25, 26, 26, 26, 26, 26, 29, 30, 30, 32, 32, 33, 34, 34, 34, 35, 36, 36]
  | _ => []
def Sd32_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 5, 6, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11]
  | _ => []
def Sd32_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd32_0_btT : Nat → Nat → List Nat
  | 5 => Sd32_0_btT_L5
  | 6 => Sd32_0_btT_L6
  | 7 => Sd32_0_btT_L7
  | 8 => Sd32_0_btT_L8
  | _ => fun _ => []
def Sd32_0_btAt (s b : Nat) : Nat := (Sd32_0_btT s (b / 64)).getD (b % 64) 0
def Sd32_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd32_0_htAt s) (Sd32_0_NN s) h1 4 (Sd32_0_btAt s (h1 % Sd32_0_BM s))
def Sd32_0_idx (s : Nat) (zs : List Nat) : Nat := Sd32_0_idxH s (hk 0 zs)
def Sd32_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (9, 0), (524547, 0), (528644, 0), (8, 0), (4, 0), (266500, 0), (1346912769, 0), (1343001088, 0), (0, 0), (273170945, 0), (262403, 0), (1376522753, 0), (262400, 0), (262405, 0), (621023745, 0), (810041857, 0), (5, 0), (2, 0), (1360056833, 0), (554439169, 0), (822350337, 0), (273433089, 0), (524549, 0), (553914881, 0), (790785, 0), (41217, 0), (41216, 0), (266497, 0), (524544, 0), (823552, 0), (57601, 0), (540929, 0), (540928, 0), (6, 0), (8448, 0), (1, 0), (7, 0), (1102081, 0), (819457, 0), (803073, 0), (73985, 0), (57600, 0), (24832, 0), (24833, 0)]
  | _ => []
def Sd32_0_CM : Nat → Nat
  | 4 => 2
  | 5 => 43
  | 6 => 127
  | 7 => 20
  | _ => 1
def Sd32_0_cpT_L4 : Nat → List Nat
  | 0 => [48247139729409, 14004397998080]
  | _ => []
def Sd32_0_cpT_L5 : Nat → List Nat
  | 0 => [5625559580681, 1740916850703, 5998251933702, 1537098514441, 2100344520722, 5895335378948, 1347430383624, 5292689588233, 2049335689225, 885337882631, 2868466876418, 3965626089476, 6506595221516, 109937360898, 1356169347084, 1658531086352, 1405364338702, 5793974714391, 6104697012229, 295672086533, 467932807171, 1390106968077, 2547608453139, 1850155008014, 1913737642001, 3244144459779, 3647571886098, 1312641384459, 5889127088136, 2225816666121, 3101813506055, 3570351931407, 3570782568467, 4469825404937, 5349811814418, 149713977344, 2709466578951, 5954238021650, 688022618118, 3050882465802, 307901169670, 3482659782676, 5018766147602, 6131170672644, 1590442786827, 3359404654603, 6347344838678, 5083325333523, 3571401097229, 4015699591182, 4801320714258, 5841600905219, 6204208185357, 1712436936713, 5202619793411, 6226065227794, 6337534558221, 1138729353225, 2069045772299, 3459522756625, 2203904638991, 225515405315, 4240785342485, 924954460168]
  | 1 => [1565589569551, 4875011162136, 5607159365655, 231722450948, 2266376503309, 4274400919553, 6292307640329, 4769785380887, 3865578635268, 1081847709705, 1693956505611, 3099543011332, 3751785463824, 4677160075276, 5562838876161, 1145303531530, 1617866784774, 3557520375817, 5038753185810, 4441765904406, 5668799971328]
  | _ => []
def Sd32_0_cpT_L6 : Nat → List Nat
  | 0 => [624943497225, 1918076846086, 290517680146, 1968762847258, 409976111136, 661836791826, 684756238354, 1840923213866, 1974124150802, 2176459341842, 1352085864466, 1352798830610, 1557339439132, 1274075807771, 1797550178331, 620308398098, 1214115676160, 1357159464960, 1567219122176, 1751304241165, 2020423630853, 1196763119622, 72772550661, 2110540611602, 256459669537, 1292329680935, 1452390809618, 751600861213, 1367100293145, 1792751894557, 1472463175684, 783908929564, 621409009677, 695073898531, 111969042461, 2109014671364, 63793922065, 830350884893, 1907532365851, 682229563424, 1446914490412, 1330505187372, 1446650773507, 1802653990940, 638401970201, 162864889888, 213330165794, 792098242565, 1412605083661, 1414053756959, 1502698078226, 1668374396969, 881372758034, 1085913366553, 1425505648671, 1391980249097, 1809631346715, 2108013936672, 31367954434, 392601731076, 839283113988, 15622602770, 725337047043, 1052865134628]
  | 1 => [1928149729297, 1639114539026, 1159415595019, 1177582239762, 1502546034706, 1752115511301, 953418907680, 1814100770829, 205801193485, 1230505639968, 1965792034841, 406845128732, 1072931274795, 1541939462157, 1876467384345, 449592557606, 311035428881, 1180072214528, 1220901404715, 676626825229, 1904717004809, 142695464991, 1348063199264, 1827269705766, 524402688028, 1331227918361, 2184776122374, 71129366555, 497647681575, 1438770004004, 884926644241, 1226568302605, 1948160622605, 1800245346309, 2164465401896, 1177479872515, 1702400360478, 1980781035552, 661371551784, 1413365170211, 1440553107500, 1467180843021, 1217929740320, 1396045512704, 263397376005, 394269229084, 1164113018912, 259199926290, 340452507676, 194959966208, 79588753419, 400503537669, 588178718724, 1808706240529, 1851814182925, 908669419552, 85008908316, 1868676530193, 1212182364173, 1911744692263, 52976615449, 1713350049795, 71930609673, 1854336466948]
  | 2 => [1554283692070, 819590791209, 1622333784090, 803445473316, 1725882040348, 1760534921250, 252743385119, 1208394121248, 384733610012, 1695689474066, 2002736381965, 2167965614084, 1131581276171, 307920764946, 1115835924498, 2033468768287, 2151757447193, 961629978635, 1297837522976, 137969467392, 474177011740, 525225689097, 933117296658, 1472266633216, 122896580638, 1003461083145, 1276390604805, 1380388110349, 411854569489, 410757562405, 2144828915712, 1613419773963, 335800500256, 789759262720, 938517659666, 1638758678567, 177544364050, 459945082916, 608655704082, 1328957882409, 2066944622597, 1139940065280, 1854918033408, 2055814119441, 2139181547545, 514995191842, 762110476319, 2085364826137, 1616113631267, 1761584873504, 1882159054885, 644409851938, 1732381704218, 1676934185004, 2750939161, 461691224082, 1000840560640, 207371567137, 1760482754591, 1829921226777, 25410404378, 658452119582, 1076245954578, 1280786563112]
  | 3 => [579801448457, 1728478380060, 318333190144, 1570222243858, 477269065733, 1820181856274, 245547073571, 995151314986, 329095643163, 696477745165, 2129645928473, 562105679889, 428303908891, 1055971868713, 2052833083392, 445848420384, 570367672329, 223793643525, 1882881785856, 489124462623, 1118598266893, 1673362472977, 742927106081, 525398900741, 2105457901586, 962552201243, 1007800549416, 1618688933888, 1683700776992, 581446205458, 1230672035858, 1257052307481, 164661493792, 1098796171282, 1179810267149, 2088255225893, 801495121950, 945436033061, 1609924476946, 566833184781, 781102612515, 1207854628902, 2136965578777, 717862666258, 1470241177605, 90679607313, 382620008482, 864651182107, 1657132417066, 1838526300188, 627653738509, 1083282358300, 1497503956997, 1884640509969, 2021226053650, 548339712018, 1832938635264, 131555000348, 331750703140, 807135346693, 1907942228011]
  | _ => []
def Sd32_0_cpT_L7 : Nat → List Nat
  | 0 => [7247578464292, 11808558481444, 3060068057097, 8402042290185, 12230151569444, 8015831760905, 12094953095177, 7019788959780, 3172381884421, 8748598427684, 12150294642724, 8362387898377, 10186491625508, 134007488521, 5462041493540, 6548774060068, 9446264537093, 12089743507492, 12976642064420, 13386482974729, 5543847591954, 587907596288, 1463473733641, 8974868938770, 4163208609810, 11601981931520, 13733039112201, 7752723988485, 10482059509796, 11908236181513, 4921829359616, 8108624379922, 13181905338377, 2713511854089, 2101711994889, 5723278278665, 12205149454345, 10522791182336, 12657709088804]
  | _ => []
def Sd32_0_cpT : Nat → Nat → List Nat
  | 4 => Sd32_0_cpT_L4
  | 5 => Sd32_0_cpT_L5
  | 6 => Sd32_0_cpT_L6
  | 7 => Sd32_0_cpT_L7
  | _ => fun _ => []
def Sd32_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def Sd32_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 4, 6, 6, 8, 8, 9, 10, 13, 16, 18, 19, 23, 27, 29, 35, 35, 36, 38, 40, 44, 45, 47, 48, 48, 53, 57, 60, 61, 63, 66, 67, 67, 71, 72, 73, 79, 80, 80, 83, 85]
  | _ => []
def Sd32_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 4, 8, 10, 13, 15, 20, 21, 22, 24, 26, 27, 30, 31, 32, 34, 36, 39, 41, 44, 45, 50, 52, 54, 55, 58, 61, 65, 66, 70, 72, 75, 79, 80, 82, 83, 85, 88, 91, 93, 94, 97, 99, 102, 104, 106, 108, 111, 113, 114, 114, 114, 119, 120, 122, 122, 124, 126, 128, 129, 131, 131]
  | 1 => [134, 135, 136, 140, 141, 145, 147, 152, 153, 156, 157, 159, 159, 159, 160, 163, 164, 167, 169, 172, 173, 176, 178, 179, 181, 182, 185, 188, 192, 192, 192, 193, 194, 194, 196, 198, 199, 200, 203, 204, 207, 209, 211, 213, 213, 214, 214, 215, 217, 217, 221, 224, 225, 228, 231, 231, 235, 237, 242, 246, 247, 249, 252, 253]
  | _ => []
def Sd32_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 8, 8, 11, 13, 15, 16, 19, 20, 21, 24, 25, 27, 30, 33, 34, 37, 39]
  | _ => []
def Sd32_0_cbT : Nat → Nat → List Nat
  | 4 => Sd32_0_cbT_L4
  | 5 => Sd32_0_cbT_L5
  | 6 => Sd32_0_cbT_L6
  | 7 => Sd32_0_cbT_L7
  | _ => fun _ => []
def Sd32_0_cbAt (s b : Nat) : Nat := (Sd32_0_cbT s (b / 64)).getD (b % 64) 0
def Sd32_0_cpAt (s i : Nat) : Nat := (Sd32_0_cpT s (i / 64)).getD (i % 64) 0
def Sd32_0_cvAt (k : Nat) : Nat :=
  let e := (Sd32_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd32_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d33_0 roots_d33_0 7 s ws hint
  | 1 => checkCutEntry dom_d96_0 roots_d96_0 7 s ws hint
  | 2 => checkCutEntry dom_d35_2 roots_d35_2 5 s ws hint
  | 3 => checkCutEntry dom_d49_0 roots_d49_0 5 s ws hint
  | 4 => checkCutEntry dom_d36_4 roots_d36_4 6 s ws hint
  | 5 => checkCutEntry dom_d49_1 roots_d49_1 5 s ws hint
  | 6 => checkCutEntry dom_d35_3 roots_d35_3 5 s ws hint
  | 7 => checkCutEntry dom_d51_2 roots_d51_2 4 s ws hint
  | 8 => checkCutEntry dom_d34_0 roots_d34_0 5 s ws hint
  | 9 => checkCutEntry dom_d35_0 roots_d35_0 4 s ws hint
  | _ => false
def Sd32_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd32_0_cpAt s) (fun k => Sd32_0_checkCutByIdx s ws (Sd32_0_cvAt k)) (h1 / Sd32_0_CM s) 12
    (Sd32_0_cbAt s (h1 % Sd32_0_CM s)) (Sd32_0_cbAt s (h1 % Sd32_0_CM s + 1))
def Sd32_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd32_0_cutHitH s (hk 0 ws) ws
theorem Sd32_0_cutHitH_sound {u ys} (h : Sd32_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d32_0 Sd32_0_goalM u ys := by
  unfold Sd32_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd32_0_checkCutByIdx u ys (Sd32_0_cvAt k) = true := hk1
  unfold Sd32_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_0 _ hc
  · contradiction
theorem Sd32_0_cutHit_sound {u ys} (h : Sd32_0_cutHit u ys = true) : ¬ RunD dom_d32_0 Sd32_0_goalM u ys := Sd32_0_cutHitH_sound h
def Sd32_0_symsG : List (List (Nat × Nat)) := []
theorem Sd32_0_symsG_ok : Sd32_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d32_0 == dom_d32_0) && (applyMoves ms Sd32_0_goalM == Sd32_0_goalM)) = true := by decide +kernel
def Sd32_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd32_0_xsG : List Nat := []
def Sd32_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd32_0_symsG cz (hk 0 cz)
def Sd32_0_oriC (zs : List Nat) : List Nat := capply dom_d32_0 Sd32_0_goalM (csel (ckeys Sd32_0_xsG Sd32_0_goalM zs) Sd32_0_netG) zs
def Sd32_0_ori (zs : List Nat) : List Nat := Sd32_0_oriP (Sd32_0_oriC zs)
theorem Sd32_0_ori_ok {u ys} (h : RunD dom_d32_0 Sd32_0_goalM u ys) : RunD dom_d32_0 Sd32_0_goalM u (Sd32_0_ori ys) :=
  pickMin_runD 0 (Sd32_0_oriC ys) (capply_runD (csel (ckeys Sd32_0_xsG Sd32_0_goalM ys) Sd32_0_netG) ys h) Sd32_0_symsG (Sd32_0_oriC ys) (hk 0 (Sd32_0_oriC ys)) Sd32_0_symsG_ok (capply_runD (csel (ckeys Sd32_0_xsG Sd32_0_goalM ys) Sd32_0_netG) ys h)
def Sd32_0_Z (s : Nat) := bar dom_d32_0 Sd32_0_goalM Sd32_0_pairsG Sd32_0_r1sG Sd32_0_r2sG Sd32_0_mpG Sd32_0_SD Sd32_0_SS Sd32_0_NN Sd32_0_htAt Sd32_0_idxH Sd32_0_ori 0 Sd32_0_pool6G Sd32_0_cutHitH s
theorem Sd32_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 0 i = true := by omega
theorem Sd32_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 1 i = true := by omega
theorem Sd32_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 2 i = true := by omega
theorem Sd32_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 3 i = true := by omega
theorem Sd32_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd32_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd32_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 5) 2 0 = true)
theorem Sd32_0_z6_0 : span (Sd32_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd32_0_z6_1 : span (Sd32_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd32_0_z6_2 : span (Sd32_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd32_0_z6_3 : span (Sd32_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd32_0_z6_4 : span (Sd32_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd32_0_z6_5 : span (Sd32_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd32_0_z6_6 : span (Sd32_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd32_0_z6_7 : span (Sd32_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd32_0_z6_8 : span (Sd32_0_Z 6) 4 32 = true := by decide +kernel
theorem Sd32_0_z6 : ∀ i, 0 ≤ i → i < 36 → Sd32_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd32_0_z6_0 i (by omega) (by omega) else span_ok Sd32_0_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd32_0_z6_2 i (by omega) (by omega) else span_ok Sd32_0_z6_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd32_0_z6_4 i (by omega) (by omega) else span_ok Sd32_0_z6_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd32_0_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd32_0_z6_7 i (by omega) (by omega) else span_ok Sd32_0_z6_8 i (by omega) (by omega)))))
theorem Sd32_0_z7_0 : span (Sd32_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd32_0_z7_1 : span (Sd32_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd32_0_z7_2 : span (Sd32_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd32_0_z7 : ∀ i, 0 ≤ i → i < 12 → Sd32_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd32_0_z7_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd32_0_z7_1 i (by omega) (by omega) else span_ok Sd32_0_z7_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd32_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd32_0_Z 8) 1 0 = true)
theorem Sd32_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd32_0_NN s, Sd32_0_Z s i = true := by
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
def Sd32_0_RootG (s : Nat) : Bool :=
  scr dom_d32_0 Sd32_0_goalM s Sd32_0_pool6G Sd32_0_xsM || Sd32_0_cutHit s (Sd32_0_ori Sd32_0_xsM) || found Sd32_0_SS Sd32_0_NN Sd32_0_idx s (Sd32_0_ori Sd32_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd32_0_rootChecked : span Sd32_0_RootG 4 5 = true := by decide +kernel
theorem Sd32_0_proper_failG : ∀ zs ∈ Sd32_0_xsM.sublists, zs ≠ Sd32_0_xsM → unorientedCov Sd32_0_pairsG zs = false := by decide +kernel
theorem Sd32_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d32_0 Sd32_0_goalM s Sd32_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd32_0_rootChecked s hmin (by omega)
  unfold Sd32_0_RootG at hr
  rw [scr_no Sd32_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd32_0_cutHit_sound hcut (Sd32_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd32_0_SD_eq (by decide +kernel) Sd32_0_ori_ok Sd32_0_cutHitH_sound Sd32_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd32_0_ori_ok h))
theorem Sd32_0_noCircuit : Lower dom_d32_0 roots_d32_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd32_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd32_0_proper_failG Sd32_0_noRunFull
theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 9 := Sd32_0_noCircuit

def dom_d67_3 : Nat := 9838263505978427528
set_option maxRecDepth 100000 in
def roots_d67_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_3 : Lower dom_d67_3 roots_d67_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9838263503687778304, 3, 35)] (by decide +kernel) (by decide +kernel) low_d99_3

def dom_d73_1 : Nat := 47851476196393130
set_option maxRecDepth 100000 in
def roots_d73_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd73_1_pairsG : List (Nat × Nat) := [(3, 35), (5, 21), (7, 23), (7, 39), (17, 21), (17, 49), (19, 23), (19, 51), (33, 35), (33, 49), (37, 39), (37, 53)]
set_option maxRecDepth 100000 in
def Sd73_1_r1sG : List Nat := [3, 5, 7, 7, 17, 17, 19, 19, 33, 33, 37, 37]
set_option maxRecDepth 100000 in
def Sd73_1_r2sG : List Nat := [35, 21, 23, 39, 21, 49, 23, 51, 35, 49, 39, 53]
def Sd73_1_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd73_1_pool6G : List Nat := []
def Sd73_1_xsM : List Nat := roots_d73_1.map (· &&& dom_d73_1)
def Sd73_1_goalM : Nat := goalT &&& dom_d73_1
def Sd73_1_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd73_1_dictT : Nat → List Nat
  | 0 => [38281180957114504, 45036683478958240, 47850746051952640, 47851476185251840]
  | _ => []
def Sd73_1_wireAt (i : Nat) : Nat := (Sd73_1_dictT (i / 64)).getD (i % 64) 0
def Sd73_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd73_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd73_1_stT_L3
  | _ => fun _ => []
def Sd73_1_SS (s j : Nat) : List Nat := ((Sd73_1_stT s (j / 64)).getD (j % 64) []).map Sd73_1_wireAt
def Sd73_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd73_1_SS s j).map (fun w => (w, projBit Sd73_1_r1sG w, projBit Sd73_1_r2sG w))
theorem Sd73_1_SD_eq (s j : Nat) :
    Sd73_1_SD s j = (Sd73_1_SS s j).map (fun w => (w, projBit Sd73_1_r1sG w, projBit Sd73_1_r2sG w)) := rfl
def Sd73_1_htAt (s i : Nat) : Nat := hk 0 (Sd73_1_SS s i)
def Sd73_1_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd73_1_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd73_1_btT : Nat → Nat → List Nat
  | 3 => Sd73_1_btT_L3
  | _ => fun _ => []
def Sd73_1_btAt (s b : Nat) : Nat := (Sd73_1_btT s (b / 64)).getD (b % 64) 0
def Sd73_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd73_1_htAt s) (Sd73_1_NN s) h1 4 (Sd73_1_btAt s (h1 % Sd73_1_BM s))
def Sd73_1_idx (s : Nat) (zs : List Nat) : Nat := Sd73_1_idxH s (hk 0 zs)
def Sd73_1_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd73_1_CM : Nat → Nat
  | _ => 1
def Sd73_1_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd73_1_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd73_1_cbAt (s b : Nat) : Nat := (Sd73_1_cbT s (b / 64)).getD (b % 64) 0
def Sd73_1_cpAt (s i : Nat) : Nat := (Sd73_1_cpT s (i / 64)).getD (i % 64) 0
def Sd73_1_cvAt (k : Nat) : Nat :=
  let e := (Sd73_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd73_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd73_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd73_1_cpAt s) (fun k => Sd73_1_checkCutByIdx s ws (Sd73_1_cvAt k)) (h1 / Sd73_1_CM s) 12
    (Sd73_1_cbAt s (h1 % Sd73_1_CM s)) (Sd73_1_cbAt s (h1 % Sd73_1_CM s + 1))
def Sd73_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd73_1_cutHitH s (hk 0 ws) ws
theorem Sd73_1_cutHitH_sound {u ys} (h : Sd73_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d73_1 Sd73_1_goalM u ys := by
  unfold Sd73_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd73_1_checkCutByIdx u ys (Sd73_1_cvAt k) = true := hk1
  unfold Sd73_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd73_1_cutHit_sound {u ys} (h : Sd73_1_cutHit u ys = true) : ¬ RunD dom_d73_1 Sd73_1_goalM u ys := Sd73_1_cutHitH_sound h
def Sd73_1_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd73_1_symsG_ok : Sd73_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d73_1 == dom_d73_1) && (applyMoves ms Sd73_1_goalM == Sd73_1_goalM)) = true := by decide +kernel
def Sd73_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd73_1_xsG : List Nat := []
def Sd73_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd73_1_symsG cz (hk 0 cz)
def Sd73_1_oriC (zs : List Nat) : List Nat := capply dom_d73_1 Sd73_1_goalM (csel (ckeys Sd73_1_xsG Sd73_1_goalM zs) Sd73_1_netG) zs
def Sd73_1_ori (zs : List Nat) : List Nat := Sd73_1_oriP (Sd73_1_oriC zs)
theorem Sd73_1_ori_ok {u ys} (h : RunD dom_d73_1 Sd73_1_goalM u ys) : RunD dom_d73_1 Sd73_1_goalM u (Sd73_1_ori ys) :=
  pickMin_runD 0 (Sd73_1_oriC ys) (capply_runD (csel (ckeys Sd73_1_xsG Sd73_1_goalM ys) Sd73_1_netG) ys h) Sd73_1_symsG (Sd73_1_oriC ys) (hk 0 (Sd73_1_oriC ys)) Sd73_1_symsG_ok (capply_runD (csel (ckeys Sd73_1_xsG Sd73_1_goalM ys) Sd73_1_netG) ys h)
def Sd73_1_Z (s : Nat) := bar dom_d73_1 Sd73_1_goalM Sd73_1_pairsG Sd73_1_r1sG Sd73_1_r2sG Sd73_1_mpG Sd73_1_SD Sd73_1_SS Sd73_1_NN Sd73_1_htAt Sd73_1_idxH Sd73_1_ori 0 Sd73_1_pool6G Sd73_1_cutHitH s
theorem Sd73_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd73_1_Z 0 i = true := by omega
theorem Sd73_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd73_1_Z 1 i = true := by omega
theorem Sd73_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd73_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd73_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd73_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd73_1_Z 3) 1 0 = true)
theorem Sd73_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd73_1_NN s, Sd73_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd73_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_1_z3 i (Nat.zero_le i) hi
def Sd73_1_RootG (s : Nat) : Bool :=
  scr dom_d73_1 Sd73_1_goalM s Sd73_1_pool6G Sd73_1_xsM || Sd73_1_cutHit s (Sd73_1_ori Sd73_1_xsM) || found Sd73_1_SS Sd73_1_NN Sd73_1_idx s (Sd73_1_ori Sd73_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd73_1_rootChecked : span Sd73_1_RootG 1 3 = true := by decide +kernel
theorem Sd73_1_proper_failG : ∀ zs ∈ Sd73_1_xsM.sublists, zs ≠ Sd73_1_xsM → unorientedCov Sd73_1_pairsG zs = false := by decide +kernel
theorem Sd73_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d73_1 Sd73_1_goalM s Sd73_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd73_1_rootChecked s hmin (by omega)
  unfold Sd73_1_RootG at hr
  rw [scr_no Sd73_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd73_1_cutHit_sound hcut (Sd73_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd73_1_SD_eq (by decide +kernel) Sd73_1_ori_ok Sd73_1_cutHitH_sound Sd73_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd73_1_ori_ok h))
theorem Sd73_1_noCircuit : Lower dom_d73_1 roots_d73_1 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd73_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd73_1_proper_failG Sd73_1_noRunFull
theorem low_d73_1 : Lower dom_d73_1 roots_d73_1 goalT 4 := Sd73_1_noCircuit

def dom_d69_1 : Nat := 723401728380766730
set_option maxRecDepth 100000 in
def roots_d69_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d69_1 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d69_1 : Lower dom_d73_1 roots_d73_1 (applyMoves isoMv_d69_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d73_1
theorem low_d69_1 : Lower dom_d69_1 roots_d69_1 goalT 4 :=
  lower_iso isoMv_d69_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d69_1

def dom_d65_1 : Nat := 12297829382473034410
set_option maxRecDepth 100000 in
def roots_d65_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_1_pairsG : List (Nat × Nat) := [(3, 35), (5, 21), (7, 15), (7, 23), (7, 39), (9, 25), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (17, 21), (17, 25), (17, 49), (19, 23), (19, 27), (19, 51), (33, 35), (33, 49), (37, 39), (37, 53), (41, 43), (41, 57), (45, 47), (45, 61)]
set_option maxRecDepth 100000 in
def Sd65_1_r1sG : List Nat := [3, 5, 7, 7, 7, 9, 11, 11, 11, 13, 13, 17, 17, 17, 19, 19, 19, 33, 33, 37, 37, 41, 41, 45, 45]
set_option maxRecDepth 100000 in
def Sd65_1_r2sG : List Nat := [35, 21, 15, 23, 39, 25, 15, 27, 43, 15, 29, 21, 25, 49, 23, 27, 51, 35, 49, 39, 53, 43, 57, 47, 61]
def Sd65_1_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd65_1_pool6G : List Nat := []
def Sd65_1_xsM : List Nat := roots_d65_1.map (· &&& dom_d65_1)
def Sd65_1_goalM : Nat := goalT &&& dom_d65_1
def Sd65_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd65_1_dictT : Nat → List Nat
  | 0 => [150117696964744, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880, 187647121205930, 9838263505978427528, 12297818344407081120, 47851476196393130, 12295014589755599520]
  | _ => []
def Sd65_1_wireAt (i : Nat) : Nat := (Sd65_1_dictT (i / 64)).getD (i % 64) 0
def Sd65_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd65_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 1, 2, 3, 4], [6, 1, 2, 3, 7, 4], [8, 6, 1, 3, 4], [5, 6, 1, 2, 4], [6, 1, 2, 9, 3, 4]]
  | _ => []
def Sd65_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[6, 1, 2, 3, 4]]
  | _ => []
def Sd65_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd65_1_stT_L4
  | 5 => Sd65_1_stT_L5
  | 6 => Sd65_1_stT_L6
  | _ => fun _ => []
def Sd65_1_SS (s j : Nat) : List Nat := ((Sd65_1_stT s (j / 64)).getD (j % 64) []).map Sd65_1_wireAt
def Sd65_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_1_SS s j).map (fun w => (w, projBit Sd65_1_r1sG w, projBit Sd65_1_r2sG w))
theorem Sd65_1_SD_eq (s j : Nat) :
    Sd65_1_SD s j = (Sd65_1_SS s j).map (fun w => (w, projBit Sd65_1_r1sG w, projBit Sd65_1_r2sG w)) := rfl
def Sd65_1_htAt (s i : Nat) : Nat := hk 0 (Sd65_1_SS s i)
def Sd65_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd65_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 2, 2, 2, 3]
  | _ => []
def Sd65_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_1_btT : Nat → Nat → List Nat
  | 4 => Sd65_1_btT_L4
  | 5 => Sd65_1_btT_L5
  | 6 => Sd65_1_btT_L6
  | _ => fun _ => []
def Sd65_1_btAt (s b : Nat) : Nat := (Sd65_1_btT s (b / 64)).getD (b % 64) 0
def Sd65_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_1_htAt s) (Sd65_1_NN s) h1 4 (Sd65_1_btAt s (h1 % Sd65_1_BM s))
def Sd65_1_idx (s : Nat) (zs : List Nat) : Nat := Sd65_1_idxH s (hk 0 zs)
def Sd65_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd65_1_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd65_1_cpT_L4 : Nat → List Nat
  | 0 => [39643481964545, 82584655167490, 88082622185473, 34589319364608]
  | _ => []
def Sd65_1_cpT_L5 : Nat → List Nat
  | 0 => [2974592663552, 19343323758595, 873085861888, 9433450741760, 23606577266691, 24178025758720, 9265995776001, 18127470657539, 1737506750464, 16462820343810, 25448413396995, 6674887737344, 23131923611648, 2824173125635, 20477730619392, 21868914737152, 7948705071106, 22505894510592, 88165056515, 15919160885249]
  | _ => []
def Sd65_1_cpT : Nat → Nat → List Nat
  | 4 => Sd65_1_cpT_L4
  | 5 => Sd65_1_cpT_L5
  | _ => fun _ => []
def Sd65_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 4]
  | _ => []
def Sd65_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 6, 8, 10, 11, 13, 13, 16, 17, 18, 20]
  | _ => []
def Sd65_1_cbT : Nat → Nat → List Nat
  | 4 => Sd65_1_cbT_L4
  | 5 => Sd65_1_cbT_L5
  | _ => fun _ => []
def Sd65_1_cbAt (s b : Nat) : Nat := (Sd65_1_cbT s (b / 64)).getD (b % 64) 0
def Sd65_1_cpAt (s i : Nat) : Nat := (Sd65_1_cpT s (i / 64)).getD (i % 64) 0
def Sd65_1_cvAt (k : Nat) : Nat :=
  let e := (Sd65_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_3 roots_d67_3 5 s ws hint
  | 1 => checkCutEntry dom_d73_1 roots_d73_1 4 s ws hint
  | 2 => checkCutEntry dom_d69_1 roots_d69_1 4 s ws hint
  | 3 => checkCutEntry dom_d97_1 roots_d97_1 5 s ws hint
  | _ => false
def Sd65_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_1_cpAt s) (fun k => Sd65_1_checkCutByIdx s ws (Sd65_1_cvAt k)) (h1 / Sd65_1_CM s) 12
    (Sd65_1_cbAt s (h1 % Sd65_1_CM s)) (Sd65_1_cbAt s (h1 % Sd65_1_CM s + 1))
def Sd65_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_1_cutHitH s (hk 0 ws) ws
theorem Sd65_1_cutHitH_sound {u ys} (h : Sd65_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_1 Sd65_1_goalM u ys := by
  unfold Sd65_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_1_checkCutByIdx u ys (Sd65_1_cvAt k) = true := hk1
  unfold Sd65_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_1 _ hc
  · contradiction
theorem Sd65_1_cutHit_sound {u ys} (h : Sd65_1_cutHit u ys = true) : ¬ RunD dom_d65_1 Sd65_1_goalM u ys := Sd65_1_cutHitH_sound h
def Sd65_1_symsG : List (List (Nat × Nat)) := []
theorem Sd65_1_symsG_ok : Sd65_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_1 == dom_d65_1) && (applyMoves ms Sd65_1_goalM == Sd65_1_goalM)) = true := by decide +kernel
def Sd65_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd65_1_xsG : List Nat := [11574427654092267680, 12249977906276641280]
def Sd65_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_1_symsG cz (hk 0 cz)
def Sd65_1_oriC (zs : List Nat) : List Nat := capply dom_d65_1 Sd65_1_goalM (csel (ckeys Sd65_1_xsG Sd65_1_goalM zs) Sd65_1_netG) zs
def Sd65_1_ori (zs : List Nat) : List Nat := Sd65_1_oriP (Sd65_1_oriC zs)
theorem Sd65_1_ori_ok {u ys} (h : RunD dom_d65_1 Sd65_1_goalM u ys) : RunD dom_d65_1 Sd65_1_goalM u (Sd65_1_ori ys) :=
  pickMin_runD 0 (Sd65_1_oriC ys) (capply_runD (csel (ckeys Sd65_1_xsG Sd65_1_goalM ys) Sd65_1_netG) ys h) Sd65_1_symsG (Sd65_1_oriC ys) (hk 0 (Sd65_1_oriC ys)) Sd65_1_symsG_ok (capply_runD (csel (ckeys Sd65_1_xsG Sd65_1_goalM ys) Sd65_1_netG) ys h)
def Sd65_1_Z (s : Nat) := bar dom_d65_1 Sd65_1_goalM Sd65_1_pairsG Sd65_1_r1sG Sd65_1_r2sG Sd65_1_mpG Sd65_1_SD Sd65_1_SS Sd65_1_NN Sd65_1_htAt Sd65_1_idxH Sd65_1_ori 0 Sd65_1_pool6G Sd65_1_cutHitH s
theorem Sd65_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_1_Z 0 i = true := by omega
theorem Sd65_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_1_Z 1 i = true := by omega
theorem Sd65_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_1_Z 2 i = true := by omega
theorem Sd65_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd65_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd65_1_Z 4) 1 0 = true)
theorem Sd65_1_z5_0 : span (Sd65_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd65_1_z5_1 : span (Sd65_1_Z 5) 1 4 = true := by decide +kernel
theorem Sd65_1_z5 : ∀ i, 0 ≤ i → i < 5 → Sd65_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_1_z5_0 i (by omega) (by omega) else span_ok Sd65_1_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_1_Z 6) 1 0 = true)
theorem Sd65_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_1_NN s, Sd65_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_1_z6 i (Nat.zero_le i) hi
def Sd65_1_RootG (s : Nat) : Bool :=
  scr dom_d65_1 Sd65_1_goalM s Sd65_1_pool6G Sd65_1_xsM || Sd65_1_cutHit s (Sd65_1_ori Sd65_1_xsM) || found Sd65_1_SS Sd65_1_NN Sd65_1_idx s (Sd65_1_ori Sd65_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_1_rootChecked : span Sd65_1_RootG 3 4 = true := by decide +kernel
theorem Sd65_1_proper_failG : ∀ zs ∈ Sd65_1_xsM.sublists, zs ≠ Sd65_1_xsM → unorientedCov Sd65_1_pairsG zs = false := by decide +kernel
theorem Sd65_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_1 Sd65_1_goalM s Sd65_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_1_rootChecked s hmin (by omega)
  unfold Sd65_1_RootG at hr
  rw [scr_no Sd65_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_1_cutHit_sound hcut (Sd65_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_1_SD_eq (by decide +kernel) Sd65_1_ori_ok Sd65_1_cutHitH_sound Sd65_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_1_ori_ok h))
theorem Sd65_1_noCircuit : Lower dom_d65_1 roots_d65_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd65_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_1_proper_failG Sd65_1_noRunFull
theorem low_d65_1 : Lower dom_d65_1 roots_d65_1 goalT 7 := Sd65_1_noCircuit

def dom_d67_2 : Nat := 4919131752989213764
set_option maxRecDepth 100000 in
def roots_d67_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_2 : Lower dom_d67_2 roots_d67_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919131751843889152, 2, 34)] (by decide +kernel) (by decide +kernel) low_d99_2

def dom_d72_0 : Nat := 71777214294589695
set_option maxRecDepth 100000 in
def roots_d72_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_0 : Lower dom_d72_0 roots_d72_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(47851476196393130, 20, 21)] (by decide +kernel) (by decide +kernel) low_d73_0

def dom_d69_4 : Nat := 5787213827046133840
set_option maxRecDepth 100000 in
def roots_d69_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_4 : Lower dom_d69_4 roots_d69_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(5764695485306654720, 6, 14)] (by decide +kernel) (by decide +kernel) low_d77_4

def dom_d68_4 : Nat := 17361641481138401520
set_option maxRecDepth 100000 in
def roots_d68_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_4 : Lower dom_d68_4 roots_d68_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(11574427654092267680, 20, 21)] (by decide +kernel) (by decide +kernel) low_d69_4

def dom_d69_0 : Nat := 361700864190383365
set_option maxRecDepth 100000 in
def roots_d69_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d69_0 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48)]
theorem lowT_d69_0 : Lower dom_d25_0 roots_d25_0 (applyMoves isoMv_d69_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d25_0
theorem low_d69_0 : Lower dom_d69_0 roots_d69_0 goalT 4 :=
  lower_iso isoMv_d69_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d69_0

def dom_d76_4 : Nat := 67555025218437360
set_option maxRecDepth 100000 in
def roots_d76_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_4 : Lower dom_d76_4 roots_d76_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45036683478958240, 20, 21)] (by decide +kernel) (by decide +kernel) low_d77_4

def dom_d64_0 : Nat := 18446744073709551615
set_option maxRecDepth 100000 in
def roots_d64_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_0_pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (5, 21), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 25), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (13, 15), (13, 29), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (32, 34), (32, 48), (33, 35), (33, 49), (36, 38), (36, 52), (37, 39), (37, 53), (40, 42), (40, 56), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61)]
set_option maxRecDepth 100000 in
def Sd64_0_r1sG : List Nat := [2, 3, 5, 6, 6, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45]
set_option maxRecDepth 100000 in
def Sd64_0_r2sG : List Nat := [34, 35, 21, 14, 22, 38, 15, 23, 39, 24, 25, 14, 26, 42, 15, 27, 43, 14, 28, 15, 29, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 34, 48, 35, 49, 38, 52, 39, 53, 42, 56, 43, 57, 46, 60, 47, 61]
def Sd64_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd64_0_pool6G : List Nat := []
def Sd64_0_xsM : List Nat := roots_d64_0.map (· &&& dom_d64_0)
def Sd64_0_goalM : Nat := goalT &&& dom_d64_0
def Sd64_0_NN : Nat → Nat
  | 6 => 14
  | 7 => 9
  | 8 => 1
  | _ => 0
def Sd64_0_dictT : Nat → List Nat
  | 0 => [281470681808895, 71777214294589695, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18446744069414584320, 3689348814741910323, 18374966859414961920, 18432387754677305088, 18446462603027742720, 18446674533894045888, 225176545447116, 17361640450346250240, 18446742978492890880, 18374967954631622655, 1085102592571150095, 1095216660735, 3689573991287357439, 14757394382794312704, 17361376567555522560, 13889313184910721216, 14757170082422194176]
  | _ => []
def Sd64_0_wireAt (i : Nat) : Nat := (Sd64_0_dictT (i / 64)).getD (i % 64) 0
def Sd64_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 6, 2, 4, 7, 5], [2, 3, 4, 7, 8, 9, 5], [2, 3, 4, 7, 9, 10, 5], [11, 2, 3, 4, 7, 9, 5], [2, 3, 12, 7, 9, 13, 5], [2, 3, 4, 7, 14, 9, 5], [15, 6, 2, 7, 9, 5], [16, 2, 3, 4, 7, 9, 5], [17, 2, 3, 4, 7, 9, 5], [1, 6, 2, 4, 9, 5], [2, 3, 12, 7, 9, 5], [2, 18, 3, 4, 7, 9, 5], [0, 15, 2, 3, 7, 5]]
  | _ => []
def Sd64_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[15, 2, 3, 7, 9, 5], [2, 3, 19, 4, 7, 9, 5], [2, 3, 4, 7, 9, 13, 5], [2, 20, 3, 4, 7, 9, 5], [0, 2, 3, 4, 7, 9, 5], [6, 2, 4, 7, 9, 5], [1, 2, 3, 4, 9, 5], [0, 2, 3, 4, 7, 5], [2, 21, 3, 4, 7, 9, 5]]
  | _ => []
def Sd64_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[2, 3, 4, 7, 9, 5]]
  | _ => []
def Sd64_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd64_0_stT_L6
  | 7 => Sd64_0_stT_L7
  | 8 => Sd64_0_stT_L8
  | _ => fun _ => []
def Sd64_0_SS (s j : Nat) : List Nat := ((Sd64_0_stT s (j / 64)).getD (j % 64) []).map Sd64_0_wireAt
def Sd64_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w))
theorem Sd64_0_SD_eq (s j : Nat) :
    Sd64_0_SD s j = (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w)) := rfl
def Sd64_0_htAt (s i : Nat) : Nat := hk 0 (Sd64_0_SS s i)
def Sd64_0_BM : Nat → Nat
  | 6 => 22
  | 7 => 14
  | 8 => 2
  | _ => 1
def Sd64_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 2, 2, 2, 3, 3, 5, 5, 6, 7, 7, 8, 8, 9, 9, 11, 11, 12]
  | _ => []
def Sd64_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 3, 4, 5, 5, 5, 6, 7, 7, 9, 9]
  | _ => []
def Sd64_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_0_btT : Nat → Nat → List Nat
  | 6 => Sd64_0_btT_L6
  | 7 => Sd64_0_btT_L7
  | 8 => Sd64_0_btT_L8
  | _ => fun _ => []
def Sd64_0_btAt (s b : Nat) : Nat := (Sd64_0_btT s (b / 64)).getD (b % 64) 0
def Sd64_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd64_0_htAt s) (Sd64_0_NN s) h1 4 (Sd64_0_btAt s (h1 % Sd64_0_BM s))
def Sd64_0_idx (s : Nat) (zs : List Nat) : Nat := Sd64_0_idxH s (hk 0 zs)
def Sd64_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (1359778305, 0), (1359778304, 0), (2, 0), (6, 0), (1376834052, 0), (819459, 0), (3, 0), (5, 0), (83943937, 0), (803073, 0), (262400, 0), (8448, 0), (57601, 0), (57604, 0), (1065220, 0), (4, 0), (803072, 0), (57600, 0), (41216, 0), (823553, 0), (1081604, 0), (823552, 0), (73988, 0), (1102084, 0), (262401, 0), (24836, 0), (24832, 0), (786688, 0), (24833, 0), (540932, 0), (41220, 0), (7, 0), (786689, 0), (41217, 0), (8449, 0)]
  | _ => []
def Sd64_0_CM : Nat → Nat
  | 5 => 12
  | 6 => 73
  | 7 => 21
  | _ => 1
def Sd64_0_cpT_L5 : Nat → List Nat
  | 0 => [187939618817, 11098217775108, 14654576132097, 22650847494154, 23385147572225, 4987298447361, 17260578209798, 22465090158601, 16523967725575, 20351815122946, 9056091373570, 11399864320006, 18085569822728, 12629141553155, 20527112585223, 112934453248, 11147539972101, 15715567665155, 9672376451072, 13825421803521, 19932866150400, 20909018513410, 9968099655683]
  | _ => []
def Sd64_0_cpT_L6 : Nat → List Nat
  | 0 => [1622347546659, 537962872855, 2110470357006, 1894244155401, 1049025576980, 1061764268059, 1482752131095, 810968350746, 1537148387347, 1772266717204, 2427019067406, 2260389527571, 794367361048, 1145646022687, 2737859788829, 902563430426, 2244874993685, 2518614147086, 145615159311, 3293783982081, 3553871527944, 633737969688, 1245552705559, 734388289558, 2336470073365, 3479178838051, 1573260230660, 2511476228101, 1378818523169, 1497656000544, 1846527131663, 919258333212, 3195236384799, 2847936348164, 3366844629010, 2900597669905, 103164542989, 620263964676, 826405683213, 230808485905, 1449687515160, 2463434211350, 3289030066193, 3559799980032, 3239486619652, 3351034265608, 1112378245150, 2003031293971, 1157168037906, 1911742070816, 2533317804068, 1366250881024, 2322439798796, 2671156396052, 2809958629402, 900666097691, 1262297415708, 1922175074304, 2056516730896, 2556482027550, 2624912883748, 2878363992065, 102178160652, 1295552610309]
  | 1 => [2236636659724, 3852687376403, 2959877799948, 3055191064596, 658102353932, 772930994184, 3670543302679, 1485977747469, 1333226242079, 2949276958744, 2969209536542, 1589408497683, 38302777349, 1336557830176, 1382718308369, 2145332690945, 2767132885017, 3060804616222, 2770982993929, 3558991790084, 1162142810116, 1671238975522, 2766340947973, 44596527104, 469622718486, 894169120782, 1990402375687, 600520720384, 1097917005853, 897418264593, 1821158146077, 2343325466637, 3789964115973, 2109330030605, 2500707745810, 733408395272, 194506588176, 1622875111428, 3318956883976, 1671116947460, 3528070266914, 1457259216929, 111480012814, 1603389030434, 2533672353797, 795554873344, 2273690976264, 2897551228932, 3146158374943, 3619665346594, 84344963083, 882813632537, 2545221763100, 203075092494, 955465465880, 3055575695387, 234264133650, 773321392153, 2326688694298, 381384523796, 1589144780808, 1589979643904, 2495748046872, 3529958227977]
  | 2 => [3464508145697, 3843808428040, 532397293572, 1941176254475, 338816073747, 339072909328, 1932495814665, 3654133088256, 570187710478, 2032771334155, 3209708109838, 3671941185545, 353961508873, 1134639710217, 388043636757, 720106881043]
  | _ => []
def Sd64_0_cpT_L7 : Nat → List Nat
  | 0 => [1237875425288, 12206827438080, 3588822466560, 6859410964480, 10420988477448, 3122712346624, 5527072276480, 9285448499208, 9849194217489, 4093925195776, 4736808779777, 4869572001796, 7515660419072, 12464970792977, 13046437380100, 9753181421568, 6272251265033, 7760205053952, 1893560352768, 3195517075465, 5055210717185, 1330448171008, 6552276762641, 13329759076369, 3709489905681, 11685679792129, 10274329001984, 5165541752836, 9692703424512, 10060949553161, 10087294238728, 1326742241297, 12039562657809, 3262946541568, 8423357218833, 2804310343680, 3295832244228, 10395213955080, 13024978599953, 9425875238929, 12288566231044]
  | _ => []
def Sd64_0_cpT : Nat → Nat → List Nat
  | 5 => Sd64_0_cpT_L5
  | 6 => Sd64_0_cpT_L6
  | 7 => Sd64_0_cpT_L7
  | _ => fun _ => []
def Sd64_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 6, 8, 10, 13, 13, 15, 18, 22, 23, 23]
  | _ => []
def Sd64_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 4, 7, 11, 12, 15, 18, 21, 23, 26, 28, 31, 32, 33, 33, 35, 36, 37, 39, 40, 44, 44, 46, 48, 51, 55, 56, 62, 66, 68, 69, 71, 72, 75, 76, 78, 82, 84, 85, 87, 88, 91, 93, 97, 99, 100, 100, 103, 103, 105, 106, 109, 114, 117, 120, 120, 120, 123, 124, 126, 126]
  | 1 => [128, 130, 132, 134, 136, 140, 142, 142, 143, 144]
  | _ => []
def Sd64_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 9, 9, 15, 16, 17, 18, 18, 21, 23, 24, 26, 27, 31, 31, 33, 35, 39, 41]
  | _ => []
def Sd64_0_cbT : Nat → Nat → List Nat
  | 5 => Sd64_0_cbT_L5
  | 6 => Sd64_0_cbT_L6
  | 7 => Sd64_0_cbT_L7
  | _ => fun _ => []
def Sd64_0_cbAt (s b : Nat) : Nat := (Sd64_0_cbT s (b / 64)).getD (b % 64) 0
def Sd64_0_cpAt (s i : Nat) : Nat := (Sd64_0_cpT s (i / 64)).getD (i % 64) 0
def Sd64_0_cvAt (k : Nat) : Nat :=
  let e := (Sd64_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd64_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d65_0 roots_d65_0 7 s ws hint
  | 1 => checkCutEntry dom_d65_1 roots_d65_1 7 s ws hint
  | 2 => checkCutEntry dom_d67_2 roots_d67_2 5 s ws hint
  | 3 => checkCutEntry dom_d72_0 roots_d72_0 6 s ws hint
  | 4 => checkCutEntry dom_d96_0 roots_d96_0 7 s ws hint
  | 5 => checkCutEntry dom_d68_4 roots_d68_4 6 s ws hint
  | 6 => checkCutEntry dom_d69_0 roots_d69_0 4 s ws hint
  | 7 => checkCutEntry dom_d76_4 roots_d76_4 5 s ws hint
  | _ => false
def Sd64_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd64_0_cpAt s) (fun k => Sd64_0_checkCutByIdx s ws (Sd64_0_cvAt k)) (h1 / Sd64_0_CM s) 12
    (Sd64_0_cbAt s (h1 % Sd64_0_CM s)) (Sd64_0_cbAt s (h1 % Sd64_0_CM s + 1))
def Sd64_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd64_0_cutHitH s (hk 0 ws) ws
theorem Sd64_0_cutHitH_sound {u ys} (h : Sd64_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d64_0 Sd64_0_goalM u ys := by
  unfold Sd64_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd64_0_checkCutByIdx u ys (Sd64_0_cvAt k) = true := hk1
  unfold Sd64_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_4 _ hc
  · contradiction
theorem Sd64_0_cutHit_sound {u ys} (h : Sd64_0_cutHit u ys = true) : ¬ RunD dom_d64_0 Sd64_0_goalM u ys := Sd64_0_cutHitH_sound h
def Sd64_0_symsG : List (List (Nat × Nat)) := []
theorem Sd64_0_symsG_ok : Sd64_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d64_0 == dom_d64_0) && (applyMoves ms Sd64_0_goalM == Sd64_0_goalM)) = true := by decide +kernel
def Sd64_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd64_0_xsG : List Nat := []
def Sd64_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd64_0_symsG cz (hk 0 cz)
def Sd64_0_oriC (zs : List Nat) : List Nat := capply dom_d64_0 Sd64_0_goalM (csel (ckeys Sd64_0_xsG Sd64_0_goalM zs) Sd64_0_netG) zs
def Sd64_0_ori (zs : List Nat) : List Nat := Sd64_0_oriP (Sd64_0_oriC zs)
theorem Sd64_0_ori_ok {u ys} (h : RunD dom_d64_0 Sd64_0_goalM u ys) : RunD dom_d64_0 Sd64_0_goalM u (Sd64_0_ori ys) :=
  pickMin_runD 0 (Sd64_0_oriC ys) (capply_runD (csel (ckeys Sd64_0_xsG Sd64_0_goalM ys) Sd64_0_netG) ys h) Sd64_0_symsG (Sd64_0_oriC ys) (hk 0 (Sd64_0_oriC ys)) Sd64_0_symsG_ok (capply_runD (csel (ckeys Sd64_0_xsG Sd64_0_goalM ys) Sd64_0_netG) ys h)
def Sd64_0_Z (s : Nat) := bar dom_d64_0 Sd64_0_goalM Sd64_0_pairsG Sd64_0_r1sG Sd64_0_r2sG Sd64_0_mpG Sd64_0_SD Sd64_0_SS Sd64_0_NN Sd64_0_htAt Sd64_0_idxH Sd64_0_ori 0 Sd64_0_pool6G Sd64_0_cutHitH s
theorem Sd64_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 0 i = true := by omega
theorem Sd64_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 1 i = true := by omega
theorem Sd64_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 2 i = true := by omega
theorem Sd64_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 3 i = true := by omega
theorem Sd64_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 4 i = true := by omega
theorem Sd64_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 5 i = true := by omega
theorem Sd64_0_z6_0 : span (Sd64_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd64_0_z6_1 : span (Sd64_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd64_0_z6_2 : span (Sd64_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd64_0_z6_3 : span (Sd64_0_Z 6) 2 12 = true := by decide +kernel
theorem Sd64_0_z6 : ∀ i, 0 ≤ i → i < 14 → Sd64_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd64_0_z6_0 i (by omega) (by omega) else span_ok Sd64_0_z6_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd64_0_z6_2 i (by omega) (by omega) else span_ok Sd64_0_z6_3 i (by omega) (by omega)))
theorem Sd64_0_z7_0 : span (Sd64_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd64_0_z7_1 : span (Sd64_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd64_0_z7_2 : span (Sd64_0_Z 7) 1 8 = true := by decide +kernel
theorem Sd64_0_z7 : ∀ i, 0 ≤ i → i < 9 → Sd64_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd64_0_z7_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd64_0_z7_1 i (by omega) (by omega) else span_ok Sd64_0_z7_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd64_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd64_0_Z 8) 1 0 = true)
theorem Sd64_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd64_0_NN s, Sd64_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd64_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z8 i (Nat.zero_le i) hi
def Sd64_0_RootG (s : Nat) : Bool :=
  scr dom_d64_0 Sd64_0_goalM s Sd64_0_pool6G Sd64_0_xsM || Sd64_0_cutHit s (Sd64_0_ori Sd64_0_xsM) || found Sd64_0_SS Sd64_0_NN Sd64_0_idx s (Sd64_0_ori Sd64_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_rootChecked : span Sd64_0_RootG 4 5 = true := by decide +kernel
theorem Sd64_0_proper_failG : ∀ zs ∈ Sd64_0_xsM.sublists, zs ≠ Sd64_0_xsM → unorientedCov Sd64_0_pairsG zs = false := by decide +kernel
theorem Sd64_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d64_0 Sd64_0_goalM s Sd64_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd64_0_rootChecked s hmin (by omega)
  unfold Sd64_0_RootG at hr
  rw [scr_no Sd64_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd64_0_cutHit_sound hcut (Sd64_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd64_0_SD_eq (by decide +kernel) Sd64_0_ori_ok Sd64_0_cutHitH_sound Sd64_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd64_0_ori_ok h))
theorem Sd64_0_noCircuit : Lower dom_d64_0 roots_d64_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd64_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd64_0_proper_failG Sd64_0_noRunFull
theorem low_d64_0 : Lower dom_d64_0 roots_d64_0 goalT 9 := Sd64_0_noCircuit

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((47851476196393130 * 18446744073709551616 + 47851476196393130), 20, 21)] (by decide +kernel) (by decide +kernel) low_d9_0

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d17_1 : List (Nat × Nat) := [(18446462603027742720, 48)]
theorem lowT_d17_1 : Lower dom_d65_1 roots_d65_1 (applyMoves isoMv_d17_1 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d65_1
theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 7 :=
  lower_iso isoMv_d17_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d17_1

def dom_d19_3 : Nat := (150117696964744 * 18446744073709551616 + 150117696964744)
set_option maxRecDepth 100000 in
def roots_d19_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_3 : Lower dom_d19_3 roots_d19_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((150117696929792 * 18446744073709551616 + 150117696929792), 3, 35)] (by decide +kernel) (by decide +kernel) low_d51_3

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 7, 23)] (by decide +kernel) (by decide +kernel) low_d19_3

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((45036683478958240 * 18446744073709551616 + 45036683478958240), 20, 21)] (by decide +kernel) (by decide +kernel) low_d13_4

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 20, 21)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d10_0 : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
set_option maxRecDepth 100000 in
def roots_d10_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_0 : Lower dom_d10_0 roots_d10_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 9570295239278626), 20, 21)] (by decide +kernel) (by decide +kernel) low_d11_0

def dom_d21_0 : Nat := (5519032976645 * 18446744073709551616 + 5519032976645)
set_option maxRecDepth 100000 in
def roots_d21_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d21_0 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d21_0 : Lower dom_d25_0 roots_d25_0 (applyMoves isoMv_d21_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d25_0
theorem low_d21_0 : Lower dom_d21_0 roots_d21_0 goalT 4 :=
  lower_iso isoMv_d21_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d21_0

def dom_d63_20 : Nat := (1048576 * 18446744073709551616 + 1048576)
set_option maxRecDepth 100000 in
def roots_d63_20 : List Nat := [xs256.getD 6 0]

theorem low_d63_20 : Lower dom_d63_20 roots_d63_20 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_20 : Nat := (4503599628419072 * 18446744073709551616 + 4503599628419072)
set_option maxRecDepth 100000 in
def roots_d31_20 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_20 : Lower dom_d31_20 roots_d31_20 goalT 1 := lower_base (by decide +kernel)

def dom_d23_20 : Nat := (1157425104503701504 * 18446744073709551616 + 1157425104503701504)
set_option maxRecDepth 100000 in
def roots_d23_20 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d23_20 : Lower dom_d23_20 roots_d23_20 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152921504875282432 * 18446744073709551616 + 1152921504875282432), 20, 28)] (by decide +kernel) (by decide +kernel) low_d31_20

def dom_d22_20 : Nat := (3472275313511104512 * 18446744073709551616 + 3472275313511104512)
set_option maxRecDepth 100000 in
def roots_d22_20 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d22_20 : Lower dom_d22_20 roots_d22_20 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 20, 21)] (by decide +kernel) (by decide +kernel) low_d23_20

def dom_d95_16 : Nat := 281474976776192
set_option maxRecDepth 100000 in
def roots_d95_16 : List Nat := [xs256.getD 5 0]

theorem low_d95_16 : Lower dom_d95_16 roots_d95_16 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d27_16 : Nat := (4785074605195264 * 18446744073709551616 + 4785074605195264)
set_option maxRecDepth 100000 in
def roots_d27_16 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d27_16 : Lower dom_d27_16 roots_d27_16 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4503599628419072 * 18446744073709551616 + 4503599628419072), 80, 84), ((4785074605195264 * 18446744073709551616 + 0), 20, 84)] (by decide +kernel) (by decide +kernel) low_d95_16

def dom_d26_16 : Nat := (14355223815585792 * 18446744073709551616 + 14355223815585792)
set_option maxRecDepth 100000 in
def roots_d26_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_16 : Lower dom_d26_16 roots_d26_16 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570149210390528 * 18446744073709551616 + 9570149210390528), 20, 21)] (by decide +kernel) (by decide +kernel) low_d27_16

def dom_d95_80 : Nat := (281474976776192 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_80 : List Nat := [xs256.getD 5 0]

theorem low_d95_80 : Lower dom_d95_80 roots_d95_80 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d87_80 : Nat := (72339069031481344 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d87_80 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d87_80 : Lower dom_d87_80 roots_d87_80 goalT 1 := lower_base (by decide +kernel)

def dom_d83_80 : Nat := (1229764173535182848 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d83_80 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d83_80 : Lower dom_d83_80 roots_d83_80 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 0), 80, 84)] (by decide +kernel) (by decide +kernel) low_d87_80

def dom_d63_40 : Nat := (1099511627776 * 18446744073709551616 + 1099511627776)
set_option maxRecDepth 100000 in
def roots_d63_40 : List Nat := [xs256.getD 6 0]

theorem low_d63_40 : Lower dom_d63_40 roots_d63_40 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d47_40 : Nat := (72058693549555712 * 18446744073709551616 + 72058693549555712)
set_option maxRecDepth 100000 in
def roots_d47_40 : List Nat := [xs256.getD 4 0, xs256.getD 6 0]

theorem low_d47_40 : Lower dom_d47_40 roots_d47_40 goalT 1 := lower_base (by decide +kernel)

def dom_d45_40 : Nat := (360293467747778560 * 18446744073709551616 + 360293467747778560)
set_option maxRecDepth 100000 in
def roots_d45_40 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d45_40 : Lower dom_d45_40 roots_d45_40 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774198222848 * 18446744073709551616 + 288234774198222848), 40, 42)] (by decide +kernel) (by decide +kernel) low_d47_40

def dom_d29_20 : Nat := (22517998142095360 * 18446744073709551616 + 22517998142095360)
set_option maxRecDepth 100000 in
def roots_d29_20 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d29_20 : Lower dom_d29_20 roots_d29_20 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014398513676288 * 18446744073709551616 + 18014398513676288), 20, 22)] (by decide +kernel) (by decide +kernel) low_d31_20

def dom_d28_20 : Nat := (67553994426286080 * 18446744073709551616 + 67553994426286080)
set_option maxRecDepth 100000 in
def roots_d28_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d28_20 : Lower dom_d28_20 roots_d28_20 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((45035996284190720 * 18446744073709551616 + 45035996284190720), 20, 21)] (by decide +kernel) (by decide +kernel) low_d29_20

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764695485306654720 * 18446744073709551616 + 5764695485306654720), 6, 14)] (by decide +kernel) (by decide +kernel) low_d13_4

def dom_d119_16 : Nat := 16842752
set_option maxRecDepth 100000 in
def roots_d119_16 : List Nat := [xs256.getD 3 0]

theorem low_d119_16 : Lower dom_d119_16 roots_d119_16 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d51_16 : Nat := (286326784 * 18446744073709551616 + 286326784)
set_option maxRecDepth 100000 in
def roots_d51_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d51_16 : Lower dom_d51_16 roots_d51_16 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((269484032 * 18446744073709551616 + 269484032), 80, 84), ((286326784 * 18446744073709551616 + 0), 20, 84)] (by decide +kernel) (by decide +kernel) low_d119_16

def dom_d50_16 : Nat := (858980352 * 18446744073709551616 + 858980352)
set_option maxRecDepth 100000 in
def roots_d50_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d50_16 : Lower dom_d50_16 roots_d50_16 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((572653568 * 18446744073709551616 + 572653568), 20, 21)] (by decide +kernel) (by decide +kernel) low_d51_16

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 68), (5, 21), (5, 69), (6, 14), (6, 22), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 24), (8, 72), (9, 25), (9, 73), (10, 14), (10, 26), (10, 42), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (12, 14), (12, 28), (12, 76), (13, 15), (13, 29), (13, 77), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (32, 34), (32, 48), (33, 35), (36, 38), (37, 39), (40, 42), (41, 43), (44, 46), (45, 47), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (80, 84)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [2, 3, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 32, 32, 33, 36, 37, 40, 41, 44, 45, 64, 64, 65, 65, 66, 66, 67, 80]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [34, 35, 68, 21, 69, 14, 22, 38, 70, 15, 23, 39, 71, 24, 72, 25, 73, 14, 26, 42, 74, 15, 27, 43, 75, 14, 28, 76, 15, 29, 77, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 34, 48, 35, 38, 39, 42, 43, 46, 47, 68, 72, 69, 73, 70, 74, 71, 84]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [49668399117164, 22339254703444, 48409959621154, 19044228685896, 91333241430320, 11043727306840, 45273927797869, 73693271960132, 91611976779860, 13478217932868, 19928985385008, 14345814701128, 35460648301408]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 5 => 9
  | 6 => 114
  | 7 => 261
  | 8 => 112
  | 9 => 18
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(1085102592571150095 * 18446744073709551616 + 1085102592571150095), (17216961135462248174 * 18446744073709551616 + 17216698429492559872), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 18446687779573189836), (4340410370284600380 * 18446744073709551616 + 4340410370284600380), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (18446744073709551615 * 18446744073709551616 + 18446462603027742720), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (1085102592571150095 * 18446744073709551616 + 1085350949055099120), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18438018216285503456 * 18446744073709551616 + 18438017254212828928), (1229782938247303441 * 18446744073709551616 + 1230045644216991743), (71777214294589695 * 18446744073709551616 + 71777214294589695), (3689348814741910323 * 18446744073709551616 + 3689517697150995660), (18446744073187418336 * 18446744073709551616 + 18446744073187360768), (1085102592571150095 * 18446744073709551616 + 1085367506154029055), (18446744073709551615 * 18446744073709551616 + 18446727516610621680), (3689348814741910323 * 18446744073709551616 + 3689348814741910323), (16204198715729174752 * 18446744073709551616 + 16204198715729174752), (14757395258967641292 * 18446744073709551616 + 14757395258765525184), (17216961135462248174 * 18446744073709551616 + 17216961135462248174), 281470681808895, (12297829382473034410 * 18446744073709551616 + 12297923206033637375), (281470681808895 * 18446744073709551616 + 281470681808895), (17216961135462248174 * 18446744073709551616 + 17216961135226446048), (17361641481138401520 * 18446744073709551616 + 17361376567555522560), 4294967295, (14757395258967641292 * 18446744073709551616 + 14757170082422194176), (18446744073709551615 * 18446744073709551616 + 18446518897164104499), 225176545447116, (18442521884633399280 * 18446744073709551616 + 18442521884628156320), (18446744073709551615 * 18446744073709551616 + 18446744073187418336), (18422818335611355050 * 18446744073709551616 + 18422818335611355050), (17361641481138401520 * 18446744073709551616 + 17361641481138401280), (17361641481138401520 * 18446744073709551616 + 17361588498421825728), (14757395258967641292 * 18446744073709551616 + 14757395258954271744), (12659530246663417775 * 18446744073709551616 + 12659530246663417775), (3689348814741910323 * 18446744073709551616 + 3689573991287357439), (16204198715729174752 * 18446744073709551616 + 16203951463051821056), (18446744073709551615 * 18446744073709551616 + 18446744072277895850), (18441958926089912302 * 18446744073709551616 + 18441957903887695616), (14757395258967641292 * 18446744073709551616 + 14757451553104003071), (3689348814741910323 * 18446744073709551616 + 3689348814944026431), (18442521884633399280 * 18446744073709551616 + 18442520853841248000), (17216961135462248174 * 18446744073709551616 + 17216945682169913568), (17216961135462248174 * 18446744073709551616 + 17216960113260031488), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (18229723555195321596 * 18446744073709551616 + 18229723555195321596), (17361641481138401520 * 18446744073709551616 + 17361640450346250240), (13889313184910721216 * 18446744073709551616 + 13889326430589865164), (18438018216285503456 * 18446744073709551616 + 18438018216285503456), (18442521884633399280 * 18446744073709551616 + 18442521884633399280), (18446744073709551615 * 18446744073709551616 + 18446674533894045888), (17216961135462248174 * 18446744073709551616 + 17216961135394876138), (1085102592571150095 * 18446744073709551616 + 1085103623363301375), (18446744072648442048 * 18446744073709551616 + 18446744072648392704), (4557430888798830399 * 18446744073709551616 + 4557430888798830399), (71777214294589695 * 18446744073709551616 + 71776995251257548), (17361641481138401520 * 18446744073709551616 + 17361641479790960800), (17213020425657839328 * 18446744073709551616 + 17213020425657839328), (14757395258967641292 * 18446744073709551616 + 14757395258967641088)]
  | 1 => [(18446744073456906480 * 18446744073709551616 + 18446744073456906240), (18446744073456906480 * 18446744073709551616 + 18446744073456844800), (2242545357980376863 * 18446744073709551616 + 2242545357980376863), 264913582878960, (17361641481138401520 * 18446744073709551616 + 17361658038237331455), (11574427654092267680 * 18446744073709551616 + 11574515958619894000), (18446744073709551615 * 18446744073709551616 + 0), (18429010879589711808 * 18446744073709551616 + 18429010054955990784), (1085102592571150095 * 18446744073709551616 + 1085155575287725887), (18446727516610621680 * 18446744073709551616 + 18446727516610621680), (18374966859414961920 * 18446744073709551616 + 18374967954631622655), (18446744073709551615 * 18446744073709551616 + 18446479160126672655), (18446744073709551615 * 18446744073709551616 + 18446744073709551360), (17578661999652631539 * 18446744073709551616 + 17578661999652631539), (14754017507706719424 * 18446744073709551616 + 14754017507706719424), (18432388630850633676 * 18446744073709551616 + 18432388630850633676), (13889313184910721216 * 18446744073709551616 + 13889101254044418048), (18446744073456906240 * 18446744073709551616 + 18446744073456906240), (18446744073709551615 * 18446744073709551616 + 18446744073692839680), (18446744073709551615 * 18446744073709551616 + 18446744073709486080), (14757394382794312704 * 18446744073709551616 + 14757394382794312704), (18446742978492890880 * 18446744073709551616 + 18446742978492890880), (17361640450346250240 * 18446744073709551616 + 17361640450346250240), (18446744073709551615 * 18446744073709551616 + 18446744073456906480), (18446479160126672655 * 18446744073709551616 + 18446479160126672655), (17348130476094714048 * 18446744073709551616 + 17348130476094714048), 65535, (17361641481138401520 * 18446744073709551616 + 17361641481138339840), (18446674533894045888 * 18446744073709551616 + 18446674533894045888), (18446687779573189836 * 18446744073709551616 + 18446687779573189836), (14757382013288497344 * 18446744073709551616 + 14757382013288497344), (18446744073709551615 * 18446744073709551616 + 18446742978492890880), (18432388630850633676 * 18446744073709551616 + 18432107379212156928), (17361588498421825728 * 18446744073709551616 + 17361588498421825728), (18446687728033582272 * 18446744073709551616 + 18446687728033582272), (18432388630850633676 * 18446744073709551616 + 18432387754677305088), (18442521678474969024 * 18446744073709551616 + 18442521678474969024), (18229723555195321596 * 18446744073709551616 + 18229445395933298688), (18389322302273879859 * 18446744073709551616 + 18389322302273879859), (18446744073709551615 * 18446744073709551616 + 18446744072850558156), (14974415777481871311 * 18446744073709551616 + 14974415777481871311), (16927600444109941482 * 18446744073709551616 + 16927600444109941482), (17361641481138401520 * 18446744073709551616 + 17361641481122672640), (17361641481138401520 * 18446744073709551616 + 17361641480329937088), (14757395258967641292 * 18446744073709551616 + 14757395258967588864), (1095216660735 * 18446744073709551616 + 1095216660735), (18446744073709551615 * 18446744073709551616 + 18446744073703980970), (18429010879589711808 * 18446744073709551616 + 18429010879589711808), (17216961135462248174 * 18446744073709551616 + 17216886076613765802), (18442465603381939392 * 18446744073709551616 + 18442465603381939392), 16711935, (14757395258967641292 * 18446744073709551616 + 14757394382794312704), (18442521884633399280 * 18446744073709551616 + 18442240478376099840), (18446743803126611904 * 18446744073709551616 + 18446743803126611904), (14757395258967641292 * 18446744073709551616 + 14757382013288497344), (18446744073709551615 * 18446744073709551616 + 18446744072648442048), 1095216660735]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 2, 3, 7], [5, 6, 2, 8, 9], [10, 6, 11, 2, 3], [11, 12, 13, 3, 7], [14, 12, 2, 3, 4], [15, 1, 12, 3, 4], [16, 6, 12, 2, 3], [11, 12, 2, 17, 7]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[18, 6, 11, 2, 3, 19], [20, 21, 12, 2, 3, 7], [20, 21, 12, 2, 8, 9], [22, 23, 12, 2, 8, 9], [1, 12, 2, 3, 7, 4], [24, 0, 25, 11, 2, 3], [26, 6, 22, 12, 2, 9], [11, 27, 12, 2, 8, 9], [20, 6, 28, 2, 3, 19], [20, 1, 12, 2, 3, 7], [0, 23, 2, 3, 7, 4], [24, 11, 21, 12, 2, 3], [29, 15, 11, 23, 12, 8], [0, 6, 30, 2, 3, 4], [23, 12, 2, 3, 7, 31], [15, 0, 20, 6, 3, 7], [15, 0, 20, 6, 8, 9], [0, 20, 23, 2, 3, 7], [0, 20, 23, 2, 8, 9], [29, 26, 15, 6, 11, 12], [32, 24, 23, 12, 2, 3], [11, 12, 2, 33, 8, 9], [11, 12, 2, 8, 9, 34], [29, 0, 11, 2, 35, 8], [26, 0, 20, 6, 2, 9], [11, 21, 28, 2, 3, 7], [24, 20, 12, 2, 35, 3], [6, 11, 36, 2, 8, 9], [15, 6, 11, 37, 3, 7], [24, 11, 1, 12, 2, 3], [38, 23, 12, 2, 8, 9], [0, 20, 39, 2, 3, 7], [0, 20, 39, 2, 8, 9], [24, 15, 0, 6, 11, 3], [24, 0, 11, 23, 2, 3], [15, 23, 12, 3, 7, 4], [40, 6, 12, 2, 3, 4], [11, 41, 12, 2, 3, 7], [0, 20, 2, 8, 9, 42], [11, 12, 2, 43, 3, 7], [32, 6, 44, 12, 2, 3], [45, 6, 12, 2, 8, 9], [0, 11, 21, 2, 3, 7], [0, 11, 21, 2, 8, 9], [29, 0, 20, 6, 2, 8], [15, 20, 23, 12, 3, 7], [15, 20, 23, 12, 8, 9], [11, 12, 35, 46, 3, 7], [24, 15, 25, 11, 12, 3], [11, 47, 12, 2, 3, 7], [0, 11, 1, 2, 3, 7], [14, 11, 12, 2, 3, 7], [11, 48, 12, 2, 3, 7], [24, 0, 39, 11, 2, 3], [24, 6, 49, 50, 2, 3], [15, 6, 30, 12, 3, 4], [26, 15, 20, 6, 12, 9], [32, 23, 12, 2, 3, 7], [0, 20, 2, 35, 3, 7], [0, 20, 2, 35, 8, 9], [20, 6, 51, 2, 3, 7], [24, 6, 52, 12, 2, 3], [24, 15, 11, 23, 12, 3], [15, 20, 12, 8, 9, 42]]
  | 1 => [[11, 12, 2, 53, 3, 7], [11, 12, 2, 53, 8, 9], [15, 11, 21, 12, 3, 7], [15, 11, 21, 12, 8, 9], [29, 15, 20, 6, 12, 8], [11, 21, 2, 54, 3, 7], [11, 21, 2, 54, 8, 9], [6, 11, 28, 2, 3, 55], [24, 0, 11, 2, 35, 3], [29, 26, 20, 6, 12, 2], [24, 6, 11, 51, 2, 3], [15, 0, 11, 23, 3, 7], [22, 56, 12, 2, 8, 9], [57, 6, 11, 2, 3, 7], [1, 12, 2, 3, 4], [6, 11, 12, 2, 58, 7], [59, 6, 50, 2, 3, 7], [15, 11, 1, 12, 3, 7], [59, 6, 50, 2, 8, 9], [11, 23, 28, 2, 3, 19], [60, 6, 11, 12, 3, 7], [15, 11, 61, 12, 8, 9], [15, 0, 11, 23, 8, 9], [24, 0, 20, 6, 2, 3], [11, 62, 12, 2, 3, 7], [29, 11, 21, 12, 2, 8], [11, 62, 12, 2, 8, 9], [6, 63, 12, 2, 8, 9], [6, 11, 2, 64, 7], [6, 11, 2, 65, 19], [26, 15, 0, 6, 11, 9], [24, 20, 25, 12, 2, 3], [66, 11, 12, 2, 3, 7], [29, 0, 11, 23, 2, 8], [29, 20, 12, 2, 35, 8], [67, 6, 11, 68, 2, 3], [24, 69, 11, 12, 2, 3], [29, 26, 0, 6, 11, 2], [15, 0, 11, 8, 9, 42], [24, 23, 12, 2, 3, 4], [29, 15, 0, 6, 11, 8], [66, 11, 12, 2, 8, 9], [5, 6, 2, 8, 3, 70], [24, 6, 11, 37, 2, 3], [21, 12, 2, 3, 7, 4], [24, 15, 20, 6, 12, 3], [6, 11, 12, 71, 3, 7], [24, 20, 23, 12, 2, 3], [11, 23, 51, 2, 3, 7], [72, 6, 11, 2, 3, 7]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[24, 6, 11, 12, 2, 73, 3], [6, 11, 12, 2, 74, 3, 7], [6, 30, 12, 2, 3, 4], [6, 11, 12, 2, 3, 7, 75], [6, 11, 12, 2, 8, 9, 76], [20, 6, 12, 77, 2, 8, 9], [6, 78, 11, 12, 2, 8, 9], [6, 49, 11, 28, 2, 3, 7], [24, 0, 6, 11, 2, 3], [24, 11, 12, 2, 35, 3, 7], [6, 11, 28, 12, 2, 79, 3, 7], [0, 20, 6, 11, 2, 8, 9], [6, 80, 11, 12, 2, 3, 7], [6, 11, 12, 2, 8, 81, 70], [6, 11, 12, 2, 8, 82, 83], [24, 20, 6, 11, 12, 2, 3], [20, 6, 12, 2, 54, 8, 9], [49, 11, 12, 2, 35, 3, 7], [6, 84, 11, 12, 2, 8, 9], [20, 12, 2, 35, 8, 9], [11, 23, 12, 2, 8, 9, 82], [6, 11, 51, 2, 8, 3, 7], [20, 6, 12, 2, 8, 85, 9], [26, 15, 20, 6, 12, 3, 70], [0, 6, 11, 2, 8, 9, 82], [15, 0, 11, 23, 8, 3, 70], [6, 11, 86, 12, 2, 3, 7], [26, 6, 11, 12, 2, 9, 87], [20, 6, 12, 2, 3, 7, 19], [0, 6, 11, 2, 88, 3, 7], [6, 11, 89, 12, 2, 8, 9], [49, 11, 23, 12, 2, 8, 9], [90, 6, 11, 12, 2, 8, 9], [0, 20, 6, 12, 2, 8, 9], [0, 11, 2, 35, 3, 7], [6, 11, 91, 12, 2, 8, 9], [0, 6, 49, 11, 2, 8, 9], [6, 11, 12, 2, 92, 3, 7], [6, 49, 12, 2, 93, 3, 7], [15, 0, 6, 11, 8, 3, 7], [6, 11, 12, 2, 46, 3, 7], [6, 49, 50, 2, 3, 7], [6, 49, 12, 2, 3, 7, 4], [24, 25, 11, 12, 2, 3], [6, 94, 11, 12, 2, 8, 9], [20, 6, 12, 2, 3, 7, 95], [11, 62, 12, 2, 8, 3, 70], [0, 11, 23, 12, 2, 3, 7], [6, 11, 12, 2, 3, 7, 55], [0, 20, 6, 2, 8, 3, 7], [0, 11, 23, 2, 8, 9], [59, 6, 11, 12, 2, 3, 7], [23, 12, 2, 3, 7, 4], [6, 11, 12, 2, 96, 3, 7], [6, 11, 97, 12, 2, 8, 9], [6, 11, 12, 2, 8, 98, 3, 70], [6, 11, 12, 2, 99, 3, 7], [6, 11, 12, 2, 100, 8, 3, 70], [18, 6, 11, 12, 2, 3, 7], [15, 6, 11, 12, 3, 7, 4], [0, 39, 11, 2, 3, 7], [40, 6, 11, 12, 2, 3, 7], [29, 6, 49, 11, 12, 2, 8], [15, 20, 6, 11, 12, 3, 7]]
  | 1 => [[49, 11, 12, 2, 35, 8, 9], [11, 21, 2, 54, 8, 3, 70], [11, 23, 28, 12, 2, 3, 7], [6, 11, 12, 101, 2, 3, 7], [6, 49, 11, 2, 54, 8, 9], [66, 11, 12, 2, 8, 3, 70], [0, 6, 11, 28, 2, 3, 7], [24, 6, 11, 28, 12, 2, 3], [29, 11, 23, 12, 2, 8], [6, 11, 86, 12, 2, 8, 9], [11, 23, 12, 2, 54, 3, 7], [0, 6, 11, 2, 8, 88, 9], [20, 6, 12, 2, 8, 9, 87], [32, 24, 6, 11, 12, 2, 3], [29, 0, 6, 11, 2, 8], [0, 11, 2, 35, 8, 9], [24, 15, 6, 11, 12, 3, 7], [59, 6, 50, 2, 8, 3, 70], [24, 6, 11, 12, 2, 54, 3], [26, 6, 11, 12, 2, 9, 82], [0, 11, 21, 2, 8, 3, 70], [6, 11, 12, 2, 8, 92, 9], [6, 49, 12, 2, 8, 93, 9], [24, 11, 12, 2, 35, 3], [0, 20, 23, 2, 8, 3, 70], [15, 6, 49, 11, 12, 3, 7], [6, 11, 12, 2, 3, 7, 31], [6, 49, 50, 2, 8, 9], [15, 20, 6, 12, 8, 9], [6, 11, 51, 2, 3, 7], [24, 15, 6, 11, 12, 8, 3], [26, 15, 0, 6, 11, 3, 70], [24, 20, 6, 12, 2, 3, 7], [0, 6, 11, 2, 85, 3, 7], [24, 6, 11, 12, 2, 85, 3], [0, 20, 39, 2, 8, 3, 70], [0, 11, 23, 12, 2, 8, 9], [26, 6, 49, 11, 12, 2, 9], [15, 11, 12, 8, 9, 42], [20, 6, 49, 12, 2, 3, 7], [30, 11, 23, 12, 2, 3, 7], [11, 28, 12, 2, 35, 3, 7], [67, 24, 6, 11, 12, 2, 3], [24, 20, 6, 12, 2, 8, 3], [26, 0, 20, 6, 2, 3, 70], [20, 6, 12, 2, 102, 3, 7], [0, 6, 11, 2, 8, 9, 103], [15, 11, 23, 12, 3, 7], [0, 6, 30, 11, 2, 3, 7], [24, 0, 6, 11, 12, 2, 3], [15, 6, 11, 12, 8, 93, 9], [24, 6, 30, 11, 12, 2, 3], [6, 11, 12, 2, 102, 3, 7], [20, 12, 2, 8, 9, 42], [15, 0, 6, 11, 3, 7], [29, 11, 12, 2, 35, 8], [11, 21, 12, 2, 3, 7], [0, 39, 11, 2, 8, 9], [0, 6, 11, 104, 2, 3, 7], [20, 23, 12, 2, 3, 7], [49, 11, 105, 12, 2, 3, 7], [20, 6, 12, 2, 73, 3, 7], [26, 0, 6, 11, 2, 9], [6, 11, 12, 2, 92, 85, 3, 70]]
  | 2 => [[0, 20, 6, 2, 3, 7], [6, 11, 106, 12, 2, 8, 9], [0, 20, 2, 35, 8, 3, 70], [0, 6, 11, 2, 3, 7, 75], [6, 11, 12, 2, 65, 7], [6, 11, 107, 12, 2, 8, 9], [6, 108, 11, 12, 2, 8, 9], [11, 23, 12, 2, 54, 8, 9], [109, 6, 11, 12, 2, 3, 7], [0, 6, 11, 2, 93, 3, 7], [30, 11, 12, 2, 35, 3, 7], [11, 12, 2, 8, 9, 82, 110], [24, 6, 11, 12, 68, 2, 3], [0, 6, 11, 2, 3, 7, 4], [6, 78, 11, 12, 2, 3, 7], [6, 11, 51, 12, 2, 3, 7], [20, 6, 12, 2, 8, 9, 82], [15, 6, 11, 12, 8, 9, 83], [11, 1, 12, 2, 3, 7], [20, 6, 12, 2, 3, 7, 31], [15, 6, 49, 11, 12, 8, 9], [6, 11, 97, 2, 54, 8, 3, 70], [29, 26, 6, 11, 12, 2], [32, 6, 11, 12, 2, 3, 7], [11, 23, 12, 2, 3, 7, 19], [0, 6, 11, 2, 8, 85, 9], [6, 11, 12, 2, 88, 3, 7], [11, 61, 12, 2, 8, 9], [6, 22, 12, 2, 8, 9], [11, 12, 2, 53, 8, 3, 70], [20, 12, 2, 35, 3, 7], [20, 6, 12, 2, 8, 9, 83], [20, 6, 49, 12, 2, 8, 9], [6, 38, 11, 12, 2, 8, 9], [49, 11, 12, 2, 8, 9, 42], [15, 11, 23, 12, 8, 9], [6, 11, 12, 2, 111, 3, 7], [6, 30, 12, 2, 93, 3, 7], [6, 11, 12, 2, 102, 8, 9], [59, 6, 11, 12, 2, 8, 9], [30, 11, 112, 12, 2, 3, 7], [6, 11, 89, 12, 2, 3, 7], [6, 11, 37, 2, 3, 7], [6, 30, 12, 2, 3, 7, 4], [15, 0, 6, 11, 8, 9], [11, 23, 12, 2, 3, 7, 95], [11, 21, 12, 2, 8, 9], [67, 6, 11, 12, 2, 3, 7], [26, 0, 6, 11, 12, 2, 9], [6, 11, 12, 111, 8, 85, 3, 70], [6, 78, 12, 2, 8, 93, 3, 70], [24, 15, 6, 11, 12, 3], [20, 23, 12, 2, 8, 9], [0, 6, 11, 2, 3, 7, 95], [20, 6, 12, 2, 8, 73, 9], [15, 20, 6, 11, 12, 8, 9], [6, 22, 11, 12, 2, 8, 9], [0, 20, 6, 2, 8, 9], [29, 6, 11, 12, 2, 8, 85], [6, 11, 28, 2, 3, 7, 19], [6, 11, 12, 2, 113, 8, 3, 70], [24, 20, 6, 12, 2, 3], [6, 94, 11, 12, 2, 3, 7], [114, 6, 11, 12, 2, 8, 9]]
  | 3 => [[0, 11, 2, 8, 9, 42], [15, 6, 11, 28, 12, 3, 7], [24, 6, 11, 12, 2, 74, 3], [0, 6, 11, 2, 79, 3, 7], [6, 11, 28, 2, 8, 3, 19], [24, 6, 11, 12, 2, 79, 3], [109, 6, 11, 12, 2, 8, 9], [0, 6, 11, 2, 8, 93, 9], [6, 12, 2, 111, 8, 93, 3, 70], [20, 6, 28, 12, 2, 3, 7], [24, 6, 11, 12, 2, 93, 3], [29, 15, 6, 11, 12, 8], [6, 11, 97, 12, 2, 3, 7], [6, 115, 11, 12, 2, 3, 7], [20, 6, 12, 77, 2, 3, 7], [6, 11, 51, 2, 3, 7, 95], [24, 6, 11, 12, 2, 3, 4], [15, 11, 21, 12, 8, 3, 70], [6, 11, 12, 2, 116, 3, 7], [15, 20, 23, 12, 8, 3, 70], [0, 20, 6, 11, 2, 3, 7], [29, 20, 6, 12, 2, 8], [6, 11, 12, 2, 8, 88, 9], [26, 6, 11, 12, 2, 54, 9], [6, 11, 12, 2, 8, 117, 3, 70], [11, 23, 12, 2, 8, 9, 87], [6, 11, 28, 2, 3, 19], [24, 25, 11, 12, 2, 3, 7], [20, 6, 12, 2, 54, 3, 7], [6, 84, 11, 12, 2, 3, 7], [15, 0, 20, 6, 8, 3, 70], [6, 118, 11, 12, 2, 3, 7], [20, 21, 12, 2, 8, 3, 70], [6, 49, 11, 2, 54, 3, 7], [6, 11, 12, 2, 8, 9, 119], [6, 11, 12, 2, 116, 8, 3], [24, 6, 11, 12, 2, 3, 19], [15, 20, 6, 12, 8, 3, 7], [6, 11, 28, 2, 73, 3, 7], [6, 11, 37, 12, 2, 3, 7], [20, 6, 12, 2, 102, 8, 9], [6, 11, 12, 2, 111, 8, 9], [20, 6, 12, 2, 85, 3, 7], [15, 6, 11, 12, 8, 9, 103], [15, 6, 30, 11, 12, 3, 7], [24, 11, 23, 12, 2, 3, 7], [49, 11, 23, 12, 2, 3, 7], [24, 0, 6, 11, 2, 3, 7], [0, 6, 11, 2, 8, 9, 83], [0, 6, 11, 104, 2, 8, 9], [0, 20, 6, 12, 2, 3, 7], [20, 6, 30, 12, 2, 3, 7], [49, 11, 105, 12, 2, 8, 9], [0, 6, 49, 11, 2, 3, 7], [24, 6, 11, 12, 2, 3, 95], [24, 6, 49, 11, 12, 2, 3], [26, 15, 6, 11, 12, 9], [24, 6, 11, 44, 12, 2, 3], [15, 20, 6, 12, 3, 7], [24, 0, 6, 11, 2, 8, 3], [6, 11, 2, 54, 8, 92, 3, 70], [6, 49, 2, 54, 8, 93, 3, 70], [0, 6, 11, 2, 79, 8, 9], [26, 20, 6, 12, 2, 9]]
  | 4 => [[24, 6, 11, 12, 50, 2, 3], [0, 11, 23, 2, 3, 7], [24, 11, 23, 12, 2, 3], [15, 6, 11, 12, 93, 3, 7], [120, 6, 11, 12, 2, 3, 7]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[6, 11, 12, 2, 93, 3, 7], [24, 6, 11, 12, 2, 3], [6, 11, 12, 2, 54, 8, 93, 3, 70], [26, 6, 49, 11, 12, 2, 3, 70], [11, 23, 12, 2, 54, 8, 3, 70], [6, 11, 12, 2, 111, 8, 3, 70], [6, 49, 12, 2, 8, 93, 3, 70], [6, 11, 86, 12, 2, 8, 3, 70], [20, 6, 12, 2, 8, 9], [6, 11, 12, 2, 79, 3, 7], [6, 30, 11, 12, 2, 8, 3, 7], [20, 6, 12, 2, 8, 3, 7], [6, 11, 12, 2, 8, 93, 9], [11, 23, 12, 2, 8, 9], [20, 6, 12, 2, 8, 73, 3, 70], [24, 6, 11, 12, 2, 8, 3], [6, 11, 97, 12, 2, 8, 3, 70], [0, 20, 6, 2, 8, 3, 70], [20, 6, 12, 2, 102, 8, 3, 70], [6, 11, 12, 2, 54, 8, 9], [0, 6, 11, 2, 8, 93, 3, 70], [0, 11, 23, 2, 8, 3, 70], [0, 6, 11, 2, 8, 88, 3, 70], [6, 11, 12, 2, 54, 8, 3, 7], [6, 11, 12, 2, 8, 9, 103], [20, 6, 11, 12, 2, 3, 7], [6, 49, 50, 2, 8, 3, 70], [20, 6, 11, 12, 2, 54, 8, 3, 70], [0, 20, 6, 12, 2, 8, 3, 70], [20, 6, 49, 12, 2, 8, 3, 70], [20, 6, 12, 2, 8, 85, 3, 70], [6, 49, 11, 2, 54, 8, 3, 70], [26, 15, 6, 11, 12, 3, 70], [49, 11, 23, 12, 2, 8, 3, 70], [6, 11, 12, 2, 3, 7, 19], [11, 23, 12, 2, 3, 7], [26, 0, 6, 11, 12, 2, 3, 70], [109, 6, 11, 12, 2, 8, 3, 70], [20, 6, 11, 12, 2, 8, 9], [6, 49, 11, 12, 2, 3, 7], [0, 6, 11, 2, 8, 9], [59, 6, 11, 12, 2, 8, 3, 70], [6, 11, 12, 2, 54, 3, 7], [0, 6, 11, 2, 8, 3, 7], [6, 11, 12, 2, 3, 7, 95], [0, 6, 11, 104, 2, 8, 3, 70], [0, 20, 6, 11, 2, 8, 3, 70], [6, 11, 12, 2, 8, 3, 7, 19], [6, 49, 11, 12, 2, 8, 9], [6, 11, 12, 2, 8, 85, 9], [0, 39, 11, 2, 8, 3, 70], [6, 49, 11, 12, 2, 8, 3, 7], [24, 6, 11, 12, 2, 8, 3, 7], [6, 94, 11, 12, 2, 8, 3, 70], [6, 11, 28, 12, 2, 8, 3, 7], [15, 20, 6, 12, 8, 3, 70], [6, 11, 12, 2, 73, 3, 7], [29, 6, 11, 12, 2, 8], [6, 11, 12, 2, 8, 3, 7, 95], [20, 6, 12, 77, 2, 8, 3, 70], [15, 6, 11, 12, 8, 93, 3, 70], [0, 6, 49, 11, 2, 8, 3, 70], [15, 11, 23, 12, 8, 3, 70], [0, 6, 11, 2, 8, 85, 3, 70]]
  | 1 => [[20, 12, 2, 35, 8, 3, 70], [0, 6, 11, 2, 3, 7], [0, 6, 11, 12, 2, 8, 93, 3, 70], [26, 20, 6, 12, 2, 3, 70], [0, 11, 23, 12, 2, 8, 3, 70], [6, 11, 12, 50, 2, 3, 7], [15, 6, 11, 12, 3, 7], [6, 11, 89, 12, 2, 8, 3, 70], [6, 11, 12, 2, 8, 73, 9], [6, 84, 11, 12, 2, 8, 3, 70], [6, 49, 11, 12, 2, 8, 85, 3, 70], [11, 12, 2, 35, 3, 7], [0, 6, 11, 12, 2, 3, 7], [6, 11, 12, 2, 8, 88, 3, 70], [6, 11, 12, 2, 85, 3, 7], [6, 78, 11, 12, 2, 8, 3, 70], [11, 21, 12, 2, 8, 3, 70], [11, 12, 2, 8, 9, 42], [24, 6, 11, 12, 2, 3, 7], [6, 11, 28, 12, 2, 3, 7], [26, 6, 11, 12, 2, 54, 3, 70], [6, 11, 12, 50, 2, 8, 9], [15, 6, 11, 12, 8, 9], [6, 11, 12, 2, 8, 92, 3, 70], [15, 6, 11, 12, 8, 3, 7], [11, 12, 2, 35, 8, 9], [0, 6, 11, 12, 2, 8, 9], [15, 20, 6, 11, 12, 8, 3, 70], [0, 6, 11, 12, 2, 8, 3, 7], [26, 6, 11, 12, 2, 9], [6, 11, 12, 2, 8, 9, 82], [15, 0, 6, 11, 8, 3, 70], [0, 20, 6, 11, 12, 2, 8, 3, 70], [6, 11, 12, 2, 79, 8, 9], [0, 11, 2, 35, 8, 3, 70], [20, 23, 12, 2, 8, 3, 70], [6, 11, 12, 2, 8, 9, 83], [26, 0, 6, 11, 2, 3, 70], [15, 6, 49, 11, 12, 8, 3, 70], [6, 11, 12, 2, 102, 8, 3, 70], [6, 30, 11, 12, 2, 3, 7], [20, 6, 12, 2, 3, 7], [49, 11, 105, 12, 2, 8, 3, 70], [6, 11, 12, 2, 8, 9, 87], [0, 6, 11, 2, 79, 8, 3, 70], [49, 11, 12, 2, 35, 8, 3, 70], [20, 6, 12, 2, 54, 8, 3, 70], [6, 11, 12, 2, 3, 7, 4]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[11, 23, 12, 2, 8, 3, 70], [6, 11, 12, 2, 54, 8, 3, 70], [6, 11, 12, 2, 8, 93, 3, 70], [6, 11, 12, 2, 8, 73, 3, 70], [11, 12, 2, 35, 8, 3, 70], [0, 6, 11, 12, 2, 8, 3, 70], [20, 6, 12, 2, 8, 3, 70], [6, 49, 11, 12, 2, 8, 3, 70], [0, 6, 11, 2, 8, 3, 70], [6, 11, 12, 2, 8, 85, 3, 70], [6, 11, 12, 2, 79, 8, 3, 70], [6, 11, 12, 2, 8, 3, 7], [15, 6, 11, 12, 8, 3, 70], [20, 6, 11, 12, 2, 8, 3, 70], [26, 6, 11, 12, 2, 3, 70], [6, 11, 12, 2, 3, 7], [6, 11, 12, 50, 2, 8, 3, 70], [6, 11, 12, 2, 8, 9]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[6, 11, 12, 2, 8, 3, 70]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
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
  | 5 => 14
  | 6 => 172
  | 7 => 392
  | 8 => 169
  | 9 => 28
  | 10 => 2
  | _ => 1
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 4, 5, 6, 7, 7, 9, 9, 9, 9, 9]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 7, 7, 7, 7, 7, 11, 13, 14, 14, 14, 14, 14, 16, 18, 19, 19, 20, 21, 21, 21, 21, 21, 22, 23, 25, 25, 26, 28, 29, 29, 30, 31, 32, 33, 33, 33, 33, 34, 35, 36, 38, 39, 40, 40]
  | 1 => [43, 44, 45, 46, 48, 48, 49, 50, 51, 52, 53, 53, 53, 56, 57, 57, 57, 58, 58, 58, 58, 59, 60, 61, 62, 62, 62, 62, 63, 63, 63, 64, 64, 65, 67, 68, 69, 69, 69, 69, 69, 69, 69, 70, 72, 72, 73, 74, 75, 75, 76, 76, 78, 79, 79, 79, 80, 80, 82, 84, 84, 84, 85, 85]
  | 2 => [86, 86, 86, 87, 90, 91, 91, 92, 92, 93, 93, 93, 94, 95, 95, 95, 95, 96, 97, 97, 98, 98, 98, 98, 98, 100, 101, 101, 101, 101, 103, 104, 104, 104, 104, 106, 108, 109, 110, 112, 112, 113, 114, 114]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 5, 6, 8, 8, 9, 9, 9, 10, 11, 13, 13, 13, 13, 15, 16, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 25, 25, 25, 25, 28, 28, 31, 31, 31, 31, 33, 33, 33, 33, 34, 35, 35, 36, 36, 38, 39, 39, 39, 40, 40]
  | 1 => [41, 42, 44, 44, 44, 45, 45, 45, 46, 47, 48, 48, 49, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 52, 52, 52, 55, 58, 58, 59, 60, 60, 61, 61, 61, 61, 63, 63, 64, 64, 65, 65, 65, 67, 67, 67, 67, 68, 69, 69, 70, 70, 71, 71, 72, 72, 72, 72, 72, 72, 72, 73, 73]
  | 2 => [74, 75, 76, 77, 77, 78, 78, 79, 79, 79, 79, 82, 84, 85, 85, 86, 88, 88, 89, 90, 91, 91, 92, 93, 95, 96, 98, 98, 99, 100, 100, 102, 103, 103, 104, 105, 107, 107, 107, 108, 109, 110, 111, 111, 113, 115, 117, 118, 118, 118, 118, 118, 118, 119, 122, 122, 122, 123, 123, 124, 124, 125, 125, 126]
  | 3 => [126, 127, 127, 128, 129, 129, 129, 129, 129, 130, 131, 132, 132, 133, 133, 133, 133, 134, 134, 135, 135, 135, 136, 137, 137, 137, 138, 139, 139, 140, 140, 140, 141, 142, 143, 143, 146, 146, 147, 148, 149, 149, 149, 149, 151, 152, 152, 155, 156, 157, 158, 160, 160, 160, 160, 162, 162, 162, 162, 162, 162, 162, 162, 162]
  | 4 => [163, 164, 166, 167, 167, 168, 168, 169, 171, 172, 174, 175, 176, 177, 177, 180, 181, 181, 181, 182, 184, 184, 185, 185, 185, 186, 188, 188, 189, 189, 190, 190, 191, 192, 193, 194, 194, 195, 195, 197, 197, 198, 198, 198, 199, 199, 199, 201, 201, 201, 202, 202, 203, 204, 205, 206, 206, 207, 208, 210, 210, 210, 210, 210]
  | 5 => [212, 213, 213, 213, 216, 218, 220, 221, 222, 224, 225, 225, 226, 228, 228, 228, 228, 228, 229, 230, 232, 232, 233, 235, 236, 236, 237, 237, 238, 238, 238, 238, 238, 238, 238, 238, 239, 240, 242, 242, 243, 244, 245, 245, 245, 247, 247, 250, 250, 250, 252, 252, 252, 252, 252, 252, 253, 254, 254, 254, 255, 255, 256, 256]
  | 6 => [256, 256, 256, 256, 256, 256, 258, 258]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 3, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 10, 10, 11, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 18, 19, 19, 20, 20, 21, 22, 22, 24, 26, 26, 26, 26, 28, 28, 29, 30, 31, 31, 31, 33, 33, 34, 34, 34, 35, 36, 36, 36, 39, 39, 40]
  | 1 => [40, 40, 40, 41, 41, 42, 42, 43, 45, 45, 45, 45, 46, 47, 47, 47, 47, 47, 48, 49, 50, 50, 50, 51, 52, 52, 52, 53, 55, 55, 56, 56, 58, 59, 60, 62, 64, 64, 65, 66, 66, 66, 66, 66, 68, 71, 71, 71, 71, 71, 72, 72, 75, 76, 77, 78, 80, 82, 83, 84, 84, 84, 84, 85]
  | 2 => [85, 88, 88, 88, 88, 88, 89, 89, 89, 90, 91, 92, 92, 92, 92, 94, 95, 96, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 101, 101, 101, 102, 102, 103, 103, 104, 105, 106, 107, 109, 109]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 3, 3, 3, 3, 5, 6, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 11, 11, 14, 14, 14, 14, 14, 14, 14, 17]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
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
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(1033700707825620225, 0), (2376393157776385, 0), (266514, 0), (528658, 0), (823578, 0), (2028638585601, 0), (1994343707841537, 0), (18, 0), (991589103584257, 0), (1085708, 0), (2275238088020993, 0), (1272978416653312, 0), (1085701, 0), (1430861910787, 0), (2028621529856, 0), (395247407872, 0), (1712065787253760, 0), (1483091499815937, 0), (1360040457, 0), (626016774, 0), (1929837282048, 0), (894472712, 0), (1225711211267, 0), (1273064063239168, 0), (1834261901792256, 0), (2252199356060672, 0), (1396728320, 0), (710114109817856, 0), (1484169742128129, 0), (1396965888, 0), (25, 0), (13, 0), (991520384357377, 0), (1364224, 0), (807184, 0), (1645531651, 0), (1102085, 0), (849773809964033, 0), (1483005600470017, 0), (110416384, 0), (2288432227554305, 0), (621023759, 0), (1364235, 0), (675938620160, 0), (266519, 0), (703968260199425, 0), (1396744704, 0), (1482811962594305, 0), (545030, 0), (1447412409088, 0), (1111757320, 0), (2028638868225, 0), (1447676650241, 0), (1447429186304, 0), (1414021633, 0), (1413505536, 0), (1448247300865, 0), (1225694434048, 0), (1413489152, 0), (262404, 0), (1095254530, 0), (1396969987, 0), (1448314168065, 0), (1628754432, 0)]
  | 1 => [(1396728323, 0), (1447677432577, 0), (829039121153, 0), (25880236801, 0), (1645269505, 0), (1447445979904, 0), (1225693893376, 0), (93377030, 0), (6, 0), (1128309254, 0), (24838, 0), (1431134536448, 0), (1128292870, 0), (1773831246592, 0), (1942941389568, 0), (2028621812480, 0), (1128292868, 0), (1413538305, 0), (110416387, 0), (73990, 0), (1102088, 0), (93360649, 0), (10, 0), (1085704, 0), (1397522947, 0), (1102086, 0), (57615, 0), (1065222, 0), (1449049215745, 0), (1052934, 0), (950833320705, 0), (863926227714, 0), (5, 0), (1397248512, 0), (1672371032832, 0), (1448213504769, 0), (1413505539, 0), (1380608, 0), (1112572418, 0), (1128276489, 0), (1085703, 0), (124664484609, 0), (8454, 0), (830540665600, 0), (1413747203, 0), (1431852290816, 0), (60239975169, 0), (1397232128, 0), (1655174386432, 0), (1430782214912, 0), (1128276486, 0), (524550, 0), (1447677149953, 0), (1960138052353, 0), (1396711936, 0), (1396744707, 0), (637800963, 0), (1448041779969, 0), (1959919108865, 0), (1413538307, 0), (1942941405952, 0), (1616187907, 0), (4, 0), (847737312000, 0)]
  | 2 => [(1447676633857, 0), (130477789953, 0), (2028638311169, 0), (1666519555, 0), (540943, 0), (1447446713089, 0), (1447445947137, 0), (0, 0), (1360040452, 0), (949825573633, 0), (1942974944000, 0), (1942722183936, 0), (1447676666625, 0), (1179419139, 0), (1158173190, 0), (1449032454913, 0), (1947034206977, 0), (23, 0), (1448213521153, 0), (1447445979905, 0), (1447429186305, 0), (637800962, 0), (1447429202689, 0), (1413538304, 0), (1960171606785, 0), (1449032192769, 0), (1397527040, 0), (2028638589697, 0), (1449048953601, 0), (1925778313984, 0), (8700367616, 0), (1448247575297, 0), (1430232539904, 0), (1672371049217, 0), (1102087, 0), (1645269506, 0), (1431835529984, 0), (1430865847040, 0), (8700351232, 0), (1447962362625, 0), (1449049248513, 0), (2028621533952, 0), (43060089600, 0), (262406, 0), (43060105985, 0), (1689567695617, 0), (33039, 0), (1431134298880, 0), (1128309252, 0), (1111499273, 0), (1448314684161, 0), (1448214020865, 0), (949825573634, 0), (1447676871424, 0), (1380611, 0), (25880220416, 0), (1397244419, 0), (17, 0), (1447412392704, 0), (1773848023808, 0), (1447958418177, 0), (1413521921, 0), (1397506563, 0), (1102084, 0)]
  | 3 => [(830574236417, 0), (1959918834433, 0), (1447412425472, 0), (130460996352, 0), (843596289, 0), (1611977216, 0), (1430249317120, 0), (43060105984, 0), (130498745088, 0), (93377028, 0), (20, 0), (1380609, 0), (1448499233537, 0), (25880236800, 0), (1396998659, 0), (2028067885825, 0), (1447508878081, 0), (41222, 0), (19, 0), (1397510656, 0), (24847, 0), (60239975168, 0), (1447958696705, 0), (2028067885826, 0), (1925778297600, 0), (262400, 0), (1128276484, 0), (1449019327233, 0), (110432771, 0), (93377033, 0), (279283307265, 0), (1364227, 0), (1947033932545, 0), (1447462724353, 0), (893927940, 0), (1449032471297, 0), (41231, 0), (1431835267840, 0), (1431852028672, 0), (1413521923, 0), (1360056836, 0), (1431852323584, 0), (1139811881729, 0), (16646, 0), (1413521920, 0), (1430866100992, 0), (3, 0), (1447446188801, 0), (1628213761, 0), (399542375168, 0), (1430497002240, 0), (1500588856066, 0), (1111753225, 0), (1448583119617, 0), (1430232523520, 0), (21, 0), (1431033873152, 0), (1396969984, 0), (1430333424384, 0), (1774091293440, 0), (15, 0), (863926227713, 0), (1111515657, 0), (1447957893889, 0)]
  | 4 => [(1925795074816, 0), (120369500928, 0), (1095778818, 0), (1431835546368, 0), (266511, 0), (1430597411584, 0), (73999, 0), (2028621796096, 0), (130477773568, 0), (1447462966017, 0), (1447429202688, 0), (674420282112, 0), (110432768, 0), (1085720, 0), (1447462740737, 0), (893927942, 0), (1175228930, 0), (1616171520, 0), (110432769, 0), (1645548033, 0), (1158173188, 0), (823562, 0), (2, 0), (1430333985536, 0), (1343263241, 0), (1085705, 0), (540934, 0), (1959919653633, 0), (1360040454, 0), (1959919358721, 0), (670288352002, 0), (568581231361, 0), (670288352001, 0), (675921842944, 0), (864933958403, 0), (280818422529, 0), (1447958450945, 0), (1414304257, 0), (266504, 0), (1628213762, 0), (11, 0), (272671233, 0), (272671234, 0), (1414271489, 0), (1644974594, 0), (1414550017, 0), (1414304256, 0), (1413505537, 0), (910705154, 0), (843321857, 0), (41217, 0), (1649725952, 0), (24836, 0), (266499, 0), (910189057, 0), (1649742337, 0), (1081602, 0), (16644, 0), (1666519552, 0), (1397248515, 0), (24835, 0), (273453569, 0), (42017281, 0), (1397494272, 0)]
  | 5 => [(540931, 0), (637800961, 0), (1414566401, 0), (1413747200, 0), (910426624, 0), (273170946, 0), (1628770817, 0), (1414271488, 0), (1414025728, 0), (272687618, 0), (24832, 0), (14, 0), (57601, 0), (1178640897, 0), (809542146, 0), (809525762, 0), (1666519553, 0), (1414582785, 0), (810041858, 0), (1645236737, 0), (1414287873, 0), (1, 0), (42000898, 0), (790785, 0), (545024, 0), (1179140610, 0), (57600, 0), (809525761, 0), (1632948736, 0), (8, 0), (266497, 0), (25207298, 0), (1628180992, 0), (1645236738, 0), (1414025729, 0), (12, 0), (1632965121, 0), (58794498, 0), (558105088, 0), (7, 0), (110154242, 0), (42209793, 0), (41219, 0), (1397527043, 0), (25240066, 0), (1649742336, 0), (272654850, 0), (273170945, 0), (558383618, 0), (8448, 0), (910189056, 0), (273453570, 0), (1628492290, 0), (272654849, 0), (42017282, 0), (42734081, 0), (41968129, 0), (272687617, 0), (1628475905, 0), (790786, 0), (41216, 0), (109875712, 0), (809542145, 0), (42000897, 0)]
  | 6 => [(540932, 0), (25207297, 0), (73988, 0), (25223681, 0), (823552, 0), (1644974593, 0), (24834, 0), (843321858, 0), (8430080, 0), (25240065, 0), (1413743104, 0), (641737216, 0), (1616187904, 0), (807171, 0), (558383617, 0), (25223680, 0), (109593089, 0), (58794497, 0), (1065220, 0), (554471938, 0), (1615348226, 0), (540929, 0), (910705153, 0), (810041857, 0), (545028, 0), (1085700, 0), (1414009344, 0), (1069318, 0), (554439169, 0), (8452, 0), (266498, 0), (109593090, 0), (25207296, 0), (1414287872, 0), (110154241, 0), (41220, 0), (1632965120, 0), (1095254529, 0), (295171, 0), (790799, 0), (42000896, 0), (25432578, 0), (104899073, 0), (807168, 0), (554717697, 0), (819459, 0), (1413747201, 0), (1069314, 0), (1615348225, 0), (8457, 0), (1102082, 0), (524548, 0), (58745345, 0), (1628492289, 0), (57603, 0), (22, 0), (823553, 0), (104899074, 0), (910189058, 0), (73986, 0), (1048838, 0), (25223682, 0), (1178640898, 0), (554439170, 0)]
  | 7 => [(1069316, 0), (1611420160, 0), (1085702, 0), (272892416, 0), (1179140609, 0), (16, 0), (1611158016, 0), (843596290, 0), (1048836, 0), (8413696, 0), (1065218, 0), (75522562, 0), (554717698, 0), (109314560, 0), (8446464, 0), (75555330, 0), (809763328, 0), (553914881, 0), (104882688, 0), (803075, 0), (42209794, 0), (1085698, 0), (373301760, 0), (58987009, 0), (1627918848, 0), (641991168, 0), (1628475906, 0), (58761729, 0), (1628213760, 0), (1611436544, 0), (1102089, 0), (1615348227, 0), (553914882, 0), (75538946, 0), (790784, 0), (25956866, 0), (554471937, 0), (1069313, 0), (24833, 0), (545026, 0), (540930, 0), (528644, 0), (1085697, 0), (545027, 0), (807170, 0), (9, 0), (545025, 0), (41218, 0), (73985, 0), (266496, 0), (1102081, 0), (807169, 0), (266500, 0), (823554, 0), (823555, 0), (528640, 0), (57602, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 4
  | 5 => 62
  | 6 => 627
  | 7 => 1246
  | 8 => 618
  | 9 => 28
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [5931716640768, 30268448571393, 33723677540354, 26108864036864, 37883262009347, 64015745024004]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [1282836529158, 2340838965284, 2980982685702, 3286889529386, 4074196041744, 4097847263277, 445452255244, 708376985607, 1343567298567, 1280659947539, 1628612395038, 3890875990048, 4483890675719, 1980396863490, 2510436827142, 3873088208926, 1099768528918, 1135068774423, 1151286050824, 1313206108170, 702302191623, 1173820407830, 1365884731420, 668534833164, 1761713061909, 2102470180897, 1670870794247, 2192778133538, 3044388110367, 3691394039841, 776591441931, 784352411666, 1475244916765, 4383748653090, 713758670865, 157985538055, 326624935942, 1803284906016, 2873360908328, 3268093018134, 563674349575, 2682469613575, 3014038913031, 1037337493525, 3540677230604, 211023888392, 834003992587, 961719435285, 1360475652097, 3472362176543, 2761416179724, 1035771314197, 1188019699737, 3740722462751, 4216529027100, 2277946359839, 3184572694569, 3198767333386, 4043696701484, 638542348304, 2871969644583, 706267840529, 1931867521031, 612735844366]
  | 1 => [2187723866146, 1158086262808, 1384785379341, 3056986030098, 72396046341, 2522760609820, 4206626209793, 1105157357575, 2579274006535, 4055419322370, 4094609195010, 403596574730, 1206881091610, 1807383986185, 2400816594950, 3292902588459, 3879076954125, 321978433543, 661604335629, 4028248162315, 427453251595, 3552418398225, 904419541011, 3325584408588, 4489214099490, 563075940365, 623293169676, 2196287979555, 2762871210006, 1982402986017, 4312050565167, 613545934863, 4231460814858, 1150028939271, 967108263943, 1658444382239, 2441224912903, 2646286860315, 1271431495681, 4242025545774, 4343683416071, 134832062470, 3425517305898, 4240265773096, 1885074096135, 1273696550939, 2211601776671, 2400712327205, 2550107930662, 284317843465, 968805711888, 2113228767244, 1556260913159, 2507659018263, 2946301952034, 3087564210214, 717876297736, 958424088596, 3006974459914]
  | _ => []
def S127_cpT_L6_g0 : Nat → List Nat
  | 0 => [169133801644, 420058497057, 28070182924, 93657956522, 95647957118, 89109757978, 5415043129, 119259201730, 432653533226, 440476565795, 242951848050, 303484895241, 206762409996, 176991830205, 123413266602, 133649268787, 200620376143, 102616727600, 176646455308, 195574431977, 13020758049, 123926806606, 182945120291, 45763657730, 91829502121, 295241515189, 336633266320, 33798160485, 210720522275, 300630016210, 432276111553, 150211068056, 197197103196, 420796039248, 264170962949, 289216659463, 431648604312, 101846155444, 63709184129, 376085938428, 154131234922, 197733580985, 72000077846, 397177323691, 405589065933, 416988921865, 282163871751, 30294868046, 38599458924, 62187110527, 324751917221, 362165239926, 246940303522, 73355100309, 101118378085, 17054367757, 36726440042, 45800685683, 184127258659, 234992894041, 424000028684, 148812398665, 183956471999, 230667649072]
  | 1 => [277258698785, 419664494647, 65554546731, 102564757685, 76531105948, 116582580329, 320879067143, 286377771050, 405257322667, 70691061847, 120513101952, 240101359623, 247853613160, 357287854308, 118491447488, 141141671993, 253740056615, 339604013087, 412094431261, 81777328200, 379678752844, 237615317059, 248090329206, 192527335576, 260271570983, 336347005007, 378953793653, 137398255741, 72381169710, 216831557644, 425103982727, 87993614397, 331301060841, 223554109644, 388439212193, 158773936304, 275610533967, 51122208886, 283174895690, 312140824583, 418339291191, 424397439263, 237349044391, 70160482446, 285242228749, 34769404007, 395441078390, 417084866826, 305644503302, 109145489492, 277276262407, 327278657659, 426881646719, 90705166449, 209110564937, 323730210992, 13875281990, 367361589491, 342250291301, 10344726535, 154297630939, 350765514931, 15026356259, 62012391483]
  | 2 => [435735167195, 235752063135, 437609627792, 10254483489, 264063484042, 358615679059, 402143772793, 454885388, 354523938928, 393635168298, 14013235271, 181317402711, 290248851594, 12527403072, 24696848415, 293818794122, 31158239239, 92090794026, 445232250915, 32844284002, 80113827929, 398538965068, 312750309383, 118517137601, 237082443842, 224608190708, 266217324715, 204209193197, 280886706263, 318591992053, 360601223255, 439299080318, 111898263583, 195022225495, 365955973234, 43255136271, 385266090058, 184782815239, 68630216716, 267225661625, 283414626335, 12805275679, 95539494963, 236842254357, 267093409914, 121141723296, 403746717977, 405453209721, 90493550760, 250926399741, 251326038105, 183223451681, 382886740010, 425846440027, 442669465689, 79481995297, 125110452236, 265265479764, 288276545558, 309718351946, 367567765643, 169268281499, 257053425671, 373091336342]
  | 3 => [2863136820, 275188219935, 394750328942, 401610703084, 40530542692, 267036721304, 282676232437, 26017464406, 36656578665, 422622855284, 20779958284, 157790568668, 253759651879, 13992853568, 34155593786, 39119683693, 192313557066, 195145498663, 298063495372, 113913561278, 130538930379, 335685746792, 341641724178, 417185923198, 251447935162, 389708054807, 141252821175, 172470108349, 220672294919, 113134338237, 140007571668, 248752767077, 311858430119, 130762997965, 161641726052, 233076752423, 257609564247, 316178235510, 425019179125, 281203245242, 43274862626, 73726492744, 113576312953, 414422401140, 393202434220, 276370096329, 400765812745, 99820699660, 261710741642, 339935822061, 174839562455, 386288779436, 159621251105, 289200996482, 307114934363, 211541754094, 283225227454, 75894423706, 180855439589, 341756936292, 253785800740, 109209387194, 203563008084, 236040880140]
  | 4 => [326706724935, 291710304298, 421250990279, 435894091937, 325902336153, 368531669064, 141608550614, 152317788186, 169716482128, 238078328950, 431872540707, 366646919262, 108426690647, 27103461463, 123127070917, 320327122956, 213699723276, 237887160341, 393101377781, 15089139776, 125860708383, 100637737139, 403495977049, 382115709206, 257967456511, 16749232159, 181472264279, 14683537481, 117035565063, 315645362209, 417157415172, 169388212449, 341612888170, 344259625038, 440198299691, 21857108040, 213066711167, 249443057825, 159547326506, 396339839144, 243777667227, 249193300106, 262610157711, 133108138026, 298510975010, 300585779207, 347571814412, 447824789587, 63144198272, 223310774420, 233212870690, 14001438753, 22862692431, 86868295846, 184621924431, 255724814474, 326027182169, 389235671086, 330474979389, 79218475153, 232109179107, 99128311986, 445382852831, 116623605926]
  | 5 => [276728840390, 279237689373, 316582068453, 257100415093, 104128053255, 348425289918, 167827668999, 305083383981, 353667907591, 397531611301, 93791977610, 312034394226, 86617686176, 141700169827, 32521519192, 423137706083, 405557739618, 421806866617, 361474490425, 402719768706, 248222187727, 25776881749, 33290059875, 244248543353, 246651289701, 330277715980, 73501966369, 78181892130, 155136426203, 424027291660, 123715911706, 410358972505, 185117311117, 317228843239, 136004894930, 70103859341, 69341610121, 97157120042, 236594921559, 441156304990, 142022738034, 372785086499, 33404747876, 188313436331, 376150622279, 106728784055, 137281798156, 426999873825, 174716354775, 387207790743, 321159168185, 391451443338, 78153056269, 202108371048, 149217083496, 167513030878, 176634724487, 34203631623, 244965703860, 421206753418, 17735745554, 336894951457, 32713146465, 81524293793]
  | 6 => [217258065932, 356963450963, 75774558361, 393665445914, 409775636567, 31613255776, 151984275674, 316637839431, 338054348889, 185601884199, 287783780361, 337120002322, 445175955465, 87806050442, 134792085613, 297820160148, 317923393621, 111383019707, 222344315040, 126279418057, 159312576734, 440750112990, 132279697479, 364343853068, 421141741853, 437788147795, 244538933274, 316940550362, 252099625120, 83228426283, 283977449714, 217520406751, 296865169457, 310611410977, 331609800821, 26104037409, 80917168211, 106283532295, 85478080543, 147707658450, 324975329550, 415982092414, 99964551327, 117989507189, 152742068231, 363923243015, 438086926343, 269839958243, 25163071527, 194413395977, 279683989576, 218731315252, 368698654755, 324183326727, 56207409273, 157375791256, 242455412919, 80105767072, 317490200609, 113052942343, 133959712976, 211817660655, 362410279189, 33025753121]
  | 7 => [60224635004, 45214531660, 69384077394, 172684083424, 241279041787, 258774073600, 29418258522, 93424255009, 225894203434, 272210722999, 417411432732, 126061904072, 191392120958, 297684369598, 305971593251, 28678488138, 164760780872, 302344175691, 313168887897, 389096276211, 108296798241, 123222753478, 57419563130, 221340565745, 237449904378, 304269492253, 413372579927, 221570859066, 254429757452, 287568560217, 242204803270, 297287286930, 56055037966, 223532679306, 270518714477, 294199754803, 332764414034, 164483629280, 25664290900, 445921165536, 11013193790, 382426415222, 188877176978, 261493751815, 292450730046, 41602711626, 302989049996, 210617630858, 387960668227, 49339301900, 70631751824, 263014580395, 163636445196, 172417417330, 236349489159, 336525590608, 94458282071, 196221010143, 366857158924, 97949122677, 236939509979, 297609855052, 441378734250, 173994868823]
  | _ => []
def S127_cpT_L6_g1 : Nat → List Nat
  | 0 => [188991865063, 192074154145, 41418358855, 124353904647, 197915574284, 430888911047, 434726633559, 196425089036, 397391954007, 430156284138, 20649934887, 248531255548, 445462216782, 38539624537, 65142915204, 61691199614, 236068143353, 221178626074, 334229864530, 203273994476, 193377796131, 316319137893, 445578608932, 251764801572, 307571392592, 344349343971, 77188563101, 32760659980, 409335300145, 134058737676, 285186130158, 118380232716, 55213948940, 127762366497, 394152378380, 435732742153, 264790212801, 357908021324, 365768802403, 29711204444, 47094038535, 407686742214, 44462178418, 195384115289, 235270963209, 114902302832, 116081230015, 204631703690, 261638979802, 437526331493, 192252018802, 305424695332, 131928948858, 235658477816, 183538221128, 294314377228, 326188728355, 27543601240, 197420974198, 367345336327, 60689940605, 78122385482, 249453412594, 800456752]
  | 1 => [7893876794, 278002401504, 368709140531, 341437317225, 145992319011, 248092885198, 170710925324, 200889925665, 378606911583, 133079433422, 236523356261, 282018316409, 310635331671, 419684745304, 145141137552, 148999897259, 151042916439, 186277429349, 382446010486, 426578673808, 24412225618, 33986445399, 382339580024, 7271874582, 329528246307, 228708646985, 393519366422, 416784777251, 40909406319, 72428814343, 143260451018, 144065495256, 269939179766, 71408484383, 196240474274, 420233216034, 95409537197, 156125954094, 31175475294, 125833642183, 54681075816, 331789893665, 133826150607, 424344355102, 320379617547, 428879904889, 31513378911, 383381209310, 330696360011, 12457934870, 345502449671, 269682999417, 118875750442, 11793661983, 75185848450, 371385106680, 18092326947, 65078362143, 370113642634, 343113400540, 193328382035, 247984095239, 97771651248, 287872647338]
  | 2 => [181372649641, 320870154508, 58470432891, 357147410437, 110196883487, 153491996705, 406854697130, 328296103984, 358028345552, 156685631617, 166341640199, 313369559047, 97334263895, 242471338042, 333571621136, 62338105357, 93275029656, 351114690768, 353527070786, 71895941265, 407351918668, 184511561804, 157564797029, 267101274147, 97269252270, 360114552844, 437123547214, 9956425788, 134457589847, 158293295165, 239908225031, 361078980641, 134425083946, 167084752965, 262055329880, 431054913569, 175147319431, 220812214305, 339010650119, 147041878104, 169507553436, 388552261856, 354686730312, 128396427322, 212578336807, 222258594034, 70414565519, 347839135820, 196766597153, 225681735714, 68828921882, 174611693794, 92569665548, 163480993868, 169918922925, 385828519975, 41327132784, 130577596620, 275747176506, 362279469332, 163424895059, 164378181855, 225074348184, 66599780388]
  | 3 => [204481495263, 378751287339, 43011932273, 306501713932, 317099278505, 346304806983, 362121265303, 22178889759, 36319395852, 161387905036, 64184385656, 98184724657, 246936502388, 154463240369, 159758745661, 345340444745, 137220980947, 228015931399, 223761793267, 28747890777, 215645683719, 250493009927, 304071966973, 328804401361, 121715097730, 262197674168, 285773463812, 332483854384, 49501372423, 138520363097, 307407618156, 35391078504, 195376644132, 47233433648, 52595261453, 272883449889, 361741090994, 431656796165, 142288421055, 178391154845, 235415142646, 242772279379, 410636124443, 412947906591, 13241286689, 231195017345, 430454603877, 355966582786, 245246722055, 265572188236, 68715741322, 341728624849, 208146464925, 296199389312, 199807664200, 225615479029, 333473644656, 366876688604, 157186064568, 365004783771, 231302365360, 269204783182, 1447821361, 253101080663]
  | 4 => [51628015735, 447945441334, 188515942451, 238893924370, 255150325793, 96611860492, 314288242806, 426973331463, 183469998248, 244016939164, 421004836968, 434589073574, 73545154595, 387555917913, 340772061196, 424099250334, 48436740158, 287998935168, 358403342394, 159845253252, 162243870732, 221517905955, 285977280704, 293307482162, 398058455095, 144923951247, 165944754207, 184241356923, 371019874376, 34734211174, 76291768475, 122272350295, 426361487503, 218727579748, 72619655244, 301773815918, 421799198756, 105655173302, 135695106168, 177567170752, 284680913109, 146986565674, 51475906595, 270690091192, 386573402314, 28194308177, 160224378944, 271817179148, 331416076559, 196484333626, 282303660039, 315154104585, 238616607, 51949076598, 54441541752, 153849430134, 4097310753, 50605129845, 382893686834, 247943331852, 2205876274, 13578666053, 111176777800, 371141771510]
  | 5 => [207683591, 79755018387, 9909108767, 60097167381, 252454830264, 284555411498, 271998517424, 75190566919, 227036233927, 346624295092, 443055407188, 72596652089, 72841363603, 87693983779, 400897081590, 18745983053, 295515848716, 121709461700, 138089136178, 404931412046, 103221362742, 120515526851, 256791544007, 17168138314, 22841917466, 32623886391, 260982636575, 292037918740, 342470819941, 316947759225, 319684214793, 338416500748, 373479637004, 415619350619, 442601635869, 228903223542, 323256844375, 229500780608, 253771841790, 270866972908, 4072407052, 273670406238, 312506908876, 109127925945, 178215715044, 380857549031, 208490332250, 360604500169, 108832227512, 349257531667, 25444810835, 78600732831, 230881230921, 425841393700, 195951460453, 263025328179, 221918986354, 230971605239, 9739239483, 233478815783, 281944326403, 318734139544, 257979383976, 273339318322]
  | 6 => [290791096403, 397098483721, 37472567403, 146401329239, 247336337592, 347508506696, 367318663175, 446766055643, 276827996295, 342419505313, 66812379227, 248780816482, 426991223011, 10795810877, 119043981470, 134377373905, 269541769452, 84334805157, 229751455816, 276655767732, 268287344709, 82454773923, 367534342382, 142037942370, 157034938421, 72676868108, 321906737194, 192104759474, 445721018440, 69523931275, 392665825287, 227731505164, 440406311001, 13980336135, 119697178728, 164123902069, 48276570186, 100435230792, 393987555501, 143149433047, 443586052148, 14138146888, 214570827898, 324154556449, 87003627687, 281062146169, 361802629246, 429832208417, 279547609179, 374314696935, 12734300225, 64774078595, 66754576505, 70825607246, 106593452044, 183448764640, 315777351801, 400065036454, 82736119828, 91622539299, 249741443145, 4022009911, 30615863389, 97474379951]
  | 7 => [387830841426, 346397671500, 297299673273, 322205712419, 352071450679, 441315885145, 64346194050, 417670955267, 389594677449, 205560872972, 211859734768, 4533846072, 216277909586, 261659951216, 308477362188, 285971382328, 306072518792, 333768360209, 439932158000, 46918074483, 13309706252, 18698076236, 160295092418, 353657553015, 82414469282, 127840616483, 338087772208, 128470548682, 268123570355, 116467957844, 119031529520, 160920830161, 436428603682, 153098584128, 153110118559, 290293415967, 150815375512, 261726994519, 159713460403, 254362976326, 388705681413, 408310775929, 290372124703, 184709021760, 233326837767, 340025344108, 88502042636, 416928891041, 168751005849, 284118286406, 442030751823, 102650413105, 23672586321, 68600856713, 199491059743, 350038392969, 124845031479, 127302697100, 381294280783, 46197112919, 132405723185, 381569728554, 164283547829, 218462748692]
  | _ => []
def S127_cpT_L6_g2 : Nat → List Nat
  | 0 => [61390323719, 244404912238, 410692878569, 94552653995, 266614145202, 338550784114, 377506103372, 22724149326, 89198952553, 343367680089, 103717470239, 111668625596, 385883504853, 304923410458, 314358038792, 394580918393, 416559005856, 94089576583, 98699640886, 114520883233, 119226499114, 176863445219, 274631098573, 274673762421, 292122460167, 435822985252, 236218679514, 394391650316, 187491811367, 237722337406, 200962277610, 289129496583, 195379790056, 154286948387, 201272983787, 295298662571, 393553117350, 415708020943, 23604232272, 418421735509, 39273496611, 86259531783, 401805869063, 334938964074, 3528851509, 243620380824, 164106272912, 4671340583, 168864710812, 224512704730, 439480287333, 246569107536, 342539239460, 13555466308, 29608378459, 107513905250, 288064012549, 428004737106, 424292646921, 432862724168, 66951577735, 133171970143, 290466562055, 200979841036]
  | 1 => [39939014713, 334550728711, 201223241779, 48958668812, 341264695414, 2446590003, 109391904807, 173951418473, 414801854638, 385427177534, 281744179458, 74513252502, 13546618947, 36600872995, 145358127191, 3543728182, 294984155203, 48140845172, 277152989392, 15744172104, 243260391577, 234064117892, 115834093603, 292111253610, 315882209546, 375426646100, 424209612812, 131429433550, 40701788270, 212926464083, 369251778574, 267404443684, 89090097178, 142607581191, 168789999811, 308685701239, 312531943459, 360784920694, 400311648312, 72965357716, 429948076063, 43624300648, 15359475745, 94624350380, 101484724279, 144640049369, 265208856794, 149598568481, 220246573214, 57976553522, 66051702918, 162860826762, 218194706439, 41235251276, 340296138871, 418808201300, 186216873996, 395897536792, 291183853575, 355975692512, 413400039431, 111838101596, 250001883294, 63203442783]
  | 2 => [267641028760, 43360059401, 322967830574, 393431351353, 408354095386, 181611921638, 366770978823, 436012974113, 225442791510, 275471663338, 371458637836, 272995844194, 287992840245, 256663945381, 357406146803, 82518933668, 264077312058, 408540282952, 75701616792, 122687651932, 173255295018, 322324922637, 13013745730, 185765003303, 425153528096, 173510295754, 294451281986, 318129766552, 331613995097, 78008025246, 201700671700, 349838835754, 375301472268, 64725844055, 159155159261, 227565830287, 426680975432, 224091570212, 141903462487, 33061077004, 374862577690, 69809995788, 225416773639, 391805796432, 411079672029, 101776293921, 198213566542, 341444919425, 13022396423, 51017023524, 156864086025, 218097516637, 361215426808, 11531911231, 244867924014, 307268419847, 420758356019, 68251549832, 72432484498, 242628493399, 304516628675, 415357272213, 127587713142, 254455120025]
  | 3 => [262752108602, 108075679928, 181637349388, 128705101865, 242461835282, 371678052364, 430460174486, 17499553867, 65518829701, 261497684162, 298740351063, 356217192481, 380099821648, 389047910512, 140812746965, 150245277882, 188819439742, 75116839063, 271112601635, 280904990972, 384210632711, 95878250617, 134322716810, 278606381313, 302139375787, 348402483409, 317338550502, 187125923847, 157515382875, 344589008997, 315934310504, 69933793420, 192953057367, 218245562532, 230100369555, 315222655065]
  | _ => []
def S127_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L6_g0 (c % 8)
  | 1 => S127_cpT_L6_g1 (c % 8)
  | 2 => S127_cpT_L6_g2 (c % 8)
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [1667629362, 172666061129, 58351419695, 125007036874, 52401078368, 212711243848, 82030428456, 84615233972, 205093208123, 37638438941, 151844553081, 3740336200, 78586249405, 85682618455, 143553462461, 164122918951, 176061874602, 150478324064, 11846025228, 47624290625, 54686056779, 13363576896, 58002309153, 70030655589, 78216692146, 116134904083, 132593287353, 184100192345, 7073103905, 21283471653, 197084578174, 197561614390, 91312488697, 151589748998, 180304019759, 9564520455, 40179138647, 978190637, 54019490015, 198377209868, 57768149291, 208299360263, 85440135466, 28286779438, 53873410183, 73728327883, 112959094871, 116791705936, 117536063521, 41565880332, 121319522362, 148143538299, 111220163011, 120378621991, 114524618972, 4405592151, 17736007709, 188869312616, 211584024588, 22110470507, 31700680790, 112379166807, 125604659207, 100373168421]
  | 1 => [198764855660, 211724861452, 170250010961, 111380856919, 175207678137, 196480991651, 139315314948, 52473364591, 73417687222, 133764612278, 16256008540, 52325908605, 69604868197, 141962641579, 56251711547, 204219613580, 47541715248, 25422921846, 69452431399, 75294441553, 213979496460, 71693828447, 141512147028, 147421331897, 180445184087, 15838937432, 52146012349, 217097240767, 11901534483, 46098088174, 188045590802, 190113775943, 23747362849, 65260421423, 74310484243, 121635668431, 152259854559, 173433684014, 192045645921, 56530108737, 60958965847, 175916057055, 198135382079, 101910249683, 220925067453, 17105420640, 156351725674, 47159771388, 169407807858, 118791536987, 129189216721, 206467432502, 135041318958, 147082772773, 7381975321, 131702325678, 167765016583, 67775430905, 117333426483, 154546405698, 157966139863, 159529631833, 66402517183, 174098612413]
  | 2 => [35800285564, 46511423740, 148212744467, 106494165316, 27947892959, 97578647741, 99988144191, 111697395745, 122285719873, 14328332627, 23602332015, 122719830342, 183615225928, 214243541031, 43152310457, 68865229094, 39720452278, 172657476021, 116416839706, 171743379822, 61595779135, 94757257228, 150794403958, 172679365052, 181243674773, 212083147055, 58926301196, 75893375302, 180012908616, 200769339775, 27231191308, 45623804106, 56813945084, 191396905122, 160216121617, 195099820350, 170572906719, 65490649114, 69187731730, 189742055436, 5318836308, 26510491977, 63110316223, 175544402071, 124275196241, 39347421412, 135116095809, 149420965962, 192554074199, 181622604145, 90645922126, 175629861055, 187357528417, 122550747208, 24978325811, 143113388186, 146692636983, 204865339674, 80653320415, 212201767164, 72488648776, 109289931025, 149324366178, 178466455610]
  | 3 => [87807557665, 222953472163, 3373138172, 6392971310, 57304875109, 61507239984, 113894228171, 114563809737, 19285606703, 34096283687, 941687082, 13092389202, 94857134283, 128638124194, 157096083528, 138611327406, 156745793810, 8015642938, 164477599826, 197839290464, 59822899283, 92187197594, 138630136224, 201333014677, 38123798646, 46928494679, 184649515416, 204645794094, 168873033761, 215927423276, 202979606997, 206042235356, 94138597547, 36094280065, 41571582163, 129163657529, 122476298627, 165537972522, 187410808904, 158883053655, 166328402123, 215673340039, 42426499135, 150921806102, 6525157679, 80156426422, 132571136231, 116806779273, 33325449378, 129481048076, 78093549842, 93768581207, 139128406088, 142889845204, 28552593754, 58513555816, 161843118166, 143281094961, 184765317155, 12352880975, 96510214255, 101956976933, 209210442083, 111263285640]
  | 4 => [5785387325, 22987014259, 96564085043, 124460728353, 195725951102, 7544242499, 109614662074, 152094048611, 193053196369, 3062890719, 121968984118, 147386663135, 25777602624, 66751693225, 200818295089, 170182181319, 91687288913, 97808744697, 140810715457, 185547292705, 51466207333, 171482612153, 172366954678, 57631113612, 60337095048, 191498485945, 204596052324, 141730709753, 45637894451, 56185651255, 99084337239, 34526068772, 93984260417, 131655401663, 150094938238, 31918391322, 55861117002, 35819684221, 119781720153, 102375751806, 5337383180, 71012450311, 88959614988, 98608939347, 108383502662, 54278094948, 56513593390, 146726912296, 17468751898, 143016788220, 5259460663, 92636512686, 149347041558, 182665347429, 73906782297, 196212949023, 50421825944, 132322885716, 84678410252, 108836421691, 62319558745, 113393008647, 150454665223, 194757067080]
  | 5 => [82882199854, 93182427339, 23670620234, 199241040043, 203019059391, 20422131894, 109445185833, 130915238124, 188795257021, 15312355386, 100649926894, 195827204473, 7987724451, 62194188599, 20277952786, 27374518369, 133837750733, 199940243789, 83841188022, 97471889471, 225170620723, 7069237567, 44165300378, 71007141975, 29046341855, 143485567272, 5681250620, 31956009262, 128877985846, 34405286148, 210240798821, 961675564, 95439421814, 108641845349, 142813167703, 67761996178, 168528511002, 187299397986, 26357334103, 31152341244, 57005441159, 118160490585, 50367168584, 99583459650, 144334127574, 184146788663, 220019884506, 86538977503, 70764659013, 109253689351, 116798128351, 149314601222, 139512840256, 162598682847, 197581734077, 17547657557, 63400640882, 78897217625, 197458592040, 108725731742, 199923728502, 58889863443, 62439424252, 215546724647]
  | 6 => [115122700330, 21021393254, 91695611976, 63431639231, 12332826928, 21420507321, 31152144757, 32608878681, 41231647031, 64229539941, 187389902966, 195225059482, 48118759699, 162374156562, 204226428991, 55458005260, 140663062751, 36008362207, 127629000812, 148997537910, 111251423673, 119422845053, 14763819348, 46494908503, 61384294816, 201112879561, 212333690963, 110492319879, 5499388218, 16316170429, 76754059579, 144364863524, 577241160, 81499521347, 106439573756, 115547701522, 163739730143, 224278282577, 139793989758, 167965426065, 90235469942, 100016717913, 173941325863, 180021297270, 87704403980, 120078532662, 43158471054, 164835098833, 208563535884, 6970343740, 178629509255, 81252450391, 184392876133, 213266137189, 95405867197, 218174193782, 119288693039, 207753707551, 54678978606, 82903171126, 159696093636, 171105255793, 959447339, 207437824307]
  | 7 => [217985581111, 23674159407, 79032156469, 141757579466, 30445797599, 138843586986, 114915737687, 101741363229, 130745237924, 188906537040, 193718321178, 150717596106, 151416996011, 10871636298, 153000542280, 4620353690, 6690832702, 75049664599, 218313523246, 504103186, 109218955684, 17845977119, 104296808637, 113890820474, 187078344730, 167059390519, 35241328758, 133905449157, 75578081343, 90223739103, 122105233441, 50815172637, 155415412985, 170716955039, 142792130586, 177422139835, 142115471549, 23156490564, 82581979220, 95513084101, 174038450248, 108297322551, 141845463315, 46994030885, 75970445650, 84237615314, 183643996546, 9539027135, 37568184708, 38111674758, 93083598944, 26307788982, 40662073431, 99438887115, 112942711237, 193247182922, 60945727851, 17112826159, 56566939830, 44586893509, 59963473932, 70636208556, 166091424220, 210454052900]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [213774893210, 116576288840, 139692539962, 195244720508, 580976935, 100279845310, 159565808089, 9128181963, 31464423513, 94883873116, 110613496026, 121165512982, 168812020049, 179028099161, 41966567772, 137558491458, 149165441235, 17098867039, 159065375192, 144956784727, 165605605495, 108931842486, 125934109009, 73451438092, 108785303670, 146474336479, 88766349370, 175318499566, 49457922081, 192639599022, 114126356936, 124756361439, 199144243246, 147471073344, 15456075815, 63822430511, 103508541622, 72523055453, 76750979436, 120555896913, 211460751682, 30004281402, 29534388462, 173342065084, 49768038705, 124173943233, 133776670956, 175377678671, 27473215524, 114378539260, 200099758089, 181716844948, 217257935116, 3070427148, 45959348320, 49709449520, 67353051383, 109310181717, 26102988949, 47508357246, 54603743441, 200769536059, 21021261908, 113437507766]
  | 1 => [170436526553, 89168150730, 37378720104, 53658452191, 125698703423, 179682214196, 119427301596, 214897328246, 16211378222, 111872049573, 126415208768, 152320672182, 9318957279, 27013153131, 74563256724, 146122342678, 164579311664, 84712292667, 41510175114, 166694617151, 81968365968, 92769353817, 224319045905, 113713086763, 41185640619, 87312564288, 136427798831, 152686297279, 158082334956, 30307713036, 93265068091, 111462580638, 128302252095, 139286282336, 49394417676, 209430642879, 2793275421, 21639594282, 29992550582, 61874045029, 208177070531, 57494995285, 96989675709, 119444472126, 205826490769, 818086185, 26368999463, 113807261785, 173392855313, 201340420287, 141873840202, 183964401855, 193439531342, 60035694937, 74793812103, 211998277719, 5929500807, 30577131556, 98199208008, 154680623239, 11531256141, 7535264066, 44404572422, 182189490212]
  | 2 => [73669017954, 22064660842, 101389173149, 194613477800, 212615102493, 56345100377, 75932762147, 182456353042, 84969062693, 105674506451, 177204232228, 51755024443, 108248170503, 137173336494, 137707913302, 11568873505, 123686224209, 208793960545, 146999345248, 18775932976, 156535554397, 174871937142, 7106396295, 119620960718, 153853034525, 144318857305, 202718314687, 206194802777, 149243494785, 179062440381, 199575863370, 67971383719, 84725596244, 105374417127, 224479740323, 143687287208, 7457997121, 13220249636, 86243147958, 171154866526, 176719659197, 45454524724, 32968933697, 60020752757, 158871322917, 161183498266, 209320476875, 15155790092, 18696634671, 41151431049, 64525172918, 93682794837, 110646722657, 182906257462, 53016264800, 188563652641, 205405552908, 7073300598, 159829459353, 43822743678, 95245566114, 193264353607, 70250791231, 137628287099]
  | 3 => [203766497628, 208074375509, 216328176071, 45489389575, 63580799345, 115146490191, 43632427348, 72254357601, 136924496166, 160563790015, 119673127001, 141563068807, 112113156345, 158684676550, 222332977595, 22407217178, 34083504429, 120025776330, 161053147610, 165758763157, 215648370727, 117397848145, 77176897661, 211257851937, 96626409863, 119451025488, 154666139706, 23838261332, 152840307036, 9734652178, 77248594004, 179843629382, 1640693814, 58920665428, 95183765812, 99922608200, 36080976256, 139635917103, 140003639645, 188566995193, 224788087189, 6074925152, 82904154208, 119551230362, 173559775271, 188656582698, 98721595761, 24163058032, 27081375844, 197124292950, 22624207197, 144402153724, 51449954676, 89031442870, 61242802327, 89456378206, 135167410215, 29054926934, 49185554776, 108835832046, 80730390582, 119886643296, 123477229599, 174279032928]
  | 4 => [10711400602, 127385534684, 159408848983, 53815345449, 99687989544, 122633584679, 192367165793, 188651930008, 189667999779, 195482419581, 34971386219, 61426041250, 54496592063, 209612832857, 17158046049, 113756406214, 10316611735, 155841986606, 28586147989, 84241219623, 223424151753, 193846378527, 222594400553, 83396985169, 108268224735, 154711163242, 41527607383, 45988512018, 130982936662, 213492564191, 21329543527, 189390848036, 24752422999, 32281853985, 35741433991, 53085077601, 71656144986, 223673974885, 41157984474, 172402868253, 172744769637, 211096174679, 5804589145, 25479151655, 28727771208, 43656610101, 150613066126, 54756901087, 92047540654, 219691155638, 40426078418, 115264978983, 99865395318, 127439994934, 193958445292, 195423895775, 32033931557, 170077257812, 3818061896, 118831251901, 38078316551, 164248551600, 197372346645, 49693524055]
  | 5 => [54532374802, 73733112031, 212996849960, 154345668734, 2554462515, 23928111426, 115077414986, 68224155735, 100952309815, 218145030554, 72304558458, 15868887385, 133675876651, 14914486279, 143902507231, 156390588719, 128332464229, 30110253383, 10019602759, 37113757974, 168906326151, 17922589008, 178283675947, 47796781089, 89142198463, 189741007123, 66942206263, 213100462198, 992804984, 73829318931, 144301359477, 76418122044, 93067608076, 100432281708, 186957234388, 220755722288, 61718921439, 150930129080, 198553960479, 84433633287, 123788853339, 197934514497, 173053641182, 27002863891, 42026729661, 127913034068, 64603029923, 85396488255, 93631807842, 206747467993, 19603194005, 154786398476, 29658251467, 124051587079, 130520383577, 66441445800, 175410774365, 62372249811, 156307685774, 210939347016, 224580337676, 15069413435, 19787939847, 177311384032]
  | 6 => [111952986335, 216909545634, 114508890303, 6491799624, 21674852439, 96703938783, 97130643582, 142581694763, 144589652429, 687079615, 8080916516, 141622903236, 165006737467, 165296406831, 108130467937, 15829827630, 26105086134, 56156356831, 68723278161, 115166216575, 121461866939, 127421776112, 140626296919, 15996223623, 45903773797, 138826088659, 188921676091, 78420574616, 83526811660, 103180861527, 31638880630, 44028985383, 95610798316, 99344252940, 192182157641, 48037036214, 223042732183, 206895054874, 28674228231, 138779164679, 138095952169, 159616008389, 82360926282, 15928787290, 31816351833, 64832667734, 78312964451, 123638317423, 154150764706, 209553654237, 44800737577, 134832849197, 214309208218, 82314199094, 100449059190, 162795815307, 102537625954, 137360638033, 21196570979, 172064637164, 56307679538, 127188140058, 143304229061, 34013184007]
  | 7 => [172116541591, 224944717911, 197626232867, 204843516225, 111350579212, 108689817797, 13501923510, 58777338149, 27141865765, 36585472012, 138512564236, 203795464250, 214885007457, 129055326390, 38472057133, 105669067004, 113354473623, 116177043893, 65403683039, 223668731976, 7389184320, 203470930026, 170296803361, 105231942080, 115643973976, 165138399319, 209810096299, 63547441353, 88179605918, 213268365523, 36873175427, 92328821156, 178456428867, 22173974864, 22556246098, 120594432348, 128031653900, 165078564982, 6711017556, 11821056334, 70020039049, 73325936822, 109641203751, 152869273658, 171417731101, 122450346287, 65471971747, 36440899591, 151520018756, 219497955602, 71248838695, 77443563952, 30779047995, 757989463, 4067885162, 110008664267, 171280433258, 186582958355, 141897433429, 65696235943, 81431822372, 104862122169, 129974731117, 22156018028]
  | _ => []
def S127_cpT_L7_g2 : Nat → List Nat
  | 0 => [50592219271, 146266456145, 189774561715, 4371841200, 181119287751, 9782820961, 159488082004, 182144336227, 106354180487, 153095373249, 124716712139, 146370723946, 164349149220, 36632854914, 7731740701, 85280817248, 219750924384, 4387504188, 105956638972, 46478983250, 188919906625, 51721797814, 54142828864, 80001761469, 170269540383, 219795488917, 193207664666, 16074211414, 36472750262, 203826659354, 197590057015, 13808631882, 55570137500, 86236659809, 38322044957, 32615235960, 171832901910, 58083246379, 80395108436, 222185259244, 43890901314, 80797958447, 197265522762, 223590613392, 158868701505, 183140417591, 192405176383, 23295623204, 39113064484, 95687803006, 113930666439, 158403330055, 89610911756, 113560125452, 153904021693, 39165559175, 139505172899, 225027096639, 75104976908, 146663866423, 105679421466, 157638459688, 80345694262, 168291729885]
  | 1 => [121975407056, 175726592415, 106698309969, 11289624908, 65513980326, 138896736391, 203306959019, 67287056410, 99060285884, 52079558695, 122013155364, 218783547527, 155862434192, 220823748620, 139180769643, 18039177570, 153153503565, 201740190017, 208994107784, 51119390756, 135505117536, 163925983535, 15505817942, 207918924143, 119396499887, 1708720431, 26852130828, 66232188959, 93106471253, 140165316938, 180600570193, 75671797793, 186818232674, 191267930525, 125533618294, 192028999764, 87201349706, 48522133695, 179418890478, 104409858137, 131317891392, 216088576278, 105289482686, 153037177249, 37279432737, 131246260653, 137084338396, 8707571950, 25893601292, 52796719426, 69380997210, 151225696557, 104847376442, 185364119994, 14892335185, 174191542623, 179581550743, 4342415421, 75610980655, 198385402105, 7121403991, 44218253642, 5333057848, 29836115975]
  | 2 => [27386380406, 64992248107, 157927800904, 87706960175, 124220211622, 15179186399, 214916202818, 222366269776, 29985931351, 96151470154, 158481449329, 183684628788, 136357281889, 179215663445, 154300645769, 158298538414, 105966141801, 4802019361, 79543206323, 128715522465, 46122992007, 103244038367, 61768007761, 131525443962, 133788139922, 178908102859, 6134497471, 48117776410, 216683839495, 78962622732, 216943231324, 38689308746, 193328251190, 157781524662, 109519568908, 132976476215, 157720576189, 24948179298, 172309217579, 85826666803, 135591362880, 181138096135, 190456594551, 27351253046, 180432142610, 223796855052, 125959733632, 78474969408, 47434301747, 85014937663, 183720607825, 35822567431, 199270334503, 220350644460, 222656856151, 112909353412, 158068506636, 23269015639, 46622572607, 59515339078, 74814324890, 189473882216, 53762130240, 77415055746]
  | 3 => [212188594188, 75059626414, 17858429034, 56788648331, 68044062846, 135609516284, 216162369759, 116169572555, 21180973082, 177859330120, 7055867959, 11744051229, 86591340767, 114585698678, 202181443941, 46957199531, 148344143911, 128581239245, 204964888857, 217153143007, 37174247510, 100706287727, 152276042058, 28756672638, 65045332313, 7214858312, 130232221708, 206545748243, 96384778273, 2370502859, 176543432977, 41815638207, 216486838666, 54800023870, 148961886638, 19017433387, 195135078407, 41732145455, 201235300816, 51820429514, 57992413217, 91701313604, 181144650192, 10806165591, 76791808252, 80910614837, 82079580285, 207290661, 68677009489, 149429813260, 26720141375, 49780097135, 57771819282, 60570337398, 112163553344, 132860018760, 134588792839, 89165595063, 35826106750, 57744490789, 84675264901, 145011573044, 151318822943, 43587010959]
  | 4 => [119381229864, 14895219029, 10563682633, 186307706934, 9644146806, 180056227966, 28265021747, 103163166746, 140787974231, 213926805882, 104133755194, 133989990741, 47696445512, 137077326146, 215084630097, 76126093640, 111899705377, 169613066463, 28035973471, 36292657516, 69943099479, 73453273396, 30585192658, 175159968073, 207313699227, 62824317206, 99186180404, 43633148240, 80720822326, 147974652075, 206353072140, 43012849846, 157061283876, 215451566355, 118758375884, 169249407342, 21467693417, 27032486077, 166062784986, 91431108885, 118778167308, 96046416278, 148644495571, 150170828989, 195394339165, 148427899253, 123839512896, 204808978521, 5494669625, 35106652539, 21124022284, 38930022596, 89861390537, 4111204575, 73370304941, 220515139807, 11265311039, 130225406183, 196512055777, 168742092836, 216833196091, 40791244812, 166601949217, 132024369343]
  | 5 => [222353424714, 149928935780, 222811717910, 53810036925, 167934427287, 169674473788, 200326578399, 16609771870, 181255733616, 203583127564, 209917706266, 219330117814, 54009921718, 105674834172, 42657907084, 66344255910, 181883044076, 42631561407, 129113915427, 65085309349, 142703788223, 105009119554, 138714611795, 24870125686, 110676672842, 154606305376, 22702194769, 65326284854, 110006698085, 122841202814, 26397638745, 49112350997, 100322246695, 118625730968, 185514459197, 189151182877, 54199124159, 93667852730, 128533266827, 41540386862, 158544363772, 57360122269, 156695920961, 193064337821, 205202456662, 217544393138, 17221287996, 197189960132, 70001033252, 39510868351, 155535802809, 160637256118, 76795937137, 222881382856, 71877787951, 191852904534, 139228545078, 14248247338, 120223367569, 91003944989, 148527775786, 28127789372, 178567840220, 207407153224]
  | 6 => [339148858, 4815519770, 51932364900, 72628830297, 118219014603, 137854844959, 142222491945, 170017030262, 101386879274, 222099013849, 52611579933, 162052243679, 81982324842, 118864544205, 152898699290, 169014788293, 53600518553, 131624665206, 135084572993, 222767022421, 23465361646, 200399585573, 156512551063, 199103610915, 203405525313, 224194593200, 84487897381, 22878814244, 30420959358, 92216754188, 93484024060, 164223123468, 180094304557, 119825039551, 39687356808, 42931978295, 80556785748, 81269358618, 167768752439, 158705385479, 209212538887, 179963166807, 222370267254, 181409153430, 193070694484, 51668516965, 99688906838, 134447431728, 196007362593, 90037813373, 13222084688, 31512068250, 37661442341, 114142150668, 50699239496, 118607708592, 84294566128, 96055066721, 135351762983, 48427434354, 186076430527, 186858930484, 197352685953, 33957282128]
  | 7 => [130953117971, 171444076662, 77104808369, 172744966202, 115965428030, 217936560215, 134607471058, 67037757789, 131998548004, 159494242430, 160283951286, 31229149532, 107965907098, 139766071327, 74954768415, 217198297160, 23093838190, 40484798732, 112682008694, 159611486457, 47804448807, 195208610114, 185036833108, 189137420300, 202467836022, 43912462432, 99169665298, 52965736726, 163811622938, 17650286627, 143351939108, 186139673033, 4919263542, 89560842478, 193849786380, 33442299933, 60777300007, 119020519723, 198367314289, 2976317558, 141735231791, 197093228853, 24013832288, 108685295865, 166563676349, 180814151777, 66787213738, 193551794545, 25843794040, 62610014399, 149437743191, 166293667847, 221651337223, 125283270764, 150692561059, 26178224458, 35100164464, 121092309410, 178259362066, 135213482441, 175781118136, 223205589004, 65606385861, 147479330912]
  | _ => []
def S127_cpT_L7_g3 : Nat → List Nat
  | 0 => [49923227897, 222976082007, 10854662418, 133340594347, 149365916069, 139709055225, 208284811487, 49569398910, 186078330952, 196966285668, 203304272225, 131389980698, 166856818911, 45214859351, 115772031396, 188197568663, 78976450914, 95971836106, 29100802419, 67755442188, 79991275607, 203340316718, 5258674250, 41155690794, 137862119699, 147485556748, 166740164726, 207199273044, 37846515743, 92667510839, 174708490707, 5312807190, 190424088660, 4809883957, 6150946912, 16888430890, 176406725054, 224968966418, 34568733049, 190806491182, 225088962643, 60558213510, 128347799670, 182932013143, 64845840804, 189636542767, 205791625271, 220168585586, 8183284036, 47099478023, 21038170167, 88270635311, 152414126126, 3374776417, 101382357025, 187316109408, 212045463919, 71799931064, 95595856173, 124218900849, 204529467808, 136285258076, 197241536805, 110345322687]
  | 1 => [20562968933, 53910962212, 215365189716, 16504651809, 104408809484, 217689555031, 84726775820, 168911044999, 183437885486, 49043997077, 46413906324, 148036256058, 131231842422, 18858508321, 31043617080, 53096939638, 30582571067, 10884087895, 40889745631, 81624039543, 197381128251, 13030719825, 63554257195, 88487690269, 213468446821, 62540873829, 86268969263, 105286467884, 172873154709, 179248693612, 179652460822, 8279949503, 128906231844, 58777796667, 191780880607, 143065547020, 46909686109, 57880740196, 128784400662, 204618662091, 136150647007, 127498584122, 192410550645, 95512297635, 96627326988, 169061908487, 131209494654, 30866342196, 47407235154, 68473061625, 109200736705, 135230128140, 156019982609, 185274859669, 183431135421, 126236426632, 202284728588, 108320587999, 111537226035, 26199720127, 29616242814, 91887304979, 23510188386, 109870579923]
  | 2 => [162946875861, 162744893524, 179540853162, 67695280380, 110725496895, 153612124256, 164052992203, 39134560310, 195242229789, 45740130605, 204416876942, 183779065868, 48979574871, 73549676633, 85225898310, 151358537996, 71158792247, 75846975560, 106625630390, 3330998336, 20529414225, 21936537937, 58944389331, 135163543989, 190583210338, 164809212015, 165576441952, 29325525215, 46891532314, 84351779205, 117036154911, 143109128428, 165770035604, 37454610461, 59799306303, 223786959039, 54058025046, 92596470028, 15843721279, 25102516593, 175886107031, 179843170578, 182321363, 50937266248, 114030084272, 203731108244, 89968148691, 122095337505, 15837299031, 21431910760, 28081062091, 68116611130, 20515455318, 197836800087, 121878478997, 196169760780, 12544901146, 113883021423, 112201891886, 92182937836, 100659953899, 41151168613, 79192391829, 140722372957]
  | 3 => [199394066706, 89421643835, 97855340846, 157439164598, 29235544386, 83482378514, 165100126295, 67239018577, 102817661024, 195359277175, 142277673411, 86711402821, 202257137700, 157458366548, 173859799388, 148975321470, 133441912915, 225605255370, 36655923474, 133191106647, 144446718360, 198819577924, 212018266166, 18428461355, 211471826956, 225014055190, 41143173423, 66593882141, 5604049211, 57797181734, 63361974359, 74118660287, 145030119436, 91208876284, 50091917503, 191796674783, 131549692086, 106431381558, 113560649774, 212747419720, 222055825631, 8770289790, 34985869319, 127026790677, 211076382807, 22602776583, 166429655124, 26740982056, 95673516129, 36396138532, 75168284718, 214896869494, 75368235327, 51652198623, 152488837337, 74998939684, 95373427001, 105260711975, 125432824011, 107675900, 57281151073, 76681904189, 224340803685, 167971914006]
  | 4 => [153351225621, 117066235968, 66868346919, 70682280283, 26813202614, 79520596157, 24442044735, 77021446576, 192980189271, 208653058103, 74273587556, 98530361787, 217204326693, 6354960481, 135282557051, 27555069983, 50169774171, 169431073062, 129480130634, 18732155091, 63047991329, 202577936721, 104805761443, 155213037642, 32694141117, 50544181656, 104578023834, 219035468259, 11777409087, 144336289879, 22601924831, 25357058410, 91087765530, 220616524130, 37378719841, 191828066673, 206272200750, 145247371487, 61115007315, 154234781708, 778764584, 186663698847, 103692304831, 106217144657, 135938572324, 40889811135, 51154977142, 53651833242, 55322607688, 94422237566, 109048627207, 130784624935, 216036016191, 63437341049, 116714504221, 176074064324, 129198391422, 136347189255, 208691462170, 22113222737, 44568019345, 104868937812, 221599236159, 34949759325]
  | 5 => [195727589494, 135128088807, 155569225931, 117139243311, 186299121760, 187762802911, 212737196058, 25725173864, 35503145332, 80601677911, 117784314010, 1227555119, 66997387473, 89141608797, 223597036004, 8016494666, 130360016954, 148878590149, 162837168191, 196236017938, 89673564380, 44883247506, 116226589118, 163945644255, 8741847114, 51187089514, 63910248639, 202951098469, 50019238295, 110486225093, 151240638500, 193479311671, 156028633424, 3130785876, 33598865531, 118010151108, 224326189104, 12794724470, 84798930980, 194201125186, 218945290554, 170014081132, 190417141821, 191890391315, 196976574742, 53076754504, 47993389152, 152516231257, 197752717692, 203317510263, 55655399763, 104551219233, 203014078551, 2225340548, 185622659402, 186689061287, 204876218722, 175579529552, 181064565212, 13941997864, 14937096428, 42925687181, 59667841360, 154665680954]
  | 6 => [15137046855, 16129196379, 35603284159, 38974062746, 151473881279, 24133501226, 63193415766, 141899137491, 218563674511, 223714410745, 61632414026, 103750172873, 168019099962, 155840086134, 189067821247, 185204801662, 56939708764, 66948563128, 114259197983, 109627376066, 155466137954, 56835047524, 146574868683, 223048434002, 19062718816, 174038516184, 202409836937, 222720229821, 12841386320, 10624827667, 124880224530, 146541510966, 189522182170, 43360845859, 91133313464, 172788220153, 23514317074, 110933835965, 180093714506, 197640716295, 220478767200, 34012725578, 91735261625, 183435919707, 7812743330, 192274235581, 206524711009, 16190865467, 44574572720, 80589357152, 173014712639, 21057634556, 175148302423, 191196824014, 40353726613, 44981682250, 84105101396, 89714524435, 98677490106, 6683951400, 30856577079, 146041012460, 91316945093, 125024469056]
  | 7 => [76025168202, 186241974591, 12728598854, 74578461102, 94003593252, 185409667545, 6695223519, 12513116295, 22570402157, 143239283157, 128293273958, 201110126914, 68828725334, 222794219743, 122431799626, 140270633422, 225036009568, 217634570636, 3656384661, 56483316106, 75982438745, 128250020261, 181387001919, 218970784081, 26934509938, 215194075457, 192450723958, 59264008430, 119610933486, 167379402990, 136424128787, 37143511136, 183034249572, 44914573380, 216517050414, 163374694640, 84019380579, 208349692386, 169887400188, 217122537944, 103714455734, 190373822554, 113981194543, 141611696421, 212256424213, 29085335649, 41195340014, 487325990, 146532532452, 201419850031, 70673105148, 30746476664, 188417835286, 37888524677, 161995817308, 130185953388, 150424649815, 176291971324, 210848776343, 187525103734, 196732191029, 202296983671, 42215211041, 180683800760]
  | _ => []
def S127_cpT_L7_g4 : Nat → List Nat
  | 0 => [45816349075, 143086321895, 175315812410, 26095321239, 7978287295, 134299845015, 28308865247, 190791155719, 193707639135, 44569067553, 80003858748, 101080301927, 13582270538, 82513428561, 162308030613, 163483222339, 217943769251, 87248470103, 159914262563, 94667997223, 124973613247, 187120681347, 214857679156, 216819826752, 176999891418, 184461754800, 172421480784, 173399081049, 11223761227, 75356111279, 56275632167, 58304102815, 49259676054, 85670232151, 198375374909, 124766322937, 168817262698, 210917720364, 28354347193, 92647784537, 112557031747, 161861206239, 78077821011, 115001524589, 152425332854, 155135312194, 79522562173, 120106254689, 152873140654, 206462910500, 154734559319, 88135893127, 116652442058, 146293522760, 173973504211, 39685455911, 68239491284, 112783524167, 218739638620, 1395654960, 5349441575, 32347062647, 49680482500, 103142195556]
  | 1 => [33739571438, 51910279257, 107775787197, 162855256338, 173657817542, 173990871352, 90649854039, 195214442685, 64075333997, 64793280612, 139479417140, 148520698149, 190541791290, 180756807734, 215461462284, 175408021782, 37190041612, 64845119542, 97227112574, 102791905588, 7959216248, 43117772982, 86103556397, 123047313619, 91622801715, 222288871728, 160831897818, 207212052716, 222011326495, 6040453255, 101557534792, 131728933035, 165172478407, 176501817547, 187332100526, 223031787738, 28158394428, 114804654251, 9570550086, 199723778137, 90407371143, 18018664502, 97009205574, 188532916263, 4278190139, 62656610577, 80926867540, 44474433936, 132219535418, 14009827510, 76412289053, 91298332947, 90706214938, 47594405921, 76647825480, 124628697175, 99078176894, 150140551207, 73436627345, 156285862124, 210566971821, 33215676428, 170487185463, 1440547115]
  | 2 => [52313849882, 24155259183, 48820256857, 146608095423, 147980157046, 52309917778, 79746761111, 101431116087, 210455560573, 225104625938, 7484473553, 61331931290, 174697021649, 39780024346, 25572606309, 129195180100, 142065795303, 173923369294, 61186376093, 199570358620, 212237025469, 1387659290, 75342807339, 98057519407, 120982012215, 5070324023, 7291535598, 158790975551, 180374339680, 40012087422, 62096932897, 18223923555, 122169131397, 190885265505, 79010398362, 158213275783, 216370905177, 162515517631, 180927988081, 32411418650, 141590397188, 8385658919, 55029858715, 85221376249, 156588638308, 166944243964, 23704567841, 37507825904, 69146509515, 77809582229, 221305110751, 1503920164, 223564464277, 57658704286, 156633989541, 36031824255, 38704709752, 12413173878, 21217869911, 102545883429, 125690577119, 143787229436, 111749562753, 138144186476]
  | 3 => [139271209006, 164874289248, 201473589471, 77418791030, 188642033848, 101630017718, 28084207770, 92194144314, 121384075361, 134743326779, 35298738530, 188765503854, 16715874367, 77362757855, 113742315937, 130971271207, 9458024773, 13356367944, 12670927039, 121617776851, 52382925074, 133540282774, 139731534136, 70069584202, 214243672501, 59107967130, 74355572907, 167826161958, 173390954583, 214756950047, 76423889092, 95630328143, 166976618930, 212304527707, 217092981032, 18643747172, 70457884769, 133943984431, 167439565068, 79248228432, 84611629140, 168647983162, 210537021735, 218643694000, 1658782001, 75025416403, 42560716880, 209981407535, 62816125345, 70853460275, 27456700428, 167342571601, 187422802276, 200771830128, 27661435201, 98595045383, 41326346329, 74305569186, 5125308497, 88758550561, 152456593482, 176401219822, 19337248985, 23751164214]
  | 4 => [32461095219, 114896404906, 128950206510, 177598758966, 15862792288, 197655527606, 213710209175, 72039268439, 102330925143, 129964048607, 8353415377, 152678760460, 16416637017, 144319840564, 41815441803, 26441548136, 177608130902, 172556353869, 6207766554, 77627719929, 82672877894, 158358700391, 30802968622, 214381560116, 111895380191, 35836264535, 134610092096, 224905855424, 1100742958, 181887238216, 161898037628, 4125687815, 111954886805, 86166012210, 140606177554, 181279785163, 135857963199, 142849802543, 186262094288, 955187418, 178476155293, 40614756683, 67471802571, 89919979532, 174589149381, 149419130887, 163084632253, 224526795229, 140185239675, 216042897437, 23050911828, 223131861146, 27767800142, 211350323493, 60268150866, 117823963447, 161073922230, 71851311419, 186016661543, 28812640534, 205262618935, 222687133974, 16517758988, 65459388598]
  | 5 => [79040020716, 141242400950, 207294890414, 218768605242, 101102518356, 130261778465, 144257384676, 17187602490, 99315089853, 156306768258, 215989289347, 646709335, 74656841863, 61152887112, 201290088784, 223896862753, 11532501004, 42419617881, 18707513546, 34810626426, 61313843391, 121788432624, 17131569334, 136088519069, 57247989802, 60828352735, 133964693841, 181550645366, 61386588577, 116065960022, 40523071560, 102346522833, 108808176035, 35480469715, 63237783564, 136888058079, 225487486983, 113159766100, 168125268413, 172285427915, 22435987553, 10994188470, 10226696520, 36335386899, 206715551825, 38620102663, 127970640213, 188257534154, 1439105159, 133648810207, 193995735263, 49224876306, 104075690043, 126107648238, 136644395197, 138795221004, 204287246690, 136663531794, 100003741999, 162908209627, 27592622399, 114952437983, 5598871775, 28527362149]
  | 6 => [90419102036, 134227689569, 128257425415, 139892555993, 162043461981, 68428300715, 76616040583, 86673326169, 479002636, 69732860086, 138029105375, 177530470436, 201046753635, 216200708526, 14717354258, 65964343508, 74306093247, 118813753742, 38439158086, 68078010380, 3048735028, 46389330055, 124803940411, 158586175906, 78705000878, 88376803765, 173495746657, 212563198007, 35913728151, 203126276490, 113488363556, 163340943697, 219760754760, 199672136002, 16479617373, 22216573000, 51664191670, 55541825944, 87729963403, 121656049753, 202285252799, 22424649843, 31948013917, 172153896967, 1121714265, 28968353838, 31452561750, 39709245797, 40512782708, 178216566839, 87669014567, 154071203958, 202548969765, 35439902993, 207990620247, 29294002548, 76030738461, 97159217211]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | 2 => S127_cpT_L7_g2 (c % 8)
  | 3 => S127_cpT_L7_g3 (c % 8)
  | 4 => S127_cpT_L7_g4 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [136267366526, 205677003248, 389580980320, 194127987176, 226281718245, 398502330758, 299397742982, 304712450265, 331428134971, 386968519005, 37627888102, 209025892658, 293644337484, 418865807798, 250816692540, 170324263410, 268404981832, 203503108168, 244930904199, 419892298074, 46841135307, 162331099635, 371812467187, 21373845835, 82548949088, 223247597664, 327275119061, 379695464875, 30741103061, 129780810071, 251843182961, 117251375163, 404219167210, 432016589169, 140382962146, 219387396597, 378929873393, 235982684193, 270143062332, 300326584710, 132549902462, 203873648857, 315557740735, 402639356142, 205479084526, 278326149563, 80631431499, 217922142538, 269996261502, 308356055454, 442093797810, 28770304332, 339223249031, 443758674310, 108987351420, 137303228914, 168164458826, 365462356040, 419246506080, 40101740577, 82884231654, 161356316910, 228010819927, 275688587596]
  | 1 => [74043687038, 158043996548, 328041628062, 379390066994, 296073036092, 451336470947, 117917090180, 408057872733, 150297575804, 236247908714, 198195675237, 297099526513, 440047829479, 451539304544, 87789863300, 149139030503, 312950325628, 422009307637, 72507588704, 266614538312, 42065986037, 115851002199, 101197218009, 126611095983, 347573715426, 390289359338, 219132068328, 345582928262, 73437347966, 187523334638, 309863055757, 272892253, 55367565700, 154835026289, 363171217908, 388286316874, 109596311860, 147956105711, 368847749153, 289752809821, 428024856702, 213329641877, 338528633162, 205062406493, 317076930763, 373297971614, 393371451595, 123549909025, 243948192171, 396613779647, 181046018547, 309709963360, 409205145696, 450930278898, 213752152478, 224785072625, 392754626798, 167641678319, 201786786295, 351052300414, 449793491441, 122400997764, 430830846340, 320347767007]
  | 2 => [358196838743, 426211934613, 435282313596, 57386008920, 161659879927, 197141791224, 406612083050, 306964660574, 329233007023, 205495796152, 67463152101, 95111610503, 361770647678, 401931305394, 131532653047, 182437019839, 379539358055, 418684600558, 286215176535, 13005685105, 74676961720, 423066271926, 136875540606, 157975511534, 232543945194, 348724789594, 243801522302, 44050874469, 167149830240, 180675674481, 329505243477, 419711091032, 200091369841, 234062282969, 269059293285, 67773858280, 133116920308, 386460614894, 6254166506, 258585985429, 279960486196, 318320280047, 443547582958, 99110355447, 188887859286, 347117060593, 432054665706, 108976538087, 188232630660, 212898021871, 299978326413, 317147972079, 428732318123, 248805196125, 379441643723, 53352202735, 96521683387, 229875122555, 338005852655, 163936665930, 190652350772, 201416311282, 62589632638, 146836029536]
  | 3 => [104540406263, 112719495653, 199522910698, 427682037832, 88604016775, 177968120157, 93505847787, 220263678379, 268259426647, 325908300173, 356815995285, 162598420810, 219193016824, 82471813469, 180136772011, 445674095084, 166382862437, 351327617227, 378923122823, 443907309694, 225932018033, 385622737022, 423982530994, 122107527581, 160467321222, 326934790626, 150009545131, 238756233630, 106929783022, 348202009019, 51885769053, 162564276573, 63097864522, 352515064011, 430203404526, 244656177557, 425110208608, 383262196207, 349758947634, 172794577242, 221696229579, 273900241388, 223716377071, 231975420407, 92667969622, 131027763687, 175572582496, 334300840266, 361016525108, 117587247531, 4745462129, 312192598510, 245159100915, 354604351829, 7499743541, 238711603543, 267282088285, 348332294493, 94703648903, 212384612856, 411590852957, 77501562913, 3089367243, 10043458027]
  | 4 => [218612170824, 167363871133, 205723664774, 10358292914, 121000165477, 257517093233, 146839765300, 262829965398, 393458352571, 143506342208, 386804416955, 429365526614, 78356283887, 233912533435, 299247927397, 134310723916, 188675195083, 225409237382, 329659187590, 344496996698, 416834322504, 199586611688, 8453620042, 100963516488, 209415962657, 261316411488, 65863418246, 233462038858, 176447881585, 203163566493, 307221430344, 278210150750, 339100238322, 415020351893, 174954840568, 348543582552, 169289056289, 437353578930, 34731131118, 174241939694, 50001805681, 291003760989, 62658904150, 379744354738, 448680296950, 250196132181, 139161829409, 418091499869, 74259955929, 115687751815, 346151256407, 100650910104, 437646262621, 250452312491, 361583018333, 212897694194, 154719224242, 154722042094, 18649776474, 46145470958, 263635993066, 302773436785, 11139809762, 243658195290]
  | 5 => [376440160606, 358680297960, 446627971324, 53889728917, 75609080177, 7033585902, 29415506334, 54101082604, 86789587431, 106739531809, 270665580934, 374915531142, 3306750298, 74630496473, 130785608010, 31429689724, 248720458223, 306572755040, 385409679598, 48649994589, 111119761798, 221704225137, 248419910045, 362270163430, 180652015854, 397064602005, 34503590105, 93286498634, 173404061768, 194706080076, 211763855739, 8060076420, 236219203972, 255767282146, 289975435672, 328335229429, 300831539696, 447842418814, 117810200882, 385441530094, 107915247712, 264280342878, 382843027955, 399495594482, 4376363225, 89628344824, 348020802037, 148428030190, 203149869191, 423487144428, 434326339801, 34243150237, 53208023542, 294417858994, 343529160982, 387974824268, 140981764442, 335158247662, 24846401774, 193562869856, 258916614587, 408715592060, 325086216430, 40135688524]
  | 6 => [172613370200, 186783891515, 368194683349, 50950832224, 90867499398, 256640483827, 92486762845, 120865423729, 198462013932, 216040210738, 368588685692, 438767190503, 87977492683, 106540827118, 244925202930, 437832581343, 121648906589, 187799044445, 136229683701, 407526506982, 55775854972, 172345065957, 367516778901, 50776375534, 1463091687, 282272727389, 197199134846, 235558928815, 239604596769, 263650672970, 50611290471, 72577974741, 105105064268, 260565369220, 292665229438, 288174375218, 325049647190, 51802866167, 279961993719, 299809571310, 393277145589, 434644517214, 103880393010, 255244501423, 309894578674, 320550339057, 429184319726, 233731326453, 291151675488, 318517805544, 350582997371, 443238384115, 344315789656, 371031474584, 126881562967, 306039161212, 67898638716, 280423432689, 441822216264, 401319920106, 436015858156, 18188992881, 338160648684, 79837069794]
  | 7 => [136123842950, 167525679483, 189792387168, 272688152964, 250296205809, 436994703486, 135392133617, 287541035477, 346103349589, 441964036565, 303047115072, 386404385074, 16939811310, 43323294198, 298370531824, 32047497312, 105797714289, 156854714776, 378304463262, 415520719180, 679018839, 18822070398, 104819130585, 139816140901, 130321416678, 275117375978, 288667992563, 42360307935, 216938906069, 362868113906, 118002811285, 18468569432, 217873908209, 243476988248, 416688767326, 299489165739, 300500844975, 404750795183, 447695356234, 53467546040, 69253267958, 304308158967, 319632637985, 336408019040, 367568748893, 69562007653, 121622233590, 140955025839, 200955854881, 274244567346, 146181849291, 251539489250, 278255173758, 188509192571, 11900486118, 353637368307, 396600541680, 70279758251, 298438885803, 402181980515, 173222854894, 69913346542, 187276919127, 228551426534]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [340569031144, 447661211997, 438904226172, 98935767389, 314201931862, 316430942711, 452087906636, 37139710053, 82199183739, 151054057841, 249679970439, 64078413950, 356637540821, 175577760230, 217904513519, 284440723952, 140800557400, 258735407605, 390472204491, 116391608806, 150700687842, 387140944222, 406610903539, 32706527575, 228375986517, 256288817458, 307144884714, 128226099403, 250018726237, 252650586610, 437361770981, 350738973169, 32475578591, 46329430519, 204214108587, 414626808188, 278581018720, 431936700724, 303873982590, 58407977464, 80446554184, 273807770086, 363922653678, 264269660363, 322785051051, 389266014693, 109001572683, 115215630679, 246414770302, 354884911230, 224642138599, 261376049287, 97675903319, 179416465504, 263197491634, 293550555466, 165487837217, 372114260458, 400711221597, 390496256033, 446449451246, 58405552351, 368232759478, 322671280437]
  | 1 => [255686738325, 48024256994, 214795551221, 388268687855, 444935897326, 165959106991, 170004775013, 454804898288, 59432042529, 161647952358, 287591170081, 334907834795, 83478118706, 335399813554, 448304841053, 380079964256, 104218886474, 286755783142, 296330854888, 226740994354, 435739296090, 98678276299, 273665622360, 406713335904, 137626976606, 215689265644, 261029888504, 426652991794, 64091980106, 153494684139, 298189324728, 150649438551, 392320582122, 15413805405, 129484194197, 425087795690, 21996306528, 71305724392, 248968446048, 33964753226, 284499378673, 338537415035, 361683222600, 85876081074, 415882543434, 177742021103, 287819825185, 17533305070, 398464844219, 93674275312, 321833402440, 360193196446, 230415729030, 114415042906, 235718574215, 296297169099, 306940281324, 396419334584, 152805703897, 436849148400, 74288136538, 162271330666, 172864635367, 244707951093]
  | 2 => [1542455626, 34208612575, 281993543958, 115230965861, 302028030301, 425336307808, 268800033254, 311937335329, 316082094485, 332012126694, 344037195902, 405390819832, 436564721902, 44160909658, 180889321954, 397105168690, 44516376908, 444447916445, 205413024229, 444658745687, 13005226119, 211004359144, 249305891314, 284259516856, 306061771121, 73906716807, 118487056882, 258731671932, 348106195439, 11738612058, 25368920556, 129618870764, 143609954795, 161511702933, 275672072582, 204802949517, 376290672726, 282598703453, 199040630880, 199793246703, 420684890145, 445296935397, 3123249641, 104476180758, 375404036590, 303643034085, 317225566695, 407301325296, 36010197118, 445208592587, 177151869145, 414240080075, 50978816379, 209251729504, 239252210150, 314056376806, 332635505002, 240844669333, 325417173461, 331693556061, 169539928555, 234230776046, 275310903646, 226481078677]
  | 3 => [134407520586, 117539340787, 271393095776, 929431983, 358302351803, 315955020190, 147591201074, 170566418929, 199231406421, 398725546481, 428393759089, 190253236614, 191483216357, 351318114673, 235110334716, 427415175385, 189274652889, 454623691192, 293048680947, 81187504319, 127691850223, 149108359518, 90929889694, 135351894112, 210462048746, 162229846515, 200370356710, 253600727419, 438297755886, 174782546236, 370157421039, 50837258741, 77323436420, 204436406686, 230056591486, 279454613909, 284508553702, 43845812693, 72564277374, 115167986104, 148095762901, 157787357680, 217991348325, 79752986973, 382994940398, 431278784715, 448618955140, 21600141438, 398283637237, 407431545326, 415770148990, 114910953778, 383603966296, 93493068216, 422105252326, 183619551304, 335706259806, 114233835864, 235509580166, 155555070447, 193717272814, 423071711729, 265239724235, 436667941304]
  | 4 => [455171571808, 25162481790, 33737802213, 71712702497, 74106929496, 206903312622, 361847390693, 58541015381, 224346046702, 230628524446, 181830615136, 212304462214, 229456871550, 298056024559, 43979702616, 268510560479, 397961658747, 245626700262, 349637640264, 220038889788, 298203545896, 354562933179, 37087215959, 311525573098, 181135868254, 250276020462, 435194495473, 21810905457, 280275911142, 227702407264, 19612500464, 180706738666, 242337513573, 34994586086, 305507336623, 360559411701, 53247017266, 11557405016, 191964315774, 392353677700, 716767717, 12029919562, 228875894880, 424352743773, 285275128114, 21457535458, 161252245853, 153280577608, 175306309938, 246105243998, 407120118200, 252159656174, 343891640805, 364911329694, 251639955797, 321397129647, 325919244783, 179783991784, 210541805846, 25687949628, 70228574703, 219201011798, 257560805766, 4935123040]
  | 5 => [68905271382, 424865235384, 363035951424, 10752426110, 99398910449, 159072583986, 100894114287, 358121144821, 368575054130, 240512336075, 381153378786, 389315821898, 261253103649, 295471284720, 443343110382, 260013097464, 269372031320, 20735918386, 128996016547, 167355810296, 150058303837, 127422169574, 349188915530, 25673531464, 221126197281, 224462110958, 299078779230, 299490410699, 336115401147, 390471811350, 333785530494, 372145324466, 45915504766, 342650454254, 187041382904, 36376084810, 168066285958, 182394093898, 319061688650, 190998970401, 382405902824, 436096467447, 314343817701, 331616420189, 28511109619, 144422469976, 169268740592, 345670484274, 391830897074, 85705294130, 111090270651, 300677857483, 2462581224, 239469593007, 1219625446, 157606150584, 11633951100, 35627598132, 220542009685, 169859023051, 240592749039, 40830763508, 79190557159, 155256226289]
  | 6 => [268841779698, 216423465348, 286639391050, 48498868554, 158576672801, 265344844207, 136296857949, 187923038646, 42972676594, 87382163582, 192590250330, 25664356385, 98876129767, 451215032572, 172678513126, 425703834087, 191100092722, 380172370421, 24541135217, 353151222080, 355866640880, 218011009150, 59201683805, 138678829362, 232297726456, 249874153869, 336547676664, 10616111307, 187817525734, 213322629510, 184679268658, 268204900590, 183336370556, 200265171182, 206740259146, 210052055459, 377528320489, 415888114156, 59850424416, 165892391317, 437087240626, 51646169570, 245829075016, 328873541870, 82739790214, 277541421490, 46475968998, 256069468466, 379081195840, 388125884804, 414841569406, 64829850085, 384953811222, 31951094150, 35073556885, 435573686764, 389875237102, 205991772468, 451159851509, 454573359531, 381086269926, 46988001770, 380107686105, 401827037553]
  | 7 => [199408157086, 428221595830, 25016926706, 33247134182, 218863042890, 114393022877, 382660116789, 144132473319, 248382423527, 260166255095, 361700131185, 378214547734, 177507598839, 145728536702, 153355551050, 180039647328, 200664809598, 419504456010, 69797478769, 86715466227, 249036275838, 287396069807, 291441737761, 95171117553, 121886802420, 82497569148, 38765658390, 48887300465, 331572904305, 432688136498, 80987160672, 233073869286, 266265625072, 62278664580, 309043003698, 329288777966, 221856071776, 287287083396, 369158652236, 98216509926, 355043442994, 127996133766, 295290077624, 12243435758, 279540662652, 77207437702, 229059199322, 121566855294, 159926649211, 286681792861, 402030068126, 160736084373, 299150606705, 321284211180, 396005212286, 426342613478, 434365006293, 30375412204, 61010084209, 217032949998, 335934194165, 431868674551, 22086746526, 447083381105]
  | _ => []
def S127_cpT_L8_g2 : Nat → List Nat
  | 0 => [78503477734, 179612221819, 411812233710, 159649366429, 39008207343, 406956474737, 454050578901, 70659211390, 319239160304, 157428220254, 169087533496, 41334472800, 68759716339, 110909063669, 222260167018, 94197448927, 97755988472, 280993399278, 151190045158, 323719725386, 94143644017, 376829247857, 126243504224, 184610652548, 244407599593, 302545502642, 418336866486, 26789413210, 165106680140, 278643147179, 443725643809, 143472853478, 36140286155, 198516539741, 372151091326, 372775387445, 13627949549, 105192358378, 252792995873, 106021454327, 59328365043, 202513777125, 331029873143, 192409043288, 54376399330, 307016106314, 337867702760, 185516556638, 344406950257, 106266427761, 355685433784, 444266840246, 241630118383, 243157893551, 385554841686, 224354697351, 398705361205, 9590735335, 224868565371, 329118515579, 54697722206, 260775739630, 55361143125, 65322746235]
  | 1 => [107657625838, 115915554942, 250607698421, 432015671665, 202622894206, 39211893235, 76311232997, 209372381679, 338343952690, 339761103317, 18132763055, 48852304341, 250344964192, 450345566635, 196446388710, 247423369342, 445199352294, 195944710641, 392624341354, 442309345483, 308940177625, 415135891800, 112686203260, 350482071942, 385157496958, 201115042232, 87236608490, 143988883805, 137209905484, 228353442295, 357559173609, 346288292332, 212375437674, 317475717508, 84312719583, 75050057759, 99632742882, 262884491390, 317903143262, 341999419890, 435892715836, 76008784089, 216755208536, 444169519410, 316106801355, 385991049711, 24037425482, 108588040626, 219568538043, 262909133285, 17386111471, 233783492680, 25116606770, 124498346411, 266084417976, 402820497846, 411994292719, 51519422854, 349506765227, 238305411434, 267795431457, 429297631328, 7627014493, 32050971119]
  | 2 => [110242693343, 157831397807, 234771382588, 361729491287, 187668824150, 94344642763, 109033488866, 147403899118, 235439915340, 24520950257, 208652730646, 39508836786, 49044652526, 228877992280, 239331901770, 111269183521, 339428311073, 440229429746, 250372030523, 279252631624, 288731824616, 395738415494, 57688785386, 108338741733, 294063374574, 436791738850, 308417397224, 422190449083, 319057953208, 382739612010, 123280097612, 42247127483, 123978908130, 254141333894, 404951924974, 406664511970, 361218507255, 407898292350, 12264145388, 90326827387, 246830334379, 8689811925, 147274662382, 328069612018, 364765184469, 385742209523, 96775766406, 173308117477, 187750285807, 133009965273, 195480781106, 166888014322, 52883357792, 223946735751, 280027726140, 407928701206, 76388892875, 348134310091, 408669585770, 64661946674, 285194715623, 374242214370, 136101691874, 252036776062]
  | 3 => [386760180081, 453834834415, 344353800409, 90965017061, 177697980551, 392935768502, 409696076106, 363774476321, 394258415712, 22628270176, 35114844654, 126493851997, 224886653244, 374125822053, 113650630689, 338659049505, 353673740776, 364783665521]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | 2 => S127_cpT_L8_g2 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [1833195012334, 9734691946837, 2051365011694, 1353734357118, 5738521755783, 6324886962311, 5665139589398, 7656114487637, 8268882509959, 3922049695879, 4145673404694, 727325212910, 6404828168327, 764081012871, 1914080919893, 2478887534870, 8059410186518, 845855850774, 2802425332053, 5280743358805, 4852863598727, 4865444282709, 6695810826581, 7752802828629, 8748488065302, 411367112982, 1955228877078, 9491231277397, 1068785402134, 3472306274439, 4187912667271, 6679225041022, 7463960576135, 579087892758, 6949221499221, 9090081423701, 9798681952597, 3198734303573, 8591102378119, 1015026024789, 1555487523094, 206605320533, 1844728037654, 2150262702421, 9257408790663, 9617389387902, 2405506547950, 857394249863, 2428162670727, 8001315274887, 3624845115527, 7027040977031, 8376001626390, 8927877529878]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | 9 => S127_cpT_L9
  | _ => fun _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 6]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 6, 9, 13, 16, 16, 19, 20, 21, 23, 26, 30, 34, 34, 35, 36, 38, 40, 40, 43, 45, 50, 51, 51, 53, 55, 59, 61, 63, 64, 65, 68, 71, 71, 75, 81, 82, 84, 84, 86, 87, 89, 89, 93, 95, 95, 97, 97, 98, 102, 103, 105, 107, 108, 109, 109, 109, 113, 116, 117, 120, 122, 123]
  | _ => []
def S127_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 2, 5, 6, 10, 12, 13, 14, 17, 18, 18, 19, 20, 23, 27, 28, 30, 31, 34, 37, 38, 38, 40, 42, 44, 46, 47, 52, 53, 54, 55, 57, 59, 61, 66, 68, 69, 71, 73, 78, 83, 85, 86, 87, 91, 91, 92, 95, 97, 99, 101, 102, 106, 107, 109, 112, 112, 113, 117, 120, 121, 122, 123, 126]
  | 1 => [129, 131, 135, 138, 138, 138, 140, 141, 144, 144, 147, 150, 151, 153, 155, 160, 163, 165, 166, 167, 169, 171, 173, 174, 176, 179, 182, 182, 183, 189, 192, 193, 196, 199, 202, 205, 206, 209, 211, 216, 218, 221, 225, 231, 231, 231, 232, 236, 237, 237, 239, 242, 244, 245, 247, 249, 249, 252, 253, 257, 257, 257, 260, 262]
  | 2 => [267, 268, 269, 272, 275, 277, 279, 280, 280, 281, 281, 282, 282, 283, 287, 291, 294, 294, 296, 299, 304, 307, 309, 314, 314, 314, 315, 317, 319, 323, 324, 325, 325, 326, 328, 328, 328, 330, 332, 334, 336, 338, 340, 341, 346, 346, 350, 351, 352, 354, 355, 356, 356, 356, 360, 362, 365, 368, 370, 372, 374, 374, 374, 376]
  | 3 => [377, 380, 382, 385, 385, 386, 389, 393, 395, 397, 401, 403, 405, 406, 409, 410, 412, 413, 415, 419, 422, 426, 431, 431, 432, 432, 435, 437, 438, 441, 443, 447, 449, 451, 454, 459, 463, 465, 467, 468, 470, 472, 475, 476, 478, 480, 485, 486, 488, 490, 493, 495, 495, 497, 500, 500, 503, 503, 504, 507, 507, 511, 514, 519]
  | 4 => [519, 522, 523, 525, 525, 526, 526, 527, 529, 529, 531, 532, 535, 538, 539, 541, 543, 544, 544, 544, 544, 548, 551, 554, 557, 562, 562, 562, 564, 564, 566, 568, 569, 572, 575, 579, 579, 580, 582, 585, 588, 590, 590, 594, 596, 599, 601, 604, 607, 607, 609, 611, 612, 613, 614, 616, 618, 620, 622, 624, 625, 627, 627, 628]
  | 5 => [629, 630, 632, 635, 636, 638, 639, 639, 640, 640, 640, 642, 644, 647, 649, 652, 655, 656, 659, 661, 662, 662, 662, 664, 667, 671, 672, 676, 679, 681, 682, 683, 685, 686, 688, 690, 690, 691, 692, 692, 692, 694, 696, 698, 700, 703, 706, 711, 712, 713, 713, 714, 717, 720, 722, 722, 723, 728, 728, 732, 735, 737, 737, 739]
  | 6 => [740, 742, 746, 748, 751, 752, 754, 756, 758, 762, 764, 766, 768, 770, 773, 773, 773, 776, 780, 782, 784, 787, 793, 797, 801, 802, 805, 809, 810, 810, 813, 817, 820, 822, 823, 824, 827, 828, 832, 833, 834, 838, 839, 843, 847, 849, 851, 852, 853, 855, 855, 855, 856, 861, 861, 861, 867, 869, 872, 875, 875, 875, 878, 880]
  | 7 => [882, 885, 886, 888, 890, 894, 894, 898, 904, 906, 906, 909, 913, 916, 916, 917, 917, 919, 921, 923, 923, 925, 927, 929, 932, 935, 935, 937, 940, 943, 944, 946, 949, 949, 954, 957, 961, 962, 966, 966, 966, 968, 969, 970, 971, 975, 979, 980, 984, 986, 987, 988, 989, 993, 995, 996, 998, 1002, 1002, 1003, 1005, 1006, 1008, 1011]
  | _ => []
def S127_cbT_L6_g1 : Nat → List Nat
  | 0 => [1012, 1013, 1013, 1014, 1016, 1019, 1022, 1024, 1027, 1027, 1031, 1031, 1032, 1034, 1036, 1037, 1037, 1041, 1047, 1050, 1052, 1054, 1056, 1056, 1057, 1062, 1064, 1067, 1068, 1070, 1071, 1073, 1075, 1077, 1082, 1082, 1084, 1087, 1088, 1090, 1091, 1093, 1097, 1098, 1099, 1100, 1103, 1105, 1105, 1107, 1108, 1108, 1109, 1110, 1113, 1115, 1116, 1119, 1120, 1121, 1127, 1129, 1130, 1135]
  | 1 => [1137, 1141, 1143, 1144, 1146, 1149, 1151, 1153, 1154, 1157, 1160, 1163, 1165, 1165, 1167, 1170, 1174, 1177, 1181, 1182, 1185, 1189, 1190, 1191, 1191, 1193, 1197, 1200, 1205, 1205, 1207, 1209, 1214, 1217, 1219, 1223, 1227, 1227, 1230, 1233, 1236, 1236, 1236, 1237, 1237, 1242, 1243, 1244, 1246, 1247, 1247, 1252]
  | _ => []
def S127_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L6_g0 (c % 8)
  | 1 => S127_cbT_L6_g1 (c % 8)
  | _ => []
def S127_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 6, 9, 11, 12, 13, 13, 14, 14, 17, 18, 20, 21, 22, 28, 32, 35, 37, 40, 40, 42, 43, 49, 52, 54, 55, 58, 59, 63, 66, 67, 70, 71, 74, 78, 80, 81, 85, 87, 89, 92, 93, 94, 96, 101, 103, 107, 109, 111, 113, 116, 117, 118, 121, 123, 124, 126, 128, 131, 132, 132]
  | 1 => [137, 142, 144, 144, 146, 148, 149, 151, 154, 155, 155, 158, 158, 161, 161, 162, 164, 165, 168, 169, 172, 173, 177, 178, 181, 182, 185, 186, 188, 192, 194, 195, 198, 199, 200, 202, 207, 209, 212, 216, 220, 222, 222, 224, 225, 228, 231, 231, 234, 236, 239, 240, 242, 244, 244, 246, 249, 249, 251, 253, 255, 256, 256, 261]
  | 2 => [265, 268, 271, 272, 275, 275, 276, 279, 279, 279, 283, 284, 286, 287, 289, 289, 291, 293, 295, 296, 301, 303, 304, 305, 306, 310, 312, 313, 313, 314, 314, 316, 320, 322, 325, 329, 332, 333, 334, 335, 335, 338, 338, 341, 344, 346, 349, 351, 355, 357, 358, 360, 360, 362, 362, 367, 367, 368, 370, 372, 373, 375, 379, 381]
  | 3 => [383, 384, 384, 385, 387, 388, 396, 397, 399, 400, 401, 403, 404, 404, 406, 411, 412, 416, 422, 424, 426, 427, 428, 430, 431, 433, 434, 434, 435, 437, 438, 440, 441, 442, 446, 449, 452, 454, 455, 456, 459, 461, 463, 463, 467, 467, 469, 473, 474, 476, 479, 479, 482, 484, 485, 489, 491, 492, 493, 493, 493, 495, 496, 499]
  | 4 => [504, 505, 507, 507, 513, 514, 515, 516, 517, 518, 519, 526, 528, 528, 529, 531, 533, 535, 538, 539, 540, 540, 542, 545, 546, 549, 553, 554, 556, 560, 563, 564, 565, 569, 570, 574, 576, 577, 578, 582, 584, 588, 589, 590, 593, 594, 595, 596, 597, 599, 600, 605, 606, 610, 611, 612, 612, 616, 617, 620, 621, 621, 625, 626]
  | 5 => [626, 629, 632, 633, 636, 637, 638, 640, 641, 641, 643, 645, 648, 648, 651, 655, 658, 659, 662, 665, 668, 668, 671, 675, 676, 681, 682, 683, 687, 688, 691, 694, 697, 699, 702, 707, 710, 714, 716, 719, 723, 724, 725, 726, 726, 728, 730, 731, 733, 735, 736, 740, 743, 745, 745, 747, 750, 751, 754, 756, 758, 760, 761, 762]
  | 6 => [764, 767, 768, 769, 771, 775, 778, 780, 782, 784, 786, 789, 791, 794, 798, 800, 806, 810, 810, 815, 818, 820, 820, 821, 823, 824, 824, 825, 826, 828, 831, 835, 835, 836, 839, 842, 843, 845, 848, 849, 849, 850, 853, 855, 858, 860, 862, 863, 866, 868, 871, 872, 872, 874, 874, 875, 878, 878, 878, 882, 883, 883, 884, 887]
  | 7 => [889, 893, 893, 893, 893, 896, 898, 899, 905, 910, 911, 911, 914, 919, 921, 923, 926, 929, 930, 931, 933, 933, 934, 936, 938, 938, 939, 946, 949, 952, 954, 956, 959, 962, 964, 964, 965, 966, 968, 973, 974, 978, 978, 980, 982, 983, 987, 990, 991, 993, 998, 998, 1005, 1006, 1007, 1008, 1008, 1010, 1011, 1012, 1013, 1018, 1019, 1023]
  | _ => []
def S127_cbT_L7_g1 : Nat → List Nat
  | 0 => [1024, 1027, 1029, 1030, 1032, 1034, 1035, 1036, 1037, 1038, 1041, 1043, 1045, 1050, 1051, 1054, 1055, 1058, 1059, 1061, 1064, 1068, 1071, 1072, 1072, 1076, 1076, 1079, 1082, 1084, 1086, 1088, 1088, 1090, 1091, 1095, 1097, 1100, 1101, 1101, 1102, 1103, 1107, 1109, 1110, 1111, 1112, 1113, 1119, 1122, 1124, 1125, 1127, 1130, 1132, 1135, 1140, 1141, 1142, 1144, 1145, 1145, 1148, 1150]
  | 1 => [1152, 1155, 1157, 1160, 1162, 1164, 1166, 1168, 1168, 1169, 1169, 1172, 1174, 1178, 1179, 1181, 1181, 1183, 1185, 1186, 1187, 1189, 1189, 1191, 1195, 1195, 1198, 1199, 1200, 1200, 1203, 1205, 1205, 1207, 1207, 1209, 1214, 1217, 1218, 1220, 1223, 1224, 1226, 1231, 1233, 1236, 1239, 1241, 1244, 1245, 1247, 1249, 1251, 1253, 1255, 1259, 1262, 1263, 1266, 1272, 1272, 1273, 1274, 1275]
  | 2 => [1275, 1275, 1279, 1281, 1281, 1282, 1284, 1284, 1286, 1290, 1292, 1294, 1295, 1298, 1300, 1302, 1305, 1307, 1311, 1314, 1316, 1319, 1319, 1321, 1325, 1326, 1328, 1330, 1333, 1336, 1336, 1339, 1341, 1342, 1343, 1345, 1347, 1351, 1356, 1358, 1361, 1363, 1365, 1367, 1368, 1370, 1371, 1374, 1375, 1380, 1383, 1385, 1385, 1390, 1392, 1393, 1394, 1396, 1398, 1400, 1400, 1401, 1403, 1403]
  | 3 => [1405, 1408, 1415, 1416, 1418, 1418, 1420, 1424, 1424, 1426, 1428, 1430, 1434, 1435, 1441, 1442, 1447, 1449, 1451, 1453, 1457, 1458, 1459, 1462, 1464, 1464, 1466, 1467, 1469, 1469, 1471, 1474, 1476, 1478, 1479, 1479, 1483, 1486, 1488, 1492, 1494, 1497, 1497, 1499, 1501, 1504, 1506, 1507, 1507, 1509, 1511, 1514, 1518, 1520, 1525, 1525, 1527, 1531, 1534, 1536, 1538, 1541, 1542, 1542]
  | 4 => [1542, 1543, 1546, 1546, 1547, 1549, 1551, 1552, 1554, 1555, 1558, 1560, 1563, 1564, 1567, 1569, 1574, 1577, 1580, 1584, 1584, 1585, 1586, 1589, 1593, 1593, 1597, 1597, 1599, 1600, 1603, 1604, 1606, 1609, 1610, 1610, 1612, 1613, 1613, 1615, 1616, 1617, 1621, 1625, 1630, 1630, 1631, 1632, 1633, 1635, 1636, 1638, 1640, 1641, 1642, 1643, 1646, 1647, 1650, 1654, 1655, 1656, 1657, 1659]
  | 5 => [1662, 1664, 1665, 1666, 1667, 1670, 1671, 1672, 1673, 1675, 1676, 1680, 1683, 1685, 1689, 1691, 1692, 1697, 1700, 1702, 1703, 1706, 1710, 1710, 1712, 1716, 1718, 1720, 1722, 1723, 1725, 1728, 1729, 1732, 1735, 1735, 1738, 1739, 1741, 1743, 1744, 1746, 1746, 1746, 1749, 1751, 1751, 1751, 1754, 1755, 1756, 1759, 1760, 1761, 1762, 1764, 1765, 1769, 1769, 1773, 1775, 1777, 1777, 1780]
  | 6 => [1781, 1783, 1787, 1791, 1792, 1793, 1793, 1794, 1795, 1795, 1795, 1796, 1798, 1802, 1802, 1805, 1807, 1810, 1810, 1811, 1814, 1816, 1820, 1821, 1822, 1826, 1829, 1829, 1830, 1830, 1832, 1832, 1834, 1836, 1837, 1840, 1842, 1845, 1845, 1848, 1851, 1855, 1857, 1858, 1859, 1863, 1867, 1871, 1873, 1876, 1877, 1877, 1877, 1880, 1884, 1888, 1888, 1889, 1891, 1893, 1897, 1901, 1902, 1902]
  | 7 => [1906, 1908, 1909, 1913, 1915, 1916, 1920, 1925, 1930, 1933, 1935, 1936, 1939, 1941, 1944, 1948, 1949, 1950, 1951, 1953, 1955, 1956, 1961, 1961, 1961, 1961, 1964, 1967, 1971, 1973, 1974, 1979, 1981, 1982, 1983, 1984, 1986, 1990, 1991, 1994, 1994, 1996, 1998, 2001, 2001, 2002, 2006, 2007, 2008, 2010, 2010, 2011, 2013, 2014, 2015, 2017, 2019, 2020, 2022, 2024, 2026, 2026, 2029, 2031]
  | _ => []
def S127_cbT_L7_g2 : Nat → List Nat
  | 0 => [2034, 2035, 2037, 2039, 2043, 2046, 2048, 2051, 2052, 2052, 2054, 2054, 2056, 2057, 2060, 2065, 2067, 2067, 2069, 2072, 2074, 2076, 2077, 2078, 2080, 2083, 2086, 2087, 2090, 2094, 2095, 2096, 2098, 2099, 2103, 2107, 2107, 2112, 2112, 2118, 2118, 2120, 2122, 2125, 2127, 2128, 2132, 2136, 2138, 2139, 2141, 2144, 2148, 2150, 2152, 2153, 2156, 2159, 2161, 2164, 2165, 2168, 2170, 2173]
  | 1 => [2174, 2175, 2177, 2180, 2180, 2181, 2185, 2186, 2189, 2190, 2190, 2192, 2193, 2194, 2197, 2198, 2199, 2201, 2201, 2202, 2205, 2207, 2210, 2213, 2215, 2217, 2222, 2227, 2229, 2231, 2233, 2238, 2243, 2243, 2245, 2246, 2249, 2250, 2252, 2252, 2254, 2256, 2258, 2260, 2263, 2265, 2269, 2270, 2275, 2279, 2284, 2285, 2286, 2288, 2290, 2292, 2294, 2296, 2298, 2302, 2305, 2308, 2311, 2312]
  | 2 => [2312, 2312, 2314, 2316, 2318, 2319, 2321, 2322, 2324, 2324, 2324, 2326, 2328, 2329, 2332, 2334, 2335, 2337, 2337, 2340, 2343, 2345, 2345, 2345, 2349, 2350, 2351, 2352, 2354, 2354, 2354, 2356, 2357, 2358, 2361, 2363, 2366, 2366, 2368, 2372, 2375, 2379, 2381, 2383, 2384, 2386, 2390, 2392, 2395, 2396, 2398, 2401, 2405, 2408, 2409, 2410, 2413, 2415, 2416, 2419, 2419, 2424, 2425, 2426]
  | 3 => [2428, 2430, 2434, 2436, 2437, 2437, 2437, 2438, 2440, 2444, 2446, 2450, 2452, 2456, 2456, 2458, 2460, 2462, 2465, 2466, 2471, 2471, 2472, 2473, 2476, 2480, 2480, 2482, 2485, 2487, 2490]
  | _ => []
def S127_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L7_g0 (c % 8)
  | 1 => S127_cbT_L7_g1 (c % 8)
  | 2 => S127_cbT_L7_g2 (c % 8)
  | _ => []
def S127_cbT_L8_g0 : Nat → List Nat
  | 0 => [0, 0, 3, 6, 9, 10, 14, 14, 14, 14, 15, 17, 18, 20, 23, 28, 30, 31, 33, 34, 35, 35, 35, 36, 37, 40, 44, 46, 46, 51, 54, 55, 59, 64, 66, 66, 68, 69, 70, 72, 73, 73, 74, 75, 78, 82, 82, 82, 84, 86, 86, 90, 92, 92, 95, 95, 95, 95, 96, 100, 103, 105, 107, 111]
  | 1 => [114, 118, 121, 125, 125, 127, 130, 131, 135, 137, 138, 140, 140, 142, 146, 147, 150, 154, 154, 154, 155, 160, 163, 163, 166, 168, 171, 171, 175, 176, 181, 181, 183, 187, 190, 192, 192, 193, 196, 198, 200, 200, 203, 205, 205, 207, 208, 212, 215, 218, 218, 220, 222, 222, 224, 224, 226, 227, 228, 229, 230, 231, 234, 236]
  | 2 => [241, 242, 244, 246, 246, 250, 253, 254, 256, 257, 257, 257, 259, 262, 263, 265, 265, 268, 271, 277, 278, 282, 284, 287, 290, 292, 294, 295, 296, 298, 301, 302, 304, 305, 307, 309, 310, 311, 312, 314, 318, 321, 322, 322, 323, 325, 332, 335, 339, 341, 344, 346, 351, 356, 358, 359, 360, 364, 365, 366, 367, 368, 368, 371]
  | 3 => [375, 376, 378, 382, 382, 383, 387, 390, 396, 398, 398, 400, 402, 404, 407, 408, 410, 413, 414, 418, 419, 421, 424, 426, 430, 431, 436, 438, 440, 443, 444, 445, 445, 447, 452, 454, 458, 459, 460, 460, 463, 468, 470, 472, 475, 478, 478, 479, 480, 482, 483, 487, 491, 493, 498, 501, 502, 505, 505, 508, 509, 513, 514, 515]
  | 4 => [515, 515, 517, 519, 523, 524, 525, 526, 527, 528, 529, 531, 531, 534, 535, 536, 537, 539, 543, 543, 544, 548, 550, 551, 555, 558, 562, 564, 566, 568, 571, 572, 573, 575, 575, 575, 576, 577, 581, 584, 588, 591, 592, 595, 597, 600, 603, 604, 607, 609, 610, 612, 615, 615, 619, 621, 623, 625, 625, 625, 628, 629, 633, 633]
  | 5 => [633, 634, 636, 640, 643, 646, 650, 651, 653, 655, 656, 658, 660, 662, 662, 662, 663, 664, 665, 665, 666, 666, 669, 670, 675, 677, 678, 682, 685, 688, 690, 690, 692, 697, 698, 700, 703, 704, 704, 705, 707, 709, 710, 714, 715, 718, 720, 722, 722, 723, 726, 728, 729, 729, 729, 733, 734, 735, 740, 740, 741, 745, 747, 750]
  | 6 => [751, 755, 755, 757, 759, 761, 762, 762, 763, 766, 769, 775, 778, 778, 779, 779, 782, 785, 787, 790, 791, 791, 792, 793, 795, 797, 798, 798, 801, 804, 805, 808, 812, 813, 814, 815, 818, 819, 822, 825, 825, 825, 827, 831, 834, 835, 836, 838, 839, 841, 843, 844, 847, 849, 852, 853, 855, 859, 862, 864, 866, 867, 871, 872]
  | 7 => [874, 876, 881, 884, 886, 886, 888, 890, 891, 893, 893, 897, 899, 902, 904, 905, 905, 907, 910, 912, 914, 917, 918, 919, 923, 926, 928, 928, 934, 937, 939, 940, 942, 947, 949, 952, 953, 956, 957, 958, 960, 962, 963, 965, 967, 972, 973, 978, 983, 985, 986, 990, 993, 993, 996, 999, 1001, 1001, 1001, 1002, 1003, 1005, 1007, 1011]
  | _ => []
def S127_cbT_L8_g1 : Nat → List Nat
  | 0 => [1012, 1017, 1022, 1024, 1024, 1024, 1027, 1028, 1031, 1033, 1035, 1039, 1042, 1044, 1046, 1047, 1049, 1051, 1055, 1056, 1060, 1063, 1063, 1064, 1067, 1068, 1071, 1071, 1073, 1076, 1079, 1079, 1081, 1084, 1085, 1086, 1092, 1093, 1098, 1102, 1105, 1107, 1108, 1108, 1110, 1110, 1113, 1114, 1116, 1119, 1120, 1122, 1123, 1126, 1129, 1132, 1134, 1138, 1140, 1141, 1145, 1147, 1147, 1150]
  | 1 => [1156, 1157, 1161, 1163, 1163, 1164, 1167, 1170, 1173, 1174, 1174, 1177, 1177, 1178, 1178, 1180, 1180, 1182, 1183, 1188, 1190, 1192, 1193, 1198, 1201, 1203, 1204, 1208, 1208, 1211, 1211, 1212, 1213, 1214, 1218, 1219, 1223, 1224, 1225, 1227, 1230, 1231, 1234]
  | _ => []
def S127_cbT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L8_g0 (c % 8)
  | 1 => S127_cbT_L8_g1 (c % 8)
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 4, 6, 8, 9, 11, 13, 17, 18, 18, 20, 21, 25, 28, 28, 33, 37, 39, 39, 40, 41, 46, 47, 50, 53, 54]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d1_0 roots_d1_0 9 s ws hint
  | 1 => checkCutEntry dom_d32_0 roots_d32_0 9 s ws hint
  | 2 => checkCutEntry dom_d64_0 roots_d64_0 9 s ws hint
  | 3 => checkCutEntry dom_d8_0 roots_d8_0 8 s ws hint
  | 4 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 5 => checkCutEntry dom_d3_2 roots_d3_2 6 s ws hint
  | 6 => checkCutEntry dom_d17_1 roots_d17_1 7 s ws hint
  | 7 => checkCutEntry dom_d3_3 roots_d3_3 6 s ws hint
  | 8 => checkCutEntry dom_d12_4 roots_d12_4 6 s ws hint
  | 9 => checkCutEntry dom_d9_0 roots_d9_0 7 s ws hint
  | 10 => checkCutEntry dom_d19_2 roots_d19_2 5 s ws hint
  | 11 => checkCutEntry dom_d2_0 roots_d2_0 6 s ws hint
  | 12 => checkCutEntry dom_d10_0 roots_d10_0 5 s ws hint
  | 13 => checkCutEntry dom_d21_0 roots_d21_0 4 s ws hint
  | 14 => checkCutEntry dom_d25_0 roots_d25_0 4 s ws hint
  | 15 => checkCutEntry dom_d96_0 roots_d96_0 7 s ws hint
  | 16 => checkCutEntry dom_d11_0 roots_d11_0 4 s ws hint
  | 17 => checkCutEntry dom_d99_2 roots_d99_2 4 s ws hint
  | 18 => checkCutEntry dom_d22_20 roots_d22_20 3 s ws hint
  | 19 => checkCutEntry dom_d26_16 roots_d26_16 3 s ws hint
  | 20 => checkCutEntry dom_d100_4 roots_d100_4 5 s ws hint
  | 21 => checkCutEntry dom_d83_80 roots_d83_80 2 s ws hint
  | 22 => checkCutEntry dom_d45_40 roots_d45_40 2 s ws hint
  | 23 => checkCutEntry dom_d28_20 roots_d28_20 3 s ws hint
  | 24 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 25 => checkCutEntry dom_d50_16 roots_d50_16 3 s ws hint
  | 26 => checkCutEntry dom_d35_0 roots_d35_0 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d100_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d45_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_0 _ hc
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
theorem S127_z3 : ∀ i, 0 ≤ i → i < 0 → S127_Z 3 i = true := by omega
theorem S127_z4 : ∀ i, 0 ≤ i → i < 0 → S127_Z 4 i = true := by omega
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 1 8 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 9 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z5_1 i (by omega) (by omega) else span_ok S127_z5_2 i (by omega) (by omega)))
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
theorem S127_z6_28 : span (S127_Z 6) 2 112 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 114 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z6_1 i (by omega) (by omega) else span_ok S127_z6_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok S127_z6_3 i (by omega) (by omega) else span_ok S127_z6_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok S127_z6_5 i (by omega) (by omega) else span_ok S127_z6_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok S127_z6_8 i (by omega) (by omega) else span_ok S127_z6_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z6_10 i (by omega) (by omega) else span_ok S127_z6_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z6_12 i (by omega) (by omega) else span_ok S127_z6_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok S127_z6_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok S127_z6_15 i (by omega) (by omega) else span_ok S127_z6_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok S127_z6_17 i (by omega) (by omega) else span_ok S127_z6_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok S127_z6_19 i (by omega) (by omega) else span_ok S127_z6_20 i (by omega) (by omega)))) else (if h2 : i < 100 then (if h3 : i < 92 then (if h4 : i < 88 then span_ok S127_z6_21 i (by omega) (by omega) else span_ok S127_z6_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok S127_z6_23 i (by omega) (by omega) else span_ok S127_z6_24 i (by omega) (by omega))) else (if h3 : i < 108 then (if h4 : i < 104 then span_ok S127_z6_25 i (by omega) (by omega) else span_ok S127_z6_26 i (by omega) (by omega)) else (if h4 : i < 112 then span_ok S127_z6_27 i (by omega) (by omega) else span_ok S127_z6_28 i (by omega) (by omega))))))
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
theorem S127_z7_65 : span (S127_Z 7) 1 260 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 261 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 132 then (if h1 : i < 64 then (if h2 : i < 32 then (if h3 : i < 16 then (if h4 : i < 8 then (if h5 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h5 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else span_ok S127_z7_3 i (by omega) (by omega))) else (if h4 : i < 24 then (if h5 : i < 20 then span_ok S127_z7_4 i (by omega) (by omega) else span_ok S127_z7_5 i (by omega) (by omega)) else (if h5 : i < 28 then span_ok S127_z7_6 i (by omega) (by omega) else span_ok S127_z7_7 i (by omega) (by omega)))) else (if h3 : i < 48 then (if h4 : i < 40 then (if h5 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega)) else (if h5 : i < 44 then span_ok S127_z7_10 i (by omega) (by omega) else span_ok S127_z7_11 i (by omega) (by omega))) else (if h4 : i < 56 then (if h5 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else span_ok S127_z7_13 i (by omega) (by omega)) else (if h5 : i < 60 then span_ok S127_z7_14 i (by omega) (by omega) else span_ok S127_z7_15 i (by omega) (by omega))))) else (if h2 : i < 96 then (if h3 : i < 80 then (if h4 : i < 72 then (if h5 : i < 68 then span_ok S127_z7_16 i (by omega) (by omega) else span_ok S127_z7_17 i (by omega) (by omega)) else (if h5 : i < 76 then span_ok S127_z7_18 i (by omega) (by omega) else span_ok S127_z7_19 i (by omega) (by omega))) else (if h4 : i < 88 then (if h5 : i < 84 then span_ok S127_z7_20 i (by omega) (by omega) else span_ok S127_z7_21 i (by omega) (by omega)) else (if h5 : i < 92 then span_ok S127_z7_22 i (by omega) (by omega) else span_ok S127_z7_23 i (by omega) (by omega)))) else (if h3 : i < 112 then (if h4 : i < 104 then (if h5 : i < 100 then span_ok S127_z7_24 i (by omega) (by omega) else span_ok S127_z7_25 i (by omega) (by omega)) else (if h5 : i < 108 then span_ok S127_z7_26 i (by omega) (by omega) else span_ok S127_z7_27 i (by omega) (by omega))) else (if h4 : i < 120 then (if h5 : i < 116 then span_ok S127_z7_28 i (by omega) (by omega) else span_ok S127_z7_29 i (by omega) (by omega)) else (if h5 : i < 124 then span_ok S127_z7_30 i (by omega) (by omega) else (if h6 : i < 128 then span_ok S127_z7_31 i (by omega) (by omega) else span_ok S127_z7_32 i (by omega) (by omega))))))) else (if h1 : i < 196 then (if h2 : i < 164 then (if h3 : i < 148 then (if h4 : i < 140 then (if h5 : i < 136 then span_ok S127_z7_33 i (by omega) (by omega) else span_ok S127_z7_34 i (by omega) (by omega)) else (if h5 : i < 144 then span_ok S127_z7_35 i (by omega) (by omega) else span_ok S127_z7_36 i (by omega) (by omega))) else (if h4 : i < 156 then (if h5 : i < 152 then span_ok S127_z7_37 i (by omega) (by omega) else span_ok S127_z7_38 i (by omega) (by omega)) else (if h5 : i < 160 then span_ok S127_z7_39 i (by omega) (by omega) else span_ok S127_z7_40 i (by omega) (by omega)))) else (if h3 : i < 180 then (if h4 : i < 172 then (if h5 : i < 168 then span_ok S127_z7_41 i (by omega) (by omega) else span_ok S127_z7_42 i (by omega) (by omega)) else (if h5 : i < 176 then span_ok S127_z7_43 i (by omega) (by omega) else span_ok S127_z7_44 i (by omega) (by omega))) else (if h4 : i < 188 then (if h5 : i < 184 then span_ok S127_z7_45 i (by omega) (by omega) else span_ok S127_z7_46 i (by omega) (by omega)) else (if h5 : i < 192 then span_ok S127_z7_47 i (by omega) (by omega) else span_ok S127_z7_48 i (by omega) (by omega))))) else (if h2 : i < 228 then (if h3 : i < 212 then (if h4 : i < 204 then (if h5 : i < 200 then span_ok S127_z7_49 i (by omega) (by omega) else span_ok S127_z7_50 i (by omega) (by omega)) else (if h5 : i < 208 then span_ok S127_z7_51 i (by omega) (by omega) else span_ok S127_z7_52 i (by omega) (by omega))) else (if h4 : i < 220 then (if h5 : i < 216 then span_ok S127_z7_53 i (by omega) (by omega) else span_ok S127_z7_54 i (by omega) (by omega)) else (if h5 : i < 224 then span_ok S127_z7_55 i (by omega) (by omega) else span_ok S127_z7_56 i (by omega) (by omega)))) else (if h3 : i < 244 then (if h4 : i < 236 then (if h5 : i < 232 then span_ok S127_z7_57 i (by omega) (by omega) else span_ok S127_z7_58 i (by omega) (by omega)) else (if h5 : i < 240 then span_ok S127_z7_59 i (by omega) (by omega) else span_ok S127_z7_60 i (by omega) (by omega))) else (if h4 : i < 252 then (if h5 : i < 248 then span_ok S127_z7_61 i (by omega) (by omega) else span_ok S127_z7_62 i (by omega) (by omega)) else (if h5 : i < 256 then span_ok S127_z7_63 i (by omega) (by omega) else (if h6 : i < 260 then span_ok S127_z7_64 i (by omega) (by omega) else span_ok S127_z7_65 i (by omega) (by omega))))))))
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
theorem S127_z8 : ∀ i, 0 ≤ i → i < 112 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else span_ok S127_z8_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok S127_z8_5 i (by omega) (by omega) else span_ok S127_z8_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok S127_z8_8 i (by omega) (by omega) else span_ok S127_z8_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z8_10 i (by omega) (by omega) else span_ok S127_z8_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z8_12 i (by omega) (by omega) else span_ok S127_z8_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok S127_z8_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else span_ok S127_z8_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok S127_z8_17 i (by omega) (by omega) else span_ok S127_z8_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok S127_z8_19 i (by omega) (by omega) else span_ok S127_z8_20 i (by omega) (by omega)))) else (if h2 : i < 96 then (if h3 : i < 88 then span_ok S127_z8_21 i (by omega) (by omega) else (if h4 : i < 92 then span_ok S127_z8_22 i (by omega) (by omega) else span_ok S127_z8_23 i (by omega) (by omega))) else (if h3 : i < 104 then (if h4 : i < 100 then span_ok S127_z8_24 i (by omega) (by omega) else span_ok S127_z8_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok S127_z8_26 i (by omega) (by omega) else span_ok S127_z8_27 i (by omega) (by omega))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 4 12 = true := by decide +kernel
theorem S127_z9_4 : span (S127_Z 9) 2 16 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 18 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else span_ok S127_z9_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z9_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok S127_z9_3 i (by omega) (by omega) else span_ok S127_z9_4 i (by omega) (by omega))))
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_110071__k11_aux

theorem PEqualNP.Outside.V_meta_110071__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920329299379170594365947904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920329299379170594365947904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110071__k11_aux.upper, PEqualNP.Outside.V_meta_110071__k11_aux.lower⟩
