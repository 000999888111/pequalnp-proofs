import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109678__k11_aux

def tabT : ℕ := 0xffffffc8fffaff88 * 2 ^ 64 + 0xfffff00000000000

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

def dom_d15_6 : Nat := (18014673391583296 * 18446744073709551616 + 18014673391583296)
set_option maxRecDepth 100000 in
def roots_d15_6 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_6_pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (38, 54), (38, 102), (70, 86), (70, 102)]
set_option maxRecDepth 100000 in
def Sd15_6_r1sG : List Nat := [22, 22, 38, 38, 70, 70]
set_option maxRecDepth 100000 in
def Sd15_6_r2sG : List Nat := [54, 86, 54, 102, 86, 102]
def Sd15_6_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_6_pool6G : List Nat := []
def Sd15_6_xsM : List Nat := roots_d15_6.map (· &&& dom_d15_6)
def Sd15_6_goalM : Nat := goalT &&& dom_d15_6
def Sd15_6_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_6_dictT : Nat → List Nat
  | 0 => [(18014398513676288 * 18446744073709551616 + 18014398513676288), (18014673387388928 * 18446744073709551616 + 18014673387388928), (18014673391583296 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_6_wireAt (i : Nat) : Nat := (Sd15_6_dictT (i / 64)).getD (i % 64) 0
def Sd15_6_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_6_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_6_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_6_stT_L2
  | 3 => Sd15_6_stT_L3
  | _ => fun _ => []
def Sd15_6_SS (s j : Nat) : List Nat := ((Sd15_6_stT s (j / 64)).getD (j % 64) []).map Sd15_6_wireAt
def Sd15_6_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_6_SS s j).map (fun w => (w, projBit Sd15_6_r1sG w, projBit Sd15_6_r2sG w))
theorem Sd15_6_SD_eq (s j : Nat) :
    Sd15_6_SD s j = (Sd15_6_SS s j).map (fun w => (w, projBit Sd15_6_r1sG w, projBit Sd15_6_r2sG w)) := rfl
def Sd15_6_htAt (s i : Nat) : Nat := hk 0 (Sd15_6_SS s i)
def Sd15_6_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_6_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_6_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_6_btT : Nat → Nat → List Nat
  | 2 => Sd15_6_btT_L2
  | 3 => Sd15_6_btT_L3
  | _ => fun _ => []
def Sd15_6_btAt (s b : Nat) : Nat := (Sd15_6_btT s (b / 64)).getD (b % 64) 0
def Sd15_6_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_6_htAt s) (Sd15_6_NN s) h1 4 (Sd15_6_btAt s (h1 % Sd15_6_BM s))
def Sd15_6_idx (s : Nat) (zs : List Nat) : Nat := Sd15_6_idxH s (hk 0 zs)
def Sd15_6_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_6_CM : Nat → Nat
  | _ => 1
def Sd15_6_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_6_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_6_cbAt (s b : Nat) : Nat := (Sd15_6_cbT s (b / 64)).getD (b % 64) 0
def Sd15_6_cpAt (s i : Nat) : Nat := (Sd15_6_cpT s (i / 64)).getD (i % 64) 0
def Sd15_6_cvAt (k : Nat) : Nat :=
  let e := (Sd15_6_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_6_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_6_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_6_cpAt s) (fun k => Sd15_6_checkCutByIdx s ws (Sd15_6_cvAt k)) (h1 / Sd15_6_CM s) 12
    (Sd15_6_cbAt s (h1 % Sd15_6_CM s)) (Sd15_6_cbAt s (h1 % Sd15_6_CM s + 1))
def Sd15_6_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_6_cutHitH s (hk 0 ws) ws
theorem Sd15_6_cutHitH_sound {u ys} (h : Sd15_6_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_6 Sd15_6_goalM u ys := by
  unfold Sd15_6_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_6_checkCutByIdx u ys (Sd15_6_cvAt k) = true := hk1
  unfold Sd15_6_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_6_cutHit_sound {u ys} (h : Sd15_6_cutHit u ys = true) : ¬ RunD dom_d15_6 Sd15_6_goalM u ys := Sd15_6_cutHitH_sound h
def Sd15_6_symsG : List (List (Nat × Nat)) := []
theorem Sd15_6_symsG_ok : Sd15_6_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_6 == dom_d15_6) && (applyMoves ms Sd15_6_goalM == Sd15_6_goalM)) = true := by decide +kernel
def Sd15_6_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_6_xsG : List Nat := [(18014398513676288 * 18446744073709551616 + 18014398513676288), (18014673387388928 * 18446744073709551616 + 18014673387388928), (18014673391583296 * 18446744073709551616 + 0)]
def Sd15_6_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_6_symsG cz (hk 0 cz)
def Sd15_6_oriC (zs : List Nat) : List Nat := capply dom_d15_6 Sd15_6_goalM (csel (ckeys Sd15_6_xsG Sd15_6_goalM zs) Sd15_6_netG) zs
def Sd15_6_ori (zs : List Nat) : List Nat := Sd15_6_oriP (Sd15_6_oriC zs)
theorem Sd15_6_ori_ok {u ys} (h : RunD dom_d15_6 Sd15_6_goalM u ys) : RunD dom_d15_6 Sd15_6_goalM u (Sd15_6_ori ys) :=
  pickMin_runD 0 (Sd15_6_oriC ys) (capply_runD (csel (ckeys Sd15_6_xsG Sd15_6_goalM ys) Sd15_6_netG) ys h) Sd15_6_symsG (Sd15_6_oriC ys) (hk 0 (Sd15_6_oriC ys)) Sd15_6_symsG_ok (capply_runD (csel (ckeys Sd15_6_xsG Sd15_6_goalM ys) Sd15_6_netG) ys h)
def Sd15_6_Z (s : Nat) := bar dom_d15_6 Sd15_6_goalM Sd15_6_pairsG Sd15_6_r1sG Sd15_6_r2sG Sd15_6_mpG Sd15_6_SD Sd15_6_SS Sd15_6_NN Sd15_6_htAt Sd15_6_idxH Sd15_6_ori 0 Sd15_6_pool6G Sd15_6_cutHitH s
theorem Sd15_6_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_6_Z 0 i = true := by omega
theorem Sd15_6_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_6_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_6_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_6_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_6_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_6_Z 3) 1 0 = true)
theorem Sd15_6_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_6_NN s, Sd15_6_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_6_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z3 i (Nat.zero_le i) hi
def Sd15_6_RootG (s : Nat) : Bool :=
  scr dom_d15_6 Sd15_6_goalM s Sd15_6_pool6G Sd15_6_xsM || Sd15_6_cutHit s (Sd15_6_ori Sd15_6_xsM) || found Sd15_6_SS Sd15_6_NN Sd15_6_idx s (Sd15_6_ori Sd15_6_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_rootChecked : span Sd15_6_RootG 2 2 = true := by decide +kernel
theorem Sd15_6_proper_failG : ∀ zs ∈ Sd15_6_xsM.sublists, zs ≠ Sd15_6_xsM → unorientedCov Sd15_6_pairsG zs = false := by decide +kernel
theorem Sd15_6_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_6 Sd15_6_goalM s Sd15_6_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_6_rootChecked s hmin (by omega)
  unfold Sd15_6_RootG at hr
  rw [scr_no Sd15_6_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_6_cutHit_sound hcut (Sd15_6_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_6_SD_eq (by decide +kernel) Sd15_6_ori_ok Sd15_6_cutHitH_sound Sd15_6_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_6_ori_ok h))
theorem Sd15_6_noCircuit : Lower dom_d15_6 roots_d15_6 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_6_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_6_proper_failG Sd15_6_noRunFull
theorem low_d15_6 : Lower dom_d15_6 roots_d15_6 goalT 4 := Sd15_6_noCircuit

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 38, 46)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 82, 86)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d23_6 : Nat := (70643622101056 * 18446744073709551616 + 70643622101056)
set_option maxRecDepth 100000 in
def roots_d23_6 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_6 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_6 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d23_6 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d23_6 : Lower dom_d23_6 roots_d23_6 goalT 4 :=
  lower_iso isoMv_d23_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_6

def dom_d19_2 : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
set_option maxRecDepth 100000 in
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 42, 46)] (by decide +kernel) (by decide +kernel) low_d23_6

def dom_d51_34 : Nat := (75058848464896 * 18446744073709551616 + 75058848464896)
set_option maxRecDepth 100000 in
def roots_d51_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_34 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d51_34 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d51_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d51_34 : Lower dom_d51_34 roots_d51_34 goalT 4 :=
  lower_iso isoMv_d51_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_34

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056692995424256 * 18446744073709551616 + 4919056692995424256), 34, 50)] (by decide +kernel) (by decide +kernel) low_d51_34

def dom_d75_66 : Nat := (19140590478557252 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_66 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_66 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_66 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d75_66 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d75_66 : Lower dom_d75_66 roots_d75_66 goalT 4 :=
  lower_iso isoMv_d75_66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_66

def dom_d67_66 : Nat := (4919131752989213764 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_66 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_66 : Lower dom_d67_66 roots_d67_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 0), 66, 74)] (by decide +kernel) (by decide +kernel) low_d75_66

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_2_pairsG : List (Nat × Nat) := [(10, 74), (14, 46), (14, 78), (18, 50), (22, 54), (22, 86), (26, 58), (26, 90), (30, 62), (30, 94), (34, 50), (38, 46), (38, 54), (38, 102), (42, 46), (42, 58), (42, 106), (66, 74), (70, 78), (70, 86), (70, 102), (82, 86), (82, 90), (82, 114), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd3_2_r1sG : List Nat := [10, 14, 14, 18, 22, 22, 26, 26, 30, 30, 34, 38, 38, 38, 42, 42, 42, 66, 70, 70, 70, 82, 82, 82, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd3_2_r2sG : List Nat := [74, 46, 78, 50, 54, 86, 58, 90, 62, 94, 50, 46, 54, 102, 46, 58, 106, 74, 78, 86, 102, 86, 90, 114, 102, 106, 114]
def Sd3_2_mpG : Nat := 2 ^ 27 - 1
set_option maxRecDepth 100000 in
def Sd3_2_pool6G : List Nat := []
def Sd3_2_xsM : List Nat := roots_d3_2.map (· &&& dom_d3_2)
def Sd3_2_goalM : Nat := goalT &&& dom_d3_2
def Sd3_2_NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd3_2_dictT : Nat → List Nat
  | 0 => [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (4899991162510656512 * 18446744073709551616 + 4899991162510656512), (4919127337762816000 * 18446744073709551616 + 4919056694140731392), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (4919131752989213764 * 18446744073709551616 + 0), (75058848482372 * 18446744073709551616 + 75058848482372), (19140590478557252 * 18446744073709551616 + 19140590478557252), (4629771060558954496 * 18446744073709551616 + 0), (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (1145324612 * 18446744073709551616 + 1145324612), (289360691352306692 * 18446744073709551616 + 289360691352306692), 4919131752989213764, (289360692430259268 * 18446744073709551616 + 289360692430259268), (4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4629771061636907072 * 18446744073709551616 + 0), (292057776196 * 18446744073709551616 + 292057776196), (1145324612 * 18446744073709551616 + 4919131752989213764), (4919131751843889152 * 18446744073709551616 + 0), (4919131460931437568 * 18446744073709551616 + 4919131460931437568)]
  | _ => []
def Sd3_2_wireAt (i : Nat) : Nat := (Sd3_2_dictT (i / 64)).getD (i % 64) 0
def Sd3_2_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_2_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 0, 3, 4], [7, 0, 1, 8, 3, 4], [9, 10, 1, 8, 4], [11, 9, 0, 1, 8], [12, 0, 1, 8, 3, 4], [11, 5, 0, 1, 3], [13, 14, 1, 8, 3, 4], [15, 0, 1, 8, 3, 4], [16, 0, 1, 8, 3, 4]]
  | _ => []
def Sd3_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 3, 4], [0, 1, 8, 17, 3, 4], [0, 1, 8, 3, 4], [13, 0, 1, 8, 3, 4], [9, 0, 1, 8, 4], [0, 1, 8, 18, 3, 4], [10, 1, 8, 3, 4]]
  | _ => []
def Sd3_2_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 8, 3, 4]]
  | _ => []
def Sd3_2_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_2_stT_L4
  | 5 => Sd3_2_stT_L5
  | 6 => Sd3_2_stT_L6
  | 7 => Sd3_2_stT_L7
  | _ => fun _ => []
def Sd3_2_SS (s j : Nat) : List Nat := ((Sd3_2_stT s (j / 64)).getD (j % 64) []).map Sd3_2_wireAt
def Sd3_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w))
theorem Sd3_2_SD_eq (s j : Nat) :
    Sd3_2_SD s j = (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w)) := rfl
def Sd3_2_htAt (s i : Nat) : Nat := hk 0 (Sd3_2_SS s i)
def Sd3_2_BM : Nat → Nat
  | 4 => 2
  | 5 => 14
  | 6 => 11
  | 7 => 2
  | _ => 1
def Sd3_2_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 4, 5, 5, 6, 6, 6, 7, 8, 8, 9]
  | _ => []
def Sd3_2_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 2, 4, 6, 6, 7]
  | _ => []
def Sd3_2_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT : Nat → Nat → List Nat
  | 4 => Sd3_2_btT_L4
  | 5 => Sd3_2_btT_L5
  | 6 => Sd3_2_btT_L6
  | 7 => Sd3_2_btT_L7
  | _ => fun _ => []
def Sd3_2_btAt (s b : Nat) : Nat := (Sd3_2_btT s (b / 64)).getD (b % 64) 0
def Sd3_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_2_htAt s) (Sd3_2_NN s) h1 4 (Sd3_2_btAt s (h1 % Sd3_2_BM s))
def Sd3_2_idx (s : Nat) (zs : List Nat) : Nat := Sd3_2_idxH s (hk 0 zs)
def Sd3_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (2, 0), (1, 0), (4, 0), (6, 0), (266496, 0), (5, 0), (7, 0), (545027, 0), (786689, 0)]
  | _ => []
def Sd3_2_CM : Nat → Nat
  | 4 => 2
  | 5 => 24
  | 6 => 7
  | _ => 1
def Sd3_2_cpT_L4 : Nat → List Nat
  | 0 => [20293539069953, 77929232924672, 9293586628608]
  | _ => []
def Sd3_2_cpT_L5 : Nat → List Nat
  | 0 => [1004545179648, 5917114368002, 9222915162113, 803639590916, 8233242263553, 9564596928520, 1107863797765, 2464788971520, 3977070706689, 4330581393409, 6446847361024, 11258406240263, 1950219698176, 4323166453768, 35552296960, 4825168609281, 6790003228675, 6157060014081, 1691128233985, 3849516548105, 2013224960003, 3302151553027, 5900029067274, 1957128503298, 92920807425, 65387626498, 2748986359809, 2866348032001, 3649338736640, 8246415523843, 640478674947, 10579126517760, 2790982221832, 2380171837443, 1140742094854, 10376740143105, 1192766603266, 1462897213447, 7051588534282, 3775576276993, 5167485550595, 3820523290626, 2407622967297, 4286429659139, 9051154677767, 203565498371]
  | _ => []
def Sd3_2_cpT_L6 : Nat → List Nat
  | 0 => [697939066880, 2195927007235, 3444154892288, 4089485656066, 6710154952706, 12512018628608, 14847707643907, 6902485614596, 11321662504963, 28228259151873, 31621423366145, 8254707466241]
  | _ => []
def Sd3_2_cpT : Nat → Nat → List Nat
  | 4 => Sd3_2_cpT_L4
  | 5 => Sd3_2_cpT_L5
  | 6 => Sd3_2_cpT_L6
  | _ => fun _ => []
def Sd3_2_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3]
  | _ => []
def Sd3_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 6, 6, 9, 12, 14, 17, 18, 20, 23, 24, 25, 30, 32, 32, 33, 34, 36, 39, 39, 41, 42, 45, 46]
  | _ => []
def Sd3_2_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 6, 6, 7, 7, 11, 12]
  | _ => []
def Sd3_2_cbT : Nat → Nat → List Nat
  | 4 => Sd3_2_cbT_L4
  | 5 => Sd3_2_cbT_L5
  | 6 => Sd3_2_cbT_L6
  | _ => fun _ => []
def Sd3_2_cbAt (s b : Nat) : Nat := (Sd3_2_cbT s (b / 64)).getD (b % 64) 0
def Sd3_2_cpAt (s i : Nat) : Nat := (Sd3_2_cpT s (i / 64)).getD (i % 64) 0
def Sd3_2_cvAt (k : Nat) : Nat :=
  let e := (Sd3_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 1 => checkCutEntry dom_d11_2 roots_d11_2 5 s ws hint
  | 2 => checkCutEntry dom_d19_2 roots_d19_2 5 s ws hint
  | 3 => checkCutEntry dom_d35_34 roots_d35_34 5 s ws hint
  | 4 => checkCutEntry dom_d67_66 roots_d67_66 5 s ws hint
  | 5 => checkCutEntry dom_d23_6 roots_d23_6 4 s ws hint
  | 6 => checkCutEntry dom_d15_6 roots_d15_6 4 s ws hint
  | 7 => checkCutEntry dom_d75_66 roots_d75_66 4 s ws hint
  | _ => false
def Sd3_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_2_cpAt s) (fun k => Sd3_2_checkCutByIdx s ws (Sd3_2_cvAt k)) (h1 / Sd3_2_CM s) 12
    (Sd3_2_cbAt s (h1 % Sd3_2_CM s)) (Sd3_2_cbAt s (h1 % Sd3_2_CM s + 1))
def Sd3_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_2_cutHitH s (hk 0 ws) ws
theorem Sd3_2_cutHitH_sound {u ys} (h : Sd3_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := by
  unfold Sd3_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_2_checkCutByIdx u ys (Sd3_2_cvAt k) = true := hk1
  unfold Sd3_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_66 _ hc
  · contradiction
theorem Sd3_2_cutHit_sound {u ys} (h : Sd3_2_cutHit u ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := Sd3_2_cutHitH_sound h
def Sd3_2_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd3_2_symsG_ok : Sd3_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_2 == dom_d3_2) && (applyMoves ms Sd3_2_goalM == Sd3_2_goalM)) = true := by decide +kernel
def Sd3_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_2_xsG : List Nat := []
def Sd3_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_2_symsG cz (hk 0 cz)
def Sd3_2_oriC (zs : List Nat) : List Nat := capply dom_d3_2 Sd3_2_goalM (csel (ckeys Sd3_2_xsG Sd3_2_goalM zs) Sd3_2_netG) zs
def Sd3_2_ori (zs : List Nat) : List Nat := Sd3_2_oriP (Sd3_2_oriC zs)
theorem Sd3_2_ori_ok {u ys} (h : RunD dom_d3_2 Sd3_2_goalM u ys) : RunD dom_d3_2 Sd3_2_goalM u (Sd3_2_ori ys) :=
  pickMin_runD 0 (Sd3_2_oriC ys) (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h) Sd3_2_symsG (Sd3_2_oriC ys) (hk 0 (Sd3_2_oriC ys)) Sd3_2_symsG_ok (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h)
def Sd3_2_Z (s : Nat) := bar dom_d3_2 Sd3_2_goalM Sd3_2_pairsG Sd3_2_r1sG Sd3_2_r2sG Sd3_2_mpG Sd3_2_SD Sd3_2_SS Sd3_2_NN Sd3_2_htAt Sd3_2_idxH Sd3_2_ori 0 Sd3_2_pool6G Sd3_2_cutHitH s
theorem Sd3_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 0 i = true := by omega
theorem Sd3_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 1 i = true := by omega
theorem Sd3_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 2 i = true := by omega
theorem Sd3_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 4) 1 0 = true)
theorem Sd3_2_z5_0 : span (Sd3_2_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_2_z5_1 : span (Sd3_2_Z 5) 4 4 = true := by decide +kernel
theorem Sd3_2_z5_2 : span (Sd3_2_Z 5) 1 8 = true := by decide +kernel
theorem Sd3_2_z5 : ∀ i, 0 ≤ i → i < 9 → Sd3_2_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_2_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd3_2_z5_1 i (by omega) (by omega) else span_ok Sd3_2_z5_2 i (by omega) (by omega)))
theorem Sd3_2_z6_0 : span (Sd3_2_Z 6) 4 0 = true := by decide +kernel
theorem Sd3_2_z6_1 : span (Sd3_2_Z 6) 3 4 = true := by decide +kernel
theorem Sd3_2_z6 : ∀ i, 0 ≤ i → i < 7 → Sd3_2_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_2_z6_0 i (by omega) (by omega) else span_ok Sd3_2_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z7 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 7) 1 0 = true)
theorem Sd3_2_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd3_2_NN s, Sd3_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z7 i (Nat.zero_le i) hi
def Sd3_2_RootG (s : Nat) : Bool :=
  scr dom_d3_2 Sd3_2_goalM s Sd3_2_pool6G Sd3_2_xsM || Sd3_2_cutHit s (Sd3_2_ori Sd3_2_xsM) || found Sd3_2_SS Sd3_2_NN Sd3_2_idx s (Sd3_2_ori Sd3_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_rootChecked : span Sd3_2_RootG 4 4 = true := by decide +kernel
theorem Sd3_2_proper_failG : ∀ zs ∈ Sd3_2_xsM.sublists, zs ≠ Sd3_2_xsM → unorientedCov Sd3_2_pairsG zs = false := by decide +kernel
theorem Sd3_2_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d3_2 Sd3_2_goalM s Sd3_2_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_2_rootChecked s hmin (by omega)
  unfold Sd3_2_RootG at hr
  rw [scr_no Sd3_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_2_cutHit_sound hcut (Sd3_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_2_SD_eq (by decide +kernel) Sd3_2_ori_ok Sd3_2_cutHitH_sound Sd3_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_2_ori_ok h))
theorem Sd3_2_noCircuit : Lower dom_d3_2 roots_d3_2 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd3_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_2_proper_failG Sd3_2_noRunFull
theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 8 := Sd3_2_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 100, 102)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 66, 67)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d73_64 : Nat := (23925738098196565 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_64 : Lower dom_d73_64 roots_d73_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590478557252 * 18446744073709551616 + 0), 100, 102)] (by decide +kernel) (by decide +kernel) low_d75_66

def dom_d74_66 : Nat := (57421771435671756 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_66 : Lower dom_d74_66 roots_d74_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 0), 66, 67)] (by decide +kernel) (by decide +kernel) low_d75_66

def dom_d104_64 : Nat := (16711935 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d104_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd104_64_pairsG : List (Nat × Nat) := [(65, 67), (65, 81), (66, 67), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (80, 81), (80, 84), (82, 83), (82, 86)]
set_option maxRecDepth 100000 in
def Sd104_64_r1sG : List Nat := [65, 65, 66, 68, 69, 69, 70, 70, 80, 80, 82, 82]
set_option maxRecDepth 100000 in
def Sd104_64_r2sG : List Nat := [67, 81, 67, 84, 71, 85, 71, 86, 81, 84, 83, 86]
def Sd104_64_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd104_64_pool6G : List Nat := []
def Sd104_64_xsM : List Nat := roots_d104_64.map (· &&& dom_d104_64)
def Sd104_64_goalM : Nat := goalT &&& dom_d104_64
def Sd104_64_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd104_64_dictT : Nat → List Nat
  | 0 => [(11141290 * 18446744073709551616 + 0), (13369548 * 18446744073709551616 + 0), (15728880 * 18446744073709551616 + 0), (16711680 * 18446744073709551616 + 0)]
  | _ => []
def Sd104_64_wireAt (i : Nat) : Nat := (Sd104_64_dictT (i / 64)).getD (i % 64) 0
def Sd104_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd104_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd104_64_stT_L3
  | _ => fun _ => []
def Sd104_64_SS (s j : Nat) : List Nat := ((Sd104_64_stT s (j / 64)).getD (j % 64) []).map Sd104_64_wireAt
def Sd104_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd104_64_SS s j).map (fun w => (w, projBit Sd104_64_r1sG w, projBit Sd104_64_r2sG w))
theorem Sd104_64_SD_eq (s j : Nat) :
    Sd104_64_SD s j = (Sd104_64_SS s j).map (fun w => (w, projBit Sd104_64_r1sG w, projBit Sd104_64_r2sG w)) := rfl
def Sd104_64_htAt (s i : Nat) : Nat := hk 0 (Sd104_64_SS s i)
def Sd104_64_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd104_64_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd104_64_btT : Nat → Nat → List Nat
  | 3 => Sd104_64_btT_L3
  | _ => fun _ => []
def Sd104_64_btAt (s b : Nat) : Nat := (Sd104_64_btT s (b / 64)).getD (b % 64) 0
def Sd104_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd104_64_htAt s) (Sd104_64_NN s) h1 4 (Sd104_64_btAt s (h1 % Sd104_64_BM s))
def Sd104_64_idx (s : Nat) (zs : List Nat) : Nat := Sd104_64_idxH s (hk 0 zs)
def Sd104_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd104_64_CM : Nat → Nat
  | _ => 1
def Sd104_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd104_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd104_64_cbAt (s b : Nat) : Nat := (Sd104_64_cbT s (b / 64)).getD (b % 64) 0
def Sd104_64_cpAt (s i : Nat) : Nat := (Sd104_64_cpT s (i / 64)).getD (i % 64) 0
def Sd104_64_cvAt (k : Nat) : Nat :=
  let e := (Sd104_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd104_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd104_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd104_64_cpAt s) (fun k => Sd104_64_checkCutByIdx s ws (Sd104_64_cvAt k)) (h1 / Sd104_64_CM s) 12
    (Sd104_64_cbAt s (h1 % Sd104_64_CM s)) (Sd104_64_cbAt s (h1 % Sd104_64_CM s + 1))
def Sd104_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd104_64_cutHitH s (hk 0 ws) ws
theorem Sd104_64_cutHitH_sound {u ys} (h : Sd104_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d104_64 Sd104_64_goalM u ys := by
  unfold Sd104_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd104_64_checkCutByIdx u ys (Sd104_64_cvAt k) = true := hk1
  unfold Sd104_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd104_64_cutHit_sound {u ys} (h : Sd104_64_cutHit u ys = true) : ¬ RunD dom_d104_64 Sd104_64_goalM u ys := Sd104_64_cutHitH_sound h
def Sd104_64_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]]
theorem Sd104_64_symsG_ok : Sd104_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d104_64 == dom_d104_64) && (applyMoves ms Sd104_64_goalM == Sd104_64_goalM)) = true := by decide +kernel
def Sd104_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd104_64_xsG : List Nat := []
def Sd104_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd104_64_symsG cz (hk 0 cz)
def Sd104_64_oriC (zs : List Nat) : List Nat := capply dom_d104_64 Sd104_64_goalM (csel (ckeys Sd104_64_xsG Sd104_64_goalM zs) Sd104_64_netG) zs
def Sd104_64_ori (zs : List Nat) : List Nat := Sd104_64_oriP (Sd104_64_oriC zs)
theorem Sd104_64_ori_ok {u ys} (h : RunD dom_d104_64 Sd104_64_goalM u ys) : RunD dom_d104_64 Sd104_64_goalM u (Sd104_64_ori ys) :=
  pickMin_runD 0 (Sd104_64_oriC ys) (capply_runD (csel (ckeys Sd104_64_xsG Sd104_64_goalM ys) Sd104_64_netG) ys h) Sd104_64_symsG (Sd104_64_oriC ys) (hk 0 (Sd104_64_oriC ys)) Sd104_64_symsG_ok (capply_runD (csel (ckeys Sd104_64_xsG Sd104_64_goalM ys) Sd104_64_netG) ys h)
def Sd104_64_Z (s : Nat) := bar dom_d104_64 Sd104_64_goalM Sd104_64_pairsG Sd104_64_r1sG Sd104_64_r2sG Sd104_64_mpG Sd104_64_SD Sd104_64_SS Sd104_64_NN Sd104_64_htAt Sd104_64_idxH Sd104_64_ori 0 Sd104_64_pool6G Sd104_64_cutHitH s
theorem Sd104_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd104_64_Z 0 i = true := by omega
theorem Sd104_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd104_64_Z 1 i = true := by omega
theorem Sd104_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd104_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd104_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd104_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd104_64_Z 3) 1 0 = true)
theorem Sd104_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd104_64_NN s, Sd104_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd104_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd104_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd104_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd104_64_z3 i (Nat.zero_le i) hi
def Sd104_64_RootG (s : Nat) : Bool :=
  scr dom_d104_64 Sd104_64_goalM s Sd104_64_pool6G Sd104_64_xsM || Sd104_64_cutHit s (Sd104_64_ori Sd104_64_xsM) || found Sd104_64_SS Sd104_64_NN Sd104_64_idx s (Sd104_64_ori Sd104_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd104_64_rootChecked : span Sd104_64_RootG 1 3 = true := by decide +kernel
theorem Sd104_64_proper_failG : ∀ zs ∈ Sd104_64_xsM.sublists, zs ≠ Sd104_64_xsM → unorientedCov Sd104_64_pairsG zs = false := by decide +kernel
theorem Sd104_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d104_64 Sd104_64_goalM s Sd104_64_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd104_64_rootChecked s hmin (by omega)
  unfold Sd104_64_RootG at hr
  rw [scr_no Sd104_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd104_64_cutHit_sound hcut (Sd104_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd104_64_SD_eq (by decide +kernel) Sd104_64_ori_ok Sd104_64_cutHitH_sound Sd104_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd104_64_ori_ok h))
theorem Sd104_64_noCircuit : Lower dom_d104_64 roots_d104_64 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd104_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd104_64_proper_failG Sd104_64_noRunFull
theorem low_d104_64 : Lower dom_d104_64 roots_d104_64 goalT 4 := Sd104_64_noCircuit

def dom_d76_64 : Nat := (4222189076152335 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d76_64 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d76_64 : Lower dom_d104_64 roots_d104_64 (applyMoves isoMv_d76_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d104_64
theorem low_d76_64 : Lower dom_d76_64 roots_d76_64 goalT 4 :=
  lower_iso isoMv_d76_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d76_64

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd72_64_pairsG : List (Nat × Nat) := [(65, 67), (65, 81), (66, 67), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (70, 102), (80, 81), (80, 84), (80, 112), (82, 83), (82, 86), (82, 114), (96, 112), (97, 99), (97, 113), (98, 99), (98, 102), (98, 114), (100, 102), (100, 116), (101, 103), (101, 117)]
set_option maxRecDepth 100000 in
def Sd72_64_r1sG : List Nat := [65, 65, 66, 68, 69, 69, 70, 70, 70, 80, 80, 80, 82, 82, 82, 96, 97, 97, 98, 98, 98, 100, 100, 101, 101]
set_option maxRecDepth 100000 in
def Sd72_64_r2sG : List Nat := [67, 81, 67, 84, 71, 85, 71, 86, 102, 81, 84, 112, 83, 86, 114, 112, 99, 113, 99, 102, 114, 102, 116, 103, 117]
def Sd72_64_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd72_64_pool6G : List Nat := []
def Sd72_64_xsM : List Nat := roots_d72_64.map (· &&& dom_d72_64)
def Sd72_64_goalM : Nat := goalT &&& dom_d72_64
def Sd72_64_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd72_64_dictT : Nat → List Nat
  | 0 => [(876173328588 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 0), (67555025218437360 * 18446744073709551616 + 0), (71776119077928960 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 0), (1095216660735 * 18446744073709551616 + 0), (57421771435671756 * 18446744073709551616 + 0), (16711935 * 18446744073709551616 + 0), (71777149870080240 * 18446744073709551616 + 0), (71777214293606640 * 18446744073709551616 + 0)]
  | _ => []
def Sd72_64_wireAt (i : Nat) : Nat := (Sd72_64_dictT (i / 64)).getD (i % 64) 0
def Sd72_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd72_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 6, 2, 3, 4], [5, 1, 6, 2, 4], [7, 1, 6, 2, 3], [1, 6, 2, 3, 8, 4], [1, 6, 2, 3, 4, 9]]
  | _ => []
def Sd72_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 6, 2, 3, 4]]
  | _ => []
def Sd72_64_stT : Nat → Nat → List (List Nat)
  | 4 => Sd72_64_stT_L4
  | 5 => Sd72_64_stT_L5
  | 6 => Sd72_64_stT_L6
  | _ => fun _ => []
def Sd72_64_SS (s j : Nat) : List Nat := ((Sd72_64_stT s (j / 64)).getD (j % 64) []).map Sd72_64_wireAt
def Sd72_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd72_64_SS s j).map (fun w => (w, projBit Sd72_64_r1sG w, projBit Sd72_64_r2sG w))
theorem Sd72_64_SD_eq (s j : Nat) :
    Sd72_64_SD s j = (Sd72_64_SS s j).map (fun w => (w, projBit Sd72_64_r1sG w, projBit Sd72_64_r2sG w)) := rfl
def Sd72_64_htAt (s i : Nat) : Nat := hk 0 (Sd72_64_SS s i)
def Sd72_64_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd72_64_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd72_64_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 3, 4, 4, 5]
  | _ => []
def Sd72_64_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd72_64_btT : Nat → Nat → List Nat
  | 4 => Sd72_64_btT_L4
  | 5 => Sd72_64_btT_L5
  | 6 => Sd72_64_btT_L6
  | _ => fun _ => []
def Sd72_64_btAt (s b : Nat) : Nat := (Sd72_64_btT s (b / 64)).getD (b % 64) 0
def Sd72_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd72_64_htAt s) (Sd72_64_NN s) h1 4 (Sd72_64_btAt s (h1 % Sd72_64_BM s))
def Sd72_64_idx (s : Nat) (zs : List Nat) : Nat := Sd72_64_idxH s (hk 0 zs)
def Sd72_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (3, 0), (0, 0), (1, 0)]
  | _ => []
def Sd72_64_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd72_64_cpT_L4 : Nat → List Nat
  | 0 => [40858045382656, 44731587100672, 65072848109569, 66463099387906]
  | _ => []
def Sd72_64_cpT_L5 : Nat → List Nat
  | 0 => [13123812261890, 17097014902784, 22115043115011, 24910992703489, 10081711030274, 10867482624003, 6246404653058, 18976449757187, 4962059485187, 12709205639171, 6003726090242, 10354188746754, 16205846937602, 23519434768387, 5411619536896, 9505044496387, 18126299791362, 22051742089218, 7924865957890, 23755459854338]
  | _ => []
def Sd72_64_cpT : Nat → Nat → List Nat
  | 4 => Sd72_64_cpT_L4
  | 5 => Sd72_64_cpT_L5
  | _ => fun _ => []
def Sd72_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd72_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 5, 6, 6, 6, 8, 10, 13, 14, 18, 20]
  | _ => []
def Sd72_64_cbT : Nat → Nat → List Nat
  | 4 => Sd72_64_cbT_L4
  | 5 => Sd72_64_cbT_L5
  | _ => fun _ => []
def Sd72_64_cbAt (s b : Nat) : Nat := (Sd72_64_cbT s (b / 64)).getD (b % 64) 0
def Sd72_64_cpAt (s i : Nat) : Nat := (Sd72_64_cpT s (i / 64)).getD (i % 64) 0
def Sd72_64_cvAt (k : Nat) : Nat :=
  let e := (Sd72_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd72_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d73_64 roots_d73_64 5 s ws hint
  | 1 => checkCutEntry dom_d74_66 roots_d74_66 5 s ws hint
  | 2 => checkCutEntry dom_d104_64 roots_d104_64 4 s ws hint
  | 3 => checkCutEntry dom_d76_64 roots_d76_64 4 s ws hint
  | _ => false
def Sd72_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd72_64_cpAt s) (fun k => Sd72_64_checkCutByIdx s ws (Sd72_64_cvAt k)) (h1 / Sd72_64_CM s) 12
    (Sd72_64_cbAt s (h1 % Sd72_64_CM s)) (Sd72_64_cbAt s (h1 % Sd72_64_CM s + 1))
def Sd72_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd72_64_cutHitH s (hk 0 ws) ws
theorem Sd72_64_cutHitH_sound {u ys} (h : Sd72_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d72_64 Sd72_64_goalM u ys := by
  unfold Sd72_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd72_64_checkCutByIdx u ys (Sd72_64_cvAt k) = true := hk1
  unfold Sd72_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d104_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_64 _ hc
  · contradiction
theorem Sd72_64_cutHit_sound {u ys} (h : Sd72_64_cutHit u ys = true) : ¬ RunD dom_d72_64 Sd72_64_goalM u ys := Sd72_64_cutHitH_sound h
def Sd72_64_symsG : List (List (Nat × Nat)) := []
theorem Sd72_64_symsG_ok : Sd72_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d72_64 == dom_d72_64) && (applyMoves ms Sd72_64_goalM == Sd72_64_goalM)) = true := by decide +kernel
def Sd72_64_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd72_64_xsG : List Nat := [(67555025218437360 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 0)]
def Sd72_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd72_64_symsG cz (hk 0 cz)
def Sd72_64_oriC (zs : List Nat) : List Nat := capply dom_d72_64 Sd72_64_goalM (csel (ckeys Sd72_64_xsG Sd72_64_goalM zs) Sd72_64_netG) zs
def Sd72_64_ori (zs : List Nat) : List Nat := Sd72_64_oriP (Sd72_64_oriC zs)
theorem Sd72_64_ori_ok {u ys} (h : RunD dom_d72_64 Sd72_64_goalM u ys) : RunD dom_d72_64 Sd72_64_goalM u (Sd72_64_ori ys) :=
  pickMin_runD 0 (Sd72_64_oriC ys) (capply_runD (csel (ckeys Sd72_64_xsG Sd72_64_goalM ys) Sd72_64_netG) ys h) Sd72_64_symsG (Sd72_64_oriC ys) (hk 0 (Sd72_64_oriC ys)) Sd72_64_symsG_ok (capply_runD (csel (ckeys Sd72_64_xsG Sd72_64_goalM ys) Sd72_64_netG) ys h)
def Sd72_64_Z (s : Nat) := bar dom_d72_64 Sd72_64_goalM Sd72_64_pairsG Sd72_64_r1sG Sd72_64_r2sG Sd72_64_mpG Sd72_64_SD Sd72_64_SS Sd72_64_NN Sd72_64_htAt Sd72_64_idxH Sd72_64_ori 0 Sd72_64_pool6G Sd72_64_cutHitH s
theorem Sd72_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 0 i = true := by omega
theorem Sd72_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 1 i = true := by omega
theorem Sd72_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 2 i = true := by omega
theorem Sd72_64_z3 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_z4 : ∀ i, 0 ≤ i → i < 1 → Sd72_64_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd72_64_Z 4) 1 0 = true)
theorem Sd72_64_z5_0 : span (Sd72_64_Z 5) 4 0 = true := by decide +kernel
theorem Sd72_64_z5_1 : span (Sd72_64_Z 5) 1 4 = true := by decide +kernel
theorem Sd72_64_z5 : ∀ i, 0 ≤ i → i < 5 → Sd72_64_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd72_64_z5_0 i (by omega) (by omega) else span_ok Sd72_64_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd72_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd72_64_Z 6) 1 0 = true)
theorem Sd72_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd72_64_NN s, Sd72_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd72_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z6 i (Nat.zero_le i) hi
def Sd72_64_RootG (s : Nat) : Bool :=
  scr dom_d72_64 Sd72_64_goalM s Sd72_64_pool6G Sd72_64_xsM || Sd72_64_cutHit s (Sd72_64_ori Sd72_64_xsM) || found Sd72_64_SS Sd72_64_NN Sd72_64_idx s (Sd72_64_ori Sd72_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_rootChecked : span Sd72_64_RootG 3 4 = true := by decide +kernel
theorem Sd72_64_proper_failG : ∀ zs ∈ Sd72_64_xsM.sublists, zs ≠ Sd72_64_xsM → unorientedCov Sd72_64_pairsG zs = false := by decide +kernel
theorem Sd72_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d72_64 Sd72_64_goalM s Sd72_64_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd72_64_rootChecked s hmin (by omega)
  unfold Sd72_64_RootG at hr
  rw [scr_no Sd72_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd72_64_cutHit_sound hcut (Sd72_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd72_64_SD_eq (by decide +kernel) Sd72_64_ori_ok Sd72_64_cutHitH_sound Sd72_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd72_64_ori_ok h))
theorem Sd72_64_noCircuit : Lower dom_d72_64 roots_d72_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd72_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd72_64_proper_failG Sd72_64_noRunFull
theorem low_d72_64 : Lower dom_d72_64 roots_d72_64 goalT 7 := Sd72_64_noCircuit

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71777214294589695 * 18446744073709551616 + 0), 3, 67)] (by decide +kernel) (by decide +kernel) low_d72_64

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 0), 64, 72)] (by decide +kernel) (by decide +kernel) low_d72_64

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 100, 102)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((45036683478958240 * 18446744073709551616 + 45036683478958240), 70, 71)] (by decide +kernel) (by decide +kernel) low_d13_4

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590478557252 * 18446744073709551616 + 19140590478557252), 100, 102)] (by decide +kernel) (by decide +kernel) low_d11_2

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_1 : List (Nat × Nat) := [(12297829382473034410, 63), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d7_1 : Lower dom_d104_64 roots_d104_64 (applyMoves isoMv_d7_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d104_64
theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 4 :=
  lower_iso isoMv_d7_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_1

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 41, 45)] (by decide +kernel) (by decide +kernel) low_d7_1

def dom_d13_1 : Nat := (2814792717434890 * 18446744073709551616 + 2814792717434890)
set_option maxRecDepth 100000 in
def roots_d13_1 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d13_1 : List (Nat × Nat) := [(12297829382473034410, 63), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d13_1 : Lower dom_d104_64 roots_d104_64 (applyMoves isoMv_d13_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d104_64
theorem low_d13_1 : Lower dom_d13_1 roots_d13_1 goalT 4 :=
  lower_iso isoMv_d13_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d13_1

def dom_d21_5 : Nat := (176609055252640 * 18446744073709551616 + 176609055252640)
set_option maxRecDepth 100000 in
def roots_d21_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd21_5_pairsG : List (Nat × Nat) := [(7, 71), (13, 45), (13, 77), (15, 47), (15, 79), (37, 45), (39, 47), (39, 103), (69, 71), (69, 77), (101, 103), (101, 109)]
set_option maxRecDepth 100000 in
def Sd21_5_r1sG : List Nat := [7, 13, 13, 15, 15, 37, 39, 39, 69, 69, 101, 101]
set_option maxRecDepth 100000 in
def Sd21_5_r2sG : List Nat := [71, 45, 77, 47, 79, 45, 47, 103, 71, 77, 103, 109]
def Sd21_5_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd21_5_pool6G : List Nat := []
def Sd21_5_xsM : List Nat := roots_d21_5.map (· &&& dom_d21_5)
def Sd21_5_goalM : Nat := goalT &&& dom_d21_5
def Sd21_5_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd21_5_dictT : Nat → List Nat
  | 0 => [(141287244202112 * 18446744073709551616 + 141287244202112), (175921860485120 * 18446744073709551616 + 175921860485120), (176609055211520 * 18446744073709551616 + 176609055211520), (176609055252640 * 18446744073709551616 + 0)]
  | _ => []
def Sd21_5_wireAt (i : Nat) : Nat := (Sd21_5_dictT (i / 64)).getD (i % 64) 0
def Sd21_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd21_5_stT : Nat → Nat → List (List Nat)
  | 3 => Sd21_5_stT_L3
  | _ => fun _ => []
def Sd21_5_SS (s j : Nat) : List Nat := ((Sd21_5_stT s (j / 64)).getD (j % 64) []).map Sd21_5_wireAt
def Sd21_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd21_5_SS s j).map (fun w => (w, projBit Sd21_5_r1sG w, projBit Sd21_5_r2sG w))
theorem Sd21_5_SD_eq (s j : Nat) :
    Sd21_5_SD s j = (Sd21_5_SS s j).map (fun w => (w, projBit Sd21_5_r1sG w, projBit Sd21_5_r2sG w)) := rfl
def Sd21_5_htAt (s i : Nat) : Nat := hk 0 (Sd21_5_SS s i)
def Sd21_5_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd21_5_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd21_5_btT : Nat → Nat → List Nat
  | 3 => Sd21_5_btT_L3
  | _ => fun _ => []
def Sd21_5_btAt (s b : Nat) : Nat := (Sd21_5_btT s (b / 64)).getD (b % 64) 0
def Sd21_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd21_5_htAt s) (Sd21_5_NN s) h1 4 (Sd21_5_btAt s (h1 % Sd21_5_BM s))
def Sd21_5_idx (s : Nat) (zs : List Nat) : Nat := Sd21_5_idxH s (hk 0 zs)
def Sd21_5_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd21_5_CM : Nat → Nat
  | _ => 1
def Sd21_5_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_5_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_5_cbAt (s b : Nat) : Nat := (Sd21_5_cbT s (b / 64)).getD (b % 64) 0
def Sd21_5_cpAt (s i : Nat) : Nat := (Sd21_5_cpT s (i / 64)).getD (i % 64) 0
def Sd21_5_cvAt (k : Nat) : Nat :=
  let e := (Sd21_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd21_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd21_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd21_5_cpAt s) (fun k => Sd21_5_checkCutByIdx s ws (Sd21_5_cvAt k)) (h1 / Sd21_5_CM s) 12
    (Sd21_5_cbAt s (h1 % Sd21_5_CM s)) (Sd21_5_cbAt s (h1 % Sd21_5_CM s + 1))
def Sd21_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd21_5_cutHitH s (hk 0 ws) ws
theorem Sd21_5_cutHitH_sound {u ys} (h : Sd21_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d21_5 Sd21_5_goalM u ys := by
  unfold Sd21_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd21_5_checkCutByIdx u ys (Sd21_5_cvAt k) = true := hk1
  unfold Sd21_5_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd21_5_cutHit_sound {u ys} (h : Sd21_5_cutHit u ys = true) : ¬ RunD dom_d21_5 Sd21_5_goalM u ys := Sd21_5_cutHitH_sound h
def Sd21_5_symsG : List (List (Nat × Nat)) := [[((3435973836 * 18446744073709551616 + 3435973836), 30), (18374966859414961920, 56)]]
theorem Sd21_5_symsG_ok : Sd21_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d21_5 == dom_d21_5) && (applyMoves ms Sd21_5_goalM == Sd21_5_goalM)) = true := by decide +kernel
def Sd21_5_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd21_5_xsG : List Nat := []
def Sd21_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd21_5_symsG cz (hk 0 cz)
def Sd21_5_oriC (zs : List Nat) : List Nat := capply dom_d21_5 Sd21_5_goalM (csel (ckeys Sd21_5_xsG Sd21_5_goalM zs) Sd21_5_netG) zs
def Sd21_5_ori (zs : List Nat) : List Nat := Sd21_5_oriP (Sd21_5_oriC zs)
theorem Sd21_5_ori_ok {u ys} (h : RunD dom_d21_5 Sd21_5_goalM u ys) : RunD dom_d21_5 Sd21_5_goalM u (Sd21_5_ori ys) :=
  pickMin_runD 0 (Sd21_5_oriC ys) (capply_runD (csel (ckeys Sd21_5_xsG Sd21_5_goalM ys) Sd21_5_netG) ys h) Sd21_5_symsG (Sd21_5_oriC ys) (hk 0 (Sd21_5_oriC ys)) Sd21_5_symsG_ok (capply_runD (csel (ckeys Sd21_5_xsG Sd21_5_goalM ys) Sd21_5_netG) ys h)
def Sd21_5_Z (s : Nat) := bar dom_d21_5 Sd21_5_goalM Sd21_5_pairsG Sd21_5_r1sG Sd21_5_r2sG Sd21_5_mpG Sd21_5_SD Sd21_5_SS Sd21_5_NN Sd21_5_htAt Sd21_5_idxH Sd21_5_ori 0 Sd21_5_pool6G Sd21_5_cutHitH s
theorem Sd21_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd21_5_Z 0 i = true := by omega
theorem Sd21_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd21_5_Z 1 i = true := by omega
theorem Sd21_5_z2 : ∀ i, 0 ≤ i → i < 0 → Sd21_5_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd21_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd21_5_Z 3) 1 0 = true)
theorem Sd21_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd21_5_NN s, Sd21_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd21_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_5_z3 i (Nat.zero_le i) hi
def Sd21_5_RootG (s : Nat) : Bool :=
  scr dom_d21_5 Sd21_5_goalM s Sd21_5_pool6G Sd21_5_xsM || Sd21_5_cutHit s (Sd21_5_ori Sd21_5_xsM) || found Sd21_5_SS Sd21_5_NN Sd21_5_idx s (Sd21_5_ori Sd21_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_5_rootChecked : span Sd21_5_RootG 1 3 = true := by decide +kernel
theorem Sd21_5_proper_failG : ∀ zs ∈ Sd21_5_xsM.sublists, zs ≠ Sd21_5_xsM → unorientedCov Sd21_5_pairsG zs = false := by decide +kernel
theorem Sd21_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d21_5 Sd21_5_goalM s Sd21_5_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd21_5_rootChecked s hmin (by omega)
  unfold Sd21_5_RootG at hr
  rw [scr_no Sd21_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd21_5_cutHit_sound hcut (Sd21_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd21_5_SD_eq (by decide +kernel) Sd21_5_ori_ok Sd21_5_cutHitH_sound Sd21_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd21_5_ori_ok h))
theorem Sd21_5_noCircuit : Lower dom_d21_5 roots_d21_5 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd21_5_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd21_5_proper_failG Sd21_5_noRunFull
theorem low_d21_5 : Lower dom_d21_5 roots_d21_5 goalT 4 := Sd21_5_noCircuit

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((176609055252640 * 18446744073709551616 + 176609055252640), 41, 45)] (by decide +kernel) (by decide +kernel) low_d21_5

def dom_d13_5 : Nat := (45036683478958240 * 18446744073709551616 + 45036683478958240)
set_option maxRecDepth 100000 in
def roots_d13_5 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d13_5 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d13_5 : Lower dom_d21_5 roots_d21_5 (applyMoves isoMv_d13_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_5
theorem low_d13_5 : Lower dom_d13_5 roots_d13_5 goalT 4 :=
  lower_iso isoMv_d13_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d13_5

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11529390970613309440 * 18446744073709551616 + 11529390970613309440), 37, 45)] (by decide +kernel) (by decide +kernel) low_d13_5

def dom_d49_33 : Nat := (187647121162240 * 18446744073709551616 + 187647121162240)
set_option maxRecDepth 100000 in
def roots_d49_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d49_33 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d49_33 : Lower dom_d21_5 roots_d21_5 (applyMoves isoMv_d49_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_5
theorem low_d49_33 : Lower dom_d49_33 roots_d49_33 goalT 4 :=
  lower_iso isoMv_d49_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d49_33

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641732488560640 * 18446744073709551616 + 12297641732488560640), 33, 49)] (by decide +kernel) (by decide +kernel) low_d49_33

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(3, 67), (7, 71), (9, 73), (11, 75), (13, 45), (13, 77), (15, 47), (15, 79), (17, 49), (17, 81), (19, 51), (19, 83), (21, 53), (21, 85), (23, 55), (23, 87), (25, 57), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (33, 49), (35, 51), (35, 99), (37, 45), (37, 53), (39, 47), (39, 55), (39, 103), (41, 45), (41, 57), (41, 105), (43, 47), (43, 59), (43, 107), (65, 67), (65, 73), (65, 81), (69, 71), (69, 77), (69, 85), (97, 99), (97, 105), (97, 113), (101, 103), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [3, 7, 9, 11, 13, 13, 15, 15, 17, 17, 19, 19, 21, 21, 23, 23, 25, 25, 27, 27, 29, 29, 31, 31, 33, 35, 35, 37, 37, 39, 39, 39, 41, 41, 41, 43, 43, 43, 65, 65, 65, 69, 69, 69, 97, 97, 97, 101, 101, 101]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [67, 71, 73, 75, 45, 77, 47, 79, 49, 81, 51, 83, 53, 85, 55, 87, 57, 89, 59, 91, 61, 93, 63, 95, 49, 51, 99, 45, 53, 47, 55, 103, 45, 57, 105, 47, 59, 107, 67, 73, 81, 71, 77, 85, 99, 105, 113, 103, 109, 117]
def Sd1_1_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 6 => Sd1_1_stT_L6
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 6 => Sd1_1_btT_L6
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0), (4, 0), (3, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 5 => 6
  | _ => 1
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [2782196137985, 26512531718146, 3578782679040, 15653337759745, 19469583122436, 9858014511106, 1344172916736, 11458813755395, 18018241216513, 30154356424704]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 5 => Sd1_1_cpT_L5
  | _ => fun _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 6, 9, 10]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 5 => Sd1_1_cbT_L5
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 1 => checkCutEntry dom_d13_1 roots_d13_1 4 s ws hint
  | 2 => checkCutEntry dom_d17_1 roots_d17_1 5 s ws hint
  | 3 => checkCutEntry dom_d5_5 roots_d5_5 5 s ws hint
  | 4 => checkCutEntry dom_d33_33 roots_d33_33 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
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
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 4 i = true := by omega
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 6) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 2 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 7 := Sd1_1_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_0_pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (16, 48), (20, 52), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 48), (36, 44), (36, 52), (40, 44), (40, 56), (40, 104), (64, 72), (68, 76), (68, 84), (80, 84), (80, 88), (80, 112), (96, 104), (96, 112), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd3_0_r1sG : List Nat := [8, 12, 12, 16, 20, 20, 24, 24, 28, 28, 32, 36, 36, 40, 40, 40, 64, 68, 68, 80, 80, 80, 96, 96, 100, 100]
set_option maxRecDepth 100000 in
def Sd3_0_r2sG : List Nat := [72, 44, 76, 48, 52, 84, 56, 88, 60, 92, 48, 44, 52, 44, 56, 104, 72, 76, 84, 84, 88, 112, 104, 112, 108, 116]
def Sd3_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd3_0_pool6G : List Nat := []
def Sd3_0_xsM : List Nat := roots_d3_0.map (· &&& dom_d3_0)
def Sd3_0_goalM : Nat := goalT &&& dom_d3_0
def Sd3_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 13
  | 5 => 13
  | 6 => 1
  | _ => 0
def Sd3_0_dictT : Nat → List Nat
  | 0 => [(1224997790627664128 * 18446744073709551616 + 1152939097061330944), (1229764173535182848 * 18446744073709551616 + 1229764173535182848), (1229782938230460432 * 18446744073709551616 + 1229782937960972288), (1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1229501458975559952 * 18446744073709551616 + 0), (1229782937960972288 * 18446744073709551616 + 1229782937960972288), (1224997790627664128 * 18446744073709551616 + 1224997790627664128), (1229782938247303441 * 18446744073709551616 + 1157442765409226768), (1157442765409222656 * 18446744073709551616 + 1157442765409222656), (1229764173248856064 * 18446744073709551616 + 1229764173248856064), (1229782938247303441 * 18446744073709551616 + 0), (1229500359463931920 * 18446744073709551616 + 1229500359463931920), (1229782865232859392 * 18446744073709551616 + 1229782865232859392), (1157442765409226768 * 18446744073709551616 + 1157442765409226768), (1224997790627664128 * 18446744073709551616 + 0), (1229782938247303441 * 18446744073709551616 + 1224997790627664128), (1229782937960972288 * 18446744073709551616 + 0), (1229782938247303441 * 18446744073709551616 + 1229782937960972288), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1229782938246189312 * 18446744073709551616 + 1229782938246189312), (1229501458975559952 * 18446744073709551616 + 1157442765409226768), (1157425104503701504 * 18446744073709551616 + 1157425104503701504), (1229781834440708112 * 18446744073709551616 + 1229781834440708112), (1157442765409226768 * 18446744073709551616 + 1152939097061330944), (1229782938246189312 * 18446744073709551616 + 1229782937960972288), (1157442696689750016 * 18446744073709551616 + 1157442696689750016), (1229782864946528256 * 18446744073709551616 + 1229782864946528256), (1229764173518340096 * 18446744073709551616 + 1229764173518340096), (1229501458975559952 * 18446744073709551616 + 1229501458975559952), 1229782938247303441, (72340172838076673 * 18446744073709551616 + 72340172838076673), (1157442765139738624 * 18446744073709551616 + 1157442765139738624), (1229764173535182848 * 18446744073709551616 + 0), (4785147619639313 * 18446744073709551616 + 4785147619639313)]
  | _ => []
def Sd3_0_wireAt (i : Nat) : Nat := (Sd3_0_dictT (i / 64)).getD (i % 64) 0
def Sd3_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd3_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 1, 5], [6, 1, 2, 7], [8, 6, 9, 10], [11, 12, 5, 10]]
  | _ => []
def Sd3_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[13, 14, 1, 5, 15], [13, 6, 1, 5, 10], [13, 6, 1, 16, 17], [13, 18, 1, 19, 10], [6, 20, 1, 5, 10], [21, 6, 22, 5, 10], [23, 6, 1, 5, 10], [6, 11, 1, 5, 10], [13, 6, 1, 24, 10], [25, 6, 1, 5, 10], [13, 6, 1, 26, 10], [13, 6, 1, 2, 10], [13, 6, 27, 5, 10]]
  | _ => []
def Sd3_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[13, 6, 1, 5, 19, 10], [13, 6, 1, 5, 10], [13, 6, 28, 1, 5, 10], [13, 6, 1, 16, 5, 10], [29, 13, 6, 1, 5, 10], [30, 6, 1, 5, 10], [13, 6, 1, 5, 10, 15], [30, 13, 6, 1, 5, 10], [31, 13, 6, 1, 5, 10], [13, 6, 32, 1, 5, 10], [13, 6, 1, 5, 10, 17], [33, 13, 1, 5, 10], [13, 14, 6, 1, 5, 10]]
  | _ => []
def Sd3_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[13, 6, 1, 5, 10]]
  | _ => []
def Sd3_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd3_0_stT_L2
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
  | 2 => 2
  | 3 => 7
  | 4 => 20
  | 5 => 20
  | 6 => 2
  | _ => 1
def Sd3_0_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_0_btT_L3 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 4, 4, 4]
  | _ => []
def Sd3_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 3, 4, 5, 6, 6, 7, 8, 9, 10, 10, 11, 11, 11, 12, 13]
  | _ => []
def Sd3_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 9, 12, 12, 12]
  | _ => []
def Sd3_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_0_btT : Nat → Nat → List Nat
  | 2 => Sd3_0_btT_L2
  | 3 => Sd3_0_btT_L3
  | 4 => Sd3_0_btT_L4
  | 5 => Sd3_0_btT_L5
  | 6 => Sd3_0_btT_L6
  | _ => fun _ => []
def Sd3_0_btAt (s b : Nat) : Nat := (Sd3_0_btT s (b / 64)).getD (b % 64) 0
def Sd3_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_0_htAt s) (Sd3_0_NN s) h1 4 (Sd3_0_btAt s (h1 % Sd3_0_BM s))
def Sd3_0_idx (s : Nat) (zs : List Nat) : Nat := Sd3_0_idxH s (hk 0 zs)
def Sd3_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd3_0_CM : Nat → Nat
  | _ => 1
def Sd3_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd3_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd3_0_cbAt (s b : Nat) : Nat := (Sd3_0_cbT s (b / 64)).getD (b % 64) 0
def Sd3_0_cpAt (s i : Nat) : Nat := (Sd3_0_cpT s (i / 64)).getD (i % 64) 0
def Sd3_0_cvAt (k : Nat) : Nat :=
  let e := (Sd3_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem Sd3_0_cutHit_sound {u ys} (h : Sd3_0_cutHit u ys = true) : ¬ RunD dom_d3_0 Sd3_0_goalM u ys := Sd3_0_cutHitH_sound h
def Sd3_0_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)], [((4278255360 * 18446744073709551616 + 4278255360), 24), (18446462603027742720, 48)], [(18374966859414961920, 56), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd3_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd3_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_0_z3 : ∀ i, 0 ≤ i → i < 4 → Sd3_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd3_0_Z 3) 4 0 = true)
theorem Sd3_0_z4_0 : span (Sd3_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd3_0_z4_1 : span (Sd3_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd3_0_z4_2 : span (Sd3_0_Z 4) 4 8 = true := by decide +kernel
theorem Sd3_0_z4_3 : span (Sd3_0_Z 4) 1 12 = true := by decide +kernel
theorem Sd3_0_z4 : ∀ i, 0 ≤ i → i < 13 → Sd3_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd3_0_z4_0 i (by omega) (by omega) else span_ok Sd3_0_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd3_0_z4_2 i (by omega) (by omega) else span_ok Sd3_0_z4_3 i (by omega) (by omega)))
theorem Sd3_0_z5_0 : span (Sd3_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_0_z5_1 : span (Sd3_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd3_0_z5_2 : span (Sd3_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd3_0_z5_3 : span (Sd3_0_Z 5) 1 12 = true := by decide +kernel
theorem Sd3_0_z5 : ∀ i, 0 ≤ i → i < 13 → Sd3_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd3_0_z5_0 i (by omega) (by omega) else span_ok Sd3_0_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd3_0_z5_2 i (by omega) (by omega) else span_ok Sd3_0_z5_3 i (by omega) (by omega)))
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
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 80, 81)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 100, 102)] (by decide +kernel) (by decide +kernel) low_d23_6

def dom_d20_4 : Nat := (264913582878960 * 18446744073709551616 + 264913582878960)
set_option maxRecDepth 100000 in
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((176609055252640 * 18446744073709551616 + 176609055252640), 70, 71)] (by decide +kernel) (by decide +kernel) low_d21_4

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 100, 102)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d32_32 : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
set_option maxRecDepth 100000 in
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 12297829379609722880), 98, 99)] (by decide +kernel) (by decide +kernel) low_d33_32

def dom_d49_32 : Nat := (93823560581120 * 18446744073709551616 + 93823560581120)
set_option maxRecDepth 100000 in
def roots_d49_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_32 : Lower dom_d49_32 roots_d49_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848464896 * 18446744073709551616 + 75058848464896), 100, 102)] (by decide +kernel) (by decide +kernel) low_d51_34

def dom_d48_32 : Nat := (281470681743360 * 18446744073709551616 + 281470681743360)
set_option maxRecDepth 100000 in
def roots_d48_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d48_32 : Lower dom_d48_32 roots_d48_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((187647121162240 * 18446744073709551616 + 187647121162240), 98, 99)] (by decide +kernel) (by decide +kernel) low_d49_32

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 578721382704613384), 65, 67)] (by decide +kernel) (by decide +kernel) low_d7_1

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728380766730 * 18446744073709551616 + 723401728380766730), 66, 67)] (by decide +kernel) (by decide +kernel) low_d5_1

def dom_d12_0 : Nat := (4222189076152335 * 18446744073709551616 + 4222189076152335)
set_option maxRecDepth 100000 in
def roots_d12_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_0 : Lower dom_d12_0 roots_d12_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2814792717434890 * 18446744073709551616 + 2814792717434890), 66, 67)] (by decide +kernel) (by decide +kernel) low_d13_1

def dom_d40_0 : Nat := (16711935 * 18446744073709551616 + 16711935)
set_option maxRecDepth 100000 in
def roots_d40_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_0 : Lower dom_d40_0 roots_d40_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((16711935 * 18446744073709551616 + 0), 3, 67)] (by decide +kernel) (by decide +kernel) low_d104_64

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4278255360 * 18446744073709551616 + 4278255360), 64, 72)] (by decide +kernel) (by decide +kernel) low_d40_0

def dom_d66_66 : Nat := (14757395258967641292 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_66 : Lower dom_d66_66 roots_d66_66 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 0), 66, 67)] (by decide +kernel) (by decide +kernel) low_d67_66

def dom_d96_64 : Nat := (4294967295 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d96_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d96_64 : Lower dom_d96_64 roots_d96_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4278255360 * 18446744073709551616 + 0), 64, 72)] (by decide +kernel) (by decide +kernel) low_d104_64

def dom_d6_0 : Nat := (217020518514230019 * 18446744073709551616 + 217020518514230019)
set_option maxRecDepth 100000 in
def roots_d6_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_0 : Lower dom_d6_0 roots_d6_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144680345676153346 * 18446744073709551616 + 144680345676153346), 80, 81)] (by decide +kernel) (by decide +kernel) low_d7_1

def dom_d68_64 : Nat := (1085102592571150095 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_64 : Lower dom_d68_64 roots_d68_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1080880403494997760 * 18446744073709551616 + 0), 64, 72)] (by decide +kernel) (by decide +kernel) low_d76_64

def dom_d63_20 : Nat := (1048576 * 18446744073709551616 + 1048576)
set_option maxRecDepth 100000 in
def roots_d63_20 : List Nat := [xs256.getD 6 0]

theorem low_d63_20 : Lower dom_d63_20 roots_d63_20 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d47_4 : Nat := (1048592 * 18446744073709551616 + 1048592)
set_option maxRecDepth 100000 in
def roots_d47_4 : List Nat := [xs256.getD 4 0, xs256.getD 6 0]

theorem low_d47_4 : Lower dom_d47_4 roots_d47_4 goalT 1 := lower_base (by decide +kernel)

def dom_d39_4 : Nat := (269488144 * 18446744073709551616 + 269488144)
set_option maxRecDepth 100000 in
def roots_d39_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d39_4 : Lower dom_d39_4 roots_d39_4 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((268439552 * 18446744073709551616 + 268439552), 68, 76)] (by decide +kernel) (by decide +kernel) low_d47_4

def dom_d36_4 : Nat := (4042322160 * 18446744073709551616 + 4042322160)
set_option maxRecDepth 100000 in
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2694881440 * 18446744073709551616 + 2694881440), 70, 71), ((3233857728 * 18446744073709551616 + 3233857728), 69, 71)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848482372 * 18446744073709551616 + 75058848482372), 100, 102)] (by decide +kernel) (by decide +kernel) low_d19_2

def dom_d111_68 : Nat := (1048592 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_68 : List Nat := [xs256.getD 4 0]

theorem low_d111_68 : Lower dom_d111_68 roots_d111_68 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d103_68 : Nat := (269488144 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d103_68 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

theorem low_d103_68 : Lower dom_d103_68 roots_d103_68 goalT 1 := lower_base (by decide +kernel)

def dom_d69_68 : Nat := (5787213827046133840 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_68 : Lower dom_d69_68 roots_d69_68 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 0), 100, 102), ((5787213825698693120 * 18446744073709551616 + 0), 70, 102)] (by decide +kernel) (by decide +kernel) low_d103_68

def dom_d68_68 : Nat := (17361641481138401520 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_68 : Lower dom_d68_68 roots_d68_68 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 0), 70, 71)] (by decide +kernel) (by decide +kernel) low_d69_68

def dom_d111_36 : Nat := 4503668346847232
set_option maxRecDepth 100000 in
def roots_d111_36 : List Nat := [xs256.getD 4 0]

theorem low_d111_36 : Lower dom_d111_36 roots_d111_36 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d103_36 : Nat := 1157442765139738624
set_option maxRecDepth 100000 in
def roots_d103_36 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

theorem low_d103_36 : Lower dom_d103_36 roots_d103_36 goalT 1 := lower_base (by decide +kernel)

def dom_d37_36 : Nat := (5787213825698693120 * 18446744073709551616 + 5787213825698693120)
set_option maxRecDepth 100000 in
def roots_d37_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_36 : Lower dom_d37_36 roots_d37_36 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771060558954496 * 18446744073709551616 + 4629771060558954496), 100, 102), ((5787213825698693120 * 18446744073709551616 + 0), 38, 102)] (by decide +kernel) (by decide +kernel) low_d103_36

def dom_d63_8 : Nat := (256 * 18446744073709551616 + 256)
set_option maxRecDepth 100000 in
def roots_d63_8 : List Nat := [xs256.getD 6 0]

theorem low_d63_8 : Lower dom_d63_8 roots_d63_8 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d55_0 : Nat := (257 * 18446744073709551616 + 257)
set_option maxRecDepth 100000 in
def roots_d55_0 : List Nat := [xs256.getD 3 0, xs256.getD 6 0]

theorem low_d55_0 : Lower dom_d55_0 roots_d55_0 goalT 1 := lower_base (by decide +kernel)

def dom_d36_0 : Nat := (252645135 * 18446744073709551616 + 252645135)
set_option maxRecDepth 100000 in
def roots_d36_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_0 : Lower dom_d36_0 roots_d36_0 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((168430090 * 18446744073709551616 + 168430090), 66, 67), ((202116108 * 18446744073709551616 + 202116108), 65, 67), ((252641280 * 18446744073709551616 + 252641280), 65, 81)] (by decide +kernel) (by decide +kernel) low_d55_0

def dom_d63_38 : Nat := (274877906944 * 18446744073709551616 + 274877906944)
set_option maxRecDepth 100000 in
def roots_d63_38 : List Nat := [xs256.getD 6 0]

theorem low_d63_38 : Lower dom_d63_38 roots_d63_38 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_6 : Nat := (274877907008 * 18446744073709551616 + 274877907008)
set_option maxRecDepth 100000 in
def roots_d31_6 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_6 : Lower dom_d31_6 roots_d31_6 goalT 1 := lower_base (by decide +kernel)

def dom_d27_2 : Nat := (292057776196 * 18446744073709551616 + 292057776196)
set_option maxRecDepth 100000 in
def roots_d27_2 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d27_2 : Lower dom_d27_2 roots_d27_2 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((274877907008 * 18446744073709551616 + 274877907008), 98, 102)] (by decide +kernel) (by decide +kernel) low_d31_6

def dom_d25_0 : Nat := (365072220245 * 18446744073709551616 + 365072220245)
set_option maxRecDepth 100000 in
def roots_d25_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_0 : Lower dom_d25_0 roots_d25_0 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((292057776196 * 18446744073709551616 + 292057776196), 100, 102)] (by decide +kernel) (by decide +kernel) low_d27_2

def dom_d24_0 : Nat := (1095216660735 * 18446744073709551616 + 1095216660735)
set_option maxRecDepth 100000 in
def roots_d24_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_0 : Lower dom_d24_0 roots_d24_0 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((730144440490 * 18446744073709551616 + 730144440490), 66, 67)] (by decide +kernel) (by decide +kernel) low_d25_0

def dom_d18_2 : Nat := (225176545447116 * 18446744073709551616 + 225176545447116)
set_option maxRecDepth 100000 in
def roots_d18_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_2 : Lower dom_d18_2 roots_d18_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((150117696964744 * 18446744073709551616 + 150117696964744), 66, 67)] (by decide +kernel) (by decide +kernel) low_d19_2

def dom_d111_96 : Nat := (281479271677952 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_96 : List Nat := [xs256.getD 4 0]

theorem low_d111_96 : Lower dom_d111_96 roots_d111_96 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d103_96 : Nat := (72340172821233664 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d103_96 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

theorem low_d103_96 : Lower dom_d103_96 roots_d103_96 goalT 1 := lower_base (by decide +kernel)

def dom_d97_96 : Nat := (6148914689804861440 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_96 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_96 : Lower dom_d97_96 roots_d97_96 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 0), 100, 102), ((5787213825698693120 * 18446744073709551616 + 0), 98, 102)] (by decide +kernel) (by decide +kernel) low_d103_96

def dom_d96_96 : Nat := (18446744069414584320 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d96_96 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d96_96 : Lower dom_d96_96 roots_d96_96 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 0), 98, 99)] (by decide +kernel) (by decide +kernel) low_d97_96

def dom_d43_0 : Nat := (1114129 * 18446744073709551616 + 1114129)
set_option maxRecDepth 100000 in
def roots_d43_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d43_0 : Lower dom_d43_0 roots_d43_0 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1048592 * 18446744073709551616 + 1048592), 80, 84)] (by decide +kernel) (by decide +kernel) low_d47_4

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(3, 67), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (20, 52), (21, 53), (22, 54), (32, 48), (33, 49), (34, 50), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (64, 72), (65, 67), (65, 73), (66, 67), (66, 74), (68, 76), (69, 71), (69, 77), (70, 71), (70, 78), (80, 81), (80, 84), (80, 88), (82, 83), (82, 86), (82, 90), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [3, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 20, 21, 22, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 64, 65, 65, 66, 66, 68, 69, 69, 70, 70, 80, 80, 80, 82, 82, 82, 97, 98, 98, 100, 101]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [67, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 49, 81, 50, 51, 52, 53, 54, 48, 49, 50, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 72, 67, 73, 67, 74, 76, 71, 77, 71, 78, 81, 84, 88, 83, 86, 90, 99, 99, 102, 102, 103]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [71886215333969, 24318309059926, 107801082153288, 28682283135026, 71898410280496, 108036787941426, 45213597846601, 43040541260849, 30941585105748, 24324099618354, 34197187145832, 18846571377458, 40983306328148, 41876454715952, 14427301440076, 106735328125746, 44083782119016, 88070004764748, 47378259527753, 110084763566956, 105631086687600, 44096953731656, 111237006898733, 74887304595284, 16922694281036, 32319984652597]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 18
  | 6 => 53
  | 7 => 172
  | 8 => 165
  | 9 => 25
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18442520853841248000 * 18446744073709551616 + 18442520853841248000), (18446744052234387370 * 18446744073709551616 + 18446727512315658240), (18446738553244920490 * 18446744073709551616 + 18446738553244920490), (18446744073709551615 * 18446744073709551616 + 18446727512315658240), (17361641481138339840 * 18446744073709551616 + 17361641481138339840), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446743708631760810 * 18446744073709551616 + 18446462598732840960), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18445336462597226376 * 18446744073709551616 + 18445335603603767040), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0), (18445336333753450410 * 18446744073709551616 + 0), (18446727512315658240 * 18446744073709551616 + 18446727512315658240), (18445336677350834090 * 18446744073709551616 + 17361641481138339840), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (16561393893375 * 18446744073709551616 + 16561393893375), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (18446727516610621680 * 18446744073709551616 + 18446727516610621680), 18446744073709551615, (18445336333753450410 * 18446744073709551616 + 18445336333753450410), (18085043208171727530 * 18446744073709551616 + 18085043208171727530), (18446462602775101440 * 18446744073709551616 + 18446462602775101440), (18446744073709551615 * 18446744073709551616 + 17361641477096079360), (18446742978492890880 * 18446744073709551616 + 18446742978492890880), (18085043208171727530 * 18446744073709551616 + 0), (18431262713759465352 * 18446744073709551616 + 18374966859414961920), (18084988017841965192 * 18446744073709551616 + 18084767256522915840), (18422818335611355050 * 18446744073709551616 + 0), (4223219868303615 * 18446744073709551616 + 4223219868303615), (18085043209519147690 * 18446744073709551616 + 18085043209519147690), (18446744073709551615 * 18446744073709551616 + 17361641481138339840), (18446683364346792072 * 18446744073709551616 + 18446462603027742720), (18446744073709486080 * 18446744073709551616 + 18446744073709486080), (14757395258967641292 * 18446744073709551616 + 0), (18446650248717314730 * 18446744073709551616 + 18446650248717314730), (18446687779573189836 * 18446744073709551616 + 18446462603027742720), (18446744073456906480 * 18446744073709551616 + 18446744073456906480), (14468034566537382024 * 18446744073709551616 + 0), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (1095216660735 * 18446744073709551616 + 1095216660735), (18446742978476179200 * 18446744073709551616 + 18446742978476179200), (1085102596613472255 * 18446744073709551616 + 1085102596613472255), (18446727516610560000 * 18446744073709551616 + 18446727516610560000), (18446743708631760810 * 18446744073709551616 + 0), (225176545447116 * 18446744073709551616 + 225176545447116), (281470681808895 * 18446744073709551616 + 281470681808895), (18084954904991541930 * 18446744073709551616 + 18084954904991541930), (1085102596360827120 * 18446744073709551616 + 1085102596360827120), (1085102592571211775 * 18446744073709551616 + 1085102592571211775), (4294967295 * 18446744073709551616 + 4294967295), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (18422818335611355050 * 18446744073709551616 + 18422818335611355050), (18446727516357980400 * 18446744073709551616 + 18446727516357980400), (71777214294589695 * 18446744073709551616 + 71777214294589695), (1085102596613472255 * 18446744073709551616 + 0), (18446727516357980400 * 18446744073709551616 + 18446462598732840960), (1095233372415 * 18446744073709551616 + 1095233372415), (18374966859431673855 * 18446744073709551616 + 0), (18446742974197923840 * 18446744073709551616 + 18446742974197923840), (18446743707205675690 * 18446744073709551616 + 18446743707205675690), (17361641481391046655 * 18446744073709551616 + 4294967295)]
  | 1 => [(18446744009285041920 * 18446744073709551616 + 18446744009285041920), (17361640450346250240 * 18446744073709551616 + 17361640450346250240), (1085102592318504960 * 18446744073709551616 + 18446744069414584320), (18442521884617670400 * 18446744073709551616 + 18374966859414961920), (16711935 * 18446744073709551616 + 71777214294589695), (18446727516610560000 * 18446744073709551616 + 18446462603027742720), (65535 * 18446744073709551616 + 281470681808895), (23925738098196565 * 18446744073709551616 + 23925738098196565), (225176545447116 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446462598732840960), (18446743708631760810 * 18446744073709551616 + 18446743708631760810), (18446744073456906480 * 18446744073709551616 + 18446744069414584320), (17361641477096079360 * 18446744073709551616 + 18446744073709551615), (18446744073709547760 * 18446744073709551616 + 18446462603027742720), (16557098929935 * 18446744073709551616 + 281470681808895), (65535 * 18446744073709551616 + 18446744073709551615), (17361641481391046655 * 18446744073709551616 + 0), (18446744073692839680 * 18446744073709551616 + 18374966859414961920), (18446462598732840960 * 18446744073709551616 + 18446744073709551615), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18446727516610560000 * 18446744073709551616 + 0), (252645135 * 18446744073709551616 + 18446744073709551615), (16557098991615 * 18446744073709551616 + 16557098991615), (16557098929935 * 18446744073709551616 + 18446744073709551615), (1099511627775 * 18446744073709551616 + 1099511627775), (18446462603027808255 * 18446744073709551616 + 18446462603027808255), (18442521884617670400 * 18446744073709551616 + 18442521884617670400), (17361641481138401520 * 18446744073709551616 + 0), (18446727516610621680 * 18446744073709551616 + 18446462603027742720), (18085042865921784490 * 18446744073709551616 + 18085042865921784490), (876173328588 * 18446744073709551616 + 876173328588), (18446744073709486080 * 18446744073709551616 + 18446462603027742720), (17361376567555522560 * 18446744073709551616 + 18446744073709551615), (281470681743360 * 18446744073709551616 + 281470681743360), (17361641477096079360 * 18446744073709551616 + 0), (1085102592571150095 * 18446744073709551616 + 18446744073709551615), (18442521880339415040 * 18446744073709551616 + 18442521880339415040), (18446744069414584320 * 18446744073709551616 + 0), (18446744073692839680 * 18446744073709551616 + 18446744073692839680), (18446744073709486080 * 18446744073709551616 + 0), (18374966859431673855 * 18446744073709551616 + 18374966859431673855), (18446462603011031040 * 18446744073709551616 + 18446462603011031040), (18442521884633399280 * 18446744073709551616 + 18442521884633399280), (17361641481391046655 * 18446744073709551616 + 17361641481391046655), (18446744073709486080 * 18446744073709551616 + 18446744069414584320), (4294967295 * 18446744073709551616 + 18446744073709551615), (281474976710655 * 18446744073709551616 + 281474976710655), (18446744073456906480 * 18446744073709551616 + 17361641481138401520), (18446744073456906480 * 18446744073709551616 + 0), (18446727516610621680 * 18446744073709551616 + 0), (18446744069667229455 * 18446744073709551616 + 18446744069667229455), (17361641481122672640 * 18446744073709551616 + 17361641481122672640), (18446462603027742720 * 18446744073709551616 + 0)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 3, 4], [0, 5, 6, 7], [8, 9, 10, 11, 12], [0, 1, 13, 14], [0, 6, 15, 16]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[17, 18, 0, 1, 12], [0, 19, 6, 3, 4], [0, 6, 15, 10, 11], [0, 1, 13, 20, 11], [21, 18, 0, 1, 14], [0, 1, 22, 14, 12], [0, 23, 6, 24, 25], [0, 8, 26, 7, 11], [8, 27, 28, 10, 11, 12], [8, 29, 6, 10, 11, 12], [0, 5, 6, 30, 16], [31, 18, 0, 14, 12], [0, 1, 14, 3, 12], [0, 32, 6, 16, 33], [8, 27, 6, 34, 11, 12], [0, 8, 6, 7, 35], [18, 36, 1, 14, 12], [18, 0, 1, 14, 4]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 8, 6, 10, 7, 11], [8, 6, 37, 38, 11, 12], [18, 0, 19, 6, 14, 4], [0, 23, 6, 10, 39, 25], [40, 8, 27, 6, 10, 11, 12], [21, 18, 0, 41, 6, 24], [18, 0, 41, 6, 24, 25], [18, 5, 6, 38, 11, 12], [42, 0, 8, 30, 10, 11], [31, 18, 0, 20, 11, 12], [0, 8, 30, 10, 43, 11], [0, 5, 32, 6, 16, 12], [44, 18, 0, 6, 24, 12], [0, 32, 6, 10, 11, 33], [18, 8, 6, 38, 45, 11, 12], [0, 8, 10, 43, 46, 11], [47, 48, 8, 6, 30, 11], [0, 8, 30, 16, 26, 11], [0, 8, 6, 7, 11], [18, 36, 5, 6, 16, 12], [8, 49, 6, 38, 11, 12], [8, 23, 6, 10, 38, 11, 12], [18, 36, 19, 6, 14, 12], [18, 8, 38, 43, 11, 12], [50, 18, 0, 6, 10, 12], [48, 0, 8, 30, 26, 11], [51, 18, 0, 6, 16, 12], [0, 41, 23, 6, 24, 12], [0, 5, 6, 30, 10, 11], [17, 18, 0, 19, 6, 12], [52, 48, 0, 8, 6, 30], [52, 0, 8, 30, 10, 26], [18, 36, 41, 6, 24, 12], [0, 8, 1, 13, 10, 11], [18, 36, 1, 20, 11, 12], [52, 53, 18, 6, 38, 12], [8, 23, 6, 38, 11, 12], [0, 8, 6, 30, 16, 35], [21, 18, 0, 19, 6, 14], [18, 8, 1, 38, 11, 12], [0, 8, 6, 10, 3, 4], [0, 5, 6, 54, 16, 12], [18, 0, 5, 6, 16, 33], [18, 8, 6, 38, 14, 12], [21, 18, 0, 5, 6, 16], [0, 8, 54, 45, 26, 11, 12], [18, 6, 38, 55, 11, 12], [18, 41, 6, 38, 39, 12], [56, 18, 0, 5, 16, 12], [0, 19, 6, 14, 3, 12], [21, 18, 0, 1, 20, 11], [0, 1, 22, 20, 11, 12], [18, 0, 1, 14, 12]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 8, 27, 6, 10, 11, 12], [52, 0, 8, 54, 10, 26, 12], [21, 18, 0, 41, 6, 10, 39], [18, 36, 41, 6, 10, 39, 12], [18, 0, 5, 6, 16, 12], [57, 18, 0, 8, 6, 10, 11], [18, 0, 19, 6, 14, 12], [18, 0, 8, 6, 58, 11, 12], [52, 48, 18, 36, 8, 6, 12], [59, 18, 0, 8, 10, 11, 12], [53, 0, 54, 10, 26, 11, 12], [52, 18, 0, 8, 6, 60, 10], [0, 8, 6, 54, 16, 35, 12], [18, 0, 8, 6, 10, 14, 4], [48, 53, 18, 36, 6, 11, 12], [21, 18, 0, 8, 6, 16, 35], [52, 53, 18, 36, 6, 10, 12], [0, 8, 6, 10, 61, 62, 12], [18, 0, 8, 10, 61, 43, 12], [18, 36, 8, 10, 43, 11, 12], [56, 18, 0, 8, 16, 35, 12], [18, 36, 5, 6, 10, 11, 12], [18, 0, 5, 6, 10, 11, 33], [18, 41, 8, 6, 10, 38, 11, 12], [36, 8, 6, 10, 37, 11, 12], [0, 8, 6, 30, 16, 10, 11], [18, 0, 8, 63, 6, 10, 12], [18, 0, 8, 6, 10, 64, 11, 12], [0, 65, 8, 54, 10, 26, 11, 12], [17, 18, 0, 8, 6, 10, 12], [0, 5, 32, 6, 10, 11, 12], [52, 48, 53, 18, 0, 6, 12], [66, 18, 0, 8, 6, 10, 12], [0, 8, 54, 16, 26, 11, 12], [56, 0, 8, 10, 37, 11, 12], [0, 8, 23, 6, 10, 26, 11, 12], [18, 0, 8, 67, 10, 11, 12], [53, 0, 6, 54, 16, 11, 12], [18, 0, 55, 43, 11, 12], [18, 36, 8, 6, 24, 11, 12], [68, 18, 0, 8, 10, 11, 12], [18, 8, 6, 38, 11, 39, 12], [21, 53, 18, 0, 6, 16, 11], [53, 18, 36, 6, 16, 11, 12], [36, 8, 49, 6, 10, 11, 12], [0, 8, 54, 10, 61, 26, 11, 12], [21, 18, 0, 6, 10, 55, 11], [18, 36, 6, 10, 55, 11, 12], [18, 0, 1, 20, 11, 12], [56, 53, 18, 0, 16, 11, 12], [53, 18, 6, 38, 11, 12], [0, 8, 54, 1, 10, 11, 12], [31, 18, 0, 8, 10, 11, 12], [21, 18, 0, 8, 1, 10, 11], [18, 36, 8, 1, 10, 11, 12], [18, 0, 41, 6, 24, 12], [18, 0, 8, 6, 69, 11, 12], [18, 8, 6, 38, 20, 11, 12], [70, 18, 0, 8, 6, 11, 12], [48, 71, 0, 8, 6, 11, 12], [52, 53, 18, 0, 6, 16, 12], [71, 0, 8, 10, 26, 11, 12], [72, 73, 18, 8, 6, 10, 11, 12], [18, 0, 8, 43, 11, 74]]
  | 1 => [[52, 71, 0, 8, 6, 10, 12], [48, 0, 8, 6, 30, 11], [52, 0, 8, 6, 30, 10], [0, 8, 10, 43, 75, 11, 12], [53, 18, 0, 6, 10, 76, 12], [18, 36, 8, 6, 16, 35, 12], [0, 8, 1, 22, 10, 11, 12], [18, 0, 77, 8, 6, 10, 11], [18, 0, 8, 6, 11, 78, 12], [79, 18, 0, 8, 6, 11, 12], [80, 18, 0, 8, 6, 10, 11, 12], [52, 18, 0, 8, 81, 6, 10], [48, 18, 0, 8, 11, 82, 12], [18, 0, 8, 6, 83, 10, 11], [0, 8, 6, 10, 26, 62, 11, 12], [52, 18, 0, 8, 10, 82, 12], [18, 8, 6, 38, 11, 35, 12], [48, 53, 18, 0, 6, 84], [53, 18, 0, 10, 11, 82, 12], [18, 0, 8, 6, 10, 85, 11, 12], [71, 0, 8, 6, 16, 11, 12], [21, 0, 8, 23, 6, 10, 11], [36, 8, 23, 6, 10, 11, 12], [21, 18, 0, 8, 6, 10, 14], [53, 18, 8, 6, 38, 11, 12], [0, 8, 23, 6, 10, 11, 25], [0, 8, 6, 30, 16, 11], [48, 18, 8, 6, 38, 11, 12], [21, 18, 0, 19, 6, 20, 11], [18, 36, 19, 6, 20, 11, 12], [86, 18, 0, 8, 6, 10, 11, 12], [56, 0, 8, 23, 10, 11, 12], [52, 18, 8, 6, 10, 38, 12], [87, 18, 0, 8, 6, 10, 11, 12], [51, 18, 0, 6, 10, 11, 12], [0, 8, 23, 6, 10, 45, 11, 12], [88, 18, 0, 8, 6, 10, 11, 12], [0, 8, 6, 54, 10, 45, 11, 12], [53, 18, 6, 10, 38, 11, 12], [18, 36, 8, 6, 10, 45, 11, 12], [89, 18, 0, 8, 6, 10, 12], [52, 18, 8, 6, 38, 11, 12], [52, 0, 8, 23, 6, 10, 12], [70, 18, 0, 8, 6, 10, 11, 12], [53, 18, 0, 6, 90, 11, 12], [53, 18, 0, 6, 16, 84], [48, 0, 8, 6, 30, 10, 11], [18, 0, 8, 91, 10, 26, 11, 12], [0, 8, 30, 10, 26, 11], [0, 8, 6, 37, 11, 74], [18, 0, 92, 6, 10, 14, 12], [52, 48, 0, 8, 6, 54, 12], [79, 18, 0, 8, 6, 10, 11, 12], [18, 8, 6, 16, 38, 11, 12], [21, 52, 48, 18, 0, 8, 6], [18, 0, 41, 6, 10, 39, 25], [48, 53, 0, 6, 54, 11, 12], [52, 53, 18, 0, 6, 90, 12], [52, 0, 8, 6, 30, 10, 11], [52, 53, 0, 6, 54, 10, 12], [21, 48, 53, 18, 0, 6, 11], [44, 18, 0, 6, 10, 39, 12], [52, 48, 56, 18, 0, 8, 12], [21, 52, 53, 18, 0, 6, 10]]
  | 2 => [[0, 8, 54, 10, 43, 11, 12], [52, 18, 0, 8, 6, 93, 12], [0, 8, 6, 10, 14, 3, 12], [18, 0, 92, 6, 10, 45, 11, 12], [48, 56, 53, 18, 0, 11, 12], [0, 5, 6, 54, 10, 11, 12], [21, 18, 0, 8, 10, 43, 11], [0, 8, 94, 6, 10, 26, 11, 12], [42, 0, 8, 54, 10, 26, 11, 12], [53, 18, 0, 6, 93, 11, 12], [52, 56, 53, 18, 0, 10, 12], [21, 18, 0, 5, 6, 10, 11], [18, 0, 6, 55, 11, 74], [42, 0, 8, 54, 10, 11, 12], [21, 0, 8, 6, 10, 37, 11], [18, 36, 8, 6, 10, 14, 12], [56, 18, 0, 5, 10, 11, 12], [18, 41, 8, 6, 38, 11, 12], [95, 42, 18, 8, 6, 10, 11, 12], [52, 18, 0, 8, 6, 96, 12], [18, 0, 97, 8, 6, 10, 11], [47, 48, 8, 6, 54, 11, 12], [18, 19, 8, 6, 38, 11, 12], [53, 18, 0, 6, 11, 96, 12], [98, 53, 18, 0, 6, 11, 12], [21, 18, 0, 8, 6, 24, 11], [21, 47, 48, 18, 8, 6, 11], [0, 8, 54, 10, 61, 26, 12], [0, 8, 6, 30, 10, 11, 35], [48, 0, 8, 23, 6, 11, 12], [21, 0, 8, 49, 6, 10, 11], [0, 41, 8, 54, 10, 26, 11, 12], [0, 8, 23, 6, 10, 84], [18, 0, 8, 6, 10, 69, 11, 12], [52, 18, 8, 6, 38, 12], [48, 18, 0, 8, 6, 61, 12], [47, 48, 56, 18, 8, 11, 12], [18, 0, 8, 6, 60, 10, 11], [53, 0, 23, 6, 10, 11, 12], [56, 0, 8, 49, 10, 11, 12], [18, 0, 8, 6, 45, 26, 11, 12], [53, 18, 0, 6, 10, 61, 12], [0, 41, 23, 6, 10, 39, 12], [48, 0, 8, 54, 26, 11, 12]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[52, 0, 8, 6, 54, 10, 11, 12], [56, 18, 0, 19, 8, 10, 11, 12], [52, 18, 36, 8, 6, 10, 12], [52, 18, 0, 8, 6, 10, 26, 12], [52, 53, 18, 0, 8, 6, 10, 12], [42, 18, 0, 8, 6, 10, 26, 11, 12], [18, 0, 92, 8, 6, 10, 11, 76, 12], [18, 0, 99, 8, 6, 10, 11, 12], [48, 56, 18, 0, 8, 11, 12], [100, 18, 0, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 61, 26, 12], [42, 18, 0, 8, 6, 10, 11, 12], [48, 18, 0, 8, 6, 84], [18, 0, 8, 6, 101, 10, 11, 12], [52, 18, 0, 8, 6, 10, 102, 12], [18, 0, 5, 8, 6, 10, 11, 12], [18, 0, 8, 1, 10, 11, 12], [18, 0, 8, 10, 102, 11, 82, 12], [18, 0, 41, 8, 6, 10, 103, 12], [52, 18, 0, 8, 6, 90, 12], [18, 0, 92, 6, 10, 20, 11, 12], [56, 53, 18, 0, 10, 11, 12], [48, 0, 8, 6, 54, 10, 11, 12], [18, 0, 8, 6, 1, 10, 11, 12], [18, 36, 8, 6, 10, 20, 11, 12], [53, 18, 0, 6, 10, 84], [52, 18, 0, 41, 8, 6, 10, 12], [21, 18, 0, 8, 6, 16, 10, 11], [18, 0, 8, 6, 10, 11, 96, 12], [18, 0, 8, 6, 91, 10, 11, 12], [52, 18, 36, 8, 6, 10, 11, 12], [52, 53, 18, 0, 8, 6, 10, 11, 12], [48, 53, 18, 0, 6, 11, 12], [18, 0, 8, 6, 10, 102, 11, 96, 12], [18, 0, 8, 6, 10, 61, 26, 11, 12], [18, 0, 8, 6, 10, 20, 102, 11, 12], [47, 48, 18, 8, 6, 11, 12], [56, 18, 0, 8, 16, 11, 12], [18, 0, 8, 6, 10, 61, 11, 12], [18, 0, 8, 6, 16, 84], [21, 18, 0, 8, 6, 10, 20, 11], [56, 18, 0, 8, 10, 11, 35, 12], [18, 0, 8, 6, 10, 11, 104, 12], [21, 18, 0, 19, 8, 6, 10, 11], [18, 8, 6, 10, 38, 11, 12], [18, 0, 92, 8, 6, 10, 76, 12], [52, 56, 18, 0, 8, 10, 12], [21, 48, 18, 0, 8, 6, 11], [56, 18, 0, 41, 8, 10, 11, 12], [53, 18, 36, 8, 6, 10, 11, 12], [52, 18, 0, 8, 6, 105, 10, 12], [18, 0, 41, 8, 6, 10, 45, 11, 12], [53, 18, 0, 6, 10, 11, 84], [73, 18, 0, 8, 6, 10, 11, 12], [18, 36, 8, 6, 10, 11, 39, 12], [48, 18, 36, 8, 6, 10, 11, 12], [0, 8, 6, 30, 10, 11], [0, 8, 6, 54, 16, 10, 11, 12], [18, 0, 19, 6, 20, 11, 12], [18, 0, 65, 8, 6, 10, 26, 11, 12], [53, 18, 0, 8, 6, 10, 102, 11, 12], [52, 48, 18, 0, 8, 6, 12], [18, 0, 92, 8, 6, 16, 11, 12], [18, 0, 65, 8, 6, 10, 11, 12]]
  | 1 => [[48, 18, 0, 41, 8, 6, 11, 12], [21, 53, 18, 0, 6, 10, 11], [18, 0, 41, 8, 6, 10, 11, 25], [0, 41, 8, 23, 6, 10, 11, 12], [53, 18, 0, 6, 16, 11, 12], [18, 0, 41, 8, 6, 16, 12], [18, 36, 8, 6, 10, 11, 35, 12], [18, 0, 8, 6, 106, 11, 12], [18, 0, 41, 92, 6, 10, 11, 12], [0, 19, 8, 6, 54, 10, 11, 12], [18, 0, 41, 6, 107, 10, 11, 12], [52, 18, 0, 8, 6, 107, 10, 12], [18, 0, 8, 6, 10, 20, 84], [0, 8, 6, 16, 37, 11, 12], [52, 56, 18, 0, 8, 10, 11, 12], [18, 36, 41, 8, 6, 10, 11, 12], [18, 0, 41, 8, 6, 10, 26, 11, 12], [18, 0, 8, 6, 93, 11, 12], [48, 0, 8, 6, 54, 11, 12], [52, 53, 18, 0, 6, 10, 12], [53, 18, 0, 41, 6, 10, 11, 12], [71, 0, 8, 6, 10, 11, 12], [52, 18, 0, 8, 108, 6, 10, 12], [18, 0, 8, 6, 10, 109, 12], [21, 18, 0, 8, 6, 16, 11], [18, 0, 8, 6, 11, 96, 12], [110, 18, 0, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 61, 12], [18, 0, 8, 10, 11, 82, 12], [18, 0, 8, 6, 102, 11, 96, 12], [21, 18, 0, 8, 6, 10, 11, 35], [0, 8, 54, 10, 26, 11, 12], [18, 0, 5, 6, 10, 11, 12], [18, 36, 8, 6, 16, 10, 11, 12], [18, 0, 8, 6, 24, 11, 12], [18, 0, 92, 8, 6, 10, 93, 11, 12], [21, 52, 18, 0, 8, 6, 10], [18, 0, 8, 6, 10, 14, 12], [53, 0, 6, 54, 10, 11, 12], [52, 18, 0, 8, 6, 16, 12], [21, 18, 0, 41, 8, 6, 10, 11], [53, 18, 0, 6, 10, 11, 103, 12], [18, 8, 6, 38, 11, 12], [111, 18, 0, 8, 6, 11, 12], [52, 18, 0, 92, 8, 6, 10, 11, 12], [53, 18, 0, 8, 6, 10, 84], [48, 18, 0, 92, 8, 6, 11, 12], [48, 56, 18, 0, 8, 10, 11, 12], [44, 18, 0, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 93, 11, 12], [52, 18, 0, 8, 6, 107, 10, 11, 12], [18, 0, 8, 6, 10, 102, 11, 112, 12], [18, 0, 8, 6, 10, 45, 11, 12], [18, 0, 8, 6, 105, 10, 11, 12], [18, 36, 19, 8, 6, 10, 11, 12], [52, 53, 18, 0, 6, 10, 11, 12], [98, 18, 0, 8, 6, 11, 12], [48, 18, 36, 8, 6, 11, 12], [48, 18, 0, 8, 6, 26, 11, 12], [0, 8, 6, 54, 16, 11, 12], [73, 48, 18, 0, 8, 6, 11, 12], [0, 8, 6, 54, 10, 11, 35, 12], [0, 8, 23, 6, 10, 11, 12], [53, 18, 0, 92, 6, 10, 11, 12]]
  | 2 => [[48, 18, 0, 8, 6, 102, 11, 12], [21, 52, 18, 0, 8, 6, 10, 11], [52, 0, 8, 6, 54, 10, 12], [18, 0, 8, 6, 10, 14, 11, 12], [18, 0, 8, 6, 10, 11, 113, 12], [18, 0, 8, 10, 43, 11, 12], [0, 41, 8, 6, 54, 10, 11, 12], [53, 18, 36, 6, 10, 11, 12], [53, 18, 0, 6, 10, 26, 11, 12], [18, 0, 41, 8, 6, 10, 84], [52, 18, 0, 8, 6, 10, 20, 12], [18, 0, 8, 6, 10, 114, 11, 12], [53, 18, 0, 6, 10, 11, 115, 12], [53, 18, 0, 8, 6, 10, 11, 84], [18, 0, 8, 6, 10, 43, 11, 12], [18, 0, 41, 6, 10, 39, 12], [18, 0, 8, 6, 10, 76, 12], [18, 0, 6, 10, 55, 11, 12], [18, 0, 8, 6, 16, 35, 12], [56, 18, 0, 8, 16, 10, 11, 12], [18, 0, 8, 6, 16, 11, 74], [0, 8, 49, 6, 10, 11, 12], [53, 18, 0, 6, 10, 102, 11, 12], [18, 0, 8, 16, 43, 11, 12], [0, 8, 6, 10, 37, 11, 12], [18, 0, 92, 8, 6, 10, 11, 35, 12], [21, 53, 18, 0, 8, 6, 10, 11], [18, 36, 8, 6, 16, 11, 12], [18, 0, 8, 6, 16, 26, 11, 12], [18, 0, 92, 8, 6, 93, 11, 12], [18, 0, 8, 6, 90, 11, 12], [52, 18, 0, 92, 8, 6, 10, 12], [18, 0, 116, 8, 6, 10, 11, 12], [53, 18, 0, 6, 10, 11, 35, 12], [21, 18, 0, 8, 6, 10, 11, 39], [21, 48, 18, 0, 8, 6, 10, 11], [18, 0, 6, 16, 55, 11, 12]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[18, 0, 8, 6, 16, 11, 12], [18, 0, 8, 6, 10, 102, 11, 12], [52, 18, 0, 8, 6, 10, 12], [48, 18, 0, 8, 6, 11, 12], [18, 0, 41, 8, 6, 10, 11, 12], [56, 18, 0, 8, 10, 11, 12], [18, 0, 19, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 11, 39, 12], [48, 18, 0, 8, 6, 10, 11, 12], [53, 18, 0, 6, 10, 11, 12], [53, 18, 0, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 84], [18, 0, 8, 6, 107, 10, 11, 12], [18, 36, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 11, 103, 12], [18, 0, 8, 6, 10, 26, 11, 12], [0, 8, 6, 54, 10, 11, 12], [18, 0, 92, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 20, 11, 12], [52, 18, 0, 8, 6, 10, 11, 12], [18, 0, 8, 6, 10, 11, 35, 12], [18, 0, 8, 6, 10, 11, 84], [18, 0, 8, 6, 16, 10, 11, 12], [21, 18, 0, 8, 6, 10, 11], [18, 0, 8, 6, 117, 10, 11, 12]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[18, 0, 8, 6, 10, 11, 12]]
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
  | 3 => 2
  | 4 => 8
  | 5 => 28
  | 6 => 80
  | 7 => 259
  | 8 => 248
  | 9 => 38
  | 10 => 2
  | _ => 1
def S127_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 2, 2, 3, 4]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 5, 6, 6, 8, 8, 8, 9, 9, 10, 11, 11, 12, 13, 14, 15]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 4, 4, 6, 8, 10, 12, 12, 13, 13, 13, 13, 14, 14, 15, 16, 16, 17, 17, 18, 19, 20, 20, 20, 20, 20, 21, 21, 22, 22, 22, 22, 23, 23, 24, 25, 25, 27, 28, 28, 29, 30, 30, 31, 32, 32, 33, 33, 34, 35, 36, 38, 38, 39, 40, 40, 41, 42, 45, 45]
  | 1 => [46, 47, 47, 47, 49, 49, 49, 49, 49, 50, 51, 53, 53, 53, 53, 53]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 3, 6, 6, 9, 10, 10, 12, 13, 13, 14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 19, 19, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 26, 26, 27, 29, 30, 31, 32, 32, 33, 35, 35, 36, 36, 36, 36, 37, 37, 37, 38, 40, 40, 40, 40, 43, 44, 45, 45, 45]
  | 1 => [45, 45, 45, 47, 49, 50, 50, 51, 51, 51, 52, 52, 52, 52, 52, 54, 55, 56, 57, 58, 59, 59, 60, 61, 64, 64, 65, 65, 66, 66, 66, 66, 67, 68, 69, 70, 70, 72, 72, 73, 73, 74, 74, 74, 74, 74, 75, 75, 75, 77, 77, 77, 78, 80, 80, 80, 80, 81, 81, 82, 83, 83, 83, 83]
  | 2 => [83, 83, 84, 86, 88, 89, 90, 90, 90, 93, 94, 94, 95, 97, 98, 98, 98, 98, 100, 101, 103, 103, 103, 103, 103, 103, 105, 105, 106, 106, 106, 107, 107, 108, 108, 108, 109, 109, 109, 109, 110, 111, 111, 112, 112, 112, 112, 113, 113, 113, 113, 114, 116, 116, 118, 118, 118, 119, 120, 122, 123, 123, 123, 124]
  | 3 => [125, 126, 126, 127, 128, 128, 130, 130, 131, 132, 134, 135, 137, 138, 139, 140, 140, 140, 140, 141, 142, 143, 144, 144, 144, 146, 146, 146, 146, 147, 148, 148, 149, 149, 149, 150, 150, 152, 152, 152, 155, 155, 157, 157, 158, 158, 160, 160, 162, 162, 165, 165, 165, 165, 165, 167, 168, 168, 168, 169, 169, 170, 170, 170]
  | 4 => [170, 171, 171]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 2, 4, 5, 7, 8, 9, 9, 10, 10, 11, 12, 12, 12, 13, 13, 13, 13, 14, 15, 15, 16, 16, 16, 16, 16, 16, 18, 18, 19, 20, 20, 21, 22, 22, 22, 22, 22, 22, 22, 24, 26, 26, 26, 26, 26, 27, 29, 29, 31, 32, 32, 32, 32, 32, 32, 33, 35, 37]
  | 1 => [37, 38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 42, 43, 43, 44, 45, 45, 45, 47, 47, 47, 49, 49, 50, 50, 50, 51, 51, 51, 53, 53, 53, 54, 56, 57, 58, 59, 60, 60, 60, 61, 63, 63, 63, 65, 65, 65, 65, 67, 67, 68, 70, 70, 70, 70, 70, 72, 73, 73, 73, 73, 74, 75, 76]
  | 2 => [76, 79, 81, 81, 84, 84, 84, 85, 86, 87, 88, 90, 90, 91, 93, 93, 93, 93, 93, 93, 93, 96, 97, 99, 99, 100, 100, 100, 102, 102, 102, 105, 105, 105, 106, 106, 106, 106, 108, 108, 108, 109, 110, 111, 113, 114, 116, 116, 118, 119, 119, 120, 120, 120, 121, 121, 123, 123, 124, 125, 125, 125, 125, 125]
  | 3 => [125, 125, 125, 125, 126, 127, 128, 128, 128, 129, 129, 133, 134, 134, 135, 135, 135, 135, 135, 137, 137, 138, 138, 140, 141, 143, 144, 144, 144, 144, 145, 146, 146, 147, 149, 149, 151, 152, 152, 152, 153, 153, 153, 154, 155, 155, 157, 157, 158, 159, 160, 160, 161, 162, 164, 164]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 1, 1, 3, 5, 6, 6, 9, 9, 11, 11, 12, 12, 12, 14, 15, 16, 16, 17, 17, 17, 18, 20, 20, 20, 20, 20, 20, 20, 20, 22, 24, 25]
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
  | 0 => [(991486054253568, 0), (710011077542912, 0), (819462, 0), (1495761179395, 0), (2380495657112577, 0), (1645548035, 0), (1267484415230976, 0), (1158156809, 0), (847485391620, 0), (2032644915970, 0), (847267009284, 0), (1122602648323, 0), (1121897710339, 0), (2292534194996224, 0), (1550041454756865, 0), (950531048192, 0), (807199, 0), (57611, 0), (1930085864195, 0), (1267484146287616, 0), (1139077579523, 0), (540944, 0), (1069330, 0), (847456011012, 0), (1065227, 0), (1158418955, 0), (1654687290116, 0), (1360056849, 0), (1548668051182593, 0), (1122632012547, 0), (5, 0), (1925589254912, 0), (130494567171, 0), (1689047028484, 0), (1048847, 0), (1152428069636, 0), (847489581828, 0), (847455748868, 0), (626016773, 0), (545054, 0), (830574236419, 0), (1981390279427, 0), (1959918625539, 0), (1267484146287617, 0), (19, 0), (29, 0), (1124880900, 0), (33, 0), (950530753280, 0), (1129058825, 0), (1203434705668, 0), (790795, 0), (1069315, 0), (1158435345, 0), (1122602353411, 0), (1048837, 0), (1964210410243, 0), (1122602615555, 0), (1536847847904257, 0), (1175228928, 0), (1414271491, 0), (1158451716, 0), (1615610376, 0), (826319364, 0)]
  | 1 => [(1065225, 0), (1097988, 0), (1929615545089, 0), (864413029121, 0), (1616151043, 0), (9, 0), (1666515459, 0), (827376132, 0), (1409327619, 0), (1112572419, 0), (41219, 0), (110432771, 0), (100721152, 0), (10, 0), (110416387, 0), (11, 0), (1112019467, 0), (1448528077569, 0), (1929082848001, 0), (3, 0), (31, 0), (846751089408, 0), (1097986, 0), (790789, 0), (1632682504, 0), (42017283, 0), (1930106831619, 0), (1102089, 0), (1414857219, 0), (950530024192, 0), (1494758736640, 0), (1615872520, 0), (42033667, 0), (1500118799104, 0), (2, 0), (1414566410, 0), (1495189742337, 0), (911507971, 0), (41232, 0), (843584001, 0), (1219881091840, 0), (1102097, 0), (1156789572353, 0), (675132478209, 0), (17, 0), (6, 0), (1615905282, 0), (14, 0), (12, 0), (1414550019, 0), (1649738243, 0), (790794, 0), (846751089409, 0), (1615626754, 0), (1342235138, 0), (675133260544, 0), (1220598317824, 0), (1616183811, 0), (18, 0), (1930068808449, 0), (1689554830080, 0), (1689554830081, 0), (1220614296321, 0), (1976780735233, 0)]
  | 2 => [(1483413177090, 0), (528649, 0), (1112297988, 0), (1096090115, 0), (950529975040, 0), (1929351561987, 0), (1963975283457, 0), (826335748, 0), (847020032768, 0), (911475200, 0), (1179927040, 0), (1649459712, 0), (1129058819, 0), (826352132, 0), (1347453444, 0), (1483379622657, 0), (0, 0), (8446468, 0), (1929615528705, 0), (1679069699, 0), (1347469828, 0), (1129366020, 0), (642531848, 0), (864731796225, 0), (1152679727873, 0), (1495189758721, 0), (13, 0), (950295859971, 0), (803072, 0), (1447429202689, 0), (1220597793536, 0), (528650, 0), (528645, 0), (1981390000899, 0), (1347191300, 0), (911491586, 0), (1413538307, 0), (843862532, 0), (32, 0), (1930089775873, 0), (1494758736641, 0), (1443926531, 0), (1483396399873, 0), (1632682496, 0), (57606, 0), (15, 0), (1065216, 0), (1443906048, 0), (1495290422017, 0), (1443369473, 0), (1483379589889, 0), (1381024260, 0), (1094754819, 0), (1220597793537, 0), (121701982976, 0), (1152696505090, 0), (1413521923, 0), (1495777678083, 0), (1449019851521, 0), (1615888898, 0), (1310983, 0), (827097604, 0), (1929884242691, 0), (41220, 0)]
  | 3 => [(26, 0), (1175212552, 0), (57604, 0), (1483413177089, 0), (807185, 0), (950631678721, 0), (1976780735232, 0), (73987, 0), (1496264491777, 0), (1396744707, 0), (1615905288, 0), (819460, 0), (41226, 0), (642531840, 0), (1065221, 0), (1483413177088, 0), (1396777475, 0), (1152494605057, 0), (30, 0), (1157669380, 0), (24849, 0), (1125384706, 0), (1310978, 0), (1414533642, 0), (352379396, 0), (1102085, 0), (1963924656897, 0), (1500118799105, 0), (1615888899, 0), (1152679727872, 0), (827359748, 0), (1111532035, 0), (1219881091841, 0), (1220598301440, 0), (555679273729, 0), (1179943427, 0), (1094803971, 0), (1448528077568, 0), (327947, 0), (950547825410, 0), (1483396399872, 0), (1483379622658, 0), (41222, 0), (790793, 0), (1495021986560, 0), (1179927050, 0), (16, 0), (1942454797056, 0), (1220598317825, 0), (1085706, 0), (675753771776, 0), (827101700, 0), (1327370, 0), (1124114948, 0), (1380995587, 0), (809542147, 0), (844399104, 0), (819461, 0), (1628492296, 0), (1094787587, 0), (42000899, 0), (1097996, 0), (1414578688, 0), (1097985, 0)]
  | 4 => [(1343744, 0), (555678995201, 0), (1097984, 0), (1930068529921, 0), (1976780980992, 0), (911245827, 0), (1448133120, 0), (1706751755011, 0), (1125384704, 0), (20, 0), (1380611, 0), (1129353738, 0), (1129075204, 0), (823559, 0), (1112560131, 0), (1447429202688, 0), (528651, 0), (1662013960, 0), (1342251522, 0), (1963975283456, 0), (8452, 0), (1414545920, 0), (1095795203, 0), (1175212544, 0), (8, 0), (42000900, 0), (1413505536, 0), (1413538304, 0), (1376834052, 0), (1628492288, 0), (369172995, 0), (1981423866627, 0), (1615872513, 0), (41227, 0), (2032644932353, 0), (1442882051, 0), (110137859, 0), (1380615, 0), (23, 0), (1963925439232, 0), (843584008, 0), (74001, 0), (1096057347, 0), (1930085585666, 0), (1662013952, 0), (1649459720, 0), (1156756280067, 0), (1683264003, 0), (1929884259075, 0), (823552, 0), (1443369480, 0), (1393594884, 0), (24848, 0), (1414582794, 0), (1124082180, 0), (22, 0), (109842947, 0), (1946745570048, 0), (1102090, 0), (1125454337, 0), (1085699, 0), (642531841, 0), (7, 0), (110117376, 0)]
  | 5 => [(1091830272, 0), (1448100353, 0), (1327362, 0), (73986, 0), (1376515, 0), (1, 0), (823556, 0), (1085700, 0), (1645269506, 0), (90371, 0), (1413505537, 0), (73988, 0), (1343747, 0), (872705, 0), (24840, 0), (1615610369, 0), (1081604, 0), (1414578689, 0), (110150144, 0), (1615905281, 0), (1081602, 0), (1179943426, 0), (4, 0), (541889025, 0), (24, 0), (827589120, 0), (1347843, 0), (1085707, 0), (1179927041, 0), (1649459713, 0), (528648, 0), (25256449, 0), (110379521, 0), (541123073, 0), (25223681, 0), (819458, 0), (1129366018, 0), (1179959808, 0), (790787, 0), (1124602369, 0), (1628213761, 0), (1342202368, 0), (1632682497, 0), (1175212545, 0), (641802752, 0), (1129366017, 0), (24832, 0), (41224, 0), (541139457, 0), (1360019969, 0), (911491584, 0), (110117377, 0), (910238208, 0), (1413538305, 0), (1410077187, 0), (57603, 0), (1065224, 0), (807176, 0), (58810881, 0), (1124164097, 0), (1443942912, 0), (1662013953, 0), (807172, 0), (1342235136, 0)]
  | 6 => [(1102084, 0), (1179959810, 0), (542130689, 0), (545024, 0), (1364227, 0), (57600, 0), (1448100352, 0), (1175228929, 0), (641802753, 0), (827605505, 0), (1649459714, 0), (1102083, 0), (823555, 0), (109580801, 0), (110428675, 0), (1443942913, 0), (73992, 0), (1628492289, 0), (1662030337, 0), (57602, 0), (810844675, 0), (25240064, 0), (856325, 0), (823553, 0), (642793985, 0), (1380610, 0), (41216, 0), (41218, 0), (73994, 0), (1124114944, 0), (1376512, 0), (558907905, 0), (1380609, 0), (58794496, 0), (1443906049, 0), (823560, 0), (1645531651, 0), (1310976, 0), (1380608, 0), (910238209, 0), (1129579008, 0), (541868545, 0), (541090305, 0), (57608, 0), (90376, 0), (1442898432, 0), (1124164098, 0), (803080, 0), (1129366016, 0), (110428673, 0), (1413538306, 0), (1129644547, 0), (844153344, 0), (109875712, 0), (642793984, 0), (1179959809, 0), (1052938, 0), (25240065, 0), (1443910145, 0), (57610, 0), (911229441, 0), (1666515456, 0), (1128796673, 0), (109875713, 0)]
  | 7 => [(1443942915, 0), (558907904, 0), (75588097, 0), (58794497, 0), (1662030336, 0), (1342251520, 0), (1174950400, 0), (73984, 0), (1381270019, 0), (1666515457, 0), (910254595, 0), (1095778817, 0), (110379520, 0), (1124098561, 0), (1174950401, 0), (1085696, 0), (110395907, 0), (1096024576, 0), (1125138944, 0), (844153345, 0), (1448133121, 0), (1628213760, 0), (1649738240, 0), (1174462977, 0), (911491585, 0), (1102088, 0), (809591299, 0), (25207296, 0), (1414287872, 0), (1443648001, 0), (1112572418, 0), (58810883, 0), (1178690051, 0), (42000896, 0), (1125138945, 0), (21, 0), (807168, 0), (1442898433, 0), (827081217, 0), (24838, 0), (1097992, 0), (1649738241, 0), (528641, 0), (542163457, 0), (1414545921, 0), (911229440, 0), (110428672, 0), (1124147713, 0), (1414287873, 0), (110150145, 0), (1125401090, 0), (1102091, 0), (594181, 0), (1628475904, 0), (1095778816, 0), (1124114946, 0), (1081603, 0), (41217, 0), (1628475905, 0), (1175228930, 0), (1414578690, 0), (57601, 0), (1327360, 0), (42017280, 0)]
  | _ => []
def S127_hdT_g1 : Nat → List (Nat × Nat)
  | 0 => [(1413521922, 0), (110150146, 0), (1174462976, 0), (1124147712, 0), (1178624512, 0), (90369, 0), (1102080, 0), (827081216, 0), (1124098560, 0), (1124114945, 0), (1124164096, 0), (1448133122, 0), (28, 0), (1662030338, 0), (1380618, 0), (819465, 0), (1125401089, 0), (819467, 0), (27, 0), (856329, 0), (24833, 0), (1360019968, 0), (1343746, 0), (827605504, 0), (25, 0), (25207297, 0), (25223680, 0), (823394816, 0), (25256448, 0), (1409344003, 0), (42000897, 0), (58810880, 0), (1069320, 0), (1443648000, 0), (1125417474, 0), (1443910144, 0), (809574915, 0), (1645269507, 0), (73985, 0), (90368, 0), (42017281, 0), (844399107, 0), (75588096, 0), (1347850, 0), (1414304258, 0), (373367296, 0), (1679086083, 0), (1343754, 0), (1065217, 0), (910238210, 0), (1125401088, 0), (1448116738, 0), (542167553, 0), (58794499, 0), (110154243, 0), (1102082, 0), (1443664387, 0), (810582531, 0), (1069312, 0), (1097991, 0), (1442914819, 0), (1360129, 0), (1327361, 0), (803073, 0)]
  | 1 => [(1085697, 0), (807169, 0), (1360128, 0), (1102081, 0), (1069313, 0), (823554, 0), (545025, 0), (1085698, 0), (1376513, 0), (90370, 0), (1360130, 0), (1376514, 0)]
  | _ => []
def S127_hdT (c : Nat) : List (Nat × Nat) :=
  match c / 8 with
  | 0 => S127_hdT_g0 (c % 8)
  | 1 => S127_hdT_g1 (c % 8)
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 3
  | 5 => 43
  | 6 => 362
  | 7 => 1555
  | 8 => 823
  | 9 => 22
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [16476107833346, 55971864182784, 59440163258369, 5895248281600, 15691786878977]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [833638432783, 4349990993964, 91898642437, 107739938823, 4169361522690, 2329034162197, 3018111975455, 4193513635846, 1236767146000, 4586928078896, 1986665119765, 1985534623764, 296349532172, 3517835444260, 3712675020840, 4562350440495, 5790591025158, 282054361099, 4352281346050, 4594464587825, 137232580616, 2938589151262, 6495673516057, 5946061684792, 3622781190182, 6309228249095, 2772027047964, 1406804426759, 3704408244263, 3762832212009, 5512373272628, 5907380240427, 8393064451, 1624620335123, 3056255303712, 5515315183669, 3601981702153, 2239719473175, 2314214309902, 4357283446829, 6035810942978, 6285545898042, 489152053252, 3375718858787, 1379503702034, 5730245345335, 60356755460, 6049276035129, 304366026765, 3861862088747, 5290802282498, 5963327537154, 6313533112345, 1363843809297, 3158007349281, 3577780437029, 697491456014, 6511829319711, 3388115845139, 4499176226862, 4745928769586, 5256494317619, 5292283068450, 1901443416077]
  | 1 => [2716815261723, 3080860270596, 6422985375794, 1841114251275, 159359238153, 2563317366809, 3260387426338, 3853298368514, 2925286850589, 4392370896934, 5635451191350, 101402476550, 236883738634, 538838630402, 853497413639, 2536214495256, 2041453608982, 2630526369818, 3819447451690, 5321892102185]
  | _ => []
def S127_cpT_L6_g0 : Nat → List Nat
  | 0 => [98155167809, 202140287105, 388625268963, 749029621973, 219009450156, 395032461367, 446153687274, 520616476751, 598386409684, 698073022729, 3056795696, 270590345407, 234207379635, 746891837747, 691010142320, 480040190052, 422798229618, 682391568453, 671361204387, 76113707094, 680438071567, 700203008121, 121024938045, 250960740535, 222019715245, 461120143421, 406794731753, 628574126364, 245873836214, 675850223904, 766202609825, 91288043632, 452887052349, 197311660194, 544690012430, 549505532138, 680542273610, 747136680000, 166239731714, 628663451770, 93130063985, 250052739201, 47420145758, 98191081555, 385902510300, 20909654085, 194505408671, 190407180312, 231351648258, 387268673761, 441446498547, 763851898931, 289818476618, 317447405747, 423576666177, 532372455616, 648625127538, 330573545619, 453129797754, 112159948925, 182834561054, 601419022616, 395421221093, 230919897112]
  | 1 => [379273609425, 738785230878, 45893484613, 94482661492, 585023815954, 607504105635, 19767689267, 197433884835, 416630112421, 453912428582, 390036521188, 201609969812, 346882244705, 328214708432, 38570295382, 51430752261, 291468410931, 354438086859, 755360464967, 68827545665, 130360868894, 199496106149, 338433278088, 357189550144, 442909196451, 678744359137, 151878107200, 262734151867, 527523905566, 563281068062, 676800495758, 749523960116, 330922852554, 728659198254, 17946705989, 614460227732, 622036254781, 17882284100, 36052926548, 41282306137, 264539013308, 294452854786, 358736592979, 127970902150, 133877727368, 685279477839, 267929256005, 328339357905, 370723324107, 454146326776, 520621391959, 701901046021, 117820162177, 356212211798, 620904382555, 528737239269, 385932591173, 702853284135, 255874498653, 32251052112, 680241790991, 744385413421, 143886319762, 397804699650]
  | 2 => [408101978203, 524158304404, 646738608317, 652149391429, 672726712460, 290887303364, 390300500057, 425353412744, 712749154425, 642969043042, 172380586073, 244082933851, 227257024688, 243504775257, 731870068862, 147942342724, 271241642112, 477393387603, 707269361743, 94331863155, 667050377282, 239545221140, 287997034690, 329865953424, 733491036241, 38208929877, 40511930455, 624198090905, 75117559915, 564527038612, 363483430976, 5023662143, 171216207963, 226452963480, 332493619411, 465339023612, 56833212513, 643898474565, 503078322240, 723554599034, 136836677769, 398969995437, 441794822388, 452656103671, 236731170884, 421464113321, 687128445137, 107840012409, 195494346817, 497025614081, 46398505053, 597823127573, 148767637534, 173839614017, 427003019329, 679956578595, 358324895813, 539377336492, 633013207109, 307225166023, 28734062669, 90981662831, 58019479651, 63976898565]
  | 3 => [174031044677, 337458561140, 573263839385, 410531397746, 746084958514, 253934305390, 289110229187, 443277115572, 209174659136, 319847137282, 570105462848, 729193119925, 190124851265, 427513348225, 371566444605, 521302573126, 638116036706, 199091945623, 756839284894, 738792636720, 285380116673, 293705089138, 653942980828, 147327287423, 642729181356, 761974227013, 702576328998, 19035979844, 238599667784, 387167289513, 138579214477, 466140135470, 469756936420, 20679753800, 384350814432, 701478273317, 349099655190, 364208914558, 422739509312, 677159436578, 719029403817, 41890545754, 483735830626, 136296202305, 152262279316, 546354757677, 471665803423, 114271191149, 152999559259, 318404362445, 346074972374, 195166339232, 459469488377, 463432908914, 145381326995, 410119897281, 514218328094, 148157694103, 490356146228, 588742656204, 244960329796, 457559769228, 252091367503, 377014583421]
  | 4 => [679398080796, 149459959960, 152581439553, 561192567017, 138902896782, 203226152975, 415742033989, 713323315332, 74925146218, 666715160860, 56138006624, 523347624200, 464155181080, 587633131789, 217623036013, 237533462597, 610135441617, 169245868187, 769041563958, 53863579682, 423423639792, 158390681664, 346575077568, 482819375273, 627522601024, 97538801782, 155188134030, 199802748933, 256793772062, 422230294640, 312241946826, 735436996911, 698208944162, 721734467803, 35666460755, 199342489764, 357671501975, 454902874234, 683000398108, 332578422875, 338425348282, 41719365696, 184629657757, 244110852126, 572895265005, 393238609990, 19454558278, 172256067618, 186659569724, 516708827397, 45390037084, 716596117573, 734836424795, 347970404567, 209340465322, 687307358271, 700482322553, 263399800915, 334363361492, 516382261292, 571853242432, 715057987763, 145505910853, 699596931245]
  | 5 => [725704507693, 487534493836, 225332166793, 267159208043, 303362932880, 417641464046, 476606234692, 501178761364, 709016748329, 534122529034, 207934062761, 675922051136, 129506082951, 272924475534, 143145369744, 221807968429, 385175584770, 460683804923, 522077143303, 765167534297, 283781234797, 320740851836, 387394633954, 490533683215, 692205650144, 43954864207, 137805889675, 172080168962, 213277802559, 761432965429, 195962470561, 325991006415, 578962391129, 589737164934, 31491752015, 712690434112, 200594882623, 224939540619, 531772604596, 609803370778, 22573547595, 662965256261, 146429640852, 157927473299, 224907952303, 105896542327, 429758284017, 509357392131, 140502302863, 147428671638, 447942492190, 57549979746, 431299559493, 607704514628, 205572997186, 599689789571, 776994947385, 591900246293, 19555942417, 389570494623, 745996877898, 541790437502, 156523823183, 520073249030]
  | 6 => [741705056561, 32928825425, 156659482693, 731278475504, 771024748605, 15555231811, 125476208772, 202213425319, 713365127467, 63426854942, 318358290636, 600200118336, 111264858236, 553964863683, 730543292556, 286948065406, 382151360722, 501489205486, 560287580432, 336110354502, 405855731756, 722480529492, 412276490474, 44802703421, 187396128897, 722299060275, 245033795765, 472758288637, 67133046887, 67666837608, 96241320053, 333759643672, 312098750650, 410889814222, 613586632850, 668931260481, 346506920048, 398944305382, 694354837625, 61274062948, 381724393695, 588859900180, 430731165938, 308982972547, 587191550041, 630681436445, 499291390095, 577853325342, 628053770257, 641400045785, 300640632901, 197486116923, 249920618561, 379936964830, 409986072645, 427261558856, 399418458343, 412935651564, 711114686762, 45421297728, 565170405406, 760652300379, 312885248051, 285564862585]
  | 7 => [539507491084, 630246539316, 534623289611, 68366827625, 110249967739, 695249469666, 223768477858, 401531273265, 474596769871, 264266514611, 776950972723, 30497308750, 261164499130, 595444236402, 718930051266, 106739662968, 481522941992, 131570597998, 329170485458, 8525578304, 85164621893, 8938520641, 698865221743, 770843672887, 154660503706, 398758248621, 603822882997, 699027423302, 14610530309, 497691132111, 486447776000, 513427832898, 541211296013, 204993921133, 232817230001, 252803088568, 558548517084, 627210060059, 188760064158, 1467351100, 98035040308, 229108482135, 260575657986, 645219025048, 691799654551, 708453466146, 159372935297, 314677657720, 267883511997, 279406117044, 356285350106, 599061233942, 26650476620, 44009324635, 146634375317, 224207831214, 541070524485, 615155695897, 78207582291, 348656500806, 33564721234, 249180455013, 196607803460, 763403567303]
  | _ => []
def S127_cpT_L6_g1 : Nat → List Nat
  | 0 => [136894546058, 341468053590, 417582743789, 435490717768, 602472775961, 87837507651, 195002695714, 433250172992, 506835894336, 639866503347, 476818702558, 619953586362, 44860768307, 143187181713, 588122357828, 320233275453, 530648269065, 627183583411, 22563848266, 265465692261, 192764837936, 201737699494, 652095389757, 704206274856, 5064163358, 550615122068, 772350607394, 138180296844, 518002311335, 234965696599, 314129055906, 346580385972, 418173616367, 145244094596, 206517698728, 459705745658, 604407595076, 176621224005, 693480259876, 93596221554, 566093348991, 573817422051, 667696234665, 223256641606, 335372222528, 418104803451, 620629262374, 741066539137, 422512296004, 112894410878, 233125314738, 352527122496, 637296705570, 75805163628, 78848786501, 204378275858, 255758237881, 22155100233, 588945293533, 653934657584, 707164569893, 718595555500, 284735307968, 475509227774]
  | 1 => [690065375291, 770925658424, 608669794306, 398704443557, 425122988101, 667136622664, 362521034839, 375482810370, 652941197596, 729882165518, 748834783296, 125708337216, 316296986827, 397881573445, 211947552939, 724632011052, 308801831112, 400132669672, 463454863605, 524508332143, 718742028340, 109608829050, 762950451262, 154497712281, 372090470619, 685303136365, 444330016974, 551526334623, 65192394854, 450771943669, 478417256703, 490026762351, 15493365826, 606288085077, 676954243361, 123790753923, 175051833500, 294496895173, 53232140383, 323585769608, 20547240007, 465109051, 117293842561, 603395719325, 119747969154, 127693029509, 230665486415, 236622905349, 379469299933, 491800100982, 768459931699, 293489410157, 450925691126, 509819617478, 80393994349, 690554011731, 87598760046, 601626050629, 757128691791, 543928746067, 268370575550, 628106526890, 410252017778, 359126532276]
  | 2 => [672074236122, 240929865908, 323908141197, 514372534440, 116843741312, 363180523736, 231414693918, 743461158981, 2333147197, 236242337861, 117634367556, 246467592334, 311225221261, 488625406021, 612130619482, 350497603800, 548054958352, 622965882910, 383547146361, 435058442308, 599776428311, 187858813082, 423654457565, 373356298460, 225606369362, 471650009203, 661190476063, 408578752576, 588842074387, 681473998951, 310807953609, 319474434254, 336389668934, 135698513985, 295188103233, 512563019949, 300343623878, 731702821074, 93559652382, 424737374287, 114301993086, 256599523497, 15687614482, 63988236389, 236106547293, 616656666824, 614257786967, 116121075839, 172376784980, 501898477826, 679945306331, 131637182586, 512124190980, 547121987855, 704246513719, 752330997994, 40971862104, 530974376036, 553656320273, 412712304875, 656686055710, 402930139204, 518057099469, 348597780544]
  | 3 => [451694886993, 340099268821, 310569140293, 380686499885, 773169086578, 261807931436, 571832795368, 609543389295, 310867066932, 350557307097, 587463524527, 303713747096, 325331648573, 715446419590, 39690174498, 700152217869, 4076142654, 553598648354]
  | _ => []
def S127_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L6_g0 (c % 8)
  | 1 => S127_cpT_L6_g1 (c % 8)
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [17095458895, 156375384255, 13542424650, 68332552583, 116390560084, 130620129610, 137179562155, 61890101605, 172719144990, 177227038803, 54077096343, 69549752659, 77000343829, 129119617416, 32099533124, 110740439194, 81183703535, 102661030415, 143742927258, 145514561588, 149192114245, 34103361753, 113778164048, 166007341509, 76574687370, 158136009034, 11940331800, 25236734382, 43313266882, 118079095132, 178745311405, 40180253137, 59915042990, 39302201627, 174668841242, 10307830078, 164206673950, 127485280339, 12026970482, 127658557509, 120951406812, 24551227820, 12953452934, 74648781310, 134196428991, 140033720431, 162122170684, 23356375373, 56475189639, 71333904461, 81369367004, 37505466829, 131230466247, 160570933331, 170597548115, 64636780901, 148719534154, 6112870474, 71937425517, 112708682068, 28885647800, 34400829722, 155560575535, 125233004621]
  | 1 => [98505654635, 109136904456, 134563561755, 135210860838, 1505755205, 23087218891, 77816725651, 87960715564, 106221732188, 6171721797, 49225138250, 128716439955, 179537379650, 147008127074, 178207850501, 42680844673, 168526217482, 92704604246, 122217955398, 132361945157, 146726977680, 175255257251, 16068771926, 68593058217, 141206224965, 14044889483, 23041015948, 53238628833, 120928993357, 126172332396, 156875620382, 37680054672, 39224148045, 44079120669, 139362435263, 157417996760, 142706278781, 11937513854, 72342831477, 165330223183, 120171331963, 16378954136, 20155138370, 66153283926, 100010492259, 116024410454, 136040153625, 154950959431, 91682766957, 94848483468, 69086478727, 88020746567, 16077291926, 71092600901, 84435075584, 85459337360, 164925931714, 58328285296, 114237899100, 120506941505, 102696550757, 113799790678, 1880097047, 162974138797]
  | 2 => [25321013675, 31520653761, 22858629542, 33390657605, 56167759958, 74327261253, 110279655858, 43593171185, 91799945548, 146821021773, 180612104300, 73624256591, 93496803709, 103589609559, 133790368062, 170480369734, 5336203381, 98751938912, 150039560391, 88071406079, 1110573154, 17437294622, 52979433817, 139604656250, 39756562569, 137898033501, 7067271503, 46575714416, 111561343358, 61529981213, 108313969019, 152346821164, 154610041158, 39413940656, 46303805554, 60792439154, 124182790681, 130674524251, 161722007661, 70854574209, 176286466397, 111000879187, 113763549672, 151957930053, 131545956416, 130828009502, 28008775763, 51000639764, 23770431626, 43863638371, 89416073295, 164898013466, 128776011841, 134079578389, 25442910287, 55429235149, 142663811216, 455213233, 48004465114, 94983356692, 153963856126, 9741271119, 73150955921, 108497666195]
  | 3 => [140252873065, 152394662093, 163581657373, 54916808773, 149381185992, 139363680308, 132656529460, 152898895942, 20291453087, 77715603486, 132258725918, 141792903468, 110126170249, 133827854405, 76627509572, 92047409479, 99318038667, 104539553869, 127634571439, 71246414140, 159785353510, 28701819317, 162757476417, 79878619583, 91370094982, 105789325511, 5653791002, 122446282782, 149898395734, 12462784897, 55879860301, 21832925604, 47158198602, 26885292115, 27877244979, 114358681916, 6017712201, 21373256099, 150847684720, 166847512645, 174180205029, 174477869300, 26517110922, 38975832410, 96063521093, 140531138766, 173953646952, 7893025128, 176530653654, 26206208362, 64945193296, 140154765485, 155531608172, 77650460938, 80725475653, 22734766149, 29158146125, 49129979983, 173915373947, 16027615353, 21778595919, 96014172377, 130422997104, 8608481644]
  | 4 => [35296575946, 45400129739, 175699263518, 4561174869, 101119295600, 170078175605, 173207585107, 24375918748, 25974079610, 145358782822, 111828730156, 120762728714, 127628083399, 160089702474, 30052974910, 137323741293, 140000362887, 78408843595, 136836874751, 54169043427, 102013600251, 120306991485, 178846892238, 180432863340, 35300835658, 156229959819, 117519745306, 90755760158, 87497376068, 148532035614, 162621096252, 24193728914, 29060366624, 139150885413, 165104255509, 14372569171, 13188399215, 36493263229, 83381387333, 23329112143, 31376736574, 37967364175, 47427747926, 145035624730, 171243077915, 1209139377, 55945265157, 138645143706, 17041326243, 64576880778, 66089254981, 147291504719, 35939156037, 96795361383, 128331481528, 164843946157, 38059311566, 158549606620, 39407190441, 84030062783, 171393220677, 103658619002, 17099849919, 17047421338]
  | 5 => [155235123269, 44036456780, 62316937691, 99057533005, 7372144670, 57243992201, 114420613259, 173964263493, 175170191531, 26197491781, 73790193694, 88298618959, 106552230170, 19066454163, 162646261790, 50461671598, 113918083136, 120834818449, 43374805051, 53076427078, 169473278487, 60926591294, 6338314439, 33002946877, 63467683910, 82057363554, 103135576438, 155451589166, 170886300049, 165595578617, 14990114890, 142597685566, 173257392214, 175682814017, 12763529605, 5931925828, 15719465063, 22249996535, 34992161128, 65464107252, 104207679493, 146247843905, 146593677673, 48405479740, 98987737450, 169317171768, 170665050681, 26069827675, 54750543951, 101790581261, 122228310130, 71625343377, 92667641925, 126774149264, 6453920075, 133774049546, 164573675851, 54830694884, 77301154114, 73461400056, 86151201092, 114706415728, 146292408389, 171013243049]
  | 6 => [177207705959, 65492943234, 88046764440, 103442940432, 146191810646, 12484739155, 21680816152, 52154204228, 25499795520, 160594198828, 115694764422, 143083962837, 176886317322, 10658972024, 36884513047, 66309456190, 122280017999, 79879405712, 164260806917, 53631123629, 55684497893, 174404796446, 32080855109, 27794800993, 33975173451, 151397990774, 115162611795, 49146757559, 110057095359, 9163112531, 121531334686, 3720216674, 12057772416, 67176628722, 114973278526, 121992314932, 39547240912, 73703621117, 101841895712, 132136304704, 86626205701, 137034334647, 65331528005, 73089220719, 3403677765, 33045348421, 55003971682, 56557895745, 52275380307, 165104582708, 82659508489, 119921443101, 125852450895, 30665801850, 4440260908, 15027995001, 26800029883, 139626414110, 145411997945, 95213584906, 98638299205, 99547152716, 111082406363, 163340878124]
  | 7 => [25722683565, 48841490571, 100574822469, 162997207607, 163186081931, 36509516187, 121382961221, 39541801099, 102118195373, 106728652898, 159052661284, 43589435692, 56096260205, 72123023537, 179940884797, 61849010375, 87990665355, 140204048557, 44641943801, 51652788561, 57738788933, 141384942093, 170254729549, 12212895813, 71763886178, 79933866155, 108975882575, 20344930722, 77864566887, 136533639245, 109765067282, 130221473883, 143508308054, 6889668694, 94633263181, 168860713300, 65956348267, 153045499934, 14896726415, 143304360005, 156387049751, 103916175676, 155602846256, 36107518021, 42593681726, 89957269789, 34572271693, 105551102206, 179794477115, 6204162398, 39326449747, 118826008906, 137188409427, 79435530579, 18900189450, 4871553367, 69241012713, 103543341300, 118650503536, 6090850631, 73891709370, 117904703997, 4944298328, 48611655749]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [121366708752, 151235723589, 164160143429, 2698182988, 99286384754, 47636611170, 75652530274, 126660575309, 141360889925, 4211409036, 57765658693, 145204773122, 35015557576, 62012457226, 82584928321, 90993590637, 53625815161, 97118519631, 98950381952, 66007203943, 145479041093, 152673255476, 35141255212, 143653077022, 17417437511, 25651642700, 68042490181, 119707402317, 142398652657, 161718272077, 99092398144, 137914614043, 88962433103, 113118019755, 95238881803, 122332643663, 142161871166, 154411204812, 36510892387, 88795185671, 148227817901, 171168956538, 87672684574, 121473925206, 165897764894, 34796601661, 74082812305, 57383649769, 148555366682, 166621872192, 39647773003, 50587172979, 92721184880, 131029598277, 101824266599, 102140543044, 105533866123, 168463040934, 52004782409, 139831869509, 1829175405, 43434574147, 8220704959, 17356947525]
  | 1 => [133178458181, 2785345615, 176071246106, 145252810911, 76900925523, 173560496333, 67468984394, 121431917009, 6094651741, 11744903549, 51332972782, 109729808719, 126072324390, 140661293339, 75550294085, 45897613391, 78379221051, 103132954716, 46853718455, 79919120712, 110203174991, 179085574255, 69576556881, 20909850907, 56146133341, 58894647326, 110877081698, 140096897093, 170350084430, 87980638299, 90844365221, 156004319369, 21908095050, 49013784931, 56323801157, 90686160965, 27895791810, 24028053821, 55292789068, 156594995565, 89966903655, 138936582462, 33759953349, 118705357234, 137368698945, 139813584961, 51104972886, 92286746693, 125202399498, 125770465349, 138722738461, 155568111702, 8821604382, 86410526750, 122581156171, 123734065688, 73262498165, 84127842448, 114572918853, 155470069889, 25073549741, 83263291798, 113640210795, 164093034758]
  | 2 => [17594646727, 90502201456, 107662999868, 32707248460, 78223442252, 110336934237, 168314667274, 169488416854, 17784308124, 145739677945, 148535050565, 163691692395, 64274694256, 39653408880, 9892528172, 23037149608, 46849654814, 83676692549, 150775267644, 47173009614, 61767024762, 105510535429, 154799374419, 59661812028, 65314488406, 169419341903, 176085205319, 97013072041, 142131986804, 112573546565, 147337838993, 178721063195, 71962001537, 75630969046, 63242043444, 64430735723, 127352308197, 64760512830, 108445433886, 141469417757, 65612742860, 37076271420, 48996941898, 79180071252, 82592465212, 172362301767, 29127737776, 4052091219, 5452005701, 81533206931, 21717975325, 106354311220, 107451056519, 135260864791, 1386938692, 164576100743, 5181276299, 52719976928, 19770310725, 33132446026, 92109209674, 38380568645, 79029010945, 119513481544]
  | 3 => [129202520447, 64557678917, 155568308583, 74123706437, 88388010248, 145966170275, 24856887298, 95832244301, 124175712614, 169263956078, 5674238024, 46886092883, 79431598249, 103677821014, 60648325450, 133780930590, 136247771205, 76786827403, 94512415078, 129540620402, 36945658195, 25850740805, 89259573317, 111689662780, 119635247543, 139814961274, 118291235165, 143414657218, 112726835479, 167287980390, 175287042503, 13893304511, 155917484571, 60875014493, 119123935520, 26250313802, 104118616128, 29482418246, 117113815152, 154801930556, 17680105883, 140092375582, 174518763885, 17513578854, 93380214814, 162267725889, 179529187613, 180643692879, 69341151297, 92012741026, 129167524180, 84763082821, 153741361418, 159218729071, 453640509, 36857446860, 7458193766, 90884341965, 40137982151, 60625846630, 79703769118, 62032642429, 87588733390, 106553409651]
  | 4 => [154154959208, 3346465103, 120896094277, 139101929707, 141229490235, 142502199621, 160766623827, 132394778692, 28734914998, 8734048604, 11920408645, 48615850121, 106433872221, 143041298497, 148298989627, 152035590468, 152292556869, 69530616310, 130033516749, 39261176093, 82192695407, 154429817389, 158460805378, 1250296011, 8005484905, 38140575988, 39399653453, 82762662167, 135484342672, 128235012638, 26167083405, 125323968595, 178456494253, 13345423429, 103577747836, 149639004535, 78150369349, 110761869342, 4806017363, 43831656478, 77893206448, 100389355769, 145202741317, 175597551939, 73084502524, 76376440862, 155163099205, 168950235419, 95156043859, 119465967646, 168436236371, 15790702714, 35881877556, 111838888080, 16289431621, 144305095039, 2050556096, 100395057221, 13925417354, 83763200079, 129379795027, 72605696064, 82709250113, 155134919047]
  | 5 => [169083404815, 167667236933, 15656485226, 81767825477, 162106245617, 173492076903, 17550999617, 89295421768, 32522961346, 44283265494, 149234254186, 12691505539, 46957789321, 54128083115, 96629555265, 139463295211, 52370210928, 55462527098, 100642652477, 14309720461, 118658105832, 142351597598, 27950579736, 123972550974, 10826285435, 61879025837, 123834990871, 157698031754, 31416582480, 50321359326, 89379766674, 94380097648, 138507780544, 32764461259, 130543583376, 26790265181, 115618414914, 38326763719, 26673086579, 64495550543, 68997218805, 81920983428, 95693832510, 105925443975, 119933894922, 115591479370, 117791785465, 119835853044, 147576717517, 16779575483, 39573717169, 73614623005, 153728712773, 22203400269, 27437498789, 7131627872, 23982571659, 159853641797, 101441405119, 177466114389, 178476482969, 122016694638, 172689981786, 18510643488]
  | 6 => [81439031495, 48912728380, 159311396941, 163046162698, 26360217679, 77051199980, 105308225673, 179197182300, 12318736557, 164903780743, 32319602752, 72724513275, 116724335032, 133765529957, 136788901918, 176360325326, 1000538251, 81515577692, 105462104382, 164141924551, 48137503037, 60707962957, 11426725980, 92024996156, 160707051642, 15091696016, 39353057653, 137836626003, 15737946516, 38291767397, 98188984637, 103952351498, 157952966908, 85173993790, 120926306752, 131528130839, 80684318799, 116488077456, 129437139232, 179312460188, 54538993733, 102732660834, 48892149839, 67345449046, 114502467845, 159619023184, 96319111219, 11626676298, 98516205679, 22578135365, 31510364421, 58850214224, 81404035408, 154221543483, 26729250955, 81420222960, 10514137373, 15801778284, 3986620670, 38718538191, 37261345094, 52018545041, 17525899580, 82213994830]
  | 7 => [49104093253, 88082284738, 134874923535, 155342471331, 178026709348, 21152071874, 28004778014, 113799266628, 158931288133, 38108856661, 66369159649, 4150919251, 177969037422, 25171001413, 75719901523, 4773314646, 137972678725, 13645185228, 81759306176, 70682149369, 95914885444, 19359924560, 95723257993, 110697316676, 169075081338, 24327225771, 70519816329, 134274810135, 63219237190, 22984982951, 40987656275, 43665392000, 146423087173, 29469114752, 116696810005, 124871573569, 167659110763, 14523367703, 1311506755, 13928890629, 145557815677, 176120987722, 167138820210, 32512016439, 73969238081, 161790689559, 20387791148, 40161182097, 124257370171, 58008731717, 100240392530, 171102175306, 10400039286, 112318874107, 47224127693, 17923047837, 131550216521, 64789020811, 6768492895, 22924230932, 137046786411, 37027250513, 42950656069, 53512306753]
  | _ => []
def S127_cpT_L7_g2 : Nat → List Nat
  | 0 => [160960675951, 168069431627, 3503096002, 27877507277, 4955635849, 41994092642, 105165816163, 121065832983, 43653529630, 118829678797, 88890409029, 137309061297, 129092944256, 148068827541, 165550358885, 129610350657, 160334086461, 166607126782, 168473067949, 82771116205, 143896215835, 169992978500, 71611711812, 91231223894, 172334579991, 173593067585, 76561186953, 81814225242, 74964075004, 96957235265, 64989888542, 151814013134, 31495094720, 38048104625, 171327029648, 86777135386, 114723979588, 165329699065, 17259954381, 22966239512, 74253205786, 124926493018, 145359241389, 163291922756, 178288329076, 97834893709, 95645859978, 127165005893, 121466519638, 156895281509, 168909209946, 172450119994, 4769185901, 74607362113, 83072647684, 150188130570, 174482129339, 32066568471, 43048763422, 48866722138, 68845175104, 115134628321, 103302562240, 127016239216]
  | 1 => [71795671389, 53963259973, 148476723517, 54929850437, 146916769965, 160091669043, 65989968213, 108276285770, 15195701559, 135332102484, 177066737741, 114219221078, 10594681162, 26773225541, 146747883802, 2374238411, 99788980608, 127795593290, 16265117765, 28469363109, 100804723011, 71480311877, 151172874572, 84458078277, 108265558, 1914700104, 86018555934, 23885316299, 65735950541, 173022838843, 177477124126, 149005861202, 23042326953, 73214198105, 3449815123, 126427333147, 26716274842, 114917441613, 23903994185, 49219829837, 81796268101, 171953488198, 58332282910, 122878230901, 52556529793, 124646719978, 18445959423, 66997584110, 82100814331, 124752101579, 153835470957, 40465400144, 63019221328, 154937459070, 46562082899, 88007246206, 128892928329, 5562171546, 5499519322, 16063791168, 74586587461, 103768653936, 22192456101, 66328002629]
  | 2 => [146382127527, 117565096298, 42068607367, 45922517419, 14804844901, 16081224087, 71183434054, 126847811658, 148094386511, 79227846766, 92344549453, 16868900923, 22147235909, 151893573701, 172935872858, 7221805411, 26028278115, 142735966306, 121182617739, 134762594641, 175769518139, 76082315373, 136745779514, 10033299568, 10890772765, 34572927361, 154363691082, 4595253327, 29796794634, 49971069264, 56018075707, 104262271050, 32707838016, 66025423053, 84886946110, 142314963135, 135102922811, 36303995319, 59962884548, 93935894807, 36331323471, 79073051122, 90673381567, 10519052613, 69182161055, 94800249340, 106510156199, 153813581910, 74775593317, 77044842734, 77597311175, 109219348812, 120419254560, 126809669662, 93083336942, 105707733354, 12272926914, 23756931209, 131778150474, 168167014529, 4134928449, 90973274439, 142818803866, 52426637420]
  | 3 => [130483749200, 119275716872, 126288593400, 135927496958, 123686355345, 154747732203, 120709578951, 19010224287, 71521206471, 37785436190, 132825350634, 49056972877, 130727673993, 145572561230, 61020766701, 119919542411, 3319529751, 163677012268, 17338270080, 174402306475, 180964491646, 98207400065, 125651648581, 443351356, 44823937387, 52850327875, 68772102349, 9407168881, 113588371772, 97452359735, 118775611738, 60831629553, 112068460890, 66520809541, 108561891616, 121875530104, 162072887407, 26922320306, 9305457008, 35309158477, 54876045386, 125516185683, 142425719229, 70077514196, 9884598644, 26503610505, 40054292557, 55885168731, 136100577713, 62231871858, 86840574064, 93904896325, 56169005120, 148227489913, 46816166243, 103736279512, 118319022442, 161965343284, 176133111916, 24724963610, 55912628642, 87285563795, 105249440135, 134563627288]
  | 4 => [97988313162, 113835377152, 148251869253, 990380352, 29557915851, 50956992991, 130888696028, 42257744204, 73561276475, 141032685728, 178501321104, 75050254747, 100494409797, 163654402302, 165634507277, 46341882070, 4547674275, 165680251034, 13776191881, 50637701150, 32966574443, 159512789184, 111607860, 20862599497, 157925245037, 133964890428, 141289848961, 174000963663, 40779186617, 85370011980, 2849374287, 159042568398, 178168725870, 78803828874, 38298190141, 106647060806, 116418544045, 140754223213, 7237337357, 66896461987, 78153580574, 91153826180, 140563317210, 39074201630, 103138459722, 106831872205, 146966053037, 27362853212, 37364367429, 85715714538, 24173543815, 121173180704, 163679895974, 5359403353, 43359666505, 50568757250, 123946205253, 144967401867, 81695801374, 83475431493, 134266093956, 14765588510, 174721204795, 64563380361]
  | 5 => [21503541512, 178008555599, 179151110364, 112442606004, 123595522134, 64084901986, 13671006285, 55643668816, 146568773967, 109211680798, 28921823673, 41301049447, 163491217494, 43697635397, 79426682904, 164092117129, 59430469972, 134519586938, 68948000837, 64992510281, 100739449158, 52515373125, 73677930822, 4048814418, 43841880235, 84925088143, 17945526466, 53495791888, 6392905819, 87089676573, 123737080182, 139416240516, 166264176719, 69617123397, 30302535879, 16104292421, 43170595155, 26016022794, 102025200142, 162676342978, 26533429572, 36655923338, 172574441541, 177275194, 59141325223, 166849347649, 180862713967, 85936242902, 118598074567, 60012691782, 161569636572, 53859516593, 70473089101, 135430602811, 29043785798, 97139687782, 106151936065, 89117294921, 107988779077, 32998162509, 12299862128, 14097580111, 26440434095, 173585268819]
  | 6 => [179323601095, 94533058637, 16598106467, 42282319994, 133509480478, 158947803340, 15011872959, 20052377791, 30102847793, 154721583533, 23268950114, 37992792465, 72156053583, 162435367129, 143568732304, 146838978633, 120867323973, 71405207796, 12057706879, 82589122815, 9427616114, 107722833950, 121834766724, 175518253212, 161254866974, 3138781301, 26130972741, 152584192191, 68253909491, 158609440906, 16266166608, 121779388560, 169979412557, 44814237755, 84029538433, 13892976989, 36881956933, 87778132466, 142593818676, 136852471877, 31528517962, 86318645639, 148606222666, 11935678826, 6513360994, 102599033086, 25202524412, 53646852173, 139927224418, 163039477872, 170103800209, 149200371777, 27813282183, 96660291653, 20510015493, 16394616923, 19101253706, 129726677402, 158775771568, 169250652165, 5259853933, 13325631879, 1139146863, 62377361902]
  | 7 => [149722366275, 8946188637, 79517122590, 20635189574, 43910496545, 130405236927, 154418020726, 163225469133, 164960010558, 178788630607, 27665236384, 92607348907, 25964904569, 26716340307, 56583651501, 98305900890, 36108894277, 74461282695, 177189093826, 14789837088, 69582979151, 41599697036, 143953035458, 157921116351, 175476375900, 105345712382, 136520138776, 35129393573, 86776479856, 119643701447, 157529014355, 52407369826, 69077172303, 86975512842, 138212606391, 163905863749, 175746187673, 28592046274, 105493627074, 116491747691, 168366637185, 84711965014, 92555640906, 2540306757, 88623743045, 90854457683, 81074979185, 131475636468, 180581957741, 6180438080, 164516397178, 35136078281, 149666660698, 172541083717, 55718183126, 121307136112, 128694681942, 83389776380, 123190509654, 140905939283, 39238041674, 43407966554, 56260296790, 72138424540]
  | _ => []
def S127_cpT_L7_g3 : Nat → List Nat
  | 0 => [64618562033, 69213159546, 108375507117, 121887981886, 177966809428, 37946917201, 79415672909, 16363946393, 53377040716, 128006947200, 161962393669, 163783901500, 28639101072, 47054127422, 165806276866, 17202741317, 165331730882, 7383875670, 74227318905, 113508942124, 162005189173, 86520234330, 92008480988, 58302791766, 173274759220, 177098260549, 9365553211, 41644982611, 80891674906, 110307377476, 157910171787, 15678898375, 126355243447, 20382548292, 85444002185, 128462750111, 147630915661, 80033415507, 133277024781, 7683571810, 112446996921, 178883461232, 154862551157, 11201872252, 143405482238, 20926103621, 155998027806, 164329554003, 43659296924, 100258808096, 135008092541, 137853861953, 177678254166, 75515822468, 83784695887, 49188241884, 57746063676, 174796439883, 14843904163, 173479690540, 9156690287, 94390386862, 176829694270, 179409322333]
  | 1 => [22430679149, 101379145826, 142621540823, 17697407388, 4341694658, 87196106896, 106301751375, 132682940481, 16193093662, 81727717725, 102787318040, 35258564687, 48079896888, 17272799551, 56645845113, 5160697930, 14425260346, 36933140510, 102285902154, 127738118350, 142666498471, 3064987906, 109436403781, 105583214661, 62850990279, 89941082370, 91192164628, 152850464832, 50426216903, 133198512226, 149217542230, 151368171594, 43429003637, 18441306289, 176605823113, 57982583139, 83442335856, 15821439381, 70594461765, 32134332622, 125518282782, 156592898447, 20200751212, 93731946650, 108099076161, 157970202689, 172438258034, 4306698580, 33410908612, 10820714874, 39627587614, 123967898011, 176169615446, 29423108126, 140788629951, 23252304151, 48930554144, 176071573677, 94596301125, 83249791040, 104776794633, 77176701310, 89787531756, 101764104586]
  | 2 => [115719340555, 28140962183, 36055089498, 96342311224, 109280624699, 170547937345, 145634820435, 55220109423, 151434625375, 152121049505, 43828510789, 114242224249, 114884935998, 655425798, 13405782138, 46040940916, 54673604992, 102337216610, 87811359014, 19457245502, 29568991262, 79167357274, 125815751109, 175400878163, 36795056197, 38653329477, 6583943345, 175393538125, 44778258501, 48855842893, 100092936540, 63278481487, 99684319262, 143437595027, 83843547188, 90829357339, 42220126287, 87293689939, 114628952413, 141076791365, 162424815737, 45234389075, 81012064330, 88948801619, 134421414419, 78561083734, 172992954834, 96680214597, 98402041939, 67022946373, 92919431689, 152493097046, 172348801406, 180763754634, 65309376581, 159259034053, 85560787293, 106986405971, 126955814964, 499843390, 48039067936, 30972707262, 86145761604, 130405957715]
  | 3 => [157986455943, 55313170646, 88346656851, 132061069395, 139577262431, 108527943754, 138293084541, 11451826259, 64489390437, 141514309715, 32816431163, 41164079173, 58982072389, 180289732687, 79395881226, 112328507765, 133634654462, 166419562832, 99481092487, 58314064235, 116538278241, 42179821970, 108989513992, 166567674019, 37625135251, 150800105755, 88235573596, 131847815367, 136394178643, 136677425648, 54564094035, 86095822931, 67784671301, 180469039435, 46452244549, 55935828285, 58897007059, 70747029616, 82026364998, 101049237573, 168938242134, 58068238405, 127611764907, 93707698664, 114781454439, 168523006031, 27504411019, 80737402957, 80755687938, 98920825356, 180774371402, 114204606620, 164638359607, 147515637837, 70448447571, 47101837456, 51456770348, 106608132182, 125138633018, 125499670558, 70616678795, 113981718558, 37626642497, 95858000011]
  | 4 => [110825570381, 161237172655, 11062411341, 91637481757, 104119599452, 132767809680, 3011182916, 8640463213, 54739534273, 79113551941, 14765392207, 49938759790, 50989039933, 120811618646, 76801114392, 97932018019, 141497598031, 163558588755, 64816873807, 142802485530, 4707189078, 46123450692, 49595678818, 106803888585, 111405564232, 144706502725, 158520836617, 69217353865, 163642802241, 179269533698, 32583188919, 70540657144, 127128240503, 2662728011, 26649756069, 163923886189, 175999811908, 64449282377, 113136632209, 136733458462, 97464942967, 128826343748, 81340203222, 164238852213, 67805839498, 15455027601, 23830790514, 46645444939, 151608230173, 157210640453, 15200420223, 21708603483, 113652924920, 146367185090, 4037476689, 170240508279, 6773473546, 85760344382, 136734507152, 107561550068, 72545403241, 152231346730, 75066704235, 134169886799]
  | 5 => [136779268643, 126366581274, 49224483057, 10008133662, 49885741322, 56483381300, 36890935365, 38324928563, 113254859109, 2385248325, 10410721655, 93207199866, 137870704960, 171926618400, 63578374519, 120126177472, 157754982664, 5875826842, 52766703681, 67065414069, 13184467023, 76532678739, 83317621061, 151937220888, 180238418042, 1699348805, 31053578653, 71402717505, 73236873285, 81012064286, 160064798831, 9674228083, 57372574021, 96626409804, 7613776231, 38004850842, 68920476148, 69237539021, 32441893140, 102130319458, 152301863467, 62574624845, 76820775379, 129521156610, 176751837249, 61892460824, 80262987920, 33095614547, 62872813952, 29172040010, 89533120622, 157684531337, 84935704686, 139738677580, 58928267463, 159537758496, 15635579283, 92553805893, 92674326639, 104773189711, 125213016155, 99107143710, 26369720458, 46784184350]
  | 6 => [127198691519, 162091892827, 63500517467, 76207882323, 110469185930, 118149808444, 8220049770, 90109116593, 157087236182, 28777185563, 65148617176, 44390875219, 102040535239, 123770569021, 177452613795, 8938389583, 99199156335, 68736319824, 69638881617, 79102476691, 100995432764, 125909729417, 126961975631, 20789395539, 99805298894, 140961906757, 142768537669, 45762412855, 158019486022, 80571138314, 43988353230, 52911604122, 81045356916, 126564761916, 4693229620, 43612242114, 99808772487, 144107700540, 117414494282, 124553855242, 17314677066, 87609246214, 151065657408, 67879370899, 24190255457, 107930911177, 5377425491, 82199970123, 41811378330, 87946952790, 118987751493, 158842028400, 11074208032, 112280600646, 135261847655, 8812363853, 35716989131, 173174817157, 13716750445, 139477909618, 149621899294, 171760746844, 4846780514, 29625614779]
  | 7 => [175132049946, 31350063181, 15753674757, 108979683693, 9280815362, 20591149125, 115104612687, 179197641034, 43578818629, 7117340770, 175943975075, 91742077019, 109452132492, 134400770372, 63467028724, 59834892754, 14405926989, 79685878122, 32974045635, 52558561359, 58865942605, 15271264429, 94542626895, 106131357765, 158558912591, 20890976447, 30396383370, 102640517566, 29585309981, 79819047325, 137656598593, 44928729515, 91121320073, 161376174404, 13181386782, 47806546393, 75369742825, 126476878364, 133743444303, 146984665456, 29925966154, 41117155450, 163833839776, 119810359655, 142332067908, 45524189500, 152476057687, 8272675152, 24960172192, 26755531185, 29454041162, 36028350528, 62029955141, 133372117419, 53845950946, 75135189130, 127603638589, 61802742096, 158372266049, 59315060846, 151662756363, 155157987690, 162890645681, 180680851533]
  | _ => []
def S127_cpT_L7_g4 : Nat → List Nat
  | 0 => [163394682957, 165588435059, 2508652874, 111092564293, 150038970433, 10752688450, 87053173158, 46978367518, 82112872963, 24104599746, 25557139593, 51502842105, 87562649937, 26493911109, 78302675053, 34425536623, 129144455589, 180932903418, 16067068170, 31319982412, 175787409756, 120478499074, 121805144115, 136694726922, 124069216517, 107952996711, 110582628883, 119148183660, 120453857391, 55345676352, 71718600787, 175064482293, 84986036293, 47529853005, 57546047644, 153218580482, 14863565198, 26528383408, 66171765062, 126602051614, 158013391177, 74432250188, 130952855582, 46617919872, 89615499338, 97162690697, 143592128615, 35580739957, 45495157120, 81800724532, 84442874135, 158012145952, 167181484111, 10585702486, 39132660157, 107560632474, 36868063371, 53031862601, 114830868563, 116577992875, 126681546838, 156517990779, 52604829772, 112156803158]
  | 1 => [137900851405, 167300956246, 57975832655, 124912992308, 124932063306, 133444993088, 3429892432, 35689005372, 83016811002, 50788368443, 104210956795, 140601851963, 81874649260, 99434823710, 121353863500, 29489627578, 132521066890, 17808556281, 30392844673, 86450634874, 158143742081, 38794362992, 105942024555, 139316822460, 148259275109, 153260327398, 33676263747, 56464834625, 163193487660, 119447355874, 78801273148, 152447942730, 8260419947, 88054759756, 144413622551, 43051123048, 133448401389, 173013008452, 79606841765, 133087560106, 163808149789, 35399991452, 22038184275, 90279247902, 119432151275, 2754806093, 8641314867, 36205625668, 131167027532, 161973338306, 59878408295, 125411328283, 129736900933, 178395676907, 92911501792, 9077063766, 7319126372, 24051318867, 24603459895, 139086725608, 173489914027, 94206886017, 13444055157, 61555212606]
  | 2 => [7219577186, 78933786654, 136023769165, 148677722452, 14582153403, 100839850314, 110954414176, 60060205168, 120747851979, 43290263751, 147924648202, 175268692309, 175538962814, 33604436037, 67163586643, 124419047510, 157801054631, 52715061317, 106837901578, 108608749950, 46007910405, 121230197162, 10002694174, 33809170886, 10180821331, 34357444687, 136816427480, 156297986217, 118673899726, 170706272365, 149950169354, 48021045351, 131287286141, 142122156109, 172495077445, 131680567467, 179095863360, 135265583258, 177331110327, 6429016308, 67707404364, 67415048391, 175688515933, 31907184710, 116499218883, 152151196044, 567411007, 7710703646, 131507487251, 161087619141, 80727638130, 169973973324, 58910048325, 123947253828, 52111933509, 4214292762, 149878800454, 147411173406, 162918039621, 35226583117, 44358434953, 78332100730, 19154993289, 172254167461]
  | 3 => [90959774078, 9045082181, 9212920007, 118074572855, 137371124194, 35805790278, 28128051636, 67844047298, 117941534806, 156623176225, 27277393994, 93161980392, 50098274383, 163451765130, 60632334439, 168235237445, 7407206483, 28867559863, 70011584589, 78918058049, 107209687541, 161030602821, 8559067305, 83581796420, 104683470917, 154323452165, 19873661345, 91394474503, 42077913556, 64419463498, 49340809246, 56120181223, 6041895229, 40425947234, 4622450765, 91771764800, 125937582139, 56047436108, 91353645248, 109866582125, 118762111028, 128020119955, 133146083472, 10913382486, 51671334991, 52820705345, 112054960180, 150662349188, 110139605130, 146117689427, 163027222973, 72724512982, 24159387727, 47105114249, 124792733807, 145853120971, 22390702359, 39619985485, 76770508908, 120673337708, 45133857239, 67471409468, 139183784230, 90906558782]
  | 4 => [145705664598, 155486847354, 84068204614, 133551882785, 140929531990, 5370478678, 40745566674, 166305923259, 35764371787, 178347770192, 35697786963, 44776358237, 147436732807, 110583677244, 146697486415, 25149178019, 84937081272, 126001807533, 29899030614, 49755128199, 171927142890, 19117703583, 47575007704, 65593606637, 78813266018, 81382539294, 97988510144, 144071000427, 66101444779, 120321868118, 154566394172, 161891352749, 180446036139, 113803591801, 116472873036, 57716113899, 95771754821, 57048891658, 28528410715, 126923506036, 172569133273, 122052411795, 7255883845, 87497965731, 70101696964, 155097694238, 172348342486, 133995758027, 141322027293, 105250619563, 156915859535, 57965871173, 174474461438, 5372510272, 18940166349, 50963546318, 100161159434, 176391717436, 67198058565, 75298897989, 143629484410, 178028150867, 159831294060, 85164884105]
  | 5 => [171134616059, 29919346968, 143603007600, 144197025878, 10679091577, 396165293, 104347795968, 38708248931, 95900336202, 145416519759, 12690194818, 39219429406, 116581072965, 150375563817, 101157437882, 139211440476, 31560171799, 75968807217, 90744750434, 100028186732, 161678622831, 40439316797, 46069907847, 93589340190, 49067982917, 122171621444, 100305076573, 78910914765, 168724398435, 2070020423, 140159943175, 8077508677, 74940809727, 8594915532, 49405689967, 56348836328, 164918001728, 29145235554, 52282589267, 31443583423, 134633553989, 93705994579, 165283889417, 4269211984, 36642422921, 5595922501, 27065778611, 149921399118, 56221630576, 77273497722, 42089578847, 122485473620, 84328120644, 178671321583, 17391353925, 109415825809, 156613541957, 168181432394, 17718116382, 128590282821, 44046483837, 70178046017, 118239920245, 133186257413]
  | 6 => [97460158635, 74221224409, 122793820331, 171513806913, 53466693836, 88447713629, 157091823685, 167195377729, 83606110213, 14299693168, 77495271454, 86631907475, 96560742512, 124924002623, 1577320527, 2774401101, 7365394789, 25593184400, 162701443638, 69839618551, 76630458694, 144012738658, 175688974708, 88855412847, 138264903795, 5041422539, 126689608221, 22770090157, 23354605930, 50053775808, 152396234896, 32375505281, 45520453701, 129744175173, 38813302953, 80869392453, 138530324913, 10153034101, 33029554305, 85345566789, 104185004144, 169801875521, 7193231713, 16700801290, 93166043201, 43571609914, 77828325632, 89188204627, 103524794714, 100092215671, 63885410363, 109546700830, 6727467122, 56657772925, 70122602575, 100929765406, 132149739866, 137148760129, 172828066186, 5774573915, 79559393457, 172730024065, 21740650607, 72129905142]
  | 7 => [93340565721, 35249914138, 70922404332, 108756861057, 101059002717, 21342126145, 165780389999, 26208764192, 49333535197, 65053982997, 78581268591, 12533563754, 155586854942, 52885520444, 92146172064, 94095671394, 2824208718, 86076621317, 128074907699, 76260245792, 127178178634, 166487523667, 178535924189, 88572035394, 35207709008, 36555587787, 138451092004, 156479717937, 95997788544, 129409679609, 175812247879, 176213065836, 9581625412, 102060589248, 103522304529, 175682224315, 6801064058, 75291427312, 121390956893, 41247441095, 97957446014, 101433606213, 55737582025, 170268164442, 177937187132, 121670664271, 59065041388, 77848641797, 149653160269, 13383696776, 69423006172, 109619904603, 116347306061, 38604111958, 4918345977, 20112802121, 168162296134, 20516372557, 22441230507, 49186341339, 132443930654, 149330264393, 57586090474, 19594150304]
  | _ => []
def S127_cpT_L7_g5 : Nat → List Nat
  | 0 => [101375148298, 120960909515, 121466716359, 155108966477, 160748535887, 21366899061, 89411354701, 133357764799, 143059386512, 68290543946, 8848015439, 116805468675, 158721245466, 40492728760, 84958511590, 131314680261, 144487416074, 94046781611, 152916853197, 168691302594, 117238006120, 126039687237, 160873644223, 27035041890, 63434064368, 67392241990, 98165588090, 135551189354, 26581860491, 37164089413, 43880219081, 166343868560, 175103017296, 18276942238, 25262948681, 62641340752, 85195161936, 34032386449, 89391759684, 152686690650, 166138085445, 42611573058, 55513776382, 78134968682, 92391211344, 111369585109, 165214355630, 165573951557, 106227368448, 132536074317, 36187799582, 46742372466, 73206923610, 25295388846, 80099672382, 166952239173, 68360863813, 111995846768, 145987272778, 160753713274, 176937304143, 24943198402, 115156254897, 120895373814]
  | 1 => [132504027460, 178431590477, 3076194628, 59212824662, 69988319498, 5948768491, 70505726276, 130529100319, 23666491650, 103146651839, 110457454798, 134127419671, 166635307539, 53727134164, 77012926801, 68042620992, 81222697319, 67010363718, 138405347616, 54816604229, 115484524798, 123693826410, 127571657085, 58453655582, 96532234564, 96760234310, 171969675338, 22654812275, 34465710535, 22175023505, 86254616655, 171972886877, 102541099119, 174093566038, 11492000109, 147404292558, 17616929103, 34807283810, 87015161921, 148752171433, 60229091358, 80308011094, 108997967955, 154910196036, 166786171001, 72866660700, 60095594912, 97778205054, 156017754250, 93041852739, 105492840478, 79400271941, 33549385758, 61228843225, 91110834245, 157462364234, 70414565520, 101023154255, 121681346962, 142347927869, 32034521262, 125898129765, 126547984672, 14250606988]
  | 2 => [37049991247, 177168974147, 49496981872, 151945413003, 165570937347, 77233586522, 93667721415, 30946099500, 52537590081, 131064922188, 176676405317, 13435863358, 48842342424, 79862628558, 87061430588, 120361976126, 134373704140, 17634361715, 102221218155, 123235533191, 134228213837, 74014982410, 17199726858, 34786312593, 46669169030, 75347329163, 79445295183, 94604820619, 155022917711, 14279442605, 27693154373, 134407913536, 119328539092, 130173698364, 146769314236, 41165455424, 62207951216, 64730169735, 116961182230, 118515106116, 166025888074, 111051604033, 155251376345, 175277211735, 78044332393, 96058737002, 139387535687, 174837924226, 20553138558, 44712919126, 123575795786, 76411502761, 36403544151, 36555325517, 63255478618, 102388269135, 160759152723, 40438923593, 130490564925, 166033097251, 170903142970, 41242525867, 91051000328, 99997384970]
  | 3 => [9484697674, 124414525769, 156777709785, 118345105438, 35865428286, 130484142402, 137139781985, 66764931402, 13161267265, 106367746394, 60737060943, 83551191369, 34190196890, 65183744065, 136527937610, 144726884435, 21769355333, 180224065892, 142590214636, 167190790426, 178962366533, 12761760132, 1209336129, 16361193880, 106781605918, 121373917270, 135777092130, 76321390661, 14773452830, 121001345501, 94475845709, 134966739303, 156796715502, 24533074341, 90398458191, 143441330533, 149403205662, 151182835781, 87118643584, 103574143334, 104892072309, 163343434014, 4895473723, 72177418556, 124028322123, 71587856890, 73910845798, 113643880557, 23612686660, 31868649818, 119213391896, 33756676160, 43514790357, 55772643814, 123509670378, 125282419041, 56600428869, 131100443168, 139606884902, 172684214466, 142728495134, 146686411110, 28184936539, 143101854013]
  | 4 => [24082448775, 45151027230, 50146378046, 146959237616, 44002116023, 142216724559, 7739932997, 66724954436, 115061031194, 127405392329, 162448539760, 8711242094, 1703936326, 98996912231, 43786895446, 79858499757, 77127418279, 85051507080, 22033269130, 94053597623, 111062220954, 45964656917, 95714410587, 110664613965, 164785815635, 175622127675, 38491127887, 89623036108, 27374977290, 48313991557, 3680764041, 125464871087, 131079602701, 8266514715, 46843363502, 59815494084, 29971775932, 132832166017, 16310468932, 137252307412, 108401656084, 179197378646, 100575215871, 158209474637, 169610641585, 175480832086, 12474974544, 70487245066, 111960326227, 137859235909, 58926432429, 176693641558, 11295522885, 18109956165, 23742513578, 87778459786, 139816469000, 44925124752, 73681076678, 105700196753, 42069852627, 50333680092, 24887427259, 80517988551]
  | 5 => [30779834813, 38137954728, 44853887256, 114839192042, 172840386672, 130967404656, 14556200990, 124500705479, 148391788613, 8622899309, 35895312522, 33009238114, 160522895412, 5615255883, 72852832640, 26837778795, 123703525759, 15517090194, 60172402922, 135342260368, 9793503498, 51402441050, 121800163593, 132775346481, 152273092691, 40989753433, 68624711885, 49597972811, 16843997510, 161229635811, 178286035081, 20969357591, 68417552650, 61166256197, 135861502486, 30280843338, 36237083027, 113155309647, 152890507623, 119708647454, 143715926407, 40626749702, 52091355604, 73691889733, 41639280977, 94514708826, 177705517503, 26356220041, 151852810343, 155000373495, 39100285172, 98056536552, 85750120920, 165921882299, 65057849735, 170058842256, 23742120005, 57796722762, 9074639133, 31338201510, 90697105628, 81791221900, 117906211264, 91935211550]
  | 6 => [24800854210, 105989669126, 114694291813, 123668529590, 68242243648, 126169186521, 14980415851, 92791243136, 154510754048, 156198699447, 165586010543, 51846119522, 89484689688, 117753053306, 133809373263, 80845209669, 115986989139, 124903489878, 159194415368, 14267515238, 20526399813, 58790576483, 117100708158, 100782702622, 71843315810, 102512001054, 105321660554, 13873316188, 89161138508, 146680774759, 178356814018, 65950515500, 1820721238, 8622309717, 27084063072, 67729555946, 108580962756, 112442146938, 113852416532, 13124567397, 73892757976, 110351745163, 124205400385, 81425203310, 265158971, 63259869679, 75058708992, 140105482304, 36718510397, 89302172019, 94074503556, 15741026390, 34480259155, 59939225754, 116462256197, 143483994443, 151497408603, 31867273545, 5882446172, 8278704453, 83156271443, 178896699793, 2203976009, 108400017842]
  | 7 => [112343580783, 130053636236, 138057220484, 154152796640, 77440352367, 144341336503, 55933927772, 133862326554, 167064174929, 5612765502, 97471299687, 10908795141, 34729885794, 74979541321, 97841381445, 23535550789, 27591704939, 38947324019, 145121149479, 89776783832, 138693116204, 12129730629, 62255530302, 150477799454, 155355906389, 1254752578, 22002008094, 165116838219, 550502594, 117390180557, 36508074443, 153973621163, 179807518797, 63462244421, 120773411301, 161794556456, 71978123386, 126140350848, 126657757249, 154005733617, 232325189, 46141800826, 54196895813, 75121688713, 54616784975, 142477427018, 139950620741, 112472162444, 149718434041, 56948097382, 98803187998, 149059272795, 170640474177, 23063822720, 70622052496, 98697019456, 108421579081, 58891305089, 95022350717, 136609005850, 156568912263, 133393678419, 57518915996, 93317890078]
  | _ => []
def S127_cpT_L7_g6 : Nat → List Nat
  | 0 => [169993306442, 28685303919, 16857563418, 31964463418, 139423580509, 7974682948, 142406647981, 156988473906, 176691347525, 74670211102, 151533846605, 168283406448, 1798570311, 23843504319, 31213617396, 40820080749, 109208142152, 131184132173, 139749687404, 158590304325, 75947180154, 87281238127, 117479374917, 110772224199, 126420779137, 114653069824, 171529535603, 173820084226, 25529811023, 166756745281, 149937193512, 32910737473, 69210210634, 112582394181, 156859891871, 14786101594, 102402228276]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | 2 => S127_cpT_L7_g2 (c % 8)
  | 3 => S127_cpT_L7_g3 (c % 8)
  | 4 => S127_cpT_L7_g4 (c % 8)
  | 5 => S127_cpT_L7_g5 (c % 8)
  | 6 => S127_cpT_L7_g6 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [31587828054, 123712045314, 261308743791, 319778521412, 153346703844, 50981306823, 335995994663, 258886729807, 325719163294, 27888648614, 155238137939, 189800972543, 221801218608, 193943961756, 239720333715, 253928669757, 77443301459, 18523095298, 284099346690, 202060857920, 5281611874, 37822923303, 278747807813, 65367310906, 212578074904, 317063299338, 72888287654, 131262644293, 180832567876, 209236328932, 269103989150, 157143531694, 116808089674, 318651302465, 170262396958, 125796942182, 289845084234, 110019149922, 179251249250, 172857426242, 298833936742, 222501929283, 229325078607, 324910448714, 20849557959, 35945119900, 305864245799, 338913657337, 75579916318, 102188450195, 159867535892, 221823500543, 333899301222, 22331130319, 45225607556, 168856388074, 168920285439, 181974008230, 260125688131, 52003078725, 340929610150, 205961167002, 87399793220, 121280987391]
  | 1 => [259335782979, 170229629007, 288098484645, 312899797576, 314395000930, 81850532247, 328664154452, 213451010, 74292002846, 127011782830, 134466437197, 254726570128, 118625600064, 46487372081, 65922400561, 94139711565, 141346013489, 250433241186, 256811270551, 197588353528, 282093355558, 284503834693, 196503077447, 172094652832, 56841011767, 194423423175, 195135144194, 204854984781, 288431931901, 63309938861, 78259159406, 97332298302, 103399096418, 115156451694, 235530551326, 134923813008, 250677559625, 293100716109, 94464770615, 275605946771, 91347550740, 281764888645, 16654074407, 100336402922, 279807328325, 132119331333, 149285044566, 341538963877, 103958446149, 322275115266, 51719438758, 93208838628, 112643867108, 181575549005, 185035653189, 188067480036, 9511764544, 305568874885, 21277573197, 163378495895, 167184695712, 196010312185, 303532737089, 315891319239]
  | 2 => [203485348416, 8452964435, 15259402323, 139860836927, 262810173523, 295726875012, 341357625421, 316264481110, 58231095576, 144148201541, 156959899725, 164594516343, 164600545789, 171867111811, 290914238806, 24102043906, 141553697110, 248575623426, 116432437827, 284923789733, 249779782043, 256670957637, 48127410542, 170073129029, 222792581630, 246044295754, 305869619784, 38686556677, 272481779810, 85016641802, 127439798349, 287403540891, 63651119181, 88659394976, 229808275866, 73751921056, 102324699205, 210099962433, 292341678446, 311509254213, 144618226053, 96829571352, 136540127309, 230914589004, 292143366402, 191960449282, 224885801511, 236044354112, 316811706757, 336246735237, 13868269955, 133078057349, 138677780510, 84730052950, 150230401542, 151206166874, 142757724237, 147789840969, 245214675524, 126609654278, 132459135364, 182855205273, 311347970458, 319203246661]
  | 3 => [338822496339, 309371208212, 125318135887, 167524499844, 220265906245, 221882679375, 143798173726, 2481586752, 80359326206, 173519143328, 261779489231, 226927116743, 277955412042, 33554104403, 237349634632, 262209929582, 235756257535, 246681174526, 286298275923, 276405682726, 287250055746, 306685084226, 103516406338, 175511502946, 121383289412, 7964852293, 116282098078, 38961610782, 188320251973, 271887630448, 213453701150, 225897807941, 271266349470, 304315761158, 2933195010, 271657664542, 118398451967, 227184869771, 333089341614, 89447924246, 321193378199, 30755455132, 180662436182, 339353666114, 101400969786, 292571381829, 56298963021, 81540022614, 112680501825, 81394467398, 206078149024, 278629974099, 161547223618, 280367595975, 332084281686, 136722448583, 322415428093, 117783986758, 61266199046, 110687289849, 122071351326, 174664646725, 141020430366, 196501438981]
  | 4 => [294436405827, 24965677311, 27040481310, 185666634052, 273906336060, 161292419468, 213007991239, 231566803360, 239120941133, 247743971744, 88465015316, 197361992087, 223752421831, 319036129310, 321152549219, 336873062705, 97453867498, 140170690974, 305329602971, 63004803155, 194284552602, 58063061297, 262637944901, 289432404066, 228726079743, 78994932221, 111456288866, 184840814748, 107160797267, 244110917730, 17648976432, 57448202498, 134068961366, 114706678278, 130653684222, 150088712702, 177379672369, 187741896734, 225512325630, 72670052869, 145102995525, 173096435781, 254204969326, 340977582654, 329914646702, 55009149383, 134955729359, 137669378458, 107735417248, 164740464982, 244083458625, 290579022329, 4021092842, 21874999621, 232022803011, 121295470675, 267548230182, 199805829462, 250643349573, 336153870366, 298098229317, 302118076499, 52687733287, 58091504134]
  | 5 => [141113557395, 174961459775, 211001147971, 279198171716, 49433281085, 132101898661, 290983248016, 259657498707, 87753097638, 224101138916, 104135524763, 113176805954, 247544807998, 113124376674, 270748155987, 143162998814, 160206094591, 307645448558, 216652382537, 306476351586, 161016774735, 297364815941, 14921302438, 39138558210, 104823980495, 27913486366, 221081698646, 254594580557, 8678605187, 227864805445, 159000298042, 289408483426, 24143200670, 43578229150, 101887312451, 119001842078, 50058362949, 234467099208, 295860896323, 251030274414, 335377989715, 217458606409, 88772051268, 172752109677, 270912913485, 182780559615, 104989524390, 317685236121, 36683776581, 314531053971, 324434722846, 52672593989, 96389759059, 158924866086, 91526201919, 16675110981, 260518052390, 131455123539, 267803164741, 299075698786, 328413741139, 112860135834, 144881745989, 164073963597]
  | 6 => [263256736102, 141034324552, 323620831564, 131375563127, 249072452166, 334651982212, 162763964803, 184829870178, 230484935173, 287901745221, 304412557687, 63027151106, 294826082836, 328419902019, 58949173503, 58838614090, 289066189374, 152847122964, 265550299552, 339477922167, 67827466598, 151019585605, 161835975146, 164919902277, 174435009017, 276510146969, 296145584474, 51797688586, 74857775526, 105251995725, 121164267618, 224834683146, 176385950271, 250137608779, 260286644627, 127270387742, 314133905817, 34478489669, 259900047626, 268627476984, 38966853890, 136873443472, 289165082703, 331068473602, 51632472624, 94857134659, 64485327190, 123974910341, 29345120367, 172003164549, 311351181395, 152884609606, 191998067238, 240946708557, 29015736852, 70930530759, 112230531141, 16021520934, 38004589034, 55858495813, 271313797703, 2955280639, 76566888525, 121086148638]
  | 7 => [130075000930, 40149385246, 230724993610, 244736458826, 208944955967, 39963001253, 59398029733, 134821642661, 72479211603, 111206793246, 298160292400, 9033417070, 14004322693, 80294772834, 105915023865, 114095555069, 154863665494, 94413259330, 281528304190, 177092755630, 287795905044, 23950655571, 44455231518, 105359737336, 49819484615, 224889799140, 26337149507, 82297094213, 82668879941, 140425101816, 41858302210, 75285790797, 95885262922, 184624873555, 157323559167, 310901539279, 69449351750, 261545984510, 204840697939, 331496489037, 282497712211, 298849206856, 341086700093, 94819123655, 175647555783, 312519557690, 331954586170, 17177051654, 84533903933, 128785908282, 163280257597, 285138354726, 216764055807, 334809661509, 306909151642, 340216578371, 163640181102, 213589753925, 230541885806, 282513113368, 326285459533, 243084820846, 52735443013, 63890784511]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [65965588510, 203904844231, 265957409090, 30660297213, 61724295510, 222600561225, 199261159753, 219275919892, 45946372484, 200981348526, 227331277318, 8736080282, 105505095763, 124046934095, 154309100102, 175017820744, 257665925529, 98208383342, 192160464975, 309503918157, 74128622102, 133638258718, 246550626700, 117920039421, 150381396066, 267088232790, 58025640034, 199926743619, 239737307591, 172994068566, 186830619156, 86816064020, 305248010323, 161132577285, 195819471338, 43748098388, 212021542981, 307726844367, 155035500958, 276777402778, 280935334310, 143226503510, 194025488934, 204764610865, 1098646077, 172627460179, 115520045565, 298322690117, 211961774612, 69524062759, 207761572039, 186868105798, 197199528454, 228299178063, 234579165340, 132430299482, 298582605907, 73650274759, 283241349671, 26499547205, 55497392272, 129764688389, 266606149662, 107856330908]
  | 1 => [126726897747, 189115531814, 83282887052, 14295761351, 312290902382, 318306714022, 46765769009, 122096976238, 159867273295, 251486077412, 118348251532, 161511899715, 334375813542, 199941881935, 216640651588, 220660498515, 336289923141, 257959919646, 300898583060, 85958394429, 148079051261, 256478871621, 111365390510, 178199920723, 84953858222, 104388886702, 179812499630, 198737526867, 74702783044, 295277756976, 103032488441, 110590231078, 78990147614, 95682757158, 44493832391, 271516762142, 127697158468, 66624421971, 93487235556, 221705666815, 322770633159, 135893221455, 279376953699, 79559196871, 245754560595, 287595233605, 77724582044, 208409002082, 337564270661, 208879681622, 23454614083, 139588468880, 275954925598, 55600218181, 317000712547, 332832703048, 227320201415, 8814657925, 246351200286, 313949618758, 118517400125, 204786041155, 244453933139, 282908033366]
  | 2 => [85453439074, 336179495278, 31509840452, 201844982320, 202999070797, 301433028996, 9599713785, 6463357498, 192738624039, 243813515343, 1476395558, 326826852421, 195449979430, 14932181075, 97874280703, 142058586189, 321556447648, 255130468668, 287691505993, 99393142853, 322058977424, 49997545555, 150681485719, 189944692805, 24064819525, 338968379967, 171897782302, 178946245019, 317090103685, 156724625485, 184595841514, 185369231683, 293072666654, 310948266324, 6069485934, 25504514414, 100928127342, 187935096930, 299211751827, 166195494942, 305487806638, 216393384468, 307552584184, 327036436563, 29444670016, 77891961090, 162900017541, 21603549267, 250085441794, 269520470274, 25989546501, 39125123639, 42141155411, 66351792386, 182360015433, 80841343074, 145464492130, 247637934360, 228008985126, 268974031166, 61054910880, 78152597573, 85779480963, 151155638341]
  | 3 => [197402952257, 18049991022, 287528452674, 4841078861, 122960609812, 220503408709, 124423766345, 159481987170, 214557327443, 275972489792, 197637964118, 324921131350, 159489130825, 294969213194, 20558053701, 153020662269, 163748184581, 253497639462, 107639275942, 154904953295, 232703328598, 220152004974, 239587033454, 315010646382, 36418355566, 92338127190, 46990426501, 7778140567, 32531939909, 232063893915, 291784163358, 121222201413, 121593987141, 251855503755, 257300103266, 259892904496, 55647732099, 271091368005, 255994495559, 265651355980, 294923862114, 321958051996, 26753171486, 73406087543, 14727249999, 86528229798, 129666253350, 288930923006, 294597951518, 119682761274, 279424794703, 324948329035, 69996183876, 100607918496, 156911665221, 251674099810, 255689163007, 337043128852, 41576104241, 54499607105, 17428775490, 87836721731, 11089084696, 107938381893]
  | 4 => [218511049107, 283802140828, 41571319838, 247266672738, 16858677637, 23083811132, 65506967582, 69585404413, 109683933639, 178793546191, 256134807955, 316891529798, 234317021253, 6477120065, 235828478512, 246006284704, 312019189858, 43583209977, 89175818800, 202274505091, 130932081150, 132219535437, 79460630597, 285475733900, 327898890270, 55596286294, 57960955987, 109803405892, 124938748326, 135653621858, 182947610703, 12268667135, 88297570788, 91327496773, 40062746698, 331973197922, 133376639485, 49051598946, 21560295522, 1504182355, 215846158510, 23600890266, 72201076819, 78004944926, 188949398090, 56075747397, 186766983242, 195661463857, 337242620060, 86993797150, 233977413662, 278102475261, 280775492116, 123980480610, 154445152765, 182420439454, 226573156938, 126920360391, 41980330439, 183917084741, 246686679239, 289109835845, 292575314003, 331192402375]
  | 5 => [102599229903, 129415840069, 129436156048, 281621430781, 12893749317, 153385959503, 278720348237, 70969524775, 280627445916, 330517512222, 172363940254, 16425877587, 17286692933, 106034889126, 242382930404, 311900438917, 208333242480, 156944106004, 185782108567, 81760026966, 148827341222, 311730241923, 24421597598, 26368148036, 248540824125, 28428796244, 255565758788, 249014517790, 277408580005, 94290509901, 230638551109, 54541549893, 185958203490, 187004158461, 287481135654, 62766055887, 82201084367, 153983647774, 157624697295, 217125027923, 234847797822, 259548184645, 298440982851, 340768129346, 67302916438, 96788611527, 162972500066, 273089954368, 23506387519, 136961786222, 61090169349, 336064741699, 83418939591, 324423254591, 6052380977, 96155533728, 232503575105, 118484304071, 269006274643, 282338787906, 261725290883, 247804788822, 307308527646, 210225463365]
  | 6 => [32353026582, 186064830547, 223813632074, 38280560982, 111227896388, 266245308615, 200705114142, 210405490765, 210898256197, 203469422938, 69976785430, 73345925462, 179657179712, 209693966366, 224007028813, 102346850711, 125013655696, 295660618312, 121820217923, 52773847524, 102296387926, 108767281235, 286464475720, 27982103104, 281804275795, 222936236421, 326616613193, 291568550254, 198240240037, 316869640275, 89513132130, 135058293316, 288760463458, 315165770115, 128337314376, 180663812165, 299073732706, 1568604334, 274333630968, 52234879398, 91944452670, 127658492326, 143786902084, 193560379478, 327787937871, 326858375578, 97216626765, 243123749280, 12720275872, 149068317249, 57248645378, 60528656467, 60601008205, 102951813232, 261566627870, 289010548994, 308445577474, 105276899586, 187206599063, 317393076799, 40201683290, 171058331731, 258550595971, 70504088061]
  | 7 => [247280501254, 279448125835, 314758988308, 262873153619, 296674263614, 299985731926, 40241398181, 75267047770, 76215288163, 193374585410, 276376715653, 24202444877, 250751877378, 317813030981, 321695907909, 125742416382, 128962396239, 141596819533, 2345271871, 56698798535, 143889465413, 262883377235, 149690974624, 62514659845, 163626942875, 39954481729, 172615794786, 211752124758, 97580024224, 175293792339, 233928065601, 47369289983, 288052543875, 27315208558, 68808147027, 218748879173, 219761541509, 279596761411, 326169592124, 85915533701, 210359156819, 219765604759, 110691024965, 200466563622, 302346404422, 38174261644, 332092211525, 26201423902, 201884631123, 258794258841, 15570829381, 246815064642, 312797954618, 248873091647, 116180386187, 243463553412, 297821732943, 337472062016, 271169094150, 57489883711, 127805554844, 151245750667, 222230086218, 279827775998]
  | _ => []
def S127_cpT_L8_g2 : Nat → List Nat
  | 0 => [302866170311, 95073665541, 215917789500, 108921291076, 195836772421, 16100557376, 17435853332, 130139029920, 266487071297, 297831957056, 190199890498, 263557349885, 26424705514, 47730458904, 60964601939, 268083396677, 19231932830, 50014191896, 146863489093, 187654340677, 257436156307, 55783784837, 221415604708, 43319164958, 113935843895, 160861847621, 162901852476, 222116053502, 36778213886, 295059915155, 213640675904, 71420346512, 197967216956, 320802521543, 340237550023, 137068872135, 171804852640, 252256780684, 32924303937, 269948420670, 305711087714, 110885273925, 221872717903, 51193774335, 20116472197, 230438928470, 172301746685, 315805532502, 42698277434, 233995698749, 295316226630, 165358731362, 193658356175, 238149959710, 309629026891, 92330197022, 151694147740, 247138812246, 317027582461, 173317292446, 192073564735, 234719478170, 243231097006, 307505856928]
  | 1 => [329578119578, 50985828762, 299691475399, 334092632133, 90218693118, 200203829738, 213467726023, 264084718119, 306874614171, 48793780479, 266922033231, 138943856723, 191113592915, 45356351571, 141035307332, 299150082470, 161572913231, 51818856517, 155141603846, 174576632326, 226178957395, 250000245254, 323515711793, 256527172093, 210008014934, 56211800143, 70735167565, 214218900039, 33603518974, 12566528570, 186513162814, 85232255150, 6240993378, 183674470816, 217387434014, 66533720208, 133435424912, 163437937224, 251842658887, 118676980017, 133215617101, 226796241478, 269563658309, 140713263433, 183906074707, 275744883030, 18860343828, 237360382294, 81352786175, 162628436037, 27849196010, 205983580440, 13055426590, 105728704899, 111101870154, 178655461453, 271591997549, 86516695149, 120090722662, 254066294814, 272032727619, 11574378526, 140628328790, 35051733413]
  | 2 => [163692151206, 226965520957, 233494085776, 163594174562, 36531798046, 308327874639, 164346724718, 259438870611, 77399327294, 12832932164, 273810326084, 246875488588, 271372911166, 333790969925, 29050405286, 165398446564, 188007186941, 241746117017, 35666657436, 55101685916, 130525298844, 236955828303, 90860356006, 82985746982, 245990556223, 242394530138, 284817686558, 290197602402, 66939650437, 92572418078, 51419349524, 88545231153, 154681540638, 209910235546, 60408201706, 327821361250, 237437648979, 325448827202, 80002679368, 6347882862, 293397659977, 12994543685, 261861343621, 307608289850, 189137093029, 129617297795, 165505663561, 254634164303, 189147972144, 152557781567, 158445535805, 250363838722, 303931916862, 326347391546, 336457105958, 144868770117, 200571027865, 207394177107, 336919069253, 203129422409, 232485486678, 259154378864, 135266697700, 184762499645]
  | 3 => [233972367437, 37377999426, 27309703251, 238194786713, 240013017167, 80764010838, 203792122181, 96173752578, 200346697811, 327091880080, 21409301030, 209983438931, 109429195261, 164862427720, 167991115850, 229137580130, 235412062291, 318373233035, 168551120994, 261661065571, 70369149502, 90828243333, 165007589453, 301355630671, 333631390263, 341489353120, 183183409636, 257103954003, 258004091160, 315301822853, 63127552077, 289676984578, 24276959572, 205933314078, 181191049293, 220430401902, 627769421, 88973246543, 335839101194, 72751186064, 106671571027, 156448129366, 43859181910, 89600753747, 86294397183, 107733254227, 258686648709, 267937120806, 271169814605, 78924546390, 215272587294, 110263599636, 231413907525, 40686059934, 218644087354, 146869584327, 197421433416, 46244626992, 61266592322, 192499023949, 279452451391, 54495936581, 148914831615, 152643895407]
  | 4 => [258895053351, 19278528621, 115875774806, 126709727574, 14519828549, 135694712901, 293960417702, 13589807491, 14828831052, 33024835971, 108448448899, 323202253189, 93836214355, 1849164350, 164158308670, 223913706054, 306016223811, 50797805651, 81839784346, 229191909681, 22688628834, 2709586245, 5791088709, 128901578835, 329307914818, 302482457085, 99889709139, 80042590382, 111802712453, 209199235622, 151784783958, 216364155384, 264277459267, 272084566586, 286033904134, 310372663871, 162878718415, 2859139327, 69659394437, 189408542806, 250007322707, 127965725127, 130480931398, 185124651517, 324346118676, 294622789937, 333334970858, 116287668254, 170758177223, 202060857427, 328633483294, 197905154582, 116221345869, 202843292158, 215469392442, 269364035670, 158408704407, 16219766814, 152675483725, 272923754579, 236695650387, 293461360723, 127325831245, 149457076368]
  | 5 => [186541277759, 239584215138, 121851347355, 169930850855, 221043294671, 234127949998, 13524926787, 41882681754, 130840199266, 211376210175, 218745995837, 91691876861, 275200213321, 278611689502, 40097743426, 204996215206, 252392833223, 341344256484, 87718887679, 98616541751, 118086369830, 159475106203, 305847140431, 155563000381, 333604979097, 96688341075, 168463958114, 166574162003, 179960414532, 222383571013, 200498020463, 255533973911, 1158218094, 329735929925, 331629264965, 166558957724, 295452279293, 315676361159, 248933122134, 259265200708, 258778202210, 172711543294, 200795160979, 195246751842, 63044452815, 245174173954, 50787778643, 224248594992, 239822635077, 32003326457, 223371330087, 291448095025, 109656014931, 181442773524, 62130225725, 92337471557, 190431625706, 258436694438, 88261591365, 96332808606, 120277893375, 144721379411, 276481507358, 281331171411]
  | 6 => [75814600734, 150026977354, 192450134046, 291555312027, 204865566, 324302864664, 159015829862, 9193717858, 54730686919, 74165715399, 149589328327, 25903891009, 16692674884, 155243577710, 182898327807, 265054585382, 34651111974, 319665799685, 44518867118, 119393419333, 129995112703, 171233509962, 29871767621, 51758039364, 215240737134, 224687685730, 338169561572, 194287305100, 210260983877, 226932294141, 288295813702, 81170858488, 143499198533, 286312497229, 335243903383, 209175576922, 220983788100, 252717433174, 262629883934, 329122709602, 105864757637, 94127391062, 267853431371, 309458042910, 329623142498, 43355930949, 66201059742, 168514814035, 84481933381, 140813337136, 252235022916, 131651600453, 171621810726, 201876308045, 305477190219, 57957548115, 108122865694, 145364222484, 33078247846, 142563475539, 210551964165, 119510860326, 155498250439, 156209971458]
  | 7 => [166960169536, 249506759165, 24384766021, 164464427590, 245617328544, 142517207365, 211752386889, 232289992781, 289288945922, 223011209325, 218506330686, 301535330402, 177401168283, 280725094723, 86480912414, 319752568911, 31699501616, 327444857416, 116182483042, 144482107779, 285154279819, 225673085488, 338608586850, 33427816953, 217997639757, 129753350533, 317914612044, 125669343607, 125675373053, 296029061203, 338452217967, 2089156706, 125936599123, 126276534638, 146206949718, 158098194774, 152069866022, 209650450690, 219945108029, 14637138454, 97121206806, 183715037764, 328213725591, 217745784901, 232663679053, 261308285251, 112152609189, 289517470103, 53664612421, 61928964628, 62647501370, 46091469066, 213916647766, 48484647241, 66629075021, 63399526469, 128525860947, 217578602526, 292761698809, 105693053317, 331875746108, 13165920663, 248982012246, 83550011721]
  | _ => []
def S127_cpT_L8_g3 : Nat → List Nat
  | 0 => [94985650708, 18745851934, 153035276546, 305944920319, 336637132830, 19189268738, 127267504453, 258232091184, 24056824384, 65986822649, 136993964448, 2483028357, 76600640071, 213454553200, 96113721917, 187839938815, 329303982149, 47361687892, 153231818850, 179717013870, 132508483926, 213160624302, 35064184909, 188184133974, 296442462277, 47544860828, 154646872396, 196758209096, 283673231682, 211644317765, 82020860325, 146788712980, 189712236876, 59887387201, 329436693030, 24669323824, 183578329510, 259693740439, 321296990530, 76131402306, 140983795742, 158705648134, 239030239306, 308642382166, 10589110694, 57854788047, 123101839726, 139502747717, 196831084799, 138626203953, 276011483668, 321080918471, 86536094266, 200171323979, 322279309894, 327201522053, 190709891158, 285000335850, 340789690451, 149395079237, 13725860229, 33160888709, 108584501637, 309068169748]
  | 1 => [10934419877, 186972635205, 228333650006, 336471785827, 63348736574, 135001801221, 224049758717, 313418842630, 95229771853, 170067165600, 205605306918, 272278618526, 306415206977, 11442258470, 13934264871, 179347718676, 155146453069, 176546972064, 234997875098, 48999629222, 185347670500, 206772305997, 55144874014, 147530186829, 283490255357, 311848861779, 162026750294, 166897648148, 16517235013, 175886500330, 75762499658, 168549744723, 211940147663, 335217426501, 185622987207, 229724127742, 250301317375, 130616984061, 155420000774, 110827864138, 158038294558, 146741461316, 162514796849, 200195768397]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | 2 => S127_cpT_L8_g2 (c % 8)
  | 3 => S127_cpT_L8_g3 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [9867203641669, 10524032303248, 2488473157730, 10183492239504, 737021001811, 8500831912261, 7303573143696, 8975814689093, 7210177658963, 972466749584, 10247106593093, 12578882584901, 4613439291536, 8943506751632, 4419298918544, 925686628450, 8151599480976, 12471049781573, 2347835720005, 1979711422547, 2085208981829, 3061553823842, 8521941057619, 262952255586, 9499586199696, 3356500885829, 9813914550597, 3090388877456, 4991699583120, 5330070667408, 11362753249363, 2610828149061, 4603023917200, 6692677484869, 10660365729875, 11085206454597, 6176371835024, 2333157228642, 8049856086160, 523558125651, 1091229057168, 3154947735877]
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
  | 0 => [0, 0, 3, 5]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 8, 9, 10, 11, 12, 12, 17, 20, 20, 22, 23, 24, 26, 27, 32, 32, 36, 37, 39, 41, 42, 44, 46, 48, 48, 49, 53, 56, 58, 58, 63, 67, 67, 68, 69, 72, 75, 78, 80, 83, 84]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 7, 10, 12, 14, 15, 16, 18, 18, 18, 19, 22, 24, 26, 28, 31, 33, 38, 40, 42, 45, 47, 52, 55, 57, 57, 59, 62, 63, 66, 67, 68, 70, 74, 75, 75, 77, 78, 79, 83, 90, 96, 98, 101, 104, 107, 109, 110, 111, 111, 113, 116, 117, 119, 119, 120, 122, 123, 126, 127, 127, 133]
  | 1 => [133, 135, 137, 138, 140, 143, 147, 149, 153, 155, 156, 158, 159, 163, 164, 166, 166, 168, 168, 172, 175, 176, 178, 180, 181, 184, 187, 187, 188, 190, 192, 195, 197, 200, 201, 204, 206, 209, 211, 212, 213, 215, 218, 219, 219, 222, 223, 225, 228, 233, 234, 235, 238, 239, 243, 245, 246, 246, 249, 252, 254, 256, 257, 260]
  | 2 => [261, 264, 264, 266, 268, 270, 273, 275, 277, 277, 281, 286, 288, 290, 295, 297, 301, 302, 302, 306, 306, 307, 309, 310, 311, 313, 318, 320, 321, 322, 329, 330, 331, 331, 332, 334, 340, 345, 349, 350, 353, 354, 356, 358, 360, 362, 362, 365, 368, 369, 370, 371, 374, 377, 378, 378, 381, 382, 383, 385, 386, 389, 393, 395]
  | 3 => [396, 399, 403, 406, 406, 407, 410, 410, 412, 414, 416, 418, 420, 423, 426, 427, 430, 434, 435, 435, 440, 443, 446, 447, 450, 451, 454, 454, 455, 456, 457, 459, 463, 465, 467, 469, 470, 472, 472, 472, 476, 478, 481, 484, 484, 485, 485, 486, 487, 494, 496, 497, 500, 505, 505, 506, 508, 509, 510, 512, 517, 520, 521, 522]
  | 4 => [524, 527, 528, 529, 530, 532, 535, 536, 539, 541, 545, 547, 549, 551, 555, 559, 560, 560, 561, 562, 565, 567, 568, 568, 569, 573, 574, 577, 578, 579, 582, 587, 590, 592, 592, 597, 599, 602, 602, 604, 608, 610, 610, 610, 611, 611, 613, 613, 614, 616, 616, 617, 620, 627, 630, 630, 632, 633, 635, 636, 638, 638, 639, 641]
  | 5 => [644, 646, 648, 650, 652, 655, 658, 660, 661, 662, 663, 664, 667, 670, 672, 673, 675, 676, 678, 679, 680, 682, 682, 682, 686, 687, 691, 693, 696, 699, 701, 703, 705, 706, 708, 709, 712, 715, 716, 717, 718, 720, 722]
  | _ => []
def S127_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 2, 7, 7, 9, 10, 11, 14, 16, 21, 21, 24, 26, 26, 29, 31, 33, 34, 35, 37, 37, 38, 40, 41, 42, 43, 44, 47, 50, 51, 55, 55, 57, 59, 60, 62, 63, 64, 68, 70, 71, 73, 77, 77, 79, 81, 83, 86, 89, 94, 95, 99, 99, 100, 101, 104, 105, 107, 111, 112, 114, 116, 116, 118]
  | 1 => [121, 121, 123, 124, 126, 128, 130, 135, 135, 139, 141, 144, 145, 147, 148, 152, 154, 157, 159, 161, 167, 167, 169, 169, 172, 173, 174, 176, 178, 180, 182, 185, 189, 194, 195, 195, 195, 197, 198, 200, 203, 204, 206, 209, 211, 213, 213, 215, 218, 221, 222, 223, 225, 227, 228, 234, 238, 238, 239, 241, 242, 244, 245, 247]
  | 2 => [251, 255, 255, 259, 259, 263, 263, 266, 270, 270, 272, 273, 275, 280, 282, 282, 283, 284, 285, 287, 288, 289, 291, 292, 293, 295, 301, 304, 308, 312, 312, 314, 317, 318, 319, 321, 324, 325, 329, 333, 335, 338, 339, 339, 341, 342, 346, 349, 350, 354, 354, 355, 357, 357, 359, 359, 363, 363, 366, 367, 371, 374, 377, 379]
  | 3 => [383, 385, 389, 391, 392, 393, 394, 397, 401, 403, 406, 407, 410, 410, 411, 412, 413, 415, 420, 424, 426, 428, 429, 429, 432, 432, 433, 434, 437, 438, 443, 443, 444, 445, 448, 448, 453, 455, 458, 459, 461, 462, 462, 463, 464, 464, 466, 471, 475, 478, 481, 484, 484, 484, 486, 489, 491, 492, 493, 494, 497, 501, 502, 503]
  | 4 => [506, 507, 510, 515, 517, 518, 521, 524, 528, 529, 531, 534, 536, 541, 542, 544, 545, 546, 546, 546, 550, 553, 554, 557, 558, 559, 560, 562, 566, 570, 570, 572, 573, 574, 575, 577, 578, 579, 580, 581, 582, 582, 584, 590, 591, 594, 594, 598, 599, 605, 608, 612, 613, 615, 616, 618, 622, 627, 628, 632, 636, 638, 640, 643]
  | 5 => [643, 645, 647, 648, 652, 653, 654, 656, 659, 662, 663, 664, 667, 668, 669, 672, 674, 674, 676, 677, 678, 680, 681, 686, 687, 687, 690, 693, 694, 696, 697, 698, 701, 702, 704, 705, 706, 707, 710, 711, 714, 718, 721, 724, 725, 730, 731, 731, 732, 735, 737, 738, 739, 741, 744, 747, 748, 752, 755, 755, 757, 758, 760, 762]
  | 6 => [763, 765, 769, 775, 776, 777, 777, 778, 785, 787, 789, 790, 790, 791, 794, 795, 797, 798, 801, 804, 806, 807, 812, 814, 814, 814, 816, 819, 820, 822, 824, 826, 829, 831, 831, 833, 834, 836, 838, 840, 842, 843, 848, 851, 854, 854, 855, 856, 858, 860, 865, 867, 869, 870, 872, 877, 881, 885, 887, 890, 893, 895, 897, 898]
  | 7 => [900, 904, 905, 906, 912, 916, 917, 918, 920, 921, 922, 924, 928, 929, 932, 934, 936, 938, 942, 943, 945, 949, 950, 952, 954, 954, 956, 958, 960, 962, 965, 968, 969, 971, 973, 975, 977, 979, 979, 981, 985, 985, 988, 989, 989, 993, 997, 997, 998, 1001, 1002, 1003, 1006, 1009, 1012, 1014, 1014, 1015, 1017, 1018, 1018, 1018, 1019, 1021]
  | _ => []
def S127_cbT_L7_g1 : Nat → List Nat
  | 0 => [1026, 1028, 1029, 1030, 1032, 1032, 1034, 1036, 1039, 1041, 1041, 1043, 1046, 1048, 1050, 1052, 1054, 1054, 1054, 1055, 1056, 1059, 1062, 1062, 1067, 1068, 1069, 1070, 1072, 1076, 1081, 1086, 1088, 1089, 1089, 1091, 1091, 1094, 1096, 1096, 1099, 1100, 1101, 1103, 1106, 1108, 1108, 1109, 1111, 1112, 1115, 1119, 1120, 1122, 1124, 1126, 1130, 1131, 1132, 1134, 1138, 1139, 1142, 1143]
  | 1 => [1145, 1146, 1150, 1153, 1154, 1155, 1155, 1156, 1157, 1161, 1163, 1167, 1169, 1170, 1172, 1173, 1175, 1175, 1175, 1179, 1181, 1184, 1188, 1189, 1192, 1195, 1195, 1196, 1200, 1206, 1208, 1212, 1214, 1215, 1217, 1220, 1222, 1222, 1223, 1225, 1227, 1227, 1228, 1230, 1232, 1234, 1237, 1239, 1241, 1241, 1243, 1245, 1246, 1247, 1249, 1253, 1254, 1259, 1260, 1265, 1268, 1269, 1270, 1275]
  | 2 => [1275, 1280, 1283, 1287, 1291, 1292, 1295, 1296, 1298, 1300, 1302, 1305, 1308, 1310, 1313, 1314, 1314, 1314, 1318, 1322, 1323, 1323, 1327, 1330, 1333, 1336, 1337, 1338, 1341, 1341, 1343, 1344, 1347, 1349, 1350, 1351, 1351, 1353, 1354, 1357, 1360, 1360, 1362, 1363, 1365, 1367, 1370, 1372, 1377, 1378, 1379, 1381, 1384, 1386, 1387, 1387, 1387, 1391, 1393, 1394, 1395, 1398, 1401, 1402]
  | 3 => [1403, 1404, 1409, 1410, 1414, 1416, 1418, 1422, 1424, 1425, 1426, 1428, 1432, 1433, 1433, 1436, 1438, 1441, 1443, 1447, 1448, 1451, 1451, 1452, 1454, 1459, 1459, 1460, 1462, 1462, 1463, 1464, 1466, 1467, 1468, 1468, 1470, 1473, 1475, 1476, 1476, 1480, 1480, 1482, 1484, 1488, 1489, 1491, 1493, 1495, 1495, 1497, 1499, 1503, 1506, 1507, 1509, 1513, 1515, 1518, 1521, 1523, 1526, 1529]
  | 4 => [1529, 1532, 1534, 1536, 1541, 1542, 1543, 1548, 1551, 1553, 1557, 1559, 1561, 1561, 1562, 1564, 1567, 1569, 1571, 1571, 1573, 1575, 1578, 1579, 1581, 1584, 1588, 1589, 1591, 1594, 1594, 1596, 1600, 1603, 1604, 1608, 1611, 1613, 1615, 1616, 1621, 1621, 1622, 1623, 1624, 1625, 1627, 1627, 1628, 1632, 1633, 1635, 1637, 1638, 1639, 1642, 1642, 1647, 1649, 1653, 1655, 1658, 1658, 1659]
  | 5 => [1661, 1665, 1670, 1671, 1672, 1674, 1677, 1681, 1681, 1682, 1683, 1688, 1690, 1692, 1694, 1695, 1695, 1695, 1698, 1700, 1701, 1705, 1709, 1711, 1713, 1714, 1718, 1720, 1723, 1725, 1729, 1733, 1735, 1738, 1742, 1745, 1746, 1747, 1749, 1752, 1754, 1758, 1760, 1760, 1760, 1762, 1769, 1771, 1774, 1779, 1781, 1782, 1783, 1785, 1785, 1787, 1787, 1788, 1790, 1793, 1794, 1798, 1801, 1802]
  | 6 => [1803, 1805, 1805, 1806, 1810, 1810, 1812, 1816, 1819, 1822, 1824, 1825, 1829, 1832, 1834, 1836, 1837, 1840, 1842, 1846, 1848, 1851, 1852, 1854, 1854, 1854, 1857, 1858, 1858, 1859, 1862, 1865, 1866, 1866, 1868, 1870, 1872, 1873, 1876, 1876, 1881, 1881, 1884, 1887, 1890, 1894, 1897, 1901, 1902, 1903, 1904, 1905, 1908, 1910, 1912, 1917, 1918, 1922, 1922, 1926, 1929, 1929, 1931, 1935]
  | 7 => [1937, 1937, 1942, 1943, 1944, 1944, 1947, 1949, 1950, 1952, 1954, 1958, 1958, 1960, 1963, 1964, 1966, 1968, 1969, 1970, 1972, 1975, 1978, 1980, 1982, 1985, 1986, 1988, 1989, 1992, 1993, 1995, 1998, 1999, 2000, 2002, 2005, 2007, 2009, 2012, 2014, 2015, 2015, 2018, 2019, 2023, 2024, 2027, 2029, 2031, 2032, 2036, 2037, 2038, 2039, 2041, 2043, 2046, 2048, 2048, 2050, 2053, 2053, 2053]
  | _ => []
def S127_cbT_L7_g2 : Nat → List Nat
  | 0 => [2055, 2057, 2058, 2061, 2063, 2066, 2069, 2072, 2072, 2073, 2077, 2080, 2081, 2084, 2089, 2091, 2095, 2095, 2101, 2104, 2109, 2110, 2114, 2115, 2115, 2115, 2115, 2118, 2121, 2124, 2127, 2129, 2130, 2133, 2138, 2141, 2142, 2144, 2145, 2147, 2149, 2150, 2152, 2153, 2154, 2157, 2158, 2158, 2162, 2166, 2167, 2168, 2168, 2168, 2168, 2173, 2174, 2176, 2178, 2180, 2181, 2183, 2185, 2189]
  | 1 => [2193, 2196, 2197, 2197, 2198, 2198, 2200, 2204, 2206, 2206, 2207, 2208, 2211, 2211, 2211, 2213, 2215, 2217, 2219, 2222, 2222, 2224, 2226, 2228, 2228, 2230, 2230, 2231, 2232, 2233, 2235, 2236, 2237, 2238, 2240, 2241, 2243, 2245, 2246, 2249, 2250, 2250, 2252, 2254, 2256, 2257, 2257, 2262, 2266, 2266, 2268, 2270, 2272, 2274, 2274, 2277, 2283, 2288, 2291, 2292, 2296, 2298, 2300, 2303]
  | 2 => [2303, 2304, 2306, 2309, 2312, 2314, 2314, 2317, 2319, 2321, 2322, 2325, 2332, 2337, 2338, 2339, 2341, 2342, 2345, 2346, 2348, 2351, 2353, 2355, 2357, 2358, 2362, 2364, 2365, 2365, 2366, 2367, 2369, 2369, 2372, 2373, 2375, 2378, 2380, 2382, 2384, 2389, 2392, 2392, 2392, 2394, 2395, 2397, 2399, 2401, 2405, 2407, 2408, 2409, 2411, 2411, 2413, 2416, 2416, 2418, 2418, 2420, 2422, 2424]
  | 3 => [2426, 2428, 2431, 2432, 2433, 2434, 2436, 2437, 2440, 2440, 2441, 2442, 2443, 2445, 2446, 2451, 2455, 2456, 2457, 2459, 2461, 2463, 2466, 2467, 2467, 2467, 2469, 2469, 2474, 2474, 2477, 2477, 2481, 2482, 2484, 2491, 2491, 2494, 2497, 2500, 2500, 2501, 2501, 2501, 2503, 2507, 2508, 2509, 2509, 2512, 2515, 2516, 2519, 2519, 2520, 2521, 2522, 2524, 2527, 2528, 2532, 2535, 2538, 2541]
  | 4 => [2542, 2545, 2545, 2547, 2549, 2550, 2553, 2556, 2558, 2559, 2565, 2567, 2569, 2570, 2573, 2574, 2575, 2576, 2576, 2577, 2579, 2580, 2583, 2588, 2589, 2593, 2597, 2601, 2608, 2610, 2611, 2613, 2616, 2616, 2618, 2621, 2625, 2626, 2628, 2629, 2631, 2631, 2632, 2637, 2639, 2639, 2640, 2641, 2643, 2647, 2651, 2653, 2653, 2654, 2654, 2656, 2658, 2659, 2660, 2664, 2666, 2666, 2669, 2670]
  | 5 => [2670, 2670, 2673, 2673, 2673, 2675, 2676, 2677, 2680, 2684, 2687, 2690, 2693, 2695, 2695, 2695, 2699, 2703, 2705, 2706, 2709, 2710, 2714, 2717, 2718, 2720, 2723, 2729, 2732, 2736, 2739, 2740, 2741, 2742, 2745, 2749, 2752, 2755, 2756, 2759, 2759, 2760, 2760, 2762, 2764, 2768, 2770, 2770, 2773, 2774, 2774, 2777, 2779, 2780, 2782, 2784, 2785, 2790, 2794, 2796, 2797, 2800, 2800, 2803]
  | 6 => [2807, 2808, 2812, 2814, 2816, 2818, 2820, 2822, 2827, 2828, 2830, 2832, 2834, 2837, 2837, 2838, 2842, 2842, 2843, 2844, 2844, 2844, 2846, 2846, 2849, 2852, 2854, 2856, 2857, 2858, 2862, 2866, 2868, 2869, 2873, 2873, 2876, 2878, 2880, 2881, 2884, 2885, 2886, 2889, 2889, 2891, 2893, 2895, 2897, 2900, 2905, 2907, 2908, 2911, 2913, 2915, 2919, 2921, 2924, 2927, 2929, 2930, 2932, 2933]
  | 7 => [2934, 2936, 2938, 2941, 2943, 2944, 2944, 2948, 2950, 2950, 2955, 2956, 2959, 2963, 2967, 2968, 2970, 2971, 2975, 2976, 2977, 2978, 2978, 2981, 2983, 2987, 2988, 2992, 2995, 3001, 3002, 3005, 3006, 3012, 3012, 3012, 3014, 3017, 3019, 3023, 3023, 3023, 3023, 3027, 3027, 3029, 3033, 3033, 3036, 3038, 3038, 3038, 3039, 3039, 3041, 3044, 3046, 3048, 3052, 3054, 3055, 3057, 3061, 3063]
  | _ => []
def S127_cbT_L7_g3 : Nat → List Nat
  | 0 => [3065, 3069, 3070, 3070, 3072, 3073, 3074, 3077, 3081, 3084, 3088, 3092, 3095, 3097, 3100, 3100, 3102, 3103, 3107, 3109]
  | _ => []
def S127_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L7_g0 (c % 8)
  | 1 => S127_cbT_L7_g1 (c % 8)
  | 2 => S127_cbT_L7_g2 (c % 8)
  | 3 => S127_cbT_L7_g3 (c % 8)
  | _ => []
def S127_cbT_L8_g0 : Nat → List Nat
  | 0 => [0, 4, 5, 7, 9, 11, 11, 13, 13, 16, 17, 19, 20, 23, 23, 25, 26, 31, 32, 34, 35, 37, 39, 41, 43, 44, 48, 53, 54, 59, 61, 61, 61, 62, 63, 65, 66, 69, 70, 71, 73, 76, 77, 82, 82, 83, 86, 87, 88, 92, 93, 99, 102, 102, 104, 106, 107, 109, 112, 114, 120, 122, 128, 129]
  | 1 => [129, 132, 135, 136, 143, 144, 146, 148, 150, 150, 155, 157, 157, 160, 163, 168, 169, 172, 173, 175, 178, 181, 181, 184, 187, 188, 188, 188, 192, 193, 194, 195, 198, 199, 201, 203, 205, 206, 208, 211, 214, 216, 217, 219, 219, 222, 223, 226, 228, 228, 229, 231, 233, 236, 238, 241, 244, 247, 249, 249, 250, 251, 252, 254]
  | 2 => [254, 256, 257, 259, 261, 266, 269, 272, 275, 277, 280, 280, 281, 284, 286, 286, 289, 289, 295, 297, 300, 301, 304, 308, 308, 311, 313, 316, 316, 318, 318, 320, 324, 327, 328, 330, 331, 333, 335, 335, 337, 338, 339, 340, 342, 345, 345, 348, 350, 352, 352, 356, 357, 359, 361, 362, 365, 366, 368, 371, 373, 374, 375, 377]
  | 3 => [379, 379, 381, 383, 383, 385, 387, 390, 392, 395, 398, 399, 401, 404, 405, 411, 412, 415, 416, 419, 421, 421, 424, 428, 430, 432, 435, 437, 438, 438, 438, 439, 441, 445, 445, 448, 448, 449, 449, 452, 453, 456, 459, 463, 465, 467, 467, 469, 472, 474, 474, 474, 478, 481, 482, 484, 484, 486, 486, 488, 491, 492, 492, 495]
  | 4 => [500, 501, 502, 504, 507, 507, 509, 510, 513, 515, 518, 520, 523, 526, 529, 529, 532, 535, 538, 540, 541, 543, 545, 547, 547, 550, 552, 553, 556, 556, 558, 560, 561, 562, 563, 567, 567, 568, 568, 569, 571, 575, 578, 579, 582, 586, 586, 588, 589, 593, 595, 596, 597, 598, 600, 604, 605, 606, 608, 610, 612, 613, 617, 619]
  | 5 => [622, 625, 626, 629, 632, 633, 635, 636, 640, 642, 646, 647, 650, 651, 652, 653, 655, 657, 659, 661, 664, 666, 669, 674, 679, 681, 682, 684, 686, 686, 687, 687, 690, 695, 695, 698, 700, 705, 705, 705, 705, 705, 707, 710, 712, 713, 714, 716, 718, 722, 723, 725, 728, 730, 731, 731, 735, 738, 739, 740, 742, 742, 743, 746]
  | 6 => [748, 748, 749, 753, 755, 756, 761, 762, 763, 764, 766, 770, 772, 773, 773, 777, 780, 781, 785, 788, 790, 791, 793, 798, 799, 802, 804, 805, 806, 807, 809, 813, 817, 821, 822, 822, 825, 825, 826, 830, 832, 834, 835, 836, 839, 842, 843, 844, 844, 848, 849, 851, 854, 857, 859, 861, 863, 867, 867, 876, 877, 880, 880, 882]
  | 7 => [884, 886, 886, 887, 889, 892, 893, 895, 896, 899, 902, 902, 905, 906, 911, 911, 911, 914, 915, 915, 919, 920, 921, 923, 924, 924, 926, 930, 933, 934, 935, 941, 942, 944, 946, 946, 946, 953, 956, 957, 959, 963, 966, 970, 971, 975, 975, 978, 979, 982, 983, 985, 985, 988, 988, 991, 993, 997, 999, 1002, 1005, 1007, 1007, 1010]
  | _ => []
def S127_cbT_L8_g1 : Nat → List Nat
  | 0 => [1012, 1013, 1014, 1017, 1018, 1018, 1019, 1025, 1027, 1027, 1027, 1029, 1034, 1036, 1040, 1040, 1045, 1045, 1047, 1049, 1052, 1054, 1055, 1056, 1059, 1062, 1065, 1066, 1066, 1067, 1068, 1070, 1072, 1075, 1079, 1080, 1082, 1082, 1083, 1083, 1089, 1092, 1097, 1099, 1100, 1101, 1104, 1105, 1105, 1111, 1112, 1113, 1113, 1113, 1116, 1117, 1119, 1120, 1123, 1127, 1127, 1131, 1134, 1136]
  | 1 => [1138, 1140, 1143, 1145, 1149, 1151, 1155, 1156, 1158, 1159, 1160, 1161, 1163, 1166, 1170, 1174, 1175, 1177, 1180, 1182, 1185, 1186, 1187, 1188, 1190, 1191, 1193, 1193, 1196, 1196, 1197, 1200, 1201, 1201, 1207, 1211, 1214, 1217, 1217, 1218, 1221, 1223, 1226, 1226, 1227, 1228, 1234, 1236, 1242, 1246, 1248, 1250, 1251, 1251, 1252, 1253, 1254, 1255, 1255, 1258, 1260, 1261, 1264, 1265]
  | 2 => [1267, 1269, 1271, 1273, 1277, 1281, 1282, 1284, 1285, 1287, 1292, 1293, 1297, 1300, 1301, 1304, 1304, 1305, 1306, 1307, 1310, 1310, 1310, 1314, 1316, 1317, 1317, 1319, 1321, 1325, 1326, 1327, 1331, 1331, 1332, 1332, 1336, 1336, 1337, 1340, 1342, 1342, 1346, 1348, 1350, 1355, 1358, 1362, 1367, 1369, 1371, 1374, 1376, 1379, 1380, 1382, 1384, 1385, 1385, 1387, 1388, 1390, 1391, 1393]
  | 3 => [1396, 1398, 1399, 1401, 1402, 1408, 1409, 1412, 1414, 1415, 1416, 1419, 1420, 1424, 1426, 1430, 1430, 1435, 1436, 1439, 1443, 1445, 1447, 1448, 1449, 1450, 1453, 1453, 1456, 1459, 1461, 1463, 1466, 1469, 1469, 1472, 1474, 1477, 1479, 1481, 1481, 1482, 1484, 1486, 1486, 1486, 1486, 1488, 1490, 1493, 1495, 1496, 1497, 1499, 1503, 1508, 1511, 1515, 1518, 1519, 1520, 1521, 1523, 1525]
  | 4 => [1527, 1531, 1533, 1535, 1537, 1539, 1541, 1544, 1547, 1550, 1552, 1553, 1556, 1558, 1561, 1563, 1565, 1566, 1567, 1569, 1571, 1575, 1580, 1581, 1582, 1585, 1588, 1592, 1595, 1595, 1595, 1596, 1600, 1604, 1608, 1608, 1609, 1609, 1613, 1615, 1616, 1618, 1619, 1622, 1626, 1628, 1628, 1630, 1633, 1634, 1637, 1639, 1640, 1641, 1642, 1644]
  | _ => []
def S127_cbT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L8_g0 (c % 8)
  | 1 => S127_cbT_L8_g1 (c % 8)
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 8, 9, 9, 12, 14, 15, 18, 19, 23, 25, 25, 27, 27, 31, 36, 37, 39, 42]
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
  | 1 => checkCutEntry dom_d2_2 roots_d2_2 9 s ws hint
  | 2 => checkCutEntry dom_d8_0 roots_d8_0 8 s ws hint
  | 3 => checkCutEntry dom_d64_64 roots_d64_64 8 s ws hint
  | 4 => checkCutEntry dom_d72_64 roots_d72_64 7 s ws hint
  | 5 => checkCutEntry dom_d12_4 roots_d12_4 6 s ws hint
  | 6 => checkCutEntry dom_d9_0 roots_d9_0 6 s ws hint
  | 7 => checkCutEntry dom_d1_1 roots_d1_1 7 s ws hint
  | 8 => checkCutEntry dom_d2_0 roots_d2_0 8 s ws hint
  | 9 => checkCutEntry dom_d20_4 roots_d20_4 6 s ws hint
  | 10 => checkCutEntry dom_d32_32 roots_d32_32 7 s ws hint
  | 11 => checkCutEntry dom_d48_32 roots_d48_32 6 s ws hint
  | 12 => checkCutEntry dom_d4_0 roots_d4_0 6 s ws hint
  | 13 => checkCutEntry dom_d12_0 roots_d12_0 5 s ws hint
  | 14 => checkCutEntry dom_d32_0 roots_d32_0 6 s ws hint
  | 15 => checkCutEntry dom_d40_0 roots_d40_0 5 s ws hint
  | 16 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 17 => checkCutEntry dom_d66_66 roots_d66_66 6 s ws hint
  | 18 => checkCutEntry dom_d96_64 roots_d96_64 5 s ws hint
  | 19 => checkCutEntry dom_d6_0 roots_d6_0 5 s ws hint
  | 20 => checkCutEntry dom_d68_64 roots_d68_64 5 s ws hint
  | 21 => checkCutEntry dom_d36_4 roots_d36_4 4 s ws hint
  | 22 => checkCutEntry dom_d17_0 roots_d17_0 6 s ws hint
  | 23 => checkCutEntry dom_d68_68 roots_d68_68 4 s ws hint
  | 24 => checkCutEntry dom_d37_36 roots_d37_36 3 s ws hint
  | 25 => checkCutEntry dom_d36_0 roots_d36_0 4 s ws hint
  | 26 => checkCutEntry dom_d24_0 roots_d24_0 4 s ws hint
  | 27 => checkCutEntry dom_d18_2 roots_d18_2 6 s ws hint
  | 28 => checkCutEntry dom_d96_96 roots_d96_96 4 s ws hint
  | 29 => checkCutEntry dom_d25_0 roots_d25_0 3 s ws hint
  | 30 => checkCutEntry dom_d76_64 roots_d76_64 4 s ws hint
  | 31 => checkCutEntry dom_d104_64 roots_d104_64 4 s ws hint
  | 32 => checkCutEntry dom_d5_5 roots_d5_5 5 s ws hint
  | 33 => checkCutEntry dom_d43_0 roots_d43_0 2 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d104_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_0 _ hc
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
theorem S127_z3 : ∀ i, 0 ≤ i → i < 1 → S127_Z 3 i = true :=
  span_ok (by decide +kernel : span (S127_Z 3) 1 0 = true)
theorem S127_z4_0 : span (S127_Z 4) 4 0 = true := by decide +kernel
theorem S127_z4_1 : span (S127_Z 4) 1 4 = true := by decide +kernel
theorem S127_z4 : ∀ i, 0 ≤ i → i < 5 → S127_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z4_0 i (by omega) (by omega) else span_ok S127_z4_1 i (by omega) (by omega))
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 4 8 = true := by decide +kernel
theorem S127_z5_3 : span (S127_Z 5) 4 12 = true := by decide +kernel
theorem S127_z5_4 : span (S127_Z 5) 2 16 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 18 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else span_ok S127_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z5_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok S127_z5_3 i (by omega) (by omega) else span_ok S127_z5_4 i (by omega) (by omega))))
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
theorem S127_z6_13 : span (S127_Z 6) 1 52 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 53 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok S127_z6_1 i (by omega) (by omega) else span_ok S127_z6_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok S127_z6_3 i (by omega) (by omega) else span_ok S127_z6_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok S127_z6_5 i (by omega) (by omega) else span_ok S127_z6_6 i (by omega) (by omega)))) else (if h1 : i < 40 then (if h2 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok S127_z6_8 i (by omega) (by omega) else span_ok S127_z6_9 i (by omega) (by omega))) else (if h2 : i < 48 then (if h3 : i < 44 then span_ok S127_z6_10 i (by omega) (by omega) else span_ok S127_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok S127_z6_12 i (by omega) (by omega) else span_ok S127_z6_13 i (by omega) (by omega)))))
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
theorem S127_z7 : ∀ i, 0 ≤ i → i < 172 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 84 then (if h1 : i < 40 then (if h2 : i < 20 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else (if h5 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)))) else (if h3 : i < 28 then (if h4 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)) else (if h4 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else (if h5 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega))))) else (if h2 : i < 60 then (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z7_10 i (by omega) (by omega) else span_ok S127_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else (if h5 : i < 56 then span_ok S127_z7_13 i (by omega) (by omega) else span_ok S127_z7_14 i (by omega) (by omega)))) else (if h3 : i < 72 then (if h4 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok S127_z7_16 i (by omega) (by omega) else span_ok S127_z7_17 i (by omega) (by omega))) else (if h4 : i < 76 then span_ok S127_z7_18 i (by omega) (by omega) else (if h5 : i < 80 then span_ok S127_z7_19 i (by omega) (by omega) else span_ok S127_z7_20 i (by omega) (by omega)))))) else (if h1 : i < 128 then (if h2 : i < 104 then (if h3 : i < 92 then (if h4 : i < 88 then span_ok S127_z7_21 i (by omega) (by omega) else span_ok S127_z7_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok S127_z7_23 i (by omega) (by omega) else (if h5 : i < 100 then span_ok S127_z7_24 i (by omega) (by omega) else span_ok S127_z7_25 i (by omega) (by omega)))) else (if h3 : i < 116 then (if h4 : i < 108 then span_ok S127_z7_26 i (by omega) (by omega) else (if h5 : i < 112 then span_ok S127_z7_27 i (by omega) (by omega) else span_ok S127_z7_28 i (by omega) (by omega))) else (if h4 : i < 120 then span_ok S127_z7_29 i (by omega) (by omega) else (if h5 : i < 124 then span_ok S127_z7_30 i (by omega) (by omega) else span_ok S127_z7_31 i (by omega) (by omega))))) else (if h2 : i < 148 then (if h3 : i < 136 then (if h4 : i < 132 then span_ok S127_z7_32 i (by omega) (by omega) else span_ok S127_z7_33 i (by omega) (by omega)) else (if h4 : i < 140 then span_ok S127_z7_34 i (by omega) (by omega) else (if h5 : i < 144 then span_ok S127_z7_35 i (by omega) (by omega) else span_ok S127_z7_36 i (by omega) (by omega)))) else (if h3 : i < 160 then (if h4 : i < 152 then span_ok S127_z7_37 i (by omega) (by omega) else (if h5 : i < 156 then span_ok S127_z7_38 i (by omega) (by omega) else span_ok S127_z7_39 i (by omega) (by omega))) else (if h4 : i < 164 then span_ok S127_z7_40 i (by omega) (by omega) else (if h5 : i < 168 then span_ok S127_z7_41 i (by omega) (by omega) else span_ok S127_z7_42 i (by omega) (by omega)))))))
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
theorem S127_z8_33 : span (S127_Z 8) 4 132 = true := by decide +kernel
theorem S127_z8_34 : span (S127_Z 8) 4 136 = true := by decide +kernel
theorem S127_z8_35 : span (S127_Z 8) 4 140 = true := by decide +kernel
theorem S127_z8_36 : span (S127_Z 8) 4 144 = true := by decide +kernel
theorem S127_z8_37 : span (S127_Z 8) 4 148 = true := by decide +kernel
theorem S127_z8_38 : span (S127_Z 8) 4 152 = true := by decide +kernel
theorem S127_z8_39 : span (S127_Z 8) 4 156 = true := by decide +kernel
theorem S127_z8_40 : span (S127_Z 8) 4 160 = true := by decide +kernel
theorem S127_z8_41 : span (S127_Z 8) 1 164 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 165 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 84 then (if h1 : i < 40 then (if h2 : i < 20 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else (if h5 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else span_ok S127_z8_4 i (by omega) (by omega)))) else (if h3 : i < 28 then (if h4 : i < 24 then span_ok S127_z8_5 i (by omega) (by omega) else span_ok S127_z8_6 i (by omega) (by omega)) else (if h4 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else (if h5 : i < 36 then span_ok S127_z8_8 i (by omega) (by omega) else span_ok S127_z8_9 i (by omega) (by omega))))) else (if h2 : i < 60 then (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z8_10 i (by omega) (by omega) else span_ok S127_z8_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z8_12 i (by omega) (by omega) else (if h5 : i < 56 then span_ok S127_z8_13 i (by omega) (by omega) else span_ok S127_z8_14 i (by omega) (by omega)))) else (if h3 : i < 72 then (if h4 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok S127_z8_16 i (by omega) (by omega) else span_ok S127_z8_17 i (by omega) (by omega))) else (if h4 : i < 76 then span_ok S127_z8_18 i (by omega) (by omega) else (if h5 : i < 80 then span_ok S127_z8_19 i (by omega) (by omega) else span_ok S127_z8_20 i (by omega) (by omega)))))) else (if h1 : i < 124 then (if h2 : i < 104 then (if h3 : i < 92 then (if h4 : i < 88 then span_ok S127_z8_21 i (by omega) (by omega) else span_ok S127_z8_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok S127_z8_23 i (by omega) (by omega) else (if h5 : i < 100 then span_ok S127_z8_24 i (by omega) (by omega) else span_ok S127_z8_25 i (by omega) (by omega)))) else (if h3 : i < 112 then (if h4 : i < 108 then span_ok S127_z8_26 i (by omega) (by omega) else span_ok S127_z8_27 i (by omega) (by omega)) else (if h4 : i < 116 then span_ok S127_z8_28 i (by omega) (by omega) else (if h5 : i < 120 then span_ok S127_z8_29 i (by omega) (by omega) else span_ok S127_z8_30 i (by omega) (by omega))))) else (if h2 : i < 144 then (if h3 : i < 132 then (if h4 : i < 128 then span_ok S127_z8_31 i (by omega) (by omega) else span_ok S127_z8_32 i (by omega) (by omega)) else (if h4 : i < 136 then span_ok S127_z8_33 i (by omega) (by omega) else (if h5 : i < 140 then span_ok S127_z8_34 i (by omega) (by omega) else span_ok S127_z8_35 i (by omega) (by omega)))) else (if h3 : i < 156 then (if h4 : i < 148 then span_ok S127_z8_36 i (by omega) (by omega) else (if h5 : i < 152 then span_ok S127_z8_37 i (by omega) (by omega) else span_ok S127_z8_38 i (by omega) (by omega))) else (if h4 : i < 160 then span_ok S127_z8_39 i (by omega) (by omega) else (if h5 : i < 164 then span_ok S127_z8_40 i (by omega) (by omega) else span_ok S127_z8_41 i (by omega) (by omega)))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 4 12 = true := by decide +kernel
theorem S127_z9_4 : span (S127_Z 9) 4 16 = true := by decide +kernel
theorem S127_z9_5 : span (S127_Z 9) 4 20 = true := by decide +kernel
theorem S127_z9_6 : span (S127_Z 9) 1 24 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 25 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z9_1 i (by omega) (by omega) else span_ok S127_z9_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok S127_z9_3 i (by omega) (by omega) else span_ok S127_z9_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok S127_z9_5 i (by omega) (by omega) else span_ok S127_z9_6 i (by omega) (by omega))))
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109678__k11_aux

theorem PEqualNP.Outside.V_meta_109678__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362563383478354575404277354725376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362563383478354575404277354725376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109678__k11_aux.upper, PEqualNP.Outside.V_meta_109678__k11_aux.lower⟩
