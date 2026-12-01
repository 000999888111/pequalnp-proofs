import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112985__k11_aux

def tabT : ℕ := 0xfffffff0ffffffc0 * 2 ^ 64 + 0xfffacc0000000000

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

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd21_4_pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 46), (14, 78), (36, 100), (38, 46), (38, 102), (44, 46), (44, 108), (68, 70), (68, 76), (68, 100)]
set_option maxRecDepth 100000 in
def Sd21_4_r1sG : List Nat := [6, 12, 14, 14, 36, 38, 38, 44, 44, 68, 68, 68]
set_option maxRecDepth 100000 in
def Sd21_4_r2sG : List Nat := [70, 76, 46, 78, 100, 46, 102, 46, 108, 70, 76, 100]
def Sd21_4_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd21_4_pool6G : List Nat := []
def Sd21_4_xsM : List Nat := roots_d21_4.map (· &&& dom_d21_4)
def Sd21_4_goalM : Nat := goalT &&& dom_d21_4
def Sd21_4_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd21_4_dictT : Nat → List Nat
  | 0 => [(70643622101056 * 18446744073709551616 + 70643622101056), (87960930222080 * 18446744073709551616 + 87960930222080), (88304527626240 * 18446744073709551616 + 88304527626240), (88304527626320 * 18446744073709551616 + 0), (87960930242560 * 18446744073709551616 + 87960930242560), (88304527605760 * 18446744073709551616 + 0), (88304527626320 * 18446744073709551616 + 88304527605760), (88304527605760 * 18446744073709551616 + 87960930222080), (88304527622208 * 18446744073709551616 + 88304527605760), (88304527605760 * 18446744073709551616 + 88304527605760), (88304527626320 * 18446744073709551616 + 70643622101056), (20560 * 18446744073709551616 + 20560), 88304527626320]
  | _ => []
def Sd21_4_wireAt (i : Nat) : Nat := (Sd21_4_dictT (i / 64)).getD (i % 64) 0
def Sd21_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 4, 5, 6], [0, 4, 7, 3], [0, 4, 8, 3], [0, 4, 9, 3]]
  | _ => []
def Sd21_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 9, 3, 10], [11, 0, 4, 3], [12, 0, 4, 9, 3], [12, 0, 4, 9], [0, 1, 4, 9, 3], [11, 0, 4, 9, 3], [0, 4, 5, 9, 3], [0, 4, 9, 2, 3], [0, 4, 9, 3]]
  | _ => []
def Sd21_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 9, 3]]
  | _ => []
def Sd21_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd21_4_stT_L3
  | 4 => Sd21_4_stT_L4
  | 5 => Sd21_4_stT_L5
  | _ => fun _ => []
def Sd21_4_SS (s j : Nat) : List Nat := ((Sd21_4_stT s (j / 64)).getD (j % 64) []).map Sd21_4_wireAt
def Sd21_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd21_4_SS s j).map (fun w => (w, projBit Sd21_4_r1sG w, projBit Sd21_4_r2sG w))
theorem Sd21_4_SD_eq (s j : Nat) :
    Sd21_4_SD s j = (Sd21_4_SS s j).map (fun w => (w, projBit Sd21_4_r1sG w, projBit Sd21_4_r2sG w)) := rfl
def Sd21_4_htAt (s i : Nat) : Nat := hk 0 (Sd21_4_SS s i)
def Sd21_4_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd21_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 3, 4, 5]
  | _ => []
def Sd21_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 4, 5, 6, 6, 7, 8, 8, 8, 8, 9]
  | _ => []
def Sd21_4_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd21_4_btT : Nat → Nat → List Nat
  | 3 => Sd21_4_btT_L3
  | 4 => Sd21_4_btT_L4
  | 5 => Sd21_4_btT_L5
  | _ => fun _ => []
def Sd21_4_btAt (s b : Nat) : Nat := (Sd21_4_btT s (b / 64)).getD (b % 64) 0
def Sd21_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd21_4_htAt s) (Sd21_4_NN s) h1 4 (Sd21_4_btAt s (h1 % Sd21_4_BM s))
def Sd21_4_idx (s : Nat) (zs : List Nat) : Nat := Sd21_4_idxH s (hk 0 zs)
def Sd21_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd21_4_CM : Nat → Nat
  | _ => 1
def Sd21_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_4_cbAt (s b : Nat) : Nat := (Sd21_4_cbT s (b / 64)).getD (b % 64) 0
def Sd21_4_cpAt (s i : Nat) : Nat := (Sd21_4_cpT s (i / 64)).getD (i % 64) 0
def Sd21_4_cvAt (k : Nat) : Nat :=
  let e := (Sd21_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd21_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd21_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd21_4_cpAt s) (fun k => Sd21_4_checkCutByIdx s ws (Sd21_4_cvAt k)) (h1 / Sd21_4_CM s) 12
    (Sd21_4_cbAt s (h1 % Sd21_4_CM s)) (Sd21_4_cbAt s (h1 % Sd21_4_CM s + 1))
def Sd21_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd21_4_cutHitH s (hk 0 ws) ws
theorem Sd21_4_cutHitH_sound {u ys} (h : Sd21_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d21_4 Sd21_4_goalM u ys := by
  unfold Sd21_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd21_4_checkCutByIdx u ys (Sd21_4_cvAt k) = true := hk1
  unfold Sd21_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd21_4_cutHit_sound {u ys} (h : Sd21_4_cutHit u ys = true) : ¬ RunD dom_d21_4 Sd21_4_goalM u ys := Sd21_4_cutHitH_sound h
def Sd21_4_symsG : List (List (Nat × Nat)) := []
theorem Sd21_4_symsG_ok : Sd21_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d21_4 == dom_d21_4) && (applyMoves ms Sd21_4_goalM == Sd21_4_goalM)) = true := by decide +kernel
def Sd21_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (1, 2, (4278255360 * 18446744073709551616 + 4278255360), 24), (0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd21_4_xsG : List Nat := [(70643622101056 * 18446744073709551616 + 70643622101056), (87960930242560 * 18446744073709551616 + 87960930242560), (88304527605760 * 18446744073709551616 + 88304527605760)]
def Sd21_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd21_4_symsG cz (hk 0 cz)
def Sd21_4_oriC (zs : List Nat) : List Nat := capply dom_d21_4 Sd21_4_goalM (csel (ckeys Sd21_4_xsG Sd21_4_goalM zs) Sd21_4_netG) zs
def Sd21_4_ori (zs : List Nat) : List Nat := Sd21_4_oriP (Sd21_4_oriC zs)
theorem Sd21_4_ori_ok {u ys} (h : RunD dom_d21_4 Sd21_4_goalM u ys) : RunD dom_d21_4 Sd21_4_goalM u (Sd21_4_ori ys) :=
  pickMin_runD 0 (Sd21_4_oriC ys) (capply_runD (csel (ckeys Sd21_4_xsG Sd21_4_goalM ys) Sd21_4_netG) ys h) Sd21_4_symsG (Sd21_4_oriC ys) (hk 0 (Sd21_4_oriC ys)) Sd21_4_symsG_ok (capply_runD (csel (ckeys Sd21_4_xsG Sd21_4_goalM ys) Sd21_4_netG) ys h)
def Sd21_4_Z (s : Nat) := bar dom_d21_4 Sd21_4_goalM Sd21_4_pairsG Sd21_4_r1sG Sd21_4_r2sG Sd21_4_mpG Sd21_4_SD Sd21_4_SS Sd21_4_NN Sd21_4_htAt Sd21_4_idxH Sd21_4_ori 0 Sd21_4_pool6G Sd21_4_cutHitH s
theorem Sd21_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd21_4_Z 0 i = true := by omega
theorem Sd21_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd21_4_Z 1 i = true := by omega
theorem Sd21_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd21_4_Z 2 i = true := by omega
theorem Sd21_4_z3_0 : span (Sd21_4_Z 3) 4 0 = true := by decide +kernel
theorem Sd21_4_z3_1 : span (Sd21_4_Z 3) 1 4 = true := by decide +kernel
theorem Sd21_4_z3 : ∀ i, 0 ≤ i → i < 5 → Sd21_4_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd21_4_z3_0 i (by omega) (by omega) else span_ok Sd21_4_z3_1 i (by omega) (by omega))
theorem Sd21_4_z4_0 : span (Sd21_4_Z 4) 4 0 = true := by decide +kernel
theorem Sd21_4_z4_1 : span (Sd21_4_Z 4) 4 4 = true := by decide +kernel
theorem Sd21_4_z4_2 : span (Sd21_4_Z 4) 1 8 = true := by decide +kernel
theorem Sd21_4_z4 : ∀ i, 0 ≤ i → i < 9 → Sd21_4_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd21_4_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd21_4_z4_1 i (by omega) (by omega) else span_ok Sd21_4_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_4_z5 : ∀ i, 0 ≤ i → i < 1 → Sd21_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd21_4_Z 5) 1 0 = true)
theorem Sd21_4_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd21_4_NN s, Sd21_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd21_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_4_z5 i (Nat.zero_le i) hi
def Sd21_4_RootG (s : Nat) : Bool :=
  scr dom_d21_4 Sd21_4_goalM s Sd21_4_pool6G Sd21_4_xsM || Sd21_4_cutHit s (Sd21_4_ori Sd21_4_xsM) || found Sd21_4_SS Sd21_4_NN Sd21_4_idx s (Sd21_4_ori Sd21_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_4_rootChecked : span Sd21_4_RootG 3 3 = true := by decide +kernel
theorem Sd21_4_proper_failG : ∀ zs ∈ Sd21_4_xsM.sublists, zs ≠ Sd21_4_xsM → unorientedCov Sd21_4_pairsG zs = false := by decide +kernel
theorem Sd21_4_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d21_4 Sd21_4_goalM s Sd21_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd21_4_rootChecked s hmin (by omega)
  unfold Sd21_4_RootG at hr
  rw [scr_no Sd21_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd21_4_cutHit_sound hcut (Sd21_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd21_4_SD_eq (by decide +kernel) Sd21_4_ori_ok Sd21_4_cutHitH_sound Sd21_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd21_4_ori_ok h))
theorem Sd21_4_noCircuit : Lower dom_d21_4 roots_d21_4 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd21_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd21_4_proper_failG Sd21_4_noRunFull
theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 6 := Sd21_4_noCircuit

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

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 68, 70)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_4_pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 46), (14, 78), (20, 52), (20, 84), (22, 54), (22, 86), (28, 60), (28, 92), (30, 62), (30, 94), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (44, 46), (44, 60), (44, 108), (68, 70), (68, 76), (68, 84), (68, 100)]
set_option maxRecDepth 100000 in
def Sd5_4_r1sG : List Nat := [6, 12, 14, 14, 20, 20, 22, 22, 28, 28, 30, 30, 36, 36, 38, 38, 38, 44, 44, 44, 68, 68, 68, 68]
set_option maxRecDepth 100000 in
def Sd5_4_r2sG : List Nat := [70, 76, 46, 78, 52, 84, 54, 86, 60, 92, 62, 94, 52, 100, 46, 54, 102, 46, 60, 108, 70, 76, 84, 100]
def Sd5_4_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd5_4_pool6G : List Nat := []
def Sd5_4_xsM : List Nat := roots_d5_4.map (· &&& dom_d5_4)
def Sd5_4_goalM : Nat := goalT &&& dom_d5_4
def Sd5_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd5_4_dictT : Nat → List Nat
  | 0 => [(5787213827046129728 * 18446744073709551616 + 5787196166140608576), (5787213827046133760 * 18446744073709551616 + 5787213483448750080), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (5787213827046129728 * 18446744073709551616 + 5787125522518507520), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (5787213826776645696 * 18446744073709551616 + 4629771061636907072), (5787213827040890880 * 18446744073709551616 + 5764695485306654720), (4629771061636907072 * 18446744073709551616 + 4629771060558954496), (5787213827046113280 * 18446744073709551616 + 5787125522518507520), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (5787213827046133840 * 18446744073709551616 + 0), (5764695485306654720 * 18446744073709551616 + 5769199153654550544), (5787213825698693120 * 18446744073709551616 + 0), (5787213826776645696 * 18446744073709551616 + 0), (5764695485306654720 * 18446744073709551616 + 5764695485311897680), (5787125522518507520 * 18446744073709551616 + 5787125522518528080), (5787213827045085248 * 18446744073709551616 + 5764695485306654720), (5787213825698693120 * 18446744073709551616 + 4629771060558954496), (5787213826776645696 * 18446744073709551616 + 5787213826776645696), (5787213827046133840 * 18446744073709551616 + 4629771061636907072), (5787213825698693120 * 18446744073709551616 + 5764695483964456960), (5787213825698693120 * 18446744073709551616 + 5787213827046133840), (5787213827046133840 * 18446744073709551616 + 1347440720), 5787213827046133840, (1347440720 * 18446744073709551616 + 1347440720), (22518341739479120 * 18446744073709551616 + 22518341739479120), (1347440720 * 18446744073709551616 + 0), (5242960 * 18446744073709551616 + 5242960), (5764695485311897680 * 18446744073709551616 + 5764695485311897680), 1347440720, (5787213827046133840 * 18446744073709551616 + 5787213826776645696), (4629771061636907072 * 18446744073709551616 + 5787213827046133840), 5787213825698693120, 1157442765409226768, (1347440720 * 18446744073709551616 + 5787213827046133840)]
  | _ => []
def Sd5_4_wireAt (i : Nat) : Nat := (Sd5_4_dictT (i / 64)).getD (i % 64) 0
def Sd5_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd5_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 5, 2], [6, 7, 8, 2], [9, 4, 10, 2], [3, 8, 10, 2], [4, 10, 0, 2], [11, 0, 1, 12]]
  | _ => []
def Sd5_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 11, 7, 8, 12], [3, 13, 6, 11, 12], [3, 6, 11, 8, 12], [3, 6, 8, 12, 2], [3, 4, 11, 5, 12], [3, 11, 8, 10, 12], [3, 4, 14, 10, 2], [3, 4, 6, 15, 2], [3, 4, 10, 2], [9, 4, 6, 14, 2], [3, 16, 6, 11, 12], [3, 4, 17, 11, 12], [3, 4, 11, 10, 2], [3, 4, 10, 12, 2], [3, 6, 11, 18, 12], [4, 6, 19, 20, 12], [4, 11, 10, 0, 12], [3, 6, 14, 8, 2], [4, 6, 11, 15, 21]]
  | _ => []
def Sd5_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[3, 4, 6, 14, 2], [3, 4, 6, 14, 12, 2], [3, 4, 11, 10, 12], [3, 4, 6, 22, 11, 12], [3, 4, 6, 11, 23, 12], [3, 4, 6, 11, 12, 24], [25, 26, 3, 4, 6], [3, 4, 6, 11, 15, 12], [25, 27, 3, 6, 11], [3, 6, 11, 8, 12], [3, 4, 6, 20, 12, 2], [28, 3, 4, 6, 11, 12], [29, 3, 4, 6, 11, 12], [3, 4, 6, 14, 11, 2], [3, 4, 30, 6, 11, 12], [4, 6, 11, 20, 12, 21], [31, 3, 4, 6, 11, 12], [3, 4, 14, 11, 10, 12], [3, 6, 14, 11, 8, 12], [26, 27, 3, 6, 12], [3, 4, 6, 11, 12, 32], [3, 33, 4, 6, 11, 12], [34, 3, 4, 6, 11, 12], [3, 4, 6, 11, 8, 12], [35, 3, 4, 6, 11, 12], [9, 4, 6, 11, 12, 2], [36, 3, 4, 6, 11, 12]]
  | _ => []
def Sd5_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[27, 3, 6, 11, 12], [3, 4, 6, 14, 11, 12], [3, 4, 6, 11, 12, 2], [3, 4, 6, 11, 12, 21], [3, 4, 6, 11, 20, 12], [25, 3, 4, 6, 11, 12], [26, 3, 4, 6, 12], [25, 3, 4, 6, 11], [26, 3, 4, 6, 11, 12]]
  | _ => []
def Sd5_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[3, 4, 6, 11, 12]]
  | _ => []
def Sd5_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd5_4_stT_L2
  | 3 => Sd5_4_stT_L3
  | 4 => Sd5_4_stT_L4
  | 5 => Sd5_4_stT_L5
  | 6 => Sd5_4_stT_L6
  | 7 => Sd5_4_stT_L7
  | _ => fun _ => []
def Sd5_4_SS (s j : Nat) : List Nat := ((Sd5_4_stT s (j / 64)).getD (j % 64) []).map Sd5_4_wireAt
def Sd5_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w))
theorem Sd5_4_SD_eq (s j : Nat) :
    Sd5_4_SD s j = (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w)) := rfl
def Sd5_4_htAt (s i : Nat) : Nat := hk 0 (Sd5_4_SS s i)
def Sd5_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd5_4_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 2, 3, 4, 4, 4, 4]
  | _ => []
def Sd5_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7, 8, 9, 9, 11, 13, 13, 13, 13, 14, 15, 15, 16, 16, 17, 19, 19, 19]
  | _ => []
def Sd5_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 2, 3, 5, 5, 6, 9, 9, 11, 11, 11, 11, 11, 13, 15, 17, 17, 18, 18, 19, 20, 20, 21, 21, 22, 22, 22, 22, 23, 24, 24, 24, 26, 26, 26]
  | _ => []
def Sd5_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 3, 3, 4, 4, 5, 6, 6, 9, 9]
  | _ => []
def Sd5_4_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT : Nat → Nat → List Nat
  | 2 => Sd5_4_btT_L2
  | 3 => Sd5_4_btT_L3
  | 4 => Sd5_4_btT_L4
  | 5 => Sd5_4_btT_L5
  | 6 => Sd5_4_btT_L6
  | 7 => Sd5_4_btT_L7
  | _ => fun _ => []
def Sd5_4_btAt (s b : Nat) : Nat := (Sd5_4_btT s (b / 64)).getD (b % 64) 0
def Sd5_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_4_htAt s) (Sd5_4_NN s) h1 4 (Sd5_4_btAt s (h1 % Sd5_4_BM s))
def Sd5_4_idx (s : Nat) (zs : List Nat) : Nat := Sd5_4_idxH s (hk 0 zs)
def Sd5_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(843874816, 0), (528641, 0), (0, 0), (1078755840, 0), (1095533056, 0), (2, 0), (1074565632, 0), (1, 0), (807168, 0), (823552, 0), (57600, 0), (24832, 0), (819456, 0), (41216, 0), (790784, 0), (528640, 0), (545024, 0)]
  | _ => []
def Sd5_4_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd5_4_cpT_L3 : Nat → List Nat
  | 0 => [93916492922880]
  | _ => []
def Sd5_4_cpT_L4 : Nat → List Nat
  | 0 => [7224290705408, 27435686363141, 18549921021957, 28229355175941, 12844463357954, 17328415637504, 28172538609671, 29922864201730, 30911275466754, 15257147736067, 17674949492740, 18178258042885, 20814510751749, 27905846411270, 1945366822912, 10362981646337]
  | _ => []
def Sd5_4_cpT_L5 : Nat → List Nat
  | 0 => [567698718730, 5688390582273, 5235847200781, 9856879099917, 2871772708866, 3682221031429, 2084886413314, 5250464612359, 6643803815950, 9618063491074, 1698390147083, 4041364275205, 8188995960842, 9856747831303, 5285380096009, 1120158285829, 4229184356366, 9523019710471, 3791176663045, 5434315440135, 85238743048, 5876890861573, 6690172043279, 2988739330059, 5677397901324, 6074781728777, 7083551621131, 3512845991941, 6509073399818, 6695465320464, 8173211746311, 751822438402, 9492911882245, 9972674068496, 4093068902413, 591640002565, 3186000789509, 5212671901701, 1308816769035, 5653850488841, 6915769696269, 224734740490, 3980600934412, 8844016091138, 202879205383, 1768584773639, 8236584861698, 9513915121677, 177253711881, 7308223643658, 7674203537417, 2801945477125, 2856070873090, 4852901019650, 5231461269509]
  | _ => []
def Sd5_4_cpT_L6 : Nat → List Nat
  | 0 => [5879497949186, 25109827747842, 4732194390021, 6397209608199, 5558952787970, 5944365547527, 18725602000898, 34863595978754, 17142482010114, 22429666639874, 28326491193349, 9903444787202, 13411414114309, 33663222218754, 31055273525250]
  | _ => []
def Sd5_4_cpT : Nat → Nat → List Nat
  | 3 => Sd5_4_cpT_L3
  | 4 => Sd5_4_cpT_L4
  | 5 => Sd5_4_cpT_L5
  | 6 => Sd5_4_cpT_L6
  | _ => fun _ => []
def Sd5_4_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 4, 9, 14, 14, 14, 16]
  | _ => []
def Sd5_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 6, 7, 10, 12, 12, 14, 15, 15, 18, 20, 23, 25, 27, 31, 34, 34, 35, 35, 38, 41, 44, 45, 48, 51, 55]
  | _ => []
def Sd5_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 8, 11, 11, 14, 14, 15]
  | _ => []
def Sd5_4_cbT : Nat → Nat → List Nat
  | 3 => Sd5_4_cbT_L3
  | 4 => Sd5_4_cbT_L4
  | 5 => Sd5_4_cbT_L5
  | 6 => Sd5_4_cbT_L6
  | _ => fun _ => []
def Sd5_4_cbAt (s b : Nat) : Nat := (Sd5_4_cbT s (b / 64)).getD (b % 64) 0
def Sd5_4_cpAt (s i : Nat) : Nat := (Sd5_4_cpT s (i / 64)).getD (i % 64) 0
def Sd5_4_cvAt (k : Nat) : Nat :=
  let e := (Sd5_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_4 roots_d21_4 6 s ws hint
  | 1 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 2 => checkCutEntry dom_d15_4 roots_d15_4 4 s ws hint
  | _ => false
def Sd5_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_4_cpAt s) (fun k => Sd5_4_checkCutByIdx s ws (Sd5_4_cvAt k)) (h1 / Sd5_4_CM s) 12
    (Sd5_4_cbAt s (h1 % Sd5_4_CM s)) (Sd5_4_cbAt s (h1 % Sd5_4_CM s + 1))
def Sd5_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_4_cutHitH s (hk 0 ws) ws
theorem Sd5_4_cutHitH_sound {u ys} (h : Sd5_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := by
  unfold Sd5_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_4_checkCutByIdx u ys (Sd5_4_cvAt k) = true := hk1
  unfold Sd5_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_4 _ hc
  · contradiction
theorem Sd5_4_cutHit_sound {u ys} (h : Sd5_4_cutHit u ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := Sd5_4_cutHitH_sound h
def Sd5_4_symsG : List (List (Nat × Nat)) := []
theorem Sd5_4_symsG_ok : Sd5_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_4 == dom_d5_4) && (applyMoves ms Sd5_4_goalM == Sd5_4_goalM)) = true := by decide +kernel
def Sd5_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd5_4_xsG : List Nat := [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5764695485306654720 * 18446744073709551616 + 5764695485306654720)]
def Sd5_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_4_symsG cz (hk 0 cz)
def Sd5_4_oriC (zs : List Nat) : List Nat := capply dom_d5_4 Sd5_4_goalM (csel (ckeys Sd5_4_xsG Sd5_4_goalM zs) Sd5_4_netG) zs
def Sd5_4_ori (zs : List Nat) : List Nat := Sd5_4_oriP (Sd5_4_oriC zs)
theorem Sd5_4_ori_ok {u ys} (h : RunD dom_d5_4 Sd5_4_goalM u ys) : RunD dom_d5_4 Sd5_4_goalM u (Sd5_4_ori ys) :=
  pickMin_runD 0 (Sd5_4_oriC ys) (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h) Sd5_4_symsG (Sd5_4_oriC ys) (hk 0 (Sd5_4_oriC ys)) Sd5_4_symsG_ok (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h)
def Sd5_4_Z (s : Nat) := bar dom_d5_4 Sd5_4_goalM Sd5_4_pairsG Sd5_4_r1sG Sd5_4_r2sG Sd5_4_mpG Sd5_4_SD Sd5_4_SS Sd5_4_NN Sd5_4_htAt Sd5_4_idxH Sd5_4_ori 0 Sd5_4_pool6G Sd5_4_cutHitH s
theorem Sd5_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 0 i = true := by omega
theorem Sd5_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 2) 1 0 = true)
theorem Sd5_4_z3_0 : span (Sd5_4_Z 3) 4 0 = true := by decide +kernel
theorem Sd5_4_z3_1 : span (Sd5_4_Z 3) 2 4 = true := by decide +kernel
theorem Sd5_4_z3 : ∀ i, 0 ≤ i → i < 6 → Sd5_4_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z3_0 i (by omega) (by omega) else span_ok Sd5_4_z3_1 i (by omega) (by omega))
theorem Sd5_4_z4_0 : span (Sd5_4_Z 4) 4 0 = true := by decide +kernel
theorem Sd5_4_z4_1 : span (Sd5_4_Z 4) 4 4 = true := by decide +kernel
theorem Sd5_4_z4_2 : span (Sd5_4_Z 4) 4 8 = true := by decide +kernel
theorem Sd5_4_z4_3 : span (Sd5_4_Z 4) 4 12 = true := by decide +kernel
theorem Sd5_4_z4_4 : span (Sd5_4_Z 4) 3 16 = true := by decide +kernel
theorem Sd5_4_z4 : ∀ i, 0 ≤ i → i < 19 → Sd5_4_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd5_4_z4_0 i (by omega) (by omega) else span_ok Sd5_4_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd5_4_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd5_4_z4_3 i (by omega) (by omega) else span_ok Sd5_4_z4_4 i (by omega) (by omega))))
theorem Sd5_4_z5_0 : span (Sd5_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_4_z5_1 : span (Sd5_4_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_4_z5_2 : span (Sd5_4_Z 5) 4 8 = true := by decide +kernel
theorem Sd5_4_z5_3 : span (Sd5_4_Z 5) 4 12 = true := by decide +kernel
theorem Sd5_4_z5_4 : span (Sd5_4_Z 5) 4 16 = true := by decide +kernel
theorem Sd5_4_z5_5 : span (Sd5_4_Z 5) 4 20 = true := by decide +kernel
theorem Sd5_4_z5_6 : span (Sd5_4_Z 5) 3 24 = true := by decide +kernel
theorem Sd5_4_z5 : ∀ i, 0 ≤ i → i < 27 → Sd5_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd5_4_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd5_4_z5_1 i (by omega) (by omega) else span_ok Sd5_4_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd5_4_z5_3 i (by omega) (by omega) else span_ok Sd5_4_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd5_4_z5_5 i (by omega) (by omega) else span_ok Sd5_4_z5_6 i (by omega) (by omega))))
theorem Sd5_4_z6_0 : span (Sd5_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_4_z6_1 : span (Sd5_4_Z 6) 4 4 = true := by decide +kernel
theorem Sd5_4_z6_2 : span (Sd5_4_Z 6) 1 8 = true := by decide +kernel
theorem Sd5_4_z6 : ∀ i, 0 ≤ i → i < 9 → Sd5_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd5_4_z6_1 i (by omega) (by omega) else span_ok Sd5_4_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z7 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 7) 1 0 = true)
theorem Sd5_4_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd5_4_NN s, Sd5_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z7 i (Nat.zero_le i) hi
def Sd5_4_RootG (s : Nat) : Bool :=
  scr dom_d5_4 Sd5_4_goalM s Sd5_4_pool6G Sd5_4_xsM || Sd5_4_cutHit s (Sd5_4_ori Sd5_4_xsM) || found Sd5_4_SS Sd5_4_NN Sd5_4_idx s (Sd5_4_ori Sd5_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_rootChecked : span Sd5_4_RootG 4 4 = true := by decide +kernel
theorem Sd5_4_proper_failG : ∀ zs ∈ Sd5_4_xsM.sublists, zs ≠ Sd5_4_xsM → unorientedCov Sd5_4_pairsG zs = false := by decide +kernel
theorem Sd5_4_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_4 Sd5_4_goalM s Sd5_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_4_rootChecked s hmin (by omega)
  unfold Sd5_4_RootG at hr
  rw [scr_no Sd5_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_4_cutHit_sound hcut (Sd5_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_4_SD_eq (by decide +kernel) Sd5_4_ori_ok Sd5_4_cutHitH_sound Sd5_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_4_ori_ok h))
theorem Sd5_4_noCircuit : Lower dom_d5_4 roots_d5_4 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd5_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_4_proper_failG Sd5_4_noRunFull
theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 8 := Sd5_4_noCircuit

def dom_d39_32 : Nat := (72340172821233664 * 18446744073709551616 + 72340172821233664)
set_option maxRecDepth 100000 in
def roots_d39_32 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_32 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d39_32 : Lower dom_d15_4 roots_d15_4 (applyMoves isoMv_d39_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_4
theorem low_d39_32 : Lower dom_d39_32 roots_d39_32 goalT 4 :=
  lower_iso isoMv_d39_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_32

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72340172821233664 * 18446744073709551616 + 72340172821233664), 24, 56)] (by decide +kernel) (by decide +kernel) low_d39_32

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152939097061330944 * 18446744073709551616 + 1152939097061330944), 68, 76)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4503668347895824 * 18446744073709551616 + 4503668347895824), 48, 52)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d35_32 : Nat := (1229782937960972288 * 18446744073709551616 + 1229782937960972288)
set_option maxRecDepth 100000 in
def roots_d35_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_32 : Lower dom_d35_32 roots_d35_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765139738624 * 18446744073709551616 + 1157442765139738624), 48, 52)] (by decide +kernel) (by decide +kernel) low_d39_32

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_0_pairsG : List (Nat × Nat) := [(8, 72), (12, 76), (16, 80), (20, 52), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 72), (64, 80), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112)]
set_option maxRecDepth 100000 in
def Sd3_0_r1sG : List Nat := [8, 12, 16, 20, 20, 24, 24, 28, 28, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 64, 68, 68, 68, 96, 96, 96]
set_option maxRecDepth 100000 in
def Sd3_0_r2sG : List Nat := [72, 76, 80, 52, 84, 56, 88, 60, 92, 52, 100, 56, 104, 60, 108, 52, 56, 112, 72, 80, 76, 84, 100, 100, 104, 112]
def Sd3_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd3_0_pool6G : List Nat := []
def Sd3_0_xsM : List Nat := roots_d3_0.map (· &&& dom_d3_0)
def Sd3_0_goalM : Nat := goalT &&& dom_d3_0
def Sd3_0_NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd3_0_dictT : Nat → List Nat
  | 0 => [(1157442765409226768 * 18446744073709551616 + 1157442765409226768), (1224997790627664128 * 18446744073709551616 + 1224997790627664128), (1229764173535182848 * 18446744073709551616 + 1229764173535182848), (1229782937960972288 * 18446744073709551616 + 1229764173248856064), (1229782938247303441 * 18446744073709551616 + 0), (1229764173535182848 * 18446744073709551616 + 0), (1229782937960972288 * 18446744073709551616 + 1229782937960972288), (1229782938247303441 * 18446744073709551616 + 1229764173535182848), (1229782865232859392 * 18446744073709551616 + 1224997790627664128), (18764712120593 * 18446744073709551616 + 18764712120593), 1229782938247303441]
  | _ => []
def Sd3_0_wireAt (i : Nat) : Nat := (Sd3_0_dictT (i / 64)).getD (i % 64) 0
def Sd3_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 5, 6, 7], [0, 2, 8, 6, 4]]
  | _ => []
def Sd3_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 6, 4, 7], [9, 0, 1, 2, 6, 4], [0, 1, 5, 2, 6, 4], [10, 0, 1, 2, 6, 4], [10, 0, 1, 2, 6], [9, 0, 1, 6, 4]]
  | _ => []
def Sd3_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 6, 4]]
  | _ => []
def Sd3_0_stT : Nat → Nat → List (List Nat)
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
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd3_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3]
  | _ => []
def Sd3_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 2, 4, 4, 4]
  | _ => []
def Sd3_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_0_btT : Nat → Nat → List Nat
  | 4 => Sd3_0_btT_L4
  | 5 => Sd3_0_btT_L5
  | 6 => Sd3_0_btT_L6
  | _ => fun _ => []
def Sd3_0_btAt (s b : Nat) : Nat := (Sd3_0_btT s (b / 64)).getD (b % 64) 0
def Sd3_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_0_htAt s) (Sd3_0_NN s) h1 4 (Sd3_0_btAt s (h1 % Sd3_0_BM s))
def Sd3_0_idx (s : Nat) (zs : List Nat) : Nat := Sd3_0_idxH s (hk 0 zs)
def Sd3_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd3_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 14
  | _ => 1
def Sd3_0_cpT_L4 : Nat → List Nat
  | 0 => [5027177955328, 78071949557763, 84135399587840, 59825500061697, 70751145689090]
  | _ => []
def Sd3_0_cpT_L5 : Nat → List Nat
  | 0 => [1877952167936, 15535968026626, 17046000304128, 5936720838659, 13535508496384, 19752985624579, 3910245941250, 7134871617536, 4732929769474, 5838835548163, 8268035391490, 14185631318016, 9744763781120, 1077252390912, 16476140208130, 11813909364739, 14025677209600, 9584809672704, 9680655810562, 12206096121858, 14091376525315, 10866279776258, 14905538183168, 15256248975363, 6318819639297, 9389700349952, 12965416534016]
  | _ => []
def Sd3_0_cpT : Nat → Nat → List Nat
  | 4 => Sd3_0_cpT_L4
  | 5 => Sd3_0_cpT_L5
  | _ => fun _ => []
def Sd3_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 3, 5]
  | _ => []
def Sd3_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 8, 12, 13, 14, 15, 17, 21, 23, 24, 24, 27]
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
  | 2 => checkCutEntry dom_d11_0 roots_d11_0 5 s ws hint
  | 3 => checkCutEntry dom_d35_32 roots_d35_32 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_32 _ hc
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
theorem Sd3_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_0_Z 3 i = true := by omega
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

def dom_d43_34 : Nat := (19140590474100736 * 18446744073709551616 + 19140590474100736)
set_option maxRecDepth 100000 in
def roots_d43_34 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd43_34_pairsG : List (Nat × Nat) := [(38, 54), (38, 102), (50, 54), (50, 114), (98, 102), (98, 114)]
set_option maxRecDepth 100000 in
def Sd43_34_r1sG : List Nat := [38, 38, 50, 50, 98, 98]
set_option maxRecDepth 100000 in
def Sd43_34_r2sG : List Nat := [54, 102, 54, 114, 102, 114]
def Sd43_34_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd43_34_pool6G : List Nat := []
def Sd43_34_xsM : List Nat := roots_d43_34.map (· &&& dom_d43_34)
def Sd43_34_goalM : Nat := goalT &&& dom_d43_34
def Sd43_34_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd43_34_dictT : Nat → List Nat
  | 0 => [(18014673387388928 * 18446744073709551616 + 18014673387388928), (19140298416324608 * 18446744073709551616 + 19140298416324608), (19140590474100736 * 18446744073709551616 + 0)]
  | _ => []
def Sd43_34_wireAt (i : Nat) : Nat := (Sd43_34_dictT (i / 64)).getD (i % 64) 0
def Sd43_34_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_34_stT : Nat → Nat → List (List Nat)
  | 2 => Sd43_34_stT_L2
  | 3 => Sd43_34_stT_L3
  | _ => fun _ => []
def Sd43_34_SS (s j : Nat) : List Nat := ((Sd43_34_stT s (j / 64)).getD (j % 64) []).map Sd43_34_wireAt
def Sd43_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd43_34_SS s j).map (fun w => (w, projBit Sd43_34_r1sG w, projBit Sd43_34_r2sG w))
theorem Sd43_34_SD_eq (s j : Nat) :
    Sd43_34_SD s j = (Sd43_34_SS s j).map (fun w => (w, projBit Sd43_34_r1sG w, projBit Sd43_34_r2sG w)) := rfl
def Sd43_34_htAt (s i : Nat) : Nat := hk 0 (Sd43_34_SS s i)
def Sd43_34_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd43_34_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_34_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_34_btT : Nat → Nat → List Nat
  | 2 => Sd43_34_btT_L2
  | 3 => Sd43_34_btT_L3
  | _ => fun _ => []
def Sd43_34_btAt (s b : Nat) : Nat := (Sd43_34_btT s (b / 64)).getD (b % 64) 0
def Sd43_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd43_34_htAt s) (Sd43_34_NN s) h1 4 (Sd43_34_btAt s (h1 % Sd43_34_BM s))
def Sd43_34_idx (s : Nat) (zs : List Nat) : Nat := Sd43_34_idxH s (hk 0 zs)
def Sd43_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd43_34_CM : Nat → Nat
  | _ => 1
def Sd43_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_34_cbAt (s b : Nat) : Nat := (Sd43_34_cbT s (b / 64)).getD (b % 64) 0
def Sd43_34_cpAt (s i : Nat) : Nat := (Sd43_34_cpT s (i / 64)).getD (i % 64) 0
def Sd43_34_cvAt (k : Nat) : Nat :=
  let e := (Sd43_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd43_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd43_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd43_34_cpAt s) (fun k => Sd43_34_checkCutByIdx s ws (Sd43_34_cvAt k)) (h1 / Sd43_34_CM s) 12
    (Sd43_34_cbAt s (h1 % Sd43_34_CM s)) (Sd43_34_cbAt s (h1 % Sd43_34_CM s + 1))
def Sd43_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd43_34_cutHitH s (hk 0 ws) ws
theorem Sd43_34_cutHitH_sound {u ys} (h : Sd43_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d43_34 Sd43_34_goalM u ys := by
  unfold Sd43_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd43_34_checkCutByIdx u ys (Sd43_34_cvAt k) = true := hk1
  unfold Sd43_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd43_34_cutHit_sound {u ys} (h : Sd43_34_cutHit u ys = true) : ¬ RunD dom_d43_34 Sd43_34_goalM u ys := Sd43_34_cutHitH_sound h
def Sd43_34_symsG : List (List (Nat × Nat)) := []
theorem Sd43_34_symsG_ok : Sd43_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d43_34 == dom_d43_34) && (applyMoves ms Sd43_34_goalM == Sd43_34_goalM)) = true := by decide +kernel
def Sd43_34_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, 18446462603027742720, 48), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd43_34_xsG : List Nat := [(18014673387388928 * 18446744073709551616 + 18014673387388928), (19140298416324608 * 18446744073709551616 + 19140298416324608), (19140590474100736 * 18446744073709551616 + 0)]
def Sd43_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd43_34_symsG cz (hk 0 cz)
def Sd43_34_oriC (zs : List Nat) : List Nat := capply dom_d43_34 Sd43_34_goalM (csel (ckeys Sd43_34_xsG Sd43_34_goalM zs) Sd43_34_netG) zs
def Sd43_34_ori (zs : List Nat) : List Nat := Sd43_34_oriP (Sd43_34_oriC zs)
theorem Sd43_34_ori_ok {u ys} (h : RunD dom_d43_34 Sd43_34_goalM u ys) : RunD dom_d43_34 Sd43_34_goalM u (Sd43_34_ori ys) :=
  pickMin_runD 0 (Sd43_34_oriC ys) (capply_runD (csel (ckeys Sd43_34_xsG Sd43_34_goalM ys) Sd43_34_netG) ys h) Sd43_34_symsG (Sd43_34_oriC ys) (hk 0 (Sd43_34_oriC ys)) Sd43_34_symsG_ok (capply_runD (csel (ckeys Sd43_34_xsG Sd43_34_goalM ys) Sd43_34_netG) ys h)
def Sd43_34_Z (s : Nat) := bar dom_d43_34 Sd43_34_goalM Sd43_34_pairsG Sd43_34_r1sG Sd43_34_r2sG Sd43_34_mpG Sd43_34_SD Sd43_34_SS Sd43_34_NN Sd43_34_htAt Sd43_34_idxH Sd43_34_ori 0 Sd43_34_pool6G Sd43_34_cutHitH s
theorem Sd43_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd43_34_Z 0 i = true := by omega
theorem Sd43_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd43_34_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_34_z2 : ∀ i, 0 ≤ i → i < 1 → Sd43_34_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd43_34_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd43_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd43_34_Z 3) 1 0 = true)
theorem Sd43_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd43_34_NN s, Sd43_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd43_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_34_z3 i (Nat.zero_le i) hi
def Sd43_34_RootG (s : Nat) : Bool :=
  scr dom_d43_34 Sd43_34_goalM s Sd43_34_pool6G Sd43_34_xsM || Sd43_34_cutHit s (Sd43_34_ori Sd43_34_xsM) || found Sd43_34_SS Sd43_34_NN Sd43_34_idx s (Sd43_34_ori Sd43_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_34_rootChecked : span Sd43_34_RootG 2 2 = true := by decide +kernel
theorem Sd43_34_proper_failG : ∀ zs ∈ Sd43_34_xsM.sublists, zs ≠ Sd43_34_xsM → unorientedCov Sd43_34_pairsG zs = false := by decide +kernel
theorem Sd43_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d43_34 Sd43_34_goalM s Sd43_34_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd43_34_rootChecked s hmin (by omega)
  unfold Sd43_34_RootG at hr
  rw [scr_no Sd43_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd43_34_cutHit_sound hcut (Sd43_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd43_34_SD_eq (by decide +kernel) Sd43_34_ori_ok Sd43_34_cutHitH_sound Sd43_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd43_34_ori_ok h))
theorem Sd43_34_noCircuit : Lower dom_d43_34 roots_d43_34 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd43_34_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd43_34_proper_failG Sd43_34_noRunFull
theorem low_d43_34 : Lower dom_d43_34 roots_d43_34 goalT 4 := Sd43_34_noCircuit

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590474100736 * 18446744073709551616 + 19140590474100736), 22, 54)] (by decide +kernel) (by decide +kernel) low_d43_34

def dom_d19_2 : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
set_option maxRecDepth 100000 in
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_2_pairsG : List (Nat × Nat) := [(6, 70), (10, 42), (10, 74), (14, 46), (14, 78), (34, 42), (38, 46), (38, 102), (66, 70), (66, 74), (98, 102), (98, 106)]
set_option maxRecDepth 100000 in
def Sd19_2_r1sG : List Nat := [6, 10, 10, 14, 14, 34, 38, 38, 66, 66, 98, 98]
set_option maxRecDepth 100000 in
def Sd19_2_r2sG : List Nat := [70, 42, 74, 46, 78, 42, 46, 102, 70, 74, 102, 106]
def Sd19_2_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_2_pool6G : List Nat := []
def Sd19_2_xsM : List Nat := roots_d19_2.map (· &&& dom_d19_2)
def Sd19_2_goalM : Nat := goalT &&& dom_d19_2
def Sd19_2_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_2_dictT : Nat → List Nat
  | 0 => [(70643622101056 * 18446744073709551616 + 70643622101056), (74766790706176 * 18446744073709551616 + 74766790706176), (75058848464896 * 18446744073709551616 + 75058848464896), (75058848482372 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_2_wireAt (i : Nat) : Nat := (Sd19_2_dictT (i / 64)).getD (i % 64) 0
def Sd19_2_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_2_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_2_stT_L3
  | _ => fun _ => []
def Sd19_2_SS (s j : Nat) : List Nat := ((Sd19_2_stT s (j / 64)).getD (j % 64) []).map Sd19_2_wireAt
def Sd19_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_2_SS s j).map (fun w => (w, projBit Sd19_2_r1sG w, projBit Sd19_2_r2sG w))
theorem Sd19_2_SD_eq (s j : Nat) :
    Sd19_2_SD s j = (Sd19_2_SS s j).map (fun w => (w, projBit Sd19_2_r1sG w, projBit Sd19_2_r2sG w)) := rfl
def Sd19_2_htAt (s i : Nat) : Nat := hk 0 (Sd19_2_SS s i)
def Sd19_2_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_2_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_2_btT : Nat → Nat → List Nat
  | 3 => Sd19_2_btT_L3
  | _ => fun _ => []
def Sd19_2_btAt (s b : Nat) : Nat := (Sd19_2_btT s (b / 64)).getD (b % 64) 0
def Sd19_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_2_htAt s) (Sd19_2_NN s) h1 4 (Sd19_2_btAt s (h1 % Sd19_2_BM s))
def Sd19_2_idx (s : Nat) (zs : List Nat) : Nat := Sd19_2_idxH s (hk 0 zs)
def Sd19_2_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_2_CM : Nat → Nat
  | _ => 1
def Sd19_2_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_2_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_2_cbAt (s b : Nat) : Nat := (Sd19_2_cbT s (b / 64)).getD (b % 64) 0
def Sd19_2_cpAt (s i : Nat) : Nat := (Sd19_2_cpT s (i / 64)).getD (i % 64) 0
def Sd19_2_cvAt (k : Nat) : Nat :=
  let e := (Sd19_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_2_cpAt s) (fun k => Sd19_2_checkCutByIdx s ws (Sd19_2_cvAt k)) (h1 / Sd19_2_CM s) 12
    (Sd19_2_cbAt s (h1 % Sd19_2_CM s)) (Sd19_2_cbAt s (h1 % Sd19_2_CM s + 1))
def Sd19_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_2_cutHitH s (hk 0 ws) ws
theorem Sd19_2_cutHitH_sound {u ys} (h : Sd19_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_2 Sd19_2_goalM u ys := by
  unfold Sd19_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_2_checkCutByIdx u ys (Sd19_2_cvAt k) = true := hk1
  unfold Sd19_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_2_cutHit_sound {u ys} (h : Sd19_2_cutHit u ys = true) : ¬ RunD dom_d19_2 Sd19_2_goalM u ys := Sd19_2_cutHitH_sound h
def Sd19_2_symsG : List (List (Nat × Nat)) := [[((4042322160 * 18446744073709551616 + 4042322160), 28), (18374966859414961920, 56)]]
theorem Sd19_2_symsG_ok : Sd19_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_2 == dom_d19_2) && (applyMoves ms Sd19_2_goalM == Sd19_2_goalM)) = true := by decide +kernel
def Sd19_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_2_xsG : List Nat := []
def Sd19_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_2_symsG cz (hk 0 cz)
def Sd19_2_oriC (zs : List Nat) : List Nat := capply dom_d19_2 Sd19_2_goalM (csel (ckeys Sd19_2_xsG Sd19_2_goalM zs) Sd19_2_netG) zs
def Sd19_2_ori (zs : List Nat) : List Nat := Sd19_2_oriP (Sd19_2_oriC zs)
theorem Sd19_2_ori_ok {u ys} (h : RunD dom_d19_2 Sd19_2_goalM u ys) : RunD dom_d19_2 Sd19_2_goalM u (Sd19_2_ori ys) :=
  pickMin_runD 0 (Sd19_2_oriC ys) (capply_runD (csel (ckeys Sd19_2_xsG Sd19_2_goalM ys) Sd19_2_netG) ys h) Sd19_2_symsG (Sd19_2_oriC ys) (hk 0 (Sd19_2_oriC ys)) Sd19_2_symsG_ok (capply_runD (csel (ckeys Sd19_2_xsG Sd19_2_goalM ys) Sd19_2_netG) ys h)
def Sd19_2_Z (s : Nat) := bar dom_d19_2 Sd19_2_goalM Sd19_2_pairsG Sd19_2_r1sG Sd19_2_r2sG Sd19_2_mpG Sd19_2_SD Sd19_2_SS Sd19_2_NN Sd19_2_htAt Sd19_2_idxH Sd19_2_ori 0 Sd19_2_pool6G Sd19_2_cutHitH s
theorem Sd19_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_2_Z 0 i = true := by omega
theorem Sd19_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_2_Z 1 i = true := by omega
theorem Sd19_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_2_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_2_Z 3) 1 0 = true)
theorem Sd19_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_2_NN s, Sd19_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_2_z3 i (Nat.zero_le i) hi
def Sd19_2_RootG (s : Nat) : Bool :=
  scr dom_d19_2 Sd19_2_goalM s Sd19_2_pool6G Sd19_2_xsM || Sd19_2_cutHit s (Sd19_2_ori Sd19_2_xsM) || found Sd19_2_SS Sd19_2_NN Sd19_2_idx s (Sd19_2_ori Sd19_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_2_rootChecked : span Sd19_2_RootG 1 3 = true := by decide +kernel
theorem Sd19_2_proper_failG : ∀ zs ∈ Sd19_2_xsM.sublists, zs ≠ Sd19_2_xsM → unorientedCov Sd19_2_pairsG zs = false := by decide +kernel
theorem Sd19_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_2 Sd19_2_goalM s Sd19_2_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_2_rootChecked s hmin (by omega)
  unfold Sd19_2_RootG at hr
  rw [scr_no Sd19_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_2_cutHit_sound hcut (Sd19_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_2_SD_eq (by decide +kernel) Sd19_2_ori_ok Sd19_2_cutHitH_sound Sd19_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_2_ori_ok h))
theorem Sd19_2_noCircuit : Lower dom_d19_2 roots_d19_2 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_2_proper_failG Sd19_2_noRunFull
theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 4 := Sd19_2_noCircuit

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991161369788416 * 18446744073709551616 + 4899991161369788416), 34, 42)] (by decide +kernel) (by decide +kernel) low_d43_34

def dom_d7_2 : Nat := (289360691352306692 * 18446744073709551616 + 289360691352306692)
set_option maxRecDepth 100000 in
def roots_d7_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_2 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d7_2 : Lower dom_d19_2 roots_d19_2 (applyMoves isoMv_d7_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_2
theorem low_d7_2 : Lower dom_d7_2 roots_d7_2 goalT 4 :=
  lower_iso isoMv_d7_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_2

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_2_pairsG : List (Nat × Nat) := [(6, 70), (10, 42), (10, 74), (14, 46), (14, 78), (18, 82), (22, 54), (22, 86), (26, 58), (26, 90), (30, 62), (30, 94), (34, 42), (38, 46), (38, 54), (38, 102), (50, 54), (50, 58), (50, 114), (66, 70), (66, 74), (66, 82), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd3_2_r1sG : List Nat := [6, 10, 10, 14, 14, 18, 22, 22, 26, 26, 30, 30, 34, 38, 38, 38, 50, 50, 50, 66, 66, 66, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd3_2_r2sG : List Nat := [70, 42, 74, 46, 78, 82, 54, 86, 58, 90, 62, 94, 42, 46, 54, 102, 54, 58, 114, 70, 74, 82, 102, 106, 114]
def Sd3_2_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_2_pool6G : List Nat := []
def Sd3_2_xsM : List Nat := roots_d3_2.map (· &&& dom_d3_2)
def Sd3_2_goalM : Nat := goalT &&& dom_d3_2
def Sd3_2_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_2_dictT : Nat → List Nat
  | 0 => [4919131751843889152, (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (4899991162510656512 * 18446744073709551616 + 4899991162510656512), (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (4919131752989213764 * 18446744073709551616 + 0), (75058848482372 * 18446744073709551616 + 75058848482372), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), 4919131752989213764, (4919131752989213764 * 18446744073709551616 + 4629771061636907072), (4919127337762832448 * 18446744073709551616 + 4919127337762832448)]
  | _ => []
def Sd3_2_wireAt (i : Nat) : Nat := (Sd3_2_dictT (i / 64)).getD (i % 64) 0
def Sd3_2_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_2_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 2, 6, 4], [7, 1, 2, 3, 6, 4], [1, 2, 3, 6, 4, 8], [7, 1, 2, 3, 6], [1, 2, 3, 9, 6, 4]]
  | _ => []
def Sd3_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 6, 4]]
  | _ => []
def Sd3_2_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_2_stT_L4
  | 5 => Sd3_2_stT_L5
  | 6 => Sd3_2_stT_L6
  | _ => fun _ => []
def Sd3_2_SS (s j : Nat) : List Nat := ((Sd3_2_stT s (j / 64)).getD (j % 64) []).map Sd3_2_wireAt
def Sd3_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w))
theorem Sd3_2_SD_eq (s j : Nat) :
    Sd3_2_SD s j = (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w)) := rfl
def Sd3_2_htAt (s i : Nat) : Nat := hk 0 (Sd3_2_SS s i)
def Sd3_2_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_2_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_2_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 2, 5]
  | _ => []
def Sd3_2_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT : Nat → Nat → List Nat
  | 4 => Sd3_2_btT_L4
  | 5 => Sd3_2_btT_L5
  | 6 => Sd3_2_btT_L6
  | _ => fun _ => []
def Sd3_2_btAt (s b : Nat) : Nat := (Sd3_2_btT s (b / 64)).getD (b % 64) 0
def Sd3_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_2_htAt s) (Sd3_2_NN s) h1 4 (Sd3_2_btAt s (h1 % Sd3_2_BM s))
def Sd3_2_idx (s : Nat) (zs : List Nat) : Nat := Sd3_2_idxH s (hk 0 zs)
def Sd3_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (3, 0), (2, 0)]
  | _ => []
def Sd3_2_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_2_cpT_L4 : Nat → List Nat
  | 0 => [8332675579904, 21991891140610, 63619022979072, 13529026002945]
  | _ => []
def Sd3_2_cpT_L5 : Nat → List Nat
  | 0 => [444143042561, 4270098612224, 16790813671425, 2191734931459, 8047045836801, 4255024807939, 12686926938113, 23057718050816, 25195896897539, 7204694327297, 19891771998211, 3689734340609, 8237621051395, 5377721368579, 4392490827777, 17160836153345, 20122723942401, 7962193625091, 9448541192193, 14549780856834]
  | _ => []
def Sd3_2_cpT : Nat → Nat → List Nat
  | 4 => Sd3_2_cpT_L4
  | 5 => Sd3_2_cpT_L5
  | _ => fun _ => []
def Sd3_2_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 3, 4]
  | _ => []
def Sd3_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 5, 9, 10, 11, 13, 14, 17, 20, 20]
  | _ => []
def Sd3_2_cbT : Nat → Nat → List Nat
  | 4 => Sd3_2_cbT_L4
  | 5 => Sd3_2_cbT_L5
  | _ => fun _ => []
def Sd3_2_cbAt (s b : Nat) : Nat := (Sd3_2_cbT s (b / 64)).getD (b % 64) 0
def Sd3_2_cpAt (s i : Nat) : Nat := (Sd3_2_cpT s (i / 64)).getD (i % 64) 0
def Sd3_2_cvAt (k : Nat) : Nat :=
  let e := (Sd3_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d11_2 roots_d11_2 5 s ws hint
  | 1 => checkCutEntry dom_d19_2 roots_d19_2 4 s ws hint
  | 2 => checkCutEntry dom_d35_34 roots_d35_34 5 s ws hint
  | 3 => checkCutEntry dom_d7_2 roots_d7_2 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · contradiction
theorem Sd3_2_cutHit_sound {u ys} (h : Sd3_2_cutHit u ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := Sd3_2_cutHitH_sound h
def Sd3_2_symsG : List (List (Nat × Nat)) := []
theorem Sd3_2_symsG_ok : Sd3_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_2 == dom_d3_2) && (applyMoves ms Sd3_2_goalM == Sd3_2_goalM)) = true := by decide +kernel
def Sd3_2_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd3_2_xsG : List Nat := [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (4919056694140731392 * 18446744073709551616 + 4919056694140731392)]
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
theorem Sd3_2_z5_1 : span (Sd3_2_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_2_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_2_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_2_z5_0 i (by omega) (by omega) else span_ok Sd3_2_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 6) 1 0 = true)
theorem Sd3_2_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_2_NN s, Sd3_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z6 i (Nat.zero_le i) hi
def Sd3_2_RootG (s : Nat) : Bool :=
  scr dom_d3_2 Sd3_2_goalM s Sd3_2_pool6G Sd3_2_xsM || Sd3_2_cutHit s (Sd3_2_ori Sd3_2_xsM) || found Sd3_2_SS Sd3_2_NN Sd3_2_idx s (Sd3_2_ori Sd3_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_rootChecked : span Sd3_2_RootG 3 4 = true := by decide +kernel
theorem Sd3_2_proper_failG : ∀ zs ∈ Sd3_2_xsM.sublists, zs ≠ Sd3_2_xsM → unorientedCov Sd3_2_pairsG zs = false := by decide +kernel
theorem Sd3_2_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_2 Sd3_2_goalM s Sd3_2_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_2_rootChecked s hmin (by omega)
  unfold Sd3_2_RootG at hr
  rw [scr_no Sd3_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_2_cutHit_sound hcut (Sd3_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_2_SD_eq (by decide +kernel) Sd3_2_ori_ok Sd3_2_cutHitH_sound Sd3_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_2_ori_ok h))
theorem Sd3_2_noCircuit : Lower dom_d3_2 roots_d3_2 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_2_proper_failG Sd3_2_noRunFull
theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 7 := Sd3_2_noCircuit

def dom_d43_32 : Nat := (4785147618525184 * 18446744073709551616 + 4785147618525184)
set_option maxRecDepth 100000 in
def roots_d43_32 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_32 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_32 : Lower dom_d15_4 roots_d15_4 (applyMoves isoMv_d43_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_4
theorem low_d43_32 : Lower dom_d43_32 roots_d43_32 goalT 4 :=
  lower_iso isoMv_d43_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_32

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_0_pairsG : List (Nat × Nat) := [(6, 70), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 80), (66, 70), (66, 82), (68, 70), (68, 84), (68, 100), (96, 100), (96, 112), (98, 102), (98, 114)]
set_option maxRecDepth 100000 in
def Sd9_0_r1sG : List Nat := [6, 16, 18, 20, 20, 22, 22, 36, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 68, 68, 96, 96, 98, 98]
set_option maxRecDepth 100000 in
def Sd9_0_r2sG : List Nat := [70, 80, 82, 52, 84, 54, 86, 52, 100, 54, 102, 52, 112, 54, 114, 80, 70, 82, 70, 84, 100, 100, 112, 102, 114]
def Sd9_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd9_0_pool6G : List Nat := []
def Sd9_0_xsM : List Nat := roots_d9_0.map (· &&& dom_d9_0)
def Sd9_0_goalM : Nat := goalT &&& dom_d9_0
def Sd9_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd9_0_dictT : Nat → List Nat
  | 0 => [(19140590478557252 * 18446744073709551616 + 19140590478557252), (22518341739479120 * 18446744073709551616 + 22517998142095360), (23925373025976320 * 18446744073709551616 + 0), (23925738092625920 * 18446744073709551616 + 23925738092625920), (22518341739479120 * 18446744073709551616 + 22518341739479120), (23925738098196565 * 18446744073709551616 + 23925373025976320), (23925373025976320 * 18446744073709551616 + 23925373025976320), (23925738092625920 * 18446744073709551616 + 23925373020405760), (23925738098196565 * 18446744073709551616 + 0), 23925738098196565, (365072220245 * 18446744073709551616 + 365072220245)]
  | _ => []
def Sd9_0_wireAt (i : Nat) : Nat := (Sd9_0_dictT (i / 64)).getD (i % 64) 0
def Sd9_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd9_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 2, 3, 5], [0, 4, 6, 7, 8], [0, 1, 6, 3, 8]]
  | _ => []
def Sd9_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 6, 3, 8, 5], [9, 0, 4, 6, 3, 8], [9, 0, 4, 6, 3], [0, 4, 2, 6, 3, 8], [10, 0, 4, 6, 3, 8], [10, 0, 4, 3, 8]]
  | _ => []
def Sd9_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 6, 3, 8]]
  | _ => []
def Sd9_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd9_0_stT_L3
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
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd9_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3]
  | _ => []
def Sd9_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 2, 4, 5, 5]
  | _ => []
def Sd9_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_0_btT : Nat → Nat → List Nat
  | 3 => Sd9_0_btT_L3
  | 4 => Sd9_0_btT_L4
  | 5 => Sd9_0_btT_L5
  | 6 => Sd9_0_btT_L6
  | _ => fun _ => []
def Sd9_0_btAt (s b : Nat) : Nat := (Sd9_0_btT s (b / 64)).getD (b % 64) 0
def Sd9_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_0_htAt s) (Sd9_0_NN s) h1 4 (Sd9_0_btAt s (h1 % Sd9_0_BM s))
def Sd9_0_idx (s : Nat) (zs : List Nat) : Nat := Sd9_0_idxH s (hk 0 zs)
def Sd9_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd9_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd9_0_cpT_L4 : Nat → List Nat
  | 0 => [12096994607104, 14067317932033, 35768130207745, 44738990505984, 59488140460035, 4693974122496, 18841602490370]
  | _ => []
def Sd9_0_cpT_L5 : Nat → List Nat
  | 0 => [16676422746114, 3536497737730, 2486598303746, 5781143355395, 6744236425216, 16871474921472, 2082581839874, 6639818702848, 11528535670785, 1085586276352, 9604572184579, 12488809054208, 17327258927106, 2943341625344, 4389489344515, 7137996505091, 10592195575811, 10092578275328, 5287991705600, 12187236761602, 12375286546434, 14829131726848, 2081779023872, 11184747577344, 4651990777859, 2548874280962, 6243937681408, 7864482856960, 15329430405121, 15942010142722]
  | _ => []
def Sd9_0_cpT : Nat → Nat → List Nat
  | 4 => Sd9_0_cpT_L4
  | 5 => Sd9_0_cpT_L5
  | _ => fun _ => []
def Sd9_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 5, 7, 7, 7]
  | _ => []
def Sd9_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 6, 9, 10, 13, 13, 17, 18, 18, 22, 24, 25, 25, 30]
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
  | 0 => checkCutEntry dom_d11_0 roots_d11_0 5 s ws hint
  | 1 => checkCutEntry dom_d11_2 roots_d11_2 5 s ws hint
  | 2 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 3 => checkCutEntry dom_d43_32 roots_d43_32 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_32 _ hc
  · contradiction
theorem Sd9_0_cutHit_sound {u ys} (h : Sd9_0_cutHit u ys = true) : ¬ RunD dom_d9_0 Sd9_0_goalM u ys := Sd9_0_cutHitH_sound h
def Sd9_0_symsG : List (List (Nat × Nat)) := []
theorem Sd9_0_symsG_ok : Sd9_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_0 == dom_d9_0) && (applyMoves ms Sd9_0_goalM == Sd9_0_goalM)) = true := by decide +kernel
def Sd9_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd9_0_xsG : List Nat := []
def Sd9_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_0_symsG cz (hk 0 cz)
def Sd9_0_oriC (zs : List Nat) : List Nat := capply dom_d9_0 Sd9_0_goalM (csel (ckeys Sd9_0_xsG Sd9_0_goalM zs) Sd9_0_netG) zs
def Sd9_0_ori (zs : List Nat) : List Nat := Sd9_0_oriP (Sd9_0_oriC zs)
theorem Sd9_0_ori_ok {u ys} (h : RunD dom_d9_0 Sd9_0_goalM u ys) : RunD dom_d9_0 Sd9_0_goalM u (Sd9_0_ori ys) :=
  pickMin_runD 0 (Sd9_0_oriC ys) (capply_runD (csel (ckeys Sd9_0_xsG Sd9_0_goalM ys) Sd9_0_netG) ys h) Sd9_0_symsG (Sd9_0_oriC ys) (hk 0 (Sd9_0_oriC ys)) Sd9_0_symsG_ok (capply_runD (csel (ckeys Sd9_0_xsG Sd9_0_goalM ys) Sd9_0_netG) ys h)
def Sd9_0_Z (s : Nat) := bar dom_d9_0 Sd9_0_goalM Sd9_0_pairsG Sd9_0_r1sG Sd9_0_r2sG Sd9_0_mpG Sd9_0_SD Sd9_0_SS Sd9_0_NN Sd9_0_htAt Sd9_0_idxH Sd9_0_ori 0 Sd9_0_pool6G Sd9_0_cutHitH s
theorem Sd9_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 0 i = true := by omega
theorem Sd9_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 1 i = true := by omega
theorem Sd9_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd9_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd9_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd9_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd9_0_Z 4) 3 0 = true)
theorem Sd9_0_z5_0 : span (Sd9_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd9_0_z5_1 : span (Sd9_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd9_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd9_0_Z 5 i = true := fun i _ hi =>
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

def dom_d37_32 : Nat := (361700864106168320 * 18446744073709551616 + 361700864106168320)
set_option maxRecDepth 100000 in
def roots_d37_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_32 : Lower dom_d37_32 roots_d37_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691284934656 * 18446744073709551616 + 289360691284934656), 40, 42)] (by decide +kernel) (by decide +kernel) low_d39_32

def dom_d97_32 : Nat := 6148914689804861440
set_option maxRecDepth 100000 in
def roots_d97_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d97_32 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (18374966859414961920, 56), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d97_32 : Lower dom_d19_2 roots_d19_2 (applyMoves isoMv_d97_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_2
theorem low_d97_32 : Lower dom_d97_32 roots_d97_32 goalT 4 :=
  lower_iso isoMv_d97_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d97_32

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_32_pairsG : List (Nat × Nat) := [(34, 42), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd33_32_r1sG : List Nat := [34, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 48, 48, 48, 50, 50, 50, 96, 96, 96, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd33_32_r2sG : List Nat := [42, 52, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 52, 56, 112, 54, 58, 114, 100, 104, 112, 102, 106, 114]
def Sd33_32_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd33_32_pool6G : List Nat := []
def Sd33_32_xsM : List Nat := roots_d33_32.map (· &&& dom_d33_32)
def Sd33_32_goalM : Nat := goalT &&& dom_d33_32
def Sd33_32_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd33_32_dictT : Nat → List Nat
  | 0 => [(4919131751843889152 * 18446744073709551616 + 4919131751843889152), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148914689804861440 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 6148820866244280320), 6148914689804861440]
  | _ => []
def Sd33_32_wireAt (i : Nat) : Nat := (Sd33_32_dictT (i / 64)).getD (i % 64) 0
def Sd33_32_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 2, 3]]
  | _ => []
def Sd33_32_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd33_32_stT : Nat → Nat → List (List Nat)
  | 5 => Sd33_32_stT_L5
  | 6 => Sd33_32_stT_L6
  | _ => fun _ => []
def Sd33_32_SS (s j : Nat) : List Nat := ((Sd33_32_stT s (j / 64)).getD (j % 64) []).map Sd33_32_wireAt
def Sd33_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_32_SS s j).map (fun w => (w, projBit Sd33_32_r1sG w, projBit Sd33_32_r2sG w))
theorem Sd33_32_SD_eq (s j : Nat) :
    Sd33_32_SD s j = (Sd33_32_SS s j).map (fun w => (w, projBit Sd33_32_r1sG w, projBit Sd33_32_r2sG w)) := rfl
def Sd33_32_htAt (s i : Nat) : Nat := hk 0 (Sd33_32_SS s i)
def Sd33_32_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd33_32_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1]
  | _ => []
def Sd33_32_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_32_btT : Nat → Nat → List Nat
  | 5 => Sd33_32_btT_L5
  | 6 => Sd33_32_btT_L6
  | _ => fun _ => []
def Sd33_32_btAt (s b : Nat) : Nat := (Sd33_32_btT s (b / 64)).getD (b % 64) 0
def Sd33_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_32_htAt s) (Sd33_32_NN s) h1 4 (Sd33_32_btAt s (h1 % Sd33_32_BM s))
def Sd33_32_idx (s : Nat) (zs : List Nat) : Nat := Sd33_32_idxH s (hk 0 zs)
def Sd33_32_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (4, 0), (2, 0), (3, 0)]
  | _ => []
def Sd33_32_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd33_32_cpT_L4 : Nat → List Nat
  | 0 => [34296000020481, 85853502767107, 21942332555264, 62261693972482]
  | _ => []
def Sd33_32_cpT_L5 : Nat → List Nat
  | 0 => [9617860001795, 19756094652416, 8911827042304, 15373714194436, 4972280348676, 6563709911040, 8750571061248, 14440302182403, 2180215013379, 8022634070018, 17417374072836, 6279151681540, 8750582202371, 5063615184896, 5329410981888, 7516272132096, 2741372649475, 16918093824000, 4135480328195, 17308050325504, 3400907948034, 1954243608577, 4141104758784, 20449511669764]
  | _ => []
def Sd33_32_cpT : Nat → Nat → List Nat
  | 4 => Sd33_32_cpT_L4
  | 5 => Sd33_32_cpT_L5
  | _ => fun _ => []
def Sd33_32_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd33_32_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 8, 8, 11, 13, 16, 16, 18, 20, 21, 21, 24]
  | _ => []
def Sd33_32_cbT : Nat → Nat → List Nat
  | 4 => Sd33_32_cbT_L4
  | 5 => Sd33_32_cbT_L5
  | _ => fun _ => []
def Sd33_32_cbAt (s b : Nat) : Nat := (Sd33_32_cbT s (b / 64)).getD (b % 64) 0
def Sd33_32_cpAt (s i : Nat) : Nat := (Sd33_32_cpT s (i / 64)).getD (i % 64) 0
def Sd33_32_cvAt (k : Nat) : Nat :=
  let e := (Sd33_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_32 roots_d35_32 5 s ws hint
  | 1 => checkCutEntry dom_d35_34 roots_d35_34 5 s ws hint
  | 2 => checkCutEntry dom_d37_32 roots_d37_32 5 s ws hint
  | 3 => checkCutEntry dom_d43_32 roots_d43_32 4 s ws hint
  | 4 => checkCutEntry dom_d97_32 roots_d97_32 4 s ws hint
  | _ => false
def Sd33_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_32_cpAt s) (fun k => Sd33_32_checkCutByIdx s ws (Sd33_32_cvAt k)) (h1 / Sd33_32_CM s) 12
    (Sd33_32_cbAt s (h1 % Sd33_32_CM s)) (Sd33_32_cbAt s (h1 % Sd33_32_CM s + 1))
def Sd33_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_32_cutHitH s (hk 0 ws) ws
theorem Sd33_32_cutHitH_sound {u ys} (h : Sd33_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_32 Sd33_32_goalM u ys := by
  unfold Sd33_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_32_checkCutByIdx u ys (Sd33_32_cvAt k) = true := hk1
  unfold Sd33_32_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · contradiction
theorem Sd33_32_cutHit_sound {u ys} (h : Sd33_32_cutHit u ys = true) : ¬ RunD dom_d33_32 Sd33_32_goalM u ys := Sd33_32_cutHitH_sound h
def Sd33_32_symsG : List (List (Nat × Nat)) := []
theorem Sd33_32_symsG_ok : Sd33_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_32 == dom_d33_32) && (applyMoves ms Sd33_32_goalM == Sd33_32_goalM)) = true := by decide +kernel
def Sd33_32_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18446462603027742720, 48)]
set_option maxRecDepth 100000 in
def Sd33_32_xsG : List Nat := [(6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148914689804861440 * 18446744073709551616 + 0)]
def Sd33_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_32_symsG cz (hk 0 cz)
def Sd33_32_oriC (zs : List Nat) : List Nat := capply dom_d33_32 Sd33_32_goalM (csel (ckeys Sd33_32_xsG Sd33_32_goalM zs) Sd33_32_netG) zs
def Sd33_32_ori (zs : List Nat) : List Nat := Sd33_32_oriP (Sd33_32_oriC zs)
theorem Sd33_32_ori_ok {u ys} (h : RunD dom_d33_32 Sd33_32_goalM u ys) : RunD dom_d33_32 Sd33_32_goalM u (Sd33_32_ori ys) :=
  pickMin_runD 0 (Sd33_32_oriC ys) (capply_runD (csel (ckeys Sd33_32_xsG Sd33_32_goalM ys) Sd33_32_netG) ys h) Sd33_32_symsG (Sd33_32_oriC ys) (hk 0 (Sd33_32_oriC ys)) Sd33_32_symsG_ok (capply_runD (csel (ckeys Sd33_32_xsG Sd33_32_goalM ys) Sd33_32_netG) ys h)
def Sd33_32_Z (s : Nat) := bar dom_d33_32 Sd33_32_goalM Sd33_32_pairsG Sd33_32_r1sG Sd33_32_r2sG Sd33_32_mpG Sd33_32_SD Sd33_32_SS Sd33_32_NN Sd33_32_htAt Sd33_32_idxH Sd33_32_ori 0 Sd33_32_pool6G Sd33_32_cutHitH s
theorem Sd33_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 0 i = true := by omega
theorem Sd33_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 1 i = true := by omega
theorem Sd33_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 2 i = true := by omega
theorem Sd33_32_z3 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 3 i = true := by omega
theorem Sd33_32_z4 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_z5 : ∀ i, 0 ≤ i → i < 2 → Sd33_32_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd33_32_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_32_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_32_Z 6) 1 0 = true)
theorem Sd33_32_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_32_NN s, Sd33_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z6 i (Nat.zero_le i) hi
def Sd33_32_RootG (s : Nat) : Bool :=
  scr dom_d33_32 Sd33_32_goalM s Sd33_32_pool6G Sd33_32_xsM || Sd33_32_cutHit s (Sd33_32_ori Sd33_32_xsM) || found Sd33_32_SS Sd33_32_NN Sd33_32_idx s (Sd33_32_ori Sd33_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_rootChecked : span Sd33_32_RootG 3 4 = true := by decide +kernel
theorem Sd33_32_proper_failG : ∀ zs ∈ Sd33_32_xsM.sublists, zs ≠ Sd33_32_xsM → unorientedCov Sd33_32_pairsG zs = false := by decide +kernel
theorem Sd33_32_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_32 Sd33_32_goalM s Sd33_32_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_32_rootChecked s hmin (by omega)
  unfold Sd33_32_RootG at hr
  rw [scr_no Sd33_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_32_cutHit_sound hcut (Sd33_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_32_SD_eq (by decide +kernel) Sd33_32_ori_ok Sd33_32_cutHitH_sound Sd33_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_32_ori_ok h))
theorem Sd33_32_noCircuit : Lower dom_d33_32 roots_d33_32 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_32_proper_failG Sd33_32_noRunFull
theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 7 := Sd33_32_noCircuit

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((88304527626320 * 18446744073709551616 + 88304527626320), 66, 70)] (by decide +kernel) (by decide +kernel) low_d21_4

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6148914689804861440, 10, 42)] (by decide +kernel) (by decide +kernel) low_d97_32

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 72), (64, 80), (66, 70), (66, 74), (66, 82), (68, 70), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [6, 8, 10, 10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 48, 48, 48, 50, 50, 50, 64, 64, 66, 66, 66, 68, 68, 68, 68, 96, 96, 96, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [70, 72, 42, 74, 76, 46, 78, 80, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 42, 52, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 52, 56, 112, 54, 58, 114, 72, 80, 70, 74, 82, 70, 76, 84, 100, 100, 104, 112, 102, 106, 114]
def Sd1_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 4 => 3
  | 5 => 21
  | 6 => 81
  | 7 => 78
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6148895926524396612 * 18446744073709551616 + 6148895634466620416), (6148914326164296960 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 6124988953138320640), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6147507294877799760 * 18446744073709551616 + 6147506951280416000), (6148914691236517205 * 18446744073709551616 + 6148820867675914240), (5787213827046133840 * 18446744073709551616 + 5787213483448750080), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148895926524396612 * 18446744073709551616 + 6148895926524396612), (5787213827046133840 * 18446744073709551616 + 5787125522518507520), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 6148914324732641280), (6148914691236517205 * 18446744073709551616 + 0), (6148914326164296960 * 18446744073709551616 + 6148914326164296960), (6148914324732641280 * 18446744073709551616 + 6148914324732641280), (6148914691230946560 * 18446744073709551616 + 6124988953138320640), (6148895926524396612 * 18446744073709551616 + 6124970261440644096), (6148914691236517205 * 18446744073709551616 + 6148914326164296960), (4919131752989213764 * 18446744073709551616 + 4899991162510656512), (4919131752989213764 * 18446744073709551616 + 4919131460931437568), (1431651396 * 18446744073709551616 + 6148895926524396612), (6147507293446471680 * 18446744073709551616 + 6147506949849088000), (6148914691236495360 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 0), (6148914691236517205 * 18446744073709551616 + 6148914324732641280), (21845 * 18446744073709551616 + 93823560602965), 6148914689804861440, (366503875925 * 18446744073709551616 + 366503875925), (6148914689804861440 * 18446744073709551616 + 6148820866244280320), (6124988953138320640 * 18446744073709551616 + 6124989318210540885), 23925738098196565, 93823560602965, (1431655765 * 18446744073709551616 + 23925739524281685), (6148914691236512836 * 18446744073709551616 + 6148895926524396612), (1431655765 * 18446744073709551616 + 1431655765), (93823560602965 * 18446744073709551616 + 93823560602965), (1229782938247303441 * 18446744073709551616 + 1229782938247303441), 93823560581120, 6148914691236517205, (23925738098196565 * 18446744073709551616 + 23925738098196565), (6148914690950186052 * 18446744073709551616 + 6148895926238069828), (6148914691236517120 * 18446744073709551616 + 6148914326164296960), (1431655765 * 18446744073709551616 + 6148914691236517205), (6124988953138320640 * 18446744073709551616 + 6148914691236517205), (6148914691230946560 * 18446744073709551616 + 6148914326158726400), (6148914690950186052 * 18446744073709551616 + 4919131752989213764), (6148914689804861440 * 18446744073709551616 + 6124988951712235520), (365072220160 * 18446744073709551616 + 365072220160), (1431655765 * 18446744073709551616 + 93824992236885), (6148820867675914240 * 18446744073709551616 + 6148821232748134485), (6148914691236495360 * 18446744073709551616 + 6148914326164275200), (5570645 * 18446744073709551616 + 23925738098196565), 365072220245, (365072220245 * 18446744073709551616 + 365072220245), (6148914691236517205 * 18446744073709551616 + 365072220245), 6148914326164296960, 23925738092625920, (4919131752989213764 * 18446744073709551616 + 4923916900608853077), (6148820867675914240 * 18446744073709551616 + 6148914691236517205)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 2, 3, 7], [8, 9, 10, 2, 3]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 11, 9, 12, 13, 14], [0, 1, 15, 3, 14, 4], [5, 0, 12, 16, 17, 14], [5, 0, 9, 12, 13, 14], [0, 18, 15, 3, 14, 4], [0, 9, 10, 2, 3, 19], [8, 9, 10, 15, 3, 14], [0, 18, 15, 3, 14], [20, 0, 9, 12, 13, 14], [20, 0, 12, 2, 3, 4], [5, 8, 9, 12, 2, 3], [21, 0, 9, 12, 13, 14], [5, 6, 15, 3, 14, 7], [0, 10, 2, 15, 3, 4], [22, 0, 9, 12, 3, 14], [0, 9, 10, 15, 13, 14], [5, 9, 23, 6, 12, 14], [5, 8, 9, 12, 13, 14], [5, 0, 9, 16, 24, 14], [5, 11, 9, 2, 3, 7], [5, 0, 9, 12, 25, 26]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[5, 11, 9, 12, 3, 14, 4], [27, 5, 0, 9, 12, 3, 14], [28, 0, 9, 12, 10, 3, 14], [29, 5, 0, 9, 12, 3, 14], [5, 11, 9, 12, 30, 3, 14], [5, 0, 9, 31, 12, 3, 14], [21, 0, 9, 12, 3, 14, 19], [32, 20, 0, 9, 12, 3, 14], [0, 9, 12, 1, 3, 14, 4], [33, 5, 11, 9, 12, 3, 14], [34, 5, 0, 9, 12, 3, 14], [0, 9, 12, 3, 24, 35, 14], [5, 0, 9, 12, 13, 14, 4], [5, 0, 9, 15, 3, 24, 14], [36, 37, 38, 0, 9, 14], [20, 0, 9, 12, 3, 14, 19], [5, 8, 9, 12, 3, 14, 4], [39, 5, 0, 9, 12, 3, 14], [40, 41, 38, 0, 12, 3], [20, 0, 12, 15, 3, 14, 4], [40, 36, 41, 5, 0, 12], [0, 9, 12, 30, 3, 42, 14], [5, 0, 9, 12, 3, 43, 14], [40, 5, 11, 9, 12, 3, 14], [44, 0, 9, 12, 10, 3, 14], [5, 0, 15, 3, 14, 4, 7], [0, 9, 12, 18, 3, 14, 4], [32, 0, 9, 12, 10, 3, 14], [0, 9, 45, 12, 10, 3, 14], [5, 11, 9, 12, 3, 14, 19], [5, 9, 6, 12, 3, 14], [5, 0, 9, 2, 15, 3, 7], [5, 0, 9, 12, 3, 46, 14], [0, 9, 12, 3, 47, 24, 14], [5, 0, 12, 15, 48, 3, 14], [40, 36, 38, 0, 9, 12], [49, 5, 0, 9, 12, 3, 14], [5, 0, 12, 15, 3, 17, 14], [5, 0, 9, 12, 15, 13, 14], [40, 5, 11, 9, 12, 3], [5, 0, 9, 12, 13, 14, 19], [5, 8, 9, 12, 15, 3, 14], [50, 5, 0, 9, 12, 3, 14], [5, 0, 9, 12, 51, 3, 14], [5, 0, 9, 2, 3, 7], [5, 8, 9, 12, 3, 14, 19], [5, 0, 9, 12, 3, 52, 14], [40, 0, 9, 10, 15, 3, 14], [5, 0, 9, 12, 13, 3, 14], [5, 0, 9, 12, 13, 14], [53, 5, 0, 9, 12, 3, 14], [5, 0, 9, 15, 30, 3, 14], [41, 5, 11, 12, 3, 14], [5, 9, 6, 12, 3, 14, 7], [0, 9, 10, 15, 3, 14, 19], [5, 0, 9, 12, 3, 14, 26], [40, 37, 41, 5, 0, 3], [40, 41, 0, 12, 10, 3], [0, 9, 10, 2, 15, 3, 14], [0, 9, 12, 18, 3, 14], [5, 0, 9, 12, 2, 3, 19], [40, 0, 9, 10, 15, 3], [54, 5, 0, 9, 12, 3, 14], [5, 0, 12, 2, 15, 3, 4]]
  | 1 => [[40, 37, 38, 0, 9, 3], [55, 0, 9, 10, 15, 3, 14], [5, 0, 9, 12, 13, 14, 7], [0, 10, 15, 3, 14, 4], [40, 36, 37, 5, 0, 9], [40, 36, 0, 9, 12, 10], [5, 8, 9, 12, 3, 14, 7], [5, 0, 9, 12, 16, 25, 14], [5, 0, 9, 12, 3, 14, 56], [57, 5, 0, 9, 12, 3, 14], [5, 11, 9, 15, 3, 14, 7], [5, 0, 12, 2, 3, 4], [58, 5, 0, 9, 12, 3, 14], [37, 41, 38, 0, 3, 14], [32, 59, 0, 9, 12, 3, 14], [55, 0, 9, 10, 3, 14], [36, 37, 41, 5, 0, 14]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[5, 0, 9, 12, 16, 15, 3, 14], [28, 5, 0, 9, 12, 3, 14], [40, 36, 5, 0, 9, 12, 14], [40, 5, 0, 9, 12, 25, 3], [20, 0, 9, 12, 3, 14, 4], [5, 0, 9, 12, 25, 3, 14, 7], [40, 5, 0, 9, 12, 60, 3], [41, 38, 0, 12, 3, 14], [5, 0, 9, 12, 25, 3, 14, 4], [5, 11, 9, 12, 3, 14], [5, 0, 9, 12, 3, 14, 19], [0, 9, 12, 10, 3, 14, 4], [40, 37, 5, 0, 9, 3, 14], [5, 0, 9, 12, 25, 3, 17, 14], [40, 0, 9, 12, 10, 3], [32, 5, 0, 9, 12, 3, 14, 4], [38, 0, 9, 12, 15, 3, 14], [0, 9, 10, 15, 3, 14], [5, 0, 9, 12, 2, 15, 3, 14], [5, 0, 9, 45, 12, 3, 14], [36, 0, 9, 12, 10, 14], [40, 41, 5, 0, 12, 3], [44, 5, 0, 9, 12, 3, 14], [41, 5, 0, 12, 3, 14, 7], [40, 5, 0, 9, 12, 15, 3], [37, 5, 0, 9, 25, 3, 14], [5, 0, 9, 12, 30, 3, 14, 7], [5, 0, 9, 12, 60, 3, 14], [5, 0, 9, 12, 48, 3, 14], [36, 41, 5, 0, 12, 14], [36, 5, 0, 9, 12, 15, 14], [38, 0, 9, 12, 3, 14, 4], [40, 38, 0, 9, 12, 3], [37, 41, 5, 0, 3, 14], [38, 0, 9, 12, 3, 14, 7], [32, 5, 0, 9, 12, 3, 14], [40, 5, 0, 9, 12, 3, 4], [5, 0, 9, 12, 3, 14, 4, 7], [55, 5, 0, 9, 12, 3, 14], [36, 38, 0, 9, 12, 14], [40, 5, 0, 9, 12, 3, 7], [5, 0, 9, 12, 16, 3, 14], [5, 0, 9, 12, 30, 3, 14], [37, 38, 0, 9, 3, 14], [40, 0, 9, 12, 10, 3, 14], [40, 36, 5, 0, 9, 12], [36, 5, 0, 9, 12, 14, 7], [36, 5, 0, 9, 12, 14, 4], [5, 0, 9, 15, 3, 14, 7], [5, 0, 9, 12, 15, 3, 14, 19], [5, 0, 9, 12, 3, 24, 14], [33, 5, 0, 9, 12, 3, 14, 7], [40, 41, 5, 0, 12, 3, 14], [37, 5, 0, 9, 3, 14, 4], [5, 0, 9, 12, 2, 3, 14], [40, 37, 5, 0, 9, 3], [0, 9, 12, 10, 25, 3, 14], [5, 0, 12, 15, 3, 14, 4], [40, 5, 0, 9, 12, 15, 3, 14], [28, 40, 5, 0, 9, 12, 3], [36, 37, 5, 0, 9, 14], [41, 5, 0, 12, 25, 3, 14], [5, 0, 9, 12, 3, 14, 4, 19], [40, 38, 0, 9, 12, 3, 14]]
  | 1 => [[5, 11, 9, 12, 3, 14, 7], [41, 0, 12, 10, 3, 14], [5, 0, 9, 12, 15, 25, 3, 14], [5, 0, 9, 12, 3, 17, 14], [5, 0, 9, 12, 3, 14, 7, 19], [33, 5, 0, 9, 12, 3, 14], [0, 9, 12, 25, 3, 47, 14], [40, 5, 0, 9, 45, 12, 3], [40, 5, 0, 9, 12, 3, 14, 4], [38, 0, 9, 12, 25, 3, 14], [40, 5, 0, 9, 12, 3, 14, 7], [55, 5, 0, 9, 12, 15, 3, 14], [5, 0, 9, 12, 25, 3, 24, 14], [5, 0, 9, 12, 48, 3, 14, 4]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[40, 5, 0, 9, 12, 3, 14], [37, 5, 0, 9, 3, 14], [5, 0, 9, 12, 15, 3, 14], [0, 9, 12, 10, 3, 14], [5, 0, 9, 12, 25, 3, 14], [5, 0, 9, 12, 3, 14, 7], [40, 5, 0, 9, 12, 3], [5, 0, 9, 12, 3, 14, 4], [41, 5, 0, 12, 3, 14], [36, 5, 0, 9, 12, 14], [38, 0, 9, 12, 3, 14]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[5, 0, 9, 12, 3, 14]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 4 => Sd1_0_stT_L4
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
  | 4 => 5
  | 5 => 32
  | 6 => 122
  | 7 => 118
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 6, 8, 10, 10, 10, 10, 12, 12, 12, 13, 13, 13, 16, 16, 16, 16, 17, 18, 18, 18, 18, 19, 19, 20, 20, 20, 21]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 7, 8, 9, 12, 14, 14, 14, 14, 16, 17, 18, 18, 19, 19, 19, 19, 21, 22, 22, 23, 25, 25, 26, 26, 26, 27, 28, 29, 30, 31, 32, 32, 32, 33, 33, 33, 34, 35, 35, 36, 38, 39, 39, 40, 41, 41, 42, 42, 44, 45, 45]
  | 1 => [45, 45, 46, 48, 49, 50, 50, 51, 52, 53, 54, 54, 54, 54, 54, 56, 57, 58, 58, 59, 59, 59, 59, 59, 59, 59, 60, 60, 61, 61, 62, 62, 64, 64, 64, 65, 66, 67, 68, 69, 70, 70, 71, 71, 71, 72, 73, 73, 74, 74, 75, 77, 78, 79, 79, 80, 81, 81]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 4, 6, 6, 7, 8, 10, 10, 11, 12, 14, 14, 15, 16, 16, 16, 17, 17, 18, 19, 20, 20, 21, 23, 24, 24, 25, 25, 27, 28, 28, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 32, 34, 35, 35, 35, 35, 35, 35, 37, 38, 39, 40, 41, 41, 42, 42, 42, 42]
  | 1 => [42, 43, 45, 46, 47, 47, 47, 47, 50, 50, 50, 50, 52, 53, 53, 53, 53, 54, 54, 55, 57, 58, 58, 58, 59, 60, 60, 60, 60, 60, 61, 63, 64, 65, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 72, 73, 73, 73, 74, 76, 76, 76]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 7, 7, 9, 9, 9]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 4 => Sd1_0_btT_L4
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
  | 0 => [(1214416050213888, 0), (1360040451, 0), (555213148928, 0), (524553, 0), (1186573341440, 0), (1343263237, 0), (2024308839289856, 0), (571588252416, 0), (1237054218834944, 0), (1158156803, 0), (843846148, 0), (6, 0), (3, 0), (1343263233, 0), (1393594885, 0), (4, 0), (1701969416960, 0), (5, 0), (2, 0), (545025, 0), (558912002, 0), (1, 0), (528643, 0), (0, 0), (1122144637696, 0), (1081605, 0), (558371328, 0), (9, 0), (658490053380, 0), (1393594883, 0), (571771790080, 0), (1139324506880, 0), (1207444181760, 0), (1190864114432, 0), (1360040453, 0), (545026, 0), (626000387, 0), (1112572419, 0), (1112572421, 0), (554143601408, 0), (1065221, 0), (1740586373888, 0), (1672135873280, 0), (1203149214464, 0), (1701919085312, 0), (1085696, 0), (383595352834, 0), (626016773, 0), (1343263234, 0), (10, 0), (1689046766336, 0), (1162367488, 0), (889737730, 0), (357601792, 0), (1081603, 0), (1736262030080, 0), (73988, 0), (889266688, 0), (528640, 0), (24833, 0), (542134784, 0), (8451, 0), (41221, 0), (42000896, 0)]
  | 1 => [(1085701, 0), (1085700, 0), (557916672, 0), (1097987, 0), (1381024256, 0), (73989, 0), (1102084, 0), (541139456, 0), (73987, 0), (25223680, 0), (1364247040, 0), (1360056836, 0), (541123072, 0), (541090304, 0), (557851136, 0), (1347469829, 0), (8, 0), (1097989, 0), (93344256, 0), (545024, 0), (41219, 0), (1085699, 0), (11, 0), (1097985, 0), (73986, 0), (8462848, 0), (7, 0), (889737728, 0), (1393578496, 0), (1052932, 0), (790788, 0), (1393594880, 0), (1158173184, 0), (1048835, 0), (73985, 0), (1097986, 0), (1393594881, 0), (57605, 0), (819461, 0), (1343246848, 0), (93360640, 0), (1085698, 0), (1069314, 0), (73984, 0), (42017280, 0), (823556, 0), (1112035840, 0), (57603, 0), (1347469824, 0), (1085697, 0), (8446464, 0), (92819968, 0), (58794496, 0), (8430080, 0), (41217, 0), (542163456, 0), (8413696, 0), (57600, 0), (57602, 0), (57601, 0), (356590080, 0), (25207296, 0), (819459, 0), (1069313, 0)]
  | 2 => [(1069312, 0), (1097984, 0), (1095242240, 0), (93372928, 0), (1347469827, 0), (557900288, 0), (8452, 0), (541610496, 0), (1343263236, 0), (1124602368, 0), (41218, 0), (8448, 0), (889266690, 0), (625025536, 0), (57604, 0), (24834, 0), (8453, 0), (25240064, 0), (1095258626, 0), (41220, 0), (41216, 0), (1124618752, 0), (24832, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 58
  | 6 => 253
  | 7 => 237
  | 8 => 18
  | _ => 1
def Sd1_0_cpT_L3 : Nat → List Nat
  | 0 => [34831959195648]
  | _ => []
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [29100700401668, 9653702885377, 27864068915202, 28639203557379, 45075052691464, 48141212778501, 33551897395205, 36969510862854, 41142577528839]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [2699961892885, 4823232151569, 679132528669, 1404668543015, 4435078283269, 1908288127013, 3645470146561, 379521007638, 689730093057, 950207905804, 2323413794834, 3576508579888, 1503388303371, 1739817287681, 2602233888781, 3989271609358, 4584454291465, 5135400969, 467220693016, 1237697822755, 1849688588331, 351308808212, 696581029915, 2954548019227, 395760959511, 2310885408786, 3539870482458, 3572406091799, 3714474967075, 3892490928133, 4828558196762, 319057625105, 940893601825, 1390451687462, 3603359924255, 355096789013, 1997473775621, 2513372643357, 3151465480222, 3992017436719, 4310204940339, 5585240074, 1430013476904, 3220265893899, 3784007811090, 4039997063217, 834287435808, 1369315868703, 1712791683083, 2491596668963, 69074681867, 224165101583, 2058011672620, 135712800781, 460205588497, 2415728263191, 242139987984, 806079430686, 3399415037966, 4459580948481, 2583854186534, 3189346009093, 4546859892789, 523695030297]
  | 1 => [1606410240041, 4436637253653, 2102646145053, 547711090714, 3862763470897, 1320758083620, 826728513567, 3089976655901, 3402160865327, 3769237831698, 4129010155570, 1647285174314, 1785952272395, 254571577361, 3280116056087, 4730533052445, 2617494470679, 2885805408302, 3092722483201, 4377377439778, 4769774895143, 1184957202444, 3083076763675, 998555779106, 4680188624951, 557272268827, 1950150819841, 4618846470198, 837308448785, 79443066892, 2515076382734, 4323870375988, 4551729283093, 174300725262, 464786292750, 4552569454608, 2679808786477, 3667259293708, 807278739468, 1133691404306, 580984832028, 2541433520129, 1377886076965, 2955967397900, 3837727997961, 4676738744337, 274913296402, 300333858835, 1707277877263, 3958318235653]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [21951807544, 457854943255, 520547139705, 324346380337, 431829811283, 213528412249, 6824394787, 414045831187, 793649414225, 271709241442, 432926687250, 1058136916065, 307411615811, 801776730135, 967929364583, 129702625297, 794913210499, 147985334289, 408694161434, 434499682349, 660991246357, 780937658394, 46516404251, 416715702385, 722409947208, 1064854028311, 633867206673, 906384179269, 1038153678863, 1047329832978, 211560628285, 771160145991, 961981251599, 196522868757, 136399421523, 986327220318, 1111952130059, 82579226635, 88251629585, 999446347891, 825513672837, 7271350298, 269226999822, 776599568459, 266550640737, 839151714325, 87297032215, 100799545384, 563397197835, 927661555828, 375509680163, 819494256729, 991387910289, 1031470579782, 188342337551, 773140840469, 416812236914, 516275896376, 430608810001, 525959692299, 296295333906, 480538591352, 938551148648, 1014660005914]
  | 1 => [1070806728730, 247437000799, 766001545238, 767156027460, 189537845336, 571930378321, 630303293528, 808884502589, 223538774051, 689459101708, 991887032466, 90915078184, 925693771887, 436706345041, 877672595565, 450237300776, 849981734934, 110762000460, 149735276556, 169010921557, 830351147021, 52417658903, 345802145901, 788637089916, 6947209274, 742593658944, 765835935825, 908345344045, 47357952066, 307906871344, 282908360806, 910081458194, 146607505421, 348472016966, 854266085444, 619254644790, 1041150378001, 243753746488, 594815287318, 270354022449, 536132452461, 30733828131, 180433846307, 1022778081394, 2254110769, 837618106389, 661158756367, 860321742985, 818404524043, 918963290251, 1090856943766, 1091293216791, 219861483538, 605150445694, 735967576076, 37215600704, 147538051144, 323729948757, 136209563649, 304104341539, 309805908074, 593111613452, 201836593169, 281189351518]
  | 2 => [100286070838, 242147983372, 701065855071, 26523861052, 316273524758, 989524000861, 1111489183793, 185871171641, 324496195651, 369739169814, 580557275148, 802259009600, 306774212713, 414061625415, 555190714435, 825850200076, 633156730970, 985035046966, 425180725283, 984900304963, 98560442403, 977438179393, 307472236643, 455939391606, 514458452035, 805456904221, 1096428290063, 234389110876, 547267870811, 685225017370, 995261284422, 281550258194, 174589804630, 426430300178, 991766183947, 172658655284, 828016689222, 90529857610, 839146406014, 457631137911, 282257391633, 308001964077, 628696481843, 75464179738, 266613620828, 42884726833, 158991646737, 224852574223, 355644866586, 409215434773, 472729059353, 482043822081, 27790868541, 569578881039, 30436360255, 452819157088, 69376475205, 676338860033, 807509557269, 1006895366161, 791779278917, 1020027469895, 1040216424466, 259897622546]
  | 3 => [289022083176, 617345450060, 156440985657, 236877840396, 291883319371, 418550972470, 656555245637, 261729878106, 681071804493, 728876580949, 860320039018, 1019443281960, 500918976524, 573922148476, 653049593867, 213483192337, 832935624838, 989689806849, 1004829278355, 80298246216, 438717317229, 1009417715734, 799157190668, 1018068795457, 556259344410, 576119504918, 680720662600, 747053514764, 200928854033, 324252205130, 517837684827, 726711861261, 45256278056, 854940713067, 1059557867658, 608058146888, 667618443289, 741924012143, 873683746834, 1072671490113, 874334781480, 180291895383, 237183434844, 307244236874, 562999132243, 418353774707, 737088569440, 909233619014, 370708643902, 655876554837, 272660299877, 414652104797, 536431165452, 807673004101, 814966833233, 333735985260, 861858234386, 906921312268, 963131474063, 617043787791, 892212150283, 220873293914, 677153472581, 252146941970]
  | 4 => [751963340823, 133516820490, 920914755688, 59931557903, 338197807166, 667188461617, 1039990915093, 615352500304, 36062232611, 518533873748, 851398819975, 373047623755, 520486912070, 730841612301, 5292228664, 731757215808, 735087427696, 29751050302, 40731279405, 628903313456, 238692663309, 244666597443, 303517925399, 90727776279, 1004097830929, 72943796245, 639622250599, 691150192768, 188857122833, 752985440323, 797036314700, 673366212735, 939701829740, 635068153971, 784481976330, 860355166220, 6127419449, 340407287829, 537019809855, 565951660053, 1072032514189, 21929525306, 985685688343, 86034677827, 428852510837, 600746164349, 880437297253, 907978604565, 1084753117201, 305123098647, 940217663499, 100525473867, 803893608488, 929092075604, 140168790028, 785071603760, 923811250316, 228324081686, 430767538197, 134409551954, 686729920533, 302412333073, 466074075148, 640067174505]
  | 5 => [74089168913, 753467457611, 850470699093, 241304469598, 337650253912, 571990540389, 359533707276, 763325448266, 400054091788, 128060948561, 632046026763, 414336548876, 671655460955, 1077165490197, 212480229388, 689733107766, 781499236370, 988879585298, 285297213507, 424212168753, 965096833041, 1033468837982, 385809842286, 1059540434979, 56120705091, 111241396301, 365330825234, 362604068889, 545106821205, 774115426374, 144260923413, 746315382809, 98687057942, 272585457764, 330029662235, 31799705648, 147033948161, 1039170863252, 29019734039, 771835560062, 842970103870, 1067409014805, 126665293891, 998902202379, 272071262307, 605122527297, 122875215941, 169593733195, 639922667602, 63290867780, 542938562577, 540934078586, 445038460950, 354830909498, 353511145570, 123813101648, 473838059616, 508511322139, 449398702106, 546625159179, 943815786509, 14555480123, 178170757132, 876126077018]
  | 6 => [422918225942, 619532189806, 806036832388, 524106137610, 108883476501, 261079236704, 767532269603, 306221154388, 1044162805846, 955445477416, 563424723050, 593124130838, 602524221550, 861476159584, 951739023431, 1036003704844, 207184461896, 947642630285, 147998441556, 935435960437, 958115348525, 846581071970, 1081259327557, 718637694977, 1100818415634, 816376840304, 891453571141, 229851725839, 934058852375, 945638801426, 193002799174, 96653213731, 556794970235, 746257383442, 763523367041, 457885089807, 961656258614, 970406690960, 335927509010, 953143197838, 1076317585480, 1100709822476, 458596941918, 1066321969170, 40637628481, 162992619592, 237244448861, 375173349440, 1005343539264, 295109656602, 239949316160, 1088155484172, 177474437147, 421078040692, 448007372869, 485476532235, 881569103883, 1069349339181, 994521972758, 167108214807, 639632605206, 288497598567, 529023434816, 841422471265]
  | 7 => [961353941123, 79918596167, 82122375241, 299341054022, 317263249515, 598255534093, 1090825355349, 191979716634, 687187558405, 410468286575, 854402859144, 317818011659, 771052666907, 803854417947, 222567858267, 424340291683, 759455744115, 779032264762, 1049864896635, 7229800460, 907846680599, 787948503170, 864093995026, 97615282191, 413686235248, 911480651857, 1068489900181, 174971748378, 911445393546, 665786908712, 115046744143, 752564633623, 963817439345, 1055529697295, 530562875432, 72517681222, 359571128337, 1111243882639, 634189840510, 267226251349, 710436454418, 505811370010, 524441681932, 86724968504, 411196784691, 716603850800, 859635843156, 622229782594, 1095735181357, 621635502206, 628565934115, 504308826163, 810695327818, 835752034327, 111380463694, 1036583501896, 780582977584]
  | _ => []
def Sd1_0_cpT_L7 : Nat → List Nat
  | 0 => [393580511297, 96797589563, 607214633018, 1007839215745, 149950431360, 928652066923, 321507885154, 828817211521, 28097314883, 413800398920, 1017416056913, 133858525219, 402245222472, 470839656463, 302594719892, 1032016625806, 1010813698196, 227209576577, 1102984970310, 487198228536, 112846700567, 198242336918, 523157831778, 884626620523, 1152177995889, 288647872529, 700115648533, 196522278968, 200186134586, 921061883927, 427062001676, 1089525317759, 20362887307, 956375695471, 21164130362, 393056550970, 529301176337, 70184075406, 209762975761, 467612467348, 978126438469, 493139787834, 564519960588, 1155712614488, 206247100486, 1011715801171, 1041134387217, 35875586176, 410685800554, 450017099848, 530013683797, 864519127125, 1166784462935, 458636329058, 655072362552, 906915414163, 785197891605, 680052523131, 154678329467, 240169713771, 133960040531, 1027482189896, 1063631388717, 1129519317126]
  | 1 => [33002946644, 55209230408, 841306406999, 1015927013448, 41622175862, 113134731393, 333175062540, 487944945763, 588195954801, 62821761137, 425226403947, 414262427666, 758708437120, 1000090304662, 1037021216866, 163033579532, 511647023202, 610468036692, 763490074683, 900810932345, 364152094776, 560081076331, 821454897242, 1136839622754, 748459458681, 940281364601, 744886829114, 1101940129804, 8212250772, 718673281163, 903253852243, 1092338188349, 569437454457, 808954363949, 364043894795, 758036299877, 868051517498, 143066923156, 476525625379, 656602890285, 1041413111929, 649237495843, 882490802315, 977378345041, 410787315840, 578993782799, 1105428152427, 112969580627, 527359410243, 477580886061, 1026457403501, 566269116431, 487263043605, 666179731473, 926406148203, 1092534993002, 1178249199766, 125686251592, 949556543533, 119603331142, 671908954195, 1067547492491, 1115004993605, 1117537435663]
  | 2 => [354675720299, 568428593208, 820271644819, 469012447375, 488046461057, 668891021384, 339289571467, 168527659025, 324798513259, 576641564822, 851111116922, 286693589009, 1180081127552, 101206130747, 688000860243, 1125328814178, 299199627412, 753352900714, 847061057594, 907404705915, 977833885752, 1148162736146, 371546193937, 432789389456, 587567726609, 1167000731660, 389796855936, 130303524928, 500932214923, 579783360523, 815548137585, 70121488491, 321964540054, 560819732622, 987989016641, 222674223125, 228565188730, 830612045923, 1081982189580, 482145140797, 467056001153, 1025490092077, 207562670095, 470589964349, 81096015928, 146286051427, 1109179695232, 739368042568, 136708620393, 638445289507, 179189907518, 210723668075, 462566719638, 585533882456, 837376934031, 964828135552, 1182110384184, 782001242195, 996801118220, 168713584655, 448568033419, 760696078348, 449687191610, 938480304235]
  | 3 => [1026769354787, 1123073786004, 322353889364, 151709220881, 463044870242, 499777208355, 658509987863, 765096231054, 1176716050502, 1042087280769, 123089977365, 521466151060, 443808808979, 813019037715, 529351180300, 46030717046, 69682135169, 723417104518, 228666703993, 827962949649, 1043984482321, 683803279467, 915272564842, 76715262050, 328558313531, 5017436175, 531451805803, 770427519103, 809735946255, 609499152493, 136810135597, 1006927544403, 117751152768, 352429801579, 234434199610, 266789126292, 585635397739, 837478449302, 541028646981, 992531710051, 259161915409, 824405459051, 114437652628, 432496836742, 997960515705, 615727759378, 1100427362321, 720636084351, 571232288890, 407391305876, 572318023692, 782201520266, 580937252883, 207676244089, 252031860754, 906103947309, 962968092783, 1036245794837, 362470637651, 1173772894347, 451577708562, 479375720553, 797895229527, 1149783113740]
  | 4 => [886326427713, 1075366330380, 928200982616, 1138227937292, 115819675693, 994750890123, 194030993469, 661905211413, 564644937835, 816487989398, 1183349735568, 305151606853, 340973125644, 547527327827, 556994658366, 690397053026, 636773335174, 990555996267, 880312909908, 108520996993, 682382000211, 963585572879, 115938492522, 393143255179, 782707523705, 46210547730, 918438215692, 273382899830, 849145298956, 906883039244, 11557535832, 753989320827, 857764528255, 1096562114618, 584910110779, 662327394319, 690850955309, 174750629995, 639297912960, 193197637731, 1043700908101, 1139676217451, 374396289041, 347031732239, 926404444227, 935023673431, 86247800847, 617800400908, 824354603136, 155932491870, 167271071851, 468222410775, 553360883770, 716557058177, 725745598481, 959209275520, 96096682112, 522814226447, 636549005327, 227895541777, 1178326728811, 43518132236, 918833397829, 279068409995]
  | 5 => [443216494603, 747821006969, 901613748353, 1121476018298, 641295384681, 646860701713, 1090120646744, 1100134809612, 1124868620426, 189596500032, 1036468420737, 118751363094, 173355827329, 11659051115, 761312575636, 285797711889, 982800269329, 1029619449961, 538515472507, 1122368749589, 228843651222, 577962705025, 684402671634, 696216453142, 135547846677, 266855645265, 684661276694, 203861131414, 238952251404, 1106682511377, 1142351331343, 116580220946, 227397074956, 446658904177, 93960667194, 203396939885, 417871233047, 861668966412, 895484166242, 129470234645, 780952862827, 316211396675, 354224635992, 1019889188881, 135647199250, 304656220227, 1060781228115, 612349247558, 653980139659, 1009777639469, 363938709652, 1061174509624, 416579649643, 585345794067, 683620040716, 59971600403, 448889028629, 770498560056, 154305560719, 188187607123, 389609226255, 667024687215, 1144472469522, 937488416862]
  | 6 => [1103277457425, 905319219245, 912658202731, 457177301113, 480224215105, 118616162322, 290786574424, 542629625999, 1138496241676, 575168118869, 806104203347, 583787348081, 621522780298, 1023993380936, 469724561477, 565699870827, 653752729683, 1032612610146, 365320732717, 642233991289, 1152633208917, 474730725459, 557483360271, 814145994859, 1065989046422, 481039417361, 632989679755, 1141078032469, 96852836375, 373496348816, 663329570833, 777088663673, 646568149086, 862173069439, 946706382931, 116753170541, 336798875775, 543385059449, 572996976745, 907151343628, 913883529234, 39834222604, 84641185837, 151769251857, 550377422893, 673018609685, 189303947276, 451620110465, 208188014742, 999202685035, 422407831635, 1092151804022, 513143144460, 685232095277, 663602462737, 1021293822100, 7475888229, 125359423635, 1134057357419, 270944764011, 522787815574, 939432214615, 414058020951, 1082931478656]
  | 7 => [467286753298, 516144300120, 266563092495, 809484877888, 930580004992, 1115536883733, 206016872466, 408102305814, 364444581957, 616287633470, 751558000768, 904468365400, 277255684107, 542030757976, 850844647518, 1023991939093, 99130146954, 940156846144, 1136262578294, 1160190623873, 45276463215, 235615813771, 812697976851, 895010537493]
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [3939462021137, 9694582603793, 5819327971351, 1456243867671, 8463501623319, 12605591191570, 4264300118039, 13521180950543, 2414732181527, 1275229765655, 8724752039954, 3230694440975, 3813366890519, 6550930587660, 10192290185228, 12330553573399, 7670590013463, 9172575387671, 11632747347989, 1049104875541, 2854629474325, 5906146066453, 9690730790927, 12380371419151, 2741142945804, 7098464403479, 10344433319948, 15615651086359, 4190318690327, 12606927863831, 8913891360785, 1479876083730, 2912675495957, 3611818459154]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 3 => Sd1_0_cpT_L3
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 6, 9]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 7, 7, 12, 15, 17, 21, 24, 28, 30, 31, 35, 40, 41, 43, 46, 50, 53, 56, 60, 63, 66, 67, 67, 69, 70, 75, 76, 77, 80, 80, 82, 82, 84, 85, 86, 86, 87, 89, 92, 93, 93, 95, 97, 98, 100, 102, 104, 106, 107, 109, 110, 111, 113, 114, 114]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 9, 12, 15, 17, 21, 22, 26, 30, 30, 30, 33, 34, 34, 34, 37, 37, 39, 40, 41, 44, 44, 46, 50, 51, 54, 56, 58, 60, 63, 65, 68, 72, 75, 77, 79, 81, 83, 85, 85, 88, 91, 91, 92, 94, 96, 99, 100, 101, 103, 105, 106, 108, 110, 112, 113, 116, 119, 119, 122, 126]
  | 1 => [126, 128, 131, 135, 140, 144, 144, 146, 148, 150, 155, 155, 159, 160, 162, 163, 165, 167, 168, 171, 173, 178, 178, 180, 182, 182, 182, 184, 188, 188, 191, 192, 194, 199, 204, 207, 211, 214, 216, 217, 220, 224, 224, 227, 229, 229, 229, 232, 233, 237, 238, 239, 239, 240, 242, 247, 251, 253, 253, 255, 257, 259, 260, 263]
  | 2 => [264, 267, 268, 269, 270, 273, 273, 276, 279, 280, 281, 283, 284, 287, 288, 288, 288, 289, 292, 297, 299, 302, 305, 307, 310, 313, 315, 317, 320, 323, 326, 328, 329, 331, 334, 338, 338, 339, 342, 342, 342, 344, 347, 348, 350, 350, 352, 355, 358, 362, 364, 364, 364, 366, 369, 371, 371, 372, 373, 374, 375, 378, 378, 381]
  | 3 => [384, 387, 388, 389, 391, 391, 393, 394, 394, 398, 400, 402, 402, 405, 407, 408, 408, 408, 409, 410, 411, 414, 415, 419, 422, 426, 428, 432, 433, 434, 436, 442, 443, 445, 449, 454, 455, 457, 459, 462, 466, 467, 469, 471, 475, 477, 478, 479, 482, 483, 484, 486, 487, 489, 491, 495, 497, 499, 501, 502, 504, 505]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 4, 4, 4, 6, 8, 10, 11, 13, 14, 15, 16, 17, 19, 19, 20, 25, 27, 30, 32, 32, 34, 37, 38, 41, 44, 44, 47, 53, 56, 57, 57, 58, 60, 62, 64, 68, 72, 72, 73, 75, 79, 84, 84, 88, 90, 90, 92, 96, 98, 99, 101, 105, 108, 111, 113, 115, 116, 121, 123, 128, 129, 131]
  | 1 => [133, 134, 135, 138, 139, 141, 141, 144, 144, 150, 154, 154, 155, 156, 157, 157, 159, 163, 166, 167, 168, 170, 172, 175, 176, 178, 179, 185, 187, 188, 190, 194, 195, 195, 195, 201, 202, 202, 203, 204, 206, 206, 207, 210, 213, 215, 215, 217, 219, 221, 222, 224, 226, 230, 232, 234, 235, 235, 237, 239, 240, 240, 241, 244]
  | 2 => [245, 250, 250, 250, 252, 256, 258, 260, 262, 264, 267, 272, 274, 275, 275, 278, 281, 283, 283, 286, 289, 290, 290, 293, 295, 298, 299, 300, 301, 302, 302, 305, 307, 310, 311, 312, 315, 316, 317, 319, 324, 326, 326, 329, 331, 333, 335, 338, 338, 339, 340, 344, 344, 347, 351, 351, 354, 356, 359, 360, 361, 361, 361, 362]
  | 3 => [364, 367, 369, 370, 372, 375, 377, 378, 383, 383, 384, 385, 387, 389, 393, 395, 396, 398, 402, 402, 404, 405, 409, 412, 416, 419, 425, 430, 432, 434, 436, 438, 440, 443, 446, 448, 450, 451, 453, 454, 456, 456, 460, 464, 468, 472]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3, 6, 7, 8, 9, 11, 16, 19, 21, 24, 28, 29, 30, 31, 34]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 3 => Sd1_0_cbT_L3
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
  | 0 => checkCutEntry dom_d5_4 roots_d5_4 8 s ws hint
  | 1 => checkCutEntry dom_d3_0 roots_d3_0 7 s ws hint
  | 2 => checkCutEntry dom_d3_2 roots_d3_2 7 s ws hint
  | 3 => checkCutEntry dom_d9_0 roots_d9_0 7 s ws hint
  | 4 => checkCutEntry dom_d33_32 roots_d33_32 7 s ws hint
  | 5 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 6 => checkCutEntry dom_d65_0 roots_d65_0 5 s ws hint
  | 7 => checkCutEntry dom_d97_32 roots_d97_32 4 s ws hint
  | 8 => checkCutEntry dom_d43_32 roots_d43_32 4 s ws hint
  | 9 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 10 => checkCutEntry dom_d43_34 roots_d43_34 4 s ws hint
  | 11 => checkCutEntry dom_d37_32 roots_d37_32 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd1_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 4) 3 0 = true)
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_0_z5_3 : span (Sd1_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_0_z5_4 : span (Sd1_0_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_0_z5_5 : span (Sd1_0_Z 5) 1 20 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 21 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_0_z5_1 i (by omega) (by omega) else span_ok Sd1_0_z5_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_0_z5_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_0_z5_4 i (by omega) (by omega) else span_ok Sd1_0_z5_5 i (by omega) (by omega))))
theorem Sd1_0_z6_0 : span (Sd1_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_0_z6_1 : span (Sd1_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_0_z6_2 : span (Sd1_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_0_z6_3 : span (Sd1_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_0_z6_4 : span (Sd1_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_0_z6_5 : span (Sd1_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_0_z6_6 : span (Sd1_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_0_z6_7 : span (Sd1_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_0_z6_8 : span (Sd1_0_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_0_z6_9 : span (Sd1_0_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_0_z6_10 : span (Sd1_0_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_0_z6_11 : span (Sd1_0_Z 6) 4 44 = true := by decide +kernel
theorem Sd1_0_z6_12 : span (Sd1_0_Z 6) 4 48 = true := by decide +kernel
theorem Sd1_0_z6_13 : span (Sd1_0_Z 6) 4 52 = true := by decide +kernel
theorem Sd1_0_z6_14 : span (Sd1_0_Z 6) 4 56 = true := by decide +kernel
theorem Sd1_0_z6_15 : span (Sd1_0_Z 6) 4 60 = true := by decide +kernel
theorem Sd1_0_z6_16 : span (Sd1_0_Z 6) 4 64 = true := by decide +kernel
theorem Sd1_0_z6_17 : span (Sd1_0_Z 6) 4 68 = true := by decide +kernel
theorem Sd1_0_z6_18 : span (Sd1_0_Z 6) 4 72 = true := by decide +kernel
theorem Sd1_0_z6_19 : span (Sd1_0_Z 6) 4 76 = true := by decide +kernel
theorem Sd1_0_z6_20 : span (Sd1_0_Z 6) 1 80 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 81 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else span_ok Sd1_0_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else span_ok Sd1_0_z6_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_0_z6_5 i (by omega) (by omega) else span_ok Sd1_0_z6_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z6_8 i (by omega) (by omega) else span_ok Sd1_0_z6_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z6_10 i (by omega) (by omega) else span_ok Sd1_0_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z6_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_0_z6_13 i (by omega) (by omega) else span_ok Sd1_0_z6_14 i (by omega) (by omega)))) else (if h2 : i < 72 then (if h3 : i < 64 then span_ok Sd1_0_z6_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_0_z6_16 i (by omega) (by omega) else span_ok Sd1_0_z6_17 i (by omega) (by omega))) else (if h3 : i < 76 then span_ok Sd1_0_z6_18 i (by omega) (by omega) else (if h4 : i < 80 then span_ok Sd1_0_z6_19 i (by omega) (by omega) else span_ok Sd1_0_z6_20 i (by omega) (by omega))))))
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
theorem Sd1_0_z7_12 : span (Sd1_0_Z 7) 4 48 = true := by decide +kernel
theorem Sd1_0_z7_13 : span (Sd1_0_Z 7) 4 52 = true := by decide +kernel
theorem Sd1_0_z7_14 : span (Sd1_0_Z 7) 4 56 = true := by decide +kernel
theorem Sd1_0_z7_15 : span (Sd1_0_Z 7) 4 60 = true := by decide +kernel
theorem Sd1_0_z7_16 : span (Sd1_0_Z 7) 4 64 = true := by decide +kernel
theorem Sd1_0_z7_17 : span (Sd1_0_Z 7) 4 68 = true := by decide +kernel
theorem Sd1_0_z7_18 : span (Sd1_0_Z 7) 4 72 = true := by decide +kernel
theorem Sd1_0_z7_19 : span (Sd1_0_Z 7) 2 76 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 78 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else span_ok Sd1_0_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z7_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else span_ok Sd1_0_z7_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z7_8 i (by omega) (by omega) else span_ok Sd1_0_z7_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z7_10 i (by omega) (by omega) else span_ok Sd1_0_z7_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z7_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_0_z7_13 i (by omega) (by omega) else span_ok Sd1_0_z7_14 i (by omega) (by omega)))) else (if h2 : i < 68 then (if h3 : i < 64 then span_ok Sd1_0_z7_15 i (by omega) (by omega) else span_ok Sd1_0_z7_16 i (by omega) (by omega)) else (if h3 : i < 72 then span_ok Sd1_0_z7_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_0_z7_18 i (by omega) (by omega) else span_ok Sd1_0_z7_19 i (by omega) (by omega))))))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 48, 49)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112985__k11_aux

theorem PEqualNP.Outside.V_meta_112985__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516024587263202335419006976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516024587263202335419006976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112985__k11_aux.upper, PEqualNP.Outside.V_meta_112985__k11_aux.lower⟩
