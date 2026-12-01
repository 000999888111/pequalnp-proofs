import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112993__k11_aux

def tabT : ℕ := 0xfffffff0ffffffe0 * 2 ^ 64 + 0xfff0f00000000000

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

def dom_d39_32 : Nat := (72340172821233664 * 18446744073709551616 + 72340172821233664)
set_option maxRecDepth 100000 in
def roots_d39_32 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_32_pairsG : List (Nat × Nat) := [(40, 56), (40, 104), (48, 56), (48, 112), (96, 104), (96, 112)]
set_option maxRecDepth 100000 in
def Sd39_32_r1sG : List Nat := [40, 40, 48, 48, 96, 96]
set_option maxRecDepth 100000 in
def Sd39_32_r2sG : List Nat := [56, 104, 56, 112, 104, 112]
def Sd39_32_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_32_pool6G : List Nat := []
def Sd39_32_xsM : List Nat := roots_d39_32.map (· &&& dom_d39_32)
def Sd39_32_goalM : Nat := goalT &&& dom_d39_32
def Sd39_32_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_32_dictT : Nat → List Nat
  | 0 => [(72058693549555712 * 18446744073709551616 + 72058693549555712), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72340172821233664 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_32_wireAt (i : Nat) : Nat := (Sd39_32_dictT (i / 64)).getD (i % 64) 0
def Sd39_32_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_32_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_32_stT_L2
  | 3 => Sd39_32_stT_L3
  | _ => fun _ => []
def Sd39_32_SS (s j : Nat) : List Nat := ((Sd39_32_stT s (j / 64)).getD (j % 64) []).map Sd39_32_wireAt
def Sd39_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_32_SS s j).map (fun w => (w, projBit Sd39_32_r1sG w, projBit Sd39_32_r2sG w))
theorem Sd39_32_SD_eq (s j : Nat) :
    Sd39_32_SD s j = (Sd39_32_SS s j).map (fun w => (w, projBit Sd39_32_r1sG w, projBit Sd39_32_r2sG w)) := rfl
def Sd39_32_htAt (s i : Nat) : Nat := hk 0 (Sd39_32_SS s i)
def Sd39_32_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_32_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd39_32_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd39_32_btT : Nat → Nat → List Nat
  | 2 => Sd39_32_btT_L2
  | 3 => Sd39_32_btT_L3
  | _ => fun _ => []
def Sd39_32_btAt (s b : Nat) : Nat := (Sd39_32_btT s (b / 64)).getD (b % 64) 0
def Sd39_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_32_htAt s) (Sd39_32_NN s) h1 4 (Sd39_32_btAt s (h1 % Sd39_32_BM s))
def Sd39_32_idx (s : Nat) (zs : List Nat) : Nat := Sd39_32_idxH s (hk 0 zs)
def Sd39_32_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_32_CM : Nat → Nat
  | _ => 1
def Sd39_32_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_32_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_32_cbAt (s b : Nat) : Nat := (Sd39_32_cbT s (b / 64)).getD (b % 64) 0
def Sd39_32_cpAt (s i : Nat) : Nat := (Sd39_32_cpT s (i / 64)).getD (i % 64) 0
def Sd39_32_cvAt (k : Nat) : Nat :=
  let e := (Sd39_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_32_cpAt s) (fun k => Sd39_32_checkCutByIdx s ws (Sd39_32_cvAt k)) (h1 / Sd39_32_CM s) 12
    (Sd39_32_cbAt s (h1 % Sd39_32_CM s)) (Sd39_32_cbAt s (h1 % Sd39_32_CM s + 1))
def Sd39_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_32_cutHitH s (hk 0 ws) ws
theorem Sd39_32_cutHitH_sound {u ys} (h : Sd39_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_32 Sd39_32_goalM u ys := by
  unfold Sd39_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_32_checkCutByIdx u ys (Sd39_32_cvAt k) = true := hk1
  unfold Sd39_32_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_32_cutHit_sound {u ys} (h : Sd39_32_cutHit u ys = true) : ¬ RunD dom_d39_32 Sd39_32_goalM u ys := Sd39_32_cutHitH_sound h
def Sd39_32_symsG : List (List (Nat × Nat)) := []
theorem Sd39_32_symsG_ok : Sd39_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_32 == dom_d39_32) && (applyMoves ms Sd39_32_goalM == Sd39_32_goalM)) = true := by decide +kernel
def Sd39_32_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_32_xsG : List Nat := [(72058693549555712 * 18446744073709551616 + 72058693549555712), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72340172821233664 * 18446744073709551616 + 0)]
def Sd39_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_32_symsG cz (hk 0 cz)
def Sd39_32_oriC (zs : List Nat) : List Nat := capply dom_d39_32 Sd39_32_goalM (csel (ckeys Sd39_32_xsG Sd39_32_goalM zs) Sd39_32_netG) zs
def Sd39_32_ori (zs : List Nat) : List Nat := Sd39_32_oriP (Sd39_32_oriC zs)
theorem Sd39_32_ori_ok {u ys} (h : RunD dom_d39_32 Sd39_32_goalM u ys) : RunD dom_d39_32 Sd39_32_goalM u (Sd39_32_ori ys) :=
  pickMin_runD 0 (Sd39_32_oriC ys) (capply_runD (csel (ckeys Sd39_32_xsG Sd39_32_goalM ys) Sd39_32_netG) ys h) Sd39_32_symsG (Sd39_32_oriC ys) (hk 0 (Sd39_32_oriC ys)) Sd39_32_symsG_ok (capply_runD (csel (ckeys Sd39_32_xsG Sd39_32_goalM ys) Sd39_32_netG) ys h)
def Sd39_32_Z (s : Nat) := bar dom_d39_32 Sd39_32_goalM Sd39_32_pairsG Sd39_32_r1sG Sd39_32_r2sG Sd39_32_mpG Sd39_32_SD Sd39_32_SS Sd39_32_NN Sd39_32_htAt Sd39_32_idxH Sd39_32_ori 0 Sd39_32_pool6G Sd39_32_cutHitH s
theorem Sd39_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_32_Z 0 i = true := by omega
theorem Sd39_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_32_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_32_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_32_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_32_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_32_Z 3) 1 0 = true)
theorem Sd39_32_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_32_NN s, Sd39_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_32_z3 i (Nat.zero_le i) hi
def Sd39_32_RootG (s : Nat) : Bool :=
  scr dom_d39_32 Sd39_32_goalM s Sd39_32_pool6G Sd39_32_xsM || Sd39_32_cutHit s (Sd39_32_ori Sd39_32_xsM) || found Sd39_32_SS Sd39_32_NN Sd39_32_idx s (Sd39_32_ori Sd39_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_32_rootChecked : span Sd39_32_RootG 2 2 = true := by decide +kernel
theorem Sd39_32_proper_failG : ∀ zs ∈ Sd39_32_xsM.sublists, zs ≠ Sd39_32_xsM → unorientedCov Sd39_32_pairsG zs = false := by decide +kernel
theorem Sd39_32_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_32 Sd39_32_goalM s Sd39_32_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_32_rootChecked s hmin (by omega)
  unfold Sd39_32_RootG at hr
  rw [scr_no Sd39_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_32_cutHit_sound hcut (Sd39_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_32_SD_eq (by decide +kernel) Sd39_32_ori_ok Sd39_32_cutHitH_sound Sd39_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_32_ori_ok h))
theorem Sd39_32_noCircuit : Lower dom_d39_32 roots_d39_32 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_32_proper_failG Sd39_32_noRunFull
theorem low_d39_32 : Lower dom_d39_32 roots_d39_32 goalT 4 := Sd39_32_noCircuit

def dom_d51_32 : Nat := (18764712116224 * 18446744073709551616 + 18764712116224)
set_option maxRecDepth 100000 in
def roots_d51_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_32 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d51_32 : Lower dom_d39_32 roots_d39_32 (applyMoves isoMv_d51_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_32
theorem low_d51_32 : Lower dom_d51_32 roots_d51_32 goalT 4 :=
  lower_iso isoMv_d51_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_32

def dom_d99_32 : Nat := 1229782937960972288
set_option maxRecDepth 100000 in
def roots_d99_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d99_32 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), (17361641481138401520, 60)]
theorem lowT_d99_32 : Lower dom_d39_32 roots_d39_32 (applyMoves isoMv_d99_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_32
theorem low_d99_32 : Lower dom_d99_32 roots_d99_32 goalT 4 :=
  lower_iso isoMv_d99_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d99_32

def dom_d35_32 : Nat := (1229782937960972288 * 18446744073709551616 + 1229782937960972288)
set_option maxRecDepth 100000 in
def roots_d35_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_32_pairsG : List (Nat × Nat) := [(36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (40, 104), (48, 52), (48, 56), (48, 112), (96, 100), (96, 104), (96, 112)]
set_option maxRecDepth 100000 in
def Sd35_32_r1sG : List Nat := [36, 36, 36, 40, 40, 40, 48, 48, 48, 96, 96, 96]
set_option maxRecDepth 100000 in
def Sd35_32_r2sG : List Nat := [44, 52, 100, 44, 56, 104, 52, 56, 112, 100, 104, 112]
def Sd35_32_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_32_pool6G : List Nat := []
def Sd35_32_xsM : List Nat := roots_d35_32.map (· &&& dom_d35_32)
def Sd35_32_goalM : Nat := goalT &&& dom_d35_32
def Sd35_32_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd35_32_dictT : Nat → List Nat
  | 0 => [(1157442765139738624 * 18446744073709551616 + 1157442765139738624), (1229782864946528256 * 18446744073709551616 + 1229782864946528256), (1229782937960972288 * 18446744073709551616 + 1224997790342447104), (1229782937960972288 * 18446744073709551616 + 1229764173248856064), 18764712116224, (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1229764173248856064 * 18446744073709551616 + 1229764173248856064), (1229782937960972288 * 18446744073709551616 + 0), (1229782937960972288 * 18446744073709551616 + 1229782864946528256), (4785147618525184 * 18446744073709551616 + 4785147618525184), (72340172821233664 * 18446744073709551616 + 72340172821233664)]
  | _ => []
def Sd35_32_wireAt (i : Nat) : Nat := (Sd35_32_dictT (i / 64)).getD (i % 64) 0
def Sd35_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_32_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 0, 5, 6, 7], [0, 5, 6, 7, 8], [9, 10, 6, 7], [0, 5, 6, 2, 3]]
  | _ => []
def Sd35_32_stT_L5 : Nat → List (List Nat)
  | 0 => [[10, 5, 6, 7], [0, 5, 6, 7], [0, 5, 6, 7, 3]]
  | _ => []
def Sd35_32_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 7]]
  | _ => []
def Sd35_32_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_32_stT_L3
  | 4 => Sd35_32_stT_L4
  | 5 => Sd35_32_stT_L5
  | 6 => Sd35_32_stT_L6
  | _ => fun _ => []
def Sd35_32_SS (s j : Nat) : List Nat := ((Sd35_32_stT s (j / 64)).getD (j % 64) []).map Sd35_32_wireAt
def Sd35_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_32_SS s j).map (fun w => (w, projBit Sd35_32_r1sG w, projBit Sd35_32_r2sG w))
theorem Sd35_32_SD_eq (s j : Nat) :
    Sd35_32_SD s j = (Sd35_32_SS s j).map (fun w => (w, projBit Sd35_32_r1sG w, projBit Sd35_32_r2sG w)) := rfl
def Sd35_32_htAt (s i : Nat) : Nat := hk 0 (Sd35_32_SS s i)
def Sd35_32_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd35_32_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_32_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 2, 2]
  | _ => []
def Sd35_32_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3]
  | _ => []
def Sd35_32_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd35_32_btT : Nat → Nat → List Nat
  | 3 => Sd35_32_btT_L3
  | 4 => Sd35_32_btT_L4
  | 5 => Sd35_32_btT_L5
  | 6 => Sd35_32_btT_L6
  | _ => fun _ => []
def Sd35_32_btAt (s b : Nat) : Nat := (Sd35_32_btT s (b / 64)).getD (b % 64) 0
def Sd35_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_32_htAt s) (Sd35_32_NN s) h1 4 (Sd35_32_btAt s (h1 % Sd35_32_BM s))
def Sd35_32_idx (s : Nat) (zs : List Nat) : Nat := Sd35_32_idxH s (hk 0 zs)
def Sd35_32_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd35_32_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd35_32_cpT_L2 : Nat → List Nat
  | 0 => [280338419023872]
  | _ => []
def Sd35_32_cpT_L3 : Nat → List Nat
  | 0 => [32558580170753, 86947370565634, 48646909132800, 72032277299202]
  | _ => []
def Sd35_32_cpT_L4 : Nat → List Nat
  | 0 => [38346727882753, 11720032124930, 43745995587586, 52168422326274, 46368411222016, 27556831428608, 30095470493696, 10963026575360]
  | _ => []
def Sd35_32_cpT_L5 : Nat → List Nat
  | 0 => [115921028120576, 29300080312322]
  | _ => []
def Sd35_32_cpT : Nat → Nat → List Nat
  | 2 => Sd35_32_cpT_L2
  | 3 => Sd35_32_cpT_L3
  | 4 => Sd35_32_cpT_L4
  | 5 => Sd35_32_cpT_L5
  | _ => fun _ => []
def Sd35_32_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_32_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 3, 4]
  | _ => []
def Sd35_32_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 7, 8]
  | _ => []
def Sd35_32_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def Sd35_32_cbT : Nat → Nat → List Nat
  | 2 => Sd35_32_cbT_L2
  | 3 => Sd35_32_cbT_L3
  | 4 => Sd35_32_cbT_L4
  | 5 => Sd35_32_cbT_L5
  | _ => fun _ => []
def Sd35_32_cbAt (s b : Nat) : Nat := (Sd35_32_cbT s (b / 64)).getD (b % 64) 0
def Sd35_32_cpAt (s i : Nat) : Nat := (Sd35_32_cpT s (i / 64)).getD (i % 64) 0
def Sd35_32_cvAt (k : Nat) : Nat :=
  let e := (Sd35_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d39_32 roots_d39_32 4 s ws hint
  | 1 => checkCutEntry dom_d51_32 roots_d51_32 4 s ws hint
  | 2 => checkCutEntry dom_d99_32 roots_d99_32 4 s ws hint
  | _ => false
def Sd35_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_32_cpAt s) (fun k => Sd35_32_checkCutByIdx s ws (Sd35_32_cvAt k)) (h1 / Sd35_32_CM s) 12
    (Sd35_32_cbAt s (h1 % Sd35_32_CM s)) (Sd35_32_cbAt s (h1 % Sd35_32_CM s + 1))
def Sd35_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_32_cutHitH s (hk 0 ws) ws
theorem Sd35_32_cutHitH_sound {u ys} (h : Sd35_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_32 Sd35_32_goalM u ys := by
  unfold Sd35_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_32_checkCutByIdx u ys (Sd35_32_cvAt k) = true := hk1
  unfold Sd35_32_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_32 _ hc
  · contradiction
theorem Sd35_32_cutHit_sound {u ys} (h : Sd35_32_cutHit u ys = true) : ¬ RunD dom_d35_32 Sd35_32_goalM u ys := Sd35_32_cutHitH_sound h
def Sd35_32_symsG : List (List (Nat × Nat)) := []
theorem Sd35_32_symsG_ok : Sd35_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_32 == dom_d35_32) && (applyMoves ms Sd35_32_goalM == Sd35_32_goalM)) = true := by decide +kernel
def Sd35_32_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (2, 3, 18446462603027742720, 48), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd35_32_xsG : List Nat := [(1157442765139738624 * 18446744073709551616 + 1157442765139738624), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1229764173248856064 * 18446744073709551616 + 1229764173248856064), (1229782937960972288 * 18446744073709551616 + 0)]
def Sd35_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_32_symsG cz (hk 0 cz)
def Sd35_32_oriC (zs : List Nat) : List Nat := capply dom_d35_32 Sd35_32_goalM (csel (ckeys Sd35_32_xsG Sd35_32_goalM zs) Sd35_32_netG) zs
def Sd35_32_ori (zs : List Nat) : List Nat := Sd35_32_oriP (Sd35_32_oriC zs)
theorem Sd35_32_ori_ok {u ys} (h : RunD dom_d35_32 Sd35_32_goalM u ys) : RunD dom_d35_32 Sd35_32_goalM u (Sd35_32_ori ys) :=
  pickMin_runD 0 (Sd35_32_oriC ys) (capply_runD (csel (ckeys Sd35_32_xsG Sd35_32_goalM ys) Sd35_32_netG) ys h) Sd35_32_symsG (Sd35_32_oriC ys) (hk 0 (Sd35_32_oriC ys)) Sd35_32_symsG_ok (capply_runD (csel (ckeys Sd35_32_xsG Sd35_32_goalM ys) Sd35_32_netG) ys h)
def Sd35_32_Z (s : Nat) := bar dom_d35_32 Sd35_32_goalM Sd35_32_pairsG Sd35_32_r1sG Sd35_32_r2sG Sd35_32_mpG Sd35_32_SD Sd35_32_SS Sd35_32_NN Sd35_32_htAt Sd35_32_idxH Sd35_32_ori 0 Sd35_32_pool6G Sd35_32_cutHitH s
theorem Sd35_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_32_Z 0 i = true := by omega
theorem Sd35_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_32_Z 1 i = true := by omega
theorem Sd35_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_32_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_32_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_32_z4 : ∀ i, 0 ≤ i → i < 4 → Sd35_32_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd35_32_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_32_z5 : ∀ i, 0 ≤ i → i < 3 → Sd35_32_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd35_32_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_32_z6 : ∀ i, 0 ≤ i → i < 1 → Sd35_32_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd35_32_Z 6) 1 0 = true)
theorem Sd35_32_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd35_32_NN s, Sd35_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_32_z6 i (Nat.zero_le i) hi
def Sd35_32_RootG (s : Nat) : Bool :=
  scr dom_d35_32 Sd35_32_goalM s Sd35_32_pool6G Sd35_32_xsM || Sd35_32_cutHit s (Sd35_32_ori Sd35_32_xsM) || found Sd35_32_SS Sd35_32_NN Sd35_32_idx s (Sd35_32_ori Sd35_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_32_rootChecked : span Sd35_32_RootG 4 3 = true := by decide +kernel
theorem Sd35_32_proper_failG : ∀ zs ∈ Sd35_32_xsM.sublists, zs ≠ Sd35_32_xsM → unorientedCov Sd35_32_pairsG zs = false := by decide +kernel
theorem Sd35_32_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d35_32 Sd35_32_goalM s Sd35_32_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_32_rootChecked s hmin (by omega)
  unfold Sd35_32_RootG at hr
  rw [scr_no Sd35_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_32_cutHit_sound hcut (Sd35_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_32_SD_eq (by decide +kernel) Sd35_32_ori_ok Sd35_32_cutHitH_sound Sd35_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_32_ori_ok h))
theorem Sd35_32_noCircuit : Lower dom_d35_32 roots_d35_32 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd35_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd35_32_proper_failG Sd35_32_noRunFull
theorem low_d35_32 : Lower dom_d35_32 roots_d35_32 goalT 7 := Sd35_32_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1229782937960972288 * 18446744073709551616 + 1229782937960972288), 12, 44)] (by decide +kernel) (by decide +kernel) low_d35_32

def dom_d39_34 : Nat := (289360691284934656 * 18446744073709551616 + 289360691284934656)
set_option maxRecDepth 100000 in
def roots_d39_34 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_34_pairsG : List (Nat × Nat) := [(42, 58), (42, 106), (50, 58), (50, 114), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd39_34_r1sG : List Nat := [42, 42, 50, 50, 98, 98]
set_option maxRecDepth 100000 in
def Sd39_34_r2sG : List Nat := [58, 106, 58, 114, 106, 114]
def Sd39_34_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_34_pool6G : List Nat := []
def Sd39_34_xsM : List Nat := roots_d39_34.map (· &&& dom_d39_34)
def Sd39_34_goalM : Nat := goalT &&& dom_d39_34
def Sd39_34_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_34_dictT : Nat → List Nat
  | 0 => [(288234774198222848 * 18446744073709551616 + 288234774198222848), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289360691284934656 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_34_wireAt (i : Nat) : Nat := (Sd39_34_dictT (i / 64)).getD (i % 64) 0
def Sd39_34_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_34_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_34_stT_L2
  | 3 => Sd39_34_stT_L3
  | _ => fun _ => []
def Sd39_34_SS (s j : Nat) : List Nat := ((Sd39_34_stT s (j / 64)).getD (j % 64) []).map Sd39_34_wireAt
def Sd39_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_34_SS s j).map (fun w => (w, projBit Sd39_34_r1sG w, projBit Sd39_34_r2sG w))
theorem Sd39_34_SD_eq (s j : Nat) :
    Sd39_34_SD s j = (Sd39_34_SS s j).map (fun w => (w, projBit Sd39_34_r1sG w, projBit Sd39_34_r2sG w)) := rfl
def Sd39_34_htAt (s i : Nat) : Nat := hk 0 (Sd39_34_SS s i)
def Sd39_34_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_34_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_34_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_34_btT : Nat → Nat → List Nat
  | 2 => Sd39_34_btT_L2
  | 3 => Sd39_34_btT_L3
  | _ => fun _ => []
def Sd39_34_btAt (s b : Nat) : Nat := (Sd39_34_btT s (b / 64)).getD (b % 64) 0
def Sd39_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_34_htAt s) (Sd39_34_NN s) h1 4 (Sd39_34_btAt s (h1 % Sd39_34_BM s))
def Sd39_34_idx (s : Nat) (zs : List Nat) : Nat := Sd39_34_idxH s (hk 0 zs)
def Sd39_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_34_CM : Nat → Nat
  | _ => 1
def Sd39_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_34_cbAt (s b : Nat) : Nat := (Sd39_34_cbT s (b / 64)).getD (b % 64) 0
def Sd39_34_cpAt (s i : Nat) : Nat := (Sd39_34_cpT s (i / 64)).getD (i % 64) 0
def Sd39_34_cvAt (k : Nat) : Nat :=
  let e := (Sd39_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_34_cpAt s) (fun k => Sd39_34_checkCutByIdx s ws (Sd39_34_cvAt k)) (h1 / Sd39_34_CM s) 12
    (Sd39_34_cbAt s (h1 % Sd39_34_CM s)) (Sd39_34_cbAt s (h1 % Sd39_34_CM s + 1))
def Sd39_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_34_cutHitH s (hk 0 ws) ws
theorem Sd39_34_cutHitH_sound {u ys} (h : Sd39_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_34 Sd39_34_goalM u ys := by
  unfold Sd39_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_34_checkCutByIdx u ys (Sd39_34_cvAt k) = true := hk1
  unfold Sd39_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_34_cutHit_sound {u ys} (h : Sd39_34_cutHit u ys = true) : ¬ RunD dom_d39_34 Sd39_34_goalM u ys := Sd39_34_cutHitH_sound h
def Sd39_34_symsG : List (List (Nat × Nat)) := []
theorem Sd39_34_symsG_ok : Sd39_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_34 == dom_d39_34) && (applyMoves ms Sd39_34_goalM == Sd39_34_goalM)) = true := by decide +kernel
def Sd39_34_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_34_xsG : List Nat := [(288234774198222848 * 18446744073709551616 + 288234774198222848), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289360691284934656 * 18446744073709551616 + 0)]
def Sd39_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_34_symsG cz (hk 0 cz)
def Sd39_34_oriC (zs : List Nat) : List Nat := capply dom_d39_34 Sd39_34_goalM (csel (ckeys Sd39_34_xsG Sd39_34_goalM zs) Sd39_34_netG) zs
def Sd39_34_ori (zs : List Nat) : List Nat := Sd39_34_oriP (Sd39_34_oriC zs)
theorem Sd39_34_ori_ok {u ys} (h : RunD dom_d39_34 Sd39_34_goalM u ys) : RunD dom_d39_34 Sd39_34_goalM u (Sd39_34_ori ys) :=
  pickMin_runD 0 (Sd39_34_oriC ys) (capply_runD (csel (ckeys Sd39_34_xsG Sd39_34_goalM ys) Sd39_34_netG) ys h) Sd39_34_symsG (Sd39_34_oriC ys) (hk 0 (Sd39_34_oriC ys)) Sd39_34_symsG_ok (capply_runD (csel (ckeys Sd39_34_xsG Sd39_34_goalM ys) Sd39_34_netG) ys h)
def Sd39_34_Z (s : Nat) := bar dom_d39_34 Sd39_34_goalM Sd39_34_pairsG Sd39_34_r1sG Sd39_34_r2sG Sd39_34_mpG Sd39_34_SD Sd39_34_SS Sd39_34_NN Sd39_34_htAt Sd39_34_idxH Sd39_34_ori 0 Sd39_34_pool6G Sd39_34_cutHitH s
theorem Sd39_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_34_Z 0 i = true := by omega
theorem Sd39_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_34_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_34_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_34_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_34_Z 3) 1 0 = true)
theorem Sd39_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_34_NN s, Sd39_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z3 i (Nat.zero_le i) hi
def Sd39_34_RootG (s : Nat) : Bool :=
  scr dom_d39_34 Sd39_34_goalM s Sd39_34_pool6G Sd39_34_xsM || Sd39_34_cutHit s (Sd39_34_ori Sd39_34_xsM) || found Sd39_34_SS Sd39_34_NN Sd39_34_idx s (Sd39_34_ori Sd39_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_rootChecked : span Sd39_34_RootG 2 2 = true := by decide +kernel
theorem Sd39_34_proper_failG : ∀ zs ∈ Sd39_34_xsM.sublists, zs ≠ Sd39_34_xsM → unorientedCov Sd39_34_pairsG zs = false := by decide +kernel
theorem Sd39_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_34 Sd39_34_goalM s Sd39_34_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_34_rootChecked s hmin (by omega)
  unfold Sd39_34_RootG at hr
  rw [scr_no Sd39_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_34_cutHit_sound hcut (Sd39_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_34_SD_eq (by decide +kernel) Sd39_34_ori_ok Sd39_34_cutHitH_sound Sd39_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_34_ori_ok h))
theorem Sd39_34_noCircuit : Lower dom_d39_34 roots_d39_34 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_34_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_34_proper_failG Sd39_34_noRunFull
theorem low_d39_34 : Lower dom_d39_34 roots_d39_34 goalT 4 := Sd39_34_noCircuit

def dom_d51_34 : Nat := (75058848464896 * 18446744073709551616 + 75058848464896)
set_option maxRecDepth 100000 in
def roots_d51_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_34 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d51_34 : Lower dom_d39_34 roots_d39_34 (applyMoves isoMv_d51_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_34
theorem low_d51_34 : Lower dom_d51_34 roots_d51_34 goalT 4 :=
  lower_iso isoMv_d51_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_34

def dom_d99_34 : Nat := 4919131751843889152
set_option maxRecDepth 100000 in
def roots_d99_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d99_34 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), (17361641481138401520, 60)]
theorem lowT_d99_34 : Lower dom_d39_34 roots_d39_34 (applyMoves isoMv_d99_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_34
theorem low_d99_34 : Lower dom_d99_34 roots_d99_34 goalT 4 :=
  lower_iso isoMv_d99_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d99_34

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_34_pairsG : List (Nat × Nat) := [(38, 46), (38, 54), (38, 102), (42, 46), (42, 58), (42, 106), (50, 54), (50, 58), (50, 114), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd35_34_r1sG : List Nat := [38, 38, 38, 42, 42, 42, 50, 50, 50, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd35_34_r2sG : List Nat := [46, 54, 102, 46, 58, 106, 54, 58, 114, 102, 106, 114]
def Sd35_34_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_34_pool6G : List Nat := []
def Sd35_34_xsM : List Nat := roots_d35_34.map (· &&& dom_d35_34)
def Sd35_34_goalM : Nat := goalT &&& dom_d35_34
def Sd35_34_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd35_34_dictT : Nat → List Nat
  | 0 => [(4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4919131459786113024 * 18446744073709551616 + 4919131459786113024), (4919131751843889152 * 18446744073709551616 + 4899991161369788416), (4919131751843889152 * 18446744073709551616 + 4919056692995424256), (19140590474100736 * 18446744073709551616 + 19140590474100736), (289360691284934656 * 18446744073709551616 + 289360691284934656), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (4919131751843889152 * 18446744073709551616 + 0), 75058848464896, (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4919131751843889152 * 18446744073709551616 + 4919131459786113024)]
  | _ => []
def Sd35_34_wireAt (i : Nat) : Nat := (Sd35_34_dictT (i / 64)).getD (i % 64) 0
def Sd35_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_34_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 5, 6, 7], [8, 0, 9, 6, 7], [0, 9, 6, 7, 10], [0, 9, 6, 2, 3]]
  | _ => []
def Sd35_34_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 9, 6, 7], [0, 9, 6, 7, 3], [5, 9, 6, 7]]
  | _ => []
def Sd35_34_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 9, 6, 7]]
  | _ => []
def Sd35_34_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_34_stT_L3
  | 4 => Sd35_34_stT_L4
  | 5 => Sd35_34_stT_L5
  | 6 => Sd35_34_stT_L6
  | _ => fun _ => []
def Sd35_34_SS (s j : Nat) : List Nat := ((Sd35_34_stT s (j / 64)).getD (j % 64) []).map Sd35_34_wireAt
def Sd35_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w))
theorem Sd35_34_SD_eq (s j : Nat) :
    Sd35_34_SD s j = (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w)) := rfl
def Sd35_34_htAt (s i : Nat) : Nat := hk 0 (Sd35_34_SS s i)
def Sd35_34_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd35_34_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd35_34_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 1, 2]
  | _ => []
def Sd35_34_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3]
  | _ => []
def Sd35_34_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_34_btT : Nat → Nat → List Nat
  | 3 => Sd35_34_btT_L3
  | 4 => Sd35_34_btT_L4
  | 5 => Sd35_34_btT_L5
  | 6 => Sd35_34_btT_L6
  | _ => fun _ => []
def Sd35_34_btAt (s b : Nat) : Nat := (Sd35_34_btT s (b / 64)).getD (b % 64) 0
def Sd35_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_34_htAt s) (Sd35_34_NN s) h1 4 (Sd35_34_btAt s (h1 % Sd35_34_BM s))
def Sd35_34_idx (s : Nat) (zs : List Nat) : Nat := Sd35_34_idxH s (hk 0 zs)
def Sd35_34_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd35_34_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd35_34_cpT_L2 : Nat → List Nat
  | 0 => [200799187435520]
  | _ => []
def Sd35_34_cpT_L3 : Nat → List Nat
  | 0 => [21643184570370, 86094532444162, 331833671680, 4273570250753]
  | _ => []
def Sd35_34_cpT_L4 : Nat → List Nat
  | 0 => [7834124877826, 15349623881728, 51656719466498, 29891823730688, 40822974709760, 54123769430018, 38358158540800, 99325968385]
  | _ => []
def Sd35_34_cpT_L5 : Nat → List Nat
  | 0 => [19585312161794, 95895396417536]
  | _ => []
def Sd35_34_cpT : Nat → Nat → List Nat
  | 2 => Sd35_34_cpT_L2
  | 3 => Sd35_34_cpT_L3
  | 4 => Sd35_34_cpT_L4
  | 5 => Sd35_34_cpT_L5
  | _ => fun _ => []
def Sd35_34_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_34_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2, 4]
  | _ => []
def Sd35_34_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 3, 6, 7, 8]
  | _ => []
def Sd35_34_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2]
  | _ => []
def Sd35_34_cbT : Nat → Nat → List Nat
  | 2 => Sd35_34_cbT_L2
  | 3 => Sd35_34_cbT_L3
  | 4 => Sd35_34_cbT_L4
  | 5 => Sd35_34_cbT_L5
  | _ => fun _ => []
def Sd35_34_cbAt (s b : Nat) : Nat := (Sd35_34_cbT s (b / 64)).getD (b % 64) 0
def Sd35_34_cpAt (s i : Nat) : Nat := (Sd35_34_cpT s (i / 64)).getD (i % 64) 0
def Sd35_34_cvAt (k : Nat) : Nat :=
  let e := (Sd35_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d39_34 roots_d39_34 4 s ws hint
  | 1 => checkCutEntry dom_d51_34 roots_d51_34 4 s ws hint
  | 2 => checkCutEntry dom_d99_34 roots_d99_34 4 s ws hint
  | _ => false
def Sd35_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_34_cpAt s) (fun k => Sd35_34_checkCutByIdx s ws (Sd35_34_cvAt k)) (h1 / Sd35_34_CM s) 12
    (Sd35_34_cbAt s (h1 % Sd35_34_CM s)) (Sd35_34_cbAt s (h1 % Sd35_34_CM s + 1))
def Sd35_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_34_cutHitH s (hk 0 ws) ws
theorem Sd35_34_cutHitH_sound {u ys} (h : Sd35_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := by
  unfold Sd35_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_34_checkCutByIdx u ys (Sd35_34_cvAt k) = true := hk1
  unfold Sd35_34_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_34 _ hc
  · contradiction
theorem Sd35_34_cutHit_sound {u ys} (h : Sd35_34_cutHit u ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := Sd35_34_cutHitH_sound h
def Sd35_34_symsG : List (List (Nat × Nat)) := []
theorem Sd35_34_symsG_ok : Sd35_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_34 == dom_d35_34) && (applyMoves ms Sd35_34_goalM == Sd35_34_goalM)) = true := by decide +kernel
def Sd35_34_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (2, 3, 18446462603027742720, 48), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd35_34_xsG : List Nat := [(4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (4919131751843889152 * 18446744073709551616 + 0)]
def Sd35_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_34_symsG cz (hk 0 cz)
def Sd35_34_oriC (zs : List Nat) : List Nat := capply dom_d35_34 Sd35_34_goalM (csel (ckeys Sd35_34_xsG Sd35_34_goalM zs) Sd35_34_netG) zs
def Sd35_34_ori (zs : List Nat) : List Nat := Sd35_34_oriP (Sd35_34_oriC zs)
theorem Sd35_34_ori_ok {u ys} (h : RunD dom_d35_34 Sd35_34_goalM u ys) : RunD dom_d35_34 Sd35_34_goalM u (Sd35_34_ori ys) :=
  pickMin_runD 0 (Sd35_34_oriC ys) (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h) Sd35_34_symsG (Sd35_34_oriC ys) (hk 0 (Sd35_34_oriC ys)) Sd35_34_symsG_ok (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h)
def Sd35_34_Z (s : Nat) := bar dom_d35_34 Sd35_34_goalM Sd35_34_pairsG Sd35_34_r1sG Sd35_34_r2sG Sd35_34_mpG Sd35_34_SD Sd35_34_SS Sd35_34_NN Sd35_34_htAt Sd35_34_idxH Sd35_34_ori 0 Sd35_34_pool6G Sd35_34_cutHitH s
theorem Sd35_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 0 i = true := by omega
theorem Sd35_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 1 i = true := by omega
theorem Sd35_34_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z4 : ∀ i, 0 ≤ i → i < 4 → Sd35_34_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z5 : ∀ i, 0 ≤ i → i < 3 → Sd35_34_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z6 : ∀ i, 0 ≤ i → i < 1 → Sd35_34_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 6) 1 0 = true)
theorem Sd35_34_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd35_34_NN s, Sd35_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z6 i (Nat.zero_le i) hi
def Sd35_34_RootG (s : Nat) : Bool :=
  scr dom_d35_34 Sd35_34_goalM s Sd35_34_pool6G Sd35_34_xsM || Sd35_34_cutHit s (Sd35_34_ori Sd35_34_xsM) || found Sd35_34_SS Sd35_34_NN Sd35_34_idx s (Sd35_34_ori Sd35_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_rootChecked : span Sd35_34_RootG 4 3 = true := by decide +kernel
theorem Sd35_34_proper_failG : ∀ zs ∈ Sd35_34_xsM.sublists, zs ≠ Sd35_34_xsM → unorientedCov Sd35_34_pairsG zs = false := by decide +kernel
theorem Sd35_34_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d35_34 Sd35_34_goalM s Sd35_34_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_34_rootChecked s hmin (by omega)
  unfold Sd35_34_RootG at hr
  rw [scr_no Sd35_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_34_cutHit_sound hcut (Sd35_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_34_SD_eq (by decide +kernel) Sd35_34_ori_ok Sd35_34_cutHitH_sound Sd35_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_34_ori_ok h))
theorem Sd35_34_noCircuit : Lower dom_d35_34 roots_d35_34 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd35_34_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd35_34_proper_failG Sd35_34_noRunFull
theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 7 := Sd35_34_noCircuit

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 14, 46)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d15_4 : Nat := (4503668347895824 * 18446744073709551616 + 4503668347895824)
set_option maxRecDepth 100000 in
def roots_d15_4 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_4 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d15_4 : Lower dom_d39_32 roots_d39_32 (applyMoves isoMv_d15_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_32
theorem low_d15_4 : Lower dom_d15_4 roots_d15_4 goalT 4 :=
  lower_iso isoMv_d15_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_4

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4503668347895824 * 18446744073709551616 + 4503668347895824), 48, 52)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d43_34 : Nat := (19140590474100736 * 18446744073709551616 + 19140590474100736)
set_option maxRecDepth 100000 in
def roots_d43_34 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_34 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d43_34 : Lower dom_d39_34 roots_d39_34 (applyMoves isoMv_d43_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_34
theorem low_d43_34 : Lower dom_d43_34 roots_d43_34 goalT 4 :=
  lower_iso isoMv_d43_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_34

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590474100736 * 18446744073709551616 + 19140590474100736), 22, 54)] (by decide +kernel) (by decide +kernel) low_d43_34

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 68, 70)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d43_32 : Nat := (4785147618525184 * 18446744073709551616 + 4785147618525184)
set_option maxRecDepth 100000 in
def roots_d43_32 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_32 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d43_32 : Lower dom_d39_32 roots_d39_32 (applyMoves isoMv_d43_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_32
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

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d17_0 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d17_0 : Lower dom_d9_0 roots_d9_0 (applyMoves isoMv_d17_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d9_0
theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 7 :=
  lower_iso isoMv_d17_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d17_0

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
    [((1152939097061330944 * 18446744073709551616 + 1152939097061330944), 36, 44)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 68, 70)] (by decide +kernel) (by decide +kernel) low_d7_4

def dom_d23_4 : Nat := (17660905525264 * 18446744073709551616 + 17660905525264)
set_option maxRecDepth 100000 in
def roots_d23_4 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_4 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d23_4 : Lower dom_d39_32 roots_d39_32 (applyMoves isoMv_d23_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d39_32
theorem low_d23_4 : Lower dom_d23_4 roots_d23_4 goalT 4 :=
  lower_iso isoMv_d23_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_4

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 68, 70)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d67_0 : Nat := 1229782938247303441
set_option maxRecDepth 100000 in
def roots_d67_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_0 : Lower dom_d67_0 roots_d67_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1229782937960972288, 12, 44)] (by decide +kernel) (by decide +kernel) low_d99_32

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 72), (64, 80), (66, 70), (66, 74), (66, 82), (68, 70), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 36, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 64, 64, 66, 66, 66, 68, 68, 68, 68, 96, 96, 96, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [70, 72, 74, 44, 76, 46, 78, 80, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 44, 52, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 52, 56, 112, 54, 58, 114, 72, 80, 70, 74, 82, 70, 76, 84, 100, 100, 104, 112, 102, 106, 114]
def Sd1_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 27
  | 7 => 35
  | 8 => 10
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148914669761658880 * 18446744073709551616 + 6148820867675914240), (6148914691236517205 * 18446744073709551616 + 6147507293446471680), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148909170771886080 * 18446744073709551616 + 6148909170771886080), (6148914669756110080 * 18446744073709551616 + 6124988953138320640), (6148914691236517205 * 18446744073709551616 + 0), (6147507293446471680 * 18446744073709551616 + 0), (6148914668330024960 * 18446744073709551616 + 6148914324732641280), (5787213827046133840 * 18446744073709551616 + 5787213483448750080), (6148914326164296960 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914689804861440 * 18446744073709551616 + 6148914324732641280), (6148914691236517205 * 18446744073709551616 + 365072220245), (5520464631125 * 18446744073709551616 + 5520464631125), (6148909170771886080 * 18446744073709551616 + 0), 365072220245, (1407397790045525 * 18446744073709551616 + 1407397790045525), 6148914691236517205, (93823560602965 * 18446744073709551616 + 93823560602965), (361700864190383365 * 18446744073709551616 + 361700864190383365), (1407396358717445 * 18446744073709551616 + 23925738098196565), (6148914326164296960 * 18446744073709551616 + 6148914326164296960), (6148914691236517205 * 18446744073709551616 + 6148914326164296960), (6148914691236517205 * 18446744073709551616 + 6148820867675914240), (6148914691236517205 * 18446744073709551616 + 6148909170771886080), (6124988953138320640 * 18446744073709551616 + 6124989318210540885), 6148914326164296960, (23925738098196565 * 18446744073709551616 + 23925738098196565), (6147507294877799760 * 18446744073709551616 + 6124988953138320640), (6148914691236517205 * 18446744073709551616 + 6124988953138320640), 6147507294877799760, (6148914669761680720 * 18446744073709551616 + 6148914326164296960), (5787213827046133840 * 18446744073709551616 + 0), 5787213827046133840, (6148909172203540560 * 18446744073709551616 + 6148909172203540560), (6148914691236517205 * 18446744073709551616 + 5787213827046133840), (365072220245 * 18446744073709551616 + 365072220245), 93823560602965, (5787213827046133840 * 18446744073709551616 + 5787125522518507520), (5787213483448750080 * 18446744073709551616 + 5787213483448750080)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7, 8], [0, 1, 2, 9, 5, 4], [0, 1, 2, 5, 10, 8], [0, 11, 2, 5, 12, 13], [0, 11, 2, 5, 14, 8]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 5, 13, 8, 15], [16, 0, 1, 2, 5, 6, 8], [0, 1, 2, 5, 17, 6, 8], [18, 0, 1, 2, 5, 13, 8], [19, 0, 1, 2, 5, 8], [20, 21, 22, 0, 2, 13], [23, 0, 1, 2, 5, 13, 8], [0, 1, 2, 5, 24, 14, 8], [0, 11, 2, 5, 24, 13, 8], [20, 0, 1, 2, 5, 6, 8], [0, 1, 2, 5, 14, 8, 25], [0, 11, 2, 5, 13, 8, 25], [0, 1, 2, 5, 14, 8], [0, 1, 2, 12, 24, 13, 26], [0, 1, 2, 5, 6, 8, 27], [0, 1, 2, 28, 5, 13, 8], [29, 0, 1, 2, 5, 13, 8], [20, 21, 30, 0, 1, 13], [0, 1, 31, 5, 24, 13, 8], [0, 1, 24, 13, 8, 32, 26], [33, 0, 1, 2, 5, 13, 8], [0, 1, 2, 5, 14, 8, 26], [20, 0, 1, 2, 5, 6], [0, 11, 2, 5, 13, 8, 26], [21, 30, 22, 0, 13, 8], [0, 1, 2, 5, 12, 13, 25], [0, 1, 2, 5, 34, 13, 8]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[20, 22, 0, 1, 2, 5, 13, 8], [0, 35, 1, 2, 5, 24, 13, 8], [20, 0, 1, 2, 5, 24, 13, 8], [20, 0, 1, 2, 5, 24, 13], [21, 30, 0, 1, 13, 8], [30, 0, 1, 5, 13, 8, 26], [20, 22, 0, 1, 2, 5, 13], [36, 20, 0, 1, 2, 5, 13], [20, 21, 0, 1, 2, 13, 8], [20, 22, 0, 2, 5, 13, 8], [20, 0, 1, 2, 5, 13, 26], [20, 22, 0, 2, 5, 13], [0, 1, 2, 31, 5, 13, 8], [20, 0, 1, 2, 5, 37, 13, 8], [22, 0, 2, 5, 24, 13, 8], [0, 1, 2, 5, 13, 8, 25], [21, 0, 35, 1, 2, 13, 8], [20, 21, 0, 1, 2, 13], [0, 1, 2, 5, 13, 8, 32, 26], [20, 0, 1, 2, 5, 13, 38], [39, 0, 1, 2, 5, 13, 8], [40, 0, 1, 2, 5, 13, 8], [21, 22, 0, 2, 13, 8], [22, 0, 2, 5, 13, 8, 26], [20, 0, 1, 2, 5, 37, 13], [0, 41, 1, 2, 5, 13, 8, 26], [0, 1, 2, 5, 24, 13, 8, 25], [0, 35, 2, 5, 13, 38], [39, 0, 1, 2, 5, 24, 13, 8], [0, 1, 2, 5, 13, 8, 26, 25], [0, 1, 2, 5, 6, 8], [40, 0, 1, 2, 5, 13, 8, 26], [0, 1, 2, 24, 13, 8, 26], [0, 42, 1, 2, 5, 24, 13, 8], [0, 1, 2, 5, 12, 24, 13, 8]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 5, 13, 8, 38], [0, 35, 1, 2, 5, 13, 8], [0, 1, 2, 5, 24, 13, 8], [22, 0, 2, 5, 13, 8], [21, 0, 1, 2, 13, 8], [0, 1, 2, 5, 37, 13, 8], [22, 0, 1, 2, 5, 13, 8], [20, 0, 1, 2, 5, 13, 8], [20, 0, 1, 2, 5, 13], [0, 1, 2, 5, 13, 8, 26]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 5, 13, 8]]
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
  | 4 => 2
  | 5 => 8
  | 6 => 41
  | 7 => 53
  | 8 => 16
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 4, 4, 5, 5]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 1, 3, 3, 3, 5, 5, 5, 6, 7, 10, 11, 11, 11, 11, 13, 13, 14, 14, 14, 14, 15, 15, 16, 17, 17, 17, 19, 19, 19, 20, 21, 21, 21, 24, 25]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 4, 4, 4, 4, 4, 4, 5, 6, 6, 9, 12, 12, 13, 13, 14, 15, 15, 15, 16, 17, 18, 19, 22, 22, 23, 25, 25, 25, 25, 26, 26, 26, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 30, 31, 31, 31, 32, 33, 35]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 4, 4, 5, 6, 6, 6, 6, 7, 8, 9, 9, 9, 10]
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
  | 0 => [(1135231406850, 0), (1360040450, 0), (528643, 0), (0, 0), (889721344, 0), (1, 0), (1393594882, 0), (889721345, 0), (1650429809408, 0), (5, 0), (9, 0), (4, 0), (1701969416961, 0), (2, 0), (1702188045056, 0), (1112572418, 0), (1701969416960, 0), (3, 0), (803076, 0), (1207775269633, 0), (1139324261121, 0), (6, 0), (1650648437504, 0), (1650429809409, 0), (1701969171201, 0), (357564929, 0), (524549, 0), (889737730, 0), (340525571, 0), (803074, 0), (92819969, 0), (540933, 0), (8430083, 0), (1162367488, 0), (41217, 0), (73986, 0), (76042755, 0), (8, 0), (1052928, 0), (1065220, 0), (889737732, 0), (1065218, 0), (877154819, 0), (1078985216, 0), (810287619, 0), (25240065, 0), (1095778820, 0), (8430080, 0), (7, 0), (1111790080, 0), (8430081, 0), (8462849, 0), (41218, 0), (8449, 0), (83960320, 0), (92819968, 0), (1085698, 0), (24834, 0), (73985, 0), (357564928, 0), (1095258624, 0), (1162121729, 0), (540930, 0), (93360640, 0)]
  | 1 => [(25207299, 0), (545024, 0), (93360641, 0), (8448, 0), (626000385, 0), (528640, 0), (42017281, 0), (73984, 0), (25207296, 0), (1342722561, 0), (92574209, 0), (93344257, 0), (1085696, 0), (8446467, 0), (1095778818, 0), (545027, 0), (1078985217, 0), (528641, 0), (41216, 0), (25207297, 0), (76321283, 0), (843354627, 0), (1048832, 0), (545030, 0), (42000899, 0), (545025, 0), (8462848, 0), (1343246848, 0), (42017280, 0), (8413697, 0), (1085697, 0), (1095258625, 0), (1085700, 0), (1380995584, 0), (1162367489, 0), (93344256, 0), (73988, 0), (1069312, 0), (1111790081, 0), (1081602, 0), (1048833, 0), (1158173185, 0), (57603, 0), (1052929, 0), (299264, 0), (41219, 0), (786691, 0), (823555, 0), (8451, 0), (41220, 0), (1069314, 0), (24836, 0), (299267, 0), (790787, 0), (1069316, 0), (299265, 0), (545026, 0), (266496, 0), (24832, 0), (807171, 0), (24835, 0), (24833, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 25
  | 6 => 139
  | 7 => 234
  | 8 => 14
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [42914761932800]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [7211295834135, 9852608839691, 8937863381001, 9229758169091, 9708400607237, 5249951858707, 7886642937880, 1581898858503, 1902649999370, 8045487128601, 10974836752390, 1455491186692, 8554528636944, 1796041867273, 10740644118533, 2749100785677, 7152738172950, 3973676728330, 5896125874177, 715073585154, 3196695805967, 230285246465, 1113175949316, 1436793438213, 2647111303175, 3701947826192, 2890757373964, 2640839376908, 4474524925956, 5361254137861, 10534507773963, 2578043109381, 6820183343107, 7447707320341, 9273935790106, 5794737553424, 3977111666706, 7168745865222, 9590519758875, 2832199712782, 1575587414022, 1942555656203, 4036376068097, 5505805385748, 1616067952648, 918165389315, 3960884756497, 4770179776514, 5604489560085]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [268540510243, 1926514409490, 472124031019, 780573343791, 872220459091, 960580616213, 1232516808796, 132768268291, 400871522308, 1036715556881, 342810165265, 1856596803635, 102779846665, 674743124042, 988226387979, 392929673263, 993313816662, 664482021435, 1170396479491, 1819136163849, 1887865339953, 833361870869, 1193789751352, 1489614012426, 953957154859, 1050771783724, 1750352855143, 304161095701, 954559430669, 1198502510636, 60500410401, 269354598411, 528241459265, 785992384577, 315073101833, 613788614658, 1708298141705, 1840884416533, 758482534476, 196351885351, 1338998784048, 1239009591331, 1754286522444, 408560140325, 177360797733, 259621715977, 323029106697, 444152873024, 473051103237, 597623177225, 1637904875555, 532042350595, 1485202980944, 200769994793, 887592452180, 286997872651, 499564478523, 188578332710, 673127464962, 1397019246681, 1799506362467, 783769993227, 1480354824282, 1491597459546]
  | 1 => [1872649977909, 298501144631, 513749090315, 1696476626948, 1707719262212, 1028648271901, 753622974529, 409264062481, 552211513413, 946167414794, 1103953789018, 1604582703114, 825925763090, 1320075591684, 1608996945991, 603707801641, 147123273764, 1775033057372, 1786275692636, 1791251185729, 479933300784, 1563201634402, 2003647987767, 1398632022108, 16286220298, 146154389539, 1425799315465, 1895043497995, 465547231269, 787125108814, 984021270549, 1028387635231, 1164204572763, 1331903463519, 715022139417, 1120203636779, 1195025039426, 1846951411760, 589235093560, 1156247781417, 1982704189486, 577705017348, 1739388485703, 545729019957, 1730738978857, 821066203154, 1134533214215, 1622573842532, 1942838050819, 32244629535, 220351234093, 158893146133, 483466149938, 248266555440, 262711148548, 347772944411, 403867500588, 1372961898524, 1801202368542, 1978401816678, 615568703560, 2022170624067, 1278885232683, 911744630797]
  | 2 => [992172900408, 1239648698461, 1709099188257, 1780482077, 223652151317, 1556554252346, 1940275527723, 1865104228418, 556865683489, 233550577712, 217892061228, 1552669671521, 338780160059, 587285331972, 1164897812484, 510204706874, 818783060031, 1454581088269, 55398563872, 262575685635, 1663826657317, 241292869653, 297956147254, 1740523503717, 442382024767, 1131066818562, 1947099922487, 269378519092, 1794089811989, 1842222268459, 535197057091, 673978515529, 943806283828, 1034529275921, 160630636555, 547770531908, 1379944759339, 862453497866, 1194490265651, 12636586014, 422830932028, 1024739442775, 1832694448139, 2020590420005, 1551431368762, 577382187051, 829875290194, 1061880004697, 1562840596508, 1761407008811, 1832494628919, 273058431029, 611436462113, 1489168498758, 486390300728, 683579015243, 1326660255800, 433005461548, 577464827975, 505081823290, 994936487946, 1158084952136, 1169327587400, 259977314355]
  | 3 => [739689365515, 788655833092, 799898468356, 924510388309, 1354938712091, 1460226818144, 781683916872, 2023912833034, 412254797828, 823096442960, 1596762292291, 309187641401, 766422679629, 1308438364254, 1439863078915, 554655547462, 623451897893, 1407385206809, 1986894168169, 222014799918, 239266496561, 725078638635, 47718727687, 828099133521, 1564660990004, 1633689600082, 1891440525394, 252154937394, 1061100912728, 1799635664994, 620624937001, 226814394415, 1249947287555, 212382842923, 1667452502020, 1999700099129, 767423086670, 778620502043, 659254542371, 1540899405895, 1547979063352, 226712420356, 1086339547214, 1987378937915, 170929094660, 395028856876, 798528634959, 367371616267, 620757020, 1227764596773, 52915601433, 748437372937, 824196005897, 532918501442, 644227924011, 165137612803, 1590230122595, 437437136958, 436742324285, 545219936274, 1220110319675, 1741967720550, 1978241056777, 1079548444685]
  | 4 => [1536463011861, 1170531876871, 963179053107, 1314889990179, 199227473960, 1631836110869, 245894283285, 1541472714756, 142328332322, 201696673834, 883395723291, 310286483514, 1368025137196, 790851878988, 760738152519, 1422939324505, 307624149048, 537403260957, 1556115095623, 1967280291944]
  | _ => []
def Sd1_0_cpT_L7 : Nat → List Nat
  | 0 => [677569101893, 585372532846, 617185869891, 716002754646, 159493783617, 1151414501447, 199672791154, 780376801386, 883026165841, 329157116014, 503326048332, 457591488529, 551263404144, 939591401558, 473607503981, 908750880806, 717318062133, 639662161954, 738380021762, 966260424821, 138564141067, 206962098179, 536137760781, 548979933255, 684247416901, 336256368678, 404142555193, 940557860874, 1025654128760, 40654209091, 326486655028, 990838915139, 1132111331393, 857920831541, 186193674346, 367117729840, 423228604437, 617313271887, 896880934933, 946269716566, 1072190455920, 289461829643, 396462850127, 475025440890, 138461315148, 549586468986, 1034387390475, 1117422092299, 916064174151, 918509781005, 1041038901259, 529864982599, 950512124010, 464516284487, 924359000135, 1022723555439, 1191802175599, 1070448312426, 1120870793227, 1188778213470, 671833849867, 797946478706, 869885673539, 792229773394]
  | 1 => [875602706488, 1154714370165, 379196276830, 440785633400, 670391205891, 838577881099, 1104096591943, 915612434434, 507760672837, 294514655303, 1110620635189, 679690436613, 95165612099, 328962605162, 769782972502, 448898793578, 777237168166, 792742264834, 3135373381, 12243566601, 135574650945, 262439108725, 962428272661, 523264393237, 1000825815078, 318046666773, 464175300617, 1054764564590, 101843927107, 973464141837, 1019836891215, 114585174126, 443250638905, 1185891549273, 206474772517, 316959686774, 872716042253, 1007504130086, 376309612663, 346564853781, 124276768835, 1045445673049, 1074461474883, 46620868690, 834974777354, 1060014850158, 483703717936, 687615836272, 347865415747, 270209515602, 891598995508, 901063245893, 1045851275335, 935511195650, 449515356229, 1007269445641, 1055447384066, 1147870642179, 775964196885, 1137472176176, 1163085545558, 1140790198389, 462396260369, 1197533495406]
  | 2 => [354543730755, 711537655894, 276887830610, 695950442553, 595736920140, 618294542388, 430678016035, 432537141261, 208891281519, 213425258506, 283838709872, 664962728053, 536808718392, 819325567052, 1139756105799, 210338775152, 831017386091, 610748334101, 1077323300974, 1197265649770, 176991043593, 1024782631006, 517841879154, 567261593671, 21435449451, 940315639920, 310628843589, 1012911964173, 480817053744, 826003882060, 146679070733, 653157072917, 1167410593848, 343765090373, 28946530375, 977197727781, 1038637400112, 178056986691, 303035514962, 518206586951, 983584997414, 1028951703587, 1128241692739, 100401086546, 575716130922, 127362138121, 261976555525, 536538513520, 592850255937, 318659756099, 35624845383, 463038578800, 934433652847, 206004617332, 262530400297, 353107705968, 385382678637, 677466538019, 819973849097, 183892967510, 816438902849, 473043894384, 473964609654, 241402511470]
  | 3 => [5721948266, 942447263753, 769080623107, 1201203904579, 1057368899695, 399378874381, 649517137996, 1008242393159, 407402184739, 688661135373, 823117217857, 493444333674, 1164523929613, 724766425126, 1012013006883, 1166949482572, 131130130435, 934498730095, 415677087864, 1039617097807, 55917019171, 870585532419, 73088565289, 436936900694, 487206617170, 1124755177541, 181487206513, 1087839535190, 1148596584519, 547964911716, 571359559747, 677699387433, 1182264721410, 140429361219, 552260665413, 605807509616, 119811670083, 528151609453, 1069996376131, 42155769938, 237976092710, 506905952314, 676647337989, 725743698032, 1171965608048, 386692874311, 648087797869, 688563880051, 1024686489609, 814282965078, 461564739622, 610281521223, 995400286219, 250651345002, 13945602117, 930213068813, 52379254870, 646630473793, 963836575754, 1013950775416, 1042819711052, 237570359305, 275967901782, 468243054630]
  | 4 => [1077267660911, 11705712711, 591271821388, 616959836231, 809649766514, 5881462794, 931612065871, 1197203849327, 506184597569, 20623917125, 170688249867, 460040437771, 895967953002, 93159424010, 327215415349, 1062022611002, 1003255431178, 282646216790, 748847104035, 941263683699, 119260774409, 252440674362, 608609566723, 1054014963829, 993241464901, 1074779324522, 710842253315, 228247863305, 478443405314, 1178432569365, 150591963147, 542351687747, 1074948407365, 452385308748, 599861231728, 952210161760, 490270162953, 740465705070, 274418434154, 1129299902564, 291756310566, 1039933046892, 440473092154, 457367158885, 485521555532, 532963983371, 628267220994, 1074380996687, 588385157185, 1088240943162, 127297585187, 1106153766994, 1194317185103, 579915218997, 337446502413, 348857499669, 576737902709, 823442341953, 794986283047, 890289520750, 699708014603, 63627133004, 106159472744, 831986335850]
  | 5 => [1088847478909, 121136676975, 376905793622, 431547285561, 85973401657, 946992316427, 961730314250, 1036158107705, 8317501492, 975369273346, 469138997369, 508451487746, 795051491395, 593040703559, 580343103564, 587216453642, 852561035376, 774905135213, 918589603960, 926609440789, 222556979267, 488149418005, 975665561611, 1172741685315, 114293407765, 144901079122, 258273312789, 601696305162, 670818762769, 772793106470, 792026873904, 880967024642, 258727084118, 314449330213, 765261119567, 22634496009, 410837975107, 1047021682769, 685058883622, 557433552952, 833775665210, 719506833525, 733846175864, 1142989324398, 233510993958, 634426622019, 98094546947, 237439746129, 468981317703, 562748653679, 839443021941, 542396383301, 684247089209, 696821350411, 60740468844, 82135679082, 995868475433, 1045247557741, 185505349670, 692569964615, 694017130572, 1199692120075, 118250012751, 499462045800]
  | 6 => [1156996857873, 89247383573, 519721910285, 641104937027, 199041745002, 471515594869, 925599989831, 1199589294149, 351269683210, 636313665553, 699248279623, 155702067276, 510973116425, 918781493261, 1040654991395, 290369110125, 137386262593, 359222804490, 663537778755, 1155707240504, 585881878610, 589972242441, 88118132757, 148739719280, 416605601859, 1098924425328, 71020445767, 71083819117, 887126425667, 906485039107, 554546888717, 809470525522, 162380382284, 536087035915, 918542483580, 351480840209, 938283106314, 568064016401, 912685269013, 203260297331, 298563534960, 341947187221, 474225246229, 691130466369, 1153445003379, 77698760775, 116636319754, 893804740675, 46560903170, 419105472547, 464618192949, 816148840530, 27586920457, 977771626505, 1100560334934, 1134997930060, 1150830051410, 758868934694, 151442686009, 603969486857, 370004328496, 620199870575, 292348428299, 522761535559]
  | 7 => [1175108976649, 819490586736, 1170529386567, 84791853097, 152815403073, 1050316308551, 486380929147, 842672046089, 453980389445, 454644006915, 663470669930, 669305405507, 807743127658, 1152820576269, 1023772786736, 171581177859, 674720448523, 67134750722]
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [12758231875587, 4643766665219, 1639581155331, 10881644953617, 16495356411907, 13299985743885, 7593616408579, 17384375517201, 3104655671309, 9407030427665, 5065022570507, 13657129943045, 14956389466115, 8422625050637, 13104373104653, 16207188656131, 3670237904899, 3744868532227, 4153749995537, 16606979686403, 5387552620547, 13797958942737, 7481993068547, 11217538318339, 11793311203345, 15917620396049, 125546135557]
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
  | 0 => [0, 2, 5, 7, 8, 11, 12, 13, 15, 17, 19, 21, 26, 27, 27, 31, 31, 35, 35, 36, 39, 40, 44, 44, 45, 49]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 7, 10, 12, 15, 17, 17, 21, 24, 27, 29, 30, 34, 38, 39, 40, 41, 43, 44, 51, 53, 55, 55, 57, 58, 60, 61, 65, 69, 70, 71, 76, 79, 80, 81, 84, 85, 85, 87, 88, 92, 96, 98, 99, 102, 105, 107, 109, 113, 113, 115, 115, 117, 119, 124, 126, 127, 131, 132, 132, 135, 135]
  | 1 => [136, 137, 138, 138, 140, 143, 145, 146, 149, 152, 153, 155, 158, 162, 164, 165, 167, 170, 172, 173, 173, 176, 179, 180, 182, 185, 187, 191, 192, 196, 198, 199, 200, 203, 207, 207, 209, 211, 212, 214, 216, 219, 222, 223, 225, 228, 230, 232, 233, 235, 236, 238, 239, 240, 241, 242, 245, 247, 247, 247, 247, 249, 250, 250]
  | 2 => [250, 255, 257, 258, 260, 262, 264, 267, 269, 270, 272, 276]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 9, 11, 14, 16, 17, 20, 25, 29, 33, 34, 35, 41, 44, 48, 51, 51, 53, 57, 58, 60, 63, 64, 66, 66, 67, 69, 71, 71, 72, 73, 73, 75, 76, 78, 79, 82, 83, 83, 87, 89, 92, 92, 95, 97, 98, 98, 99, 101, 102, 103, 104, 107, 110, 111, 112, 113, 117, 117, 118, 119]
  | 1 => [122, 125, 126, 128, 130, 132, 134, 136, 136, 140, 143, 145, 148, 150, 152, 152, 154, 156, 157, 158, 161, 161, 161, 162, 165, 165, 165, 171, 172, 173, 174, 177, 178, 181, 187, 189, 191, 192, 193, 194, 196, 197, 200, 200, 203, 205, 208, 208, 210, 211, 212, 214, 218, 221, 225, 226, 228, 231, 237, 240, 241, 242, 243, 245]
  | 2 => [245, 246, 248, 250, 251, 253, 254, 257, 261, 264, 265, 267, 269, 271, 272, 273, 274, 276, 277, 280, 282, 282, 283, 286, 288, 289, 291, 292, 294, 296, 298, 299, 304, 306, 309, 310, 314, 316, 317, 319, 321, 324, 324, 328, 330, 331, 333, 334, 337, 340, 344, 346, 346, 349, 352, 355, 358, 359, 361, 364, 366, 371, 371, 374]
  | 3 => [378, 382, 385, 385, 387, 388, 388, 389, 392, 393, 395, 399, 400, 401, 404, 405, 406, 410, 414, 416, 418, 419, 419, 421, 422, 423, 429, 432, 436, 441, 442, 444, 446, 448, 449, 451, 454, 455, 456, 462, 463, 465, 466]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 6, 8, 10, 13, 15, 16, 20, 22, 23, 26, 27]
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
  | 2 => checkCutEntry dom_d9_0 roots_d9_0 7 s ws hint
  | 3 => checkCutEntry dom_d35_32 roots_d35_32 7 s ws hint
  | 4 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 5 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 6 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 7 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 8 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 9 => checkCutEntry dom_d67_0 roots_d67_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := [(6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867675914240 * 18446744073709551616 + 6148820867675914240)]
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
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 4) 1 0 = true)
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 1 4 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else span_ok Sd1_0_z5_1 i (by omega) (by omega))
theorem Sd1_0_z6_0 : span (Sd1_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_0_z6_1 : span (Sd1_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_0_z6_2 : span (Sd1_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_0_z6_3 : span (Sd1_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_0_z6_4 : span (Sd1_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_0_z6_5 : span (Sd1_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_0_z6_6 : span (Sd1_0_Z 6) 3 24 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 27 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else span_ok Sd1_0_z6_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd1_0_z6_5 i (by omega) (by omega) else span_ok Sd1_0_z6_6 i (by omega) (by omega))))
theorem Sd1_0_z7_0 : span (Sd1_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_0_z7_1 : span (Sd1_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_0_z7_2 : span (Sd1_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_0_z7_3 : span (Sd1_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_0_z7_4 : span (Sd1_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_0_z7_5 : span (Sd1_0_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_0_z7_6 : span (Sd1_0_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_0_z7_7 : span (Sd1_0_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_0_z7_8 : span (Sd1_0_Z 7) 3 32 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 35 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else span_ok Sd1_0_z7_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd1_0_z7_2 i (by omega) (by omega) else span_ok Sd1_0_z7_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd1_0_z7_4 i (by omega) (by omega) else span_ok Sd1_0_z7_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd1_0_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else span_ok Sd1_0_z7_8 i (by omega) (by omega)))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 2 8 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 10 → Sd1_0_Z 8 i = true := fun i _ hi =>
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 68, 69)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112993__k11_aux

theorem PEqualNP.Outside.V_meta_112993__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025177556237526776152064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025177556237526776152064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112993__k11_aux.upper, PEqualNP.Outside.V_meta_112993__k11_aux.lower⟩
