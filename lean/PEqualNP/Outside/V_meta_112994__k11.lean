import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112994__k11_aux

def tabT : ℕ := 0xfffffff0ffffffe0 * 2 ^ 64 + 0xfffffcf088888800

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

def dom_d44_4 : Nat := (15728880 * 18446744073709551616 + 15728880)
set_option maxRecDepth 100000 in
def roots_d44_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd44_4_pairsG : List (Nat × Nat) := [(5, 69), (6, 70), (7, 23), (7, 71), (20, 84), (21, 23), (21, 85), (22, 23), (22, 86), (68, 69), (68, 70), (68, 84)]
set_option maxRecDepth 100000 in
def Sd44_4_r1sG : List Nat := [5, 6, 7, 7, 20, 21, 21, 22, 22, 68, 68, 68]
set_option maxRecDepth 100000 in
def Sd44_4_r2sG : List Nat := [69, 70, 23, 71, 84, 23, 85, 23, 86, 69, 70, 84]
def Sd44_4_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd44_4_pool6G : List Nat := []
def Sd44_4_xsM : List Nat := roots_d44_4.map (· &&& dom_d44_4)
def Sd44_4_goalM : Nat := goalT &&& dom_d44_4
def Sd44_4_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd44_4_dictT : Nat → List Nat
  | 0 => [(10485920 * 18446744073709551616 + 10485920), (12583104 * 18446744073709551616 + 12583104), (15728640 * 18446744073709551616 + 12582912), (15728880 * 18446744073709551616 + 0), (15728800 * 18446744073709551616 + 15728640), (12582912 * 18446744073709551616 + 12582912), (15728832 * 18446744073709551616 + 15728832), (15728640 * 18446744073709551616 + 0), (15728880 * 18446744073709551616 + 15728640), (15728640 * 18446744073709551616 + 15728640), (240 * 18446744073709551616 + 240), 15728880, (15728880 * 18446744073709551616 + 10485920)]
  | _ => []
def Sd44_4_wireAt (i : Nat) : Nat := (Sd44_4_dictT (i / 64)).getD (i % 64) 0
def Sd44_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 3], [0, 5, 6, 3], [0, 1, 7, 8], [0, 1, 9, 3]]
  | _ => []
def Sd44_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 5, 1, 9, 3], [10, 0, 1, 9, 3], [11, 0, 1, 9, 3], [0, 1, 9, 3], [0, 1, 7, 9, 3], [10, 0, 1, 3], [11, 0, 1, 9], [0, 1, 9, 6, 3], [0, 1, 9, 3, 12]]
  | _ => []
def Sd44_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 3]]
  | _ => []
def Sd44_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd44_4_stT_L3
  | 4 => Sd44_4_stT_L4
  | 5 => Sd44_4_stT_L5
  | _ => fun _ => []
def Sd44_4_SS (s j : Nat) : List Nat := ((Sd44_4_stT s (j / 64)).getD (j % 64) []).map Sd44_4_wireAt
def Sd44_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd44_4_SS s j).map (fun w => (w, projBit Sd44_4_r1sG w, projBit Sd44_4_r2sG w))
theorem Sd44_4_SD_eq (s j : Nat) :
    Sd44_4_SD s j = (Sd44_4_SS s j).map (fun w => (w, projBit Sd44_4_r1sG w, projBit Sd44_4_r2sG w)) := rfl
def Sd44_4_htAt (s i : Nat) : Nat := hk 0 (Sd44_4_SS s i)
def Sd44_4_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd44_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 3, 3, 4]
  | _ => []
def Sd44_4_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 5, 6, 7, 7, 7, 7, 8, 9, 9, 9]
  | _ => []
def Sd44_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd44_4_btT : Nat → Nat → List Nat
  | 3 => Sd44_4_btT_L3
  | 4 => Sd44_4_btT_L4
  | 5 => Sd44_4_btT_L5
  | _ => fun _ => []
def Sd44_4_btAt (s b : Nat) : Nat := (Sd44_4_btT s (b / 64)).getD (b % 64) 0
def Sd44_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd44_4_htAt s) (Sd44_4_NN s) h1 4 (Sd44_4_btAt s (h1 % Sd44_4_BM s))
def Sd44_4_idx (s : Nat) (zs : List Nat) : Nat := Sd44_4_idxH s (hk 0 zs)
def Sd44_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd44_4_CM : Nat → Nat
  | _ => 1
def Sd44_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd44_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd44_4_cbAt (s b : Nat) : Nat := (Sd44_4_cbT s (b / 64)).getD (b % 64) 0
def Sd44_4_cpAt (s i : Nat) : Nat := (Sd44_4_cpT s (i / 64)).getD (i % 64) 0
def Sd44_4_cvAt (k : Nat) : Nat :=
  let e := (Sd44_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd44_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd44_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd44_4_cpAt s) (fun k => Sd44_4_checkCutByIdx s ws (Sd44_4_cvAt k)) (h1 / Sd44_4_CM s) 12
    (Sd44_4_cbAt s (h1 % Sd44_4_CM s)) (Sd44_4_cbAt s (h1 % Sd44_4_CM s + 1))
def Sd44_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd44_4_cutHitH s (hk 0 ws) ws
theorem Sd44_4_cutHitH_sound {u ys} (h : Sd44_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d44_4 Sd44_4_goalM u ys := by
  unfold Sd44_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd44_4_checkCutByIdx u ys (Sd44_4_cvAt k) = true := hk1
  unfold Sd44_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd44_4_cutHit_sound {u ys} (h : Sd44_4_cutHit u ys = true) : ¬ RunD dom_d44_4 Sd44_4_goalM u ys := Sd44_4_cutHitH_sound h
def Sd44_4_symsG : List (List (Nat × Nat)) := []
theorem Sd44_4_symsG_ok : Sd44_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d44_4 == dom_d44_4) && (applyMoves ms Sd44_4_goalM == Sd44_4_goalM)) = true := by decide +kernel
def Sd44_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (1, 2, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (0, 1, (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
set_option maxRecDepth 100000 in
def Sd44_4_xsG : List Nat := [(10485920 * 18446744073709551616 + 10485920), (12583104 * 18446744073709551616 + 12583104), (15728640 * 18446744073709551616 + 15728640)]
def Sd44_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd44_4_symsG cz (hk 0 cz)
def Sd44_4_oriC (zs : List Nat) : List Nat := capply dom_d44_4 Sd44_4_goalM (csel (ckeys Sd44_4_xsG Sd44_4_goalM zs) Sd44_4_netG) zs
def Sd44_4_ori (zs : List Nat) : List Nat := Sd44_4_oriP (Sd44_4_oriC zs)
theorem Sd44_4_ori_ok {u ys} (h : RunD dom_d44_4 Sd44_4_goalM u ys) : RunD dom_d44_4 Sd44_4_goalM u (Sd44_4_ori ys) :=
  pickMin_runD 0 (Sd44_4_oriC ys) (capply_runD (csel (ckeys Sd44_4_xsG Sd44_4_goalM ys) Sd44_4_netG) ys h) Sd44_4_symsG (Sd44_4_oriC ys) (hk 0 (Sd44_4_oriC ys)) Sd44_4_symsG_ok (capply_runD (csel (ckeys Sd44_4_xsG Sd44_4_goalM ys) Sd44_4_netG) ys h)
def Sd44_4_Z (s : Nat) := bar dom_d44_4 Sd44_4_goalM Sd44_4_pairsG Sd44_4_r1sG Sd44_4_r2sG Sd44_4_mpG Sd44_4_SD Sd44_4_SS Sd44_4_NN Sd44_4_htAt Sd44_4_idxH Sd44_4_ori 0 Sd44_4_pool6G Sd44_4_cutHitH s
theorem Sd44_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd44_4_Z 0 i = true := by omega
theorem Sd44_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd44_4_Z 1 i = true := by omega
theorem Sd44_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd44_4_Z 2 i = true := by omega
theorem Sd44_4_z3_0 : span (Sd44_4_Z 3) 4 0 = true := by decide +kernel
theorem Sd44_4_z3_1 : span (Sd44_4_Z 3) 1 4 = true := by decide +kernel
theorem Sd44_4_z3 : ∀ i, 0 ≤ i → i < 5 → Sd44_4_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd44_4_z3_0 i (by omega) (by omega) else span_ok Sd44_4_z3_1 i (by omega) (by omega))
theorem Sd44_4_z4_0 : span (Sd44_4_Z 4) 4 0 = true := by decide +kernel
theorem Sd44_4_z4_1 : span (Sd44_4_Z 4) 4 4 = true := by decide +kernel
theorem Sd44_4_z4_2 : span (Sd44_4_Z 4) 1 8 = true := by decide +kernel
theorem Sd44_4_z4 : ∀ i, 0 ≤ i → i < 9 → Sd44_4_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd44_4_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd44_4_z4_1 i (by omega) (by omega) else span_ok Sd44_4_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_4_z5 : ∀ i, 0 ≤ i → i < 1 → Sd44_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd44_4_Z 5) 1 0 = true)
theorem Sd44_4_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd44_4_NN s, Sd44_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd44_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_4_z5 i (Nat.zero_le i) hi
def Sd44_4_RootG (s : Nat) : Bool :=
  scr dom_d44_4 Sd44_4_goalM s Sd44_4_pool6G Sd44_4_xsM || Sd44_4_cutHit s (Sd44_4_ori Sd44_4_xsM) || found Sd44_4_SS Sd44_4_NN Sd44_4_idx s (Sd44_4_ori Sd44_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_4_rootChecked : span Sd44_4_RootG 3 3 = true := by decide +kernel
theorem Sd44_4_proper_failG : ∀ zs ∈ Sd44_4_xsM.sublists, zs ≠ Sd44_4_xsM → unorientedCov Sd44_4_pairsG zs = false := by decide +kernel
theorem Sd44_4_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d44_4 Sd44_4_goalM s Sd44_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd44_4_rootChecked s hmin (by omega)
  unfold Sd44_4_RootG at hr
  rw [scr_no Sd44_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd44_4_cutHit_sound hcut (Sd44_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd44_4_SD_eq (by decide +kernel) Sd44_4_ori_ok Sd44_4_cutHitH_sound Sd44_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd44_4_ori_ok h))
theorem Sd44_4_noCircuit : Lower dom_d44_4 roots_d44_4 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd44_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd44_4_proper_failG Sd44_4_noRunFull
theorem low_d44_4 : Lower dom_d44_4 roots_d44_4 goalT 6 := Sd44_4_noCircuit

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((67555025202708480 * 18446744073709551616 + 67555025202708480), 4, 36)] (by decide +kernel) (by decide +kernel) low_d44_4

def dom_d40_0 : Nat := (16711935 * 18446744073709551616 + 16711935)
set_option maxRecDepth 100000 in
def roots_d40_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_0 : Lower dom_d40_0 roots_d40_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((15728880 * 18446744073709551616 + 15728880), 65, 69)] (by decide +kernel) (by decide +kernel) low_d44_4

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_0_pairsG : List (Nat × Nat) := [(4, 36), (16, 48), (16, 80), (20, 52), (20, 84), (32, 36), (32, 48), (64, 80), (68, 84), (68, 100), (96, 100), (96, 112)]
set_option maxRecDepth 100000 in
def Sd11_0_r1sG : List Nat := [4, 16, 16, 20, 20, 32, 32, 64, 68, 68, 96, 96]
set_option maxRecDepth 100000 in
def Sd11_0_r2sG : List Nat := [36, 48, 80, 52, 84, 36, 48, 80, 84, 100, 100, 112]
def Sd11_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_0_pool6G : List Nat := []
def Sd11_0_xsM : List Nat := roots_d11_0.map (· &&& dom_d11_0)
def Sd11_0_goalM : Nat := goalT &&& dom_d11_0
def Sd11_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd11_0_dictT : Nat → List Nat
  | 0 => [(4503668347895824 * 18446744073709551616 + 4503668347895824), (4785074605195264 * 18446744073709551616 + 4785074605195264), (4785147618525184 * 18446744073709551616 + 4785147618525184), (4785147619639313 * 18446744073709551616 + 0)]
  | _ => []
def Sd11_0_wireAt (i : Nat) : Nat := (Sd11_0_dictT (i / 64)).getD (i % 64) 0
def Sd11_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_0_stT_L3
  | _ => fun _ => []
def Sd11_0_SS (s j : Nat) : List Nat := ((Sd11_0_stT s (j / 64)).getD (j % 64) []).map Sd11_0_wireAt
def Sd11_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_0_SS s j).map (fun w => (w, projBit Sd11_0_r1sG w, projBit Sd11_0_r2sG w))
theorem Sd11_0_SD_eq (s j : Nat) :
    Sd11_0_SD s j = (Sd11_0_SS s j).map (fun w => (w, projBit Sd11_0_r1sG w, projBit Sd11_0_r2sG w)) := rfl
def Sd11_0_htAt (s i : Nat) : Nat := hk 0 (Sd11_0_SS s i)
def Sd11_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd11_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_0_btT : Nat → Nat → List Nat
  | 3 => Sd11_0_btT_L3
  | _ => fun _ => []
def Sd11_0_btAt (s b : Nat) : Nat := (Sd11_0_btT s (b / 64)).getD (b % 64) 0
def Sd11_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_0_htAt s) (Sd11_0_NN s) h1 4 (Sd11_0_btAt s (h1 % Sd11_0_BM s))
def Sd11_0_idx (s : Nat) (zs : List Nat) : Nat := Sd11_0_idxH s (hk 0 zs)
def Sd11_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd11_0_CM : Nat → Nat
  | _ => 1
def Sd11_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_0_cbAt (s b : Nat) : Nat := (Sd11_0_cbT s (b / 64)).getD (b % 64) 0
def Sd11_0_cpAt (s i : Nat) : Nat := (Sd11_0_cpT s (i / 64)).getD (i % 64) 0
def Sd11_0_cvAt (k : Nat) : Nat :=
  let e := (Sd11_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd11_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_0_cpAt s) (fun k => Sd11_0_checkCutByIdx s ws (Sd11_0_cvAt k)) (h1 / Sd11_0_CM s) 12
    (Sd11_0_cbAt s (h1 % Sd11_0_CM s)) (Sd11_0_cbAt s (h1 % Sd11_0_CM s + 1))
def Sd11_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_0_cutHitH s (hk 0 ws) ws
theorem Sd11_0_cutHitH_sound {u ys} (h : Sd11_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_0 Sd11_0_goalM u ys := by
  unfold Sd11_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_0_checkCutByIdx u ys (Sd11_0_cvAt k) = true := hk1
  unfold Sd11_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd11_0_cutHit_sound {u ys} (h : Sd11_0_cutHit u ys = true) : ¬ RunD dom_d11_0 Sd11_0_goalM u ys := Sd11_0_cutHitH_sound h
def Sd11_0_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd11_0_symsG_ok : Sd11_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_0 == dom_d11_0) && (applyMoves ms Sd11_0_goalM == Sd11_0_goalM)) = true := by decide +kernel
def Sd11_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd11_0_xsG : List Nat := []
def Sd11_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_0_symsG cz (hk 0 cz)
def Sd11_0_oriC (zs : List Nat) : List Nat := capply dom_d11_0 Sd11_0_goalM (csel (ckeys Sd11_0_xsG Sd11_0_goalM zs) Sd11_0_netG) zs
def Sd11_0_ori (zs : List Nat) : List Nat := Sd11_0_oriP (Sd11_0_oriC zs)
theorem Sd11_0_ori_ok {u ys} (h : RunD dom_d11_0 Sd11_0_goalM u ys) : RunD dom_d11_0 Sd11_0_goalM u (Sd11_0_ori ys) :=
  pickMin_runD 0 (Sd11_0_oriC ys) (capply_runD (csel (ckeys Sd11_0_xsG Sd11_0_goalM ys) Sd11_0_netG) ys h) Sd11_0_symsG (Sd11_0_oriC ys) (hk 0 (Sd11_0_oriC ys)) Sd11_0_symsG_ok (capply_runD (csel (ckeys Sd11_0_xsG Sd11_0_goalM ys) Sd11_0_netG) ys h)
def Sd11_0_Z (s : Nat) := bar dom_d11_0 Sd11_0_goalM Sd11_0_pairsG Sd11_0_r1sG Sd11_0_r2sG Sd11_0_mpG Sd11_0_SD Sd11_0_SS Sd11_0_NN Sd11_0_htAt Sd11_0_idxH Sd11_0_ori 0 Sd11_0_pool6G Sd11_0_cutHitH s
theorem Sd11_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_0_Z 0 i = true := by omega
theorem Sd11_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_0_Z 1 i = true := by omega
theorem Sd11_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_0_Z 3) 1 0 = true)
theorem Sd11_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd11_0_NN s, Sd11_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_0_z3 i (Nat.zero_le i) hi
def Sd11_0_RootG (s : Nat) : Bool :=
  scr dom_d11_0 Sd11_0_goalM s Sd11_0_pool6G Sd11_0_xsM || Sd11_0_cutHit s (Sd11_0_ori Sd11_0_xsM) || found Sd11_0_SS Sd11_0_NN Sd11_0_idx s (Sd11_0_ori Sd11_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_0_rootChecked : span Sd11_0_RootG 1 3 = true := by decide +kernel
theorem Sd11_0_proper_failG : ∀ zs ∈ Sd11_0_xsM.sublists, zs ≠ Sd11_0_xsM → unorientedCov Sd11_0_pairsG zs = false := by decide +kernel
theorem Sd11_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d11_0 Sd11_0_goalM s Sd11_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_0_rootChecked s hmin (by omega)
  unfold Sd11_0_RootG at hr
  rw [scr_no Sd11_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_0_cutHit_sound hcut (Sd11_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_0_SD_eq (by decide +kernel) Sd11_0_ori_ok Sd11_0_cutHitH_sound Sd11_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_0_ori_ok h))
theorem Sd11_0_noCircuit : Lower dom_d11_0 roots_d11_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd11_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_0_proper_failG Sd11_0_noRunFull
theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 4 := Sd11_0_noCircuit

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590478557252 * 18446744073709551616 + 19140590478557252), 68, 70)] (by decide +kernel) (by decide +kernel) low_d11_0

def dom_d42_2 : Nat := (13369548 * 18446744073709551616 + 13369548)
set_option maxRecDepth 100000 in
def roots_d42_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd42_2_pairsG : List (Nat × Nat) := [(3, 19), (6, 70), (7, 23), (7, 71), (18, 19), (18, 82), (22, 23), (22, 86), (66, 70), (66, 82), (67, 71), (67, 83)]
set_option maxRecDepth 100000 in
def Sd42_2_r1sG : List Nat := [3, 6, 7, 7, 18, 18, 22, 22, 66, 66, 67, 67]
set_option maxRecDepth 100000 in
def Sd42_2_r2sG : List Nat := [19, 70, 23, 71, 19, 82, 23, 86, 70, 82, 71, 83]
def Sd42_2_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd42_2_pool6G : List Nat := []
def Sd42_2_xsM : List Nat := roots_d42_2.map (· &&& dom_d42_2)
def Sd42_2_goalM : Nat := goalT &&& dom_d42_2
def Sd42_2_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd42_2_dictT : Nat → List Nat
  | 0 => [(8913032 * 18446744073709551616 + 8913032), (12583104 * 18446744073709551616 + 12583104), (13369344 * 18446744073709551616 + 13369344), (13369548 * 18446744073709551616 + 0)]
  | _ => []
def Sd42_2_wireAt (i : Nat) : Nat := (Sd42_2_dictT (i / 64)).getD (i % 64) 0
def Sd42_2_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd42_2_stT : Nat → Nat → List (List Nat)
  | 3 => Sd42_2_stT_L3
  | _ => fun _ => []
def Sd42_2_SS (s j : Nat) : List Nat := ((Sd42_2_stT s (j / 64)).getD (j % 64) []).map Sd42_2_wireAt
def Sd42_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd42_2_SS s j).map (fun w => (w, projBit Sd42_2_r1sG w, projBit Sd42_2_r2sG w))
theorem Sd42_2_SD_eq (s j : Nat) :
    Sd42_2_SD s j = (Sd42_2_SS s j).map (fun w => (w, projBit Sd42_2_r1sG w, projBit Sd42_2_r2sG w)) := rfl
def Sd42_2_htAt (s i : Nat) : Nat := hk 0 (Sd42_2_SS s i)
def Sd42_2_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd42_2_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd42_2_btT : Nat → Nat → List Nat
  | 3 => Sd42_2_btT_L3
  | _ => fun _ => []
def Sd42_2_btAt (s b : Nat) : Nat := (Sd42_2_btT s (b / 64)).getD (b % 64) 0
def Sd42_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd42_2_htAt s) (Sd42_2_NN s) h1 4 (Sd42_2_btAt s (h1 % Sd42_2_BM s))
def Sd42_2_idx (s : Nat) (zs : List Nat) : Nat := Sd42_2_idxH s (hk 0 zs)
def Sd42_2_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd42_2_CM : Nat → Nat
  | _ => 1
def Sd42_2_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd42_2_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd42_2_cbAt (s b : Nat) : Nat := (Sd42_2_cbT s (b / 64)).getD (b % 64) 0
def Sd42_2_cpAt (s i : Nat) : Nat := (Sd42_2_cpT s (i / 64)).getD (i % 64) 0
def Sd42_2_cvAt (k : Nat) : Nat :=
  let e := (Sd42_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd42_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd42_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd42_2_cpAt s) (fun k => Sd42_2_checkCutByIdx s ws (Sd42_2_cvAt k)) (h1 / Sd42_2_CM s) 12
    (Sd42_2_cbAt s (h1 % Sd42_2_CM s)) (Sd42_2_cbAt s (h1 % Sd42_2_CM s + 1))
def Sd42_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd42_2_cutHitH s (hk 0 ws) ws
theorem Sd42_2_cutHitH_sound {u ys} (h : Sd42_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d42_2 Sd42_2_goalM u ys := by
  unfold Sd42_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd42_2_checkCutByIdx u ys (Sd42_2_cvAt k) = true := hk1
  unfold Sd42_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd42_2_cutHit_sound {u ys} (h : Sd42_2_cutHit u ys = true) : ¬ RunD dom_d42_2 Sd42_2_goalM u ys := Sd42_2_cutHitH_sound h
def Sd42_2_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18446462603027742720, 48)]]
theorem Sd42_2_symsG_ok : Sd42_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d42_2 == dom_d42_2) && (applyMoves ms Sd42_2_goalM == Sd42_2_goalM)) = true := by decide +kernel
def Sd42_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd42_2_xsG : List Nat := []
def Sd42_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd42_2_symsG cz (hk 0 cz)
def Sd42_2_oriC (zs : List Nat) : List Nat := capply dom_d42_2 Sd42_2_goalM (csel (ckeys Sd42_2_xsG Sd42_2_goalM zs) Sd42_2_netG) zs
def Sd42_2_ori (zs : List Nat) : List Nat := Sd42_2_oriP (Sd42_2_oriC zs)
theorem Sd42_2_ori_ok {u ys} (h : RunD dom_d42_2 Sd42_2_goalM u ys) : RunD dom_d42_2 Sd42_2_goalM u (Sd42_2_ori ys) :=
  pickMin_runD 0 (Sd42_2_oriC ys) (capply_runD (csel (ckeys Sd42_2_xsG Sd42_2_goalM ys) Sd42_2_netG) ys h) Sd42_2_symsG (Sd42_2_oriC ys) (hk 0 (Sd42_2_oriC ys)) Sd42_2_symsG_ok (capply_runD (csel (ckeys Sd42_2_xsG Sd42_2_goalM ys) Sd42_2_netG) ys h)
def Sd42_2_Z (s : Nat) := bar dom_d42_2 Sd42_2_goalM Sd42_2_pairsG Sd42_2_r1sG Sd42_2_r2sG Sd42_2_mpG Sd42_2_SD Sd42_2_SS Sd42_2_NN Sd42_2_htAt Sd42_2_idxH Sd42_2_ori 0 Sd42_2_pool6G Sd42_2_cutHitH s
theorem Sd42_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd42_2_Z 0 i = true := by omega
theorem Sd42_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd42_2_Z 1 i = true := by omega
theorem Sd42_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd42_2_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd42_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd42_2_Z 3) 1 0 = true)
theorem Sd42_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd42_2_NN s, Sd42_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd42_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_2_z3 i (Nat.zero_le i) hi
def Sd42_2_RootG (s : Nat) : Bool :=
  scr dom_d42_2 Sd42_2_goalM s Sd42_2_pool6G Sd42_2_xsM || Sd42_2_cutHit s (Sd42_2_ori Sd42_2_xsM) || found Sd42_2_SS Sd42_2_NN Sd42_2_idx s (Sd42_2_ori Sd42_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_2_rootChecked : span Sd42_2_RootG 1 3 = true := by decide +kernel
theorem Sd42_2_proper_failG : ∀ zs ∈ Sd42_2_xsM.sublists, zs ≠ Sd42_2_xsM → unorientedCov Sd42_2_pairsG zs = false := by decide +kernel
theorem Sd42_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d42_2 Sd42_2_goalM s Sd42_2_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd42_2_rootChecked s hmin (by omega)
  unfold Sd42_2_RootG at hr
  rw [scr_no Sd42_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd42_2_cutHit_sound hcut (Sd42_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd42_2_SD_eq (by decide +kernel) Sd42_2_ori_ok Sd42_2_cutHitH_sound Sd42_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd42_2_ori_ok h))
theorem Sd42_2_noCircuit : Lower dom_d42_2 roots_d42_2 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd42_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd42_2_proper_failG Sd42_2_noRunFull
theorem low_d42_2 : Lower dom_d42_2 roots_d42_2 goalT 4 := Sd42_2_noCircuit

def dom_d10_2 : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
set_option maxRecDepth 100000 in
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57421771422302208 * 18446744073709551616 + 57421771422302208), 6, 38)] (by decide +kernel) (by decide +kernel) low_d42_2

def dom_d10_0 : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
set_option maxRecDepth 100000 in
def roots_d10_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_0 : Lower dom_d10_0 roots_d10_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 9570295239278626), 68, 69)] (by decide +kernel) (by decide +kernel) low_d11_0

def dom_d73_1 : Nat := 47851476196393130
set_option maxRecDepth 100000 in
def roots_d73_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d73_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d73_1 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d73_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d73_1 : Lower dom_d73_1 roots_d73_1 goalT 4 :=
  lower_iso isoMv_d73_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d73_1

def dom_d72_0 : Nat := 71777214294589695
set_option maxRecDepth 100000 in
def roots_d72_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_0 : Lower dom_d72_0 roots_d72_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(47851476196393130, 18, 19)] (by decide +kernel) (by decide +kernel) low_d73_1

def dom_d41_1 : Nat := (11141290 * 18446744073709551616 + 11141290)
set_option maxRecDepth 100000 in
def roots_d41_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d41_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d41_1 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d41_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d41_1 : Lower dom_d41_1 roots_d41_1 goalT 4 :=
  lower_iso isoMv_d41_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d41_1

def dom_d9_1 : Nat := (47851476196393130 * 18446744073709551616 + 47851476196393130)
set_option maxRecDepth 100000 in
def roots_d9_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_1 : Lower dom_d9_1 roots_d9_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((47851476185251840 * 18446744073709551616 + 47851476185251840), 5, 37)] (by decide +kernel) (by decide +kernel) low_d41_1

def dom_d74_2 : Nat := 57421771435671756
set_option maxRecDepth 100000 in
def roots_d74_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d74_2 : List (Nat × Nat) := [(18446744069414584320, 32)]
theorem lowT_d74_2 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d74_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d74_2 : Lower dom_d74_2 roots_d74_2 goalT 4 :=
  lower_iso isoMv_d74_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d74_2

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd8_0_pairsG : List (Nat × Nat) := [(3, 19), (4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (16, 48), (16, 80), (17, 19), (17, 49), (17, 81), (18, 19), (18, 50), (18, 82), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (22, 23), (22, 54), (22, 86), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (64, 80), (65, 69), (65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (68, 69), (68, 70), (68, 84), (68, 100), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115)]
set_option maxRecDepth 100000 in
def Sd8_0_r1sG : List Nat := [3, 4, 5, 5, 6, 6, 7, 7, 7, 16, 16, 17, 17, 17, 18, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 32, 32, 33, 33, 34, 34, 35, 35, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 68, 96, 96, 97, 97, 98, 98, 99, 99]
set_option maxRecDepth 100000 in
def Sd8_0_r2sG : List Nat := [19, 36, 37, 69, 38, 70, 23, 39, 71, 48, 80, 19, 49, 81, 19, 50, 82, 52, 84, 23, 53, 85, 23, 54, 86, 36, 48, 37, 49, 38, 50, 39, 51, 80, 69, 81, 70, 82, 71, 83, 69, 70, 84, 100, 100, 112, 101, 113, 102, 114, 103, 115]
def Sd8_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd8_0_pool6G : List Nat := []
def Sd8_0_xsM : List Nat := roots_d8_0.map (· &&& dom_d8_0)
def Sd8_0_goalM : Nat := goalT &&& dom_d8_0
def Sd8_0_NN : Nat → Nat
  | 5 => 4
  | 6 => 29
  | 7 => 14
  | 8 => 1
  | _ => 0
def Sd8_0_dictT : Nat → List Nat
  | 0 => [(47851476196393130 * 18446744073709551616 + 47850746051952640), (57421771435671756 * 18446744073709551616 + 57421771435671756), (67555025218437360 * 18446744073709551616 + 67555025218437360), (71776119077928960 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 71777214277877760), (71777214294589695 * 18446744073709551616 + 71776119077928960), (71776119077928960 * 18446744073709551616 + 71776119077928960), (71777214289019050 * 18446744073709551616 + 71777214277877760), (71777214294589695 * 18446744073709551616 + 47851476196393130), (47851476196393130 * 18446744073709551616 + 47851476196393130), (67555025218437360 * 18446744073709551616 + 1030792151280), (71777214294589695 * 18446744073709551616 + 0), (71777214294589440 * 18446744073709551616 + 71777214277877760), (47851476196393130 * 18446744073709551616 + 0), 71777214294589695, (1095216660735 * 18446744073709551616 + 1095216660735), 1095216660735, (47850746051952640 * 18446744073709551616 + 47850746051952640), (71776849222369450 * 18446744073709551616 + 71776849222369450), (71776703193481352 * 18446744073709551616 + 71776703193481352), (71777214294589695 * 18446744073709551616 + 1095216660735), (14355442858917939 * 18446744073709551616 + 14355442858917939), (23925738098196565 * 18446744073709551616 + 23925738098196565), 71776119077928960, (71776849222369450 * 18446744073709551616 + 71776119077928960), (38281180957114504 * 18446744073709551616 + 38281180957114504), (66992066674950382 * 18446744073709551616 + 66992066674950382), (71777214294589695 * 18446744073709551616 + 47850746051952640), (1030792151280 * 18446744073709551616 + 1030792151280), (71776119077928960 * 18446744073709551616 + 57420895262343168), (71776995251257548 * 18446744073709551616 + 71776995251257548), (57421771435671756 * 18446744073709551616 + 38281180957114504), (66992066674950382 * 18446744073709551616 + 57421771435671756), (71776849222369450 * 18446744073709551616 + 47851476196393130), (71777214294589695 * 18446744073709551616 + 38281180957114504), (71777214294589695 * 18446744073709551616 + 57421771435671756)]
  | _ => []
def Sd8_0_wireAt (i : Nat) : Nat := (Sd8_0_dictT (i / 64)).getD (i % 64) 0
def Sd8_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [1, 2, 6, 7, 8], [9, 1, 10, 6, 4, 11], [9, 1, 2, 6, 12, 5]]
  | _ => []
def Sd8_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 6, 4, 11, 5], [13, 1, 2, 6, 4, 8], [14, 15, 9, 1, 2, 4], [9, 1, 2, 6, 12, 11], [16, 9, 1, 2, 6, 4, 11], [17, 1, 2, 18, 4, 11], [9, 1, 2, 6, 7, 11], [9, 1, 2, 6, 19, 4, 11], [9, 1, 2, 6, 4, 11, 20], [21, 22, 2, 6, 4, 11], [14, 22, 1, 2, 6, 4], [23, 9, 1, 2, 6, 4, 11], [17, 1, 2, 6, 18, 4, 11], [9, 1, 2, 6, 24, 4, 11], [25, 26, 2, 6, 4, 11], [0, 1, 2, 6, 4, 11], [9, 1, 2, 3, 4, 5], [9, 1, 2, 6, 4, 11, 27], [28, 15, 9, 1, 4, 11], [28, 9, 1, 6, 4, 11], [15, 22, 1, 2, 4, 11], [9, 1, 2, 29, 6, 4, 11], [25, 9, 2, 6, 30, 4, 11], [9, 31, 2, 6, 4, 11], [9, 32, 2, 6, 4, 11], [1, 2, 6, 33, 4, 11], [9, 1, 2, 3, 6, 4, 5], [9, 1, 2, 6, 4, 11, 34], [28, 15, 9, 1, 6, 4, 11]]
  | _ => []
def Sd8_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[21, 9, 1, 2, 6, 4, 11], [25, 9, 1, 2, 6, 4, 11], [15, 9, 1, 2, 6, 4, 11], [9, 1, 2, 6, 30, 4, 11], [14, 9, 1, 2, 6, 4, 11], [9, 1, 26, 2, 6, 4, 11], [14, 9, 1, 2, 6, 4], [17, 9, 1, 2, 6, 4, 11], [9, 1, 2, 6, 4, 11, 35], [22, 1, 2, 6, 4, 11], [9, 1, 2, 6, 4, 11, 5], [13, 9, 1, 2, 6, 4, 11], [15, 9, 1, 2, 4, 11], [9, 1, 2, 3, 6, 4, 11]]
  | _ => []
def Sd8_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[9, 1, 2, 6, 4, 11]]
  | _ => []
def Sd8_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd8_0_stT_L5
  | 6 => Sd8_0_stT_L6
  | 7 => Sd8_0_stT_L7
  | 8 => Sd8_0_stT_L8
  | _ => fun _ => []
def Sd8_0_SS (s j : Nat) : List Nat := ((Sd8_0_stT s (j / 64)).getD (j % 64) []).map Sd8_0_wireAt
def Sd8_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w))
theorem Sd8_0_SD_eq (s j : Nat) :
    Sd8_0_SD s j = (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w)) := rfl
def Sd8_0_htAt (s i : Nat) : Nat := hk 0 (Sd8_0_SS s i)
def Sd8_0_BM : Nat → Nat
  | 5 => 7
  | 6 => 44
  | 7 => 22
  | 8 => 2
  | _ => 1
def Sd8_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 3]
  | _ => []
def Sd8_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 5, 5, 6, 7, 7, 8, 8, 10, 10, 12, 13, 13, 13, 15, 15, 15, 16, 16, 16, 18, 18, 20, 21, 25, 25, 26, 26, 27, 27, 29, 29, 29, 29]
  | _ => []
def Sd8_0_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3, 4, 5, 6, 6, 8, 8, 10, 10, 10, 11, 12, 12, 12, 13, 13, 13, 14]
  | _ => []
def Sd8_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_0_btT : Nat → Nat → List Nat
  | 5 => Sd8_0_btT_L5
  | 6 => Sd8_0_btT_L6
  | 7 => Sd8_0_btT_L7
  | 8 => Sd8_0_btT_L8
  | _ => fun _ => []
def Sd8_0_btAt (s b : Nat) : Nat := (Sd8_0_btT s (b / 64)).getD (b % 64) 0
def Sd8_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd8_0_htAt s) (Sd8_0_NN s) h1 4 (Sd8_0_btAt s (h1 % Sd8_0_BM s))
def Sd8_0_idx (s : Nat) (zs : List Nat) : Nat := Sd8_0_idxH s (hk 0 zs)
def Sd8_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1078985217, 0), (1104701031168, 0), (9, 0), (5, 0), (1139060802304, 0), (2, 0), (1360007680, 0), (272892417, 0), (272892416, 0), (6, 0), (268702209, 0), (357564929, 0), (1343279617, 0), (810287617, 0), (0, 0), (357564928, 0), (1343263232, 0), (541590016, 0), (1360056833, 0), (1048833, 0), (41216, 0), (4, 0), (1376801280, 0), (89145857, 0), (1112572416, 0), (1097985, 0), (894435840, 0), (894468608, 0), (620814849, 0), (3, 0), (8, 0), (1360007681, 0), (1129366017, 0), (1347469825, 0), (1347453440, 0), (558383616, 0), (1078985216, 0), (626000384, 0), (7, 0), (8449, 0), (786689, 0), (1052928, 0), (73984, 0), (8448, 0), (1, 0), (24832, 0), (73985, 0), (16641, 0), (1048832, 0), (524544, 0), (1081600, 0), (262400, 0), (1069312, 0), (57601, 0), (1069313, 0), (807169, 0), (266497, 0), (266496, 0), (1102081, 0), (1085696, 0), (24833, 0), (545024, 0), (1052929, 0), (262401, 0)]
  | 1 => [(540928, 0), (528640, 0), (20737, 0)]
  | _ => []
def Sd8_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 40
  | 6 => 80
  | 7 => 12
  | _ => 1
def Sd8_0_cpT_L4 : Nat → List Nat
  | 0 => [24759642095619, 44415093702660, 5483267948544, 10190995849217, 23132980510722]
  | _ => []
def Sd8_0_cpT_L5 : Nat → List Nat
  | 0 => [3061345026061, 831433277452, 989982818318, 2824667791374, 1088963411983, 4225413611553, 5065884696604, 6062805024771, 6619134885921, 6844991602688, 199459733509, 2242542239768, 3620543922176, 6894469644293, 773716181003, 5668913152005, 6182425919517, 6278053298181, 4479697289219, 1353165963269, 1468947496965, 2822193545221, 736749617157, 4718124138502, 4805468160035, 2220569919512, 3021515522060, 3190323478533, 6060906971167, 6495126421509, 559706013705, 6415495856161, 3065748848669, 5605744705557, 1702644482070, 6892571590667, 5086847893513, 6978925953055, 1186509946897, 1351267909651, 2584534122522, 5815825530889, 2159664693271, 4617076932608, 1415353204744, 2990929084437, 3555182968834, 4970156523556, 5038107983909, 6912390332443, 3427870244878, 871262715917, 1502621138964, 2759905902619, 5294612086822, 528358440968, 2269286891539, 1100105973767, 2875802386460, 3099465547806, 4865944518686, 2444658671641, 4095404933152, 500829257735]
  | 1 => [1312611500050, 3391742410757, 3567168192515, 1146680442896, 3238974586911, 4540660776994, 617298919434, 1699029581845, 257298726918, 4513096204302, 6100309049373, 6730284793859, 2852232298505, 3591277117449]
  | _ => []
def Sd8_0_cpT_L6 : Nat → List Nat
  | 0 => [306202935305, 1175063560238, 1365873000487, 1408410452012, 2723261317134, 2883410657343, 2900914143282, 1412333895694, 3236282499125, 123600905, 824671928370, 2172310192184, 2317668384812, 2379104059437, 3104101040142, 3237559402515, 838902349829, 343668621315, 1534889820205, 2226766544916, 3046768705585, 3146290954305, 954904739854, 3249857101879, 2345229156402, 2032760193068, 2145852915771, 1888549470257, 1127902674953, 1737054486549, 2720376684563, 3328409010190, 1227589025806, 1484242223146, 1675051663403, 2096734535739, 3512677171209, 1220941905929, 1762089435161, 2904601067584, 3316521566268, 2159993028660, 1586687705093, 3271546568713, 647152205868, 2159258304533, 3164184051765, 1994413244467, 2294301261844, 2667278303271, 270831845415, 1406041522179, 2471290732549, 1450087022612, 1695806455863, 1946249330702, 2837704212489, 724491829296, 2267534262286, 3263917195269, 619147100204, 816355999793, 3352672665614, 205445595177]
  | 1 => [2648373985294, 3124814151743, 3085498253358, 835658055730, 2154815946807, 1933952483342, 1207037591572, 2329933774905, 2373198020666, 3293096050709, 3395182985264, 1592257216533, 2044757737516, 3034152042554, 814163296275, 19292160038, 1886436393017, 3217077436445, 3464620015654, 3097410535478, 470750134316, 553814458373, 975466135603, 2078401691677, 1493362540565, 65602060326, 226911256605, 898940731421, 3231718768693, 3473362714644, 5358878759, 1094475907077, 1906963841029, 353686061085, 1418935271429, 1872671801400, 667048280089, 1390621622325, 2221480411196, 1753773506600, 2267651309573, 2622299701257, 917830762505, 2069142896693, 3250311594013, 2221074743340, 2568000700460, 3309234880517, 2731364319278, 1247161942062, 1253634015284, 1437971382311, 3267351281730, 1952082165765, 2992278536234, 1808497246222, 3149647511596, 1887049089029, 237645987882, 297883336725, 428455428139, 1067946082333, 640055640093, 1543359889462]
  | 2 => [2808062541849, 3244325666862, 190491131933, 1939110887482, 776837791784, 3282437734451, 424171864093, 3243121836074, 578516680748, 1907967393797, 2002369380406, 2312439529533, 3155131564061, 701418045487, 1788022161422, 199722860584, 662102147118, 733114204165, 2398907596842, 1306764181543, 2136677613621, 280349900805, 2929486921757, 632753029165, 1757997826103, 3488685883395, 658732351528, 881446486045, 2778549846035, 2814865309758, 3430740066318]
  | _ => []
def Sd8_0_cpT_L7 : Nat → List Nat
  | 0 => [15722660823054, 21293104365612, 1326585348140, 16869134434348, 2936227692558, 9255253049358, 10573087768620, 13466338197548, 20842978213902, 11701284700204, 12436305477646, 18081834401806, 9101229948972, 9415559282702, 21773760528428, 2009278513166, 15043654189070, 3772532850702, 13992830107692, 1105014358060, 20233892790286, 23354295517198]
  | _ => []
def Sd8_0_cpT : Nat → Nat → List Nat
  | 4 => Sd8_0_cpT_L4
  | 5 => Sd8_0_cpT_L5
  | 6 => Sd8_0_cpT_L6
  | 7 => Sd8_0_cpT_L7
  | _ => fun _ => []
def Sd8_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 5, 5]
  | _ => []
def Sd8_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 10, 10, 11, 13, 14, 18, 19, 19, 22, 23, 25, 30, 32, 33, 34, 36, 37, 38, 39, 42, 44, 50, 51, 51, 55, 57, 57, 59, 59, 61, 63, 67, 69, 70, 72, 76, 78]
  | _ => []
def Sd8_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 7, 9, 9, 16, 17, 17, 21, 22, 24, 24, 25, 25, 26, 26, 27, 28, 28, 28, 29, 32, 37, 38, 41, 42, 44, 47, 50, 53, 53, 57, 60, 63, 63, 66, 67, 69, 70, 75, 76, 78, 79, 83, 84, 88, 89, 94, 97, 100, 100, 103, 104, 106, 109, 109, 112, 113, 117, 119, 121, 121, 122, 126, 126]
  | 1 => [128, 130, 131, 132, 134, 136, 141, 143, 147, 149, 151, 154, 154, 154, 159, 159, 159]
  | _ => []
def Sd8_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 9, 12, 15, 17, 17, 19, 22, 22, 22]
  | _ => []
def Sd8_0_cbT : Nat → Nat → List Nat
  | 4 => Sd8_0_cbT_L4
  | 5 => Sd8_0_cbT_L5
  | 6 => Sd8_0_cbT_L6
  | 7 => Sd8_0_cbT_L7
  | _ => fun _ => []
def Sd8_0_cbAt (s b : Nat) : Nat := (Sd8_0_cbT s (b / 64)).getD (b % 64) 0
def Sd8_0_cpAt (s i : Nat) : Nat := (Sd8_0_cpT s (i / 64)).getD (i % 64) 0
def Sd8_0_cvAt (k : Nat) : Nat :=
  let e := (Sd8_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d12_4 roots_d12_4 7 s ws hint
  | 1 => checkCutEntry dom_d40_0 roots_d40_0 7 s ws hint
  | 2 => checkCutEntry dom_d9_0 roots_d9_0 5 s ws hint
  | 3 => checkCutEntry dom_d10_2 roots_d10_2 5 s ws hint
  | 4 => checkCutEntry dom_d10_0 roots_d10_0 5 s ws hint
  | 5 => checkCutEntry dom_d11_0 roots_d11_0 4 s ws hint
  | 6 => checkCutEntry dom_d72_0 roots_d72_0 5 s ws hint
  | 7 => checkCutEntry dom_d9_1 roots_d9_1 5 s ws hint
  | 8 => checkCutEntry dom_d73_1 roots_d73_1 4 s ws hint
  | 9 => checkCutEntry dom_d74_2 roots_d74_2 4 s ws hint
  | _ => false
def Sd8_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd8_0_cpAt s) (fun k => Sd8_0_checkCutByIdx s ws (Sd8_0_cvAt k)) (h1 / Sd8_0_CM s) 12
    (Sd8_0_cbAt s (h1 % Sd8_0_CM s)) (Sd8_0_cbAt s (h1 % Sd8_0_CM s + 1))
def Sd8_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_0_cutHitH s (hk 0 ws) ws
theorem Sd8_0_cutHitH_sound {u ys} (h : Sd8_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := by
  unfold Sd8_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd8_0_checkCutByIdx u ys (Sd8_0_cvAt k) = true := hk1
  unfold Sd8_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_2 _ hc
  · contradiction
theorem Sd8_0_cutHit_sound {u ys} (h : Sd8_0_cutHit u ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := Sd8_0_cutHitH_sound h
def Sd8_0_symsG : List (List (Nat × Nat)) := []
theorem Sd8_0_symsG_ok : Sd8_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d8_0 == dom_d8_0) && (applyMoves ms Sd8_0_goalM == Sd8_0_goalM)) = true := by decide +kernel
def Sd8_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
set_option maxRecDepth 100000 in
def Sd8_0_xsG : List Nat := [(47851476196393130 * 18446744073709551616 + 47851476196393130), (57421771435671756 * 18446744073709551616 + 57421771435671756)]
def Sd8_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd8_0_symsG cz (hk 0 cz)
def Sd8_0_oriC (zs : List Nat) : List Nat := capply dom_d8_0 Sd8_0_goalM (csel (ckeys Sd8_0_xsG Sd8_0_goalM zs) Sd8_0_netG) zs
def Sd8_0_ori (zs : List Nat) : List Nat := Sd8_0_oriP (Sd8_0_oriC zs)
theorem Sd8_0_ori_ok {u ys} (h : RunD dom_d8_0 Sd8_0_goalM u ys) : RunD dom_d8_0 Sd8_0_goalM u (Sd8_0_ori ys) :=
  pickMin_runD 0 (Sd8_0_oriC ys) (capply_runD (csel (ckeys Sd8_0_xsG Sd8_0_goalM ys) Sd8_0_netG) ys h) Sd8_0_symsG (Sd8_0_oriC ys) (hk 0 (Sd8_0_oriC ys)) Sd8_0_symsG_ok (capply_runD (csel (ckeys Sd8_0_xsG Sd8_0_goalM ys) Sd8_0_netG) ys h)
def Sd8_0_Z (s : Nat) := bar dom_d8_0 Sd8_0_goalM Sd8_0_pairsG Sd8_0_r1sG Sd8_0_r2sG Sd8_0_mpG Sd8_0_SD Sd8_0_SS Sd8_0_NN Sd8_0_htAt Sd8_0_idxH Sd8_0_ori 0 Sd8_0_pool6G Sd8_0_cutHitH s
theorem Sd8_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 0 i = true := by omega
theorem Sd8_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 1 i = true := by omega
theorem Sd8_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 2 i = true := by omega
theorem Sd8_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 3 i = true := by omega
theorem Sd8_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z5 : ∀ i, 0 ≤ i → i < 4 → Sd8_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 5) 4 0 = true)
theorem Sd8_0_z6_0 : span (Sd8_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd8_0_z6_1 : span (Sd8_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd8_0_z6_2 : span (Sd8_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd8_0_z6_3 : span (Sd8_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd8_0_z6_4 : span (Sd8_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd8_0_z6_5 : span (Sd8_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd8_0_z6_6 : span (Sd8_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd8_0_z6_7 : span (Sd8_0_Z 6) 1 28 = true := by decide +kernel
theorem Sd8_0_z6 : ∀ i, 0 ≤ i → i < 29 → Sd8_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd8_0_z6_0 i (by omega) (by omega) else span_ok Sd8_0_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd8_0_z6_2 i (by omega) (by omega) else span_ok Sd8_0_z6_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd8_0_z6_4 i (by omega) (by omega) else span_ok Sd8_0_z6_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd8_0_z6_6 i (by omega) (by omega) else span_ok Sd8_0_z6_7 i (by omega) (by omega))))
theorem Sd8_0_z7_0 : span (Sd8_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd8_0_z7_1 : span (Sd8_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd8_0_z7_2 : span (Sd8_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd8_0_z7_3 : span (Sd8_0_Z 7) 2 12 = true := by decide +kernel
theorem Sd8_0_z7 : ∀ i, 0 ≤ i → i < 14 → Sd8_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd8_0_z7_0 i (by omega) (by omega) else span_ok Sd8_0_z7_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd8_0_z7_2 i (by omega) (by omega) else span_ok Sd8_0_z7_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd8_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 8) 1 0 = true)
theorem Sd8_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd8_0_NN s, Sd8_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z8 i (Nat.zero_le i) hi
def Sd8_0_RootG (s : Nat) : Bool :=
  scr dom_d8_0 Sd8_0_goalM s Sd8_0_pool6G Sd8_0_xsM || Sd8_0_cutHit s (Sd8_0_ori Sd8_0_xsM) || found Sd8_0_SS Sd8_0_NN Sd8_0_idx s (Sd8_0_ori Sd8_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_rootChecked : span Sd8_0_RootG 4 5 = true := by decide +kernel
theorem Sd8_0_proper_failG : ∀ zs ∈ Sd8_0_xsM.sublists, zs ≠ Sd8_0_xsM → unorientedCov Sd8_0_pairsG zs = false := by decide +kernel
theorem Sd8_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d8_0 Sd8_0_goalM s Sd8_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_0_rootChecked s hmin (by omega)
  unfold Sd8_0_RootG at hr
  rw [scr_no Sd8_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_0_cutHit_sound hcut (Sd8_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_0_SD_eq (by decide +kernel) Sd8_0_ori_ok Sd8_0_cutHitH_sound Sd8_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_0_ori_ok h))
theorem Sd8_0_noCircuit : Lower dom_d8_0 roots_d8_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd8_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd8_0_proper_failG Sd8_0_noRunFull
theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 9 := Sd8_0_noCircuit

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_0_pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (6, 70), (8, 72), (10, 42), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (32, 36), (34, 38), (34, 42), (40, 42), (40, 44), (40, 104), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76), (68, 100), (96, 100), (96, 104), (98, 102), (98, 106)]
set_option maxRecDepth 100000 in
def Sd17_0_r1sG : List Nat := [4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 32, 34, 34, 40, 40, 40, 64, 66, 66, 68, 68, 68, 96, 96, 98, 98]
set_option maxRecDepth 100000 in
def Sd17_0_r2sG : List Nat := [36, 38, 70, 72, 42, 74, 44, 76, 46, 78, 36, 38, 42, 42, 44, 104, 72, 70, 74, 70, 76, 100, 100, 104, 102, 106]
def Sd17_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd17_0_pool6G : List Nat := []
def Sd17_0_xsM : List Nat := roots_d17_0.map (· &&& dom_d17_0)
def Sd17_0_goalM : Nat := goalT &&& dom_d17_0
def Sd17_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 13
  | 5 => 13
  | 6 => 1
  | _ => 0
def Sd17_0_dictT : Nat → List Nat
  | 0 => [(88304527622208 * 18446744073709551616 + 88304527622208), (93458488382720 * 18446744073709551616 + 93458488382720), (93823560602965 * 18446744073709551616 + 75058848464896), (92651034530884 * 18446744073709551616 + 92651034530884), (93802085766480 * 18446744073709551616 + 93802085766480), (93823560581120 * 18446744073709551616 + 93823560581120), (93823560602965 * 18446744073709551616 + 0), (75058848482372 * 18446744073709551616 + 74766790706176), (88304527626320 * 18446744073709551616 + 88304527626320), (93458488382720 * 18446744073709551616 + 0), (75058848464896 * 18446744073709551616 + 75058848464896), (93823560598596 * 18446744073709551616 + 93823560598596), (75058848482372 * 18446744073709551616 + 75058848482372), (88304527626320 * 18446744073709551616 + 0), (93823560602965 * 18446744073709551616 + 88304527626320), (93823560581120 * 18446744073709551616 + 0), (93823560602965 * 18446744073709551616 + 93823560581120), (92719753986048 * 18446744073709551616 + 92719753986048), (93802085766400 * 18446744073709551616 + 93802085766400), (93823560602965 * 18446744073709551616 + 93458488382720), (70643622101056 * 18446744073709551616 + 70643622101056), (92719754007636 * 18446744073709551616 + 92719754007636), (93750546158916 * 18446744073709551616 + 75058848482372), (75058848482372 * 18446744073709551616 + 75058848464896), (92702574138448 * 18446744073709551616 + 92702574138448), (93802085744640 * 18446744073709551616 + 93802085744640), (87960930242560 * 18446744073709551616 + 87960930242560), (18764712120593 * 18446744073709551616 + 18764712120593), (74766790706176 * 18446744073709551616 + 74766790706176), (93823560601680 * 18446744073709551616 + 93823560601680), (5519032976645 * 18446744073709551616 + 5519032976645), (93823560602965 * 18446744073709551616 + 75058848482372), (365072220245 * 18446744073709551616 + 365072220245)]
  | _ => []
def Sd17_0_wireAt (i : Nat) : Nat := (Sd17_0_dictT (i / 64)).getD (i % 64) 0
def Sd17_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd17_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 5, 6], [7, 8, 9, 5], [10, 0, 1, 6], [8, 1, 11, 2]]
  | _ => []
def Sd17_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[12, 13, 1, 5, 14], [12, 8, 1, 15, 16], [12, 8, 17, 1, 6], [7, 8, 1, 5, 6], [12, 8, 18, 5, 6], [12, 8, 9, 5, 19], [8, 3, 1, 5, 6], [20, 21, 1, 5, 6], [8, 1, 22, 5, 6], [12, 8, 1, 5, 6], [23, 8, 1, 5, 6], [12, 24, 1, 5, 6], [12, 8, 1, 25, 6]]
  | _ => []
def Sd17_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[12, 8, 1, 5, 6, 14], [12, 13, 8, 1, 5, 6], [12, 26, 8, 1, 5, 6], [27, 12, 8, 1, 5, 6], [12, 8, 9, 1, 5, 6], [28, 12, 8, 1, 5, 6], [12, 8, 1, 4, 5, 6], [12, 8, 1, 5, 29, 6], [12, 8, 1, 5, 6], [30, 12, 1, 5, 6], [12, 8, 1, 5, 6, 31], [27, 8, 1, 5, 6], [32, 12, 8, 1, 5, 6]]
  | _ => []
def Sd17_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[12, 8, 1, 5, 6]]
  | _ => []
def Sd17_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd17_0_stT_L2
  | 3 => Sd17_0_stT_L3
  | 4 => Sd17_0_stT_L4
  | 5 => Sd17_0_stT_L5
  | 6 => Sd17_0_stT_L6
  | _ => fun _ => []
def Sd17_0_SS (s j : Nat) : List Nat := ((Sd17_0_stT s (j / 64)).getD (j % 64) []).map Sd17_0_wireAt
def Sd17_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w))
theorem Sd17_0_SD_eq (s j : Nat) :
    Sd17_0_SD s j = (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w)) := rfl
def Sd17_0_htAt (s i : Nat) : Nat := hk 0 (Sd17_0_SS s i)
def Sd17_0_BM : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 20
  | 5 => 20
  | 6 => 2
  | _ => 1
def Sd17_0_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 3, 3]
  | _ => []
def Sd17_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 5, 5, 7, 9, 10, 11, 11, 11, 12]
  | _ => []
def Sd17_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 3, 5, 7, 7, 7, 8, 8, 8, 9, 9, 10, 12, 12]
  | _ => []
def Sd17_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_0_btT : Nat → Nat → List Nat
  | 2 => Sd17_0_btT_L2
  | 3 => Sd17_0_btT_L3
  | 4 => Sd17_0_btT_L4
  | 5 => Sd17_0_btT_L5
  | 6 => Sd17_0_btT_L6
  | _ => fun _ => []
def Sd17_0_btAt (s b : Nat) : Nat := (Sd17_0_btT s (b / 64)).getD (b % 64) 0
def Sd17_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_0_htAt s) (Sd17_0_NN s) h1 4 (Sd17_0_btAt s (h1 % Sd17_0_BM s))
def Sd17_0_idx (s : Nat) (zs : List Nat) : Nat := Sd17_0_idxH s (hk 0 zs)
def Sd17_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd17_0_CM : Nat → Nat
  | _ => 1
def Sd17_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd17_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd17_0_cbAt (s b : Nat) : Nat := (Sd17_0_cbT s (b / 64)).getD (b % 64) 0
def Sd17_0_cpAt (s i : Nat) : Nat := (Sd17_0_cpT s (i / 64)).getD (i % 64) 0
def Sd17_0_cvAt (k : Nat) : Nat :=
  let e := (Sd17_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd17_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_0_cpAt s) (fun k => Sd17_0_checkCutByIdx s ws (Sd17_0_cvAt k)) (h1 / Sd17_0_CM s) 12
    (Sd17_0_cbAt s (h1 % Sd17_0_CM s)) (Sd17_0_cbAt s (h1 % Sd17_0_CM s + 1))
def Sd17_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_0_cutHitH s (hk 0 ws) ws
theorem Sd17_0_cutHitH_sound {u ys} (h : Sd17_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_0 Sd17_0_goalM u ys := by
  unfold Sd17_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_0_checkCutByIdx u ys (Sd17_0_cvAt k) = true := hk1
  unfold Sd17_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd17_0_cutHit_sound {u ys} (h : Sd17_0_cutHit u ys = true) : ¬ RunD dom_d17_0 Sd17_0_goalM u ys := Sd17_0_cutHitH_sound h
def Sd17_0_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)], [((4042322160 * 18446744073709551616 + 4042322160), 28), (18374966859414961920, 56)], [(17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd17_0_symsG_ok : Sd17_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_0 == dom_d17_0) && (applyMoves ms Sd17_0_goalM == Sd17_0_goalM)) = true := by decide +kernel
def Sd17_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_0_xsG : List Nat := []
def Sd17_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_0_symsG cz (hk 0 cz)
def Sd17_0_oriC (zs : List Nat) : List Nat := capply dom_d17_0 Sd17_0_goalM (csel (ckeys Sd17_0_xsG Sd17_0_goalM zs) Sd17_0_netG) zs
def Sd17_0_ori (zs : List Nat) : List Nat := Sd17_0_oriP (Sd17_0_oriC zs)
theorem Sd17_0_ori_ok {u ys} (h : RunD dom_d17_0 Sd17_0_goalM u ys) : RunD dom_d17_0 Sd17_0_goalM u (Sd17_0_ori ys) :=
  pickMin_runD 0 (Sd17_0_oriC ys) (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h) Sd17_0_symsG (Sd17_0_oriC ys) (hk 0 (Sd17_0_oriC ys)) Sd17_0_symsG_ok (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h)
def Sd17_0_Z (s : Nat) := bar dom_d17_0 Sd17_0_goalM Sd17_0_pairsG Sd17_0_r1sG Sd17_0_r2sG Sd17_0_mpG Sd17_0_SD Sd17_0_SS Sd17_0_NN Sd17_0_htAt Sd17_0_idxH Sd17_0_ori 0 Sd17_0_pool6G Sd17_0_cutHitH s
theorem Sd17_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 0 i = true := by omega
theorem Sd17_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd17_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z3 : ∀ i, 0 ≤ i → i < 4 → Sd17_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 3) 4 0 = true)
theorem Sd17_0_z4_0 : span (Sd17_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd17_0_z4_1 : span (Sd17_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd17_0_z4_2 : span (Sd17_0_Z 4) 4 8 = true := by decide +kernel
theorem Sd17_0_z4_3 : span (Sd17_0_Z 4) 1 12 = true := by decide +kernel
theorem Sd17_0_z4 : ∀ i, 0 ≤ i → i < 13 → Sd17_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd17_0_z4_0 i (by omega) (by omega) else span_ok Sd17_0_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd17_0_z4_2 i (by omega) (by omega) else span_ok Sd17_0_z4_3 i (by omega) (by omega)))
theorem Sd17_0_z5_0 : span (Sd17_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_0_z5_1 : span (Sd17_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd17_0_z5_2 : span (Sd17_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd17_0_z5_3 : span (Sd17_0_Z 5) 1 12 = true := by decide +kernel
theorem Sd17_0_z5 : ∀ i, 0 ≤ i → i < 13 → Sd17_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd17_0_z5_0 i (by omega) (by omega) else span_ok Sd17_0_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd17_0_z5_2 i (by omega) (by omega) else span_ok Sd17_0_z5_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 6) 1 0 = true)
theorem Sd17_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_0_NN s, Sd17_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z6 i (Nat.zero_le i) hi
def Sd17_0_RootG (s : Nat) : Bool :=
  scr dom_d17_0 Sd17_0_goalM s Sd17_0_pool6G Sd17_0_xsM || Sd17_0_cutHit s (Sd17_0_ori Sd17_0_xsM) || found Sd17_0_SS Sd17_0_NN Sd17_0_idx s (Sd17_0_ori Sd17_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_rootChecked : span Sd17_0_RootG 3 4 = true := by decide +kernel
theorem Sd17_0_proper_failG : ∀ zs ∈ Sd17_0_xsM.sublists, zs ≠ Sd17_0_xsM → unorientedCov Sd17_0_pairsG zs = false := by decide +kernel
theorem Sd17_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_0 Sd17_0_goalM s Sd17_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_0_rootChecked s hmin (by omega)
  unfold Sd17_0_RootG at hr
  rw [scr_no Sd17_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_0_cutHit_sound hcut (Sd17_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_0_SD_eq (by decide +kernel) Sd17_0_ori_ok Sd17_0_cutHitH_sound Sd17_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_0_ori_ok h))
theorem Sd17_0_noCircuit : Lower dom_d17_0 roots_d17_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_0_proper_failG Sd17_0_noRunFull
theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 7 := Sd17_0_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 32, 48)] (by decide +kernel) (by decide +kernel) low_d17_0

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17294086455919964160 * 18446744073709551616 + 17294086455919964160), 7, 15)] (by decide +kernel) (by decide +kernel) low_d12_4

def dom_d52_4 : Nat := (61680 * 18446744073709551616 + 61680)
set_option maxRecDepth 100000 in
def roots_d52_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d52_4 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d52_4 : Lower dom_d44_4 roots_d44_4 (applyMoves isoMv_d52_4 goalT) 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d44_4
theorem low_d52_4 : Lower dom_d52_4 roots_d52_4 goalT 6 :=
  lower_iso isoMv_d52_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d52_4

def dom_d48_0 : Nat := (65535 * 18446744073709551616 + 65535)
set_option maxRecDepth 100000 in
def roots_d48_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d48_0 : Lower dom_d48_0 roots_d48_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((61680 * 18446744073709551616 + 61680), 65, 69)] (by decide +kernel) (by decide +kernel) low_d52_4

def dom_d20_4 : Nat := (264913582878960 * 18446744073709551616 + 264913582878960)
set_option maxRecDepth 100000 in
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((264913582817280 * 18446744073709551616 + 264913582817280), 4, 36)] (by decide +kernel) (by decide +kernel) low_d52_4

def dom_d50_2 : Nat := (52428 * 18446744073709551616 + 52428)
set_option maxRecDepth 100000 in
def roots_d50_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d50_2 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d50_2 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d50_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d50_2 : Lower dom_d50_2 roots_d50_2 goalT 4 :=
  lower_iso isoMv_d50_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d50_2

def dom_d18_2 : Nat := (225176545447116 * 18446744073709551616 + 225176545447116)
set_option maxRecDepth 100000 in
def roots_d18_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_2 : Lower dom_d18_2 roots_d18_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((225176545394688 * 18446744073709551616 + 225176545394688), 6, 38)] (by decide +kernel) (by decide +kernel) low_d50_2

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d19_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2863311530 * 18446744073709551616 + 2863311530), 31)]
theorem lowT_d19_1 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d19_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 4 :=
  lower_iso isoMv_d19_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d19_1

def dom_d18_0 : Nat := (56294136361779 * 18446744073709551616 + 56294136361779)
set_option maxRecDepth 100000 in
def roots_d18_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_0 : Lower dom_d18_0 roots_d18_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((37529424241186 * 18446744073709551616 + 37529424241186), 68, 69)] (by decide +kernel) (by decide +kernel) low_d19_1

def dom_d88_8 : Nat := 280375465148160
set_option maxRecDepth 100000 in
def roots_d88_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d88_8 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446744069414584320, 32)]
theorem lowT_d88_8 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d88_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d88_8 : Lower dom_d88_8 roots_d88_8 goalT 4 :=
  lower_iso isoMv_d88_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d88_8

def dom_d24_8 : Nat := (280375465148160 * 18446744073709551616 + 280375465148160)
set_option maxRecDepth 100000 in
def roots_d24_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_8 : Lower dom_d24_8 roots_d24_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((280375465148160 * 18446744073709551616 + 0), 8, 72)] (by decide +kernel) (by decide +kernel) low_d88_8

def dom_d82_2 : Nat := 225176545447116
set_option maxRecDepth 100000 in
def roots_d82_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d82_2 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]
theorem lowT_d82_2 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d82_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d82_2 : Lower dom_d82_2 roots_d82_2 goalT 4 :=
  lower_iso isoMv_d82_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d82_2

def dom_d16_0 : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
set_option maxRecDepth 100000 in
def roots_d16_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd16_0_pairsG : List (Nat × Nat) := [(3, 11), (4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 42), (10, 74), (12, 44), (12, 76), (13, 15), (13, 45), (13, 77), (14, 15), (14, 46), (14, 78), (32, 36), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (40, 42), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 69), (68, 70), (68, 76), (68, 100), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
set_option maxRecDepth 100000 in
def Sd16_0_r1sG : List Nat := [3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 13, 14, 14, 14, 32, 33, 34, 34, 35, 35, 40, 40, 40, 41, 41, 41, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 68, 96, 96, 97, 97, 98, 98, 99, 99]
set_option maxRecDepth 100000 in
def Sd16_0_r2sG : List Nat := [11, 36, 37, 69, 38, 70, 15, 39, 71, 72, 11, 73, 11, 42, 74, 44, 76, 15, 45, 77, 15, 46, 78, 36, 37, 38, 42, 39, 43, 42, 44, 104, 43, 45, 105, 72, 69, 73, 70, 74, 71, 75, 69, 70, 76, 100, 100, 104, 101, 105, 102, 106, 103, 107]
def Sd16_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd16_0_pool6G : List Nat := []
def Sd16_0_xsM : List Nat := roots_d16_0.map (· &&& dom_d16_0)
def Sd16_0_goalM : Nat := goalT &&& dom_d16_0
def Sd16_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 15
  | 7 => 12
  | 8 => 1
  | _ => 0
def Sd16_0_dictT : Nat → List Nat
  | 0 => [(187647121205930 * 18446744073709551616 + 187647121205930), (264913582878960 * 18446744073709551616 + 264913582878960), (280375465148160 * 18446744073709551616 + 280375465148160), (281470681795788 * 18446744073709551616 + 281470681743360), (281470681808895 * 18446744073709551616 + 225176545447116), (225176545447116 * 18446744073709551616 + 225176545447116), (281470681808640 * 18446744073709551616 + 281470681743360), (281470681808810 * 18446744073709551616 + 281470681787050), (281470681808895 * 18446744073709551616 + 0), 281470681808895, (56294136361779 * 18446744073709551616 + 56294136361779), (281470681743360 * 18446744073709551616 + 281470681743360), (262705969688302 * 18446744073709551616 + 187647121205930), (225176545447116 * 18446744073709551616 + 224300372118528), (280375465148160 * 18446744073709551616 + 224300372118528), (281105609588650 * 18446744073709551616 + 187647121205930), (280375465148160 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 280375465148160), (224300372118528 * 18446744073709551616 + 224300372118528), (281251638476748 * 18446744073709551616 + 281251638476748), (281251638476748 * 18446744073709551616 + 225176545447116), (1095216660735 * 18446744073709551616 + 1095216660735), (225176545447116 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 224300372118528)]
  | _ => []
def Sd16_0_wireAt (i : Nat) : Nat := (Sd16_0_dictT (i / 64)).getD (i % 64) 0
def Sd16_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 1, 2, 6, 7, 8]]
  | _ => []
def Sd16_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 5, 1, 2, 3, 8], [9, 10, 0, 1, 2, 11], [5, 12, 1, 2, 11, 8], [0, 13, 1, 2, 11, 8], [0, 5, 1, 2, 6, 8], [0, 5, 1, 14, 11, 8], [5, 1, 2, 15, 11, 8], [0, 5, 1, 16, 11, 17], [0, 18, 1, 19, 11, 8], [0, 1, 2, 20, 11, 8], [21, 10, 0, 1, 11, 8], [9, 21, 0, 5, 1, 11], [0, 5, 1, 14, 2, 11, 8], [0, 22, 1, 2, 11, 4], [0, 5, 1, 2, 11, 8, 23]]
  | _ => []
def Sd16_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 18, 5, 1, 2, 11, 8], [9, 0, 5, 1, 2, 11, 8], [21, 0, 5, 1, 2, 11, 8], [0, 5, 1, 2, 19, 11, 8], [0, 22, 5, 1, 2, 11, 8], [0, 5, 1, 16, 2, 11, 8], [10, 0, 5, 1, 2, 11, 8], [10, 0, 1, 2, 11, 8], [21, 0, 5, 1, 11, 8], [9, 0, 5, 1, 2, 11], [0, 5, 1, 2, 11, 8, 17], [0, 5, 1, 2, 11, 8, 4]]
  | _ => []
def Sd16_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 5, 1, 2, 11, 8]]
  | _ => []
def Sd16_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd16_0_stT_L5
  | 6 => Sd16_0_stT_L6
  | 7 => Sd16_0_stT_L7
  | 8 => Sd16_0_stT_L8
  | _ => fun _ => []
def Sd16_0_SS (s j : Nat) : List Nat := ((Sd16_0_stT s (j / 64)).getD (j % 64) []).map Sd16_0_wireAt
def Sd16_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w))
theorem Sd16_0_SD_eq (s j : Nat) :
    Sd16_0_SD s j = (Sd16_0_SS s j).map (fun w => (w, projBit Sd16_0_r1sG w, projBit Sd16_0_r2sG w)) := rfl
def Sd16_0_htAt (s i : Nat) : Nat := hk 0 (Sd16_0_SS s i)
def Sd16_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 23
  | 7 => 19
  | 8 => 2
  | _ => 1
def Sd16_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2]
  | _ => []
def Sd16_0_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12]
  | _ => []
def Sd16_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 4, 5, 6, 8, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 12, 12]
  | _ => []
def Sd16_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd16_0_btT : Nat → Nat → List Nat
  | 5 => Sd16_0_btT_L5
  | 6 => Sd16_0_btT_L6
  | 7 => Sd16_0_btT_L7
  | 8 => Sd16_0_btT_L8
  | _ => fun _ => []
def Sd16_0_btAt (s b : Nat) : Nat := (Sd16_0_btT s (b / 64)).getD (b % 64) 0
def Sd16_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd16_0_htAt s) (Sd16_0_NN s) h1 4 (Sd16_0_btAt s (h1 % Sd16_0_BM s))
def Sd16_0_idx (s : Nat) (zs : List Nat) : Nat := Sd16_0_idxH s (hk 0 zs)
def Sd16_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(856323, 0), (8, 0), (1104701031168, 0), (3, 0), (6, 0), (1347437057, 0), (1347469825, 0), (4, 0), (1078985216, 0), (1095778817, 0), (827081217, 0), (1112572416, 0), (2, 0), (5, 0), (0, 0), (1376784896, 0), (1364247041, 0), (1376801282, 0), (1393578497, 0), (558383618, 0), (1129366017, 0), (1112572418, 0), (1360056833, 0), (1097985, 0), (1069313, 0), (57601, 0), (524544, 0), (1, 0), (7, 0), (8448, 0), (24833, 0), (73984, 0), (73985, 0), (545026, 0), (73986, 0), (540930, 0), (24834, 0), (807169, 0), (41216, 0), (1085696, 0), (528640, 0), (1065217, 0), (41218, 0), (1102081, 0), (1081602, 0), (1048832, 0), (1052928, 0), (1081600, 0), (803073, 0), (1069314, 0), (1085698, 0), (1065218, 0)]
  | _ => []
def Sd16_0_CM : Nat → Nat
  | 4 => 2
  | 5 => 23
  | 6 => 69
  | 7 => 17
  | _ => 1
def Sd16_0_cpT_L4 : Nat → List Nat
  | 0 => [26161744379904, 71862742548481, 126080170196994]
  | _ => []
def Sd16_0_cpT_L5 : Nat → List Nat
  | 0 => [3826059706372, 6102470033423, 8153652068370, 7823877275665, 12026871545863, 5387230511108, 12071096745988, 6709698428932, 9689250136067, 10673750802441, 3600043540491, 7677519462403, 6034256625678, 3530847617031, 4596810711053, 7654708740112, 8989900275731, 732911566849, 2162321784839, 4853315534855, 3484789702663, 9190306807811, 455544733699, 515667066884, 2808414404616, 3043647094793, 4320596852748, 6357898100739, 1891909632006, 6185969713166, 12215900897302, 1760245972996, 9878279487506, 4074135289856, 7777436565508, 10278313066513, 1794380267524, 10999008591890, 12184010162197, 5460055752708, 11182980726804, 12076383993863, 1425207459845, 3516438085642, 9379336159248]
  | _ => []
def Sd16_0_cpT_L6 : Nat → List Nat
  | 0 => [2124437651459, 3325123821572, 3676701458446, 577645248542, 624026189851, 2600874410031, 3857012424728, 1823965249578, 1452985155622, 2046588813326, 2739382386736, 3990356951089, 2510490763294, 3892255391795, 511770165276, 2038110289964, 2093824409612, 2270596694023, 3390464983079, 1197576093724, 3030988488718, 3282136596504, 3722720706573, 3868913106988, 992462635022, 3391515787276, 3535236628503, 1726261559323, 1979614953498, 3255222337577, 2764198117403, 824088657927, 2061989904398, 3046859210801, 151241293848, 1575218315276, 3355169062943, 751581921283, 1115851653134, 3189950054404, 3714593193997, 3429001723950, 105376186391, 2960360800279, 3572744454180, 1498333380647, 1869847199758, 501721858075, 1171995164675, 3221916614693, 1790495162372, 361733423107, 1573158649896, 3503450947634, 866741780487, 1188213686308, 2006665920536, 2458676166668, 980798144525, 2105761660966, 3156731428868, 3151338537002, 2876630040579, 3036906520610]
  | 1 => [3238218104880, 1798313279495, 3244286214157, 1819308589070, 3371562631203, 802979184652, 1697103478791, 3611794473008, 3888677978155, 1096186068999, 3402269851655, 1627594948612, 1838763212843, 3949487063052, 1130964320283, 882415239171, 3123425705987, 3415996956707, 2168771444761, 1719242719273, 1843905953795, 2482771853342, 389343084570, 2889498886174, 1739577819149, 2224345645101, 2854818283564, 3978314121228, 2956583960580, 1078225469452, 3785445015581, 738295087135, 1390667235365, 1707432869919, 983357980707, 3778601484334, 1157927206915, 974174945314, 1813626880007, 394325000196, 2015411830816, 2553316245518, 366549205017, 2537937108999, 773276237849, 1221511479310, 2598409207854, 2961447190535, 3789368131597, 1189385535515, 514635399197, 801304870944, 1809119576076, 1765436686374, 3569207738397, 4058812841988, 3821007929347, 957860216865, 2504631386125, 2553279086619, 2719032999939, 2781324705819, 3990876454924, 3628999835662]
  | 2 => [517093195803, 2268733112352, 3139607068684, 2191763111961, 2675460145184, 1998887190542, 2267384315911, 2432439156739]
  | _ => []
def Sd16_0_cpT_L7 : Nat → List Nat
  | 0 => [1032304721932, 8369253187598, 9120312786958, 11190204956686, 1843266256923, 11383817175054, 5669272354830, 3546660667406, 1719782342668, 5095703248910, 6974165549083, 4501839609868, 6519650975771, 9728144900123, 5001889906715, 11171246309388, 16340166180876, 12556579110926, 2569613148187, 3732442841102, 8210724683803, 7852907167771, 7855444328460, 14813786931212, 8431386558478, 9885288824846, 15242165288987, 757873246235, 8624998776859, 10147038953486, 5506013659148, 10690496102414]
  | _ => []
def Sd16_0_cpT : Nat → Nat → List Nat
  | 4 => Sd16_0_cpT_L4
  | 5 => Sd16_0_cpT_L5
  | 6 => Sd16_0_cpT_L6
  | 7 => Sd16_0_cpT_L7
  | _ => fun _ => []
def Sd16_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 3]
  | _ => []
def Sd16_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 7, 10, 12, 13, 17, 20, 21, 22, 26, 28, 28, 31, 32, 33, 34, 36, 39, 41, 42, 45]
  | _ => []
def Sd16_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 7, 8, 12, 14, 15, 15, 16, 19, 22, 24, 27, 30, 31, 34, 37, 39, 41, 42, 45, 47, 47, 50, 51, 54, 58, 61, 62, 65, 67, 69, 73, 73, 75, 78, 79, 81, 82, 83, 84, 86, 88, 92, 93, 94, 95, 98, 100, 101, 101, 103, 103, 106, 108, 111, 113, 114, 114, 117, 119, 120, 121, 121]
  | 1 => [127, 128, 131, 133, 135, 136]
  | _ => []
def Sd16_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 4, 6, 7, 7, 8, 8, 11, 14, 17, 18, 21, 24, 27, 30, 32]
  | _ => []
def Sd16_0_cbT : Nat → Nat → List Nat
  | 4 => Sd16_0_cbT_L4
  | 5 => Sd16_0_cbT_L5
  | 6 => Sd16_0_cbT_L6
  | 7 => Sd16_0_cbT_L7
  | _ => fun _ => []
def Sd16_0_cbAt (s b : Nat) : Nat := (Sd16_0_cbT s (b / 64)).getD (b % 64) 0
def Sd16_0_cpAt (s i : Nat) : Nat := (Sd16_0_cpT s (i / 64)).getD (i % 64) 0
def Sd16_0_cvAt (k : Nat) : Nat :=
  let e := (Sd16_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 1 => checkCutEntry dom_d48_0 roots_d48_0 7 s ws hint
  | 2 => checkCutEntry dom_d20_4 roots_d20_4 7 s ws hint
  | 3 => checkCutEntry dom_d18_2 roots_d18_2 5 s ws hint
  | 4 => checkCutEntry dom_d18_0 roots_d18_0 5 s ws hint
  | 5 => checkCutEntry dom_d24_8 roots_d24_8 5 s ws hint
  | 6 => checkCutEntry dom_d82_2 roots_d82_2 4 s ws hint
  | 7 => checkCutEntry dom_d88_8 roots_d88_8 4 s ws hint
  | 8 => checkCutEntry dom_d19_1 roots_d19_1 4 s ws hint
  | _ => false
def Sd16_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd16_0_cpAt s) (fun k => Sd16_0_checkCutByIdx s ws (Sd16_0_cvAt k)) (h1 / Sd16_0_CM s) 12
    (Sd16_0_cbAt s (h1 % Sd16_0_CM s)) (Sd16_0_cbAt s (h1 % Sd16_0_CM s + 1))
def Sd16_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd16_0_cutHitH s (hk 0 ws) ws
theorem Sd16_0_cutHitH_sound {u ys} (h : Sd16_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d16_0 Sd16_0_goalM u ys := by
  unfold Sd16_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd16_0_checkCutByIdx u ys (Sd16_0_cvAt k) = true := hk1
  unfold Sd16_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d88_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · contradiction
theorem Sd16_0_cutHit_sound {u ys} (h : Sd16_0_cutHit u ys = true) : ¬ RunD dom_d16_0 Sd16_0_goalM u ys := Sd16_0_cutHitH_sound h
def Sd16_0_symsG : List (List (Nat × Nat)) := []
theorem Sd16_0_symsG_ok : Sd16_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d16_0 == dom_d16_0) && (applyMoves ms Sd16_0_goalM == Sd16_0_goalM)) = true := by decide +kernel
def Sd16_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd16_0_xsG : List Nat := []
def Sd16_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd16_0_symsG cz (hk 0 cz)
def Sd16_0_oriC (zs : List Nat) : List Nat := capply dom_d16_0 Sd16_0_goalM (csel (ckeys Sd16_0_xsG Sd16_0_goalM zs) Sd16_0_netG) zs
def Sd16_0_ori (zs : List Nat) : List Nat := Sd16_0_oriP (Sd16_0_oriC zs)
theorem Sd16_0_ori_ok {u ys} (h : RunD dom_d16_0 Sd16_0_goalM u ys) : RunD dom_d16_0 Sd16_0_goalM u (Sd16_0_ori ys) :=
  pickMin_runD 0 (Sd16_0_oriC ys) (capply_runD (csel (ckeys Sd16_0_xsG Sd16_0_goalM ys) Sd16_0_netG) ys h) Sd16_0_symsG (Sd16_0_oriC ys) (hk 0 (Sd16_0_oriC ys)) Sd16_0_symsG_ok (capply_runD (csel (ckeys Sd16_0_xsG Sd16_0_goalM ys) Sd16_0_netG) ys h)
def Sd16_0_Z (s : Nat) := bar dom_d16_0 Sd16_0_goalM Sd16_0_pairsG Sd16_0_r1sG Sd16_0_r2sG Sd16_0_mpG Sd16_0_SD Sd16_0_SS Sd16_0_NN Sd16_0_htAt Sd16_0_idxH Sd16_0_ori 0 Sd16_0_pool6G Sd16_0_cutHitH s
theorem Sd16_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 0 i = true := by omega
theorem Sd16_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 1 i = true := by omega
theorem Sd16_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 2 i = true := by omega
theorem Sd16_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 3 i = true := by omega
theorem Sd16_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd16_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd16_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 5) 2 0 = true)
theorem Sd16_0_z6_0 : span (Sd16_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd16_0_z6_1 : span (Sd16_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd16_0_z6_2 : span (Sd16_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd16_0_z6_3 : span (Sd16_0_Z 6) 3 12 = true := by decide +kernel
theorem Sd16_0_z6 : ∀ i, 0 ≤ i → i < 15 → Sd16_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd16_0_z6_0 i (by omega) (by omega) else span_ok Sd16_0_z6_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd16_0_z6_2 i (by omega) (by omega) else span_ok Sd16_0_z6_3 i (by omega) (by omega)))
theorem Sd16_0_z7_0 : span (Sd16_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd16_0_z7_1 : span (Sd16_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd16_0_z7_2 : span (Sd16_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd16_0_z7 : ∀ i, 0 ≤ i → i < 12 → Sd16_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd16_0_z7_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd16_0_z7_1 i (by omega) (by omega) else span_ok Sd16_0_z7_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd16_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd16_0_Z 8) 1 0 = true)
theorem Sd16_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd16_0_NN s, Sd16_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_0_z8 i (Nat.zero_le i) hi
def Sd16_0_RootG (s : Nat) : Bool :=
  scr dom_d16_0 Sd16_0_goalM s Sd16_0_pool6G Sd16_0_xsM || Sd16_0_cutHit s (Sd16_0_ori Sd16_0_xsM) || found Sd16_0_SS Sd16_0_NN Sd16_0_idx s (Sd16_0_ori Sd16_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_0_rootChecked : span Sd16_0_RootG 4 5 = true := by decide +kernel
theorem Sd16_0_proper_failG : ∀ zs ∈ Sd16_0_xsM.sublists, zs ≠ Sd16_0_xsM → unorientedCov Sd16_0_pairsG zs = false := by decide +kernel
theorem Sd16_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d16_0 Sd16_0_goalM s Sd16_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_0_rootChecked s hmin (by omega)
  unfold Sd16_0_RootG at hr
  rw [scr_no Sd16_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_0_cutHit_sound hcut (Sd16_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_0_SD_eq (by decide +kernel) Sd16_0_ori_ok Sd16_0_cutHitH_sound Sd16_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_0_ori_ok h))
theorem Sd16_0_noCircuit : Lower dom_d16_0 roots_d16_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd16_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd16_0_proper_failG Sd16_0_noRunFull
theorem low_d16_0 : Lower dom_d16_0 roots_d16_0 goalT 9 := Sd16_0_noCircuit

def dom_d36_4 : Nat := (4042322160 * 18446744073709551616 + 4042322160)
set_option maxRecDepth 100000 in
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4026593280 * 18446744073709551616 + 4026593280), 7, 15)] (by decide +kernel) (by decide +kernel) low_d44_4

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4042322160 * 18446744073709551616 + 4042322160), 65, 69)] (by decide +kernel) (by decide +kernel) low_d36_4

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((4042322160 * 18446744073709551616 + 4042322160), 28), (18446462603027742720, 48)]
theorem lowT_d7_1 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d7_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 4 :=
  lower_iso isoMv_d7_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_1

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 33, 37)] (by decide +kernel) (by decide +kernel) low_d7_1

def dom_d69_1 : Nat := 723401728380766730
set_option maxRecDepth 100000 in
def roots_d69_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d69_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), (12297829382473034410, 63), ((2863311530 * 18446744073709551616 + 2863311530), 31), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)]
theorem lowT_d69_1 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d69_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d69_1 : Lower dom_d69_1 roots_d69_1 goalT 4 :=
  lower_iso isoMv_d69_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d69_1

def dom_d65_1 : Nat := 12297829382473034410
set_option maxRecDepth 100000 in
def roots_d65_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_1 : Lower dom_d65_1 roots_d65_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(11574427654092267680, 33, 37)] (by decide +kernel) (by decide +kernel) low_d69_1

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (5, 37), (5, 69), (7, 15), (7, 23), (7, 39), (7, 71), (9, 11), (9, 73), (13, 15), (13, 45), (13, 77), (17, 19), (17, 49), (17, 81), (21, 23), (21, 53), (21, 85), (25, 27), (25, 57), (25, 89), (29, 31), (29, 61), (29, 93), (33, 37), (33, 49), (35, 39), (35, 43), (35, 51), (41, 43), (41, 45), (41, 57), (41, 105), (65, 69), (65, 73), (65, 81), (67, 71), (67, 75), (67, 83), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [3, 3, 5, 5, 7, 7, 7, 7, 9, 9, 13, 13, 13, 17, 17, 17, 21, 21, 21, 25, 25, 25, 29, 29, 29, 33, 33, 35, 35, 35, 41, 41, 41, 41, 65, 65, 65, 67, 67, 67, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [11, 19, 37, 69, 15, 23, 39, 71, 11, 73, 15, 45, 77, 19, 49, 81, 23, 53, 85, 27, 57, 89, 31, 61, 93, 37, 49, 39, 43, 51, 43, 45, 57, 105, 69, 73, 81, 71, 75, 83, 101, 105, 113, 103, 107, 115]
def Sd1_1_mpG : Nat := 2 ^ 46 - 1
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
  | 0 => [(0, 0), (1, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 5 => 2
  | _ => 1
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [34376441397249, 29574043598848]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 5 => Sd1_1_cpT_L5
  | _ => fun _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2]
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
  | 1 => checkCutEntry dom_d65_1 roots_d65_1 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_1 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18446462603027742720, 48)], [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28), (18446462603027742720, 48)], [((3435973836 * 18446744073709551616 + 3435973836), 30), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]]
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

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_0 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]
theorem lowT_d7_0 : Lower dom_d11_0 roots_d11_0 (applyMoves isoMv_d7_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d11_0
theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 4 :=
  lower_iso isoMv_d7_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_0

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 1157442765409226768), 32, 36)] (by decide +kernel) (by decide +kernel) low_d7_0

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_0_pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 36), (32, 48), (33, 37), (33, 49), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (68, 69), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
set_option maxRecDepth 100000 in
def Sd2_0_r1sG : List Nat := [4, 5, 5, 8, 9, 12, 12, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 32, 33, 33, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 65, 68, 68, 68, 68, 96, 96, 96, 97, 97, 97]
set_option maxRecDepth 100000 in
def Sd2_0_r2sG : List Nat := [36, 37, 69, 72, 73, 44, 76, 45, 77, 48, 80, 49, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 36, 48, 37, 49, 44, 56, 104, 45, 57, 105, 72, 80, 69, 73, 81, 69, 76, 84, 100, 100, 104, 112, 101, 105, 113]
def Sd2_0_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd2_0_pool6G : List Nat := []
def Sd2_0_xsM : List Nat := roots_d2_0.map (· &&& dom_d2_0)
def Sd2_0_goalM : Nat := goalT &&& dom_d2_0
def Sd2_0_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd2_0_dictT : Nat → List Nat
  | 0 => [(2459565876494606882 * 18446744073709551616 + 2459565876494606882), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (3689292520605548544 * 18446744073709551616 + 3689292520605548544), (3689348813882916864 * 18446744073709551616 + 3689348813882916864), (3689348814741910323 * 18446744073709551616 + 0)]
  | _ => []
def Sd2_0_wireAt (i : Nat) : Nat := (Sd2_0_dictT (i / 64)).getD (i % 64) 0
def Sd2_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd2_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd2_0_stT_L6
  | _ => fun _ => []
def Sd2_0_SS (s j : Nat) : List Nat := ((Sd2_0_stT s (j / 64)).getD (j % 64) []).map Sd2_0_wireAt
def Sd2_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w))
theorem Sd2_0_SD_eq (s j : Nat) :
    Sd2_0_SD s j = (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w)) := rfl
def Sd2_0_htAt (s i : Nat) : Nat := hk 0 (Sd2_0_SS s i)
def Sd2_0_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd2_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd2_0_btT : Nat → Nat → List Nat
  | 6 => Sd2_0_btT_L6
  | _ => fun _ => []
def Sd2_0_btAt (s b : Nat) : Nat := (Sd2_0_btT s (b / 64)).getD (b % 64) 0
def Sd2_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd2_0_htAt s) (Sd2_0_NN s) h1 4 (Sd2_0_btAt s (h1 % Sd2_0_BM s))
def Sd2_0_idx (s : Nat) (zs : List Nat) : Nat := Sd2_0_idxH s (hk 0 zs)
def Sd2_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd2_0_CM : Nat → Nat
  | 5 => 5
  | _ => 1
def Sd2_0_cpT_L5 : Nat → List Nat
  | 0 => [20303656189955, 30877722542082, 7229962584065, 43073563656195, 4754631491585, 25330572984321, 37510142230531, 927492014080, 19653879857154]
  | _ => []
def Sd2_0_cpT : Nat → Nat → List Nat
  | 5 => Sd2_0_cpT_L5
  | _ => fun _ => []
def Sd2_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7, 9]
  | _ => []
def Sd2_0_cbT : Nat → Nat → List Nat
  | 5 => Sd2_0_cbT_L5
  | _ => fun _ => []
def Sd2_0_cbAt (s b : Nat) : Nat := (Sd2_0_cbT s (b / 64)).getD (b % 64) 0
def Sd2_0_cpAt (s i : Nat) : Nat := (Sd2_0_cpT s (i / 64)).getD (i % 64) 0
def Sd2_0_cvAt (k : Nat) : Nat :=
  let e := (Sd2_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 5 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 2 => checkCutEntry dom_d18_0 roots_d18_0 5 s ws hint
  | 3 => checkCutEntry dom_d10_0 roots_d10_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_0 _ hc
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
theorem Sd2_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 1 0 = true)
theorem Sd2_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd2_0_NN s, Sd2_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z6 i (Nat.zero_le i) hi
def Sd2_0_RootG (s : Nat) : Bool :=
  scr dom_d2_0 Sd2_0_goalM s Sd2_0_pool6G Sd2_0_xsM || Sd2_0_cutHit s (Sd2_0_ori Sd2_0_xsM) || found Sd2_0_SS Sd2_0_NN Sd2_0_idx s (Sd2_0_ori Sd2_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_rootChecked : span Sd2_0_RootG 2 5 = true := by decide +kernel
theorem Sd2_0_proper_failG : ∀ zs ∈ Sd2_0_xsM.sublists, zs ≠ Sd2_0_xsM → unorientedCov Sd2_0_pairsG zs = false := by decide +kernel
theorem Sd2_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d2_0 Sd2_0_goalM s Sd2_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_0_rootChecked s hmin (by omega)
  unfold Sd2_0_RootG at hr
  rw [scr_no Sd2_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_0_cutHit_sound hcut (Sd2_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_0_SD_eq (by decide +kernel) Sd2_0_ori_ok Sd2_0_cutHitH_sound Sd2_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_0_ori_ok h))
theorem Sd2_0_noCircuit : Lower dom_d2_0 roots_d2_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd2_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd2_0_proper_failG Sd2_0_noRunFull
theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 7 := Sd2_0_noCircuit

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14699973487531969536 * 18446744073709551616 + 14699973487531969536), 3, 11)] (by decide +kernel) (by decide +kernel) low_d10_2

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691352306692 * 18446744073709551616 + 289360691352306692), 40, 42)] (by decide +kernel) (by decide +kernel) low_d7_0

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 578721382704613384), 9, 11)] (by decide +kernel) (by decide +kernel) low_d7_1

def dom_d68_0 : Nat := 1085102592571150095
set_option maxRecDepth 100000 in
def roots_d68_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_0 : Lower dom_d68_0 roots_d68_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(723401728380766730, 10, 11)] (by decide +kernel) (by decide +kernel) low_d69_1

def dom_d76_8 : Nat := 1080880403494997760
set_option maxRecDepth 100000 in
def roots_d76_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d76_8 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446744069414584320, 32)]
theorem lowT_d76_8 : Lower dom_d42_2 roots_d42_2 (applyMoves isoMv_d76_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d42_2
theorem low_d76_8 : Lower dom_d76_8 roots_d76_8 goalT 4 :=
  lower_iso isoMv_d76_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d76_8

def dom_d12_8 : Nat := (1080880403494997760 * 18446744073709551616 + 1080880403494997760)
set_option maxRecDepth 100000 in
def roots_d12_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_8 : Lower dom_d12_8 roots_d12_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1080880403494997760 * 18446744073709551616 + 0), 8, 72)] (by decide +kernel) (by decide +kernel) low_d76_8

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_0_pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (8, 72), (9, 11), (9, 73), (10, 11), (10, 42), (10, 74), (16, 48), (16, 80), (17, 19), (17, 49), (17, 81), (18, 19), (18, 50), (18, 82), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (32, 48), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd4_0_r1sG : List Nat := [3, 3, 8, 9, 9, 10, 10, 10, 16, 16, 17, 17, 17, 18, 18, 18, 24, 24, 25, 25, 25, 26, 26, 26, 32, 33, 34, 34, 35, 35, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 66, 66, 67, 67, 96, 96, 97, 97, 98, 98, 99, 99]
set_option maxRecDepth 100000 in
def Sd4_0_r2sG : List Nat := [11, 19, 72, 11, 73, 11, 42, 74, 48, 80, 19, 49, 81, 19, 50, 82, 56, 88, 27, 57, 89, 27, 58, 90, 48, 49, 42, 50, 43, 51, 42, 56, 104, 43, 57, 105, 72, 80, 73, 81, 74, 82, 75, 83, 104, 112, 105, 113, 106, 114, 107, 115]
def Sd4_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd4_0_pool6G : List Nat := []
def Sd4_0_xsM : List Nat := roots_d4_0.map (· &&& dom_d4_0)
def Sd4_0_goalM : Nat := goalT &&& dom_d4_0
def Sd4_0_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd4_0_dictT : Nat → List Nat
  | 0 => [(723401728380766730 * 18446744073709551616 + 723401728380766730), (868082074056920076 * 18446744073709551616 + 868082074056920076), (1080880403494997760 * 18446744073709551616 + 1080880403494997760), (1085086035472220160 * 18446744073709551616 + 1085086035472220160), (1085102592318504960 * 18446744073709551616 + 1085102592318504960), (1085102592571150095 * 18446744073709551616 + 0)]
  | _ => []
def Sd4_0_wireAt (i : Nat) : Nat := (Sd4_0_dictT (i / 64)).getD (i % 64) 0
def Sd4_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd4_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd4_0_stT_L6
  | _ => fun _ => []
def Sd4_0_SS (s j : Nat) : List Nat := ((Sd4_0_stT s (j / 64)).getD (j % 64) []).map Sd4_0_wireAt
def Sd4_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w))
theorem Sd4_0_SD_eq (s j : Nat) :
    Sd4_0_SD s j = (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w)) := rfl
def Sd4_0_htAt (s i : Nat) : Nat := hk 0 (Sd4_0_SS s i)
def Sd4_0_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd4_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_btT : Nat → Nat → List Nat
  | 6 => Sd4_0_btT_L6
  | _ => fun _ => []
def Sd4_0_btAt (s b : Nat) : Nat := (Sd4_0_btT s (b / 64)).getD (b % 64) 0
def Sd4_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_0_htAt s) (Sd4_0_NN s) h1 4 (Sd4_0_btAt s (h1 % Sd4_0_BM s))
def Sd4_0_idx (s : Nat) (zs : List Nat) : Nat := Sd4_0_idxH s (hk 0 zs)
def Sd4_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (3, 0), (0, 0), (1, 0)]
  | _ => []
def Sd4_0_CM : Nat → Nat
  | 5 => 4
  | _ => 1
def Sd4_0_cpT_L5 : Nat → List Nat
  | 0 => [26617157648386, 57908573831171, 68125360848896, 14658606530561, 31782077136899, 52743359889410, 1168350838784]
  | _ => []
def Sd4_0_cpT : Nat → Nat → List Nat
  | 5 => Sd4_0_cpT_L5
  | _ => fun _ => []
def Sd4_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 7]
  | _ => []
def Sd4_0_cbT : Nat → Nat → List Nat
  | 5 => Sd4_0_cbT_L5
  | _ => fun _ => []
def Sd4_0_cbAt (s b : Nat) : Nat := (Sd4_0_cbT s (b / 64)).getD (b % 64) 0
def Sd4_0_cpAt (s i : Nat) : Nat := (Sd4_0_cpT s (i / 64)).getD (i % 64) 0
def Sd4_0_cvAt (k : Nat) : Nat :=
  let e := (Sd4_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_0 roots_d5_0 5 s ws hint
  | 1 => checkCutEntry dom_d5_1 roots_d5_1 5 s ws hint
  | 2 => checkCutEntry dom_d68_0 roots_d68_0 5 s ws hint
  | 3 => checkCutEntry dom_d12_8 roots_d12_8 5 s ws hint
  | _ => false
def Sd4_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd4_0_cpAt s) (fun k => Sd4_0_checkCutByIdx s ws (Sd4_0_cvAt k)) (h1 / Sd4_0_CM s) 12
    (Sd4_0_cbAt s (h1 % Sd4_0_CM s)) (Sd4_0_cbAt s (h1 % Sd4_0_CM s + 1))
def Sd4_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_0_cutHitH s (hk 0 ws) ws
theorem Sd4_0_cutHitH_sound {u ys} (h : Sd4_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := by
  unfold Sd4_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd4_0_checkCutByIdx u ys (Sd4_0_cvAt k) = true := hk1
  unfold Sd4_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_8 _ hc
  · contradiction
theorem Sd4_0_cutHit_sound {u ys} (h : Sd4_0_cutHit u ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := Sd4_0_cutHitH_sound h
def Sd4_0_symsG : List (List (Nat × Nat)) := []
theorem Sd4_0_symsG_ok : Sd4_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_0 == dom_d4_0) && (applyMoves ms Sd4_0_goalM == Sd4_0_goalM)) = true := by decide +kernel
def Sd4_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd4_0_xsG : List Nat := []
def Sd4_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd4_0_symsG cz (hk 0 cz)
def Sd4_0_oriC (zs : List Nat) : List Nat := capply dom_d4_0 Sd4_0_goalM (csel (ckeys Sd4_0_xsG Sd4_0_goalM zs) Sd4_0_netG) zs
def Sd4_0_ori (zs : List Nat) : List Nat := Sd4_0_oriP (Sd4_0_oriC zs)
theorem Sd4_0_ori_ok {u ys} (h : RunD dom_d4_0 Sd4_0_goalM u ys) : RunD dom_d4_0 Sd4_0_goalM u (Sd4_0_ori ys) :=
  pickMin_runD 0 (Sd4_0_oriC ys) (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h) Sd4_0_symsG (Sd4_0_oriC ys) (hk 0 (Sd4_0_oriC ys)) Sd4_0_symsG_ok (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h)
def Sd4_0_Z (s : Nat) := bar dom_d4_0 Sd4_0_goalM Sd4_0_pairsG Sd4_0_r1sG Sd4_0_r2sG Sd4_0_mpG Sd4_0_SD Sd4_0_SS Sd4_0_NN Sd4_0_htAt Sd4_0_idxH Sd4_0_ori 0 Sd4_0_pool6G Sd4_0_cutHitH s
theorem Sd4_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 0 i = true := by omega
theorem Sd4_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 1 i = true := by omega
theorem Sd4_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 2 i = true := by omega
theorem Sd4_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 3 i = true := by omega
theorem Sd4_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 4 i = true := by omega
theorem Sd4_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd4_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 6) 1 0 = true)
theorem Sd4_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd4_0_NN s, Sd4_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z6 i (Nat.zero_le i) hi
def Sd4_0_RootG (s : Nat) : Bool :=
  scr dom_d4_0 Sd4_0_goalM s Sd4_0_pool6G Sd4_0_xsM || Sd4_0_cutHit s (Sd4_0_ori Sd4_0_xsM) || found Sd4_0_SS Sd4_0_NN Sd4_0_idx s (Sd4_0_ori Sd4_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_rootChecked : span Sd4_0_RootG 2 5 = true := by decide +kernel
theorem Sd4_0_proper_failG : ∀ zs ∈ Sd4_0_xsM.sublists, zs ≠ Sd4_0_xsM → unorientedCov Sd4_0_pairsG zs = false := by decide +kernel
theorem Sd4_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_0 Sd4_0_goalM s Sd4_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_0_rootChecked s hmin (by omega)
  unfold Sd4_0_RootG at hr
  rw [scr_no Sd4_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_0_cutHit_sound hcut (Sd4_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_0_SD_eq (by decide +kernel) Sd4_0_ori_ok Sd4_0_cutHitH_sound Sd4_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_0_ori_ok h))
theorem Sd4_0_noCircuit : Lower dom_d4_0 roots_d4_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd4_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_0_proper_failG Sd4_0_noRunFull
theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 7 := Sd4_0_noCircuit

def dom_d66_2 : Nat := 14757395258967641292
set_option maxRecDepth 100000 in
def roots_d66_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_2 : Lower dom_d66_2 roots_d66_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(14699973487531969536, 3, 11)] (by decide +kernel) (by decide +kernel) low_d74_2

def dom_d80_0 : Nat := 281470681808895
set_option maxRecDepth 100000 in
def roots_d80_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d80_0 : Lower dom_d80_0 roots_d80_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(225176545447116, 9, 11)] (by decide +kernel) (by decide +kernel) low_d82_2

def dom_d64_0 : Nat := 18446744073709551615
set_option maxRecDepth 100000 in
def roots_d64_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_0_pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (4, 36), (5, 37), (6, 38), (7, 15), (7, 23), (7, 39), (9, 11), (10, 11), (10, 42), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (16, 48), (17, 19), (17, 49), (18, 19), (18, 50), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
set_option maxRecDepth 100000 in
def Sd64_0_r1sG : List Nat := [3, 3, 4, 5, 6, 7, 7, 7, 9, 10, 10, 12, 13, 13, 14, 14, 16, 17, 17, 18, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41]
set_option maxRecDepth 100000 in
def Sd64_0_r2sG : List Nat := [11, 19, 36, 37, 38, 15, 23, 39, 11, 11, 42, 44, 15, 45, 15, 46, 48, 19, 49, 19, 50, 52, 23, 53, 23, 54, 56, 27, 57, 27, 58, 60, 31, 61, 31, 62, 36, 48, 37, 49, 38, 42, 50, 39, 43, 51, 42, 44, 56, 43, 45, 57]
def Sd64_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd64_0_pool6G : List Nat := []
def Sd64_0_xsM : List Nat := roots_d64_0.map (· &&& dom_d64_0)
def Sd64_0_goalM : Nat := goalT &&& dom_d64_0
def Sd64_0_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd64_0_dictT : Nat → List Nat
  | 0 => [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
  | _ => []
def Sd64_0_wireAt (i : Nat) : Nat := (Sd64_0_dictT (i / 64)).getD (i % 64) 0
def Sd64_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd64_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd64_0_stT_L6
  | _ => fun _ => []
def Sd64_0_SS (s j : Nat) : List Nat := ((Sd64_0_stT s (j / 64)).getD (j % 64) []).map Sd64_0_wireAt
def Sd64_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w))
theorem Sd64_0_SD_eq (s j : Nat) :
    Sd64_0_SD s j = (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w)) := rfl
def Sd64_0_htAt (s i : Nat) : Nat := hk 0 (Sd64_0_SS s i)
def Sd64_0_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd64_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_0_btT : Nat → Nat → List Nat
  | 6 => Sd64_0_btT_L6
  | _ => fun _ => []
def Sd64_0_btAt (s b : Nat) : Nat := (Sd64_0_btT s (b / 64)).getD (b % 64) 0
def Sd64_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd64_0_htAt s) (Sd64_0_NN s) h1 4 (Sd64_0_btAt s (h1 % Sd64_0_BM s))
def Sd64_0_idx (s : Nat) (zs : List Nat) : Nat := Sd64_0_idxH s (hk 0 zs)
def Sd64_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0), (3, 0)]
  | _ => []
def Sd64_0_CM : Nat → Nat
  | 5 => 4
  | _ => 1
def Sd64_0_cpT_L5 : Nat → List Nat
  | 0 => [1484843450368, 29017129484290, 24011734319105, 28986934493184, 41172984266755, 64013144686593, 24868246126594]
  | _ => []
def Sd64_0_cpT : Nat → Nat → List Nat
  | 5 => Sd64_0_cpT_L5
  | _ => fun _ => []
def Sd64_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 6, 7]
  | _ => []
def Sd64_0_cbT : Nat → Nat → List Nat
  | 5 => Sd64_0_cbT_L5
  | _ => fun _ => []
def Sd64_0_cbAt (s b : Nat) : Nat := (Sd64_0_cbT s (b / 64)).getD (b % 64) 0
def Sd64_0_cpAt (s i : Nat) : Nat := (Sd64_0_cpT s (i / 64)).getD (i % 64) 0
def Sd64_0_cvAt (k : Nat) : Nat :=
  let e := (Sd64_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd64_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d65_1 roots_d65_1 5 s ws hint
  | 1 => checkCutEntry dom_d66_2 roots_d66_2 5 s ws hint
  | 2 => checkCutEntry dom_d80_0 roots_d80_0 5 s ws hint
  | 3 => checkCutEntry dom_d68_0 roots_d68_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_0 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd64_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd64_0_Z 6) 1 0 = true)
theorem Sd64_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd64_0_NN s, Sd64_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd64_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z6 i (Nat.zero_le i) hi
def Sd64_0_RootG (s : Nat) : Bool :=
  scr dom_d64_0 Sd64_0_goalM s Sd64_0_pool6G Sd64_0_xsM || Sd64_0_cutHit s (Sd64_0_ori Sd64_0_xsM) || found Sd64_0_SS Sd64_0_NN Sd64_0_idx s (Sd64_0_ori Sd64_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_rootChecked : span Sd64_0_RootG 2 5 = true := by decide +kernel
theorem Sd64_0_proper_failG : ∀ zs ∈ Sd64_0_xsM.sublists, zs ≠ Sd64_0_xsM → unorientedCov Sd64_0_pairsG zs = false := by decide +kernel
theorem Sd64_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d64_0 Sd64_0_goalM s Sd64_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd64_0_rootChecked s hmin (by omega)
  unfold Sd64_0_RootG at hr
  rw [scr_no Sd64_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd64_0_cutHit_sound hcut (Sd64_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd64_0_SD_eq (by decide +kernel) Sd64_0_ori_ok Sd64_0_cutHitH_sound Sd64_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd64_0_ori_ok h))
theorem Sd64_0_noCircuit : Lower dom_d64_0 roots_d64_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd64_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd64_0_proper_failG Sd64_0_noRunFull
theorem low_d64_0 : Lower dom_d64_0 roots_d64_0 goalT 7 := Sd64_0_noCircuit

def dom_d34_2 : Nat := (3435973836 * 18446744073709551616 + 3435973836)
set_option maxRecDepth 100000 in
def roots_d34_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_2 : Lower dom_d34_2 roots_d34_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3422604288 * 18446744073709551616 + 3422604288), 3, 11)] (by decide +kernel) (by decide +kernel) low_d42_2

def dom_d111_64 : Nat := (65537 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_64 : List Nat := [xs256.getD 4 0]

theorem low_d111_64 : Lower dom_d111_64 roots_d111_64 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d103_64 : Nat := (16843009 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d103_64 : List Nat := [xs256.getD 3 0, xs256.getD 4 0]

theorem low_d103_64 : Lower dom_d103_64 roots_d103_64 goalT 1 := lower_base (by decide +kernel)

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 96, 100), ((1229782937960972288 * 18446744073709551616 + 0), 68, 100)] (by decide +kernel) (by decide +kernel) low_d103_64

def dom_d95_68 : Nat := (68719476752 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_68 : List Nat := [xs256.getD 5 0]

theorem low_d95_68 : Lower dom_d95_68 roots_d95_68 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d79_68 : Nat := (4503668347895824 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d79_68 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d79_68 : Lower dom_d79_68 roots_d79_68 goalT 1 := lower_base (by decide +kernel)

def dom_d71_68 : Nat := (1157442765409226768 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_68 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d71_68 : Lower dom_d71_68 roots_d71_68 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152939097061330944 * 18446744073709551616 + 0), 68, 76)] (by decide +kernel) (by decide +kernel) low_d79_68

def dom_d69_68 : Nat := (5787213827046133840 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_68 : Lower dom_d69_68 roots_d69_68 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 0), 68, 70)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d68_68 : Nat := (17361641481138401520 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_68 : Lower dom_d68_68 roots_d68_68 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 0), 68, 69)] (by decide +kernel) (by decide +kernel) low_d69_68

def dom_d111_32 : Nat := 281479271677952
set_option maxRecDepth 100000 in
def roots_d111_32 : List Nat := [xs256.getD 4 0]

theorem low_d111_32 : Lower dom_d111_32 roots_d111_32 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d39_32 : Nat := (72340172821233664 * 18446744073709551616 + 72340172821233664)
set_option maxRecDepth 100000 in
def roots_d39_32 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d39_32 : Lower dom_d39_32 roots_d39_32 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72058693549555712 * 18446744073709551616 + 72058693549555712), 96, 104), ((72340172821233664 * 18446744073709551616 + 0), 40, 104)] (by decide +kernel) (by decide +kernel) low_d111_32

def dom_d35_32 : Nat := (1229782937960972288 * 18446744073709551616 + 1229782937960972288)
set_option maxRecDepth 100000 in
def roots_d35_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_32 : Lower dom_d35_32 roots_d35_32 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765139738624 * 18446744073709551616 + 1157442765139738624), 32, 36)] (by decide +kernel) (by decide +kernel) low_d39_32

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 40, 42)] (by decide +kernel) (by decide +kernel) low_d35_32

def dom_d70_68 : Nat := (3472328296227680304 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_68 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_68 : Lower dom_d70_68 roots_d70_68 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 0), 68, 69)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d63_40 : Nat := (1099511627776 * 18446744073709551616 + 1099511627776)
set_option maxRecDepth 100000 in
def roots_d63_40 : List Nat := [xs256.getD 6 0]

theorem low_d63_40 : Lower dom_d63_40 roots_d63_40 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d55_32 : Nat := (1103806595072 * 18446744073709551616 + 1103806595072)
set_option maxRecDepth 100000 in
def roots_d55_32 : List Nat := [xs256.getD 3 0, xs256.getD 6 0]

theorem low_d55_32 : Lower dom_d55_32 roots_d55_32 goalT 1 := lower_base (by decide +kernel)

def dom_d53_32 : Nat := (5519032975360 * 18446744073709551616 + 5519032975360)
set_option maxRecDepth 100000 in
def roots_d53_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d53_32 : Lower dom_d53_32 roots_d53_32 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4415226380288 * 18446744073709551616 + 4415226380288), 40, 42)] (by decide +kernel) (by decide +kernel) low_d55_32

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (4, 36), (5, 37), (5, 69), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 42), (10, 74), (12, 44), (12, 76), (13, 15), (13, 45), (13, 77), (14, 15), (14, 46), (14, 78), (16, 48), (17, 19), (18, 19), (21, 23), (22, 23), (25, 27), (26, 27), (29, 31), (30, 31), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (64, 72), (64, 80), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 69), (68, 70), (68, 76), (96, 100)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [3, 3, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 21, 22, 25, 26, 29, 30, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 96]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [11, 19, 36, 37, 69, 38, 70, 15, 23, 39, 71, 72, 11, 73, 11, 42, 74, 44, 76, 15, 45, 77, 15, 46, 78, 48, 19, 19, 23, 23, 27, 27, 31, 31, 36, 48, 37, 49, 38, 42, 50, 39, 43, 51, 42, 44, 56, 43, 45, 57, 72, 80, 69, 73, 70, 74, 71, 75, 69, 70, 76, 100]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [73797793968464, 32174292613460, 74861383135268, 70477782667312, 1130719626763, 31976457839665, 108942352468005, 35605969645872, 19937933216050, 45231448001387, 106928199518544, 74887490848868, 38655283041128, 19864732851281, 18843689242673, 15569695813192]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 5 => 10
  | 6 => 106
  | 7 => 249
  | 8 => 143
  | 9 => 20
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(3689348814741910323 * 18446744073709551616 + 3689348814741910323), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446727516610621680 * 18446744073709551616 + 18446727516610560000), (18446744072277895850 * 18446744073709551616 + 18446744072277895850), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395256390660915), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (17216961135462248174 * 18446744073709551616 + 14757395257822316680), 4294967295, (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (1431655765 * 18446744073709551616 + 1431655765), (14757395258967641292 * 18446744073709551616 + 14757395255531667456), (18446744072277895850 * 18446744073709551616 + 14757395257822316680), (16557098929935 * 18446744073709551616 + 16557098991615), (18446744073709551615 * 18446744073709551616 + 0), (6148914691236517205 * 18446744073709551616 + 6148914691236517205), (17361641481138401520 * 18446744073709551616 + 17361641477096079360), (14757395258967641292 * 18446744073709551616 + 14757395257822316680), (18446744073709551615 * 18446744073709551616 + 18446744072850558156), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (17216961135462248174 * 18446744073709551616 + 12297829382473034410), (18446687779573189836 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 14757395258967641292), (56294136361779 * 18446744073709551616 + 281470681808895), 3689348814741910323, (12297829382473034410 * 18446744073709551616 + 9838263505978427528), (17361641481138401520 * 18446744073709551616 + 17361641480329937088), (17361641481138401520 * 18446744073709551616 + 17361641481391046655), 18446744073709551615, (1085102592571150095 * 18446744073709551616 + 1085102596613472255), (17216961135462248174 * 18446744073709551616 + 17216961134316923562), (18446744073709551615 * 18446744073709551616 + 14757395257822316680), (18446462603027742720 * 18446744073709551616 + 18446462603027755827), (3689348814741910323 * 18446744073709551616 + 3689348814455579170), (858993459 * 18446744073709551616 + 4294967295), (14757395257822316680 * 18446744073709551616 + 14757395257822316680), (18446744072277895850 * 18446744073709551616 + 0), (18446744072850558156 * 18446744073709551616 + 18446744072850558156), (17216961135462248174 * 18446744073709551616 + 17216961135462248174), (18446744072850558156 * 18446744073709551616 + 18446744069414584320), (18446744073423220462 * 18446744073709551616 + 18446744072277895850), (18374966859414961920 * 18446744073709551616 + 18374966859418304307), (14757395258967641292 * 18446744073709551616 + 3689348814741910323), (12297829382473034410 * 18446744073709551616 + 12297829381900372104), (18446744073709529770 * 18446744073709551616 + 18446462603027742720), (4294967295 * 18446744073709551616 + 4294967295), (17361641481138401520 * 18446744073709551616 + 17361641479790960800), 3435973836, (14757395258967641292 * 18446744073709551616 + 14757395259826634751), (18446744073423220462 * 18446744073709551616 + 14757395258967641292), 858993459, (18374966859414961920 * 18446744073709551616 + 18389322302273879859), (18446744072277895850 * 18446744073709551616 + 18446744069414584320), 18446744069414584320, (18446744070273577779 * 18446744073709551616 + 18446744069414584320), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (18446744073709551615 * 18446744073709551616 + 12297829382473034410), (16557098929935 * 18446744073709551616 + 281470681808895), (14757395258967641292 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446744072277895850), (18229723555195321596 * 18446744073709551616 + 18229723554386857164)]
  | 1 => [(17361641481138401520 * 18446744073709551616 + 0), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (18446744073709551615 * 18446744073709551616 + 13889313184910721216), (18446744073456906480 * 18446744073709551616 + 18446744069414584320), (18446727516610621680 * 18446744073709551616 + 18446462603027742720), (18085043209519168250 * 18446744073709551616 + 18085043208171727530), (3689348814741910323 * 18446744073709551616 + 3689348813882916864), (18446515585744318512 * 18446744073709551616 + 18446515585744318512), (18446744069414584320 * 18446744073709551616 + 18446744073709551615), (18229723555195321596 * 18446744073709551616 + 14757395258967641292), (858993459 * 18446744073709551616 + 858993459), (3689348814741910323 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12297829383904690175), (18446744073709551615 * 18446744073709551616 + 18446744072648442048), (17216961135462248174 * 18446744073709551616 + 17216961131453612032), (252645135 * 18446744073709551616 + 4294967295), (18446744072850558156 * 18446744073709551616 + 12297829381900372104), (18446744073709551615 * 18446744073709551616 + 17361641477096079360), 4042322160, (17361641481138401520 * 18446744073709551616 + 13889313184910721216), 14757395258967641292, 17361641481138401520]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 7, 1, 8], [9, 7, 1, 8, 4], [10, 11, 1, 2, 3], [12, 11, 1, 2, 4], [13, 7, 1, 8, 14, 4], [15, 11, 1, 3, 16], [0, 17, 1, 2, 4], [11, 18, 1, 8, 14, 4], [15, 11, 1, 3, 4]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[10, 5, 19, 7, 1, 8], [13, 7, 1, 8, 3, 20], [21, 11, 22, 1, 8, 4], [11, 7, 1, 23, 3, 4], [21, 5, 1, 23, 24, 25], [26, 5, 7, 1, 24, 25], [27, 5, 7, 1, 23, 24], [15, 5, 11, 1, 4], [28, 7, 1, 23, 24, 25], [10, 21, 17, 11, 1, 8], [5, 13, 29, 1, 8, 20], [21, 5, 13, 1, 8, 20], [10, 0, 5, 30, 1, 8], [31, 5, 11, 1, 2, 24], [0, 5, 29, 1, 8, 4], [32, 0, 5, 1, 8, 4], [11, 1, 2, 3, 16, 4], [17, 13, 7, 1, 8, 20], [17, 11, 7, 1, 23, 4], [21, 11, 33, 1, 8, 4], [11, 7, 1, 8, 3, 34, 4], [10, 0, 5, 7, 1, 8], [0, 18, 1, 8, 3, 4], [5, 11, 7, 1, 35, 4], [36, 5, 7, 1, 8, 4], [11, 7, 1, 8, 14, 16, 4], [37, 5, 7, 1, 8, 25], [5, 13, 18, 1, 8, 20], [21, 0, 17, 1, 8, 4], [38, 11, 7, 1, 8, 39, 4], [12, 11, 18, 1, 8, 4], [5, 11, 18, 1, 23, 4], [11, 18, 1, 2, 3, 4], [5, 11, 1, 2, 3, 4], [11, 7, 1, 8, 14, 3, 4], [7, 1, 23, 24, 3, 25], [21, 5, 19, 1, 8, 4], [26, 5, 11, 7, 1, 4], [5, 18, 1, 8, 40, 25, 4], [5, 11, 7, 1, 8, 14, 4], [10, 5, 11, 29, 1, 8], [17, 11, 1, 2, 24, 16], [5, 11, 41, 1, 2, 4], [10, 12, 11, 7, 1, 8], [10, 5, 11, 7, 1, 23], [0, 17, 18, 1, 8, 4], [5, 11, 1, 2, 40, 4], [17, 11, 1, 2, 24, 4], [11, 1, 2, 3, 16], [11, 1, 2, 3, 4], [10, 11, 18, 1, 8, 3], [10, 21, 0, 5, 1, 8], [10, 17, 11, 7, 1, 8], [7, 1, 8, 42, 43, 25], [5, 11, 7, 44, 8, 4], [17, 7, 1, 23, 24, 25], [5, 45, 7, 1, 8, 24], [10, 5, 11, 18, 1, 8], [27, 5, 7, 1, 8, 42], [11, 22, 18, 1, 8, 4], [12, 0, 7, 1, 8, 4], [28, 7, 1, 8, 42, 25], [33, 7, 1, 8, 24, 25, 4], [46, 11, 29, 1, 8, 4]]
  | 1 => [[10, 5, 11, 1, 2, 24], [11, 29, 1, 8, 3, 4], [32, 11, 1, 8, 3, 4], [17, 11, 1, 2, 4], [11, 7, 1, 8, 24, 39, 34], [10, 17, 11, 18, 1, 8], [11, 7, 1, 3, 47, 4], [10, 11, 22, 7, 1, 8], [48, 5, 7, 1, 23, 25], [13, 7, 1, 8, 3, 16, 20], [21, 5, 11, 1, 23, 4], [11, 33, 18, 1, 8, 4], [10, 17, 11, 30, 1, 8], [10, 0, 7, 1, 8, 3], [0, 5, 1, 2, 24, 16], [11, 18, 1, 8, 3, 16, 20], [0, 5, 1, 2, 24, 4], [10, 5, 11, 49, 1, 8], [17, 11, 29, 1, 8, 4], [32, 17, 11, 1, 8, 4], [33, 7, 1, 8, 25, 4], [7, 1, 8, 3, 42, 25], [10, 5, 11, 1, 2], [50, 5, 51, 7, 1, 8], [7, 1, 8, 3, 52, 4], [15, 5, 11, 1, 24, 16], [15, 5, 11, 1, 24, 4], [10, 11, 33, 7, 1, 8], [5, 19, 18, 1, 8, 4], [11, 7, 1, 8, 14, 4], [21, 5, 1, 8, 42, 25], [53, 5, 13, 7, 1, 8], [10, 0, 17, 7, 1, 8], [0, 5, 49, 1, 8, 4], [5, 11, 7, 54, 8, 4], [13, 7, 1, 8, 3, 25, 4], [11, 18, 1, 8, 3, 25, 4], [0, 5, 1, 2, 4], [17, 7, 1, 8, 42, 25], [10, 32, 5, 11, 1, 8], [10, 0, 5, 18, 1, 8], [46, 13, 7, 1, 8, 20]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[46, 11, 7, 1, 8, 4, 20], [12, 11, 7, 1, 8, 4], [11, 7, 1, 8, 55, 3, 16, 4], [17, 11, 7, 1, 23, 24, 16], [5, 11, 18, 1, 8, 40, 16, 4], [27, 5, 11, 7, 1, 8, 4], [5, 11, 49, 1, 8, 24, 16, 4], [56, 31, 17, 11, 7, 1, 8], [0, 5, 7, 1, 8, 57, 16], [10, 5, 58, 11, 7, 1, 8], [5, 11, 18, 1, 8, 3, 4], [10, 31, 5, 11, 7, 1, 8], [31, 21, 5, 11, 1, 8, 4], [26, 5, 11, 7, 1, 24, 16], [56, 31, 0, 5, 7, 1, 8], [10, 5, 11, 41, 7, 1, 8], [0, 11, 7, 1, 8, 3, 16, 4], [21, 5, 11, 41, 1, 8, 4], [10, 17, 11, 7, 1, 8, 16], [5, 11, 18, 1, 8, 4, 20], [17, 11, 7, 1, 8, 25, 4], [21, 17, 11, 1, 8, 16, 4], [31, 5, 11, 18, 1, 8, 24], [5, 11, 1, 2, 4], [10, 5, 11, 7, 1, 8, 59], [10, 0, 5, 7, 1, 8, 16], [21, 5, 11, 1, 8, 59, 4], [0, 5, 7, 1, 8, 25, 4], [21, 0, 5, 1, 8, 16, 4], [5, 19, 7, 1, 8, 4], [60, 5, 11, 7, 1, 24, 16], [17, 11, 18, 7, 1, 8, 4], [0, 5, 7, 1, 8, 4, 20], [27, 5, 61, 7, 1, 8, 24], [11, 7, 1, 8, 55, 3, 4], [0, 5, 18, 7, 1, 8, 4], [5, 11, 18, 1, 8, 40, 4], [5, 11, 49, 1, 8, 24, 4], [5, 13, 7, 1, 8, 24, 16, 20], [31, 11, 7, 1, 8, 3, 4], [13, 11, 7, 1, 8, 3, 16, 4], [0, 11, 7, 1, 8, 3, 4], [17, 61, 7, 1, 8, 24, 25], [10, 17, 11, 7, 1, 8], [5, 11, 7, 1, 23, 24, 4], [48, 11, 22, 7, 1, 8, 16], [5, 13, 7, 1, 8, 25, 4], [0, 7, 1, 8, 3, 16, 4], [5, 11, 29, 1, 8, 16, 4], [0, 5, 7, 1, 8, 4, 62], [10, 21, 5, 11, 1, 8, 4], [53, 5, 11, 7, 1, 8, 4], [5, 13, 7, 1, 8, 4, 20], [5, 11, 18, 1, 8, 24, 16, 25], [5, 11, 18, 63, 1, 8, 4], [5, 13, 7, 1, 8, 24, 20], [5, 11, 18, 1, 2, 24, 4], [32, 5, 11, 1, 8, 16, 4], [13, 11, 7, 1, 8, 3, 4], [5, 11, 18, 1, 8, 24, 16, 20], [17, 11, 64, 7, 1, 8, 4], [65, 0, 5, 7, 1, 8, 4], [5, 11, 7, 1, 8, 66, 4], [11, 7, 1, 8, 42, 43, 16]]
  | 1 => [[0, 5, 64, 7, 1, 8, 4], [0, 7, 1, 8, 3, 4], [5, 11, 29, 1, 8, 4], [31, 0, 17, 7, 1, 8, 24], [10, 5, 11, 7, 1, 8, 3], [11, 7, 1, 8, 3, 16, 25, 4], [10, 11, 7, 1, 8, 3, 4], [10, 5, 11, 18, 1, 8, 16], [5, 11, 18, 1, 8, 25, 4], [10, 0, 5, 11, 7, 1, 8], [11, 33, 7, 1, 8, 24, 16, 4], [11, 7, 1, 8, 39, 3, 4], [21, 0, 5, 11, 1, 8, 4], [11, 7, 1, 8, 3, 16, 4, 20], [17, 11, 7, 1, 8, 67, 16], [37, 5, 11, 7, 1, 8, 42, 16], [32, 5, 11, 1, 8, 4], [11, 7, 1, 8, 24, 14, 16], [0, 5, 7, 1, 8, 67, 16], [31, 12, 11, 7, 1, 8, 24], [17, 61, 11, 7, 1, 8, 4], [12, 0, 7, 1, 8, 24, 16], [37, 5, 11, 7, 1, 8, 16], [10, 5, 11, 18, 1, 8], [11, 7, 1, 8, 3, 42, 16], [5, 11, 7, 1, 68, 4], [11, 18, 1, 8, 3, 16, 4], [10, 5, 13, 11, 7, 1, 8], [5, 11, 18, 1, 8, 4, 62], [11, 33, 7, 1, 8, 24, 4], [21, 5, 13, 11, 1, 8, 4], [5, 7, 1, 8, 40, 25, 4], [11, 7, 1, 8, 3, 4, 20], [5, 7, 1, 8, 42, 25], [21, 17, 11, 1, 8, 4], [10, 0, 5, 7, 1, 8], [10, 5, 11, 30, 1, 8, 4], [21, 0, 5, 1, 8, 4], [0, 17, 7, 1, 8, 24, 4], [5, 11, 49, 1, 8, 16, 4], [5, 11, 1, 2, 24, 16, 4], [17, 58, 11, 7, 1, 8, 4], [5, 11, 18, 69, 1, 8, 4], [11, 18, 1, 8, 3, 4], [5, 19, 7, 1, 8, 24, 16, 4], [70, 0, 5, 7, 1, 8, 4], [0, 5, 41, 7, 1, 8, 4], [0, 5, 7, 1, 8, 59, 4], [0, 5, 7, 1, 71, 24, 16], [10, 5, 11, 7, 1, 8, 25], [21, 5, 11, 1, 8, 25, 4], [21, 5, 11, 1, 8, 42, 16], [17, 11, 7, 1, 8, 24, 72], [5, 11, 49, 1, 8, 4], [5, 11, 1, 2, 24, 4], [5, 13, 7, 1, 8, 16, 20], [10, 5, 11, 7, 1, 8, 20], [0, 5, 7, 1, 8, 24, 72], [21, 5, 11, 1, 8, 4, 20], [10, 5, 11, 18, 7, 1, 8], [5, 19, 7, 1, 8, 24, 4], [5, 11, 7, 1, 8, 4, 20], [5, 11, 7, 54, 8, 24, 16], [5, 61, 11, 18, 1, 8, 4]]
  | 2 => [[11, 7, 1, 23, 24, 3, 16], [21, 5, 61, 1, 8, 24, 25], [10, 5, 11, 7, 1, 8, 40], [5, 7, 1, 23, 24, 25], [10, 5, 11, 51, 7, 1, 8], [10, 11, 7, 1, 8, 3, 16], [11, 7, 1, 8, 3, 25, 4], [5, 11, 51, 7, 1, 8, 4], [17, 11, 18, 1, 8, 24, 4], [5, 13, 7, 1, 8, 20], [10, 5, 11, 7, 1, 8, 62], [21, 5, 11, 1, 8, 4, 62], [5, 13, 7, 1, 8, 24, 25, 4], [0, 5, 18, 1, 8, 24, 4], [5, 11, 7, 73, 1, 8, 4], [11, 22, 7, 1, 8, 24, 4], [5, 11, 41, 18, 1, 8, 4], [10, 5, 11, 64, 7, 1, 8], [61, 7, 1, 8, 24, 3, 25], [10, 11, 7, 1, 8, 3], [31, 17, 11, 7, 1, 8, 4], [5, 11, 7, 63, 1, 8, 4], [11, 33, 7, 1, 8, 16, 4], [28, 11, 7, 1, 8, 25, 4], [31, 21, 17, 11, 1, 8, 24], [0, 17, 11, 7, 1, 8, 4], [5, 11, 18, 1, 8, 59, 4], [11, 7, 1, 8, 24, 42, 43, 16], [31, 0, 5, 7, 1, 8, 4], [38, 11, 7, 1, 8, 3, 16, 4], [31, 21, 0, 5, 1, 8, 24], [21, 5, 11, 1, 23, 24, 16], [5, 11, 18, 1, 8, 24, 25, 4], [0, 17, 7, 1, 8, 16, 4], [21, 0, 17, 1, 8, 24, 16], [10, 5, 11, 30, 1, 8, 16], [10, 21, 5, 11, 1, 8, 16], [10, 5, 11, 7, 1, 8, 16], [74, 5, 11, 7, 1, 8, 4], [11, 33, 7, 1, 8, 4], [11, 18, 1, 8, 3, 16], [17, 13, 11, 7, 1, 8, 4], [12, 11, 7, 1, 8, 16, 4], [50, 10, 5, 11, 7, 1, 8], [75, 0, 5, 7, 1, 8, 4], [10, 5, 61, 11, 7, 1, 8], [21, 5, 61, 11, 1, 8, 4], [38, 11, 7, 1, 8, 3, 4], [5, 11, 7, 1, 23, 4], [31, 0, 7, 1, 8, 24, 3], [10, 5, 76, 11, 7, 1, 8], [37, 5, 11, 7, 1, 8, 24, 16], [0, 17, 7, 1, 8, 4], [10, 17, 11, 7, 1, 8, 4], [11, 7, 1, 8, 24, 14, 3, 16], [5, 11, 1, 2, 16, 4], [7, 1, 8, 24, 3, 52, 16], [5, 11, 7, 1, 8, 4, 77], [10, 21, 5, 11, 1, 8], [10, 17, 11, 7, 1, 8, 24], [10, 0, 5, 7, 1, 8, 4], [10, 5, 11, 7, 1, 8], [5, 19, 7, 1, 8, 16, 4], [5, 11, 78, 7, 1, 8, 4]]
  | 3 => [[11, 7, 1, 8, 24, 3, 16, 34], [10, 0, 5, 7, 1, 8, 24], [5, 11, 18, 1, 2, 4], [5, 11, 29, 1, 8, 24, 16, 4], [48, 5, 61, 7, 1, 8, 25], [79, 5, 11, 7, 1, 8, 16], [5, 11, 7, 1, 8, 24, 80, 16], [61, 11, 7, 1, 8, 3, 4], [70, 5, 11, 7, 1, 8, 4], [38, 11, 7, 1, 8, 24, 39, 16], [31, 5, 11, 18, 1, 8, 4], [0, 5, 11, 18, 1, 8, 4], [5, 58, 7, 1, 8, 25, 4], [17, 11, 7, 1, 8, 42, 16], [17, 11, 18, 1, 8, 16, 4], [17, 11, 7, 1, 68, 24, 16], [5, 41, 7, 1, 8, 25, 4], [0, 5, 7, 1, 8, 3, 4], [17, 11, 18, 1, 8, 24, 16], [0, 5, 18, 1, 8, 16, 4], [17, 11, 7, 1, 8, 4, 20], [0, 5, 7, 1, 68, 24, 16], [10, 5, 11, 7, 1, 8, 72], [0, 5, 18, 1, 8, 24, 16], [5, 11, 29, 1, 8, 24, 4], [5, 11, 18, 1, 8, 81, 4], [10, 5, 11, 18, 1, 8, 24, 16], [21, 11, 22, 1, 8, 24, 16], [31, 48, 17, 11, 7, 1, 8], [82, 10, 5, 11, 7, 1, 8], [5, 11, 7, 1, 8, 24, 14, 16], [31, 48, 0, 5, 7, 1, 8], [5, 13, 11, 18, 1, 8, 4], [17, 11, 7, 1, 8, 40, 4], [48, 5, 11, 7, 1, 23, 16], [32, 5, 11, 1, 8, 24, 4], [17, 11, 18, 1, 8, 4], [5, 13, 7, 1, 8, 40, 16, 4], [48, 0, 17, 7, 1, 8, 16], [0, 5, 7, 1, 8, 40, 4], [28, 61, 7, 1, 8, 24, 25], [28, 58, 7, 1, 8, 24, 16, 25], [0, 5, 18, 1, 8, 4], [5, 11, 7, 1, 8, 3, 25, 4], [10, 11, 7, 1, 8, 3, 16, 4], [5, 11, 18, 1, 8, 67, 4], [10, 5, 11, 18, 1, 8, 4], [11, 7, 1, 24, 3, 47, 16], [5, 11, 29, 1, 8, 4, 20], [5, 11, 7, 1, 8, 42, 4], [11, 22, 7, 1, 8, 4], [10, 5, 11, 18, 1, 8, 24], [10, 5, 11, 30, 1, 8], [5, 7, 1, 8, 24, 42, 25], [5, 11, 1, 2, 24, 16], [5, 13, 7, 1, 8, 40, 4], [5, 11, 7, 1, 2, 4]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[31, 21, 5, 11, 1, 8, 24], [10, 5, 11, 7, 1, 8, 16], [5, 11, 7, 1, 8, 4, 20], [5, 11, 18, 7, 1, 8, 16, 4], [21, 5, 11, 1, 8, 4], [17, 11, 7, 1, 8, 16, 4], [5, 13, 11, 7, 1, 8, 24, 16, 4], [31, 5, 11, 7, 1, 8, 24, 59], [5, 11, 41, 7, 1, 8, 16, 4], [5, 11, 7, 1, 8, 59, 4], [31, 17, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 16, 25, 4], [17, 58, 11, 7, 1, 8, 24, 16], [10, 5, 11, 7, 1, 8, 24], [5, 11, 83, 7, 1, 8, 24, 16, 25], [31, 0, 5, 7, 1, 8, 24], [17, 11, 7, 1, 8, 24, 4], [0, 7, 1, 8, 24, 3, 16], [0, 5, 7, 1, 8, 4], [31, 5, 11, 7, 1, 8, 24, 40], [31, 0, 5, 11, 7, 1, 8, 24], [0, 5, 7, 1, 8, 24, 3, 16], [5, 11, 18, 1, 8, 24, 16], [0, 11, 7, 1, 8, 24, 3, 16], [5, 11, 7, 1, 8, 40, 4], [0, 5, 11, 7, 1, 8, 4], [11, 7, 1, 8, 3, 16, 4], [0, 5, 64, 7, 1, 8, 24, 16], [5, 58, 7, 1, 8, 24, 16, 25], [5, 11, 18, 1, 8, 4], [5, 11, 41, 7, 1, 8, 24, 4], [5, 11, 7, 1, 8, 24, 25, 4], [17, 11, 7, 1, 8, 24, 16, 25], [31, 11, 7, 1, 8, 24, 3, 16], [5, 11, 7, 1, 8, 67, 16], [31, 5, 11, 7, 1, 8, 4], [5, 11, 7, 1, 8, 3, 16, 4], [5, 41, 7, 1, 8, 24, 16, 25], [84, 31, 5, 11, 7, 1, 8, 24], [5, 11, 7, 1, 8, 24, 16, 4, 62], [5, 13, 11, 7, 1, 8, 16, 4], [5, 61, 11, 7, 1, 8, 24, 4], [17, 61, 11, 7, 1, 8, 24, 16], [56, 31, 5, 11, 7, 1, 8], [31, 5, 58, 11, 7, 1, 8, 24], [5, 11, 7, 1, 8, 24, 42, 16], [48, 5, 11, 7, 1, 8, 16, 59], [5, 58, 11, 7, 1, 8, 4], [10, 5, 11, 7, 1, 8], [31, 17, 11, 7, 1, 8, 24], [11, 7, 1, 8, 24, 39, 3, 16], [11, 7, 1, 8, 24, 3, 16, 25], [5, 11, 18, 7, 1, 8, 4], [5, 11, 7, 1, 8, 24, 3, 16, 25], [17, 11, 7, 1, 8, 4], [10, 5, 11, 7, 1, 8, 24, 16, 4], [5, 13, 11, 7, 1, 8, 24, 4], [48, 0, 5, 7, 1, 8, 16], [17, 11, 64, 7, 1, 8, 24, 16], [48, 0, 5, 11, 7, 1, 8, 16], [31, 5, 11, 41, 7, 1, 8, 24], [5, 11, 41, 7, 1, 8, 4], [5, 11, 7, 1, 8, 16, 4, 62], [61, 11, 7, 1, 8, 24, 3, 16]]
  | 1 => [[31, 5, 11, 7, 1, 8, 24, 25], [5, 11, 7, 1, 8, 25, 4], [38, 11, 7, 1, 8, 24, 3, 16], [31, 48, 5, 11, 7, 1, 8, 16], [5, 11, 7, 1, 8, 24, 72], [5, 11, 7, 1, 8, 24, 16, 4, 20], [11, 7, 1, 8, 3, 4], [5, 61, 11, 7, 1, 8, 4], [5, 11, 7, 1, 8, 24, 4, 62], [5, 11, 64, 7, 1, 8, 4], [5, 11, 7, 1, 8, 24, 16, 59, 4], [5, 11, 7, 1, 8, 42, 16], [31, 11, 7, 1, 8, 24, 3], [21, 5, 11, 1, 8, 24, 16, 59], [31, 5, 11, 7, 1, 8, 24, 3], [65, 0, 5, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 3, 4], [10, 5, 11, 7, 1, 8, 16, 4], [5, 13, 11, 7, 1, 8, 4], [5, 61, 7, 1, 8, 24, 25], [48, 17, 11, 7, 1, 8, 16], [0, 5, 11, 7, 1, 8, 24, 16, 4], [21, 0, 5, 1, 8, 24, 16], [21, 0, 5, 11, 1, 8, 24, 16], [48, 5, 11, 41, 7, 1, 8, 16], [74, 5, 11, 7, 1, 8, 24, 16], [48, 5, 61, 11, 7, 1, 8, 16], [0, 5, 7, 1, 8, 24, 16, 59], [48, 5, 11, 7, 1, 8, 16, 25], [0, 5, 7, 1, 8, 24, 16, 4], [5, 11, 7, 1, 8, 24, 40, 16, 59], [10, 5, 11, 7, 1, 8, 24, 4], [31, 21, 5, 11, 1, 8, 24, 16], [5, 11, 7, 1, 23, 24, 16], [5, 11, 7, 1, 8, 16, 4, 20], [5, 11, 18, 1, 8, 24, 16, 4], [21, 5, 11, 1, 8, 16, 4], [0, 5, 7, 1, 8, 24, 40, 16], [5, 11, 7, 1, 8, 4, 62], [11, 22, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 16, 59, 4], [31, 48, 5, 11, 7, 1, 8], [5, 11, 7, 1, 8, 24, 16, 66], [10, 5, 11, 7, 1, 8, 24, 16], [27, 5, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 4, 20], [28, 11, 7, 1, 8, 24, 16, 25], [0, 5, 7, 1, 8, 16, 4], [21, 17, 11, 1, 8, 24, 16], [5, 11, 7, 1, 8, 40, 16, 4], [0, 5, 11, 7, 1, 8, 16, 4], [75, 0, 5, 7, 1, 8, 24, 16], [5, 11, 7, 1, 68, 24, 16], [5, 11, 18, 1, 8, 16, 4], [5, 11, 7, 73, 1, 8, 24, 16], [5, 11, 41, 7, 1, 8, 24, 16, 4], [5, 11, 7, 1, 8, 24, 59, 4], [21, 5, 11, 41, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 25, 4], [31, 0, 5, 7, 1, 8, 24, 16], [85, 31, 5, 11, 7, 1, 8, 24], [12, 11, 7, 1, 8, 24, 16], [17, 11, 7, 1, 8, 24, 16, 4], [21, 5, 11, 1, 8, 24, 16, 25]]
  | 2 => [[10, 5, 11, 7, 1, 8, 4], [0, 5, 7, 1, 8, 24, 4], [0, 5, 11, 7, 1, 8, 24, 4], [17, 11, 7, 1, 8, 24, 40, 16], [0, 17, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 59, 25], [5, 11, 18, 1, 8, 24, 4], [21, 5, 61, 11, 1, 8, 24, 16], [0, 5, 41, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 20], [5, 58, 11, 7, 1, 8, 16, 4], [5, 7, 1, 8, 24, 40, 16, 25], [0, 5, 7, 1, 8, 24, 16, 25], [31, 5, 11, 7, 1, 8, 24, 4], [0, 17, 7, 1, 8, 24, 16]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 5, 11, 7, 1, 8, 24, 16], [31, 5, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 25], [5, 11, 7, 1, 8, 24, 4], [0, 5, 7, 1, 8, 24, 16], [48, 5, 11, 7, 1, 8, 16], [5, 11, 7, 1, 8, 24, 3, 16], [17, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 4], [5, 11, 7, 1, 8, 4], [5, 11, 64, 7, 1, 8, 24, 16], [5, 61, 11, 7, 1, 8, 24, 16], [11, 7, 1, 8, 24, 3, 16], [31, 5, 11, 7, 1, 8, 24], [5, 11, 7, 1, 8, 24, 40, 16], [21, 5, 11, 1, 8, 24, 16], [5, 11, 41, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 24, 16, 59], [5, 58, 11, 7, 1, 8, 24, 16], [5, 11, 7, 1, 8, 16, 4]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[5, 11, 7, 1, 8, 24, 16]]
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
  | 5 => 16
  | 6 => 160
  | 7 => 374
  | 8 => 215
  | 9 => 31
  | 10 => 2
  | _ => 1
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 3, 3, 3, 3, 4, 5, 6, 6, 6, 7, 8, 9]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 10, 11, 13, 13, 14, 14, 14, 14, 15, 16, 16, 17, 17, 18, 18, 18, 20, 21, 21, 21, 23, 23, 23, 26, 28, 28, 30, 32, 32, 32, 32, 33, 34, 35, 35, 36, 36, 36, 37, 38, 38, 38, 39, 39, 40, 40, 41, 42]
  | 1 => [46, 47, 48, 48, 49, 49, 49, 50, 50, 50, 53, 53, 54, 54, 55, 56, 56, 56, 57, 57, 57, 58, 58, 58, 59, 60, 61, 61, 61, 61, 62, 62, 63, 64, 66, 68, 68, 69, 70, 70, 70, 70, 70, 70, 70, 70, 72, 72, 73, 73, 73, 73, 73, 75, 76, 76, 77, 79, 80, 80, 81, 81, 83, 84]
  | 2 => [84, 85, 85, 87, 88, 89, 89, 90, 90, 90, 91, 92, 93, 93, 93, 93, 93, 93, 93, 94, 96, 97, 97, 97, 100, 100, 100, 100, 100, 102, 102, 104]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 4, 5, 8, 10, 11, 12, 13, 14, 15, 17, 18, 18, 20, 22, 23, 23, 24, 24, 26, 29, 29, 29, 29, 29, 30, 32, 32, 32, 32, 34, 35, 37, 38, 39, 39, 39, 39, 40, 40, 42, 43, 43, 44, 44, 45, 46, 46, 46, 46, 47, 48, 49, 49, 49, 51, 51, 52, 52]
  | 1 => [52, 53, 54, 55, 55, 56, 56, 57, 57, 57, 58, 59, 60, 61, 61, 61, 62, 62, 63, 65, 65, 65, 66, 67, 68, 70, 70, 72, 73, 73, 73, 73, 73, 76, 77, 78, 78, 79, 79, 80, 81, 82, 82, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 85, 85, 85, 86, 88, 90, 91, 91, 91, 91, 94]
  | 2 => [96, 97, 97, 97, 98, 99, 99, 99, 99, 99, 101, 103, 103, 103, 103, 103, 103, 105, 105, 106, 107, 107, 107, 107, 107, 109, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 112, 112, 112, 114, 115, 115, 115, 119, 120, 120, 120, 120, 120, 122, 123, 125, 126, 126, 127, 127, 127, 127, 129, 129]
  | 3 => [129, 129, 129, 129, 129, 129, 129, 130, 132, 133, 134, 135, 136, 136, 139, 140, 141, 141, 141, 141, 142, 142, 142, 142, 142, 142, 143, 143, 144, 144, 144, 144, 144, 144, 145, 145, 145, 146, 147, 147, 148, 150, 152, 155, 156, 156, 156, 157, 158, 159, 159, 160, 160, 161, 162, 162, 163, 164, 164, 164, 164, 164, 164, 165]
  | 4 => [165, 166, 166, 166, 167, 167, 167, 167, 169, 171, 171, 172, 173, 174, 176, 177, 179, 179, 180, 180, 181, 181, 181, 181, 181, 183, 184, 185, 185, 188, 188, 190, 190, 190, 191, 194, 195, 195, 196, 197, 197, 198, 198, 198, 199, 200, 200, 201, 202, 202, 203, 203, 204, 204, 204, 205, 206, 207, 207, 208, 208, 211, 211, 213]
  | 5 => [213, 214, 214, 216, 217, 218, 218, 218, 219, 220, 220, 221, 221, 222, 222, 222, 223, 224, 226, 227, 227, 228, 228, 229, 232, 234, 234, 234, 234, 235, 236, 237, 237, 238, 240, 241, 242, 243, 244, 244, 244, 244, 244, 245, 245, 245, 245, 245, 245, 246, 247, 247, 247, 247]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 5, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 10, 10, 10, 10, 11, 12, 12, 13, 14, 15, 16, 18, 19, 22, 24, 26, 26, 28, 28, 29, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32, 33, 34, 36, 36, 36, 37, 37, 38, 40, 41, 42, 42, 42, 42, 43, 44, 44, 44, 44]
  | 1 => [45, 47, 48, 48, 48, 48, 48, 49, 52, 53, 56, 57, 57, 58, 58, 59, 60, 60, 61, 61, 62, 63, 64, 65, 65, 66, 66, 66, 66, 66, 66, 67, 67, 68, 69, 69, 70, 71, 71, 72, 72, 72, 73, 74, 74, 74, 74, 74, 74, 76, 76, 77, 78, 79, 80, 81, 81, 81, 82, 83, 85, 85, 85, 85]
  | 2 => [87, 87, 87, 88, 88, 88, 89, 90, 90, 91, 91, 93, 93, 94, 95, 96, 96, 96, 96, 96, 99, 100, 101, 101, 101, 101, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 106, 106, 106, 110, 111, 111, 111, 112, 112, 113, 115, 115, 115, 116, 116, 119, 121, 121, 121, 122, 122, 124, 127, 127, 128, 129]
  | 3 => [129, 129, 130, 130, 130, 131, 131, 131, 131, 134, 135, 135, 136, 136, 136, 136, 137, 137, 137, 138, 139, 141, 143]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 9, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 17, 18, 19]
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
  | 0 => [(11, 0), (1414533632, 0), (25, 0), (2007434987377667, 0), (1343748, 0), (1725977173758979, 0), (22, 0), (950816543489, 0), (1132258091406339, 0), (1431295185196032, 0), (1448083969, 0), (1122632012544, 0), (991244202611712, 0), (1052949, 0), (21, 0), (23, 0), (1131248786674688, 0), (856332, 0), (16, 0), (17, 0), (950833320704, 0), (19, 0), (1069333, 0), (150484414698496, 0), (1725964301440003, 0), (1414795781, 0), (1484170263008259, 0), (1105452143363, 0), (991520383575040, 0), (991520383591424, 0), (26, 0), (1343246860, 0), (10, 0), (2288433205888003, 0), (1484088738321411, 0), (1628770817, 0), (1431295185196035, 0), (1611993601, 0), (990953646347264, 0), (1272428623057920, 0), (370414089, 0), (1484170263008256, 0), (1105452143360, 0), (807192, 0), (1380615, 0), (2027300152067, 0), (1448767668995, 0), (1447412392704, 0), (1960138052355, 0), (1500589134595, 0), (1645548035, 0), (1364229, 0), (1380614, 0), (1413521920, 0), (1672371049219, 0), (1959918592771, 0), (1380616, 0), (1449032422147, 0), (1449020113667, 0), (1397044298499, 0), (1315077, 0), (1052936, 0), (1947265733379, 0), (1380610, 0)]
  | 1 => [(1380330050307, 0), (2027300152064, 0), (1960121275136, 0), (1052934, 0), (1925778313987, 0), (1103917028099, 0), (1122615235331, 0), (43060105987, 0), (1960121275139, 0), (1179943428, 0), (1628770821, 0), (1413505537, 0), (1380613, 0), (1413489154, 0), (1672371049216, 0), (1942941405955, 0), (1449020113664, 0), (4, 0), (1380611, 0), (1380609, 0), (1414795777, 0), (1449015923459, 0), (1414533635, 0), (911507968, 0), (1947064079107, 0), (949825331968, 0), (1447445930755, 0), (1774917587715, 0), (1448847872771, 0), (1645548032, 0), (1122632012547, 0), (528657, 0), (1947034718979, 0), (1380608, 0), (1414353410, 0), (1, 0), (911544834, 0), (73996, 0), (1942941405952, 0), (110432769, 0), (24, 0), (1413505538, 0), (1448851555075, 0), (1179910657, 0), (1448483242755, 0), (1179943433, 0), (1397509919488, 0), (1930085864195, 0), (1447514100483, 0), (1448315486976, 0), (130494567171, 0), (110432768, 0), (1447445947139, 0), (1414812162, 0), (1225711227651, 0), (1179943424, 0), (1103917028096, 0), (1930069086979, 0), (2028639113987, 0), (1655207957251, 0), (1448767394563, 0), (1448846844672, 0), (1683737613059, 0), (1315081, 0)]
  | 2 => [(1397493142275, 0), (1672387826435, 0), (8700367619, 0), (1449020113666, 0), (5, 0), (1447514084099, 0), (24844, 0), (2028588765952, 0), (1393214952195, 0), (1645498884, 0), (110432770, 0), (1930069086976, 0), (1448481940227, 0), (2028638311171, 0), (1134854, 0), (1052928, 0), (1683737613056, 0), (1959918576387, 0), (1447412409091, 0), (25880236803, 0), (8700367616, 0), (568547627776, 0), (1645482500, 0), (1929620243203, 0), (674420298496, 0), (1397493142272, 0), (1414808067, 0), (1102090, 0), (1448768180995, 0), (1959918576384, 0), (1413489155, 0), (1449015923456, 0), (1925778313984, 0), (674420298499, 0), (1414824451, 0), (1413505539, 0), (6, 0), (1447429186307, 0), (1447412409088, 0), (1413489153, 0), (1960138052352, 0), (25880236800, 0), (1942941405953, 0), (1447412392707, 0), (1632895492, 0), (1414533634, 0), (1413489152, 0), (1774376522499, 0), (0, 0), (1414812168, 0), (1397509919491, 0), (1179927040, 0), (1414550016, 0), (1632965122, 0), (113314697987, 0), (1447429186304, 0), (109924866, 0), (1413505536, 0), (1447514084096, 0), (1448315470592, 0), (1048833, 0), (1448768197379, 0), (1959919895299, 0), (1685255951107, 0)]
  | 3 => [(1616134660, 0), (1414550018, 0), (20, 0), (1134855, 0), (1448768180992, 0), (1069324, 0), (1331460, 0), (1616134656, 0), (2028639097603, 0), (1930069086978, 0), (1449036907267, 0), (110432771, 0), (893395458, 0), (9, 0), (1397044298498, 0), (1628705284, 0), (130494567168, 0), (1343753, 0), (1396775863040, 0), (1448767394560, 0), (1959918592768, 0), (1397044298496, 0), (1413521923, 0), (1448768197376, 0), (893411842, 0), (1448482005763, 0), (43060105984, 0), (2028588765955, 0), (1448767668992, 0), (96134828803, 0), (1942941405954, 0), (949298156291, 0), (280818422531, 0), (1611944452, 0), (1668092859139, 0), (1225508545280, 0), (8460, 0), (1959918658307, 0), (1393181348608, 0), (2, 0), (1225425687299, 0), (1500589134592, 0), (823572, 0), (1310980, 0), (1448481940224, 0), (1105435366147, 0), (1414812160, 0), (2028638069507, 0), (1959918834435, 0), (872706, 0), (24834, 0), (1616134658, 0), (1414795779, 0), (1632965123, 0), (1414812163, 0), (110383616, 0), (24836, 0), (1413571072, 0), (1414021632, 0), (14, 0), (1632928259, 0), (1134850, 0), (1632928256, 0), (1616134659, 0)]
  | 4 => [(73985, 0), (25207299, 0), (1616187904, 0), (8, 0), (1616187907, 0), (90372, 0), (41216, 0), (1632965120, 0), (1174495747, 0), (911491585, 0), (110121475, 0), (369189376, 0), (1179927043, 0), (110105091, 0), (1179943427, 0), (7, 0), (1414021635, 0), (1447576067, 0), (1364218371, 0), (3, 0), (13, 0), (1052931, 0), (8452, 0), (1179927042, 0), (1077961219, 0), (1364201984, 0), (1327364, 0), (1178690051, 0), (1414808065, 0), (8462851, 0), (1331458, 0), (8448, 0), (1414550019, 0), (12, 0), (8449, 0), (1078026755, 0), (1179927041, 0), (1315076, 0), (42033667, 0), (1413747202, 0), (16644, 0), (90370, 0), (1069312, 0), (1413747203, 0), (1363689984, 0), (1077961216, 0), (1628443139, 0), (1315073, 0), (1628770819, 0), (1052930, 0), (15, 0), (8430083, 0), (1616187906, 0), (25240067, 0), (1331456, 0), (1628770818, 0), (24832, 0), (73984, 0), (1414533633, 0), (8413699, 0), (1414795776, 0), (1628770816, 0), (1364476419, 0), (1448104448, 0)]
  | 5 => [(90369, 0), (1447576064, 0), (1414795778, 0), (1414791681, 0), (92283395, 0), (110105088, 0), (911491584, 0), (1448104451, 0), (1327360, 0), (1414808064, 0), (1078026752, 0), (1363689987, 0), (18, 0), (8413696, 0), (1628443136, 0), (1413571075, 0), (1327363, 0), (75588099, 0), (1413747200, 0), (90368, 0), (8479235, 0), (1315072, 0), (92299779, 0), (1611944448, 0), (911475201, 0), (1611944451, 0), (41951747, 0), (1443893763, 0), (25256451, 0), (8479232, 0), (1611944450, 0), (1616187905, 0), (1079263747, 0), (1343744, 0), (41968131, 0), (25256448, 0), (110383619, 0), (1363415555, 0), (1442865664, 0), (24833, 0), (1364476418, 0), (110121472, 0), (1414824448, 0), (1364476416, 0), (1364201987, 0), (1443893760, 0), (8430080, 0), (41220, 0), (8450, 0), (1079263744, 0), (92316163, 0), (637559296, 0), (25207296, 0), (1174495744, 0), (1645498880, 0), (1331464, 0), (266496, 0), (1178690048, 0), (8462848, 0), (1069314, 0), (42033664, 0), (92348931, 0), (637624832, 0), (16652, 0)]
  | 6 => [(25240064, 0), (262409, 0), (1414808066, 0), (1363415552, 0), (75588096, 0), (1364218368, 0), (540928, 0), (8451, 0), (1343747, 0), (266499, 0), (1052929, 0), (1069315, 0), (266498, 0), (90371, 0), (24835, 0), (1331459, 0), (262401, 0), (1315075, 0), (540931, 0), (73987, 0), (1327361, 0), (73986, 0), (1315074, 0), (41219, 0), (1327362, 0), (1310977, 0), (266500, 0), (540932, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 1
  | 5 => 43
  | 6 => 437
  | 7 => 1078
  | 8 => 635
  | 9 => 23
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [961389133824]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [3516261531653, 382191534088, 4408535613456, 6370407284741, 663168221193, 990428135440, 1562828472338, 1877758836758, 2459698135063, 5018920222745, 1008189177873, 5533451026451, 921525682190, 2910980669465, 6271499698203, 3356581101586, 5915972010020, 1272232345618, 1386417881108, 5975512907801, 6063689433126, 3795711426585, 5562189283357, 176517021701, 1349814386707, 6228000112680, 730126352394, 944303112207, 5856424099864, 5088443039772, 1600013860885, 6220956434471, 155279622148, 4803939467280, 5680868950041, 4503618453535, 2465604567048, 4498082562050, 4527346221088, 6311801257998, 2931846938650, 5455326019618, 133064163331, 3739412070426, 4024336318470, 1043305594896, 375769530375, 2715529314310, 3424802308125, 2650238877720, 5238521004046, 5730187739152, 6481145626667, 730975764482, 5084198076449, 790178955275, 5747948781585, 2951056064540, 3600260071454, 4597085044759, 257229520902, 2820991287309, 6376823914538, 55503028226]
  | 1 => [918474063885, 2959431172121, 5397288255502, 6002793906213, 6331120287785, 2489462226946, 5290618585109, 5595733295139, 5698158395428, 2942356357147, 1978292436999, 2928164470809, 5718694559760, 6223348432903, 3149660487706, 4099105619975, 5871428698115, 829978247180, 5673139568674, 6050187837467, 9197977601]
  | _ => []
def S127_cpT_L6_g0 : Nat → List Nat
  | 0 => [27122204679, 203720228884, 358698647750, 565607989482, 70084460581, 488304279628, 632557928687, 136420982804, 198897565775, 499968376852, 80229564516, 128248184947, 529196515391, 572037922897, 196061233159, 34707537993, 176511516817, 329174614209, 353256734917, 461386285108, 604381380729, 640774570004, 86702424140, 233841492044, 291913007292, 503423631589, 594266095689, 408455282818, 16314662970, 489268838463, 12148080654, 192296124567, 245909487718, 466176442451, 480371671041, 135114981497, 54565929030, 3517513778, 64418349139, 178299142290, 228461051906, 382294491143, 441662832855, 81212473445, 95334498414, 160591708161, 404360134674, 30326128677, 614728138924, 381536698395, 520774811837, 195296493618, 387032481842, 415024939081, 11555307524, 355447078985, 500240744466, 427240259787, 1006960685, 225311064230, 433335959725, 195237117966, 416420528155, 617868034115]
  | 1 => [268775129269, 273428316281, 395333795916, 642889351359, 28988211266, 84078362712, 135659257870, 481516126331, 587584766038, 159183274034, 475005714534, 193825996954, 292609720452, 485895766070, 403961479193, 618679894256, 391127040203, 260498063459, 217071026321, 332637470740, 29282009107, 147661651995, 195154411675, 417282523346, 442862665782, 571160002633, 16629366838, 210023743648, 495358705699, 595622559825, 135576551445, 314421608637, 505503875169, 259121479732, 382392729757, 421800050708, 227997515914, 223127273527, 269236437048, 501232632036, 74057449522, 154489913480, 184931909647, 45852000276, 539776057439, 138675617832, 168394948609, 258084438082, 327134347365, 455071039635, 194673573930, 212170768511, 232291762280, 443269251287, 578187231239, 334755790885, 587706269775, 117378121828, 226659205288, 456394473532, 475998912639, 2077360175, 186510213261, 613349261388]
  | 2 => [198790807608, 321027440716, 336724557903, 224914899109, 252808200199, 343005462563, 581237604435, 39046545485, 172920733750, 531401670677, 74725457983, 250322944058, 45906919505, 576011567289, 220082405503, 240728670341, 72270413845, 380292628681, 113400086647, 222053728356, 56152358997, 61948756054, 66630385733, 181741027477, 232927133789, 271926821047, 601458212959, 214611263513, 535520280678, 396427984972, 381473783843, 296966225957, 314000343041, 220865101918, 287740592314, 365002752021, 263686783031, 547273310382, 623681994797, 113642307704, 3836608563, 30030430243, 570954547394, 593119805550, 79999467539, 267434917920, 345331138737, 429008486612, 508855713865, 128030343182, 239229927532, 55790010452, 548742430796, 68452483086, 284423028755, 289067892750, 496256090184, 318599004226, 101846483056, 339118129347, 84838907964, 464830857264, 639304400950, 2146435120]
  | 3 => [80044949539, 287173771432, 318433394737, 46361608198, 468671267040, 500237598797, 512290586705, 48200351826, 48619716656, 210163925050, 210670125125, 514695364701, 20746207294, 374612099130, 496643539002, 85662302313, 116463370362, 288985186318, 396462129356, 66921365583, 454761250895, 180359725076, 588174458899, 94258921568, 156089581695, 267278745780, 277563768839, 168072642702, 424886272211, 429503873070, 913178668, 316211069026, 4428922932, 139682775060, 322814214336, 154264666189, 443559247904, 426606657571, 574518722580, 133685182595, 442621100093, 463843885276, 620253741156, 93356556290, 135615283285, 469947056165, 574339350611, 10615783466, 235296587950, 422544015416, 544798605332, 198597279900, 237839974472, 280454955192, 301799571633, 393087156228, 593889067193, 96040845391, 612957356100, 206414741552, 501099266068, 640868220955, 389059313684, 390527451338]
  | 4 => [598303309831, 16560160788, 109909770332, 522932715647, 66263711837, 36273127498, 195909320803, 505146048565, 549836619852, 92977364994, 133532024962, 171309334570, 546853355625, 537496780832, 85538242633, 96602816588, 102719029361, 401593860222, 504412045326, 198234931225, 400166158541, 443077886168, 613107105823, 132866703489, 380901982382, 574390992916, 6777995301, 108043763768, 182107373585, 14613217301, 100209131582, 235711234125, 180543946900, 221861117966, 403381485639, 637186932830, 78249721955, 303189000268, 522534387805, 155555070000, 200880423017, 181959131143, 627119816724, 365255786546, 34420883528, 55881826383, 281912344761, 621860356131, 306989039680, 220330000463, 333768359956, 450393407706, 518944260306, 590435123370, 18213306403, 123649916989, 226781757490, 144265904178, 39945437203, 90550304795, 502846914655, 619583766529, 210831409313, 423747649588]
  | 5 => [625813815417, 278060204188, 341629075520, 39251148820, 213728559255, 329680027667, 413231481041, 442153369726, 472675123272, 469990375626, 193538621593, 298254794796, 441249890352, 180147781779, 125440163912, 398216790064, 94014930992, 427517739193, 28993060931, 542467948564, 2950627377, 281274548276, 532271267980, 75026530397, 85639561320, 118251323515, 227159703721, 367117467729, 110670315596, 212329627777, 297597599745, 383730974745, 291016212667, 519438729377, 626277089505, 327687733303, 264128888970, 465301536989, 476826304738, 562311332032, 238946877513, 314264584383, 152891359355, 319832719414, 616738258979, 47508750350, 388605739129, 556933971995, 579283189996, 59450851378, 381941907567, 74297049132, 204826017951, 249452625941, 335516008465, 413296951473, 474570686499, 196547706886, 43952898050, 308601749613, 468466401419, 136969846790, 540411887709, 148198981646]
  | 6 => [255751553180, 130270363775, 335367766023, 416581943407, 88621121550, 465507647710, 254497718317, 89188663402, 187829518408, 334923235332, 168268333157, 325385453595, 194353168438, 458359636135, 12945784888, 199618658461, 235218862164, 368248291423, 380190392370, 459027185678, 6857687094, 614774276217, 39500185656, 262161105029, 477360750629, 574120263858, 426306961526, 270120124470, 491799314513, 77584793685, 88062820421, 271443951630, 620546162791, 637017063538, 113831313468, 352649936928, 511177916486, 626083758152, 598821699645, 430757445652, 298691526784, 437491990546, 594658525232, 409536430094, 594486952012, 274482069628, 538295533769, 11746672682, 192871399576, 578177532124, 3320250382, 365839974473, 260439474211, 309642067988, 509607477386, 291812147220, 359835893959, 615370129466, 234782720173, 86016720996, 211554205858, 229014241450, 232234287124, 574763499700]
  | 7 => [641670447272, 146052153358, 228435165277, 244354187333, 260662362220, 266135339187, 627356008515, 243163463682, 504825643238, 82658852916, 183585603586, 264644591664, 51161989127, 123278917744, 252905127956, 460378931315, 193327267860, 163941908556, 347270938820, 458447651035, 543450333244, 599172907179, 231596359738, 408029233359, 473241354294, 73916219489, 405322399950, 104162263089, 137895805050, 53411905592, 26146308160, 170864345231, 297910075448, 31279611972, 385745354811, 630381608980, 65233485915, 102964461682, 476001337396, 91684798520, 121988972594, 126670602366, 450936307829, 462010384398, 223351930938, 431479390215, 616922611788, 45694845008, 53013119059, 215580147739, 371901530119, 374040559709, 405700083787, 458085302332, 85875753010, 191107956886, 432757276885, 636192096274, 478794088475, 502039707871, 516494262504, 605984325747, 173682524304, 411185971244]
  | _ => []
def S127_cpT_L6_g1 : Nat → List Nat
  | 0 => [159682723977, 521656926222, 582444253234, 148822425735, 230475301036, 552400388196, 143471214725, 220029714588, 391820410953, 449756987467, 460793577610, 507258994708, 22896836628, 49451565062, 1217986606, 63843074138, 34197209159, 299270144190, 443383349465, 1102839822, 12204965943, 628102856762, 104185462804, 361952575688, 77139542114, 341857534008, 290493038659, 525806010410, 620755943438, 621606731854, 584166080532, 579379986495, 270710341814, 311473471588, 620344901653, 65772585052, 154964459650, 155137736757, 319301025892, 135256211542, 136245936260, 465666703583, 488225308747, 124473442428, 346280034367, 518384386104, 570810957828, 329364602930, 596272218252, 123242348594, 335786999856, 323738730514, 537910575323, 63664488498, 252104278193, 592345825518, 16268197945, 101099176047, 209210441748, 385642922004, 78845378633, 83194937447, 390634602655, 582849069293]
  | 1 => [316905553945, 16027287589, 226523283623, 404882456611, 243976634368, 12539330608, 328344272968, 484104077332, 611125428463, 326331596879, 346735902740, 72981741624, 213100134437, 317350543436, 634379567139, 279491772472, 25784877119, 419182280778, 244515471521, 258637496498, 77314261071, 110824194166, 188890677331, 529657299058, 9269477396, 177723211849, 81339023441, 163086991500, 240078422117, 94449631340, 96067321858, 125114843261, 391740850190, 110458830964, 264991604903, 529949982740, 105808986132, 113682481273, 33133428806, 574461902862, 206421753939, 291527393432, 408906170441, 251568455717, 525310164999, 69069832271, 282484604947, 393436135497, 497953013823, 150952738868, 634901168180, 201580216467, 258275147795, 381082075198, 160694403211, 379189854406, 41747677258, 261527896159, 511492161556, 421630050318, 247342629039, 608696205319, 62645862488, 362052190222]
  | 2 => [545695727761, 172886851585, 94697685101, 226944417889, 473820758095, 380999368815, 553703702668, 415249924144, 576862748699, 26586382401, 523227037768, 569281741035, 353677803552, 173015236661, 292989108413, 491801804848, 553681420390, 592707649693, 351687737394, 362093805682, 105102180387, 533079523524, 80461103177, 81994580070, 473576112142, 611502784539, 217073123378, 453222334610, 511252168767, 534651732077, 46989332, 247586553951, 38686621772, 42208788558, 202157850782, 256899481672, 338100420786, 446936711267, 19790495805, 165077713037, 397396148317, 49077157902, 225474248752, 234163404895, 409105727696, 447365185689, 72790179935, 179829801044, 637512712212, 17833918491, 479740231759, 580634935379, 44813779016, 122650361932, 209953947743, 336760143938, 423155728595, 598332670090, 173279543310, 110621098101, 433964187683, 90538704979, 305334911144, 582275235916]
  | 3 => [105008136244, 160228311178, 402538954922, 472007311574, 398394458205, 191633096756, 513239810065, 575864963114, 56338546715, 636206710905, 13773635591, 592311484471, 422584844315, 517757534270, 623510552798, 110759313410, 229988630699, 435894091990, 476592341217, 483068018760, 128989200419, 32946257989, 451642785840, 64682983497, 553596944398, 320123961472, 359547076681, 360932966503, 313875300470, 494019084383, 173046104099, 639323406548, 16561078331, 146579062821, 450305196171, 534419013845, 112923115596, 132628480128, 357191712824, 414936530958, 605190160489, 295914504316, 329901539522, 631969677421, 194674098213, 404989870183, 64631472135, 2581266452, 499838091429, 539173847072, 435013812364, 248106319886, 543999852637, 248773607587, 431355461688, 265786622021, 315791769778, 382064001049, 448780501011, 109609811995, 515651862661, 42590142484, 282874478612, 353179598906]
  | 4 => [62742528089, 334895579212, 211514425379, 45488865359, 203726389300, 341553578053, 479880085723, 620605341867, 93086679147, 110370619507, 212660388003, 274533908494, 6643908661, 235403214950, 288925417543, 42652532743, 72826421344, 443458191463, 626984747022, 189470474282, 463144353819, 485351686371, 390449856564, 153455624212, 286674518051, 400995188738, 619179409484, 440857395273, 400191520848, 407177789499, 318994645009, 324909269040, 548835819687, 295144587282, 326962970625, 387572039682, 210811748371, 226198814734, 369546166393, 395625627698, 595484868689, 629878030427, 19704315964, 148667695238, 48312746052, 83819823124, 576960856232, 584068366509, 62363336791, 107069702227, 250615103610, 344839946319, 516239327463, 337926684831, 597220458558, 222442291364, 513595670548, 537926697192, 564036894801, 54099705876, 555602214932, 88477270108, 189552001061, 345041731636]
  | 5 => [489889398798, 279927259309, 10400366612, 629287747664, 150169321499, 304394403966, 350143381693, 464815784153, 107604410375, 516695195668, 545350353129, 383385010376, 515224633427, 127918669896, 131828547634, 368319529043, 407311155310, 625955045462, 37485805643, 512955711561, 96493436976, 296020017179, 251298316464, 499614416910, 299987697701, 268391350292, 72542322782, 433316167730, 218040107015, 617704652940, 319494553637, 453177573395, 506726121509, 618833117322, 242627182612, 421527748645, 14986248193, 37700632633, 424778530823, 604281503981, 181347090469]
  | _ => []
def S127_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L6_g0 (c % 8)
  | 1 => S127_cpT_L6_g1 (c % 8)
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [1554514006, 14448590980, 20919091299, 92342648929, 57939394740, 106655514705, 153521553409, 208368435276, 173128613964, 139868438584, 179238076521, 228108992646, 43839914158, 83007766589, 123424211025, 138188881987, 77836189942, 237800194135, 10265100491, 196363419786, 238428291360, 51697221910, 94219534433, 140226461881, 186161233993, 4792844385, 41058435165, 53152841845, 113517723893, 185970852004, 190624235773, 216877826304, 218825293917, 52322631756, 53929640100, 98411544632, 126947754230, 200984822064, 151697359152, 191504777298, 91514339631, 187382300755, 247215226915, 54245261393, 199666303052, 46989967446, 84883537983, 102600081575, 49437606067, 56833474821, 86163390723, 104423424348, 148913127507, 244362969123, 59586773075, 178327585053, 204714213543, 114358419539, 228841881878, 234782392396, 235477860656, 50463965281, 144448160079, 170272751774]
  | 1 => [179727368551, 176258613321, 192471040261, 197535137875, 95160697167, 122833469678, 131778805843, 181063254079, 218459144274, 220766142708, 261001379844, 16824795405, 138129047556, 167679098963, 190639571147, 215057170590, 243659178060, 19992281242, 105034088627, 141352108235, 173143621995, 19683016805, 79409512775, 141177127219, 183452827701, 63069159567, 172145442909, 244604731719, 39514865954, 207926198653, 212275691570, 28797698334, 209697767588, 17346658397, 155320582245, 196343431251, 121762217985, 132751753299, 200576925881, 203766104267, 249779847244, 51086885180, 59127234774, 78186283071, 56799789235, 185893519665, 178792104035, 19453640950, 41719365766, 78989951059, 23561961752, 31980126413, 166270206049, 185605095428, 207361474848, 257790050467, 45970948344, 153161105613, 245445427283, 170775740786, 209439293523, 170581885297, 224424362158, 149333147901]
  | 2 => [220236677283, 53032583172, 13599244553, 85754707969, 150666674239, 237362020528, 37386518799, 80193650781, 118517858360, 235584880911, 104765129051, 208325181492, 256897581418, 100050469028, 118528278614, 85107147031, 249415401732, 16079847517, 206972190787, 44559499569, 90673381540, 148433666141, 156743499891, 233812262913, 179675332691, 247587143712, 51324780848, 151678812365, 209273290983, 76838011220, 166999556254, 203155832964, 132389798156, 187670200594, 195202842865, 59086078015, 62737023161, 210076958819, 28034334896, 137670230315, 18604556371, 28667543837, 165305122931, 175188345115, 166195691658, 70594330872, 115480854621, 164218077234, 2522873999, 22945726499, 139784224803, 226681749590, 237868089476, 27547009121, 82149245092, 107115184479, 216593531195, 247365239032, 24654184730, 106562125929, 202244751416, 1333133316, 61482729797, 223104467233]
  | 3 => [233547038813, 7741243478, 131227713655, 231634370765, 19561971989, 40979529931, 53630075059, 82066735364, 121562530110, 128129892445, 130432434262, 183783915619, 250068336726, 144928800850, 173732200692, 220758540543, 232061009983, 181361049644, 21055865111, 131656646854, 191579488339, 197224694069, 199036371076, 75169529857, 198688243960, 119919083723, 204549324850, 247738990840, 189169860771, 235458134092, 94703911150, 97581007053, 111121465605, 182764503309, 192322535523, 204963250259, 252824649974, 3193831508, 172299649025, 233954279587, 196698767441, 59423850531, 254371430401, 126619287844, 160074236161, 64996245597, 24750063666, 230885884192, 19645399126, 19866255412, 132420141060, 157268443377, 199044169791, 1148387409, 89600819252, 241627758655, 255340183797, 166588055813, 206052720885, 256597033012, 155776319538, 173087981620, 194104918254, 140582322226]
  | 4 => [5738594436, 31089295447, 47915008310, 59529625886, 102977831085, 240067019041, 260549247073, 2997289114, 244027359288, 253851861197, 17561288945, 30226841889, 63852838995, 261013110865, 176185606457, 206753956078, 20944584790, 165776392498, 91268513895, 10577969187, 16972448014, 117278572576, 117782413393, 153223364859, 184203804673, 252132065373, 16059465977, 43598414128, 88124424430, 43167842593, 110457913636, 1576796363, 247347347539, 25528303899, 39602356388, 61822796059, 100169023729, 129404567840, 164450861424, 217485345023, 139035148550, 253144334530, 11820531886, 143009055024, 161165869347, 158448156787, 143620309230, 203683135770, 251116322919, 259290497110, 8013676596, 50448171322, 79053586625, 95735120220, 103374127350, 178385584211, 185896665251, 43167645795, 161462812839, 9039052893, 211044204742, 227709354065, 58194985240, 75756994643]
  | 5 => [228516954168, 78521434205, 249030443211, 14987165962, 32848740438, 42548723768, 47564652853, 126240096319, 42983096525, 60280537140, 94820368445, 161584447646, 211681804341, 232432992461, 245808431105, 29809967201, 86472393039, 112296984734, 212077838580, 133813305400, 139559370835, 160483377234, 162790375668, 190641537107, 147146473811, 49193615423, 159515475985, 132663804107, 158802968626, 15007154232, 228224729187, 55955554623, 65689419794, 51350208639, 113741791518, 10414194945, 194729476356, 4479975587, 36117741809, 149825716323, 194203943070, 30276911394, 84634370211, 105680142581, 79275622648, 143974072401, 160726253858, 202007838835, 255978569795, 259142254896, 2204500162, 200810627325, 20210516031, 169520595021, 229577130229, 191422464050, 198673170720, 74696032595, 81500045563, 158521557074, 243315507358, 39841628440, 220790784205, 136474918975]
  | 6 => [151463526483, 160896975024, 166739116095, 79009546438, 259961192530, 46799651077, 52875690103, 237287440477, 40374042676, 173088243909, 240534028338, 39470563579, 72461975817, 146094162179, 157145497838, 13001687133, 65969258701, 235303141463, 29587144786, 169104048417, 104045609092, 182437216586, 202296066124, 7864451324, 191439634692, 249771065345, 228791943460, 256115343379, 32256557223, 148355219760, 151930601815, 174019444771, 193534099571, 188589474050, 15041233127, 26087915778, 68778852657, 46795391150, 67049750671, 94483120178, 108385665223, 28873261057, 82823348339, 207386116260, 83761496140, 61435281491, 128981926187, 203949867282, 12710969520, 30408507475, 69268341007, 169716744548, 213129429075, 62306320583, 68986077435, 44013912157, 80683991293, 182921330852, 217773179133, 76796985396, 117154185487, 11924406430, 80828563508, 244649623645]
  | 7 => [7933001981, 62417797364, 120092164347, 9090826333, 102966165701, 159295144167, 9981395007, 30717640889, 73378431236, 97929592895, 112874225982, 9142927410, 76336529725, 82090393861, 212070236415, 235898601758, 126951489787, 245860204545, 246750773421, 221342400650, 24291901645, 133603721299, 225053507876, 245912305750, 35747201317, 176262414412, 180481556643, 253803495443, 118453305518, 131194093731, 192382435579, 198768721920, 213910356083, 244136345846, 232133427287, 42312663123, 97953775861, 197404917940, 225033584723, 251012120856, 21291597998, 200073085199, 11108417795, 199559217393, 49013129504, 115671826525, 136532852819, 149258698812, 66083291140, 233183117603, 231892910177, 120810373480, 200474165334, 229362368579, 251179172111, 140177834077, 220006383859, 256859046068, 126837588018, 197364416757, 213101052067, 223514591351, 57072746615, 226621063322]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [83698712893, 128544800935, 258038497478, 3520594166, 59885551679, 69029789910, 150237806675, 153434063053, 188417704041, 8715436286, 33986773237, 189194502308, 203712495713, 239978086493, 100349509977, 34680275129, 61865590963, 256435683411, 111063400483, 159442468961, 174565556576, 119268442297, 206319124563, 109098828106, 179931775181, 248024400150, 253164912721, 165385535541, 7155417169, 218402324556, 246758834269, 74514628787, 112006070583, 39161954387, 85994176516, 124039201130, 152206508051, 176481566802, 30414274653, 97281179847, 146246140078, 56582340691, 152552669389, 245242920964, 58405683491, 89783664733, 211071664302, 215076438319, 221574201427, 249383616609, 251698872606, 4198039710, 208032628818, 54691430644, 159288721712, 159695962130, 65692500153, 71434830023, 210228478290, 208290185309, 62410195199, 116780105763, 49506681112, 98437759039]
  | 1 => [218801897710, 1416560690, 137667477523, 219692466293, 259423011068, 50823495756, 250700890209, 94902026275, 130795110453, 20012138690, 103608680606, 105834742035, 227477225591, 237926940769, 246181396643, 11380981939, 238185939030, 242150408227, 30821515427, 42778820627, 154102071540, 102752059727, 154624983298, 164282761503, 172584402994, 78804877594, 214776152405, 250006536508, 35739599040, 99416867057, 21328822525, 100827201586, 189952819538, 50882085067, 6579421303, 47954788663, 154215907693, 227253748055, 241466999061, 105053487377, 163943547141, 38781648959, 118979887180, 220870672477, 2919956725, 41286762784, 55907451151, 253693067340, 4150919416, 8719958079, 173415858422, 202710581493, 56445960242, 187585331283, 189538369679, 18901500178, 53839134802, 123036303459, 162389033174, 164618240198, 137350414521, 258489450615, 126123245644, 50719097037]
  | 2 => [53121843442, 174218936406, 132503568434, 147237830771, 221435855113, 188741714002, 67030089780, 116685144127, 187773812898, 225989034019, 68385898742, 69617582412, 103269400860, 201371484458, 135183925292, 173865828453, 223618466062, 232068415825, 259988062382, 65827635263, 123873919321, 133309530211, 201985425490, 219741880478, 129179582742, 96169034045, 201064644727, 13297516576, 66089189575, 69367431251, 157972299828, 233248063756, 82157043876, 130691891463, 258005729343, 2628583668, 211124289919, 257206583389, 216960401458, 127402967090, 217524207699, 12103647316, 185254740024, 193358725201, 238859124819, 16719282177, 24906170547, 193094615115, 226466660449, 236737724543, 196792025092, 215114580131, 6870270038, 74072391969, 151908253777, 24576589905, 223299633208, 251739963448, 11962745082, 133855182931, 91779498036, 37319802973, 60544385197, 161028440420]
  | 3 => [198117097636, 70174113930, 202339058043, 43107090735, 54683828479, 108954845342, 192754090116, 215913922805, 228655694072, 256830603552, 159448236276, 160261668940, 84580958340, 229968773305, 138458693799, 106173366322, 133296029901, 23095148707, 105195241553, 138054074631, 164858036274, 227210297596, 81696522292, 143152119894, 226876522812, 258489974834, 94778884442, 166212730932, 69740265805, 104658174028, 152569774343, 46464696376, 156682616908, 91921580051, 117193703459, 244915372355, 249349079385, 19776274559, 26444366069, 34288501028, 43297210606, 122505789603, 65128103999, 36936155310, 119357243749, 183179870520, 87429546300, 100676534348, 150140485708, 168406810717, 93866754121, 118358540420, 146043568416, 167057817683, 252540092695, 166361432245, 51041730791, 88437621011, 34154676317, 211520913515, 28925296693, 53296562481, 100891033650, 173917143137]
  | 4 => [229146493217, 233407840323, 174946910311, 2560229439, 78397833348, 163555639501, 228044832900, 28693430353, 209497620515, 215892099342, 177920671817, 213644083445, 248165892359, 78516912172, 104674427125, 1909784639, 225698447423, 168586772607, 177551704435, 223969345633, 91661205849, 243116867952, 140967936087, 49457856777, 65670283584, 74024878260, 153231556661, 185998836086, 44298338478, 165877252448, 201999253571, 36248682672, 144450060370, 152336990271, 210584666175, 238638989475, 254038048977, 24316870731, 94791729468, 101466701921, 161088864623, 58956710031, 251491844347, 57450889313, 102310150325, 207958704221, 41516859485, 151925096718, 18206032144, 186870399302, 244550992147, 67874783333, 80746053961, 118505799762, 239009988813, 241468375096, 49717379363, 74586783788, 139878924374, 182007300469, 241902747853, 243010568523, 115445071955, 210839404818]
  | 5 => [240368943191, 247030874350, 86144319763, 159246909728, 173857177676, 45237862483, 235761434951, 29904470304, 72605696077, 67459875051, 26431062113, 123099087170, 189472899352, 253017981015, 100131536979, 119533011030, 88177115394, 10777591923, 69824217151, 81387061428, 127851954339, 100689772769, 212842446909, 8155496523, 59015430196, 119888347294, 170381738228, 91913978020, 209674961177, 51778551927, 208888594807, 182099247160, 223981863218, 103865778379, 139908677713, 172603867229, 117106868274, 236290965586, 38250545405, 113675993442, 248450777171, 58201276583, 87421944007, 95482478673, 124795945012, 1457913912, 863961174, 189884334167, 202088185870, 96749748485, 135083851891, 178739675279, 41128624302, 109694419137, 137967829024, 226817933379, 175214100683, 239293694004, 257308229873, 7729250308, 189489348645, 195465773070, 90006421601, 6169165927]
  | 6 => [8554414157, 30419124321, 55833264313, 131437166678, 211921338461, 256931332396, 197596151901, 228506796114, 231218544739, 59047805250, 38347145309, 41176531212, 60742238479, 48109518924, 178908954762, 72615133520, 120858280189, 193143570611, 208866050212, 141797622063, 5772935231, 10410131702, 32378913050, 147484246320, 190102438052, 223380111697, 59976253763, 52490731583, 224843661573, 225007567106, 242542313645, 42391372007, 164439261381, 176700850258, 227792912385, 104711454796, 73017524501, 260354932819, 28553641985, 111606235367, 158984634418, 94784127175, 118620356846, 126499422305, 155962572850, 216093425716, 242933563485, 253122248909, 4899864658, 25754796082, 133666111792, 133915935026, 135382958161, 98508210239, 186229653798, 206426276003, 210844057758, 191145443533, 45643137217, 157138813091, 180204732669, 188535144555, 63195447481, 118872998154]
  | 7 => [248630214775, 132040491269, 204958335069, 130360213803, 208062578738, 34794176609, 134980763724, 107109220405, 161807532108, 240437166467, 107886018724, 122110541917, 123091484915, 134393954367, 80944496723, 174251311156, 37494784097, 145470718051, 147495649544, 15240528118, 158093869420, 205506281571, 48197599282, 86813638907, 181391982596, 113761714308, 97809006624, 134463815766, 87781474477, 91502805097, 196485447795, 220211249326, 120771445095, 233265692735, 170374136063, 78888304908, 178219450616, 215139221668, 251220787559, 172373770347, 117585084686, 243597836371, 255871221792, 93151232292, 98495430915, 138785456291, 197545820292, 255992397943, 119008919755, 135160070211, 21623013439, 137824632908, 104378859766, 216429953186, 258805203007, 212756004957, 84181254446, 167083311190, 91614412999, 217440321734, 76954468404, 22508732619, 125689921571, 58173554948]
  | _ => []
def S127_cpT_L7_g2 : Nat → List Nat
  | 0 => [59040202995, 173703430165, 73720070481, 132866244664, 142399963309, 258243494091, 233809641575, 254013538576, 60025733305, 216194875478, 70555926733, 122751090763, 228131668131, 200734605550, 18732613667, 27451523177, 64182419614, 169214410815, 191993544975, 234565796111, 164856070243, 248656298034, 97168589066, 163582115921, 13952548945, 71986315379, 255501992019, 247015735556, 257325334819, 36569612582, 56766234787, 61400940594, 140715688018, 2501968113, 56432329024, 109845282980, 186119946327, 190868947027, 260146987312, 252720513045, 186881671488, 208289333331, 239436431443, 27746304056, 219891564600, 188856074597, 200336212018, 42171433260, 204874711308, 233360982375, 249743147084, 19674759169, 192373260544, 220345139493, 3980591351, 30095638776, 51805094205, 180726136913, 2068643921, 79428517889, 134568935767, 217967231235, 65997046051, 149130117202]
  | 1 => [37605343295, 229741166755, 187345142038, 252822683767, 211085492558, 237838532901, 73888038994, 149819621411, 203872534671, 176695869645, 181618278764, 220248473853, 27099988252, 123670888565, 114791547059, 61135913010, 237701300287, 18341953809, 201839608053, 66392949065, 207639609407, 57248579839, 99016704271, 136369209394, 228717690930, 248202526738, 210216157247, 107727487150, 218906296372, 164205953077, 37587189857, 104603385959, 235317428300, 249638748365, 8485404877, 185613025361, 30153769057, 59131101234, 91332673537, 146179555404, 177247682858, 178315198546, 107705663790, 72453914827, 32692764927, 42884202798, 57685770323, 209076748493, 175706538229, 104353497360, 140786663588, 142599848215, 209503387945, 116118454436, 32030654561, 78037582009, 228932714740, 169021866304, 125174808629, 147368509607, 1104085155, 123781972132, 112169976078, 109178781782]
  | 2 => [36222664760, 103064469619, 138795942192, 54183133502, 101694308606, 215638933505, 95012061283, 204717883411, 228443684948, 98276999360, 137477423180, 144736583842, 22694658111, 58658717779, 176547233875, 239289368836, 6511329379, 49039868067, 86724247635, 101871386800, 157100736573, 243252068415, 162131018043, 122411941907, 146228969774, 259464036525, 172593512524, 193876394116, 229867913299, 252828385483, 108083871902, 61655023697, 70573883726, 83079528611, 135346258003, 203540922571, 158577262836, 208766566782, 210882265161, 156187033653, 75690344752, 155302363341, 159579111629, 52389085429, 148450508963, 181470298188, 258775122052, 79535472733, 110184694026, 120106123517, 165358469423, 209124589880, 22626238627, 66808446995, 73690972336, 109956563037, 258532245587, 32220709062, 95561056603, 72384446763, 183951032321, 193901035790, 121316049110, 175322366035]
  | 3 => [140375097407, 167309672452, 49364140206, 185542508869, 15552872715, 141178765395, 70562873427, 94168940749, 214307504326, 228459020385, 215349919949, 49096818787, 49936793797, 62222106950, 225364017397, 149405565292, 260764532874, 46582661213, 237566361619, 22184984774, 46866104372, 62013178030, 13251051572, 145172594976, 207588032627, 253498949664, 107027103859, 148948123894, 180706672696, 245370454180, 137162129551, 193582203042, 233074327645, 59231699037, 64274366702, 168875131186, 227844948021, 156824174673, 23565828097, 88477794367, 27553300543, 201479880767, 113669767231, 146136301620, 197895454752, 244057309245, 7645954242, 114674958468, 187226521860, 19625541714, 75492950318, 12201427192, 173136806042, 200718090438, 244415332653, 117486452819, 124943335556, 257391657201, 164251238703, 106160455943, 199859044651, 9126740212, 66303426838, 138039328883]
  | 4 => [188580626670, 215279927630, 187588542596, 50843615299, 245933736141, 653066323, 59665940564, 85200994586, 158434132049, 59916615697, 256711852422, 63521947652, 138185605325, 146466210074, 215417618712, 102029197362, 236753059972, 77595344931, 232405729397, 37401657536, 103168344267, 123520417873, 144255549700, 149484011779, 163513762053, 192621248598, 220042494269, 240436510813, 258412642480, 71287243021, 241441702250, 140055871544, 153796673699, 190680530994, 235921015028, 160915587361, 210527387700, 248637030691, 106330063198, 253768302675, 68495278259, 58720190739, 197385257338, 448921799, 5812977912, 95371788559, 122461684073, 244157513811, 228824121632, 76497748229, 163505832185, 165973983521, 12980649985, 171844108426, 180167770469, 224850084091, 39130628393, 86270017588, 113589682390, 118114615652, 126980980899, 173269254220, 205886980439, 209697243251]
  | 5 => [43504566356, 124780937233, 40787444010, 220746612894, 227178840228, 257679425767, 160234799470, 81777983673, 81834213462, 99849928903, 151789633588, 233116205106, 257876885603, 288817350, 39347290213, 118720102605, 173254312019, 89931186520, 168697004320, 202818453523, 217965133874, 12404719790, 217916113101, 136585216231, 62898110780, 193151303925, 68261249209, 112498966727, 200377565240, 194408153140, 9623240797, 143578693716, 40788951213, 42619633965, 49622679766, 177878139169, 229338775649, 258863726874, 80910287033, 248590762373, 181838479416, 246392619009, 237266796637, 161657192567, 9815523329, 63765610699, 109346226180, 257835335968, 1593311295, 199272693797, 204692586559, 14478147787, 78732198055, 25935544558, 83129991453, 251410382911, 89140166841, 145614438483, 3604086845, 49365319879, 185158467667, 9119138047, 49493442740, 154131693667]
  | 6 => [116789215424, 141242400961, 210805522535, 76005507318, 17776640185, 95441977547, 95895683421, 203819515986, 133857280052, 137945808979, 155482849531, 119293345842, 85200535800, 95037554774, 45979533619, 59370832187, 122469351476, 240038641741, 101443436698, 194246017401, 91998781537, 216824283367, 229698895999, 114830410073, 196002119736, 117447524457, 222672191570, 231117619405, 64051216447, 209335288147, 96204357739, 99395567774, 233713827937, 183619551233, 194852618443, 17177706497, 77195968568, 149888958708, 79476097059, 128452657235, 218893582368, 97326596301, 96614088754, 98306556145, 164730175651, 223490539652, 205009256462, 31474974923, 216282366336, 218346488022, 146823184547, 46415806628, 206162886737, 8506310706, 25584926770, 39487471668, 82399330367, 124016525521, 128994181455, 190505615601, 170327408910, 180674756640, 45485064365, 83202998355]
  | 7 => [128571998490, 177645748238, 213652340819, 62890508487, 129233584178, 239643721891, 13730644085, 136484290848, 179131908468, 108988465413, 111446851843, 121586057487, 136727429370, 238864761100, 243645743412, 53396242537, 96332677202, 241138663811, 74286039103, 104550236223, 107186159968, 197772312658, 231292862753, 31301828793, 43835654276, 12412125445, 146327797813, 173064716381, 178345148466, 227701096498, 104981463202, 233082519596, 213840953612, 202512728116, 70376620186, 192313295129, 158100160596, 171637866760, 4909891833, 187582185473, 14007992321, 171819270230, 126400594178, 191170740523, 74061119662, 141883277611, 74951688269, 260320591922, 21572616268, 102027100469, 150940549203, 408158411, 202640588852, 71279640669, 153700073547, 156761063622, 200198783179, 52688978084, 72170209343, 135567245572, 905445618, 15282667734, 45192577227, 51787071555]
  | _ => []
def S127_cpT_L7_g3 : Nat → List Nat
  | 0 => [86279782660, 144279208197, 156561244398, 224098779255, 153689980981, 218594410497, 113694408909, 198148555081, 81899815005, 139831410982, 35740713023, 85905506565, 114792792419, 195792535635, 61384032580, 79126397060, 38736035903, 100166402327, 28675080350, 64876642561, 258935750761, 41294037252, 180642119854, 27262714112, 34167980270, 183723425878, 19877462294, 100983504959, 199883686052, 231135510844, 104501477459, 114073534540, 137278062674, 257037697270, 259593732276, 118292676771, 25893601330, 82848448808, 166315557112, 260055564338, 253628055903, 17549754639, 128180093043, 177860640861, 198721667155, 216184848398, 152659624068, 246998630487, 17095983108, 182774137100, 25941049394, 112912040029, 3894411268, 189026402354, 159989366834, 32029671685, 121535463702, 129165099142, 68582768723, 39857160252, 75511759103, 78041055282, 241946263790, 217730842804]
  | 1 => [72374944015, 91245183181, 180992082105, 247752294483, 173252214819, 9649979623, 160523878638, 207763210292, 5789843659, 41510699307, 51370459140, 135542276211, 97253589089, 101350768723, 164092903510, 57079562425, 233818096002, 92603088989, 169934913777, 228583866573, 23191224573, 214741483725, 151972479069, 156213444684, 52840497279, 9402908928, 89232769314, 114292686930, 146432262231, 252040446084, 2879193164, 183054041092, 23889576217, 167407976699, 179600031820, 210365710419, 191536103662, 145843748946, 79970041939, 50682528059, 92958228665, 128036110419, 163849633930, 253243490507, 7444234341, 93848797289, 146101305437, 157090840611, 54591225891, 202118463793, 34023014497, 100125900883, 43681906947, 188512010337, 1617952932, 119349510395, 129497104467, 145989107957, 156665118966, 179500941580, 155067089003, 174803714147, 175997059158, 252141633874]
  | 2 => [69391876427, 211132285131, 3318743219, 79160869119, 121707167871, 131931898219, 232850129171, 231127908551, 21711683789, 181168701516, 38638321714, 70363250880, 238468399309, 9867559126, 245502312541, 6825771258, 14783348941, 80281141590, 249774145619, 196961042746, 212170702900, 47572189347, 101754667269, 116027949138, 129994522822, 224577847510, 191504187468, 199539228857, 148187119697, 188312059980, 38774571256, 132372562035, 172111757411, 258151350365, 60847423587, 71018414415, 250930528338, 122698989572, 129218904116, 99798352010, 185678233635, 81238688087, 112030056534, 70314688562, 236054642789, 29643440415, 42487054550, 128016449599, 164074422577, 80136831317, 192373260446, 218545193042, 250436518159, 6197018870, 158357848381, 19108593939, 7732723963, 64817398004, 19905577053, 140432572664, 189591781426, 7178551379, 237863043147, 91598618838]
  | 3 => [194930802855, 247443554360, 61688316058, 195017703517, 223457313069, 48295510051, 154771521586, 162949562632, 199572717651, 255896584527, 12400853146, 107679777121, 240369139965, 69059084374, 71818084679, 131169845329, 6347685938, 68851335249, 152925700259, 99508617309, 11883511935, 133194973483, 189551083576, 252625551667, 25860833387, 116872642815, 119617225062, 253123559588, 19539427410, 27984855245, 45984907541, 193869054328, 29590618164, 150989242418, 207402500195, 110538391639, 153725042933, 95505088787, 195484844237, 5929107573, 98072789068, 138819731727, 77591478532, 148938752246, 178769428647, 138265559123, 43984486450, 130098397261, 70401261747, 108653510712, 135010386200, 196831019009, 19507642420, 50860130380, 80963240022, 164687642940, 104023851060, 163138896034, 24321917107, 42469294156, 90380894471, 105486024942, 174006337787, 24339349707]
  | 4 => [127316918335, 122666352814, 123103281189, 248349393142, 212329300044, 46525710419, 51644334098, 229246632019, 10519576659, 105929965833, 243761152259, 119884873821, 158209081358, 160677626104, 137490465047, 219715338343, 73450913995, 174085832972, 208542892125, 236105957473, 84971749622, 124798370060, 154907967615, 184232706066, 188286435668, 235810324612, 166863241461, 172574769516, 101366759629, 175071494194, 193724678404, 208735174657, 3475177635, 34892546049, 200512962623, 52351860898, 204193202177, 53393817845, 176507191564, 185977012487, 223140381057, 242859049215, 80605872398, 221467902271, 158874861773, 13289521416, 105692004419, 132534042875, 48540549432, 214525804607, 74105684132, 211270369443, 95342494023, 105599992067, 182021980439, 132225957907, 27762032726, 34585116949, 119639703649, 128140312740, 82261180498, 22069510347, 39277822049, 80394846480]
  | 5 => [255816892684, 240739877168, 28284551347, 34627321949, 112100311238, 216910266730, 232500560045, 35964649571, 175173075213, 103052804189, 195968368888, 82937643268, 121187205305, 33141293119, 176821108941, 232397668613, 236045992012, 77690044502, 40615477347, 53256192083, 71014481964, 75689296081, 232453767450, 216097357825, 88619876449, 112399745107, 60571582481, 3618701375, 14429454582, 97058029856, 150365929730, 99115073571, 6043533395, 37942657107, 53904933110, 59354775605, 121204244532, 246248767506, 253695557878, 258490105919, 15410987027, 38187696424, 49716330809, 59296776371, 180584186099, 252107030692, 7635337279, 55451713537, 98862301360, 234519527702, 247496048898, 57246548153, 224504578098, 243989413888, 202097492049, 10131472628, 10918953218, 112504668292, 244404715693, 124452927, 42708041791, 148995506281, 157671293009, 119910367288]
  | 6 => [168449278125, 24425791756, 29923410125, 63052775510, 110414987357, 54917988402, 30971134004, 174102085714, 197783519246, 12565872902, 54971465847, 58052182098, 69918064644, 180121305329, 206776303825, 152195235937, 232987623443, 141563461817, 193625981014, 74144350405, 55993827502, 181676867822, 211331776773, 110298333260, 127300468773, 171404820533, 192954761298, 73884631378, 169029664867, 209673060656, 32186368087, 96140984580, 53212348509, 43247730820, 247939531141, 16002711615, 108805619839, 187015823645, 209760092365, 212927643649, 166900269132, 78159806725, 197365399612, 207183544668, 6841630964, 18281136386, 90742456321, 180353433773, 234234314769, 141129875470, 153136398671, 180809171182, 218151387186, 250997375235, 71377682531, 179937673299, 186004996146, 3712549018, 253334257869, 41207070835, 60370780246, 63129780551, 199327809739, 68024991958]
  | 7 => [64386629960, 177458643295, 71477231920, 29597237304, 50631737590, 144237396131, 26197885012, 50110726347, 189039050990, 59994669297, 118015852797, 1544880371, 197083857137, 223996346444, 48129900822, 149474640171, 12598706295, 46588494132, 69851611397, 246362276118, 68171333931, 149426733155, 196582768703, 236440125492, 44920340533, 101972508735, 240213688580, 68775051594, 99683598433, 140608077939, 77429342454, 130119303186, 131475833063, 243580796932, 175950528644, 223779356732, 260525785370, 18755616851, 32250200344, 45723681074, 93871145220, 224813252658, 258674262131, 84121288704, 111048655027, 204364185865, 218585497681, 10979442916, 153257115763, 217346408565, 209211818212, 216015634436, 69083725824, 72274935894, 232656142396, 25592594605, 155880194180, 223573049523, 3088121971, 38140707111, 132062969963, 10123870463, 16699425036, 47510257902]
  | _ => []
def S127_cpT_L7_g4 : Nat → List Nat
  | 0 => [119845748890, 196301160645, 37075943618, 113453367643, 170492559628, 181197734091, 163565928511, 186581319699, 248904614093, 120298078258, 139143282740, 91596652792, 159513903374, 206129987738, 116110065932, 120362369284, 104894431318, 121796362293, 202825269335, 13289324807, 36383424599, 85526249812, 106479616199, 90123468915, 134196297811, 196358439186, 49877287115, 158743527556, 63501041699, 176810688798, 213710667811, 132744741069, 157547364613, 80211083437, 183876583707, 185869336814, 80921428003, 191824658704, 11576606980, 20611203343, 74890936505, 172799820011, 153295126645, 154005995606, 9058713754, 225770930257, 76141363281, 186467418162, 202904502354, 242437783940, 253057761363, 156554952718, 224322650430, 230688293007, 47624224772, 256338427956, 205912932661, 89935118392, 171332141326, 255704891590, 120791630138, 166484771085, 246115795149, 157702684728]
  | 1 => [173617119561, 199639040019, 211318931538, 19316736276, 232243265804, 232942665825, 22822191332, 29415899379, 194588049443, 254674468945, 46940487681, 48323625010, 138983047311, 205287326076, 225483948217, 47831056557, 139558322453, 218207617123, 143318974483, 191241716087, 227063365903, 52759756837, 212101431493, 59124088913, 251832893523, 11699159122, 206787903575, 114506989773, 250394313077, 45216628982, 208787210454, 205745422586, 26113867859, 103648657523, 198558023730, 57456329025, 639500529, 35085746262, 34263400739, 99776004193, 32973193313, 166528811058]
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
  | 0 => [165453496403, 167064633425, 315384529297, 327537787233, 17706844324, 86758064519, 144978936218, 156121170001, 215907828001, 236991873121, 240222339440, 376059724065, 379196080481, 424849506575, 11581915300, 336579527046, 77535445074, 89474072985, 132458086801, 70634963352, 121617711365, 229523390742, 294635831428, 335949595021, 385806565689, 9334030399, 200986132778, 224004997397, 294118621586, 59936014618, 191544951123, 351146213475, 372741570791, 144311320657, 173226131687, 289145684244, 75116708237, 215324229930, 272466968952, 324783571320, 326798999649, 134163792273, 412545581153, 64569213184, 97020411987, 242712248609, 307620086171, 45730103701, 27357151396, 91202912461, 155999338579, 229895242104, 286486102357, 251363590545, 356634591331, 162970141076, 367098659155, 144131031271, 187434336649, 201198403815, 360438366544, 391276003719, 110552416576, 133432082663]
  | 1 => [221688627536, 168055668984, 235849777234, 287876448388, 200935801242, 403583795609, 94290182243, 298739957859, 87315513427, 177552883794, 260560715839, 296554791312, 335533506963, 136073052243, 278220374180, 168668430418, 196783767955, 433934434696, 209529602129, 295184695688, 123221508493, 341912781042, 25000280376, 170374135890, 253315514449, 189870506083, 177649942821, 337017634913, 73973957008, 140446597202, 322696446049, 326657114193, 287573934162, 351716442401, 99235529107, 124927213965, 65824227589, 294445908065, 51821543655, 94999675277, 214148120888, 277249524051, 220628320338, 242127012237, 431270723789, 101741691256, 228486218040, 251985002578, 272772497572, 304210837636, 218866123064, 334950301777, 436829159666, 52778369283, 67699736673, 336837607505, 351507054691, 206074413287, 281002049938, 113275633906, 192166691103, 265486467153, 22579315016, 335413706849]
  | 2 => [24581701775, 34134622610, 336846848082, 14961606799, 48375398497, 232924643633, 223742394709, 163566911730, 233392898147, 291399926157, 174317765001, 143639970081, 213860286545, 2928476499, 266567483702, 383194824785, 429246251321, 291382362276, 27296333923, 153386811489, 254421172307, 262544556175, 96075383137, 115016401171, 168413364485, 329465659654, 335880454148, 46992720131, 137272557958, 264851619972, 439984783457, 107939889491, 188930851206, 97717256335, 352638796081, 284195422439, 387717398591, 394537861459, 145228955791, 195978133779, 440942133561, 286190862512, 358982549567, 364878430459, 293942264198, 370718015881, 30588273016, 176527114517, 342270476585, 52447019297, 267090264146, 82246566264, 85436530864, 300976636109, 355159244881, 73180250244, 420449943842, 73485254912, 402930073905, 259952738401, 275417137235, 103113752658, 256578027583, 423859847250]
  | 3 => [426396287108, 158202986701, 268795969618, 338268586377, 389475598646, 187257979256, 245879078993, 156309520589, 214505816403, 229970215232, 238868430930, 421118279777, 425078947921, 47578546574, 57666830733, 211131105577, 216545427555, 358239174737, 385995767890, 313318244449, 200432156933, 253445538194, 374472704205, 352016859426, 344205361316, 20895760465, 333260980356, 415972589968, 87341465732, 243669205394, 397133480167, 248411193743, 311110533252, 234724917380, 104919466386, 164094083349, 206721450282, 386434531559, 397728874758, 407631691858, 3006660690, 342522921219, 148112343139, 345780191396, 389030412420, 237521076495, 165980471439, 282538737745, 362184769933, 194734588068, 432549331342, 435268681810, 14471135542, 95138938977, 161451212964, 309288304739, 136984920457, 196405756191, 290449195404, 62341317009, 146797232225, 391069499682, 84433633590, 291740057805]
  | 4 => [13724221523, 26818380104, 186785661215, 279750246810, 65657045387, 119439163651, 404748697968, 32357089678, 42871554111, 229110186083, 286941708387, 359984595221, 17198285128, 220432826681, 312282120273, 418716516603, 81195172208, 208475259279, 235161321880, 158245388647, 291783180593, 228644815125, 416938197267, 140273844510, 251808645217, 410683048225, 17034772739, 54766928143, 187164983395, 1913520441, 166039847240, 283198030083, 280459477359, 147142476088, 210256462229, 365236125901, 100314448225, 131486450032, 441502859657, 79014002770, 90694353249, 196345659663, 29793190093, 48711073873, 308657389799, 19740098642, 25721110923, 407947510022, 7422869735, 414801527073, 22022521074, 354875474328, 289630323093, 322696184120, 365375783174, 176199106703, 274984665386, 369764663395, 24689770806, 208522379361, 271720251669, 435561103673, 218255327535, 313937625363]
  | 5 => [322914877847, 358374572129, 12657492100, 131767468263, 283307737386, 373838970963, 201535586386, 219883438392, 354999861311, 35395141863, 133627379855, 405166752152, 62785847378, 163075457363, 344300912721, 365237109023, 118791667855, 2328953224, 91166474517, 336416342383, 340469416134, 428371542247, 108367446275, 127029674270, 212227981517, 400787374459, 411740078177, 174613201060, 261745475982, 386505638031, 104667938897, 128551879046, 218782106009, 349077832070, 380261892501, 35501179274, 78819033486, 431878504699, 133036638501, 425385722166, 57840959765, 229477712213, 157715267665, 246534176867, 336249159969, 67928916132, 193877246208, 325351047527, 80524738958, 382924816783, 242393547128, 232847049016, 427801116877, 150349021593, 197724537230, 202633642160, 292278174100, 356676862033, 93602644067, 184207474720, 285203300650, 136741257313, 396426281158, 112146055251]
  | 6 => [38883099022, 242631573802, 441472778445, 21094072484, 28942532751, 200170668427, 289178386768, 400468869511, 288146653496, 318182195477, 421987745891, 75140497572, 77523189859, 223845089684, 53915287728, 230881493328, 283213103335, 290967126357, 364622970977, 189401661849, 213672132689, 276627847, 385360986415, 416929743053, 125875257697, 134822625379, 264273527187, 315053244647, 378434355536, 410804813988, 265688055905, 319887900949, 384632946769, 118161932370, 311012491428, 249801408851, 309798306199, 413949362418, 48477372817, 80172810339, 205976633747, 133711331625, 362674454920, 437087699221, 124010889464, 164496802048, 220241133907, 62930878871, 304377561480, 48663167266, 78049902869, 115062014239, 220417818913, 99295756464, 185892012352, 306944213089, 395362500949, 262897729940, 297740927317, 202606838154, 236350079315, 140202213681, 170877255928, 273956929872]
  | 7 => [384508559619, 27430551684, 212761444449, 118392160487, 203141349473, 297868001522, 312981848470, 421104386111, 423543636374, 121028346184, 167314522451, 97550860351, 166068814086, 298365288760, 157694427475, 203691131221, 217727107334, 239050883320, 18970706273, 182723936487, 369808245135, 375657464105, 388742316360, 58257440867, 125299392851, 52103938345, 114392629546, 176032055472, 255793561912, 274450153749, 93963485283, 347452998024, 122940817807, 170103341368, 353316897158, 363374051409, 11707875724, 84687716434, 96123486521, 335134916772, 213332656526, 256137101393, 147842138175, 343696802182, 16486301759, 121310478567, 180471529765, 229665014151, 232844034442, 294667682082, 424223179064, 81243275553, 194524414305, 436323746090, 39240794509, 60077637968, 238106312935, 19777126497, 46738571655, 102395216169, 226834120952, 333951271009, 90990117007, 422433194083]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [1501167975, 30567366887, 187054096779, 307959562581, 336331079844, 246632612216, 339006849286, 288504349011, 377588088975, 237012517240, 35172778387, 226078753078, 307734184275, 429246382223, 48444277127, 117454471366, 119515906212, 265387835733, 288397590759, 183999594660, 277737046326, 131422028172, 296041251126, 200766587167, 346112589956, 133573706120, 165644075399, 222926930321, 31179211080, 104375386244, 215768826146, 247337582756, 414307057961, 94467784787, 409466503311, 102012944784, 168604795056, 272465461655, 320418873680, 382748459318, 236428394789, 404725170259, 56973787217, 133715722647, 181713305996, 364109889633, 227000648081, 383454347659, 43324604714, 49020862784, 297736995075, 213020442723, 216681873489, 422886506785, 40717058325, 94982897962, 104150729108, 194181333297, 359278248256, 61511106863, 76258541631, 112519086311, 42671997214, 43433066496]
  | 1 => [322124579152, 139664425350, 183482384465, 218628096231, 295514014099, 426873258381, 104675279201, 127223922787, 31853772882, 31973048518, 69552767207, 171234951429, 190247469345, 112590585955, 439324377424, 344169906273, 33579860368, 393914941832, 168852717700, 199994310954, 336292085843, 98221883669, 109815464289, 225363099747, 18528206929, 297219719571, 298722984275, 301598179425, 311183278177, 91930427670, 290845163840, 301563183201, 414419517843, 13452640355, 116929134624, 259137273938, 345538363623, 395620647304, 103263830221, 332475400591, 169541959844, 256151257427, 299846402335, 345234997525, 172409225618, 195972694079, 101059723523, 141460177295, 193725661583, 200216084878, 438596337763, 213690352013, 114112332178, 272638738513, 416824557650, 123280949412, 372871987477, 72632500624, 429674529165, 375344726099, 401766744145, 183109550162, 121852002436, 227191816453]
  | 2 => [250257408271, 58850607445, 246263971903, 371377635725, 441523700109, 16632315986, 114908135487, 194243330212, 65724940387, 96200163736, 322024636810, 149721252235, 200477049063, 303185527163, 319559303450, 329897804096, 365610729754, 7428047241, 10971513227, 292486578257, 370163253347, 432373104737, 59879325779, 66347991329, 138253107431, 209810358673, 261573443667, 138022879519, 396616335758, 56486592824, 71295304085, 150689808548, 265876275601, 38608503179, 131417702497, 108144886072, 306772508903, 157187768722, 216126521664, 169696231655, 439106797572, 85970780499, 181783363986, 5558960333, 63928926307, 267408638128, 377874088198, 4259185030, 213156299064, 414453072269, 192889618515, 306971410529, 366134820927, 409215893603, 254378573923, 354410037507, 74204905873, 148547895395, 271973155206, 41931571553, 50503483785, 146125684879, 261524488531, 411703181640]
  | 3 => [315103707217, 406210609553, 66080866645, 117739159893, 281904218193, 79192719459, 130275606610, 412810215821, 442591740001, 246020702290, 386798321977, 71978713170, 165288870264, 434713919571, 40227897508, 122052411728, 222750572885, 30498881619, 263419396260, 63094259794, 155375305102, 400020013153, 200573780365, 335186624802, 437884027190, 162883240334, 218120847459, 316347515122, 175838658872, 357559107666, 172963594650, 17647337869, 24133501326, 136761442447, 305648566520, 340842578296, 225826111620, 64799965266, 119165812941, 385143865508, 386576155026, 105026158990, 290220146852, 356742594939, 371060572241, 421245419762, 217122275425, 130568421540, 181999763538, 19353043341, 80665247908, 203649712530, 49849172067, 442420953170, 102291210337, 423912669494, 424523006084, 171675353427, 255129878826, 115054149714, 136552841613, 153949503585, 94260953377, 209052893265]
  | 4 => [352383467779, 344780898403, 387639673008, 396974031245, 56844288339, 172477514129, 279891870089, 325941789078, 34154741892, 205355418002, 249214075169, 108502581587, 113670488145, 229376131153, 21288976447, 33727775121, 315242840357, 357677728134, 44464472196, 96965427593, 258960916577, 322555216103, 331714330800, 359995277395, 69386174735, 201649488225, 17465671761, 183929208832, 229839536225, 415201820815, 403517735173, 213513994579, 54948331927, 79448834253, 98671133065, 426798743944, 153109528863, 156432925083, 250993443192, 369931583520, 108286115921, 215870931337, 405393244257, 23951573091, 244101873976, 31095718052, 203066769613, 360708768047, 62839193861, 382113153286, 17121869956, 301418479875, 380991242323, 416565887251, 208687857746, 263247298659, 362152132671, 438105997710, 150364749967, 40197357711, 69938118738, 248841568667, 282143227967, 351453184081]
  | 5 => [369904582898, 140744654991, 261883625677, 233058599311, 335544320320, 344442536018, 358707691825, 163240935821, 316705210665, 180804387047, 207198355742, 35154166065, 24491196813, 236696305961, 257920401784, 306006262021, 404826030212, 4618387746, 97575108690, 161516093522, 268291866936, 366216741262, 234201481493, 58248134968, 126469865553, 166000066865, 154378567777, 142157283738, 126832476408, 318285676626, 422698680551, 85445443889, 163221798994, 442123092278, 108931645779, 130809200999, 315544109153, 432502997302, 24444207483, 280421597266, 207744073825, 254320509240, 58671890637, 271012003983, 326912508190, 6437077251, 103421509908, 195006103800, 200713044065, 252371337313, 277886140757, 294934020486, 211748782392, 302310162709, 316014395491, 369824104847, 217270845671, 169287877006, 199268302929, 212092321873, 259368943914, 271195111817, 50415992975, 62376116583]
  | 6 => [243981549667, 377203786014, 249748848938, 250622902562, 357382750305, 73040855442, 231612809421, 336646177163, 7844266127, 144158359931, 176964567121, 182789341432, 188249735544, 366195638353, 51179618697, 342328475747, 36145397843, 47666889057, 17306288191, 186165887181, 190819139887, 326019842129, 417438499144, 201205481879, 272698769489, 6607339601, 125314203730, 206707949649, 101582766212, 142908588439, 194449637755, 340700168274, 229358960772, 2396651751, 305108877517, 372168261796, 392533639481, 171724046626, 355017818424, 273895391331, 314096484449, 319196299659, 122386055471, 259661955277, 408651038997, 8064991626, 307109691474, 140969246951, 319438717240, 351417729107, 168359952466, 268649562451, 347263402273, 380565061695, 435071352931, 37606195442, 212021412127, 265483976868, 350940430468, 422152503377, 42434036040, 412724756757, 90107543757, 120269766907]
  | 7 => [108866306212, 261215420815, 185984024983, 338672025913, 354427863317, 406025535879, 202918527375, 252800401505, 312948031587, 236438159696, 272530932024, 337824121200, 161438695727, 416707510354, 17529176377, 33055441158, 168236745112, 234396844196, 262910837048, 338980044832, 353179074724, 411087208547, 106653810893, 115930104161, 157320347890, 47200469398, 300769411334, 306165907553, 156171305358, 9039511651, 78461272459, 211533300115, 143331885461, 20164379019, 94752014614, 307778224227, 382899585418, 69021008015, 172940722352, 309934227687, 56850645223, 207611625714, 241732813031, 299235278852, 173213483140, 369557241937, 397503299861, 282125205845, 230674989345, 245993963919, 222240047391, 109031325795, 272505110869, 330034643149, 410199523736, 52652671304, 244574716047, 246218228121, 166914621846, 21226979618, 93065380150, 179668320543, 352571556238, 382954438788]
  | _ => []
def S127_cpT_L8_g2 : Nat → List Nat
  | 0 => [6571884627, 10080944456, 12441813304, 137207415175, 64100106552, 360779350326, 368432316698, 421952225674, 223736037458, 27747811641, 311071998355, 415372411287, 221313368320, 395534467349, 63239815563, 72271855748, 239285436713, 83410812991, 217205899670, 150708879638, 403530711245, 126148739425, 232445968791, 298796777734, 148667040021, 287946178956, 319714296212, 391414874502, 167731069323, 169111519544, 183624007957, 290076557543, 291466117440, 372317225059, 412518318177, 32114672015, 37963890985, 189933813965, 259048800353, 123107410151, 83577012577, 229675303240, 395726356742, 432747053315, 697565461, 104503115875, 30821253219, 441928384516, 18154848531, 178025201962, 234151674263, 336803332195, 41116107144, 160113885281, 318335549537, 105906438308, 410887717200, 386473984262, 409136463953, 98388935035, 308715454561, 91623260558, 2403270933, 114666963283]
  | 1 => [272888627539, 54617571332, 119676010849, 203124965439, 428443763001, 251804975247, 346457440527, 424389181722, 33326367118, 114843648289, 154725580943, 263268532563, 328822423716, 396061573410, 119603069205, 303463268495, 353578909994, 3216245046, 150281191699, 211101089935, 385982857619, 58216480932, 130775908691, 157678043433, 111330525582, 203306238084, 69396726066, 292455907727, 300669337990, 398727840033, 242399248659, 291141845282, 372108951757, 118838460814, 272302735602, 253416243263, 243585450255, 408474681487, 261603787000, 43552276884, 163703292175, 207969321257, 294161613199, 435736019336, 60981379470, 101217534051, 413323887001, 292628201867, 87237328995, 67031597139, 68398219569, 193985053048, 411361411471, 435114213666, 42920640913, 405655847011, 57699270737, 109701759371, 277637824879, 1440809059, 76401803662, 350012571923, 421859950724, 21584675136]
  | 2 => [388419027200, 124090843527, 399133114532, 423356400014, 89179685261, 148714815652, 45889421393, 265985261873, 111407464843, 320069042352, 394622337229, 228377100385, 87901208835, 263729774890, 191187190072, 228607263115, 358201622805, 405980119040, 182930178387, 219451883797, 26403143844, 119668998375, 202160013651, 422381224018, 51467583719, 116014645424, 181832646719, 85996077457, 354179809343, 419798188131, 219746533681, 27999535496, 247088873749, 68237197598, 137427877970, 366740898104, 376934302093, 397771145552, 58416890192, 174968996150, 275983630417, 337647763654, 368932553094, 320491094407, 357470634081, 308732887337, 323730276614, 79130984530, 183609262212, 441866190931, 32019644703, 150903718224, 12984713609, 91980956045, 330937204835, 37651152979, 27263107277, 258535719009, 416757383265, 200781463893, 33684062605, 91981873295, 372866285971, 396419268928]
  | 3 => [111107702865, 377891193191, 407137288289, 372013465699, 442069811475, 137031057695, 262248268152, 374647947428, 301546799167, 305790189966, 65660780805, 154893615185, 129449066896, 238595735649, 423629029663, 224399786376, 376335171925, 432161292371, 122863747470, 224247087416, 254041653576, 14203355448, 305699946824, 193148813651, 196024008801, 388050977164, 251663155611, 351838076991, 386714370368, 122206421074, 31192908007, 100371333201, 383740215606, 153563103314, 435471909184, 124569452942, 383832555652, 150577086803, 268078809416, 22764781667, 40939749729, 229136793913, 328750727547, 362187981075, 20342571151, 76759499149, 276891763000, 410711359816, 16784818257, 241769251214, 280795087161, 379151188358, 108116181389]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | 2 => S127_cpT_L8_g2 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [3210566107312, 500794786067, 6401691549927, 10196871610544, 11708126265619, 885439398064, 1235683901521, 2380278661296, 3411648249937, 11554542452967, 251519566000, 2928442802352, 4227155492963, 8249390792935, 1648024420627, 5098328490160, 5923149578515, 3415558979859, 4774669189296, 9320487190803, 704976584935, 3707032240359, 7877426938131, 9740731678995, 2497313898672, 8131230499091, 4412854960359, 5907833946211, 7797182103651, 1043784335536, 2231715627184, 11928830214225, 858057277616, 6986026451043, 2617711132848, 11850929274961, 2035216220336, 10650333282579, 862926012691, 8284643590419, 8554658594915, 10603240947987, 930185543779, 8770653454512]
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
  | 0 => [0, 1]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 4, 4, 4, 6, 10, 12, 15, 15, 16, 17, 21, 22, 23, 24, 26, 29, 30, 30, 32, 35, 36, 39, 40, 41, 42, 45, 46, 49, 53, 55, 57, 58, 60, 62, 63, 69, 73, 74, 78, 81, 84, 85]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 4, 7, 8, 10, 12, 14, 15, 17, 18, 22, 27, 28, 29, 30, 35, 36, 37, 43, 47, 49, 49, 51, 51, 53, 54, 54, 57, 58, 61, 64, 68, 73, 75, 75, 78, 80, 81, 82, 84, 90, 94, 97, 100, 100, 101, 104, 106, 107, 109, 114, 119, 121, 125, 128, 131, 134, 135, 138, 140, 140, 142, 143, 144]
  | 1 => [146, 146, 148, 154, 155, 155, 157, 158, 159, 161, 164, 164, 164, 167, 168, 172, 173, 177, 177, 177, 179, 181, 185, 186, 188, 191, 195, 198, 199, 203, 204, 207, 211, 211, 213, 214, 215, 219, 222, 223, 224, 227, 229, 231, 232, 232, 235, 239, 241, 243, 243, 249, 250, 251, 253, 254, 257, 258, 260, 260, 261, 265, 265, 265]
  | 2 => [265, 269, 270, 271, 275, 276, 279, 281, 282, 282, 285, 288, 290, 290, 292, 295, 297, 299, 299, 300, 300, 301, 304, 305, 306, 310, 312, 313, 314, 318, 321, 322, 323, 323, 324, 329, 330, 330, 333, 334, 334, 335, 335, 336, 337, 338, 340, 340, 341, 343, 348, 352, 355, 356, 358, 359, 360, 361, 362, 365, 369, 369, 371, 374]
  | 3 => [377, 377, 377, 378, 381, 383, 385, 388, 390, 391, 391, 393, 394, 396, 398, 402, 402, 404, 406, 410, 411, 412, 413, 416, 418, 422, 423, 424, 427, 428, 428, 429, 429, 431, 434, 436, 439, 442, 443, 449, 455, 457, 457, 460, 464, 464, 465, 470, 470, 473, 473, 475, 477, 478, 481, 484, 487, 490, 492, 492, 492, 495, 497, 500]
  | 4 => [500, 502, 506, 510, 512, 515, 518, 524, 526, 528, 531, 534, 536, 538, 541, 542, 542, 543, 544, 547, 547, 551, 551, 555, 559, 561, 563, 565, 568, 572, 576, 577, 580, 581, 582, 585, 587, 591, 592, 592, 594, 596, 600, 602, 602, 605, 609, 610, 612, 614, 616, 616, 619, 621, 623, 623, 625, 627, 627, 630, 632, 633, 635, 636]
  | 5 => [638, 641, 642, 642, 645, 647, 648, 648, 649, 652, 653, 655, 658, 660, 662, 664, 665, 666, 670, 672, 672, 677, 678, 681, 686, 689, 691, 691, 692, 698, 699, 701, 704, 706, 708, 709, 709, 712, 714, 716, 718, 719, 719, 724, 725, 726, 727, 729, 732, 734, 736, 740, 745, 748, 750, 751, 754, 755, 757, 759, 762, 763, 763, 765]
  | 6 => [768, 770, 771, 776, 780, 783, 787, 790, 791, 795, 796, 798, 801, 801, 804, 807, 810, 812, 816, 821, 823, 823, 825, 827, 829, 829, 829, 833, 834, 836, 840, 843, 844, 844, 844, 845, 848, 850, 852, 854, 856, 857, 858, 860, 860, 862, 866, 867, 868, 870, 872, 873, 873, 873]
  | _ => []
def S127_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 3, 4, 8, 8, 9, 12, 16, 17, 18, 18, 21, 24, 25, 29, 30, 33, 35, 38, 38, 40, 43, 45, 48, 54, 56, 56, 57, 57, 61, 65, 68, 74, 75, 77, 80, 81, 85, 87, 89, 92, 93, 95, 97, 98, 99, 100, 100, 105, 107, 108, 110, 111, 114, 120, 123, 125, 127, 127, 129, 129, 130, 131, 134]
  | 1 => [138, 141, 142, 143, 145, 147, 151, 152, 153, 153, 154, 156, 157, 160, 163, 166, 166, 168, 172, 173, 176, 181, 186, 187, 189, 193, 195, 196, 204, 205, 209, 210, 211, 215, 215, 216, 217, 220, 222, 222, 222, 229, 230, 232, 233, 235, 235, 237, 238, 240, 240, 245, 249, 250, 252, 253, 255, 256, 261, 262, 262, 263, 266, 270]
  | 2 => [272, 273, 274, 275, 281, 282, 285, 287, 288, 289, 289, 290, 290, 296, 297, 298, 299, 300, 301, 302, 306, 313, 315, 318, 321, 323, 328, 332, 335, 339, 341, 344, 345, 347, 349, 351, 351, 353, 353, 355, 357, 360, 360, 361, 362, 364, 364, 370, 372, 375, 376, 377, 378, 381, 383, 386, 387, 389, 392, 394, 395, 399, 402, 404]
  | 3 => [404, 406, 407, 410, 412, 413, 416, 417, 418, 421, 422, 425, 428, 429, 432, 437, 439, 441, 443, 445, 447, 448, 451, 454, 456, 459, 459, 464, 466, 467, 468, 468, 472, 472, 474, 476, 476, 479, 482, 483, 488, 488, 490, 492, 496, 498, 499, 501, 503, 506, 506, 510, 512, 512, 515, 519, 520, 521, 521, 522, 526, 527, 527, 529]
  | 4 => [530, 531, 533, 535, 539, 540, 543, 545, 548, 550, 553, 556, 563, 563, 563, 564, 565, 568, 571, 572, 574, 577, 581, 582, 583, 585, 591, 594, 597, 601, 602, 604, 606, 609, 610, 615, 616, 617, 620, 624, 628, 630, 631, 634, 636, 638, 639, 642, 645, 646, 647, 650, 651, 654, 656, 659, 664, 665, 667, 671, 672, 675, 678, 679]
  | 5 => [681, 682, 685, 686, 690, 692, 692, 695, 698, 698, 700, 701, 705, 707, 707, 713, 714, 716, 717, 717, 718, 719, 721, 723, 726, 726, 730, 732, 735, 736, 737, 739, 740, 741, 746, 747, 749, 750, 754, 759, 759, 760, 762, 764, 767, 770, 770, 771, 775, 775, 778, 781, 781, 783, 785, 787, 788, 788, 790, 791, 796, 796, 796, 799]
  | 6 => [805, 809, 809, 810, 811, 814, 816, 819, 824, 830, 834, 834, 834, 834, 837, 839, 841, 842, 846, 848, 848, 848, 849, 853, 855, 857, 858, 858, 859, 861, 863, 865, 868, 869, 870, 873, 877, 878, 881, 884, 888, 891, 894, 895, 902, 905, 906, 909, 911, 915, 916, 921, 922, 923, 923, 926, 927, 930, 931, 932, 934, 934, 937, 943]
  | 7 => [944, 949, 953, 954, 956, 957, 958, 961, 963, 965, 965, 967, 969, 970, 970, 972, 974, 976, 976, 979, 982, 985, 986, 988, 992, 994, 995, 998, 999, 999, 1000, 1000, 1003, 1004, 1008, 1010, 1012, 1015, 1016, 1018, 1020, 1020, 1021, 1023, 1026, 1030, 1032, 1032, 1033, 1034, 1037, 1038, 1040, 1043, 1044, 1046, 1048, 1051, 1053, 1055, 1056, 1057, 1057, 1063]
  | _ => []
def S127_cbT_L7_g1 : Nat → List Nat
  | 0 => [1064, 1064, 1067, 1069, 1071, 1075, 1078, 1082, 1086, 1088, 1090, 1092, 1092, 1094, 1097, 1100, 1102, 1103, 1103, 1103, 1105, 1107, 1109, 1109, 1114, 1115, 1116, 1117, 1118, 1122, 1123, 1124, 1126, 1130, 1131, 1132, 1132, 1136, 1137, 1139, 1141, 1142, 1145, 1146, 1148, 1150, 1151, 1152, 1155, 1158, 1161, 1162, 1164, 1168, 1171, 1171, 1174, 1175, 1178, 1182, 1183, 1188, 1191, 1192]
  | 1 => [1195, 1197, 1199, 1199, 1204, 1206, 1209, 1211, 1214, 1216, 1218, 1220, 1220, 1222, 1226, 1227, 1231, 1233, 1235, 1238, 1242, 1242, 1242, 1244, 1246, 1249, 1253, 1253, 1254, 1256, 1258, 1262, 1264, 1264, 1265, 1266, 1267, 1271, 1274, 1274, 1275, 1277, 1282, 1282, 1282, 1283, 1285, 1289, 1291, 1295, 1297, 1299, 1309, 1311, 1315, 1318, 1318, 1320, 1321, 1323, 1325, 1328, 1329, 1329]
  | 2 => [1332, 1335, 1336, 1336, 1343, 1344, 1344, 1346, 1350, 1351, 1351, 1354, 1356, 1357, 1361, 1365, 1367, 1368, 1370, 1373, 1374, 1374, 1374, 1376, 1379, 1380, 1382, 1384, 1386, 1387, 1387, 1388, 1392, 1395, 1396, 1397, 1398, 1400, 1402, 1405, 1408, 1408, 1409, 1409, 1409, 1411, 1412, 1416, 1419, 1420, 1422, 1426, 1428, 1431, 1433, 1436, 1438, 1441, 1443, 1446, 1447, 1448, 1449, 1450]
  | 3 => [1451, 1454, 1455, 1457, 1458, 1459, 1460, 1461, 1462, 1465, 1468, 1470, 1472, 1472, 1472, 1475, 1478, 1481, 1487, 1489, 1490, 1491, 1492, 1495, 1497, 1500, 1502, 1502, 1504, 1505, 1506, 1508, 1510, 1512, 1512, 1512, 1513, 1514, 1516, 1516, 1518, 1519, 1520, 1521, 1521, 1523, 1525, 1529, 1531, 1532, 1534, 1540, 1542, 1544, 1546, 1549, 1550, 1552, 1554, 1557, 1558, 1559, 1562, 1566]
  | 4 => [1571, 1572, 1576, 1577, 1582, 1584, 1585, 1585, 1586, 1588, 1588, 1590, 1590, 1590, 1591, 1591, 1594, 1594, 1595, 1599, 1599, 1600, 1602, 1602, 1604, 1605, 1607, 1608, 1608, 1608, 1608, 1612, 1615, 1617, 1620, 1622, 1624, 1625, 1625, 1630, 1631, 1632, 1633, 1633, 1636, 1637, 1638, 1639, 1644, 1648, 1650, 1650, 1652, 1652, 1654, 1660, 1662, 1664, 1666, 1671, 1671, 1672, 1674, 1677]
  | 5 => [1679, 1683, 1685, 1689, 1690, 1692, 1694, 1695, 1698, 1701, 1703, 1703, 1705, 1707, 1709, 1710, 1713, 1717, 1719, 1720, 1720, 1721, 1722, 1722, 1725, 1727, 1730, 1730, 1733, 1738, 1741, 1743, 1744, 1744, 1745, 1747, 1748, 1750, 1752, 1756, 1760, 1763, 1763, 1763, 1764, 1765, 1767, 1770, 1771, 1771, 1773, 1774, 1776, 1780, 1780, 1780, 1784, 1786, 1791, 1793, 1795, 1796, 1797, 1800]
  | 6 => [1801, 1803, 1803, 1806, 1808, 1812, 1813, 1814, 1815, 1816, 1816, 1816, 1818, 1820, 1824, 1827, 1829, 1834, 1834, 1834, 1836, 1837, 1840, 1841, 1842, 1844, 1846, 1847, 1848, 1852, 1853, 1857, 1858, 1863, 1865, 1866, 1867, 1869, 1873, 1874, 1879, 1880, 1882, 1883, 1886, 1886, 1887, 1887, 1888, 1893, 1896, 1897, 1902, 1905, 1907, 1910, 1911, 1911, 1915, 1916, 1919, 1921, 1925, 1926]
  | 7 => [1929, 1929, 1935, 1937, 1939, 1940, 1941, 1943, 1947, 1947, 1948, 1950, 1952, 1953, 1954, 1954, 1955, 1957, 1960, 1961, 1964, 1966, 1969, 1974, 1976, 1977, 1977, 1979, 1983, 1984, 1986, 1987, 1990, 1992, 1993, 1995, 1998, 2000, 2004, 2005, 2007, 2008, 2011, 2014, 2015, 2018, 2021, 2024, 2027, 2028, 2031, 2034, 2036, 2039, 2042, 2045, 2046, 2050, 2053, 2054, 2054, 2055, 2056, 2056]
  | _ => []
def S127_cbT_L7_g2 : Nat → List Nat
  | 0 => [2057, 2058, 2059, 2062, 2064, 2067, 2071, 2074, 2076, 2079, 2081, 2084, 2086, 2087, 2090, 2092, 2094, 2095, 2095, 2095, 2095, 2097, 2098, 2099, 2102, 2104, 2105, 2108, 2108, 2109, 2109, 2110, 2111, 2115, 2118, 2122, 2127, 2128, 2130, 2131, 2131, 2133, 2135, 2137, 2139, 2141, 2143, 2144, 2147, 2148, 2148, 2149, 2150, 2152, 2154]
  | _ => []
def S127_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L7_g0 (c % 8)
  | 1 => S127_cbT_L7_g1 (c % 8)
  | 2 => S127_cbT_L7_g2 (c % 8)
  | _ => []
def S127_cbT_L8_g0 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 14, 16, 19, 22, 25, 29, 33, 36, 40, 40, 41, 43, 47, 48, 53, 55, 55, 57, 59, 62, 63, 64, 65, 66, 68, 70, 71, 72, 75, 77, 77, 79, 81, 81, 82, 83, 83, 84, 86, 87, 87, 89, 90, 92, 96, 97, 98, 100, 101, 102, 106, 109, 110, 113, 113, 114, 115, 117, 121, 123]
  | 1 => [126, 126, 126, 128, 130, 131, 131, 132, 134, 134, 135, 138, 139, 141, 142, 145, 146, 150, 152, 155, 155, 158, 159, 161, 161, 161, 162, 163, 166, 169, 169, 172, 173, 174, 177, 179, 183, 185, 187, 187, 188, 189, 191, 193, 197, 199, 201, 205, 211, 211, 212, 215, 216, 217, 219, 219, 220, 223, 225, 226, 231, 232, 234, 236]
  | 2 => [237, 237, 238, 241, 244, 248, 251, 254, 256, 260, 263, 268, 272, 275, 277, 279, 281, 282, 285, 288, 288, 289, 289, 292, 294, 295, 296, 298, 301, 304, 305, 306, 308, 309, 310, 311, 312, 314, 318, 322, 326, 329, 331, 332, 336, 337, 341, 342, 346, 347, 350, 350, 350, 355, 355, 357, 357, 358, 358, 359, 360, 362, 365, 368]
  | 3 => [370, 370, 371, 373, 377, 378, 381, 383, 384, 384, 385, 385, 386, 387, 389, 389, 391, 392, 395, 398, 401, 403, 403, 405, 408, 409, 414, 417, 419, 422, 425, 428, 429, 431, 432, 433, 437, 441, 443, 443, 445, 445, 445, 449, 451, 451, 451, 455, 456, 457, 459, 462, 462, 466, 470, 471, 473, 478, 480, 484, 488, 490, 492, 496]
  | 4 => [499, 502, 505, 505, 510, 512, 515, 517, 518, 519, 521, 522, 526, 531, 533, 535, 537, 540, 540, 542, 542, 545, 547, 552, 554, 555, 558, 560, 563, 566, 571, 574, 577, 582, 584, 589, 591, 592, 594, 597, 599, 600, 602, 605, 605, 607, 609, 614, 616, 620, 622, 626, 627, 628, 630, 631, 633, 635, 637, 638, 641, 645, 648, 651]
  | 5 => [657, 657, 657, 662, 662, 662, 662, 667, 669, 673, 675, 676, 677, 679, 680, 681, 683, 685, 686, 687, 690, 693, 694, 694, 696, 699, 702, 704, 706, 707, 707, 708, 709, 710, 712, 712, 713, 715, 718, 718, 721, 723, 726, 727, 729, 732, 734, 735, 739, 740, 741, 742, 745, 750, 751, 753, 753, 756, 758, 761, 763, 766, 769, 769]
  | 6 => [772, 776, 779, 782, 785, 786, 792, 794, 794, 798, 799, 799, 800, 801, 801, 804, 805, 806, 808, 810, 811, 811, 811, 813, 816, 818, 818, 819, 820, 820, 822, 826, 827, 827, 833, 835, 839, 841, 843, 844, 849, 854, 855, 857, 857, 858, 859, 860, 861, 863, 866, 866, 867, 870, 872, 872, 874, 877, 881, 881, 882, 884, 887, 888]
  | 7 => [888, 889, 894, 895, 898, 901, 902, 902, 904, 908, 909, 910, 912, 914, 919, 919, 921, 922, 924, 925, 928, 929, 930, 932, 933, 933, 935, 938, 938, 941, 943, 946, 946, 951, 951, 952, 956, 956, 956, 958, 960, 962, 962, 965, 966, 968, 969, 972, 974, 975, 979, 981, 981, 982, 985, 988, 989, 992, 992, 992, 993, 997, 1000, 1000]
  | _ => []
def S127_cbT_L8_g1 : Nat → List Nat
  | 0 => [1001, 1004, 1007, 1008, 1010, 1011, 1013, 1015, 1016, 1018, 1019, 1022, 1022, 1024, 1027, 1028, 1032, 1033, 1036, 1038, 1041, 1043, 1045, 1048, 1052, 1056, 1059, 1063, 1064, 1068, 1070, 1072, 1076, 1079, 1081, 1083, 1085, 1085, 1086, 1089, 1093, 1096, 1102, 1105, 1109, 1110, 1112, 1114, 1118, 1121, 1123, 1124, 1126, 1127, 1127, 1127, 1127, 1132, 1135, 1136, 1137, 1142, 1144, 1144]
  | 1 => [1147, 1149, 1151, 1152, 1153, 1156, 1158, 1160, 1160, 1163, 1164, 1164, 1166, 1170, 1170, 1170, 1172, 1174, 1176, 1176, 1179, 1182, 1183, 1185, 1190, 1195, 1197, 1199, 1202, 1204, 1207, 1208, 1211, 1212, 1216, 1219, 1221, 1221, 1224, 1225, 1226, 1228, 1228, 1231, 1234, 1235, 1237, 1237, 1239, 1242, 1245, 1246, 1249, 1251, 1253, 1255, 1260, 1264, 1268, 1269]
  | _ => []
def S127_cbT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L8_g0 (c % 8)
  | 1 => S127_cbT_L8_g1 (c % 8)
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 4, 5, 10, 10, 14, 17, 20, 20, 24, 26, 29, 32, 33, 34, 35, 36, 38, 39, 42, 44]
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
  | 0 => checkCutEntry dom_d8_0 roots_d8_0 9 s ws hint
  | 1 => checkCutEntry dom_d1_0 roots_d1_0 8 s ws hint
  | 2 => checkCutEntry dom_d4_4 roots_d4_4 8 s ws hint
  | 3 => checkCutEntry dom_d16_0 roots_d16_0 9 s ws hint
  | 4 => checkCutEntry dom_d32_0 roots_d32_0 8 s ws hint
  | 5 => checkCutEntry dom_d1_1 roots_d1_1 7 s ws hint
  | 6 => checkCutEntry dom_d2_0 roots_d2_0 7 s ws hint
  | 7 => checkCutEntry dom_d2_2 roots_d2_2 6 s ws hint
  | 8 => checkCutEntry dom_d4_0 roots_d4_0 7 s ws hint
  | 9 => checkCutEntry dom_d64_0 roots_d64_0 7 s ws hint
  | 10 => checkCutEntry dom_d5_1 roots_d5_1 5 s ws hint
  | 11 => checkCutEntry dom_d65_1 roots_d65_1 5 s ws hint
  | 12 => checkCutEntry dom_d36_4 roots_d36_4 7 s ws hint
  | 13 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 14 => checkCutEntry dom_d66_2 roots_d66_2 5 s ws hint
  | 15 => checkCutEntry dom_d68_0 roots_d68_0 5 s ws hint
  | 16 => checkCutEntry dom_d34_2 roots_d34_2 5 s ws hint
  | 17 => checkCutEntry dom_d67_64 roots_d67_64 3 s ws hint
  | 18 => checkCutEntry dom_d3_0 roots_d3_0 5 s ws hint
  | 19 => checkCutEntry dom_d69_1 roots_d69_1 4 s ws hint
  | 20 => checkCutEntry dom_d7_0 roots_d7_0 4 s ws hint
  | 21 => checkCutEntry dom_d68_68 roots_d68_68 4 s ws hint
  | 22 => checkCutEntry dom_d69_68 roots_d69_68 3 s ws hint
  | 23 => checkCutEntry dom_d7_1 roots_d7_1 4 s ws hint
  | 24 => checkCutEntry dom_d33_32 roots_d33_32 4 s ws hint
  | 25 => checkCutEntry dom_d70_68 roots_d70_68 3 s ws hint
  | 26 => checkCutEntry dom_d53_32 roots_d53_32 2 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d53_32 _ hc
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
theorem S127_z5_2 : span (S127_Z 5) 2 8 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 10 → S127_Z 5 i = true := fun i _ hi =>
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
theorem S127_z6_26 : span (S127_Z 6) 2 104 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 106 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z6_1 i (by omega) (by omega) else span_ok S127_z6_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok S127_z6_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok S127_z6_4 i (by omega) (by omega) else span_ok S127_z6_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok S127_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else span_ok S127_z6_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok S127_z6_9 i (by omega) (by omega) else span_ok S127_z6_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok S127_z6_11 i (by omega) (by omega) else span_ok S127_z6_12 i (by omega) (by omega))))) else (if h1 : i < 80 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok S127_z6_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok S127_z6_14 i (by omega) (by omega) else span_ok S127_z6_15 i (by omega) (by omega))) else (if h3 : i < 72 then (if h4 : i < 68 then span_ok S127_z6_16 i (by omega) (by omega) else span_ok S127_z6_17 i (by omega) (by omega)) else (if h4 : i < 76 then span_ok S127_z6_18 i (by omega) (by omega) else span_ok S127_z6_19 i (by omega) (by omega)))) else (if h2 : i < 92 then (if h3 : i < 84 then span_ok S127_z6_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok S127_z6_21 i (by omega) (by omega) else span_ok S127_z6_22 i (by omega) (by omega))) else (if h3 : i < 100 then (if h4 : i < 96 then span_ok S127_z6_23 i (by omega) (by omega) else span_ok S127_z6_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok S127_z6_25 i (by omega) (by omega) else span_ok S127_z6_26 i (by omega) (by omega))))))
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
theorem S127_z7_62 : span (S127_Z 7) 1 248 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 249 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 124 then (if h1 : i < 60 then (if h2 : i < 28 then (if h3 : i < 12 then (if h4 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else (if h5 : i < 8 then span_ok S127_z7_1 i (by omega) (by omega) else span_ok S127_z7_2 i (by omega) (by omega))) else (if h4 : i < 20 then (if h5 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)) else (if h5 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)))) else (if h3 : i < 44 then (if h4 : i < 36 then (if h5 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else span_ok S127_z7_8 i (by omega) (by omega)) else (if h5 : i < 40 then span_ok S127_z7_9 i (by omega) (by omega) else span_ok S127_z7_10 i (by omega) (by omega))) else (if h4 : i < 52 then (if h5 : i < 48 then span_ok S127_z7_11 i (by omega) (by omega) else span_ok S127_z7_12 i (by omega) (by omega)) else (if h5 : i < 56 then span_ok S127_z7_13 i (by omega) (by omega) else span_ok S127_z7_14 i (by omega) (by omega))))) else (if h2 : i < 92 then (if h3 : i < 76 then (if h4 : i < 68 then (if h5 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else span_ok S127_z7_16 i (by omega) (by omega)) else (if h5 : i < 72 then span_ok S127_z7_17 i (by omega) (by omega) else span_ok S127_z7_18 i (by omega) (by omega))) else (if h4 : i < 84 then (if h5 : i < 80 then span_ok S127_z7_19 i (by omega) (by omega) else span_ok S127_z7_20 i (by omega) (by omega)) else (if h5 : i < 88 then span_ok S127_z7_21 i (by omega) (by omega) else span_ok S127_z7_22 i (by omega) (by omega)))) else (if h3 : i < 108 then (if h4 : i < 100 then (if h5 : i < 96 then span_ok S127_z7_23 i (by omega) (by omega) else span_ok S127_z7_24 i (by omega) (by omega)) else (if h5 : i < 104 then span_ok S127_z7_25 i (by omega) (by omega) else span_ok S127_z7_26 i (by omega) (by omega))) else (if h4 : i < 116 then (if h5 : i < 112 then span_ok S127_z7_27 i (by omega) (by omega) else span_ok S127_z7_28 i (by omega) (by omega)) else (if h5 : i < 120 then span_ok S127_z7_29 i (by omega) (by omega) else span_ok S127_z7_30 i (by omega) (by omega)))))) else (if h1 : i < 188 then (if h2 : i < 156 then (if h3 : i < 140 then (if h4 : i < 132 then (if h5 : i < 128 then span_ok S127_z7_31 i (by omega) (by omega) else span_ok S127_z7_32 i (by omega) (by omega)) else (if h5 : i < 136 then span_ok S127_z7_33 i (by omega) (by omega) else span_ok S127_z7_34 i (by omega) (by omega))) else (if h4 : i < 148 then (if h5 : i < 144 then span_ok S127_z7_35 i (by omega) (by omega) else span_ok S127_z7_36 i (by omega) (by omega)) else (if h5 : i < 152 then span_ok S127_z7_37 i (by omega) (by omega) else span_ok S127_z7_38 i (by omega) (by omega)))) else (if h3 : i < 172 then (if h4 : i < 164 then (if h5 : i < 160 then span_ok S127_z7_39 i (by omega) (by omega) else span_ok S127_z7_40 i (by omega) (by omega)) else (if h5 : i < 168 then span_ok S127_z7_41 i (by omega) (by omega) else span_ok S127_z7_42 i (by omega) (by omega))) else (if h4 : i < 180 then (if h5 : i < 176 then span_ok S127_z7_43 i (by omega) (by omega) else span_ok S127_z7_44 i (by omega) (by omega)) else (if h5 : i < 184 then span_ok S127_z7_45 i (by omega) (by omega) else span_ok S127_z7_46 i (by omega) (by omega))))) else (if h2 : i < 220 then (if h3 : i < 204 then (if h4 : i < 196 then (if h5 : i < 192 then span_ok S127_z7_47 i (by omega) (by omega) else span_ok S127_z7_48 i (by omega) (by omega)) else (if h5 : i < 200 then span_ok S127_z7_49 i (by omega) (by omega) else span_ok S127_z7_50 i (by omega) (by omega))) else (if h4 : i < 212 then (if h5 : i < 208 then span_ok S127_z7_51 i (by omega) (by omega) else span_ok S127_z7_52 i (by omega) (by omega)) else (if h5 : i < 216 then span_ok S127_z7_53 i (by omega) (by omega) else span_ok S127_z7_54 i (by omega) (by omega)))) else (if h3 : i < 236 then (if h4 : i < 228 then (if h5 : i < 224 then span_ok S127_z7_55 i (by omega) (by omega) else span_ok S127_z7_56 i (by omega) (by omega)) else (if h5 : i < 232 then span_ok S127_z7_57 i (by omega) (by omega) else span_ok S127_z7_58 i (by omega) (by omega))) else (if h4 : i < 244 then (if h5 : i < 240 then span_ok S127_z7_59 i (by omega) (by omega) else span_ok S127_z7_60 i (by omega) (by omega)) else (if h5 : i < 248 then span_ok S127_z7_61 i (by omega) (by omega) else span_ok S127_z7_62 i (by omega) (by omega)))))))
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
theorem S127_z8_35 : span (S127_Z 8) 3 140 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 143 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 72 then (if h1 : i < 36 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else span_ok S127_z8_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok S127_z8_4 i (by omega) (by omega) else span_ok S127_z8_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok S127_z8_6 i (by omega) (by omega) else (if h5 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else span_ok S127_z8_8 i (by omega) (by omega))))) else (if h2 : i < 52 then (if h3 : i < 44 then (if h4 : i < 40 then span_ok S127_z8_9 i (by omega) (by omega) else span_ok S127_z8_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok S127_z8_11 i (by omega) (by omega) else span_ok S127_z8_12 i (by omega) (by omega))) else (if h3 : i < 60 then (if h4 : i < 56 then span_ok S127_z8_13 i (by omega) (by omega) else span_ok S127_z8_14 i (by omega) (by omega)) else (if h4 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok S127_z8_16 i (by omega) (by omega) else span_ok S127_z8_17 i (by omega) (by omega)))))) else (if h1 : i < 108 then (if h2 : i < 88 then (if h3 : i < 80 then (if h4 : i < 76 then span_ok S127_z8_18 i (by omega) (by omega) else span_ok S127_z8_19 i (by omega) (by omega)) else (if h4 : i < 84 then span_ok S127_z8_20 i (by omega) (by omega) else span_ok S127_z8_21 i (by omega) (by omega))) else (if h3 : i < 96 then (if h4 : i < 92 then span_ok S127_z8_22 i (by omega) (by omega) else span_ok S127_z8_23 i (by omega) (by omega)) else (if h4 : i < 100 then span_ok S127_z8_24 i (by omega) (by omega) else (if h5 : i < 104 then span_ok S127_z8_25 i (by omega) (by omega) else span_ok S127_z8_26 i (by omega) (by omega))))) else (if h2 : i < 124 then (if h3 : i < 116 then (if h4 : i < 112 then span_ok S127_z8_27 i (by omega) (by omega) else span_ok S127_z8_28 i (by omega) (by omega)) else (if h4 : i < 120 then span_ok S127_z8_29 i (by omega) (by omega) else span_ok S127_z8_30 i (by omega) (by omega))) else (if h3 : i < 132 then (if h4 : i < 128 then span_ok S127_z8_31 i (by omega) (by omega) else span_ok S127_z8_32 i (by omega) (by omega)) else (if h4 : i < 136 then span_ok S127_z8_33 i (by omega) (by omega) else (if h5 : i < 140 then span_ok S127_z8_34 i (by omega) (by omega) else span_ok S127_z8_35 i (by omega) (by omega)))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 4 12 = true := by decide +kernel
theorem S127_z9_4 : span (S127_Z 9) 4 16 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 20 → S127_Z 9 i = true := fun i _ hi =>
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112994__k11_aux

theorem PEqualNP.Outside.V_meta_112994__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025177560473878649145344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025177560473878649145344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112994__k11_aux.upper, PEqualNP.Outside.V_meta_112994__k11_aux.lower⟩
