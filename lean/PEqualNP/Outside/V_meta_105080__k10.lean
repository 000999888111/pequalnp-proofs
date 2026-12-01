import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105080__k10_aux

def tabT : ℕ := 0xffffffe0ffeeffc0 * 2 ^ 64 + 0xffffc0c000000000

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

def dom_d29_5 : Nat := (687194767520 * 18446744073709551616 + 687194767520)
set_option maxRecDepth 100000 in
def roots_d29_5 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd29_5_pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (37, 39), (37, 101), (69, 71), (69, 101)]
set_option maxRecDepth 100000 in
def Sd29_5_r1sG : List Nat := [7, 7, 37, 37, 69, 69]
set_option maxRecDepth 100000 in
def Sd29_5_r2sG : List Nat := [39, 71, 39, 101, 71, 101]
def Sd29_5_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd29_5_pool6G : List Nat := []
def Sd29_5_xsM : List Nat := roots_d29_5.map (· &&& dom_d29_5)
def Sd29_5_goalM : Nat := goalT &&& dom_d29_5
def Sd29_5_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd29_5_dictT : Nat → List Nat
  | 0 => [(549755814016 * 18446744073709551616 + 549755814016), (687194767360 * 18446744073709551616 + 687194767360), (687194767520 * 18446744073709551616 + 0)]
  | _ => []
def Sd29_5_wireAt (i : Nat) : Nat := (Sd29_5_dictT (i / 64)).getD (i % 64) 0
def Sd29_5_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_5_stT : Nat → Nat → List (List Nat)
  | 2 => Sd29_5_stT_L2
  | 3 => Sd29_5_stT_L3
  | _ => fun _ => []
def Sd29_5_SS (s j : Nat) : List Nat := ((Sd29_5_stT s (j / 64)).getD (j % 64) []).map Sd29_5_wireAt
def Sd29_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd29_5_SS s j).map (fun w => (w, projBit Sd29_5_r1sG w, projBit Sd29_5_r2sG w))
theorem Sd29_5_SD_eq (s j : Nat) :
    Sd29_5_SD s j = (Sd29_5_SS s j).map (fun w => (w, projBit Sd29_5_r1sG w, projBit Sd29_5_r2sG w)) := rfl
def Sd29_5_htAt (s i : Nat) : Nat := hk 0 (Sd29_5_SS s i)
def Sd29_5_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd29_5_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_5_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_5_btT : Nat → Nat → List Nat
  | 2 => Sd29_5_btT_L2
  | 3 => Sd29_5_btT_L3
  | _ => fun _ => []
def Sd29_5_btAt (s b : Nat) : Nat := (Sd29_5_btT s (b / 64)).getD (b % 64) 0
def Sd29_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd29_5_htAt s) (Sd29_5_NN s) h1 4 (Sd29_5_btAt s (h1 % Sd29_5_BM s))
def Sd29_5_idx (s : Nat) (zs : List Nat) : Nat := Sd29_5_idxH s (hk 0 zs)
def Sd29_5_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd29_5_CM : Nat → Nat
  | _ => 1
def Sd29_5_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_5_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_5_cbAt (s b : Nat) : Nat := (Sd29_5_cbT s (b / 64)).getD (b % 64) 0
def Sd29_5_cpAt (s i : Nat) : Nat := (Sd29_5_cpT s (i / 64)).getD (i % 64) 0
def Sd29_5_cvAt (k : Nat) : Nat :=
  let e := (Sd29_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd29_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd29_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd29_5_cpAt s) (fun k => Sd29_5_checkCutByIdx s ws (Sd29_5_cvAt k)) (h1 / Sd29_5_CM s) 12
    (Sd29_5_cbAt s (h1 % Sd29_5_CM s)) (Sd29_5_cbAt s (h1 % Sd29_5_CM s + 1))
def Sd29_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd29_5_cutHitH s (hk 0 ws) ws
theorem Sd29_5_cutHitH_sound {u ys} (h : Sd29_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d29_5 Sd29_5_goalM u ys := by
  unfold Sd29_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd29_5_checkCutByIdx u ys (Sd29_5_cvAt k) = true := hk1
  unfold Sd29_5_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd29_5_cutHit_sound {u ys} (h : Sd29_5_cutHit u ys = true) : ¬ RunD dom_d29_5 Sd29_5_goalM u ys := Sd29_5_cutHitH_sound h
def Sd29_5_symsG : List (List (Nat × Nat)) := []
theorem Sd29_5_symsG_ok : Sd29_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d29_5 == dom_d29_5) && (applyMoves ms Sd29_5_goalM == Sd29_5_goalM)) = true := by decide +kernel
def Sd29_5_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30), (1, 2, 18446744069414584320, 32), (0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd29_5_xsG : List Nat := [(549755814016 * 18446744073709551616 + 549755814016), (687194767360 * 18446744073709551616 + 687194767360), (687194767520 * 18446744073709551616 + 0)]
def Sd29_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd29_5_symsG cz (hk 0 cz)
def Sd29_5_oriC (zs : List Nat) : List Nat := capply dom_d29_5 Sd29_5_goalM (csel (ckeys Sd29_5_xsG Sd29_5_goalM zs) Sd29_5_netG) zs
def Sd29_5_ori (zs : List Nat) : List Nat := Sd29_5_oriP (Sd29_5_oriC zs)
theorem Sd29_5_ori_ok {u ys} (h : RunD dom_d29_5 Sd29_5_goalM u ys) : RunD dom_d29_5 Sd29_5_goalM u (Sd29_5_ori ys) :=
  pickMin_runD 0 (Sd29_5_oriC ys) (capply_runD (csel (ckeys Sd29_5_xsG Sd29_5_goalM ys) Sd29_5_netG) ys h) Sd29_5_symsG (Sd29_5_oriC ys) (hk 0 (Sd29_5_oriC ys)) Sd29_5_symsG_ok (capply_runD (csel (ckeys Sd29_5_xsG Sd29_5_goalM ys) Sd29_5_netG) ys h)
def Sd29_5_Z (s : Nat) := bar dom_d29_5 Sd29_5_goalM Sd29_5_pairsG Sd29_5_r1sG Sd29_5_r2sG Sd29_5_mpG Sd29_5_SD Sd29_5_SS Sd29_5_NN Sd29_5_htAt Sd29_5_idxH Sd29_5_ori 0 Sd29_5_pool6G Sd29_5_cutHitH s
theorem Sd29_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd29_5_Z 0 i = true := by omega
theorem Sd29_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd29_5_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_z2 : ∀ i, 0 ≤ i → i < 1 → Sd29_5_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd29_5_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd29_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd29_5_Z 3) 1 0 = true)
theorem Sd29_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd29_5_NN s, Sd29_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd29_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z3 i (Nat.zero_le i) hi
def Sd29_5_RootG (s : Nat) : Bool :=
  scr dom_d29_5 Sd29_5_goalM s Sd29_5_pool6G Sd29_5_xsM || Sd29_5_cutHit s (Sd29_5_ori Sd29_5_xsM) || found Sd29_5_SS Sd29_5_NN Sd29_5_idx s (Sd29_5_ori Sd29_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_rootChecked : span Sd29_5_RootG 2 2 = true := by decide +kernel
theorem Sd29_5_proper_failG : ∀ zs ∈ Sd29_5_xsM.sublists, zs ≠ Sd29_5_xsM → unorientedCov Sd29_5_pairsG zs = false := by decide +kernel
theorem Sd29_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d29_5 Sd29_5_goalM s Sd29_5_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd29_5_rootChecked s hmin (by omega)
  unfold Sd29_5_RootG at hr
  rw [scr_no Sd29_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd29_5_cutHit_sound hcut (Sd29_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd29_5_SD_eq (by decide +kernel) Sd29_5_ori_ok Sd29_5_cutHitH_sound Sd29_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd29_5_ori_ok h))
theorem Sd29_5_noCircuit : Lower dom_d29_5 roots_d29_5 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd29_5_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd29_5_proper_failG Sd29_5_noRunFull
theorem low_d29_5 : Lower dom_d29_5 roots_d29_5 goalT 4 := Sd29_5_noCircuit

def dom_d21_5 : Nat := (176609055252640 * 18446744073709551616 + 176609055252640)
set_option maxRecDepth 100000 in
def roots_d21_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_5 : Lower dom_d21_5 roots_d21_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((175921860485120 * 18446744073709551616 + 175921860485120), 69, 77)] (by decide +kernel) (by decide +kernel) low_d29_5

def dom_d49_33 : Nat := (187647121162240 * 18446744073709551616 + 187647121162240)
set_option maxRecDepth 100000 in
def roots_d49_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def Sd49_33_pairsG : List (Nat × Nat) := [(35, 39), (37, 39), (37, 101), (41, 105), (43, 47), (43, 107), (45, 47), (45, 109), (97, 101), (97, 105), (99, 103), (99, 107)]
set_option maxRecDepth 100000 in
def Sd49_33_r1sG : List Nat := [35, 37, 37, 41, 43, 43, 45, 45, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd49_33_r2sG : List Nat := [39, 39, 101, 105, 47, 107, 47, 109, 101, 105, 103, 107]
def Sd49_33_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd49_33_pool6G : List Nat := []
def Sd49_33_xsM : List Nat := roots_d49_33.map (· &&& dom_d49_33)
def Sd49_33_goalM : Nat := goalT &&& dom_d49_33
def Sd49_33_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd49_33_dictT : Nat → List Nat
  | 0 => [(150117696929792 * 18446744073709551616 + 150117696929792), (176609055211520 * 18446744073709551616 + 176609055211520), (186916976721920 * 18446744073709551616 + 186916976721920), (187647121162240 * 18446744073709551616 + 0)]
  | _ => []
def Sd49_33_wireAt (i : Nat) : Nat := (Sd49_33_dictT (i / 64)).getD (i % 64) 0
def Sd49_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd49_33_stT : Nat → Nat → List (List Nat)
  | 3 => Sd49_33_stT_L3
  | _ => fun _ => []
def Sd49_33_SS (s j : Nat) : List Nat := ((Sd49_33_stT s (j / 64)).getD (j % 64) []).map Sd49_33_wireAt
def Sd49_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd49_33_SS s j).map (fun w => (w, projBit Sd49_33_r1sG w, projBit Sd49_33_r2sG w))
theorem Sd49_33_SD_eq (s j : Nat) :
    Sd49_33_SD s j = (Sd49_33_SS s j).map (fun w => (w, projBit Sd49_33_r1sG w, projBit Sd49_33_r2sG w)) := rfl
def Sd49_33_htAt (s i : Nat) : Nat := hk 0 (Sd49_33_SS s i)
def Sd49_33_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd49_33_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd49_33_btT : Nat → Nat → List Nat
  | 3 => Sd49_33_btT_L3
  | _ => fun _ => []
def Sd49_33_btAt (s b : Nat) : Nat := (Sd49_33_btT s (b / 64)).getD (b % 64) 0
def Sd49_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd49_33_htAt s) (Sd49_33_NN s) h1 4 (Sd49_33_btAt s (h1 % Sd49_33_BM s))
def Sd49_33_idx (s : Nat) (zs : List Nat) : Nat := Sd49_33_idxH s (hk 0 zs)
def Sd49_33_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd49_33_CM : Nat → Nat
  | _ => 1
def Sd49_33_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd49_33_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd49_33_cbAt (s b : Nat) : Nat := (Sd49_33_cbT s (b / 64)).getD (b % 64) 0
def Sd49_33_cpAt (s i : Nat) : Nat := (Sd49_33_cpT s (i / 64)).getD (i % 64) 0
def Sd49_33_cvAt (k : Nat) : Nat :=
  let e := (Sd49_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd49_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd49_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd49_33_cpAt s) (fun k => Sd49_33_checkCutByIdx s ws (Sd49_33_cvAt k)) (h1 / Sd49_33_CM s) 12
    (Sd49_33_cbAt s (h1 % Sd49_33_CM s)) (Sd49_33_cbAt s (h1 % Sd49_33_CM s + 1))
def Sd49_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd49_33_cutHitH s (hk 0 ws) ws
theorem Sd49_33_cutHitH_sound {u ys} (h : Sd49_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d49_33 Sd49_33_goalM u ys := by
  unfold Sd49_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd49_33_checkCutByIdx u ys (Sd49_33_cvAt k) = true := hk1
  unfold Sd49_33_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd49_33_cutHit_sound {u ys} (h : Sd49_33_cutHit u ys = true) : ¬ RunD dom_d49_33 Sd49_33_goalM u ys := Sd49_33_cutHitH_sound h
def Sd49_33_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (17361641481138401520, 60)]]
theorem Sd49_33_symsG_ok : Sd49_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d49_33 == dom_d49_33) && (applyMoves ms Sd49_33_goalM == Sd49_33_goalM)) = true := by decide +kernel
def Sd49_33_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd49_33_xsG : List Nat := []
def Sd49_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd49_33_symsG cz (hk 0 cz)
def Sd49_33_oriC (zs : List Nat) : List Nat := capply dom_d49_33 Sd49_33_goalM (csel (ckeys Sd49_33_xsG Sd49_33_goalM zs) Sd49_33_netG) zs
def Sd49_33_ori (zs : List Nat) : List Nat := Sd49_33_oriP (Sd49_33_oriC zs)
theorem Sd49_33_ori_ok {u ys} (h : RunD dom_d49_33 Sd49_33_goalM u ys) : RunD dom_d49_33 Sd49_33_goalM u (Sd49_33_ori ys) :=
  pickMin_runD 0 (Sd49_33_oriC ys) (capply_runD (csel (ckeys Sd49_33_xsG Sd49_33_goalM ys) Sd49_33_netG) ys h) Sd49_33_symsG (Sd49_33_oriC ys) (hk 0 (Sd49_33_oriC ys)) Sd49_33_symsG_ok (capply_runD (csel (ckeys Sd49_33_xsG Sd49_33_goalM ys) Sd49_33_netG) ys h)
def Sd49_33_Z (s : Nat) := bar dom_d49_33 Sd49_33_goalM Sd49_33_pairsG Sd49_33_r1sG Sd49_33_r2sG Sd49_33_mpG Sd49_33_SD Sd49_33_SS Sd49_33_NN Sd49_33_htAt Sd49_33_idxH Sd49_33_ori 0 Sd49_33_pool6G Sd49_33_cutHitH s
theorem Sd49_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd49_33_Z 0 i = true := by omega
theorem Sd49_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd49_33_Z 1 i = true := by omega
theorem Sd49_33_z2 : ∀ i, 0 ≤ i → i < 0 → Sd49_33_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_33_z3 : ∀ i, 0 ≤ i → i < 1 → Sd49_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd49_33_Z 3) 1 0 = true)
theorem Sd49_33_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd49_33_NN s, Sd49_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd49_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_33_z3 i (Nat.zero_le i) hi
def Sd49_33_RootG (s : Nat) : Bool :=
  scr dom_d49_33 Sd49_33_goalM s Sd49_33_pool6G Sd49_33_xsM || Sd49_33_cutHit s (Sd49_33_ori Sd49_33_xsM) || found Sd49_33_SS Sd49_33_NN Sd49_33_idx s (Sd49_33_ori Sd49_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_33_rootChecked : span Sd49_33_RootG 1 3 = true := by decide +kernel
theorem Sd49_33_proper_failG : ∀ zs ∈ Sd49_33_xsM.sublists, zs ≠ Sd49_33_xsM → unorientedCov Sd49_33_pairsG zs = false := by decide +kernel
theorem Sd49_33_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d49_33 Sd49_33_goalM s Sd49_33_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd49_33_rootChecked s hmin (by omega)
  unfold Sd49_33_RootG at hr
  rw [scr_no Sd49_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd49_33_cutHit_sound hcut (Sd49_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd49_33_SD_eq (by decide +kernel) Sd49_33_ori_ok Sd49_33_cutHitH_sound Sd49_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd49_33_ori_ok h))
theorem Sd49_33_noCircuit : Lower dom_d49_33 roots_d49_33 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd49_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd49_33_proper_failG Sd49_33_noRunFull
theorem low_d49_33 : Lower dom_d49_33 roots_d49_33 goalT 4 := Sd49_33_noCircuit

def dom_d25_1 : Nat := (730144440490 * 18446744073709551616 + 730144440490)
set_option maxRecDepth 100000 in
def roots_d25_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_1 : Lower dom_d25_1 roots_d25_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((687194767520 * 18446744073709551616 + 687194767520), 35, 39)] (by decide +kernel) (by decide +kernel) low_d29_5

def dom_d19_3 : Nat := (150117696964744 * 18446744073709551616 + 150117696964744)
set_option maxRecDepth 100000 in
def roots_d19_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d19_3 : List (Nat × Nat) := [((3435973836 * 18446744073709551616 + 3435973836), 30)]
theorem lowT_d19_3 : Lower dom_d49_33 roots_d49_33 (applyMoves isoMv_d19_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d49_33
theorem low_d19_3 : Lower dom_d19_3 roots_d19_3 goalT 4 :=
  lower_iso isoMv_d19_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d19_3

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_1_pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (9, 73), (11, 75), (13, 77), (15, 47), (15, 79), (35, 39), (37, 39), (37, 101), (41, 105), (43, 47), (43, 107), (45, 47), (45, 109), (65, 73), (67, 71), (67, 75), (69, 71), (69, 77), (69, 101), (97, 101), (97, 105), (99, 103), (99, 107)]
set_option maxRecDepth 100000 in
def Sd17_1_r1sG : List Nat := [7, 7, 9, 11, 13, 15, 15, 35, 37, 37, 41, 43, 43, 45, 45, 65, 67, 67, 69, 69, 69, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd17_1_r2sG : List Nat := [39, 71, 73, 75, 77, 47, 79, 39, 39, 101, 105, 47, 107, 47, 109, 73, 71, 75, 71, 77, 101, 101, 105, 103, 107]
def Sd17_1_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd17_1_pool6G : List Nat := []
def Sd17_1_xsM : List Nat := roots_d17_1.map (· &&& dom_d17_1)
def Sd17_1_goalM : Nat := goalT &&& dom_d17_1
def Sd17_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd17_1_dictT : Nat → List Nat
  | 0 => [(150117696964744 * 18446744073709551616 + 150117696964744), (176609055252640 * 18446744073709551616 + 176609055252640), (186916976765440 * 18446744073709551616 + 187647121205930), (187647121162240 * 18446744073709551616 + 187647121162240), (187647121205930 * 18446744073709551616 + 0), (150117696929792 * 18446744073709551616 + 150117696929792), (186916976765440 * 18446744073709551616 + 186916976765440), (150117696964744 * 18446744073709551616 + 0), (37529424241186 * 18446744073709551616 + 37529424241186), 187647121205930]
  | _ => []
def Sd17_1_wireAt (i : Nat) : Nat := (Sd17_1_dictT (i / 64)).getD (i % 64) 0
def Sd17_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd17_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 6, 3, 4], [7, 0, 1, 6, 3, 4], [8, 1, 6, 3, 4], [9, 0, 1, 6, 3], [9, 0, 1, 6, 3, 4]]
  | _ => []
def Sd17_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 3, 4]]
  | _ => []
def Sd17_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd17_1_stT_L4
  | 5 => Sd17_1_stT_L5
  | 6 => Sd17_1_stT_L6
  | _ => fun _ => []
def Sd17_1_SS (s j : Nat) : List Nat := ((Sd17_1_stT s (j / 64)).getD (j % 64) []).map Sd17_1_wireAt
def Sd17_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w))
theorem Sd17_1_SD_eq (s j : Nat) :
    Sd17_1_SD s j = (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w)) := rfl
def Sd17_1_htAt (s i : Nat) : Nat := hk 0 (Sd17_1_SS s i)
def Sd17_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd17_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 5, 5, 5, 5]
  | _ => []
def Sd17_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_1_btT : Nat → Nat → List Nat
  | 4 => Sd17_1_btT_L4
  | 5 => Sd17_1_btT_L5
  | 6 => Sd17_1_btT_L6
  | _ => fun _ => []
def Sd17_1_btAt (s b : Nat) : Nat := (Sd17_1_btT s (b / 64)).getD (b % 64) 0
def Sd17_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_1_htAt s) (Sd17_1_NN s) h1 4 (Sd17_1_btAt s (h1 % Sd17_1_BM s))
def Sd17_1_idx (s : Nat) (zs : List Nat) : Nat := Sd17_1_idxH s (hk 0 zs)
def Sd17_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd17_1_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd17_1_cpT_L4 : Nat → List Nat
  | 0 => [18268548562944, 19321149128705, 27309881884672, 30139931754498]
  | _ => []
def Sd17_1_cpT_L5 : Nat → List Nat
  | 0 => [16652454526978, 24149185658883, 4959981338625, 15711447613441, 23937408565250, 24077293649921, 4123378647041, 15098830520323, 18315296505858, 24955237105665, 6013648896003, 24923171323907, 16110862139393, 23941809700865, 24218278363137, 22781081223169, 4064145506307, 5269404254209, 6787634561027, 16256223150082]
  | _ => []
def Sd17_1_cpT : Nat → Nat → List Nat
  | 4 => Sd17_1_cpT_L4
  | 5 => Sd17_1_cpT_L5
  | _ => fun _ => []
def Sd17_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4]
  | _ => []
def Sd17_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 6, 10, 10, 12, 13, 15, 16, 20, 20]
  | _ => []
def Sd17_1_cbT : Nat → Nat → List Nat
  | 4 => Sd17_1_cbT_L4
  | 5 => Sd17_1_cbT_L5
  | _ => fun _ => []
def Sd17_1_cbAt (s b : Nat) : Nat := (Sd17_1_cbT s (b / 64)).getD (b % 64) 0
def Sd17_1_cpAt (s i : Nat) : Nat := (Sd17_1_cpT s (i / 64)).getD (i % 64) 0
def Sd17_1_cvAt (k : Nat) : Nat :=
  let e := (Sd17_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_5 roots_d21_5 5 s ws hint
  | 1 => checkCutEntry dom_d49_33 roots_d49_33 4 s ws hint
  | 2 => checkCutEntry dom_d25_1 roots_d25_1 5 s ws hint
  | 3 => checkCutEntry dom_d19_3 roots_d19_3 4 s ws hint
  | _ => false
def Sd17_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_1_cpAt s) (fun k => Sd17_1_checkCutByIdx s ws (Sd17_1_cvAt k)) (h1 / Sd17_1_CM s) 12
    (Sd17_1_cbAt s (h1 % Sd17_1_CM s)) (Sd17_1_cbAt s (h1 % Sd17_1_CM s + 1))
def Sd17_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_1_cutHitH s (hk 0 ws) ws
theorem Sd17_1_cutHitH_sound {u ys} (h : Sd17_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := by
  unfold Sd17_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_1_checkCutByIdx u ys (Sd17_1_cvAt k) = true := hk1
  unfold Sd17_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · contradiction
theorem Sd17_1_cutHit_sound {u ys} (h : Sd17_1_cutHit u ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := Sd17_1_cutHitH_sound h
def Sd17_1_symsG : List (List (Nat × Nat)) := []
theorem Sd17_1_symsG_ok : Sd17_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_1 == dom_d17_1) && (applyMoves ms Sd17_1_goalM == Sd17_1_goalM)) = true := by decide +kernel
def Sd17_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd17_1_xsG : List Nat := [(150117696964744 * 18446744073709551616 + 150117696964744), (187647121162240 * 18446744073709551616 + 187647121162240)]
def Sd17_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_1_symsG cz (hk 0 cz)
def Sd17_1_oriC (zs : List Nat) : List Nat := capply dom_d17_1 Sd17_1_goalM (csel (ckeys Sd17_1_xsG Sd17_1_goalM zs) Sd17_1_netG) zs
def Sd17_1_ori (zs : List Nat) : List Nat := Sd17_1_oriP (Sd17_1_oriC zs)
theorem Sd17_1_ori_ok {u ys} (h : RunD dom_d17_1 Sd17_1_goalM u ys) : RunD dom_d17_1 Sd17_1_goalM u (Sd17_1_ori ys) :=
  pickMin_runD 0 (Sd17_1_oriC ys) (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h) Sd17_1_symsG (Sd17_1_oriC ys) (hk 0 (Sd17_1_oriC ys)) Sd17_1_symsG_ok (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h)
def Sd17_1_Z (s : Nat) := bar dom_d17_1 Sd17_1_goalM Sd17_1_pairsG Sd17_1_r1sG Sd17_1_r2sG Sd17_1_mpG Sd17_1_SD Sd17_1_SS Sd17_1_NN Sd17_1_htAt Sd17_1_idxH Sd17_1_ori 0 Sd17_1_pool6G Sd17_1_cutHitH s
theorem Sd17_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 0 i = true := by omega
theorem Sd17_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 1 i = true := by omega
theorem Sd17_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 2 i = true := by omega
theorem Sd17_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd17_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 4) 1 0 = true)
theorem Sd17_1_z5_0 : span (Sd17_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_1_z5_1 : span (Sd17_1_Z 5) 1 4 = true := by decide +kernel
theorem Sd17_1_z5 : ∀ i, 0 ≤ i → i < 5 → Sd17_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_1_z5_0 i (by omega) (by omega) else span_ok Sd17_1_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 6) 1 0 = true)
theorem Sd17_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_1_NN s, Sd17_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z6 i (Nat.zero_le i) hi
def Sd17_1_RootG (s : Nat) : Bool :=
  scr dom_d17_1 Sd17_1_goalM s Sd17_1_pool6G Sd17_1_xsM || Sd17_1_cutHit s (Sd17_1_ori Sd17_1_xsM) || found Sd17_1_SS Sd17_1_NN Sd17_1_idx s (Sd17_1_ori Sd17_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_rootChecked : span Sd17_1_RootG 3 4 = true := by decide +kernel
theorem Sd17_1_proper_failG : ∀ zs ∈ Sd17_1_xsM.sublists, zs ≠ Sd17_1_xsM → unorientedCov Sd17_1_pairsG zs = false := by decide +kernel
theorem Sd17_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_1 Sd17_1_goalM s Sd17_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_1_rootChecked s hmin (by omega)
  unfold Sd17_1_RootG at hr
  rw [scr_no Sd17_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_1_cutHit_sound hcut (Sd17_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_1_SD_eq (by decide +kernel) Sd17_1_ori_ok Sd17_1_cutHitH_sound Sd17_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_1_ori_ok h))
theorem Sd17_1_noCircuit : Lower dom_d17_1 roots_d17_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_1_proper_failG Sd17_1_noRunFull
theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 7 := Sd17_1_noCircuit

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641735351828480 * 18446744073709551616 + 12297641735351828480), 33, 49)] (by decide +kernel) (by decide +kernel) low_d17_1

def dom_d78_68 : Nat := (13511005043687472 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d78_68 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d78_68 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2863311530 * 18446744073709551616 + 2863311530), 31), (12297829382473034410, 63), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d78_68 : Lower dom_d29_5 roots_d29_5 (applyMoves isoMv_d78_68 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_5
theorem low_d78_68 : Lower dom_d78_68 roots_d78_68 goalT 4 :=
  lower_iso isoMv_d78_68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d78_68

def dom_d74_64 : Nat := (14355442858917939 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_64 : Lower dom_d74_64 roots_d74_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((13511005043687472 * 18446744073709551616 + 0), 97, 101)] (by decide +kernel) (by decide +kernel) low_d78_68

def dom_d104_64 : Nat := (16711935 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d104_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def Sd104_64_pairsG : List (Nat × Nat) := [(65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (69, 71), (69, 85), (80, 81), (80, 82), (84, 85), (84, 86)]
set_option maxRecDepth 100000 in
def Sd104_64_r1sG : List Nat := [65, 66, 66, 67, 67, 68, 69, 69, 80, 80, 84, 84]
set_option maxRecDepth 100000 in
def Sd104_64_r2sG : List Nat := [81, 70, 82, 71, 83, 70, 71, 85, 81, 82, 85, 86]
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
def Sd104_64_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]]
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

def dom_d76_68 : Nat := (67555025218437360 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_68 : Lower dom_d76_68 roots_d76_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((54044020174749888 * 18446744073709551616 + 0), 68, 70)] (by decide +kernel) (by decide +kernel) low_d78_68

def dom_d73_64 : Nat := (23925738098196565 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d73_64 : List (Nat × Nat) := [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2863311530 * 18446744073709551616 + 2863311530), 31)]
theorem lowT_d73_64 : Lower dom_d104_64 roots_d104_64 (applyMoves isoMv_d73_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d104_64
theorem low_d73_64 : Lower dom_d73_64 roots_d73_64 goalT 4 :=
  lower_iso isoMv_d73_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d73_64

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd72_64_pairsG : List (Nat × Nat) := [(65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (69, 71), (69, 85), (69, 101), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 116), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (100, 101), (100, 102), (100, 116)]
set_option maxRecDepth 100000 in
def Sd72_64_r1sG : List Nat := [65, 66, 66, 67, 67, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84, 96, 97, 97, 98, 98, 99, 99, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd72_64_r2sG : List Nat := [81, 70, 82, 71, 83, 70, 71, 85, 101, 81, 82, 112, 85, 86, 116, 112, 101, 113, 102, 114, 103, 115, 101, 102, 116]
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
  | 0 => [(1030792151280 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 0), (57421771435671756 * 18446744073709551616 + 0), (71776119077928960 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 0), (1095216660735 * 18446744073709551616 + 0), (67555025218437360 * 18446744073709551616 + 0), (71776849222369450 * 18446744073709551616 + 0), (16711935 * 18446744073709551616 + 0), (71777214289019050 * 18446744073709551616 + 0)]
  | _ => []
def Sd72_64_wireAt (i : Nat) : Nat := (Sd72_64_dictT (i / 64)).getD (i % 64) 0
def Sd72_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd72_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 2, 6, 3, 4], [1, 2, 6, 3, 7, 4], [5, 1, 2, 6, 4], [8, 1, 2, 6, 3], [1, 2, 6, 3, 4, 9]]
  | _ => []
def Sd72_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 6, 3, 4]]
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
  | 0 => [0, 1]
  | _ => []
def Sd72_64_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 4, 5, 5, 5]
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
  | 0 => [(3, 0), (1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd72_64_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd72_64_cpT_L4 : Nat → List Nat
  | 0 => [59179330764800, 76806015746049, 62892576669697, 66463099387906]
  | _ => []
def Sd72_64_cpT_L5 : Nat → List Nat
  | 0 => [11352875270147, 13123812261891, 22115043115010, 24910992703491, 3273296248835, 18057857662979, 10867482624002, 4962059485186, 12709205639170, 548802396163, 6003726090242, 10354188746754, 12561342201857, 23519434768386, 5411619536897, 9505044496386, 18126299791362, 22051742089216, 2073207767042, 23755459854339]
  | _ => []
def Sd72_64_cpT : Nat → Nat → List Nat
  | 4 => Sd72_64_cpT_L4
  | 5 => Sd72_64_cpT_L5
  | _ => fun _ => []
def Sd72_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd72_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 6, 7, 7, 7, 7, 9, 13, 14, 18, 20]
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
  | 0 => checkCutEntry dom_d74_64 roots_d74_64 5 s ws hint
  | 1 => checkCutEntry dom_d104_64 roots_d104_64 4 s ws hint
  | 2 => checkCutEntry dom_d76_68 roots_d76_68 5 s ws hint
  | 3 => checkCutEntry dom_d73_64 roots_d73_64 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d104_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_64 _ hc
  · contradiction
theorem Sd72_64_cutHit_sound {u ys} (h : Sd72_64_cutHit u ys = true) : ¬ RunD dom_d72_64 Sd72_64_goalM u ys := Sd72_64_cutHitH_sound h
def Sd72_64_symsG : List (List (Nat × Nat)) := []
theorem Sd72_64_symsG_ok : Sd72_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d72_64 == dom_d72_64) && (applyMoves ms Sd72_64_goalM == Sd72_64_goalM)) = true := by decide +kernel
def Sd72_64_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (2863311530 * 18446744073709551616 + 2863311530), 31)]
set_option maxRecDepth 100000 in
def Sd72_64_xsG : List Nat := [(47851476196393130 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 0)]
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

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 0), 64, 72)] (by decide +kernel) (by decide +kernel) low_d72_64

def dom_d15_5 : Nat := (9007336695791648 * 18446744073709551616 + 9007336695791648)
set_option maxRecDepth 100000 in
def roots_d15_5 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_5 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d15_5 : Lower dom_d29_5 roots_d29_5 (applyMoves isoMv_d15_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_5
theorem low_d15_5 : Lower dom_d15_5 roots_d15_5 goalT 4 :=
  lower_iso isoMv_d15_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_5

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 69, 77)] (by decide +kernel) (by decide +kernel) low_d15_5

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 97, 101)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 80, 81)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d13_5 : Nat := (45036683478958240 * 18446744073709551616 + 45036683478958240)
set_option maxRecDepth 100000 in
def roots_d13_5 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_5 : Lower dom_d13_5 roots_d13_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((36029346783166592 * 18446744073709551616 + 36029346783166592), 37, 39)] (by decide +kernel) (by decide +kernel) low_d15_5

def dom_d14_4 : Nat := (13511005043687472 * 18446744073709551616 + 13511005043687472)
set_option maxRecDepth 100000 in
def roots_d14_4 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d14_4 : Lower dom_d14_4 roots_d14_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9007336695791648 * 18446744073709551616 + 9007336695791648), 84, 85)] (by decide +kernel) (by decide +kernel) low_d15_5

def dom_d28_4 : Nat := (1030792151280 * 18446744073709551616 + 1030792151280)
set_option maxRecDepth 100000 in
def roots_d28_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d28_4 : Lower dom_d28_4 roots_d28_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((687194767520 * 18446744073709551616 + 687194767520), 100, 101)] (by decide +kernel) (by decide +kernel) low_d29_5

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd12_4_pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (7, 39), (7, 71), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (36, 38), (36, 52), (37, 39), (37, 53), (37, 101), (68, 70), (69, 71), (69, 85), (69, 101), (84, 85), (84, 86), (84, 116), (100, 101), (100, 102), (100, 116)]
set_option maxRecDepth 100000 in
def Sd12_4_r1sG : List Nat := [6, 6, 7, 7, 20, 21, 21, 22, 22, 23, 23, 36, 36, 37, 37, 37, 68, 69, 69, 69, 84, 84, 84, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd12_4_r2sG : List Nat := [38, 70, 39, 71, 52, 53, 85, 54, 86, 55, 87, 38, 52, 39, 53, 101, 70, 71, 85, 101, 85, 86, 116, 101, 102, 116]
def Sd12_4_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd12_4_pool6G : List Nat := []
def Sd12_4_xsM : List Nat := roots_d12_4.map (· &&& dom_d12_4)
def Sd12_4_goalM : Nat := goalT &&& dom_d12_4
def Sd12_4_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd12_4_dictT : Nat → List Nat
  | 0 => [(15728880 * 18446744073709551616 + 15728880), (45036683478958240 * 18446744073709551616 + 45036683478958240), (54044020174749888 * 18446744073709551616 + 54044020174749888), (67553994426286080 * 18446744073709551616 + 67553994426286080), (67555025202708480 * 18446744073709551616 + 67555025202708480), (67555025218437360 * 18446744073709551616 + 0)]
  | _ => []
def Sd12_4_wireAt (i : Nat) : Nat := (Sd12_4_dictT (i / 64)).getD (i % 64) 0
def Sd12_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 5]]
  | _ => []
def Sd12_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd12_4_stT : Nat → Nat → List (List Nat)
  | 5 => Sd12_4_stT_L5
  | 6 => Sd12_4_stT_L6
  | _ => fun _ => []
def Sd12_4_SS (s j : Nat) : List Nat := ((Sd12_4_stT s (j / 64)).getD (j % 64) []).map Sd12_4_wireAt
def Sd12_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_4_SS s j).map (fun w => (w, projBit Sd12_4_r1sG w, projBit Sd12_4_r2sG w))
theorem Sd12_4_SD_eq (s j : Nat) :
    Sd12_4_SD s j = (Sd12_4_SS s j).map (fun w => (w, projBit Sd12_4_r1sG w, projBit Sd12_4_r2sG w)) := rfl
def Sd12_4_htAt (s i : Nat) : Nat := hk 0 (Sd12_4_SS s i)
def Sd12_4_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd12_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd12_4_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_4_btT : Nat → Nat → List Nat
  | 5 => Sd12_4_btT_L5
  | 6 => Sd12_4_btT_L6
  | _ => fun _ => []
def Sd12_4_btAt (s b : Nat) : Nat := (Sd12_4_btT s (b / 64)).getD (b % 64) 0
def Sd12_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd12_4_htAt s) (Sd12_4_NN s) h1 4 (Sd12_4_btAt s (h1 % Sd12_4_BM s))
def Sd12_4_idx (s : Nat) (zs : List Nat) : Nat := Sd12_4_idxH s (hk 0 zs)
def Sd12_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (1, 0), (3, 0)]
  | _ => []
def Sd12_4_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd12_4_cpT_L4 : Nat → List Nat
  | 0 => [156261518278656]
  | _ => []
def Sd12_4_cpT_L5 : Nat → List Nat
  | 0 => [19557515265, 5725295673346, 6133256355841, 3508749205505, 794300383232, 6246413697025, 69536251906, 2445151305729, 5297499144194, 7528378662915, 11422924734464, 3512379768832, 3356511371264, 5954950266880, 16260796186625, 1117793681408, 9185970880515, 11129794396162, 8525846085634, 11432868511744, 14445888471042, 5523238420481, 9191853981696, 12643708239874, 8225753858051, 7136005849088, 3899166097408, 8338911199235, 12705037680640, 4638624317440, 13581949337602, 5686675374082]
  | _ => []
def Sd12_4_cpT : Nat → Nat → List Nat
  | 4 => Sd12_4_cpT_L4
  | 5 => Sd12_4_cpT_L5
  | _ => fun _ => []
def Sd12_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 4, 6, 11, 12, 15, 18, 20, 21, 23, 24, 25, 26, 29, 29, 31, 32]
  | _ => []
def Sd12_4_cbT : Nat → Nat → List Nat
  | 4 => Sd12_4_cbT_L4
  | 5 => Sd12_4_cbT_L5
  | _ => fun _ => []
def Sd12_4_cbAt (s b : Nat) : Nat := (Sd12_4_cbT s (b / 64)).getD (b % 64) 0
def Sd12_4_cpAt (s i : Nat) : Nat := (Sd12_4_cpT s (i / 64)).getD (i % 64) 0
def Sd12_4_cvAt (k : Nat) : Nat :=
  let e := (Sd12_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_5 roots_d13_5 5 s ws hint
  | 1 => checkCutEntry dom_d76_68 roots_d76_68 5 s ws hint
  | 2 => checkCutEntry dom_d14_4 roots_d14_4 5 s ws hint
  | 3 => checkCutEntry dom_d28_4 roots_d28_4 5 s ws hint
  | _ => false
def Sd12_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd12_4_cpAt s) (fun k => Sd12_4_checkCutByIdx s ws (Sd12_4_cvAt k)) (h1 / Sd12_4_CM s) 12
    (Sd12_4_cbAt s (h1 % Sd12_4_CM s)) (Sd12_4_cbAt s (h1 % Sd12_4_CM s + 1))
def Sd12_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_4_cutHitH s (hk 0 ws) ws
theorem Sd12_4_cutHitH_sound {u ys} (h : Sd12_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_4 Sd12_4_goalM u ys := by
  unfold Sd12_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd12_4_checkCutByIdx u ys (Sd12_4_cvAt k) = true := hk1
  unfold Sd12_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_4 _ hc
  · contradiction
theorem Sd12_4_cutHit_sound {u ys} (h : Sd12_4_cutHit u ys = true) : ¬ RunD dom_d12_4 Sd12_4_goalM u ys := Sd12_4_cutHitH_sound h
def Sd12_4_symsG : List (List (Nat × Nat)) := []
theorem Sd12_4_symsG_ok : Sd12_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d12_4 == dom_d12_4) && (applyMoves ms Sd12_4_goalM == Sd12_4_goalM)) = true := by decide +kernel
def Sd12_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd12_4_xsG : List Nat := []
def Sd12_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd12_4_symsG cz (hk 0 cz)
def Sd12_4_oriC (zs : List Nat) : List Nat := capply dom_d12_4 Sd12_4_goalM (csel (ckeys Sd12_4_xsG Sd12_4_goalM zs) Sd12_4_netG) zs
def Sd12_4_ori (zs : List Nat) : List Nat := Sd12_4_oriP (Sd12_4_oriC zs)
theorem Sd12_4_ori_ok {u ys} (h : RunD dom_d12_4 Sd12_4_goalM u ys) : RunD dom_d12_4 Sd12_4_goalM u (Sd12_4_ori ys) :=
  pickMin_runD 0 (Sd12_4_oriC ys) (capply_runD (csel (ckeys Sd12_4_xsG Sd12_4_goalM ys) Sd12_4_netG) ys h) Sd12_4_symsG (Sd12_4_oriC ys) (hk 0 (Sd12_4_oriC ys)) Sd12_4_symsG_ok (capply_runD (csel (ckeys Sd12_4_xsG Sd12_4_goalM ys) Sd12_4_netG) ys h)
def Sd12_4_Z (s : Nat) := bar dom_d12_4 Sd12_4_goalM Sd12_4_pairsG Sd12_4_r1sG Sd12_4_r2sG Sd12_4_mpG Sd12_4_SD Sd12_4_SS Sd12_4_NN Sd12_4_htAt Sd12_4_idxH Sd12_4_ori 0 Sd12_4_pool6G Sd12_4_cutHitH s
theorem Sd12_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 0 i = true := by omega
theorem Sd12_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 1 i = true := by omega
theorem Sd12_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 2 i = true := by omega
theorem Sd12_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 3 i = true := by omega
theorem Sd12_4_z4 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_z5 : ∀ i, 0 ≤ i → i < 2 → Sd12_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd12_4_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_z6 : ∀ i, 0 ≤ i → i < 1 → Sd12_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd12_4_Z 6) 1 0 = true)
theorem Sd12_4_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd12_4_NN s, Sd12_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z6 i (Nat.zero_le i) hi
def Sd12_4_RootG (s : Nat) : Bool :=
  scr dom_d12_4 Sd12_4_goalM s Sd12_4_pool6G Sd12_4_xsM || Sd12_4_cutHit s (Sd12_4_ori Sd12_4_xsM) || found Sd12_4_SS Sd12_4_NN Sd12_4_idx s (Sd12_4_ori Sd12_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_rootChecked : span Sd12_4_RootG 3 4 = true := by decide +kernel
theorem Sd12_4_proper_failG : ∀ zs ∈ Sd12_4_xsM.sublists, zs ≠ Sd12_4_xsM → unorientedCov Sd12_4_pairsG zs = false := by decide +kernel
theorem Sd12_4_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d12_4 Sd12_4_goalM s Sd12_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_4_rootChecked s hmin (by omega)
  unfold Sd12_4_RootG at hr
  rw [scr_no Sd12_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_4_cutHit_sound hcut (Sd12_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_4_SD_eq (by decide +kernel) Sd12_4_ori_ok Sd12_4_cutHitH_sound Sd12_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_4_ori_ok h))
theorem Sd12_4_noCircuit : Lower dom_d12_4 roots_d12_4 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd12_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd12_4_proper_failG Sd12_4_noRunFull
theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 7 := Sd12_4_noCircuit

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17294086455919964160 * 18446744073709551616 + 17294086455919964160), 68, 76)] (by decide +kernel) (by decide +kernel) low_d12_4

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((67555025218437360 * 18446744073709551616 + 67555025218437360), 34, 38)] (by decide +kernel) (by decide +kernel) low_d12_4

def dom_d16_0 : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
set_option maxRecDepth 100000 in
def roots_d16_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d16_0 : Lower dom_d16_0 roots_d16_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((187647121205930 * 18446744073709551616 + 187647121205930), 100, 101)] (by decide +kernel) (by decide +kernel) low_d17_1

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641732488560640 * 18446744073709551616 + 12297641732488560640), 33, 49)] (by decide +kernel) (by decide +kernel) low_d49_33

def dom_d32_32 : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
set_option maxRecDepth 100000 in
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 12297829379609722880), 100, 101)] (by decide +kernel) (by decide +kernel) low_d33_33

def dom_d40_0 : Nat := (16711935 * 18446744073709551616 + 16711935)
set_option maxRecDepth 100000 in
def roots_d40_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_0 : Lower dom_d40_0 roots_d40_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((16711935 * 18446744073709551616 + 0), 6, 70)] (by decide +kernel) (by decide +kernel) low_d104_64

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4278255360 * 18446744073709551616 + 4278255360), 64, 72)] (by decide +kernel) (by decide +kernel) low_d40_0

def dom_d111_36 : Nat := 4503668346847232
set_option maxRecDepth 100000 in
def roots_d111_36 : List Nat := [xs256.getD 4 0]

theorem low_d111_36 : Lower dom_d111_36 roots_d111_36 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d39_36 : Nat := (1157442765139738624 * 18446744073709551616 + 1157442765139738624)
set_option maxRecDepth 100000 in
def roots_d39_36 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d39_36 : Lower dom_d39_36 roots_d39_36 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152939096792891392 * 18446744073709551616 + 1152939096792891392), 100, 108), ((1157442765139738624 * 18446744073709551616 + 0), 44, 108)] (by decide +kernel) (by decide +kernel) low_d111_36

def dom_d37_36 : Nat := (5787213825698693120 * 18446744073709551616 + 5787213825698693120)
set_option maxRecDepth 100000 in
def roots_d37_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_36 : Lower dom_d37_36 roots_d37_36 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771060558954496 * 18446744073709551616 + 4629771060558954496), 36, 38)] (by decide +kernel) (by decide +kernel) low_d39_36

def dom_d36_36 : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
set_option maxRecDepth 100000 in
def roots_d36_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_36 : Lower dom_d36_36 roots_d36_36 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427651397386240 * 18446744073709551616 + 11574427651397386240), 100, 101)] (by decide +kernel) (by decide +kernel) low_d37_36

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (18, 50), (19, 51), (20, 52), (21, 53), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (36, 38), (36, 52), (37, 39), (37, 53), (40, 56), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 46), (45, 47), (64, 72), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (80, 81), (80, 82), (80, 88), (84, 85), (84, 86), (84, 92), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (100, 101), (100, 102)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 40, 41, 42, 42, 43, 43, 44, 45, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 80, 80, 80, 84, 84, 84, 96, 97, 97, 98, 98, 99, 100, 100]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [38, 70, 39, 71, 72, 73, 74, 75, 76, 77, 46, 78, 47, 79, 48, 49, 50, 51, 52, 53, 48, 49, 38, 50, 39, 51, 38, 52, 39, 53, 56, 57, 46, 58, 47, 59, 46, 47, 72, 73, 70, 74, 71, 75, 70, 76, 71, 77, 81, 82, 88, 85, 86, 92, 104, 101, 105, 102, 106, 103, 101, 102]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [44161312510536, 105979076031792, 108946867693382, 33166228746602]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 7 => 2
  | 8 => 4
  | 9 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641480329937088 * 18446744073709551616 + 17361641480329937088), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0), (4294967295 * 18446744073709551616 + 4294967295), (3689348814741910323 * 18446744073709551616 + 3689348814741910323), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446744072850558156 * 18446744073709551616 + 18446744072850558156)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5, 6], [7, 8, 0, 9, 3, 4, 6]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 3, 4, 5, 10, 6], [7, 0, 1, 9, 3, 4, 5, 6], [7, 0, 1, 9, 3, 4, 6], [8, 0, 9, 3, 4, 5, 6]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 3, 4, 5, 6]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 7 => 4
  | 8 => 7
  | 9 => 2
  | _ => 1
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 3, 3]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(1628443136, 0), (1645498881, 0), (8, 0), (0, 0), (25256449, 0), (1645236741, 0), (1, 0), (7, 0), (8448, 0), (24836, 0), (2, 0), (1331457, 0), (1069315, 0), (90369, 0), (1052928, 0), (24833, 0), (1069317, 0), (6, 0), (24837, 0), (73987, 0), (1069316, 0), (73984, 0), (5, 0), (24835, 0), (73989, 0), (73988, 0), (4, 0), (3, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 6 => 6
  | 7 => 45
  | 8 => 33
  | _ => 1
def S127_cpT_L6 : Nat → List Nat
  | 0 => [33089557364741, 5449371877376, 21095763279873, 22650213564417, 35737551306753, 37073644421120, 10142204166145, 45881437454337, 15441358553090, 18302898601987, 23670105767940]
  | _ => []
def S127_cpT_L7 : Nat → List Nat
  | 0 => [3986935709713, 2737682317327, 4198156861455, 6150395265039, 2248813445143, 4226298937368, 1564361359373, 5259797725211, 1208224514061, 5097486090259, 1348840783887, 1614207451156, 2547761479694, 4359955087385, 4841207037963, 5009696555016, 2388840677394, 2837457403928, 2984970616851, 6028442075162, 95872745479, 2120635383830, 3746570108941, 3765341323277, 4405416886287, 5101469433863, 331185913867, 2686082416661, 663119593484, 3131348615189, 6182162989079, 2286361509909, 2916879499277, 5311507333130, 1596129083411, 3233375649817, 926494031888, 5973455601677, 5638975062040, 5883274788872, 3712627900433, 209267326986, 1168491806738, 1742507081749, 5336408653851, 387075866627, 1683704053771, 362953637900, 496327327757, 1247913902095, 1416351907846, 5306620510227, 49556226055, 707534192655, 767774162947, 1656735662090, 2440386445315, 5236338458641, 509331636238, 2366872485904, 3693519699983, 3773433446426, 73541484552, 2832532504598]
  | 1 => [27510374406, 2649726386198, 2992858923018, 4406647848973, 5867122393101, 175568519177, 5446647742488, 2915648471055, 5169778393109, 5386367336465, 3614379409418, 6057141600277, 6181455855622, 902108610574, 1000964423693, 1604017389578, 2953202827277, 3017806315533, 3780936859669, 6074382417933, 1053682368529, 3173472403467, 4633946947595, 5568560431115]
  | _ => []
def S127_cpT_L8 : Nat → List Nat
  | 0 => [1658982105094, 6788994826243, 175301525530, 5667221274634, 2237667278874, 4869048762371, 4806785105926, 6496097140758, 601433309206, 3553380466691, 4128255770646, 1418484056090, 1824465354778, 3068682633222, 7466865983510, 8160209207318, 1555438174235, 5366570745859, 6112879706138, 7712796377094, 349038772230, 1077126430726, 5434399653891, 1565223813126, 5774145552411, 1319807614982, 2041035882522, 491347312646, 6333057466371, 3517541056518, 598039920667, 5749575385115, 2377815425051, 3327799721987, 648311144451, 1148623061019, 4461784989723, 7106910486534, 3075626172419, 5962337812483, 2946199257091, 617124397082, 727486038019, 2103298490374, 861234200582, 7016021491715, 5681294016518, 8053165916187, 6838287400966, 7422959550470, 410487029787, 2060259229699, 5973751889923, 7575168811014, 1740552077322, 2380541067270, 2583689101339, 6831404351498, 7390137614358, 8385921679370, 4117581201411, 223884148739, 3351309910022, 5730825863174]
  | 1 => [8314033143818]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | _ => fun _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 6, 6, 6, 8, 11]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 7, 8, 9, 9, 10, 16, 20, 25, 25, 26, 28, 31, 34, 36, 38, 40, 41, 41, 44, 44, 44, 45, 47, 48, 51, 52, 58, 58, 60, 62, 64, 69, 71, 74, 75, 76, 76, 77, 82, 82, 84, 88]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 4, 6, 8, 11, 15, 16, 20, 23, 25, 27, 29, 30, 32, 33, 34, 38, 40, 41, 44, 46, 48, 50, 50, 51, 51, 54, 60, 61, 64, 65]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_1 roots_d1_1 8 s ws hint
  | 1 => checkCutEntry dom_d64_64 roots_d64_64 8 s ws hint
  | 2 => checkCutEntry dom_d2_0 roots_d2_0 7 s ws hint
  | 3 => checkCutEntry dom_d4_4 roots_d4_4 8 s ws hint
  | 4 => checkCutEntry dom_d8_0 roots_d8_0 8 s ws hint
  | 5 => checkCutEntry dom_d16_0 roots_d16_0 8 s ws hint
  | 6 => checkCutEntry dom_d32_32 roots_d32_32 6 s ws hint
  | 7 => checkCutEntry dom_d32_0 roots_d32_0 6 s ws hint
  | 8 => checkCutEntry dom_d36_36 roots_d36_36 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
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
theorem S127_z5 : ∀ i, 0 ≤ i → i < 0 → S127_Z 5 i = true := by omega
theorem S127_z6 : ∀ i, 0 ≤ i → i < 0 → S127_Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z7 : ∀ i, 0 ≤ i → i < 2 → S127_Z 7 i = true :=
  span_ok (by decide +kernel : span (S127_Z 7) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z8 : ∀ i, 0 ≤ i → i < 4 → S127_Z 8 i = true :=
  span_ok (by decide +kernel : span (S127_Z 8) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z9 : ∀ i, 0 ≤ i → i < 1 → S127_Z 9 i = true :=
  span_ok (by decide +kernel : span (S127_Z 9) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S127_NN s, S127_Z s i = true := by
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
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 4 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := S127_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) S127_proper_failG S127_noRunFull
theorem low_127 : Lower dom_127 roots_127 goalT 10 := S127_noCircuit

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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 10 ≤ t :=
  lower_to_circuitN fn goalT 10 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105080__k10_aux

theorem PEqualNP.Outside.V_meta_105080__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464844872620101747148123537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464844872620101747148123537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_105080__k10_aux.upper, PEqualNP.Outside.V_meta_105080__k10_aux.lower⟩
