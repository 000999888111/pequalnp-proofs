import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115433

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

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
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
end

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

def scr (_ _ _ : Nat) (_ _ : List Nat) : Bool := false
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat} (_ : RunD dm y s zs) : scr dm y s pool zs = false := rfl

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

def mixWord (w : Nat) : Nat :=
  let p := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& 18446744073709551615
  let q := ((p ^^^ (p >>> 27)) * 10723151780598845931) &&& 18446744073709551615
  q ^^^ (q >>> 31)

def hw256 (seed w : Nat) : Nat :=
  let lo := mixWord ((w &&& 18446744073709551615) ^^^ seed)
  let hi := mixWord ((w >>> 64) ^^^ lo)
  (hi ^^^ (hi >>> 32)) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat :=
  let k := seed >>> 32
  let m := if k == 0 then 4294967295 else (2 ^ k - 1)
  hz (seed &&& 4294967295) zs &&& m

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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

abbrev SliceFact := Nat × List Nat × Nat × Nat

def cutAt (facts : List SliceFact) (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match facts[hint &&& 255]? with
  | none => false
  | some (d, stock, _, bound) => checkCutEntry d stock bound s ws hint

theorem cutAt_sound {d T : Nat} {facts : List SliceFact}
    (sound : ∀ e ∈ facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& d = e.1 ∧
      T &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
      Lower e.1 e.2.1 e.2.2.1 e.2.2.2)
    {s : Nat} {ws : List Nat} {hint : Nat} (hit : cutAt facts s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  unfold cutAt at hit
  cases he : facts[hint &&& 255]? with
  | none => simp [he] at hit
  | some e =>
    obtain ⟨hd, hs, ht, hc, lower⟩ := sound e (List.mem_of_getElem? he)
    rcases e with ⟨dm, ws', goal', lower'⟩
    rw [he] at hit
    exact checkCutEntry_sound hd hs ht hc lower hint hit

theorem certifiedLower {d T L : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hnc : isConstB d T = false)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hnd : (roots.map (· &&& d)).Nodup)
    (proper : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) →
      unorientedCov pairs zs = false)
    (excluded : ∀ s < L, ¬ RunD d (T &&& d) s (roots.map (· &&& d))) :
    Lower d roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  obtain ⟨zs, hsub, hpz⟩ : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst zs
    exact excluded s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    rw [proper zs (List.mem_sublists.2 hsub) heq] at hcov
    contradiction

def readState {α : Type} (dict : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, code => dict (fld code width 0) :: readState dict width n (code >>> width)

theorem readState_map {α β : Type} (dict : Nat → α) (f : α → β) (width : Nat) (n code : Nat) :
    readState (fun i => f (dict i)) width n code = (readState dict width n code).map f := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [readState, ih]

def rootCheck (pairs : List (Nat × Nat)) (f : Nat → List Nat → Bool)
    (ws : List Nat) (s : Nat) : Bool :=
  !coversP pairs s ws || f s ws

theorem lower_weaken {d T L L' : Nat} {roots : List Nat} (h : L' ≤ L)
    (prior : Lower d roots T L) : Lower d roots T L' :=
  fun p bank reaches available => h.trans (prior p bank reaches available)

def smallExcludes (d T : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, ws => ws != [T &&& d]
  | s + 1, ws =>
    !coversP pairs (s + 1) ws ||
      !(nextD d (s + 2 - ws.length) ws (fun zs => !smallExcludes d T pairs s zs))

theorem smallExcludes_sound {d T : Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true) :
    ∀ {s ws}, smallExcludes d T pairs s ws = true → ¬ RunD d (T &&& d) s ws := by
  intro s
  induction s with
  | zero =>
    intro ws hc hr
    have e := zero_done hr rfl
    simp [smallExcludes, e] at hc
  | succ s ih =>
    intro ws hc hr
    have cov := coversP_ok hd pairs hp hr
    have child := nextD_complete hr s rfl ws (List.Perm.refl ws)
      (fun zs => !smallExcludes d T pairs s zs) (by
        intro zs h
        cases he : smallExcludes d T pairs s zs with
        | false => rfl
        | true => exact (ih he h).elim)
    simp only [smallExcludes, cov, child, Bool.not_true, Bool.or_self] at hc
    contradiction

structure ExclusionData where
  dom : Nat
  goal : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  wireCount : Nat
  wireBits : Nat
  wordBits : Nat
  stateBits : Nat → Nat
  hintBits : Nat
  hashBits : Nat
  seed : Nat
  words : Nat → Nat
  firstTags : Nat → Nat
  secondTags : Nat → Nat
  stateCodes : Nat → Nat → Nat
  stateCounts : Nat → Nat
  stateHashes : Nat → Nat → Nat
  cutCounts : Nat → Nat
  cutHashes : Nat → Nat → Nat
  cutHints : Nat → Nat → Nat
  facts : List SliceFact
  symmetries : List (List (Nat × Nat))
  checkZeroCuts : Bool

def ExclusionData.stock (c : ExclusionData) : List Nat := c.roots.map (· &&& c.dom)
def ExclusionData.target (c : ExclusionData) : Nat := c.goal &&& c.dom
def ExclusionData.aRows (c : ExclusionData) : List Nat := c.pairs.map Prod.fst
def ExclusionData.bRows (c : ExclusionData) : List Nat := c.pairs.map Prod.snd
def ExclusionData.word (c : ExclusionData) (i : Nat) : Nat :=
  if i < c.wireCount then fld (c.words (i / 8)) c.wordBits (i % 8) else 0
def ExclusionData.tagA (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.firstTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagB (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.secondTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagsOK (c : ExclusionData) (i : Nat) : Bool :=
  (c.tagA i == projBit c.aRows (c.word i)) && (c.tagB i == projBit c.bRows (c.word i))
def ExclusionData.tagged (c : ExclusionData) (i : Nat) : Nat × Nat × Nat :=
  if i < c.wireCount then (c.word i, c.tagA i, c.tagB i) else (0, 0, 0)

private theorem projectZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

theorem ExclusionData.tagged_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (i : Nat) :
    c.tagged i = (c.word i, projBit c.aRows (c.word i), projBit c.bRows (c.word i)) := by
  by_cases hi : i < c.wireCount
  · have h := ht i hi
    simp only [ExclusionData.tagsOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [ExclusionData.tagged, hi, h.1, h.2]
  · simp [ExclusionData.tagged, ExclusionData.word, hi, projectZero]

def ExclusionData.code (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateCodes s (i / 32)) (c.stateBits s) (i % 32)
def ExclusionData.state (c : ExclusionData) (s i : Nat) : List Nat :=
  let code := c.code s i
  readState c.word c.wireBits (code &&& 15) (code >>> 4)
def ExclusionData.decorated (c : ExclusionData) (s i : Nat) : List (Nat × Nat × Nat) :=
  let code := c.code s i
  readState c.tagged c.wireBits (code &&& 15) (code >>> 4)
theorem ExclusionData.decorated_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (s i : Nat) :
    c.decorated s i = (c.state s i).map (fun w => (w, projBit c.aRows w, projBit c.bRows w)) := by
  unfold ExclusionData.decorated ExclusionData.state
  rw [show c.tagged = _ from funext (c.tagged_eq ht)]
  exact readState_map c.word (fun w => (w, projBit c.aRows w, projBit c.bRows w)) _ _ _

def ExclusionData.stateHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.cutHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.cutHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.stateIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.stateHash s) h 20 0 (c.stateCounts s)
def ExclusionData.cutIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.cutHash s) h 20 0 (c.cutCounts s)
def ExclusionData.loggedCut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  let i := c.cutIndex s h
  decide (i < c.cutCounts s) && (c.cutHash s i == h) &&
     cutAt c.facts s ws (fld (c.cutHints s (i / 64)) c.hintBits (i % 64))

def ExclusionData.zeroCut (c : ExclusionData) (s : Nat) (ws : List Nat) : Bool :=
  c.facts.any (fun e => checkCutEntry e.1 e.2.1 e.2.2.2 s ws 0)

def ExclusionData.cut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  c.loggedCut s h ws || (c.checkZeroCuts && c.zeroCut s ws)

def ExclusionData.SlicesValid (c : ExclusionData) : Prop :=
  ∀ e ∈ c.facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& c.dom = e.1 ∧
    c.goal &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
    Lower e.1 e.2.1 e.2.2.1 e.2.2.2

theorem ExclusionData.cut_sound (c : ExclusionData) (hf : c.SlicesValid)
    {s ws} (hit : c.cut s (hk c.seed ws) ws = true) :
    ¬ RunD c.dom c.target s ws := by
  simp only [ExclusionData.cut, Bool.or_eq_true, Bool.and_eq_true] at hit
  rcases hit with hlog | ⟨_, hz⟩
  · simp only [ExclusionData.loggedCut, Bool.and_eq_true] at hlog
    exact cutAt_sound hf hlog.2
  · obtain ⟨e, he, hcheck⟩ := List.any_eq_true.1 hz
    obtain ⟨hd, hs, ht, hc, lower⟩ := hf e he
    exact checkCutEntry_sound hd hs ht hc lower 0 hcheck

def ExclusionData.permute (c : ExclusionData) (ws : List Nat) : List Nat :=
  pickMin 0 ws c.symmetries ws (hk 0 ws)
def ExclusionData.symmetriesOK (c : ExclusionData) : Bool :=
  c.symmetries.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms c.dom == c.dom) && (applyMoves ms c.target == c.target))

theorem ExclusionData.permute_ok (c : ExclusionData) (hsyms : c.symmetriesOK = true)
    {s ws} (h : RunD c.dom c.target s ws) : RunD c.dom c.target s (c.permute ws) :=
  pickMin_runD 0 ws h c.symmetries ws (hk 0 ws) hsyms h

def ExclusionData.check (c : ExclusionData) (s i : Nat) : Bool :=
  bar c.dom c.target c.pairs c.aRows c.bRows (maskP c.pairs.length)
    c.decorated c.state c.stateCounts c.stateHash c.stateIndex c.permute c.seed [] c.cut s i

def ExclusionData.root (c : ExclusionData) (s : Nat) : Bool :=
  rootCheck c.pairs (fun n ws =>
    let ws := c.permute ws
    c.cut n (hk c.seed ws) ws ||
      foundH c.state c.stateCounts c.stateHash c.stateIndex n (hk c.seed ws) ws) c.stock s

theorem ExclusionData.lower (c : ExclusionData) (L : Nat)
    (hd : c.dom &&& mask256 = c.dom)
    (hnc : isConstB c.dom c.goal = false)
    (hp : c.pairs.all (fun p => c.dom.testBit p.1 && c.dom.testBit p.2 &&
      !c.target.testBit p.1 && c.target.testBit p.2) = true)
    (hnd : c.stock.Nodup)
    (proper : ∀ zs ∈ c.stock.sublists, zs ≠ c.stock → unorientedCov c.pairs zs = false)
    (hsyms : c.symmetriesOK = true)
    (hf : c.SlicesValid)
    (tags : ∀ i < c.wireCount, c.tagsOK i = true)
    (checked : ∀ s ≤ L - 1, ∀ i < c.stateCounts s, c.check s i = true)
    (rootChecked : ∀ s, c.stock.length - 1 ≤ s → s < L → c.root s = true) :
    Lower c.dom c.roots c.goal L := by
  apply certifiedLower hd hnc hp hnd proper
  intro s hs h
  change RunD c.dom c.target s c.stock at h
  have hlen := run_len h
  have hcov := coversP_ok hd c.pairs hp h
  have hr := rootChecked s (by omega) hs
  simp only [ExclusionData.root, rootCheck, hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hfound
  · exact c.cut_sound hf hcut (c.permute_ok hsyms h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd rfl rfl rfl (c.decorated_eq tags) hp (c.permute_ok hsyms) (c.cut_sound hf)
      checked s (by omega) _ hfound.1.1 (Run.perm hfound.2 (c.permute_ok hsyms h))
namespace Restriction0
def dom : Nat := 0xf0000000f000000
def goal : Nat := 0xe00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 57), (26, 27), (26, 58), (56, 57), (56, 58), (24, 27), (24, 57), (24, 58), (25, 59), (26, 59), (56, 59),
  (24, 59)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction0
namespace Restriction1
def dom : Nat := 0xf000f000f000f00
def goal : Nat := 0xe000a0008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080863910820577280, 42, 58)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xaaaa
def goal : Nat := 0xa880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (3, 7), (3, 11), (5, 7), (5, 13), (9, 11), (9, 13), (1, 7), (1, 11), (1, 13), (3, 15), (5, 15), (9, 15),
  (1, 15)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction2
namespace Restriction3
def dom : Nat := 0xaaaa000000000000aaaa
def goal : Nat := 0xaa80000000000000a880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(805938248580370310103040, 9, 73)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xea000000e800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xee000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17293822573129236480, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00
def goal : Nat := 0xe800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xee00ea00e800e800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30),
  (26, 58), (28, 29), (28, 30), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61),
  (60, 62), (8, 11), (8, 13), (8, 14), (8, 27), (8, 29), (8, 30), (8, 41), (8, 43), (8, 45), (8, 46), (8, 57),
  (8, 58), (8, 61), (8, 62), (9, 63), (10, 63), (12, 63), (25, 63), (26, 63), (28, 63), (40, 63), (42, 63), (44, 63),
  (56, 63), (60, 63), (8, 63)]
def dictW : Nat → Nat
  | 0 => 0xf800f800f800f800f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aa00aa00aa00880088008800880055005500550055003300330033003300
  | 1 => 0xff00ff0088008800ff00ff0000000000ff000000ff000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x9000000070e0000000000003fdbffffffe3c7b6fffff8e3e7
  | 1 => 0x524000330c0c0a48000661818026c000038fcf8490000071c18
  | 2 => 0xf800007fe0001f00000ffc00031c0001e07f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff576d534f5fffe0448041224002a24ab2c280002aa4a8a326
  | 1 => 0xfffceff36dbf7fff99b669a5cbfffffffffffffffd55b575cd9
  | 2 => 0x1ffffe4ffe5a37ffffc0ffc9027fff871e47f80
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x98754
  | 4, 0 => 0xa86435986525987435
  | 5, 0 => 0x98630598654369864316986430698643260986415
  | 6, 0 => 0x986435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe1046eaa
  | 4, 0 => 0xa504ed666dccf13f031bfa91
  | 5, 0 => 0xf4f02c6be3ac7534d91e95f49bb71ad08fe47d2637a7b4a2
  | 6, 0 => 0xbd863164
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xea666333c8231ee1bd967d0abd8631643b07c3cc331d4a3d28c1f704
  | 5, 0 => 0xf80612c7f575fb24f355e228ef9d3fa7ebc65fcfbd863164ba2c3cebb7072625b5af5e3bb36757e2b253d2359dc00c0b9947a40682aac6c46ada0dc9634a8b704a1161e43f3696433a28f92836b5e36131b0688c2fbb99262c0b3819293b0ad7263be06a1a233d3e12ff09ea11b1d30c0df16c140b269b23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2325
  | 5, 0 => 0xc4053de40c53405
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction7
namespace Restriction8
def dom : Nat := 0xaaaaaaaa
def goal : Nat := 0xa8a0a880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff
def goal : Nat := 0xe8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(43690, 10, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000
def goal : Nat := 0xe8e00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffff
def goal : Nat := 0xe8e0e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13),
  (12, 14), (17, 21), (18, 22), (19, 23), (19, 27), (20, 21), (20, 22), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29),
  (28, 30), (0, 6), (0, 7), (0, 11), (0, 13), (0, 14), (0, 21), (0, 22), (0, 23), (0, 27), (0, 29), (0, 30),
  (2, 31), (3, 31), (4, 31), (5, 31), (9, 31), (10, 31), (12, 31), (17, 31), (18, 31), (19, 31), (20, 31), (25, 31),
  (26, 31), (28, 31), (0, 31)]
def dictW : Nat → Nat
  | 0 => 0xfc00fc00f0f0f0f0ccccccccc0c0c0c0aaaaaaaaa8a8a8a8333333330f0f0f0f
  | 1 => 0xffff0000ff00ff00fcfcfcfc
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x15340003343ec08280000601db66e7ffcf1cfc5bb3ffe79e787
  | 1 => 0x60c0003c03c0091300061861e099180030e3038000000000000
  | 2 => 0xfe00007ff8001c38000fc0fc0376f001e7de7f
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeeb97757edfffdd72eeafd80002284914b00000208290284
  | 1 => 0xffffc73f23f49ffff7df5bf5effffdd7b6eb4fffff9a744d41b
  | 2 => 0x1fffff07ff8103ffff1cfc8fd27ffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9424
  | 4, 0 => 0xa98435a76535a96525
  | 5, 0 => 0xa965306a986536a965316a9654360a963150a95305
  | 6, 0 => 0xa96535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x96192303
  | 4, 0 => 0x4757ef082c3957741fb3f482
  | 5, 0 => 0xe81b0cd0d0f2c0874ebe596b3a6bb05d33af7b4d1927c5d3
  | 6, 0 => 0xda045cc1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf9dd676ada045cc16f5afe1669062dde5f74249b5ed61dfc4517f3c9
  | 5, 0 => 0xfd185904f2ad93daeb763c9cda8b9e1ada045cc1d934b1dbd7a03fc8d6c22f50ce736063cac62ac9bfaacddfb3fd355ca89f6329a6af0298a680ddfc95c46416897be69185fef0c57be2574f767e4f0a70ef492d68e624f1653d59334a37c7d645c7b9da44a7979335a0518030a83ed0133a9a6705708dd2
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2352
  | 5, 0 => 0x4a3010d11531fc1
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 32, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeee0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58),
  (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (56, 57), (56, 58),
  (60, 61), (60, 62), (32, 38), (32, 39), (32, 41), (32, 43), (32, 45), (32, 46), (32, 53), (32, 54), (32, 55), (32, 57),
  (32, 58), (32, 59), (32, 61), (32, 62), (33, 63), (34, 63), (35, 63), (36, 63), (37, 63), (40, 63), (42, 63), (44, 63),
  (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa0000000000a0a0a0a0000000008888888800000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | 1 => 0xcccc000000000000ccc0ccc000000000cc00cc0000000000c0c0c0c000000000aaaaaaaa00000000aaaaaa0000000000aaaa000000000000aaa0aaa000000000
  | 2 => 0xeeeeaaaa00000000eeee000000000000eecceecc00000000ee00ee0000000000eaeaeaea00000000e0e0e0e000000000cccccccc00000000ccccc0c000000000
  | 3 => 0xfafafafa00000000faf0faf000000000f0f0f0f000000000f0f0c0c000000000f0f0000000000000f000f00000000000eeeeeeee00000000eeeecccc00000000
  | 4 => 0xffc0ffc000000000ffaaffaa00000000ffaa000000000000ff00ff0000000000ff00aa0000000000ff00000000000000fcfcfcfc00000000fcfc000000000000
  | 5 => 0xffffaa0000000000ffff888800000000ffff000000000000fff0fff000000000fff0ff0000000000fff0f0f000000000fff0000000000000ffccffcc00000000
  | 6 => 0xffffff0000000000fffff0f000000000fffff00000000000ffffcccc00000000ffffc0c000000000ffffaaaa00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xf373ffffe1e3e35d9ffff33f3c3e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x40000000038020200000600067aeafffff33f12
  | 2 => 0xa2a00001981da140000003300002800000066000001000000000e0
  | 3 => 0xc0000001e000001000000003800020000000070000000000000000
  | 4 => 0xa2a00001981da004000000003803230000078707060000000f0000
  | 5 => 0xe2a00001f81da1c0000003f0000323000007870700400000000e00
  | 6 => 0x500000066000008200000c00c0003ab800007e777874600000fce0e
  | 7 => 0x5b3a000679e1faa260000cc0c3c144c000198187828000003300000
  | 8 => 0x60000007800000c000000f00000176f00019f9f7f2e0000033f0000
  | 9 => 0x61c00007807e00d7d4000f33ffb5a800001e6600030e00003c03f00
  | 10 => 0x71c00007e07e00e260000fc0c3c1c000001f8000036e60003cf3f0e
  | 11 => 0x7e000007ff8000fc10000fff0031f800001ffe00038f80003f03ff0
  | 12 => 0x7f000007ffe000fd18000fff3839f800001ffe0003f150003ffc0ed
  | 13 => 0x1ff00001ffff803f980003fff0f0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x92a2a1a3820000e0c32a2c2400003861aa05b000000fc00377f
  | 1 => 0xfffed0e2912693fffd1524514393fff921406011600009286a32c12
  | 2 => 0xfffedaf2b9a7dbfffdb5c5734f27fffb680ae60407fff6d795cd3ed
  | 3 => 0xffff6c055e1001fffedababcb8fbfffd8514517047fff868e252436
  | 4 => 0xffffdffefbefffffff1f3cd5d3dbfffdb5757971f7fffb68eaf2c36
  | 5 => 0xfffffef7ffb7dbfffffc0fff2203fffff7ff7dfbffffff8f3cabf49
  | 6 => 0xffff8e066a8101ffff030c00d103fffffffffffffffffffafffeebe
  | 7 => 0xffffdffefbefffffffbffdf7dffffffe3e79aba7b7fffc78f3564b6
  | 8 => 0xfffff0e7953693ffffe00f2a2003ffffbf7dfbf7f7ffff703bf4880
  | 9 => 0xfffffdffdf7efffffff7ef7bffb7ffffe81ef64407ffff8f3cabf49
  | 10 => 0xffffffe7ffff93ffffff3ffff3dbfffff81ffe4407ffffeffefbf7f
  | 11 => 0xfffffee7ffb793fffffcafff2ab3fffff81ffe4407fffffffffffff
  | 12 => 0xffffff87fff981fffffebfffbafbfffffc7fff65b7fffff7bffdbed
  | 13 => 0x3ffffff9ffffe4ffffffcffffcf6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xa9128eb40b391c5ce37583
  | 3, 0 => 0x91b40b4cec44b492030b491c3cb4c247584ca47574ba47594d6a44b495d44748dd449489d44a4d2b44b4
  | 4, 0 => 0xd627512d6475644b5b5d5112d6d91d44b5b64757456daa444b5b6b7512d6d91d60b5b667511d7391d44b5b64751296db1a44b5b64753456d91c44b5b647d1196d91e44b5b64751216d91244b5d246d12d6d92130b5c647512d6da1d34b5b6474e2d6d8dd44b5ba47512d6591d44b5be47512d7291d3cb5b677512d6d91d40b5c24751256d91d54b5
  | 4, 1 => 0x2481d44b5a647512d6d91d6455
  | 5, 0 => 0xb647512c06b647512c16c2d91d44b6cad91d44b6b647512c9602d91d44b5b647512c36b6475134b6b6891d44b6b647512c66b6475130b6b6475944b6b647512c56d2d91d44b6b6c91d44b6b6485d44b602d9112c25b6691d44b602d91d2c35b647dd44b6b6475a44b6b647512c46b647513cb6d6d91d44b6b6489d44b60247512c0502d91d444502d7512c15b647512c26b647512c76b6475b44b6
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xd995db1d97f0a2105fc3b98e3280242b
  | 3, 0 => 0xe9b64548e88ec763e29efcedd9d74f87d82ef25db0f97eefa38b471b76d5f1066b8f100d681d020d43a8fbd21de19820
  | 4, 0 => 0xfaaef4edf89dd762f4b35d49e0e911bbd8337799cb60a481cb5058dbc9f94488c9f2e72cb2c5bb57a64bc2479fc999109f8f249e979236e69600607f95f17cf895ac9f4b9474b50a9438bb648b50a49a8b04351c6fa73b586a07a6dc62e641fe5fb4155f4dc774f54d753e234ce1221838486b9633cd1e8c2b0d14e829e023fd15aba2620dcbd03f0a511639
  | 5, 0 => 0xfdcbb879fd6dbe1ff3240c55e6e264acdbe8a029cb5058dbc7a95918c1317f59afad79d3a9438ef5a1ac6481a126a21a9e0938469b9c98728ac917f682179edc7b4160df6c82f49968c29ff7664c34904d00bdba466a38fd440cda8134d24ccf340607e12820a0302624cde21679ec4e0ac6ab6405d03a3e048b5e8f
  | 6, 0 => 0xcb5058db
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 12
  | 4 => 35
  | 5 => 31
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 64, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  exact (List.not_mem_nil he).elim
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 54 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 54 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction12
namespace Restriction13
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaaa0aa8000000000a8a0a880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(52817969058963148645776097280, 5, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa0aa80a8a0a880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0f0f0f0f0f0f
def goal : Nat := 0xe000a0008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080880403494997760, 3, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xeac0000000000000e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(805938248580370310146730, 10, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xeac00000e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f00000f0f0000
def goal : Nat := 0xe00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1080863910820577280, 19, 27)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeee00000e8e00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361376567555522560, 17, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0x222222220000000022222222
def goal : Nat := 0x222022000000000020202000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 13), (5, 21), (9, 13), (9, 73), (17, 21), (25, 29), (25, 89), (65, 73), (69, 77), (69, 85), (81, 85), (81, 89),
  (1, 13), (1, 21), (1, 29), (1, 73), (1, 77), (1, 85), (1, 89), (5, 93), (9, 93), (17, 93), (25, 93), (65, 93),
  (69, 93), (81, 93), (1, 93)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 1 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 4 → rootAt i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 4 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction20
namespace Restriction21
def dom : Nat := 0x333333330000000033333333
def goal : Nat := 0x222022000000000020202000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10563754999442345803217248802, 12, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0x3333333333333333
def goal : Nat := 0x2220220020202000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeee0eac0e8e0e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14),
  (12, 13), (12, 14), (17, 21), (18, 22), (19, 23), (19, 27), (20, 21), (20, 22), (25, 27), (25, 29), (25, 57), (26, 27),
  (26, 30), (26, 58), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53),
  (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59),
  (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (0, 6), (0, 7), (0, 11), (0, 13), (0, 14), (0, 21),
  (0, 22), (0, 23), (0, 27), (0, 29), (0, 30), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45), (0, 46), (0, 53),
  (0, 54), (0, 55), (0, 57), (0, 58), (0, 59), (0, 61), (0, 62), (2, 63), (3, 63), (4, 63), (5, 63), (9, 63),
  (10, 63), (12, 63), (17, 63), (18, 63), (19, 63), (20, 63), (25, 63), (26, 63), (28, 63), (33, 63), (34, 63), (35, 63),
  (36, 63), (37, 63), (40, 63), (42, 63), (44, 63), (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0xff0fff00ff0fff00ff00ff0fff0fff00ff00ff00ff00ff0033333300333333000f0f0f000f0f0f000f000f0f0f0f0f0000ffff0000ffff00000000ffffffff
  | 1 => 0x30f030f030f030f030333330303333303030f0f03030f0f03030303030303030300030003000300020202020202020200ff55ff00ff55ff00ff33ff00ff33ff
  | 2 => 0xa0a0a0a0a0a0a0a0a000a000a000a00070707070707070705ff05ff05ff05ff050f050f050f050f05050f0f05050f0f03ff03ff03ff03ff0333033303330333
  | 3 => 0xf0f0f0f000000000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000f000f00000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c
  | 4 => 0x22aa22aa22aa22aa22222222222222222200220022002200131313131313131311ff11ff11ff11ff113311331133113311113333111133330f0f0f0f0f0f0f0f
  | 5 => 0x33ff33ff33ff33ff3333333333333333333330303333303033332222333322223333000033330000330033003300330032323232323232323030303030303030
  | 6 => 0x77777777707070707700770077007700575757575757575755ff55ff55ff55ff55ff000055ff0000555577775555777755555f5f55555f5f5555555555555555
  | 7 => 0xa888a888a888a888a800a800a800a800a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a000a000a000a000888888888888888888008800880088007777777777777777
  | 8 => 0xaa00aa00a000a000aa00a000aa00a000aa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0a8a88888a8a88888a8a0a8a0a8a0a8a0
  | 9 => 0xaaaa8888aaaa8888aaaa0000aaaa0000aaa8aaa8a8a8a8a8aaa0aaa0a0a0a0a0aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aa888888aa888888aa00aa00aa00aa00
  | 10 => 0xc8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8aaaaa0a0aaaaa0a0
  | 11 => 0xcccc8888cccc8888cccc0000cccc0000ccc8ccc8c8c8c8c8ccc0ccc0c0c0c0c0ccc0c8c0ccc0c8c0cc00cc00cc00cc00cc00cc00c000c000cc008800cc008800
  | 12 => 0xdd55dd55dd55dd55dd00dd00dd00dd00d5d5d5d5d5d5d5d5cfcccfcccfcccfcccececececececececccccccccccccccccccccccc00000000ccccc0c0ccccc0c0
  | 13 => 0xeaeaeaeaeaeaeaeaeaeac0c0eaeac0c0eac0eac0eac0eac0e0e0e0e0e0e0e0e0e000e000e000e000ddffddffddffddffdddddddddddddddddddd5555dddd5555
  | 14 => 0xee00cc00ee00cc00ee000000ee000000ececececececececececa0a0ececa0a0ecec0000ecec0000eccceccceccceccceca0eca0eca0eca0ec00ec00ec00ec00
  | 15 => 0xeecceecc00000000eeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaacc00eeaacc00eeaa0000eeaa0000ee00ee00ee00ee00ee00ee00e000e000ee00ee0000000000
  | 16 => 0xeeee8888e8e88888eeee0000eeee0000eeee0000e0e00000eee0eee0eee0eee0eee0eee0e0e0e0e0eecceecceecceecceecceecceccceccceecceecce0c0e0c0
  | 17 => 0xeeeeeeeee0e0e0e0eeeeeeee00000000eeeeececeeeeececeeeee0e0eeeee0e0eeeee000eeeee000eeeecccceeeecccceeeeccccaaaa0000eeeec0c0eeeec0c0
  | 18 => 0xf0ff00fff0ff00fff0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f000f000f000f000f000a000f000a000eeeeeeeeeeeeeeeeeeeeeeeee8e8e8e8
  | 19 => 0xf5f55555f5f55555f5f50000f5f50000f555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f0f3f0f3f0f3f0f300f300f300f300f2f2f2f2f2f2f2f2
  | 20 => 0xfa00f000fa00f000f8f8f8f8f8f8f8f8f8f88888f8f88888f8f0f8f0f8f0f8f0f888f888f888f888f800f800f800f800f5fff5fff5fff5fff5f5f5f5f5f5f5f5
  | 21 => 0xfafaf8f8fafaf8f8fafaf0f0fafaf0f0fafac8c8fafac8c8faf0faf0faf0faf0faf0aa00faf0aa00fac8fac8fac8fac8faaaf000faaaf000fa00fa00fa00fa00
  | 22 => 0xfcf00000fcf00000fcccfcccfcccfcccfcccf000fcccf000fca8fca8fca8fca8fc00fc00fc00fc00fc00f000fc00f000fc00cc00fc00cc00fafafafafafafafa
  | 23 => 0xfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfca8a8fcfca8a8fcfca800fcfca800fcfc8888fcfc8888fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0cc00fcf0cc00
  | 24 => 0xfef0ee00fef0ee00fef00000fef00000feeef000feeef000feccfeccfeccfeccfe00fe00fe00fe00fdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcf8f8fcfcf8f8
  | 25 => 0xfefefefefefefefefefefefe00000000fefefcfcfefefcfcfefe0000fefe0000fefcfefcfefcfefcfefcaa00fefcaa00fef0fef0fef0fef0fef0fef0f0f0f0f0
  | 26 => 0xff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00f000a000ff00aa0000000000ff000000ff000000ff000000f0000000
  | 27 => 0xff888888ff888888ff555555ff555555ff00ff00ff00ff00ff00ff00fc00fc00ff00ff00f800f800ff00ff00f000f000ff00ff00a800a800ff00ff0088008800
  | 28 => 0xffaa0000faaa0000ffa8ffa8a8a8a8a8ffa0ffa0a0a0a0a0ffa0aa00a0a0a000ffa0a0a0ffa0a0a0ffa00000a0a00000ff88ff88f888f888ff88ff8888888888
  | 29 => 0xffc8ffc8c8c8c8c8ffc0ffc0c0c0c0c0ffc0eac0ffc0eac0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaafaaafaaaffaaaa00f0a0a000ffaa0000ffaa0000
  | 30 => 0xfff0aa00f0f00000fff00000f0f00000ffccffccffccffccffccffccfcccfcccffccfcccffccfcccffcceeccffcceeccffcceecc00000000ffccccccffcccccc
  | 31 => 0xfff0faf0f0f0f0f0fff0faf000000000fff0fa00faf0fa00fff0f0f0fff0f0f0fff0aaa0f0f0a0a0fff0aa00fff0aa00fff0aa00faf0aa00fff0aa00f0f0a000
  | 32 => 0xfffafffafafafafafffa0000fafa0000fff8fff8f8f8f8f8fff0fff0fff0fff0fff0fff0f0f0f0f0fff0ff00f0f00000fff0fcf0fff0fcf0fff0faf0fff0faf0
  | 33 => 0xffff3300ffff3300ffff0a0affff0a0affff0303ffff0303ffff000fffff0f0fffff0000ffff0000fffcfffcfcfcfcfcfffcfcfcfffcfcfcfffc0000fcfc0000
  | 34 => 0xffffaa00ffffa000ffffaa00f0f0a000ffffaa0000000000ffffa000ffffa000ffff8888ffff8888ffff8800ffff8800ffff5555ffff5555ffff3333ffff3333
  | 35 => 0xffffee00ffffee00ffffe000ffffe000ffffccccffffccccffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaf0f0a0a0ffffaa00ffffaa00
  | 36 => 0xffffffff00ff55ffffffffff00000000fffffff0fffff0f0ffffff00fffff000fffffcfcfffffcfcfffffa00fffffa00fffff0f0fffff0f0fffff000fffff000
  | 37 => 0xfffffffff8f0f8f0fffffffff0f0f0f0fffffffff000f000fffffffff000a000ffffffffccccccccffffffffc0c0c0c0ffffffffa8a8a8a8ffffffff88888888
  | 38 => 0xffffffffff00aa00fffffffffcfcfcfcfffffffff8f8f8f8
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8ece1d9ffffffc0fcf0f003cf878e0edd9ffffffc0fc00f3f3cf8781fe03fffffffc003fff0003fff8001fffffffffc000000fffffff
  | 1 => 0x9efe3dfffffffc3fcfff00fcfff9e3efdfffffffc3fc0ff3ffcfff9e3e3c7ffffffc3fc0ff00fc07f937226e7fffffc30f1f100c73f8
  | 2 => 0x20404080000000c0010007003800202448000000000c00107043809ffe3f7ffffffc3fffff00ffc7f9f7e3efffffffc3ff1ff00ff3ff
  | 3 => 0xae4e5c9ffffffccfc10f073c387a37246e7fffffcc0f1f107073f8a2ce459ffffffcc0cf0f0704f87a2424487fffffcc0c1010704380
  | 4 => 0xaece9d1ffffffccfcf0f383cc07a4ce899ffffffcc30f0f3808f87be7e7cfffffffcffc1ff07fc3ffb27264e7fffffcf0c1f107c43f8
  | 5 => 0xa0a54900000000cc00d0734386000040800000000000000700380a6c6cd8ffffffcc3cf033f0cf81befebd7ffffffcffcfff38fcc7f
  | 6 => 0x20c0c180000000c00f003f00f8020c00000000000c00f0000000000e8edd980000000fce0f3f3cf870c8c99180000000f0e0e3838c07
  | 7 => 0x2ece0000000000cfcf0f00000002e8cdd18000000cfce0e3f3cc072e0adc90000000cfc00d3f3c3862e00dc00000000cfc0003f3c000
  | 8 => 0xff7f3e7ffffffffff1ffc0ff07ff3732667fffffff0f1f1c0c7078f17322e7fffffff031f1c0c33f8aecedd9ffffffccfcf0f3f3cf87
  | 9 => 0xa2a54d00000000cc0ed07343f6022244c000000000c0e107043f0000040800000000000000700380f35366a7fffffff0f111c7c7388
  | 10 => 0x72016400000003f0c000c7c400061414280000003c03100c703380533366e000000330f0f1c7c73f8513122600000033030f0c0c3078
  | 11 => 0xff7f7efffffffffff1ffc7ff3fff37366e7fffffff0f1f1c7c73f873316660000003f0f0f0c7c7078722364c0000003f0c0e1c7c43f0
  | 12 => 0x7e01bc00000003ffc000f8fc000f5f7abeffffffff33ff3f8cbff9f5dfabbffffffff33f1ff8cbf8ff5d5ab2ffffffff33f12f8cbc09
  | 13 => 0x77f72260000003f3fff3c0c307861c1c380000003c03f00ff03f80f7d7efaffffffff3ff13ffcff89ffffbf7ffffffffffffff8ffc7f
  | 14 => 0x80810100000000c000c0030006000000000000000000000000000f7f7efeffffffff3fff3ffcfff9
  | 15 => 0x80810100000000c000c0030006000000000000000000000000000022244c000000000c0e107043f0002000400000000000e00000070
  | 16 => 0x82810500000000c00ec0030076082010400000000c00e00030070080810100000000c000c0030006002000400000000000e00000070
  | 17 => 0x40000000000000000700000000040000000000000000700000000040000000000000000700000
  | 18 => 0x40800000000000000700380002040400000000000e00700070080850100000000c000c0730006000040800000000000000700380
  | 19 => 0xa0854100000000cc00c07340060a0054000000000cc0000734000082810500000000c00ec0030076002000400000000000e00000070
  | 20 => 0xfb7b76f7fffffffcf1fdc7f73fe0a2a54d00000000cc0ed07343f60a2a10500000000cc0ed00300760a2054400000000cc0e00734070
  | 21 => 0x80810100000000c000c0030006a2424487fffffcc0c10107043809e3e3c7ffffffc3fc0ff00fc07f000000000000000000000000000
  | 22 => 0x8000000000000000380000000808100000000000e003800c0000800000000000000e000000000000080000000000000003800000
  | 23 => 0xc0898100000000f000c38380060c0098000000000f00003838000088810100000000c0e0c003000600800000000000000e000000000
  | 24 => 0xe8edd980000000fce0f3f3cf870c8c99180000000f0e0e3838c070c8c00000000000f0e0e00000000c0098000000000f00003838000
  | 25 => 0xf5d5ab2ffffffff33f12f8cbc0961c18300000003c03f00f803c00f5d5ab2ffffffff33f12f8cbc092cccd998000000cf0f0e3f38f87
  | 26 => 0xffffbf7ffffffffffffff8ffc7ffdddbb3fffffffff3f1ef8fbc0ffdd5bb2fffffffff3f12f8fbc09
  | 27 => 0xa2a54d00000000cc0ed07343f60a0054000000000cc0000734000000040800000000000000700380002000400000000000e00000070
  | 28 => 0xc0098000000000f000038380000c8c99180000000f0e0e3838c0700a08140000000000ee03800c7000808100000000000e003800c00
  | 29 => 0x80c100000000000e003f00c000000c0000000000000003f000000cac99580000000f0eee3838c770c2098400000000f00e03838070
  | 30 => 0xa00d4000000000cc0003f340000080c180000000000e003f00f8000800000000000000e00000000000800000000000000e000000000
  | 31 => 0xc8c00000000000f0e0e00000000c00d8800000000f00003f383800aaad5d00000000cceed3f34ff60a80d5000000000cce003f34c00
  | 32 => 0xa00040000000000ee000000700c8cd9980000000f0e0e3f38f870c8c99180000000f0e0e3838c070c8c00000000000f0e0e0000000
  | 33 => 0xe0810100000000fc00c00300060e00dc000000000fc0003f3c0000e0000000000000fc000000000000a0c1c0000000000ee03f00ff0
  | 34 => 0xe00dc000000000fc0003f3c0000e8cdd180000000fce0e3f3cc070e8c54000000000fce0e07340000e00dc000000000fc0003f3c000
  | 35 => 0xeae00400000000fceef00000700eae00000000000fceef00000000eacdd580000000fceee3f3cc770e20dc400000000fc0e03f3c070
  | 36 => 0x41010200000003003000c00300040010000000003000000c0000000eaeddd80000000fceef3f3cff70eae10500000000fceef0030076
  | 37 => 0xde3f3c7fffffff3fc0ffc0fc07f513122600000033030f0c0c3078513000000000033030f0000000050012000000003300000c0c0000
  | 38 => 0xf37366e7fffffff0f1f1c7c73f8717162e0000003f031f0c7c33f861414280000003c03100c703380533366e000000330f0f1c7c73f8
  | 39 => 0xf5d5ab2ffffffff33f12f8cbc097401a800000003f30000f8c8000f5d5ab2ffffffff33f12f8cbc0961c18300000003c03f00f803c00
  | 40 => 0x490912100000030c300cc03300641010200000003003000c003000ffffbf7ffffffffffffff8ffc7ff5f5ab6ffffffff33ff2f8cbc79
  | 41 => 0x41014200000003003000c703000593932700000033c30fcc0f307e580930100000033c000cc0f0006513122600000033030f0c0c3078
  | 42 => 0x50016080000003300000c7c0380490952900000030c300cc7333864b0156000000030cf000c73700041014280000003003000c703380
  | 43 => 0x5b3976700000033cf0fcc7f707e5b3176600000033cf0f0c7f70785a0974100000033cc00cc7f4006513162e00000033030f0c7c33f8
  | 44 => 0x41818300000003003e00f803c0041018200000003003000f80300040818100000003000e00f800c005b3b76f00000033cf0fdc7f73fe
  | 45 => 0x5001a000000003300000f8c00004d8d9b180000030f3e0ef83bc074d019a000000030f3000f83b00049a993500000030c3eecf833c76
  | 46 => 0x5c09b8100000033f000cf8f80065c01b8000000033f0000f8f800051b1a360000003303ef0f8c3c785081a100000003300e00f8c0c00
  | 47 => 0x5d31ba600000033f30f0f8fb0785c8db9180000033f0e0ef8f8c075c29b8500000033f00ecf8f80765c01b8000000033f0000f8f8000
  | 48 => 0x4181c380000003003e00ff03f80fdfdbb7fffffffff3ffef8fbc7f5dbdbb780000033f3efef8fbc7f5d39ba700000033f30fcf8fb07e
  | 49 => 0x5081e180000003300e00ffc0f805001e000000003300000ffc00004f01de000000030ff000ff3f0004d8ddb980000030f3e0eff3bf87
  | 50 => 0x5dbdfbf80000033f3efefffbfff5c01f8800000033f0000fff838051b1e3e0000003303ef0ffc3ff851b12260000003303ef0c0c3078
  | 51 => 0x5fbffff80000033ffefffffffff5fbe00000000033ffeff00000005fbdff780000033ffefeffffc7f5e01fc000000033fc000fffc000
  | 52 => 0x60010000000003c00000c00000060000000000003c0000000000006001c000000003c00000ff0000060010000000003c00000c000000
  | 53 => 0x61c00000000003c03f0000000006101c200000003c03000ff030006081c100000003c00e00ff00c006001c080000003c00000ff00380
  | 54 => 0x61c10200000003c03f00c00300061c10200000003c03f00c00300061c00000000003c03f00000000061c00000000003c03f000000000
  | 55 => 0x6809d010000003cc000cff30006f5d5eb2ffffffff33f12ffcbc0961c1c380000003c03f00ff03f8061c18300000003c03f00f803c00
  | 56 => 0x6021c040000003c000e0ff0007060000000000003c00000000000069c91210000003cc3f0cc03300669c81010000003cc3f0c0030006
  | 57 => 0x6a015400000003ccc000c73400069e81050000003cc3fec003007661e00040000003c03fe0000007060000000000003c000000000000
  | 58 => 0x6bebd7d0000003ccffedff37ff66beb56d0000003ccffedc7373f66a010000000003ccc000c0000006a01d400000003ccc000ff34000
  | 59 => 0x69c81010000003cc3f0c003000661c00000000003c03f0000000006001c080000003c00000ff003806001c000000003c00000ff00000
  | 60 => 0x6d8ddb18000003cf3e0eff3bc076c8dd998000003cf0e0eff38f876c8c0000000003cf0e0e00000006c8dd918000003cf0e0eff38c07
  | 61 => 0x70012000000003f00000c0c000070012000000003f00000c0c00006dcddb98000003cf3f0eff3bf876dcd9b18000003cf3f0ef83bc07
  | 62 => 0x70212040000003f000e0c0c00707001e080000003f00000ffc038070016080000003f00000c7c038070012000000003f00000c0c0000
  | 63 => 0x71312260000003f030f0c0c307871300000000003f030f0000000071016280000003f03000c7c33807131e260000003f030f0ffc3078
  | 64 => 0x71f12260000003f03ff0c0c307871c12000000003f03f00c0c000071b1e360000003f03ef0ffc3c787131e2e0000003f030f0ffc33f8
  | 65 => 0x7bfb76f0000003fcfffdc7f73fe7a017400000003fcc000c7f400079f93270000003fc3ffcc0f307e71f1e3e0000003f03ff0ffc3ff8
  | 66 => 0x7e01fc00000003ffc000fffc0007dfdbb78000003ff3ffef8fbc7f7dbdfb78000003ff3efefffbc7f7c01b800000003ff0000f8f8000
  | 67 => 0x7f41fe80000003fff100ffff3807e0bfc90000003ffc00dfffc386fe43fc87ffffffffc101fffc380fe0ffd9fffffffffc00ffffcf87
  | 68 => 0x7e09fc10000003ffc00cfffc0067e01fc00000003ffc000fffc000ffd5ff2fffffffffff12ffffc09ff73fee7fffffffff1f1ffff3f8
  | 69 => 0x7e01fc00000003ffc000fffc0007e012000000003ffc000c0c00007e000000000003ffc00000000007e01fc00000003ffc000fffc000
  | 70 => 0x7e01fc00000003ffc000fffc0007e2bfcd0000003ffc0edfffc3f67e2b2040000003ffc0edc0c00707e01fc80000003ffc000fffc380
  | 71 => 0x7e81fd80000003ffce00fffcf807e01fc00000003ffc000fffc0007e8dfd18000003ffce0efffcc077e81fd00000003ffce00fffcc00
  | 72 => 0x7fbdff78000003fffefeffffc7f7f01fe80000003fff000ffff3807f31fe60000003fff0f0ffff0787f01fe00000003fff000ffff000
  | 73 => 0xfffe3f7fffffffffffff00ffc7f7ffe0000000003ffffff00000007ff1fe60000003fffff0ffff0787fc1fe00000003ffff00ffff000
  | 74 => 0x7ffe9918000003ffffff3838c077ffe0000000003ffffff00000007ffe1050000003ffffff00300767ffe1010000003ffffff0030006
  | 75 => 0x7fff2260000003ffffffc0c30787fff2260000003ffffffc0c30787fff0200000003ffffffc0030007fff0000000003ffffffc000000
  | 76 => 0x7fffc080000003ffffffff003807fffbb78000003fffffff8fbc7f7fff3270000003ffffffc0f307e
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1801000030900006840000000000041000000009204840000000007e07c00377f0003fbf00000000001ffc000000dbffdff
  | 1 => 0x39e39c3543bf00dc6df0000000038679c3540b609fc4df0000000038638c3540b600dc05b000000000a80a01051c10045360
  | 2 => 0x4080004081010400200000000004080004081010400200000000003c63cc3564b600de85b000000003ae3ac3551f700dd37b
  | 3 => 0x4080004081010400200000000004280204091410401320000000004180104083090400684000000004080004081010400200
  | 4 => 0x800000820800200000000000000818010820b0920006840000000078e38c75c1b704dc25b0000000048808050c1810444240
  | 5 => 0x14184104883090d20684000000014184104883090d2068400000000c08000c28901240020000000000b8638cb748b620dc05b
  | 6 => 0x1c18410ca8b092d2068400000001c18000ca8b09240020000000001c18410ca8b092d20684000000018104108a0a082920484
  | 7 => 0x1c18000ca8b09240020000000001c10410ca8a082d2048400000001c18410ca8b092d2068400000001c00400ca88002d20000
  | 8 => 0x38638c3540b600dc05b00000000080080104080004404000000000028020001141000132000000001c18410ca8b092d20684
  | 9 => 0x26acaa954d1e54655372000000024a88a150d1c14645360000000024288214091414601320000000004080004081010400200
  | 10 => 0x248088150c0804644040000000024288214091414601320000000024a88a150d1c14645360000000020a08a11050c04245160
  | 11 => 0x27aebad75d1f746dd37b000000024a88a150d1c14645360000000024a08a150d0c04645160000000024a88a150d1c14645360
  | 12 => 0x4b81382b74880b0dc0400000000496b166a33d53b08bb290000000495b156a32f1bb08ae8d00000004943146a32c12b08a809
  | 13 => 0x6deb9e7f3fdd3f6cfb6900000006c69863c2bd41f603b2000000004d4b146e3ad13b48aa0900000004bc73ceb76cb6b0de85b
  | 14 => 0xfffffffa0208210010404201120fffffff92146180c022c0930496fffffff9010410080208092048400000006deb9e7f3fdd3f6cfb69
  | 15 => 0xfffffffb234e390c126c4b315b6fffffffb030c310812484b215a4fffffffa6acaa954d1e54655372fffffffa2a4aa91450e44255172
  | 16 => 0xfffffffb2b4eb91c52ec4b755f6fffffffb2a4ea91c50e44b75172fffffffb294e991c42ac4b744d6fffffffb2b4eb91c52ec4b755f6
  | 17 => 0xfffffffb4388214893494601320fffffffb420c214890404f21120fffffffb410c114882084f20484fffffffb400c014880004f20000
  | 18 => 0xfffffffb6b8eb15cd3c94f757e4fffffffb6a4ea95cd0e44f75172fffffffb614e194c822c4f30496fffffffb438c314893494f217a4
  | 19 => 0xfffffffb694e995cc2ac4f744d6fffffffb680e815cc0804f74040fffffffb6bceb95cd3ed4f757f6fffffffb6bcaa95cd3ed4655372
  | 20 => 0xfffffffb6bceb95cd3ed4f757f6fffffffb6bceb95cd3ed4f757f6fffffffb6bceb95cd3ed4f757f6fffffffb6a4ea95cd0e44f75172
  | 21 => 0xfffffffd35775e2d263e99bac9ffffffffc74f34e65a537949aa1bfffffffc3c73ce3564b690de85bfffffffc34734e252436909a81b
  | 22 => 0xfffffffdb5775eaf2e3eb9bac9ffffffffd8514528a2e08b922c84fffffffd8510428a2e08b002800fffffffd8114128a0a08b920484
  | 23 => 0xfffffffdb1571aaf0a2cb9b8496fffffffdb01702af0800b9b8000fffffffdb5775eaf2e3eb9bac9ffffffffdb5734eaf2e3eb09a81b
  | 24 => 0xfffffffdf5f75eefaf3fbdbae9ffffffffdb5775eaf2e3eb9bac9ffffffffdb56002af2e3e2000000fffffffdb4774eaf2c36b9ba81b
  | 25 => 0xfffffffd953556ab2e1ab9aac8dfffffffd8514528a2e08b922c84fffffffcb4734ea72c36b09a81bfffffffdf5f75eefaf3fbdbae9f
  | 26 => 0xfffffffe061863003440d203920fffffffdbd77debf6ebeb9fecdffffffffdb5775eaf2e3eb9bac9ffffffffdb43746af2c12b9ba809
  | 27 => 0xffffffff7fffff7df7ffdffffffffffffff7c7fcf7de4b6dffe85bffffffff77ff7f6db77fdfbbfbffffffffe3e7bef3574f6d2df97b
  | 28 => 0xffffffffb81f83bf4880fbfc040ffffffffb77f7faf3e7efbbbdbfffffffffaf5efb9e7eecfb77df6ffffffff871c738a3e48fb23da4
  | 29 => 0xffffffffc51c53caae08ff22c84ffffffffc01c03ca8800ff20000ffffffffbf7fffbf7efefbffdffffffffffba5fabbf58e4fbfd172
  | 30 => 0xffffffffe81e83dec880ff74040ffffffffc79c73cabf49ff23fa4ffffffffc79863cabf49f603b20ffffffffc78003cabf492400200
  | 31 => 0xfffffffff7e003efbf7f2400200fffffffff39f33ef9b49ffb97a4ffffffffefdefbdeffedff77ff6ffffffffed1ed3deee88ff76cc4
  | 32 => 0xfffffffffffbeffffffff6dfb7bfffffffff7ff7fefbf7fffbbfbffffffffff7ff7fefbf7fffbbfbffffffffff7fb6fefbf7ff69bb3b
  | 33 => 0xfffffffff95f9bffcaacfffc4d6fffffffff81f83ffc880fffc040fffffffff81b83ffc880f6dc040fffffffffffffffffffffffffff
  | 34 => 0xfffffffffe1fe3fffcc0ffff960fffffffffd7fdfffeebefffecdffffffffffd6e83ffeebe6f74040fffffffffc7fcfffecb6fffe85b
  | 35 => 0xfffffffffffbeffffffff6dfb7bffffffffffe003ffffff2400200ffffffffff7ffffffefeffffdfffffffffffe7feffffcf6ffff97b
  | 36 => 0xfffffffe061863003440d203920fffffffe021823001040d201120ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 37 => 0xfffffffe387b8f3540b6d2dc05bfffffffe3e7bef3574f6d2df97bfffffffe3e60033574f60000000fffffffe381b83354080d2dc040
  | 38 => 0xfffffffe7efbef75f5f7d6dfb7bfffffffe7efbef75f5f7d6dfb7bfffffffe46986340b541d603b20fffffffe7efbef75f5f7d6dfb7b
  | 39 => 0xfffffffebc3bc7b76c92f2de849fffffffeb81b83b74880f2dc040fffffffe963967a33c52f28b929fffffffe861863823c40f203920
  | 40 => 0xffffffff275e7b0c366cdb33db6ffffffff071c73083648db23da4fffffffebe7befb77cf6f2df97bfffffffebe7befb77cf6f2df97b
  | 41 => 0xffffffff461c6348b440df23920ffffffff3f7fff3d76fedbffdffffffffff395f9b3d42acdbfc4d6ffffffff3f7fff3d76fedbffdff
  | 42 => 0xffffffff7b9fb37dd3c9dffd7e4ffffffff77ff7f6db77fdfbbfbfffffffff6e1ee35cf4c0df77960ffffffff479c7348b749df23fa4
  | 43 => 0xffffffff7f7fff7df6fedfffdffffffffff7e7fef7df4f6dfff97bffffffff7d7fdf7de6bedffecdfffffffff7fffff7df7ffdffffff
  | 44 => 0xffffffff871c738a3e48fb23da4ffffffff861c638a3c40fb23920ffffffff851c538a2e08fb22c84ffffffff7fffff7df7ffdffffff
  | 45 => 0xffffffffb81f83bf4880fbfc040ffffffffb77f7faf3e7efbbbdbfffffffffb61f63af3c40fbbb920ffffffffaf5efb9e7eecfb77df6
  | 46 => 0xffffffffb95f9bbf4aacfbfc4d6ffffffffb81f83bf4880fbfc040ffffffffbf7fffbf7efefbffdffffffffffbd1fd3bf6e88fbfecc4
  | 47 => 0xffffffffbe7fefbf7cf6fbff97bffffffffbd7fdfbf6ebefbfecdfffffffffbb5fbbbf5aecfbfd5f6ffffffffbb1fb3bf5ac8fbfd5e4
  | 48 => 0xffffffffc79c73cabf49ff23fa4ffffffffbf7fffbf7efefbffdffffffffffbf7fffbf7efefbffdffffffffffbf7fffbf7efefbffdff
  | 49 => 0xffffffffff9ff3ffffc9fffffe4fffffffff81f83ffc880fffc040fffffffffe1fe3fffcc0ffff960fffffffff7ff7fefbf7fffbbfbf
  | 50 => 0xffffffffffffffffffffffffffffffffffffb9fb3ffdbc9fffd7e4ffffffffffffffffffffffffffffffffffffffbeffffffff6dfb7b
  | 51 => 0xfffffffffffffffffffffffffffffffffffffe003ffffff2400200ffffffffff7ffffffefeffffdfffffffffff81f83ffc880fffc040
  | 52 => 0xffffffffc39823ca9b49f601320ffffffffc38003ca9b492400200ffffffffc01c03ca8800ff20000ffffffffc01803ca8800f600000
  | 53 => 0xffffffffc78003cabf492400200ffffffffc61c63cabc40ff23920ffffffffc51c53caae08ff22c84ffffffffc39c33ca9b49ff217a4
  | 54 => 0xffffffffc79c73cabf49ff23fa4ffffffffc79863cabf49f603b20ffffffffc78c33cabf496f217a4ffffffffc78413cabf492d20684
  | 55 => 0xffffffffe15e1bce8a2cff30496ffffffffd43d47ebac12ffaa809ffffffffc79c73cabf49ff23fa4ffffffffc79c73cabf49ff23fa4
  | 56 => 0xffffffffea5eabded8e4ff75172ffffffffe80a83dec8806654040ffffffffe7de7bcebf6dff33fb6ffffffffe7c61bcebf6d2d30696
  | 57 => 0xffffffffe81e83dec880ff74040ffffffffefcebbdeffed6f757f6ffffffffefcaabdeffed6655372ffffffffeb8aa3dedbc96655360
  | 58 => 0xffffffffefdefbdeffedff77ff6ffffffffefdefbdeffedff77ff6ffffffffeb9aa3dedbc9f655360ffffffffe81e83dec880ff74040
  | 59 => 0xfffffffff7f75fefbf7fbdbae9ffffffffff7f34fefbf7fb49aa1bfffffffff7ff7fefbf7fffbbfbffffffffff47f4fefac36ffba81b
  | 60 => 0xfffffffff77f7fefbe7effbbdbffffffffff7ff7fefbf7fffbbfbffffffffff7e003efbf7f2400200fffffffff57f5fefae3effbac9f
  | 61 => 0xfffffffffb9b83ffdbc9f6dc240fffffffff81b83ffc880f6dc040fffffffff7ff7fefbf7fffbbfbffffffffff7ff7fefbf7fffbbfbf
  | 62 => 0xfffffffffbdbabffdbedf6dd372fffffffffb9fb3ffdbc9fffd7e4fffffffffb9fb3ffdbc9fffd7e4fffffffffb9ba3ffdbc9f6dd360
  | 63 => 0xfffffffffffbeffffffff6dfb7bffffffffffe003ffffff2400200ffffffffff9ff3ffffc9fffffe4fffffffffe7feffffcf6ffff97b
  | 64 => 0xfffffffffffbeffffffff6dfb7bffffffffff9b83ffffc9f6dc240ffffffffff7ffffffefeffffdfffffffffffffffffffffffffffff
  | 65 => 0xffffffffffffffffffffffffffffffffffff81f83ffc880fffc040ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 66 => 0xfffffffff81f83ffc880fffc040fffffffffffffffffffffffffffffffffffff7ffffffefeffffdfffffffffff81f83ffc880fffc040
  | 67 => 0xfffffffffa9fa3ffd9c1fffd360fffffffff99f93ffcb89fffc6c4fffffffff89f83ffc981fffc240fffffffff81f93ffc880fffc4c4
  | 68 => 0xfffffffff95f9bffcaacfffc4d6fffffffff91f93ffca88fffc4c4fffffffffc3fc7ffec92fffe849fffffffffa9fa3ffd9c1fffd360
  | 69 => 0xfffffffffb9fa3ffdbc9fffd360fffffffffb9ba3ffdbc9f6dd360fffffffffb8003ffdbc92400200fffffffffa1fa3ffd8c0fffd160
  | 70 => 0xfffffffffc7fcfffecb6fffe85bfffffffffbdfbbffdbedfffd7f6fffffffffbdbabffdbedf6dd372fffffffffb9fb3ffdbc9fffd7e4
  | 71 => 0xffffffffff9ff3ffffc9fffffe4fffffffffe1fe3fffcc0ffff960fffffffffd7fdfffeebefffecdffffffffffd1fd3ffee88fffecc4
  | 72 => 0xffffffffff7ffffffefeffffdffffffffffff9ff3ffffc9fffffe4fffffffffe7feffffcf6ffff97bfffffffffe1fe3fffcc0ffff960
  | 73 => 0xffffffffffe3cfffffff24dea5bffffffffffe003ffffff2400200ffffffffffffefffffffffffb7bffffffffff9fe3ffffc9ffffb60
  | 74 => 0xfffffffffff75fffffffbdbae9ffffffffffff34fffffffb49aa1bffffffffffeebbffffff6f757f6ffffffffffe61bffffff2d30696
  | 75 => 0xffffffffffffffffffffffffffffffffffffffbeffffffff6dfb7bfffffffffff863fffffff603b20fffffffffff823fffffff601320
  | 76 => 0xfffffffffffc33ffffffff217a4ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x3fcc44b3
  | 3, 0 => 0x7ca58c44c481bf4c45249342d686d4933a1826d47fbe8c452472258c44849342d547146ea591e87474a58c448489b6d2c914933a1488246cae8a85248034cc44e47c2b0c452489b752c9049342d4684495b512c894933a158724
  | 4, 0 => 0x85b695891312bc5a89631139626e06ea5922b26859e8a843572b892c62242c4dba96478e962d044b188a4b0b80368c45257c258c452242c99babc2a149616d752208a4b2685b0ca843585b752c5c26ac59baac31149616e64b18890b0b819b4c45256a34d2c62272c2db4a43114964cf24b1609cb037ca58c4525933512c89312c99fed431139616e55618890b2c6a258c44e585c0d4462292c9a16b93694964ed44b1889caf66eac0c44c5953512c62272cada896309396170069988a4ae76d258c4485
  | 4, 1 => 0x93375745428ac2dba96418e9616dd5623cc4b296eae8a852581bd9ba6f312c61ae6c3112165d006a1889cb0b81aa0c44c596b512c62272bfdbad431139616d7609b4a4b037b2a0c4525934012462272801fed4311391fcd44b1889cb266a258dc6258c3695862292b692c86311215b4d44b1889cb136eb612c9157fbd9a862292cc226dd4b24564d0b75a9104b0b4b20cc44858dc0cc452242b512c622707d616dd4715086b2281aa0c4525973512a62272c99b8ba2a1495eed44b188a4b3269258c44e5
  | 4, 2 => 0xf66ea58c44d59342dd6ac392c99a8c12a1396169640168a4b186ba90c45256ea591e851d2bfda8d23113964cd44b16c9cb0b6eb38a843590c08c452242c8606622712164d0b7aac0e2b0b6ea58ba4c585b5d5872292c61ca963112162ceb4b18890aff6a258c44e5813512c62292c6206ac311495ec963113090b2676a58c44e581a590c62242c0da8963113964d0b8228d22b0b6da90c45256bae96654292c61aeac310f15fed44a188a4b2685bad826d5
  | 5, 0 => 0x6ba58c452240cda4d1d6ea58e852681b75749631149a16da6a258c452685c0dbaae31149a35026ea58c452693375769631149a16ea6ea58c44768d40dba9631139a16d74b18890436933517c9631149a4cd44b1889c00697461baac31149a5cdd4b218c448685b752c8331149a5cdd6a258c44e685c0dba962e9498012e6a258c44e5933c9a89631139a511385b752c91685c0d2c6226121800d74b218c44856bae92c6229121a4d1d6eac0bc3c60035da89631139616db53258c45269342dbaa54b245a512689b752c9169342d2c7a3113da06f64b188a44869342dbacf2a10da17056ea58c4526
  | 5, 1 => 0x85bd1b4962d149a170356188a44869742df86229121a4cd44b188a84e693461ba9639149a4cdd4b228c052689b75b49631149a4d0b6eac0c44066bb512c9431149a4c963d988b44869346d2c7a31149a43037b374c45268c35d2c91311218010b81aa0c45259742e00d431149a4d0b4b1e8e45268c35d2c6227121a16da54258c45268eb75b4962f149a4cd469258c44e685b5d825429121a17036e988c05266eb692c8631149a16ff6eb50c452685b5d5862240f1a16dd4b23cc43a693475ba6c2f149a4d0b80248c45260042dfed431149616da59a58c452685b75b096488e9a4cd44b188c24e6
  | 5, 2 => 0x85b5d2c8a31121a17036eac0c44c69347d2c7631149a4cd44b248c44e685bd1ba962c949a06f66eac0c4526933512c9531139a4d0b63a58c45269344dba963a9498010b6d2b0c452593375789631149a42d74a188a44868c35d589631149a4d0b61a58c443693469bac12a139a4cba4b1e8c452693461ba6c31121a4cdd4b244bc4f69342d72a831149a4cd64b1889c48600499a896270b964d0d6eb04a852693485ba94488e9a17036ea58c44d685b5d2c6228121a4d0b6eb04da52685a59047f2d1498012181374c45250042e06dd37989617034b1e8c45269330d749631149a5d1d7e374c4526
  | 5, 3 => 0x7b3752c6229131a06dd4b218c45269342d827a2a149a4d186eab0c43c6934612c822d149a4cd44b188b04e68440dba9631149a4c9643188b448685c0d669631149a4cd44b188b44e692bd9ba9631149a16dd6d2590252685bfda89631149a16c84b1e8c45266ea591e8531149a42d74b1889c48685bbdba9631149a4d0b76a58c4526004a226dd4b245617036a258c452685b5d486229121a4d0b4b1c4c448689b5d2c6229121a4cd14b1889e4869342dbaac3a989a2cdd4b188a44860042dae6c3112164d0b61b04a85268c35d2c62290e5a17036ea6cc45268eb5d2c5e29121a4d0b4b1e8c4436
  | 5, 4 => 0x85bb92c6229121a4d0b4b1f0c4486933758a9631149a26e06ea58c452685c0dbaa631149a4d0b6a258b65269337574962b949a16dd4b200c45269342d926b31149a4d0b4b228b44869337574542910da4d0b6ea44a843690c2e066229121a4cd44b1889c2e6934612c622906da4d006a258c44e68640dba9631149a4d0b64a4cc452689c0dba9631149a16d755a58c452685b692c9131121800d44b1889c0059342dbaa34b245a4cdd4b220c452693375288c31149a16da4b1889c48685c0d509631149a3b036ea58bc52693461bac12a149a17036e988ae52685ba9b49631121a4cdd5d2cca8526
  | 5, 5 => 0x9744dba96488e9a4d0b689b0c448685b692c62290e5a2edd6d258c45260042dca963112164cdd60a18a852685b5d2c7031149a16d74b188a43e6934752c7a2f149a14f66ea58c452689b75ae96488e9801266a1889c2058c3692c6229121a4cdd66304a852681bd9ba622a149a4d0b5b258f452685b75a69631149a4d0b8024cc45269342da8c12a1499bad760ae8a852685b69589631149a5d0b4b208b45269342dc69631121801264b1889c09593481ba96488e9a4d214a1e8c45266eb51a49631139a4d0b6eab0e452600351a49631139657266a258c44e6933755a962f149a43036e988a44e6
  | 5, 6 => 0x46e06dd3114964cdd65258c45269342d725429121a16d74b1d4c44869342cd8622d121a48dd68258c45268935d2c6229121801166ea58c452585c0d2c9131121a17024b188a44866bae9669631149a4d1e4b1e8c452685b752c8f31121a17034b1889c48673b75b49631149a16dd4b1e4c452697c2dbaa431149a4d0b6eab0c44369342dba964110da5d266a258c44e66a3492c9431149a16d74b208a439685c0dbabf31149a4d0b6eac0e262685b5d449631149a4d0b5ca590452689b75b09631149a4cd74b218c448685b75b496488e9a4cd76a258c44e693461baa431149a16dd4b188a4376
  | 5, 7 => 0x9342dbabd2a149a16da5ca58c45268c40d2c6229121a16d760acca85268340dba9631149a4cd44b1889c206933512c6227025a65266a258c44e685a58f47931149a4d204b1e8c452685b5d5862290ed9bada5d258c452693469ba9637189a4d0b79258b05268a35d2c6229121a4d0b6ea59223f69342d88962d149a4d0b79258b45268d375b49631139a5d0b6ea68c452685bedba9631149a5d0b6ea90c45268c35d2c62240f1a4d0b6ea592241685b5d2c6d31149a4cdd4b22cc452685b69aa9631149a4cd44b24cc44e6933757c962f949a4cc64b1e8c452685b5d2c6227921a16e04b188a4486
  | 5, 8 => 0x9348dbaba2a149a4d0b6ea910452698c99baba2a1499cae26ea58c452685b81ba96488e9a4cdd5d259223a68c35d2c6229111a4d136ea992c91685c1dba9631131a4cd460a58c44e69337572b72a149a16da4b1e8c45269742dbaac48989a16d74b1889026685b69586229121a4d0b4b1b4b45269342d66ac31149a17036ea59223a68db5d2c6229121a4d0b59a590452685b952c6229121a16e66ea58c45269135d509631149a16d74b1c8a448685b85ba96311498010b6ea591e3a585c0cc45429121a170a6ea58b85269342dbac12b149a5d0b80374c452685b652c622910da16d469a58c4526
  | 5, 9 => 0x24d0b6b9b0c4486
  | 6, 0 => 0x9342da89631168a4f0b6ba58c452240e9c010b6eb5cd86229349a16dd67a58c44379342dbad14b1bcc4f0b6eb5d409631149c01266e9b0c45200b42e06dd4b188bc52790c2dae963114890f2690b75286229121e4d0b6ea58c4521fbc9a30dd56258c45279348dbaba4b188a4f26903752c9131149e16dd6ba591462293c9a16dd4b190c45279342dba96311488af2e85b752c622b949e4d0b6ea58d462293c9a169631168903c785b75b4c14b188a4e0085b5d2c91311218012685b752c6f17342e06dd4b188a40179342dba963114882e00933757496310c18010b81b75606229300216d74b1889c48693461ba96311485cf2e8eb752c622f149e4d186ea590462293c9a16dd4c258c4527
  | 6, 1 => 0x42da8963114800d1d85b75b49631149e4cdd4b218c45a29380216dd6b988602069342dbab958188a4f268c3752c62290e5e4d1d6ea58bc522438024d0b3d188a420600499ba621808002d266ea58c46029139e5d0b6ea812c62293c9a17016ea58c45279342dba964518890f216eb5d2c6229139c00dd6d258c45200b4ba16dd4b244c44879342dbaae3114878e0093485286229015a4d0b6ea752c62293cba16dd4b228c45279347616dd36188a4f0b6eb5d4c9631149c010b6e9485c200fb49a16dd4b1c4c4527004a216dd4b24474d2685b512c622c149e5d0b6ea58c44e243c9a16b34b188a44879342dba96488e840f2690b7528622d149e4cdd68a58c45227bc2e06f66ea58c4527
  | 6, 2 => 0x85c0dba963114874f2685b752c6e31149e4d1a6ea5926622738025d0b6e9886020693485ba94311485cf2685b512c62290b9c012685b75725429349a42dd4b1889c4870049a1edd4b1485cd2185c0dba9631149e16dd6d258c452033c2dbada4b188a44e70049a3a962f1480ad2685b752c94488e9e4d0b803512c62293c9a16dd61258c45279342dbaa43114890f2685b759ec12a149e5d216ea58c4522738024d0b290b84005685ba9bada4b188a4f2689b752c6229121c01268c374c45210349a16a84b188b45279742dbaa64b188a4e00932590c6229015a4d0b6ea58c45210b8024d0b6e9b0c44860042e04dd4b188a4c0090b75286229001a16d74b188a4481a3c2dae963114890207
  | 6, 3 => 0x9342dba9645168a4e009342d2c6f31015a4cdd4b218c452173c9a470b6eb04a85279342d2c7a3114802f2685b753e9631149e4d136ea992c62293c2dae964a188a44870049a16dd580f05cd2685b752c6229035e4d1d7e3752c622938023add4b178a40069342dbac14b24474f2685b7dba9631149c01186ba58c45224349a16fc4b188a44879742dba9641188a4e0085b74a42e10001a4d0b6ea652c62293c9a16dd4b188a44979342dbaa74b188a4e009344d2c62290158012685a58602e02b0024d0b6eb04a83069342dba96311484ae0093461ba96310c1800dd4b218c45200349a42dd4b228c45270042dc0dd4b188a4c006eb5d2c5217005a4d0b6ea58c45213bc2dbada4b244c4527
  | 6, 4 => 0x9342dba963114812f268d3752c6227081c01266e988a42000b49a30dd4b188a43c700499ba96488e802d2e8c3752c6229121c010b6ea58de620030024d0b4b188a42360042dba963114804d2685b752c6229059c012685a58c45204b49a16963d188bc5279342dba963e188a4f2685b75569631149e4d0b6ea59226227bc9a16dd68ac0c43c70049a40dd4b1485cd266ea813c9631149e16d760a58c452243c9a16963d1d8c45279342dbac12a14802f0b703752c62290e9e16dd6a3492c62293c9a30d44b188a44879342dba9646188a4f266eae92c62290e9e5d0b6eab12c6229380226dd4b188a40060042dba96180b800c00973752c5217005a4d1f85a58f46229380216d469258c4526
  | 6, 5 => 0x8ec2dae963114890f2685b452c9131121c012685b74d8521734ba16dd5fa58c45270042e06dd31150a4c0093485ba94310c1a4d0b4b24cf462293c2e06dd58258c452785c0dba963114860e009742dba96488e9a4d0b6eb352c62293801ae9631148900169444e16dd4b188a4e009342dbaac310f18012685a59045a29349a16e36ea58c452700499ba96310c002d2e85b752c62290e5c012685b50c45210349a16dd4b188a40e793461ba963114876f0b6eb5d7e9631149e4d1d85b752c911d3c2e0f036ea58c45270042cc4521007c0ac009342dba96488e1a4d0b6ea952c62293c9a16dd58258c42679342dba963114846f268ec2dba963a949e4d1b6ea58c45218380216dd6ba59223a6
  | 6, 6 => 0x933752c62290d066e009342d60621e015801268eb752c5e1830024d136e988a42060049a16dd180b840d268c3752c62290e9c012689b752c911d349a16f36ea58c45279342dbab03116878e0085988a42002801a4d0b6ead52c62293c9a16dd4d988a43c79342dba96311485af268d375829631139e4cdd5d2c12c62293c9a16dd689b0c45279337574963114860f2685a58f46b31149c010b6eb692c5217342dae96311489c4870046dbad74b188a4c0093475ba5e290818010b72b752c6229349a16dd50a58c45279342dba963114864e009337582ba2a14980126883752c5215b49a430b4b1e8c45279742dba963114854f0b81b75829631149e4d0d6eb052c622938024cdd43188a4206
  | 6, 7 => 0x9342d2c913116890f0b81b752c6229139e4d0b6eac0c43c173cba16dd6aa58c45279342d86c14b188a4e0081bd9ba9631149a4d0b4b188b44e24380216dd4b23cc45269342dbab04b18886e008d375ae9631139a4d0b6ea58c4520a3c2dbad74b188a41879342dba963114822f268c3752c62290d1e4d186ea58c452103c7617036ea58c45279346dba9648988a4e0085b7560621e001a4d0f6ea58c452173c9a16963d188a42370046616dd4b188a4c009344dba96310c1a4d0b6ea58c452133c9a16963d188a42079342dba9638188a4e0085a58c430028018012e4b188a40500b00206dd4b188a40169342dba96311487cf266eb05749631149e16dd6c258c4521d3c99ba963a9ccc4527
  | 6, 8 => 0x85b75ae96311489ef0b6ba58c45429121c010b6d258c45a29349a34dd5f258c45270049a166c311480ac0097375749631149a16d74b188a44822380216dd310c0401f685b75ae963a988a4f26903752c62290b9e4d0b6e9b0c45a293c9a16dd4b1bcc40179342dba964114872f0b6eb692c622911dc010b6d258c45224349a26dd4b188a43c79342da89649988a4e0097469ba9631139a4d1868a58c452243c9a16964a1e8c45279342dbab24b188a4f2685b752c913105de4d0b6eb112c62293c9a16f26ea58c452785c0dba9648988a4e00933753c96310c1a4d0b6ea892c62293c9a16dd60a58c052793475ba962f14878e00903752c6229001800dd6bae92c6229349a16dd4b188a4357
  | 6, 9 => 0x9742dba964898874f2e85b752c622913de4d0b6ea58ea622438024d0b310c0400560049a16dd52188a4d2685b75a296488e9e5d0b6eae52c62293801bad7311484001693475ba9649978a4e009342dba96180b9a4d0b6ea98c4521e38024d0e6e988a42060042dba6c3114800d2685a5904622d149e4d126ea58c452243c99ba9631178a44f793461bac14b188a4f2685b752c62290d9c010b6ba58c4521a349a16dd4b188a42c79342dba96311487af1a85b75b49631149e4cdd4b24d0c62293c99baba59a58c452793375749648988a4f2685b755a9631149e4d216ea50c4521d38024d0b6e9485c2069342dba963114884f2685b758254290c1e16dd6ba5922621d3c9a16c14b1e8c4527
  | 6, 10 => 0x49a36dd4b1485cd268c3752c62240f1e4d184b188b4522438024c96290b80a01600499bac12a14802d2685b75709631149e4d1d85a58f4622938024d0b6ea58ca6269342dbab04b188a0f0b6ea58f47831149e4cdd5d258c45221bc99bac15d188a85279742dba963114868f2685b752c913110dc010b6e98860200030025cdd31148400169342dba9636988a4e0085a58f478311498010b6ba58f462293001bad74b188600169342dba6c311485cf188ab752c6229121c01264b1e8c45200b49a16dd4b188a44379342dbaa94b188a4f2685b512c6229081e4d0b6a258c45204bc9a16dd4b1889e4879344dba9649988a4f2687b752c62290a9c010b6ba58a44817349a16dd4b198c4527
  | 6, 11 => 0x4ba1696290b80ac0085c0dba96290b98012e85bf1ba6229349a42dd4a188a43079342dbaac3114876f266eadd2c622d149c012e8c3752c622934ba3add68a58c45279342dba964514874f2e85bc1ba9631149c0126903752c6218349a1add4b188a40c79342dba963114880f2e85b452c6229121e5d0b6ea58f462293801ba96290b80200693451ba963114890f268d3752c622a139e4d1d6ea58bc52103c9a16dd4e258c45270049a16dd2a14818d268ec2dbac12a149c012e85a58f46229349a16dd56188a43c7004b9ba96310c002d2e85b75586229121e4cdd4b218c452103c9a16dd4b188a41e79342dbabe4b244a4f1a6eb5d2c9431149e16dd6d258c45217380216dd6bb04a8526
  | 6, 12 => 0x9342dba963114824f266eb052c8631149e5cdd60ae92c62293c9a3add58258bc52793475ba962f14860f2685b754c96488e9c010b6ba58c4481e30024d0b4b188aa52600499baba4b1485cd2e85b752c622f949e4cdd663052c62293c99baba4b188a40c79342dbab03117878f0b6eb5d2c6229099c012685a59223a02b49a16dd4b188a44670049a34dd4b1385cd2685b51829631149dbad760ae92c62293c9a16dd4b188a40c79742dbad64b188a4f2685b7582b32a149e5d0b6ea58c45217bc9a16962d150a44879342dbac148950a4e009342dba6229065a4d1d6eafd2c6229380251136ea58c45269342dbab0310f002f2689b752c6229081e4d0b6eb04a852273c2dbad74b188be527
  | 6, 13 => 0x42e06963114890d2685bc9a89631149e16dd6ba58c460293c9a16963d188a85279342dba622a14886f2e85b755c9631149e4b0b81b752c6229380216d759a58c45269342d2c7d3116890f2e85a58c45a29121e4d136eb052c62293c9a16dd60a58ae5270042dbada4b18860d2685b752c6331149e4d0b6ea58fc62293c9a16dd4b1889026700485bad74a188a4d268db752c6229121c010b6bb512c6229349a16dd60950a44379342dba963b988a4f2685b752c6831149e16dd6ba58c4520bbc9a3add60a58bc5279342dba964114874f2e85b752c6229099e4d0b6ea8d2c62293c9a44dd54258c45279342dba963914890e0085b75b46229081a16dd6bab92c6229380216dd4b24474006
  | 6, 14 => 0x49a16963d1485cc00933752c3017005a5d0b6ea58c460293c6a17036ea58c45270046dba963114800d2685b74d8622f149c0096311480a0100342dbada4b188a40179342dd8dd4b188a4f2690b75289131149e4d0b6eb052c8a29380216d754258c452685b5d2c62291205ce008eb75ae962f149a4d0b6ea58c452113c2dae9641188a44879742dbad44b188a4f268c3752c622a149e16dd6baf92c6229380216dd6b9485c2069342dba963a188a4f0b81b752c6229131e4d186ea58c4522238024cdd290b84001685b75ae963114870e006eb5d2c86311498012e85b512c6229349a16dd64a58c45279242dbada4b188a4e009346d2c6229015a4d0b6aa58c452243c9a16dd36188a4017
  | 6, 15 => 0x9742dbaa84b188a4f2685b452c7a31149c010b6eb5d2c6f3130024d1a4b1889c05685b75ae963114886f2685b756c9648949e16dd6bb04c454293c9a16dd4b188a407700499ba963798802c0093461ba96290b9a16dd6ba58d2622938025d1d6ea58bc52685b75b49631178a4f2685b752c6731149c01266ea590c6224349a16dd60950a40c79337574963114890f268d3752c622d139c012e85b74a42e1030024cdd6a258c44e69342dba9a4b188a4f2685b752c6229029e4d0b6ea58c45207bc2daeac4b188a448793481ba963114874f2e85b752c62290e1e4d0b6ea912c622938025cdd4b218c45269742dbab34b188a4e0089b75ae96311498010b6eb5d2c3017300001266a258c44e5
  | 6, 16 => 0x374c4521007c02d2685b755e9631149c012685b74c43010349a16dd4b188a424785b752c823f988a4f2685b752c8d31149e16d74b188a4481cbc9a16dd53259226279742dba963114886f0b81b752c62290b9e4d0b6eb055862293c6216d74b188a448785c0dba963114804f2685b75829641149c011a6ea58c44e0034ba16dd4b1a4c45279342dbad160950a4f136eb5d2c62290e9e16f46eb692c62293c9a16dd53258c4527004997496311480ad268ec2dba9637989c012685b75223a10349a16dd4b188a40870042dba96311480cc009744dba9631149a4d0b5ca58c4522438025d0b6ea58602e693475ba9648978a4f266eae92c622d149e4d0b6ea58c452253c9a16de6ea58c4527
  | 6, 17 => 0x9342d2c822d14890f2685b752c911d005e16dd6ba58c4520638024cdd4b1485c0169342e12dd4b188a4f266ea58f6622d149c010b6ba58c448183002430b81b74c45260049a16974b188a4d0b6eb692c62290e9e4cdd5d258c452173c99ba9631148903379342dba963114832f2685b752c6229041e430b6eb692c62293c9a16d44b188a85279342dbac04b188a4f2685b752c62290a5e4d0b6ea58c45205bcba16fc6ea58c45279342d92963d188a4f2e89b752c62290e9e4d1a6ea58c44e173c9a16dd65a58c45279342dba96311482af2685b752c6531149c010b6b988a44810342dbada68258c45279342e00dd4b188a4e006eae92c6229001a4d0b6ea58c44821bc99ba964a188be527
  | 6, 18 => 0x93439ba96311482ef2685b752c622904dc012e85b75586229349a30dd4b244c448785c0dba9631170a4f0b6ba58c45224005c00dd3114840010034ba16dd4b188a40c700499a8964a188a4c009346dba96310c1a4d0b6b258c4522438024c96310c00a0169442dbaa64b188a4f268c3752c6227121e4d0b6eaf52c62293c9a16dd60950a448785b75ae9b4b188a4e0093485ba94290b98010b773752c622930024d0b6a258a42e69342da2963112078f2685a58f4622d149e16d760acd2c62293c99ba9643188a852785b75b49631164a4f2685b75629631149e4d0b6eab12c91313c2e15036ea58c452793475a2963114890f26903752c62290c1c012631148400500b49a16dd56188903c7
  | 6, 19 => 0x9342dba963114806e008c3752c6229001a5d0b6ea58c452283c9a16dd50188a852785b5d2c622912076f2985b752c622910de3add6ba58c45e293c9a16dd4b188a404785b752c622906c34e009742d2c62180158010b81b752c6218349a16dd60ae8a85270049a34dd3113840d268ec2dbab0310f1e16d74b188bc52243c9a169631148901b793375ac96311489ce0085a58f46229001a5d0b6ea6d2c62293801ba96310c00200600499ba96431485cd0b6ba58c452240f1c012685b04a85202b00216dd6bac0c43c69342dba96311483ae009337560621e0058012e85988a42002b49a350b6eb04a85270042e06dd3114840d266eb512c9431149e16dd6ba58c452283cc216dd53258c4527
  | 6, 20 => 0x12685b752c62290c5e4d2185b752c911d3c9a16d154258c452785b75b4b04b188a4f266eae56e9631149e16dd6d258c452183c9a16dd4b1d4a43a79344e16dd4b24474f0b6eb5d2c622b949e4d0b6ea58c4502438024d136ea58a42e6933759eba4b188a4f2685a58f462290b9e4d0b4b208f4622938024cdd5d188a42069342dba9649a4474e0085a58a42e02801a4d0b6a259246229380216dd60950a4006
  | 7, 0 => 0x49a16dd6aa58c45279342dba963114874018000025d0b4b188a40560000217036ea58c45269342dba96311485c2689342dba9631168a44e8004ba350b6ea58c4527004ba16dd4b188b452700001ba9631148020060049a16dd4b150a42e70049a3b0b4b188a40579342dba9649988a40189342dba96311489c488004ba16dd4b188a44879347616dd4b188b45289342dbac14b188a42e8000024d1b6ea58c4526000024c96311480a0160049a16dd4b188743070046a16dd6ba58c45279342dba96311485c2b89347616dd4b188a44880049a430b6ea58c430700499ba9631168a40179342dbab04b188a42e89342dba9631148602e80042dbac14b188a40079342dba964a188a42e89342dba9631178a43c80049a16dd31148742070049a16dd4b24cc430700499ba963114890017
  | 7, 1 => 0x49a16dd5ca58c45270049a16dd31148401b79342dba9631178a42089342dba9648988a42e80049a16dd4b1d4c45270049a16dd4b188a43a79342dbacf60a58c45280049a16dd60988a42079342dba96311489c2e80049a16dd4b250c4307004ba16dd4b188a42e70049a16dd68a58a42e79342dba9631148400180042dba9648988a40070049a16dd58188a4207000024cdd5d258c45260049a16dd31148602070049a16dd4da58a42e79347616dd4b188a42e80042dba96311489c007000024d1a6ea58c44e60049a16dd4b188a41870042dbad74b188a42e79342dba9631148783a800499ba96311485c0170049a169648988a40579342dbad14b188a85280047616dd4b188a40079342dba9649988bc5289342dba9648988b45280049a1696311489c0570049a16dd4b18860207
  | 7, 2 => 0x49a16f06ea58c45270049a350b6ea58a42e70042dba9631150a4007000025d0b6e988a42060049a16dd4b168a42e70049a16d14b188a44870049a16dd4b1e8c45270000216dd6ba58c43069342dbab04b188bc528000024d0b4b1e8c45269342dba9631178a4308000024cdd4b188600160049a16dd4b148902e70049a3b0b6e988a42070049a16dd31148401779342dbac14b188a40180049a169631150a40570000216dd6b988a42069346a16dd4b188a85280049a16dd4b188a4347000024cdd31148400169342dbab04b188a40189342dba9631148600189348e16dd60a58c45289348616dd4b188a43a89344e16dd4b188a43a89342dba9631150a44889342dba9631148904489342dba9649988a43a80049a16dd60a58c43070049a16dd4b244c43a70049a16dd4b188a44f7
  | 7, 3 => 0x49a16dd4b188a42670042dbad14b188a4007004ba16dd4b188a40179347616dd4b188a43c800499bac15d258c45279342dba964a188a43a89348616dd58258c45280042dbad74b188bc5279348616dd4b188a43080049a16dd4b188a41b70042dbad74b188a43c70049a16dd4b188be52700499ba9631148780170049a16dd60a58c45279342dba9649988a43080000216dd4b1485c0060042dbad74b188a40170049a16dd4b1889c3070049a16dd6b258c45270049a16dd4b188a42f7000025d0b6ea58c43060049a16dd48988a42070049a34dd4b250c4527000024d0b4b1485c056004a216dd4b188a43a7000024d0b6eb04a85269342dbac14b188bc528000024d186ea58c45269342dba9631148742080049a3add68a58c45270049a3b0b6ea58c43070049a16dd311489c207
  | 7, 4 => 0x49a16dd4b188a43870049a16dd4b1485c287000024cdd4b218c45260042dba9631148900070049a16dd59a58c45270049a16dd4b188a83070049a16dd4b188c05270042dbad74b188a43a70049a350b4b188a405700499ba9631148740170048616dd6ba58c45279347616dd4b24cc45289346a16dd4b188b45280049a16dd6a258c4527000024d216ea50c4526000024d0b6a258c45260049a16dd4b188a417700499ba9649988a40179342dba9631148602089342dba9648988bc5280049a16dd57258c45279342dba963e988b45280049a16dd4b188903c70049a169631168a4487004ba16dd4b188bc5279342dbad14b188a42e8000024cdd4b188a40160049a16dd4b1a4c43079342dba96311489c3c89342dbac14b188a43a89342dba9648988a40189348616dd60a58c4528
  | 7, 5 => 0x49a16dd60988a85279342dbaac4b188a44889347616dd4b188a42080049a16dd4b1a4c45279346a16dd4b188a42e80049a210b6ea58a42e79342dbac158258c45289342dbac14b188a43080049a16dd68988a42079342dba9631150a40180042dbad74b188a42079348616dd4b244c4528000024d136ea58c4526000024d0b6ea58602e69342dba96311489c3a80049a16dd4b1485c2a700499ba963114840017000021696311480a0060049a16dd54258c4527004ba16dd4b188a43a79342dba9631148902e89342dba9641188a44880046a16dd4b188a4007004ba430b6ea58c45270042dba9631168a40079342dba964a188a43089342dba9649a44c4528000024d1d6ea58bc5260049a16dd5f258c4527000024d0b6e9485c2069347616dd4b188a43a89342dba9649988a44e8
  | 7, 6 => 0x49a16dd31168a42070049a16dd4b188a40c7004ba16dd58258c45279347616dd60a58c4528004ba16dd4b188a43079342dbad14b188a43c80049a16dd31148902070042dbad760a58c45270049a16dd31148401c79347616dd58258c452800499bac14b188a40179347616dd4b188a43080000216dd31148401f60049a16dd4b178a42e79342dba9631148903989346216dd4b188a44880042dbad758258c45270042dbad74b188a43070049a16dd4b148782e700499bab04b188a401700499ba9631148600170042dbad74b250c45279342dba9648988a42080042dba96311485c0070049a16fc6ea58c45270049a26dd4b188a43a70049a16dd4b1485c0179342dba96311489c2080049a16dd68a58c4307000024d0b6ea58de6260049a16dd4b188a44370049a1696311485c057
  | 7, 7 => 0x42dbad74b188a44e70049a3add4b188bc5279342dba9631148903c89342dba9631168a40180049a16dd311485c2070000216dd4b18860006000025cdd4b188a40160049a16dd5b258c45279342dba96311485c288000024d0b6eac0c43c60047616dd6ba58c45279342dba9631148900180049a16dd4b148742e70049a16dd4b14ca42e70049a16dd4b188a45070049a430b6ea58a42e70000216dd3114840006000024d0b4b188600560049a16dd50258c43079342dbac159a58c45289342dbac14b244c452800001bad74b188a40160049a16dd4b188b43070049a16dd4da58c45270049a16dd4b24ca42e79342dbac14b188a44e8004ba16dd60a58c4527000024d0b31148400560049a16dd4b18890307000024d0b6ea58a42e69342dba964a244c45280049a350b6e988a4207
  | 7, 8 => 0x24d0b6e9b0c45260049a16dd50258c45270042dba9631178a40079342dba96311485c0180049a16dd4b244c44870049a16dd4b228c45270042dba9631148780070049a230b6ea58c43079342dbad14b188a42080049a16dd4b1889c487004ba16dd4b244c45279342dba9631150a4308004ba16dd4b188a44e70042dba9631148020070049a169631178a40579347616dd4b244c45280049a169631148780570049a16dd4b1485c2070049a16dd4b188602e70049a16dd4b188ae5279342dba9631148903b89342dba96311485c2a89342dbac14b188a44389342dba9631168a43c8004ba3b0b6ea58c45270042dbad74b244c45279347216dd4b188b4528000024d206ea58c452600499ba9648988a40179342dba9631178a44889342dbad14b188a43a80049a1696311480a017
  | 7, 9 => 0x48616dd4b188a40079342dbaa64b188a43a89347616dd4b188a85280049a16dd4b1485c2679342dbad160a58c45289342dba9631148903489342dba9631148902080049a16dd4b188a42e70049a16dd4b208c45270042dba9649988a40070042dbad74b188a85270049a169631148740579342dbad158258c45289342dbab94b188b452800499ba9631150a4017000024d0b6e988602069342dbad14b188a43080049a430b4b188a40570049a16dd60a58a42e70000216dd6d258c45260049a42dd4b188a44e79342dbac14b188a40c89348616dd4b188b45280049a16dd4b1485c2b70049a16dd53258c45279342dba9631148903a80049a16dd58258a42e79346a16dd4b24cc45280049a16dd4b148602e79342dba9631148782e89348616dd4b188a44880049a16dd4b250a42e7
  | 7, 10 => 0x49a16dd3114840187000024d0b6ea59223a69342dba96311485c2080049a16964a188a40579342dbac14b188a44889342dbab04b188b45289342dba9631168a43080049a16dd4b188bc3070049a16dd4b244a42e79342dba964a188b45280049a16dd4b188a43970049a16dd4b188783070049a16dd4b1489c2e7000025d0b6ea58a42e60042dba9631148400079342dba964a188a44880049a16dd31178a42070049a16dd4b188600170049a30dd4b188a44870049a3b0b6ea58a42e79342dba9648988a85289348616dd4b188a42e80049a169631148400579342dba9631150a44e80000216dd6ba58a42e60049a16dd31148400170049a16dd56258c45279346a16dd4b188a4208000024cdd4b1485c0169342dba9631168a42089342dba9649988a42e80042dba963114874007
  | 7, 11 => 0x9342dbac15d258c45280049a430b6e988a42070000216d74b188a44860042dbab04b188a40070042dba963114860007000024d0b6ea58c43060049a16dd4b168a85270042dba964a188a40070049a16dd4b188a42a70049a16c14b188a40579342dba9631148780189342dbad14b244c45289346a16dd60a58c45280049a16dd5fa58c45279342dbac14b188b45280049a16b04b188a40570049a16963114860057000024d0b6e988a4206004ba16dd68a58c4527
  | 8, 0 => 0x24d0b6ea58c43060049a16dd3114840d2685b752c62290b9c010b6ea58c4520030024d0b4b188a40569346a16dd4b188a4f2685b752c622d149e4d0b6ea58c452243c9a16dd68a58c45270049a16dd4b1485cd2685b752c622a149e4d0b6ea592262293c9a16dd4b188a44e7004ba16dd4b188a4d268ec2dba9631149c010b6eb5d2c622930024cdd4b188a40169342dbac14b188a4f2685b75609631149e4d0b6ea58c452183c9a16dd4b250c45279342dba963114840f2685b752c62290e9e4d2185b752c62293c9a16dd4b24cc45270049a16dd4b188a4d2685b752c622f149e4d0b6ea58c4521e3c9a16dd4b188a4017
  | 9, 0 => 0x24d0b6ea58c4526
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x1ad38cd6
  | 3, 0 => 0xd84e87b4d5dea297ceb44f7bba5c58beb8ab576aab3e1ee6a8c4f88ca8c0c2f09547178e7baed1457ba8d56775c747115eb0b57a1ee5e1ce172d55fb0ca8a7690618c4c105d2fb45
  | 4, 0 => 0xa010f9949568d19c93bfe3428b30cae487571c3d841b55c183787a417ea5963b7e5ba52c7ccb39847c0b341d7a51be96792fcd7d79039bd5778541ee753f13c2746da90873821181723d8a1170d2facc6f58ada5646e4486639aeb74613b246c5dfc69f95c3b04145bc3e1cb5a9550e65a9508a257ed600a57494c0252196b9350cb030b4f4f76b14bbcc1bf4ac8bdf949dc9953448830854354541e4176d93040ae031a3fb1b2af3d57b0c63c66b4983b262a003a225e8f386da337380e5a2737269ef62cad0d782b0886b020ce6bdb1dbab04f1b801b211b1569931a98fa041a7d5e3113591fb80d15625a074104df06d8d1e20685fe6a065fee15041c6474
  | 4, 1 => 0xf03367b4edc51152e85ae314e7de3fbde69a96d8e60406e5e21c52eeda4c6f32da30da4fd6e28797d3ead657cc9e56b3c8a94d6ec781d6a4c3d939a2c2dd6f5fbc41d7b6bb35f7ccba6e6583b9e9ebc8b99df725b982cdfcb83e468cb7799e00b44a36edac401afca8e7ffaaa357311da24e6ecb
  | 5, 0 => 0x34aa9e213372b6c0332a266f331681cf2f95f1dd2f90e5722eae13122e9ecd772e0c18a42df4d04f2cecf2a32c90a4842c80adb72babe5612b27b2dc298207e9293a789628e964c728c853082859e7f02857e5c724e23eef248a6d27247a721f21ec50e72192cbba20ee2b3920df061820b2d4702077fa951fba86d41e27e9f81cf9f5b91c0377891b6f7cc719ecc2ac18e4b82718ce894c17d651b8176c662d15d6d80c159e509414faa2c9149867bd1445b6a4135a1f1d12438012121597ad112931950e4df9fe0c137b2209f5d44706bda79404fd0acc0498fd3a03d1b3df03b8835c03830795036fdf180339660102851e4a0269cfef01129dc30080fffd
  | 5, 1 => 0x6af2476e6a8b29a2688ff5c068384ad467b92830677b5dcf674fce5d674ca6ac6678b71066081f3c652aa8d36480bd8e63f110516368bc9f62deb55b62a34f08624351f2614d2fc060bce6b55fed7f275f9ee8155eb531405dd850005d18a2995bf9ad375bea7fdb5ba8c5ac5a2dec5f58982e0f58736f9957f28ff655d6608d55d1b9d55414c0ab523a274751a5b6f95113fa0d4fc0e9064ec67b5c4e4164584df7f1454bfb18f34abf554349b8a86f4926de344774572c45f3749444d10d33436ba0eb4360d96c429b629d4157d6d53eb3de4c3e4c7d6b3e3eed323d0723803be2c4853b5b7f473ab18f4e393343f438b1430838735938366f03d2354379c4
  | 5, 2 => 0xa16b5dea9fad47869eaaa4af9d2f680d9b66a98d9aa7c62a9a48e65a98d33171982a9fef976477fc96d5e74896cd394a9635ca54957d66749551a1639529e7a194fd0b8194533b73900a1baf90036bd48f3954d48e5361428e111dae8c6a44b88ac1128d89f0b86889a5065386d221ce85dd68a485c07c408510642284f331fd844d59d882e0525f82bc181182918f52826ffc6981fba7cd80c947478083a6b27f64554b7c7c9e0a7c7c80d17bf1a1397b9a0ef27a5895f779b2598877a9ecfb7615f87f74c767ce74aecf8d747a38a872932457721be87171d7244c70cfc97c6f835a886f4cef366eea21426ec90f836ea3dfb46cd20f166c821b646b906626
  | 5, 3 => 0xdcfabc05dc38ebdedc3686cfdb0ca61ddad26119da0b752bda0aae77d91d9d85d6f4ec5dd672ddc3d59f3f15d56ec04cd2d7a542d2b7bf4bd1dc6e11d1bd29b1d163f503d14480b8cfd61b91ceb9a37bceb4437ccc851b14cab020f6caa0668bc6c6d2d8c6566148c5cd4daec519ec54c44c8524c2c9ab76c24d0e51c1a6b67fc04d2656c0378f85bfa5d162be718359bdf8618cbbdd4945bb8f1ac8ba739e89b893e0d2b8455cf1b74dbd90b6eb1ec8b588048eb54dabb1b524c01ab496463cb34b4212b3267a72b2a7646fb0ca794ab030fdecaf5547fdae1e5ee6ac0c4a57a935d6e2a86c3ca7a7a7c85fa7798a18a6c0d187a63502a8a5eae202a28a8e6b
  | 5, 4 => 0xfe2544f8fcbddb69fca7fbf0fc39a44ffae4f4f9faa44dc7f91f41fdf86f4a0ff4767178f381439af36885a8f2f10611f2729cbdf0a310a7edd7cf1ded71fa45ed71b70ded2a6161ecc18e02ecb4e2aaecab4b5eea1e48d6e975fedde94dc997e949f7f0e7f0af67e5ee140fe45b0bd1e2573a48e1da0404e14ee6cce091dc48ded5d791
  | 6, 0 => 0x19cb210c19157b2618550252181c9c6f180a8d0d17e879391742db2017024bf616665a55162bcbc915e04b6115602c7a152204ff13abaaae12d50707126b31f3119e9f121186169b117a180d116f8c1d113b53571128751a111026870fbd8ce60fa472bd0f2a966a0f24fcd20ef282ad0e8ebca10e5900ac0e20fe3f0df379de0db757d70cbfdc080cb121520c2040570b6e3d930b4ad4bf0afadf380aa530360a5287a30908f3990891f7440877295e07cb7dfd079bc10306da157b06a118cd064d2852061ffe69055af748048d2cc1043b4b6d040e1da2026516a9020eb1140175341e01740b27011b0fd100c7e88100a19297007d7aa0005e8f2500324c56
  | 6, 1 => 0x2d84f9b02ce66d882ca5790d2b8a668a2b7041802b5b83632b4b3f0b2b1b7dc92a9004e82a7e4b022974ec7e28a6b16827ebcd1e27ba632c27b0c39f275b992926f8c83726f10ae426a95713266decda25cddfcb25a5be2c257ff3402532f3b4250bf411248bd18c2468cb87243e297d23f772dc23c2adc723c0adbc239b7ffd23965b952356d48d22b27dd422b2131122a977672207ce9221f68dbf21f39a32217ce86f2129073020b35d0020554adc1fbffe221fa1c28c1f5925961f2a2d1a1eef333f1ed9d58a1e4121501e0a579e1d8a770a1d289b2a1d1635ea1cb3f9f21bbdebbc1b8218411b7f7a681af910d61a96194e1a6cc9e11a3709311a0877de
  | 6, 2 => 0x483fb81448129f7c47ac7c42476c4e3946abc82e4693b65c454eff0044594bb243cdf67542d14174427c3d9641ff43f540caa1da3fc5babf3f46981b3f1979543eda51e23e82b24b3e7c71e53e6fd2953db35a4e3cd6d7973cc5fcd73c0127c13b917d663b82e3973a44acab39f5d190397db96c385f595938478fe0383bcad237e11b0237a406ab3764b64037412a17368588b8360dd7f035cd20ce35b61bbd34f61bc034cda42634197d533406c0a233e8ae0533ca83d233ae018a33992bd23386e5173375150f3365885b332ddd82322b4d9c31791b5a31543eee30d9dad9301d39bc2ff40f902f1162702e8c71722e66a6862e5824692de1beaa2d8ca13f
  | 6, 3 => 0x665db982665607576634bc9365a55b4a653b8ef364ba8c4c6317846162c8c28561bc5307615114dc61350ae8611e7f3360effe376083031e605471cb5f1637a15e15d5e35df80f0d5d21a01a5bdc5f8d5ac959725ab35ded5a68d83e5a4087d75999318458e7fd6558d97b4858d5c38258237c9b5699bbe3568f54675623aa7355cc353855115bc754cd9de3533dc24b5317f75f530bd5f5525e94c35254832d51e445d8517261c3516c30bb512d56845122cd8c5101172850b6ffad50b5a32c502baa704febec7d4f86a4114f7f87ca4f059f074d5802414c6f05334c1102054bf831744b8c194f4b70295f4a8a979c4a554ff54a3c07e8495a1fff491a1c60
  | 6, 4 => 0x7e75f91f7deae0997dc1ce837d994e3e7d7851ed7c404cac7c10f97a7bdc08c57ba4b54b7b8beeec7b29e3547b1557a47b1486677aeb4fc67adf65f27a35a6ff79b182487974031c78c027df789eb81277cb749f7785542c7766cf6a769e08ba75f9f073755d8c407513bac57416534a7406015c73ea92fd73e0827d739d9854735569f7731384827313475272933449722dd321717f303971739b4c709f1d276f79deff6f2b9cc26f00bd326eec67316ea593276e265d8e6dc33a3f6d68b6786cc924ef6be68b7e6bb545796b538dc26b0c9ac16a9e0b726a095bf869e9e7ad699c3c7868bad44c6886220c67a602416782f66e66eeef3c66e9b99766b8c549
  | 6, 5 => 0x958b18529587608c957ae2cc954b55a594ef8a3f94d904199496f69e9468d1e0943fb3c993186d619315dbb79305c05592501006924f7e8b924aaa59922612dc912cb93b90af134f90963e22901f24348fdceff58f32d4298e830caa8e7d5a088de71b098d4a07e18c5858418c552ec28c3d96018ba4aa248b2b5bbc8aa8a2248a00f9f78a006c208a005f7f893f5f9688f2600a888bb03d8877c80d88283e788800c6f887c57f5d878a23658730d0fa871d3c3086ff43cd8680018486717f6786171e0283fde1ae83ed96088351a467835133ed82ac6d77823753ee822f59b581f1f37081baadc681b9e712819d597b818a7555803b24667eb0e0ff7e94219f
  | 6, 6 => 0xb3c3f6bab3c2b3bdb39ab7a0b34b947bb2c66eccb232a77ab1fe649fb1f2f3e0b194ffd9b09a9891afd90ea9af95d268af159ab1ae308493ae16de20ad281a47ac0964ccac052dd4ab67bbf7ab490bf2aabbe656aa6c85b0aa4573dfa9f34e9fa9c8efe3a975a165a8abf1dfa89e14c1a89a431aa79fff0fa79d30d8a69f2fe7a5ce6c23a5b568bea5a6850aa4109269a3853d2ca35dfd80a23d90e1a1f6d03ea1e51487a0f3cc9fa08b0908a0455c399fadd4929ee02ac39db87ca19da1166a9c4c6fcc9b17be439b110e689aea92899a6494f49a5cf1479a50af4999be68b799b8d9009863d15b98281c0a9791b44897175570967bfe2c9672a3df965e55fd
  | 6, 7 => 0xc8c17263c7f217e2c769bbb9c6cdc6abc6a6ac3ac652cae1c64d59cfc604c791c5b3799fc4fcdaecc4f804ecc4d8c2f5c4a473bbc473535bc44d55f6c40444c6c3e94864c3a0b0bcc3231c71c308ce86c2eb1635c2e1d7c3c2787991c22b2f71c195e020c1647a51c0b68dcec09add14c0500831c0290c5dc0034171bf4130d7bee8f0f8be4cff57be302e42bd8610a7bd69041cbcca4becbca769bbbc0df499bb67d0e0bb199ba8bae5601cba645e12ba5598aaba434c53ba1c0538ba129538b9c4d048b95f7e6fb8d216d0b88da5cfb7df983cb7c6033ab7bf9539b6d763b5b6cf03afb6056672b5fd3299b5f485e1b482cffbb48250d6b447d5c6b433ccca
  | 6, 8 => 0xe0bd796ddfbe764adf61e50edf4b5b42df4a12aadefd2bf5de3fd79fddeacb4fddd48559dd959f1add89cc32dc4a40e3dba20d3cdb7deabadb284ab5dac5ba6ada7e69c6d9dc6dc2d8f499b6d8b91eadd8532c02d8402b7dd7f12777d7cef697d773bc22d6dfddc1d6ca3bfdd62035fed5805986d54d1eacd4ee9bbed48b6025d45e897dd3c1fa5ad3a549ead3792f3dd356f643d297148dd19c7f4cd1810cadd13c22dcd12c1837d0edb239d0e9b131d06fb0c1d06e9c36cfb479f1cf8d7b8ecead23fecdaab4dbcd500516ccb12295cc666b66cbf3edbecb5080c0cb4156e1cb3a847acabe82ffcab373f6ca98b813c953832fc9395577c90129a8c8dc4b26
  | 6, 9 => 0xf8e8b267f864e511f78096cdf76a9751f7676061f5fb601bf5e803fef591a6cbf53f5f83f51a0ef2f516572cf4c506e1f465cacaf41edbfdf3ceb0a9f2b6aac5f260327bf250fb1df1c15eecf1b5097cf100c162f0f5302af02553f3ef94a9f8ee30d682edde67deeda47350eda2ad2feda0bb8aed5c63ceeceb202bec427ad6ec3fd329ebfc22ffebd3268febd0f8e1eb520643eb383187ea3f6ddae9f75bb0e994c61fe98ff097e9070f70e8ce5636e8911d05e88ac3c0e8085e99e7a830f1e72be84ae704bfbce69e1635e66316e7e64212bbe63d31e8e61a48b1e56364e5e4f57bc4e4f310d1e4d48361e43833c8e30b4c5ce1cd7b00e158ba94e13c9c11
  | 6, 10 => 0xfeedfb65fed8cc66fe68dfecfe588f37fdfea8a5fdcd39fafcdf7d4dfb978255fb8a87c7fb330faffb24674dfb1aecfdfa8da8a3fa4aa531f9fe6f85f99d33caf95906c5f954ef94f90c0739
  | 7, 0 => 0x2d0430532c936f952c725ed52bb68be32b028c7a2a9945e029e7781e28cafaa6287056c227f68bb6273bcba925061f3623dbdfb32379de5d22e83e7022726712225ce9332227433a2130870c2033a93c1cd9c2571ca72cae1ca655071c5042801af012ed1a932b171968c2b918f3d9861780d5fe17661528174cf5f616e385cb16989223169343dd16186add1614b31715803d5e141fe0071395c41912eb54ee12b36567105f9bcf100d26400eea56dc0ecfd2f40d9b47db0ce010510c5657530a8e4c8209ccb221099ae9f509004d77086317ae0790033e072d9590069f9c3206739b1d05e845e00419a9cd040c4cc1035f172102254e5301f1fcf4014f8f1f
  | 7, 1 => 0x5a68d83e586e295b581e648657d01e8c5699bbe35676901f56708a16561f6d0655e534d9550767225345ec8751e70378518faa6d513ef23350a99c3d4f6502714d88ede44c5a95b74b57cbcd4b43e6224b260a9e482b2f36472d579f467e4f2b4679405046314f9f45cf6f52458a2d7745638a34455c08b9451ac60144e4fa15440ba43a43fba86743c7a5f443b06efc4351393c4342b564433de132409093fc3fecb31c3f7643833f615ddf3eda51e23e012c293da52a5f3d5a29cd3d38f0303ae0f2ae391af85a385e4bea381073093764b640375633fa36cadebd3698091e35ad99f9326c4fe83263cfac30c3e6763072015d304096482f692ff82ede1772
  | 7, 2 => 0x81d6074a817b7a9b80e366408080b2677fa060127f8c66e57f838ace7ef835917d1f7a347ce6ec577c59343b7bb37adc7bb1b9d87b8beeec7ada9a207abb34437aa2f22179e6595079b4a93c79a60f0779a5e3d47962e0627763b28c7738baa276b9436176ae2aff7677e24075cbf9ce745ac44b7416534a739aca6a7331ad1f7257b12a71d07120718e13ed7169364e71433f0a6fee926f6f23651b6f1098656e7cff466d5a564b6ca344006bf1dd696b4fe9576ab807216792124766f0697265ce215a65b1694a659b2514652fa3e26325de53629d5b7f618ddc0b618dcf6a60b4e3a860aad6e15fd8adcd5f82567c5f0fee425ec09ab15c9924c05c53464c
  | 7, 3 => 0xb1d04427b170b179b0457b54afd889c4afbb0af5aef3f911aee576f4ae6ff92bad7528cbab1d5773aa907471aa887cb1aa0bf355a8d942eca873cda6a79e9ef0a77e5d6fa60d45cba5d5264fa56a93dba4c67b94a4500052a2e02fdca2b495c5a2630654a1804673a04bbb5a9e97aa299d9022c99c8a4ad79c7c71029c1503659b6a943a9aea92899a68ff249a4076bd99dda9e7974a6e61961a872795b644b894fa8d84945dba879400029e93d2654a919d7912911ac7f690ecca769039fc5b8fd388828f4833458e4147778e1d46688d91f12b8d6c3a268b696b178b09ba1c89ac558689336256888448d4882335f6849515d682f26934822f59b5822306d6
  | 7, 4 => 0xdb06a915da32cb13d9ee72e4d9db85b3d9bac692d987545bd958c308d82f0282d7ebff10d5cb1079d56440dfd48d4a34d3d80a5cd3cb1eb8d3adfec5d3a549ead34cb51fd21ff5cfd0b19fa8d013f69ccf345829cf11e75acef2dfe0ccbe6003ccb12295cc102732cacee372ca61b66fca438e35c9e5ff22c9a2d2cdc8679516c839cecdc6d3823ac482d21bc429007fc35e68ccc262c2f6c1a9519cc0f74c09c05db615c01833abbfabefeabea631b8bc65bac9bbec52f9bb9c1ed5b9a0ab4db8c29e56b7548f2bb730a697b7133542b6b7ab8bb65febeeb656ae86b5958867b525eb13b5167948b4ab1163b41437a2b360372eb31efbd3b3151a3fb3059fb3
  | 7, 5 => 0xffd2a975ffb7f9eeff3e338afe36ed97fdab985afc194177fc0f2514fbcf9f3bfb4886cefb32f687fac897fff91afb22f8b04fc3f85f8512f805e098f5503a51f4c4e514f4a3a5d5f4a03ae8f4333521f3c4784df2f946d6f2e8ebf5f2b5d385f2232462f197cf25f0a9be96f011d438efbbd606ef75e924edd03e17eccb9f17eb9713feeabc9950ea6bc8f3e93422f4e8133f74e7010ec9e58bcf61e47477bbe343569be1d5e60ae12e429ae1019d5ce09da3d2e0049949df533f46df4b5b42dea8d01bde07bdffdd73fd7a
  | 8, 0 => 0xfc194177f4a3a5d5d82f0282cff254fcc70ba1b6c488faf2c3de8bc7be8e7eb4a59371c19c8a4ad790ecee5a709f26c36d58f1a26c246689661921ec618eefe75fd8adcd513ef2334b5c35fd4ad0e0c048f4e7a137e1e1b62a9945e0282bf17b22f058df1d179d6211a81a810ece9a0209119b5f
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x79039bd5433e7f40
  | 4, 0 => 0xc5852439c475b83dc112ec17c07b6b68c04d2656bf4130d7ba25d532b363e0c5ae923d83a2cb60d19eb7d2de9110457a8c88f9638b7aedd48ad1e8ec89061e3c872de1ea866d064785dd68a4831b8cd6816e9eb380c656a77b7a1ff57805d23b74894c036db89e4f658491b7647909845ccc57f05ba8c5ac5b6b147c579adbe554bc552353e9826253a78eac4ec161ef4d32d8834bfb18f34bd46f3b4925648543603ef138b143083751114235fd4183307bcf792babe561295af79a2922cd9a2687f44e223c896721b8e95320b2d4701691beee162fc01e1495b0b3102e88dc0d707ff20c035b8b0bdf18200a7d986909c992d705f9d93204fd0acc03e5415e
  | 4, 1 => 0xff63db27ff4c9875f71ae33ff0579404eefa764ae5f6ec24e4ca497ee3168cdcdba7b23ad9b3e037d6da0860d66086abd58be08dd12b494acff503fdceab42b8cbfdbea4ca2dcc61c9f22eccc7bb3b1ec614e203
  | 5, 0 => 0x181f3f7917be96ed17bc241b173b3807168ced5d1614b317156ed5b41568bfaa1532cb2e1355d08e12f81d5812c5cd0b129fb73212321d3110d85b8010c87d2c10c29796109c92280fc611a50fbdb3f10fb7c8720f8d329e0f6d3cdf0f45ccf00e87e72a0e63ec170e11ad190deaf3f00de6a7e30dd4b3960dc9c3c30cb121520c2665440a8e4c8209b773e908c4a87b08a3378b0899083e08336cfc0780210b07780622073fb7e0072361c806b9006a0667a58506315d2806301faf05eaf9e9054f71c80517abec04afea5204511720041e6948040e1da203ea3caf038b6237032100c902b08a1b01d1c020011b0fd10116a5a100bd4e7b0095f35900304a63
  | 5, 1 => 0x31143a2230a88842304f99422fd07dc02f7383102f6c89b62f1656362f0106ed2eeb0d082d8ca13f2d6bb14e2c6106ff2adc37e82ac636ab2a795d4f2a35d800290e2de128754dc727550be8260addc725418d1224f4e0a924d4dce124d28ef32471d95623f772dc234150b02303692e22d63aac2272671222540d8f212263ff211aa8c120cac46920b28f2c202715c5200d71261ff4e9e61fa514d91f3f928d1f347a891eb9cfd11eb284bd1ded72eb1d77ac331d2747ad1d179d621d08a9fb1cdac4c71cd9c2571c80ff091c3708621c1f5db11c1e088e1ba503521b5a32c71af910d61a8e6b811a557f7319e8ac4819dfb669194b2d4e18dd141218ab8d15
  | 5, 2 => 0x4a46284d490dabe949018ca6487b4d1d486a18234838bb5b481cd4a747ab459546abc82e46314f9f458a2d774556470343fb08eb43c0847e433d30674255bbd74244e069418376fb40f524aa3f7643833f46981b3f3fad7e3f2e65543e5c1b493e5261823e2705903de816753dbcc6b13d8d90be3d8461663d1ededb3ca8f5a33c83497a3c6f2b6b3bde2f0f3bda44923b4384893ae13ab63ad35f913acc2e2d398ea3f939759d70394fe55138e70eae38a18f46384c167838363d903835bdef3822dbbd37f9e94e37e191e0377561ed3670f208363d0beb35958df33566285934e66e2334a5b3583422774e336bb6303340a189320318de3186921131769899
  | 5, 3 => 0x63f65b5563752f266351ec0b6240d328616a27e760b81229608f27fc5fab78dc5f70635b5f61a7b65f36690d5f20e7595e19b0ad5e081e085d63bb695d0599475c7c792d5c3294a35be10ef95afed9665abefa805a9a70f35a8b7e675a79e2f559f07dfc59dada9b59aa1db3599b15a95884942d57f4341457df51c157a2273356f75cd156e2a98056c35411569d4ea3564481b75632bd2955ff315455cc310555c5c9915595883a55222fcd5467189253b4aa15539e124b52ea8d87527022a551c04cef51467b6d50790ae74fc2b6a24f6b1ae34f059f074e9b20754d2e0b8b4c89562b4c1f780e4be9841b4bb55dbc4b8c194f4b3052ef4b2318e64b1607df
  | 5, 4 => 0x798b1992798ac38d78dbb135781f514478037c6d7790251a77882d5376bb623676811ebc75cbf9ce7544484074bd3ae473601350732917dd72b42bef728bed2472765234721b18f7718e13ed717f30397156d405710356e670799f6a7002be336ffbe31d6fb554d26fb315a16e5f86f46e3e8f336cfcd2da6caaf04b6c63b4376c4b33226c3a595f6b648b676b53b1166aebcee56ab563386a05d9fd698e2eca698613e8693bf28368fd9cea6854f78867e8d3986792124766f0697266e9b99766d1845f66c1b9f5666de044665831dc65eda8db65e50b17657dcf62652fe7956518ff5c65108e33648c566b64716362646c3c6b6443811f643f9455641ae948
  | 5, 5 => 0x8ed283e68e830caa8d5d335c8d43ed9b8d2ebbb38d2c832b8d21ce828d1da62d8d1a866e8d1a79768cc737ec8cb2415d8cb00de08c3116f98c1f1c308c18d4fb8c15a9008bc159578b6045ba8a5e46cb89e028b889cb8b8989b9303787d159918768e251870de48e86d26f0585e222c385b85eb684a2571a843d0d44841b8aae840d9c2d83fde1ae83edc65f83720cb782f26934826a3101825a7b5e82483c05822ebe72817ad992816318d280458b72803e67af801c30977fac608e7fa717fb7f6e5a037e35caa47db362477da6753d7d7851ed7d061a4a7ce44ae57c7bf5997c717fd57c3cf8637bef7ee97bb1b9d87b414a4d7b3628077b03817b7a2b3de0
  | 5, 6 => 0xaa6064f5a9d5a8e7a925c3c1a91e2b44a81eddada740f827a70c230da55f3872a5514adea5510f55a4e222b5a4cb6c15a45aee38a41a6d28a3894f31a32ee303a323f0c8a2e7f55fa29e05bba2178b73a2164550a20a3afaa06b05559fe8310c9fc466089f2e473c9ee7018d9ed390e09eca53749d00c7749c619e609ba8706e9b4312199b0dd20e9af7fd649af71fd19aebdc3a9abbd43c9a98e2769a74b3d89a518f5a9a3598b29a315be49a2404cb997276499747b7ff96fcd38b965e5e17964f8de4963e6d789620ab95957bd516957ae2cc9496f69e93d71b7c9323ba5a915a0e0090e3a3c890be4b8a90299e039022b983900df5cc8f92c98e8f62f987
  | 5, 7 => 0xc0a297bac09add14c06485dac044a9f5c0290c5dc00caf5bbf34482abf2959b5be7675b7be0dbe5abda91e6cbd1a6208bd19b465bd09491ebd01e3edbb724b30bac6a428b9fd5605b9d39594b936b542b925b4f8b82741d5b786e790b740bc4eb66b2e69b669c787b6056672b5fd3299b5f008e8b5bf578eb5bea9cab5b07dedb57b6b31b56b1075b4c49af5b43d5246b41437a2b3c3f6bab3c2b6fcb2deeca2b28aa4c7b1cdfee8b1b08554b166e521b0782123af7485feaf304f0dae880a7dae84017cae5747ecae4eb62aae35f85eae289bc0ad73d543ad25e33cacf170eeac869400abfce6fcab9c9b60ab64f949ab43e09fab29e0ecab1d5773aaf53b2b
  | 5, 8 => 0xd59882abd5839d33d55bae79d49507edd48b56ddd4392989d3da4c0cd38fe788d3474468d2d4a5f8d2159ad8d20c6502d1ff325bd0cb1687d0b53f97d08d3b7cd06b817bd013f69ccff43212cfd97825cfa49480cf9ed349cf70c732cf4b30d6cee1cc84ce6ae30cce3082bccddbeff2cdb8b0b8cd94987dcd553837cceab798cccb3544cb8883cdcb54b50fcabe82ffca18995ac9ee82dac9c82c3cc884eeb2c85eafb0c839cecdc7e5eb68c7963d6ac769bbb9c7381bc4c72cef09c6736a19c64a45e4c5f43bfcc5b8a373c4b5ba34c4a916a5c44d55f6c3de2094c37d3cbbc248329fc238b37cc235e104c1efa472c1b0e4e5c1472effc136e482c0a66960
  | 5, 9 => 0xedf372dfedeb910ced0a0d86ec83f2b9ebd3268feb8c5d47eb5ff4edeb195bc6eaa045f0ea238d2de9cb61d3e99f5cfbe970122be8596ce8e8521fafe8174994e800a1b6e7c99acce76e0195e75ee974e6fe61a7e6d12d1ee6bcef8ce5d83f78e54816b8e53e7ce3e48906bee4351b85e432bd18e3d83e0be375fa24e35dfc3de2e92783e28400b4e26c3186e254408be1d25576e13b276de11dad9ee0c6b081e0494fa9e0070ea8de6fc2aeddeacb4fdd6db61fdd543dd8dcb71da4dc7016c0dbf436acdba6c5a0db955b63da8ce7ecda878463da74bf44da2b2940d96884a0d8c5f95ed84abe66d7775c82d768dfbfd747ff96d5eb0e75d5aa06e4d59ff35f
  | 5, 10 => 0xffb2e3f9ff8f3851ff4e7f30ff3f9274ff3e338aff00587ffee8ec6cfe90b7d8fe53172bfded03b2fd964f0efd80c62efc4423eefbe279c3fb3b97d8fa91f06afa89617ffa82354afa5f4153fa2b4becf9d9001bf97f8a2df96a72dff93da69cf92da8d9f88686b1f81fa8bff7f81216f6feaf4cf5d1abc5f5c43d75f515a5d7f4a19f68f43cf765f3c4784df35aecc6f2d0b8f3f1eebbc0f166a3c0f1211994f1170421f09d4e1df0836df6efb5d7e9ef174815eed22afbee4e6b93ee1215b4
  | 6, 0 => 0x96638e309270ac009119b5f08cd7eb108bce11008af0c0f08674ac4085ef5da085a0d1c08247b9a07d5bb5107cbafb707bd4a5607ba634d078739270779b4ac074746e3073b18cf0714966106ea45b206d2481d06bbf51e06b9006a062de9eb06261fbf05f58eec05a41df1055757b30551445304da03c3048f8630046aceda04558be2042d8e37041bbad903eba4e203cd942803c96992037d1dd703483857032100c90312f5290305b4aa02ce0bff02955ed102744d120270b44d023ab702020fd8bd01f37fb801ec7d3301e5d79601a174fa0189eb1f0169b49101551d0b0148b4bf012d8bed01135e7200cd77c000748e590068249d0019b970000a08aa
  | 6, 1 => 0x104de262103994931022a729100430230feabd220fcbce680fad6d400f9abc780f7bdf850f308ddb0f0bbc5f0eebfc130ece9a020ea342c10e90bef70e8b997e0e7717d30e6c650f0e630aca0e61c7020df8d0200de422fe0dba52830d98fa000d9137a70d84d4d30cd445d20cbf177e0cb09b080c6bdaf80c50b2330c209bfd0c1dfa470c1c92fc0c0978e00b88cc750b8318890b780aae0b74e8780b6fc3380b55e3940b37045d0b1eced70b1bb9290aeb44ad0ae336410ace11740a8fa39a0a8f85cc0a8e4c820a8a026e0a809e190a7df2230a5ec0dd0a52c4df0a3a60820a36cd7b0a33658c0a04109409eb551509ccb221099b36d9098cefd3096b6e88
  | 6, 2 => 0x1781b9f31772f593174f01fa1749f9f3174697f417386ad8172b1b2c1702e4311701519a16d9398116c40463169b5556169892231644228816231e6e16215b02161b39f81614b31715a2a09b159b363e1582de2a154db44a1542690c1540ca391532cb2e1526981815215bcc151f791014e401e614cc971f14ac0b7514838b1c142963b214267853142266751412995813fbaf8513b54df9138c26f213889a681386afe1137f8f471304f53f12faf0c312b530be12b365671277b3b9122fd8611229db8112253c0c11df550911c06dcf11a81a8111a42dc2119984891190e73d117b6c3511516bc01139e1e610cf3761109be3811083a045106707ff105ef642
  | 6, 3 => 0x1f49b5f01f01fc5d1ef322221ec204f21eb7dbd51e77e7981e696b911e1505e91df6b72b1daa9b0f1d9529b01d9447c91d9105b31d90d8541d179d621cf380db1cee01141cbf87821cb406931cae4de71ca72cae1ca655071c92e8331c8d5b451c6351951c62056f1c2e1ea41bed6e941bdc67e81bdbee1a1bc1582e1ba044eb1b6d8a2d1b6384ba1b2a8a9a1ace21b11ac7017f1ab81dcb1a8743521a52b13d1a11eb5719eabc1d19eaa36019e0088c19cc9b1119c6047d199a5cb919922fe519709d9f194fb8691944673a1932e173190a06bb18f8f5831897ecf418829495187b230d1870bcd1185c32c1180ff5001800310a17f93be717d4df5717b20284
  | 6, 4 => 0x2754fe24274c8a9327435b23273bcba92731a88e272087ee271e424026c1c8ee268a3409267a60fa26791d8e266cfa79266a155425f8fb5c2595e36025942f8f257c3eda25639853255890d62533964125132e3d24f195cf24eaa76a247bebce24694a862460fc4d24529fe8244dc67b24344dc723aa37b323879bd1237c900b236d97c22358c04c232317682317ca3922f058df22f0380922c78e8e22b130a922a7650822913ce82278a83d2272671222624e38225f2fab22356bfc222750e6220841da21ede16a21e17f0521b0a72a21a84fcb21a55d6b216b4034211c0edb2112a0d5210c6ac721043ec320932591206295ee1ff4e9e61fba277d1fa96402
  | 6, 5 => 0x2ec95e382e41ee062e367f8f2e323e162e149a9f2e115db02e0412fb2de8992b2d9f99ff2d8d465c2d86bb2b2d85aeab2d82cc252d721cad2d7209a52d6fb4db2d4d37812d4689bf2d2521702d1687702d0430532cf776e82ce31bcf2ca679582c8e995b2c7dff482c7a5e042c7365f72c70b6eb2c40ed512c3481262c08fdb42bef65142bcf11372b78614e2b4445682b062f702b028c7a2b0040692ad3b79d2ab4d6912aae94722a9945e02a63c6c42a5f252d2a5b6ad52a3ac6fc2a3924f329b95799298029e629726db6296d5bdb2966957729419df228f69a2928da9f22284b228f28383083282bf17b27fd6fc827f43d7c27e9889a27912b56277c1b6d
  | 6, 6 => 0x37c5a5de37a314743750aec03744fef9371375ea370fde06370c02983703c9dd36f40a1036d5163036c91ef836b6d413360bad6035a11b19359cb60035977dbf35958df33589806f355e34cd3523e6543514242134bc802d34b1ec6334677ccf3434738d3407e45833ed3ba933a7febf3387b63e337d614a3362d70433602314330316b632f21dc932d2e5d932a5d2793283353832440fb131e75bb431b4d14131842b74312d4023310dc0063102711b30ff8bf630f1051530e35eee30def76b30b4bc3430ae0b373095c25130456ff63029a6313012585230088b002ffc1ed52fb99b182fb270982f692ff82f5f38092f3e264a2eec25b92ede17722ec9c469
  | 6, 7 => 0x3fbfd9533fbc95863fb4eaf03f7d19933f7643833ed0534f3ec9ea2f3eb5a1533e9d6e233e9bf4393e90fbe23e4c49413e406d6e3e2601d33e1fbc343e09ce543de1e1293dcfe4303daf779d3d85c0fb3d685c7b3d3cab663d1e4cd63cf4ed373cd0e1f23cc2e27e3cc272e83ca8f5a33ca2da8a3c9b81bb3c93ff3e3c7cd2563c6b65523c4b45373c0f1fc53bed4d413bdcb84f3b51242d3b3f0cb13af557593ad35f913ac864343ac1ccbe3a69eb2b3a3775d23a1aaa963a0e339439d1397639be14ed39841e14391d6424391af85a38f797d238f5809d38e580a538d2e51d38b001f2389be71938325980380d5f5637f8218437f7621837e1e1b637de51de
  | 6, 8 => 0x4757e98a47573e564742c4bd4713e26e46e806d246bd01f546b1cd83467e4f2b467940504673638d4645e00146314f9f461933284618c77f46118fdb45ff463945f20d8745db68e8458a2d77457ff03a4518ef534501e47444e8ff4644ccec7444cc6a5b44ba102d44ad75d144910bf544854d5e443f2bfe44159337440bebeb440ba43a4405cc8d43e9479443d10e7b43b0e28243a6c61f43a5067a4399822743905b2c433de132430e35ca42b7d22d428d44fe427d38d3427c179642388b164231054141f1fd5641b9b19f416fa85f416b059a416a8cd2413dfb82410055ee40fcb7ef40bc8ae6409a8ea7409093fc40867799407a43df404bb28c3fecd20b
  | 6, 9 => 0x4ef06d3a4e85e4184e6a99434e4fb1514e4404a64e10059a4df3fe4d4de43b434d88ede44d6969754d4bb28e4d3d56b44d12af754cf7ec014ceb29324ce8fb9a4cde14384cc23cc34cb0cc144c9438c54c62d5e44c52a1e54c46d5224c3f1e614c0108e74bc4ecb14bb7c7f24b92c82b4b8faf424b84228c4b62e8f44b5c35fd4b57cbcd4b492a684b43288c4b28cf8b4b260a9e4b1bee3b4b109b1b4b0a626c4ad2c0104ad0e0c04a520c284a2a9e214a2185aa49b61cdb498a02d14971b49d4935bff54930120c491efa7e491baf33490d4c9249048c1548f8e94048f4e7a148e1bfe348930d5e4840bc17483aeed84838bb5b47f93ef3479476a8476f3449
  | 6, 10 => 0x584e0d15581e6486581e3790571884f057088d6a56f9bfef564a22d2564481b75631982855b87fd0558b18f45542525e550f5d655507672254d7c5fb54d67b3e5493f6b1548cd090546f732c54520af8544320ed542c4c6e541c4af453c2da0353c1dc2653bd258753b2f81d53aa276b539dab18539d4001538fd10c534c25ab532766a652ea676f52d9198752d632b952c5bceb52ab316e5252220451c7d61951c5de6551bb9bfc51a9286d517d7d74515eb8775145a3b8513ef23351298ed05113e17e510a934250f9465a50a93c6a509e8190508fb802504a5caa503dc3fc4fef5d334fd69daf4fcc48fb4f67b5db4f6502714f5c36854f2682974f129f47
  | 6, 11 => 0x5f3e54045f351ac25ed8978f5e5c12065e374cb75e34fb6e5e1900225e083bf65dfe1bae5d9b456a5d8811ea5d8636b05d6e90295d4d25345d371c095d234fb25d0df6d35cf0ec255ce0dd5e5cbfcb9f5cbc49e05c9a143b5c8429d85c795a525c40a68d5ba4bf2c5b99a1915b8851f15b85bb6e5b8595325b80e6915b778d3e5b5042295b2510b95b0fe4a85b04b93d5adb26075acfa0c25a84d3d55a7e71a75a73672d5a39dd625a2686ea5a1c931c59ffb6a459e420a259b81cbe59a8c309599b15a95985b0bd5946eae658f4ac3158ea7b5858d8f97658c6e86658c48f7158a76612589d817d588fcafb588ace5b5881e5be5879b1e55856aa8058559bbd
  | 6, 12 => 0x673c4841670ed0f466f0697266d8925066b28e676676baba661e910c661921ec65d0cd8a65cf989265ce215a65967641658bf6016545adec6534c9a06505ae5e64ec92ed64d4e211649c8fc56476ebbf644d93606407c9b3640574f363f9c57a63c9eea8637c39e56345108d633325c76325de5363175c606301c57a62e8034862d6c8b562c692ce62c2f9eb62a58ba96263860862417d93620d399161fa8f3b61e9f0e661cfd9a5619f3b8d618eefe76182ce2f615140f361206edc60e3d37560d85f0460ccb4a560518cb360418f34603dd6986038aab3602fd2615fe583685fd8adcd5fd7c9005fcc150f5fbbae9e5f9ccd985f55a27f5f4c82b25f43d057
  | 6, 13 => 0x6f161a006f1098656ea0732f6e82f2c26e809a376e11b0876ddde7fc6ddb50836dd8f86c6dbaddc56dbadc1e6d86641e6d8643886d58f1a26d3b024b6d2f86e16d1eeca36cc0c14e6caf20f36c41bc186c2466896be10dea6bdf66d16bd5f27e6bb3f5d56b8d8b9d6b73eb9c6b6eee226b3baba96b39658f6afd15826af30cfd6ace21556a8cae386a8cabe46a838aac6a7a2c166a174f0b6a0faa086a0d35e569e63b0569e172f269d3caa669c9d52e69c1c48a69b0b01f697505a36961f9ef695ea12f694d094768ca721068ba9abe689f017c689a233d687a1e69685c7d3168427ea3682655646800f1a467f3e29067b3723a67abb7d56799c94567554241
  | 6, 14 => 0x761314cd75f570d075e2c03775c2c27875b7fb4775854a707531d1ec7528d5bf749350b674919444748e375f747bb1a77475e83a747211f0745ac44b7415471773f7709173cec6127393095a738db2bc737751b9734370d5732917dd72eff82572e1e7d672d0057e72cf562a72b9408b72b3bb5272ac5a3b7284f115727205557257b12a724b63e47241f7d97230f93d7230a5eb7204bd8b71abebd2719ca2dc7194cae3718e13ed718ad7ee717b82d8716777b67152d680714d059b71433f0a71337aa871150b0170ffe634709f26c37024b2e46ffefab66fe1c45e6fbf89856fbb311b6fab2c5d6f7274616f66251a6f4cee8f6f4cb66a6f23651b6f2218f5
  | 6, 15 => 0x8080b267806ccb91803e67af800a0eda7fefb3a67fa1b7f57f5cb6217f0fbc6b7ef03cd07e8493547e639d7a7e4564817e3ce6367dcf989f7dc8b7127d94b6a97d622e407d5e09847d4eb72d7d2754777d15ff187ce9c8ee7cd8240d7ccc39e87ca268067c87c58e7c8031fa7c72a99c7c6aad327c59343b7c4eb1947c34a6717c2829277bc07b787bb8a83d7bb1b9d87b958d817b4e886a7b20f5007b03e1bf7a93830b7a186d9e7a0f55a17a0ed0447a07faf079fada0379b58dfb79b4a93c79a60f0779997d93791bcea478bc62eb78735e9e7855d50e783c741777cf4dee77c99df87782e653774497957717455776f4884576dae501765124f276147b11
  | 6, 16 => 0x88b1ce258882f6bf882a2d4b87d77d6287bccb1987b533b78797d5b9879273de877b64918778c3ca87374de38735d48d87177d4b8714e10a86f36a1b86eeaadd86d251c386c60df186a84f0586471e018630547b852f171e85264abf84ade4408498bc268492e2658491b85d844d2d3c84293c63841b2c3d840d9c2d83dfa68383dd019e83c5dd5e83b20b7183a5ce2183a36f47834da24c8349c2d283307fca832f67db8303f6a082f2693482d93f1382be161d82a1723282970eb98270c8c881f91c5c81da301a81d6074a81d1610781ce5d7081bcb39b81abfb4981592033814df9ba8105ebb18101300f80f8aaa680ee986980ccd62080c86fbc80b82cfe
  | 6, 17 => 0x915e059f915cb02c91132af4910623af90ecee5a90e3a3c890db059290b97df9901d548d8feb36988fcf1e528fbb38a78fb797c38f9366ed8f87eda08f62f9878f5054888f4d05248f4833458f0f2a198eca55308eb91a368e9089318e8bb2018e5577858e4fa5db8e37ab9a8e37a32a8e06bd4d8e034c6e8dc8f0aa8dbf1d398d849f178d7833e88d2c855b8c779fdf8be1f5b38bd559da8bd2b21b8ba040158b63d2928b2532bf8af5a1b08aa785188a852a488a712ce98a179cc58a017ffc89ea040f89e9938789d35b3e89b9303789ac558689862318896f8b8089407c1e893df53f893af45a8938ec12893362568917ba048912082a89108d8d88cb24b1
  | 6, 18 => 0x9911b6d8990411b398dcea1498a84d359863841d983262cb981a15b997b6d5fa978418fd97635985975ea0ab974b4fbd974b0346974976d797369fc696d418a0969a2317967bfd70964c15f19647b80a963a20c6961164e995fa640695d6aae295d240b295cb81b795b644b895816f939579b3d89568942f955484619549c543953e18c6953b599f9535020d9515f8e994db9e3694cd7a6994c9f22094c92f2494a9acd094a7245094a3729a946c43a79469471c939daeb5939b78c2937ea0a7933bf19d933277c0932a973693184c35930a20e192fdcce492cdb3b1926881cb9224f1229211294491d37f0891cf23a391c30513919d79129188e0bd9186bae8
  | 6, 19 => 0xa04bbb5aa01fa3bba00e359fa0018f539fe250689fd2ac889fab6f8b9f74a5399f67ebc09f5b1a789f47574b9f38e93c9f03628d9ee6a9b89e9d438c9e97aa299e977e4f9e9087769e5cfca49e47d7849e28f82c9de4e7169dbcad889d6b5e2c9cd7e0899cb9d8aa9cb612119cab9d969c8a4ad79c6205969c587bb59c1c318a9bf724f39bb967189ba8a1969b97b02b9b937cc99b89a0759b8886859b63666c9b3740979b1b7cb09b191b499b0809739ae1645d9ad59cf29ab7c88b9aa6647a9aa452669a8b66b29a26b99e9a1d64429a1397079a01c54799eda55f99dda9e799dd3316997eb9a79972ebdf9956bf30993d06ab991da12399136032991314b4
  | 6, 20 => 0xa9bff0a6a9b2bdc6a9b179dda9a649cfa982159ba973d857a96afd36a8c8e46fa8be6ecea8a4b4c1a87f1c38a873cda6a8478d0da7a0a539a78f0417a77e5d6fa7704ed8a762cce5a76264e4a73b72e2a722201ea6af911aa68dc8a4a68a9ceea62fb155a62ec849a60d45cba60b6e9ca6052e90a5cb3442a59d8015a59371c1a5888f2da551b587a51808c0a5135cc6a4f41bada4751d2ca470e698a4500052a4436794a4143049a3894f31a3616280a346844aa34467cda2e0ffeca2bd065ba2b495c5a29f18e5a25ee4d0a259da99a230f685a20a3afaa1f4174da1a5a9c3a1801a50a16a535da16115a9a160f490a116340ca0cd17fba0ccef02a0a8b17b
  | 6, 21 => 0xb39004cdb36c531eb35e5b11b3149822b31492dab26b9edbb2660213b24853e4b220f209b1ffaa12b1f7b197b1efa08fb1d9def4b1b08554b194571db189f19eb1553ae7b13e2b29b13701cfb0b1adf8b0abac92b0a80783b09aa532b0811feeb008b425b0054201aff1edfcafccba9cafc29e39af7c2384af2f59a6af2ddaf4af2da09eaf271915af1aba56aefadd31aef3f911aee576f4aedbdd6daecfb373aea1edbeae75ec7dae6ff92badf348c9adbc5f97adb0c2f7ad2d77dcad1175c2ac8b5d98ac5f0cdcac266817ac0c1b71abc6d062aba84c16ab86cf3eab53e2feab3f7638aaee3b71aa8c4b40aa87e5d3aa730590aa7139d9a9f65273a9c78fb6
  | 6, 22 => 0xbce9492dbcdba17cbcc51484bc9e0633bc8098e4bc47a817bc47a058bc40e524bc1a5bf4bbfca096bbe31f5abbd66d1abb786097bb7128fcbb33b5ccbaff13e1ba9e2ac7ba977527ba8f9877ba77f2d3ba43c3b6ba11709fb9f975e7b9f0cb6db9ecf31fb9e4529cb9cb2623b99dda00b9863fe1b90b631fb908468bb905b199b8d426d3b89efff1b86a4547b849ee85b836c7ceb7f17daeb7ca9ec5b7c9b7f5b7af4402b78b9469b76cec8cb74df920b742c351b731bdb2b719be05b7133542b69edb6eb6504be6b631ab8cb61cb4edb60d3364b60ae2c5b5ba918fb5623950b526c4eeb4f092adb4daea81b4ae54e5b4790eddb41437a2b40732bdb3c73a14
  | 6, 23 => 0xc50af899c4de9d20c4b33e62c49d327ec488faf2c46698a5c446b84dc40078fec3f3cbf4c3e380e5c3de8bc7c3d0551ac3723c38c3678d72c35e68ccc345d6a8c2daefffc2b2f664c2a75462c262c2f6c244a299c224e7ebc21a4238c2097423c206c78ec202db82c1d0d8d2c1cf682dc1caf33cc19baed4c1736c31c167cb4ec1388ec1c12795c6c0d3f5bcc0ce6d4bc0c60f97c0abf8f6c0a2d205c09bb22cc09b32f4c09163ebc008b76bbfcb1c22bfbcceb9bfb7857dbfb253d8bf288bbbbf1fdd64bf05cb52bef6bbdebed53930bed0e5d2be93b30cbe8e7eb4be6bb8c0be50a3a9be2bfbc1be1f0121be1cc437bda39cc6bd6e8511bd4f95c3bd3915e4
  | 6, 24 => 0xcc848bcdcc6cfe38cc498e59cc329e1ccc1e96c7cc0575c9cbf30e18cbab54a4cb8b9ef9cb72de90cb63e3edcb416f98cb2330b4cb10fc3acaf107eecae8120fcab93b56caa7a700ca95645aca950e0eca627070ca3e6427ca2d42ebc9e3c4a2c9d89cdac9c3f026c99f5e16c99ac18cc97c2babc96f9096c96da855c918d52ec9127652c8bd7c24c86a6c4dc849915ec839cecdc82c0fb4c7f0c967c7b931d0c7a6a7c2c793191dc79073fdc78fad89c78c35fec70ba1b6c6eecb28c6e54ad3c6d3823ac6cb3ee1c6962e6ac67d57b8c678cb68c659a00ac622c40fc6183f2dc5ebbf3fc5e71211c5e05db2c5d72293c5a5b1a2c551ca5ac54ebf28c5159d4e
  | 6, 25 => 0xd3c7a70dd3c457a9d3558511d3554766d34e22e6d3474468d33aafffd333d4f2d333bd74d2ed9b5ed2e96217d2dcd9c0d2bc801fd278b846d23280bbd218d9e4d216d16ad2159ad8d1ff325bd1d149a2d1c39f13d1b9e602d1aa087dd19f926ad19e2dbbd18c75a3d15b5f6bd10d97ebd108f0bed0f50297d0f1cda0d0ee7ceed0e2d071d0e075ffd0de2a2ed0c28ed6d0adb5cfd074cd0ed06a9620d0435baad02e0915d013f69cd009208bcff254fccfe414cacf86df93cf394339cf165ccfcf083cc2cefb8e08cef606f8cede7bf6ceb8f71dce6ae30cce44652bce23a80bce128a4acdfc287acde6de05cd91e806cd895aafcd7a0311cd27b957ccf87c35
  | 6, 26 => 0xdabea1e4dab84a1edaa4d0f2da9872f9da8b6163da76447dda6e7924da6c1338da554914da5536b8da459bd5da3c35fad9fb1b7fd9f8be5bd9f4b44ad9ecd473d9b44e3fd97f497fd96884a0d939ad13d91cf544d8ed3bb4d8d9dbcdd8c3c9b3d8af77c7d8af32b3d87c54a7d8757e7bd8679fdad85c25d2d8576000d849a01ad82f0282d81ed151d819da17d816f5dfd7f59488d7ebff10d7e1f836d7751f69d719e4b6d70c6f45d6cca7c7d6962661d679f295d65f4595d6362ad2d6291bb4d62794c3d624bde5d5ecb219d5cf3e2dd5ca5b84d5bb774bd56d6eb8d53d1dbfd52852a6d50f77fcd4dbb4f3d4b2b2efd459a2bdd446e716d4388162d3dee363
  | 6, 27 => 0xe4ef8584e4ca4b6de421ebe2e419dbd8e40c4d23e40151c6e3f8dd58e3d31687e3bf9d50e3b3d52fe399ebfee35ec399e3594055e3590dc0e333ffc1e30efcaee3041321e2f0caeae2ec1f60e2eb9c26e2ac6c81e258d03de254660de224e599e21a54f5e21a0825e20a960be1f5a7f4e1d92255e1d58ef8e1c66496e15f7049e1358c25e11cdd0ae1019d5ce0fe9370e0ed24d5e0df01ffe0c1c444e098d358e055cfe6e0049949dfbdd001dfa5c4f8df9acc22df44ac44df2574efde5ee827de59ce4bde35133bde100cf8ddc50fb9dd887eb5dd543dd8dce0ec51dc2f830bdc2e9dc6dbf6298cdbe4938edbd14a33dbb01b8edb829080db74171edae53cbe
  | 6, 28 => 0xeed4edadeec31b09ee9804f6ee95ec64ee887b74ee1a2067ee1215b4edf5b01eedf1bb87edbfaf00ed40d0c9ed31e586ed2b12ccecfb8b07ecf83e04ec8a5e62ec511bdceb9713feeb2062c5eade3af0eac3199cea91be19ea849850ea6e91a0ea62a524ea4b1c12ea26d0fce9fb4e7de9c9a879e9b3ba35e9b28e85e9a14ac6e985d434e915bc06e9122d8ee8f1b27be8ba0c6be8a8f6ade87f39e8e86e6a1fe857e834e854f56ce83b8c73e80ee1a2e8058008e7ea980fe7cab3fde7b0d31ce7629d89e722d6e3e7141260e7010ec9e6ea1317e6e7a113e6a09278e682993be60dd8fbe6020acae5d1f5fae5bd0eede57b74ede5541886e54dc0c0e4fb1b31
  | 6, 29 => 0xf675b3f7f661939ef64ae50df5f3122bf5c0234df5b5e37ff5aa8d0df5977cccf5795aecf54b434af5480838f539f679f51f5a08f4d8bbe3f4d3814bf4d2cc1ff4c18bf6f4a3a5d5f461bd1df45d2b14f445d33cf4316788f417190cf3f6ef97f3ecf1a2f3c4784df398bcb6f345cf7af32bc1eff2ee428bf2e74bb0f2e69d86f2bf9736f25dc3abf1e2ef5ef1c7c1c8f1af9a70f1ae74b0f1a98902f1a7f832f1821e53f173dc6af171a8edf16f6e7af0a44da0f089bec1f04cd000f0401997f02bfdcdf00eb919efd07ccdefbd2108ef9eafefef870ad0ef84ec3cef7ecd93ef7e31cbef75e924ef6c3dd1ef5f01ccef52fcd0ef47a0adef283320eeea17df
  | 6, 30 => 0xfd7cc252fd78a16ffd4837acfd27d3b4fd20d859fd15bc2cfd123ab5fd0d76abfcf895a0fcf769aefce6de2bfcd2810afcc2c8c9fc7641d0fc61239efc57f439fc454922fc346708fc1c77b0fc194177fc1794f5fbfd8da8fbf15d82fbf140dbfb8d44e0fb5eabb3fb4886cefafd080cfac3babafaa953b4fa656ba9fa2a209afa23f49ffa09e84cf9fdf8d9f9e4c8c4f9dd174ff9bda9c2f97bba93f9732f0af9585946f8ef6a26f8e86ffff8af9709f88b8a27f88944bdf88289daf85f8512f83e8c99f83b9ab5f80d4558f808f761f7fb165df7dfb9faf799ee61f78304f0f73855baf72cebdff6d163aff6c7ba2cf6bfa669f6b832bff6b0d94df6884a7f
  | 6, 31 => 0xffa7b2b7ffa37c1bff7d6f49ff3adc77ff35d148fefc59f3fe8459e5fe366731fe2674effe0ee243fdba4ec2fdac6673
  | 7, 0 => 0x11a81a81118d17b11177bcf111502c29114b121010caffd91048d958100a5de30fcbce680faeeb520f74330a0f4a91ea0f1fc34c0ece9a020ea0e5d50e61c7020e4e26080e4920c70de422fe0d944fd00d8cf9ff0d8a7f7c0d8508660d763ea00b82f43b0b780aae0b07501d0ab11eaf0a2ca8ba09e42ab009119b5f08bde4ef0855de4c08063834074a0b5d0742099c072bbdb906f7c6d90591d377055cd66c04ce6279047a2ae204430d3c040b6f3303eddbd703c9699203bb0fba033162f40305d13902f0c35e0270b44d0267141d024aaed4022acfee01ec7d3301d64925015f4d6600d3f82900ad6a6d0057e27500445e29002471480019b970000ad39d
  | 7, 1 => 0x1f29c2ff1f24d0da1f04e7601f005cce1ed5b3871ec75ccd1ec323be1e9fffea1e8ce06a1e5ac8c61e55eda31d95419e1d781eda1d7664661d7537d51d179d621cbc6e9a1cb9891a1c62d89c1c5eac921c228e531c1c39551bc1582e1ba7ba601b1985b61b1493a51b0945681b011c631ac7017f19e2ee1b19e031d819e0088c19bda8e919b539ee19709d9f194ada491935c2ad1917df971905e09018108453180207cd17c8d98317be3d9c17b1a607176e82ba15dbc53615d717ce1540ca3914e910f014ca4f3214a7557f1479a1521425ef781410770713e5b59a13d4c3ef13babfe013a6e50b12f8c3e012a41736122964b1122829e51216081511db8166
  | 7, 2 => 0x3306003832b0395332a6645e32a636ca325b910d325007ce323bc50531ed859c31c4b2912ff0b6b22fe8b9722f14051d2e41ee062e04acf82dafe4b02d8639682d0b83fa2ca56e992c986d552c110c782c0f955c2a9ec77b2a5dda122a1e61942a11533f2998de56296b2a29296695772957067a29490be729329e1b28fa54042837ce6e282bf17b280a7c30279c8b0c277dbe2f26ea0a7c26cb1e1e26a23e2c2657f93625f25ad72596930525816e3824eaa76a24b0e14a24875ca82404bbe823dced7d236fb413235c090b22f058df22c544e8220841da218303922139f5ef21074e462080f014207bf909207238df206ed5aa20154fce1ff8eaa61f8b4e68
  | 7, 3 => 0x4629113f45bb4b2b45af7ff6457f597545690bcf44eb50dc44a0677f44761ee243f3233943a66a7b4335c3fa430409eb42fbfb5042f635cf42f5eed342d7f18e42c83aa6427c179641b4620d40c6f6b93f65af193ee14c233ea8905d3e9f242f3e6f5a423e603cc83e1fbc343e06536c3dba9d333dabee3d3d91ae963d8564c03d5d087d3d13329d3ce57e703c87dd603c5a29333c497ab83bc43a353b8cfafd3b7861213aabe4413a7e3014391d642438f797d238b001f238a9a9333832c404382d643837e1e1b637b3dcbf37717102371e722c3715bba33613d20435a11b193583c6163518bc4634eee59e34a4666b3419f85e33d83d0b331ed049331619ca
  | 7, 4 => 0x54a2078b54692aec544cc373540e457754093bba538a5ef65363d64c534f13c452e74e26528d624052663ecb52223e2b52131fe95170785d5161f6405134f17a51314e3650f9465a509ea6645086df0b507167555069bc47502c20154fa0cad84f92fd004f8776154f1b07b14ecda31e4e4222c64e13c9394d4bb28e4d0f68634d0cf3bd4d04cf514c9bd86f4c5a60264c04537a4ba164b24ba01e7b4b7238d74b5c35fd4b36d1f84b109b1b4adeb0fb4ad0e0c04a5f1ad64a4d2cfa4a45ecda4a0e1d6b49fadcbb49e02f204947acae490d4c9248f4e7a1488c74a348715c964868052e476f3449470a531346f005c346cc7f9e46ac07c846757002464a3f0c
  | 7, 5 => 0x6767ab646748fa00670febc6670f7cb966ff5167669806a36669455066267a51661921ec65ffdc4465556d1964d755c664af3e6d645191ea6425d0e8640fe8196407c9b363bf2bf56388fd3b6325e0b16320ab1b630996406256236362286f3661e96ec1618eefe760f64d095f9a16ad5f059e3d5eff940f5ee23a155e8f17175e68d2455ddb63295dcbfae55d4d25345c9aa8405c8defeb5c3a874c5c17a32d5bb2fa7d5b96892a5afffa985aa99f0b5a1f384559b1a5a75967260e5952ef9f58ddde7b5852893e58274cd157a26a5f57977ec55792f89457701665576c39c3574c720b5717adb05690ec3b5690a353566c1fe6565c90b85652a31655fc7753
  | 7, 6 => 0x7a3b16987a37b93479e1a330793666417915795b786d45bb78478fc57800ab3077e0c02b77df9bfc779eba8a778eff3e778ea0a57758343f7739803c7733219977174557756712587491961d74390d8173c1155e726ed44872449cf57235632071fd220671a67c37719a2dca71845d4e712d7605709f26c3708ed3a26fd1ab766eccfbb86e4e8ae06dd2901b6db553236d58f1a26c5a70426c4a20b76c2466896c1f7c5d6c12bd2a6c0936876bebf3366ba1a1186b9161a06b164bdb6aed01e66ad789756a9646bd6a838aac69fe99f869b600296945fbde693a52bc690ffd15689a233d6892d293688283086878f6cd685118c367f8548067b44d0767b0296e
  | 7, 7 => 0x896481788963477f8912082a88eff2ad88c194bb88b1ce25888e3a9a882f0ae8882a53318712aa9c86eeaadd868b154b865e8d0785eaa48585cd4c68857d6b798510a7bc850dca1d84f8216584874c808428f05a837e1ca882eeba9582c633ca82a3eafa82a35357827636cd822fed5581d7120081ab2dbd81a0eca8814bf91980b259ce809865ae80251fc7801e18e87ff07cc67fd959a87ef5f0e77eae91037ea29fa37e8342467e639d7a7e20cf417dfb276e7df458967df138f07dadf6ff7da285497d8328617d67babb7d50b8437d4b9f487d1c3c727d15ff187c571ac67c34a6717bfe56837b3e8a0a7b36b1007b010eb17ac8abc17ab726ff7a8c125b
  | 7, 8 => 0x99cb1c599989a41099363be199164b2698e34b149896e5e498317d849801b0c897e0436c97678ef3971cba3496c89ad796c5a9d796c56a9396a8f6c196474f5f963cd78995dbe43795d41f0895b9eea395a85e9195274f3694b71df094a247a494776d7c944c772e943996fd939fa35a931ebe98930631e292fdcce492ecc6f8928b4ca39259439292540d6b91f66c2b91a12efe918d6fbe916d5e2590ecee5a90e491de90c58a0a8f4d05248effea828e6110748e35b6ab8e3219eb8e13934a8dec098b8d9e5cbd8d8aed1f8d39189c8c8743928bb5f80c8b9e8bfc8b94a2a88b2b1af88b08465b8a97a7968a649c278a5dd73089cd12a6897fff01896f8b80
  | 7, 9 => 0xab6c2d3eab5a97b3aad25d98aad04e28aacf4276aab0e09baaa6bd3eaa841639aa793f0caa42ef1ea9d4e37aa9bff0a6a9b799e1a9b6b569a9a2cde2a8fbbf9aa8f34957a8da3257a7f941d7a7dba0c2a7d0adaea7496104a6962919a65ee6fca5d397d9a59371c1a5825085a548429ca4d93016a4a0bdbea3f8f0b6a38a9f07a36c497da2eb4b04a29cbfdba26ed190a25f47d8a2397d48a20dc868a1bab2d6a12d6506a0b36ce3a0380e8aa02817a69ee59bf99ee3bf5e9ec802419eae4deb9e6e96d89e586a219e53e4879e506dc59e4c1e879cb6b9ff9c94d5f39c350ceb9c200adc9c0ed14a9c0142739b9d8a3d9b76ed469b1235009a34133b9a23eee0
  | 7, 10 => 0xbcca3899bc8a3c05bbd66d1abb92b625bb7058d2bb311e90bb22f13eba500fa9ba1e9065ba11709fb9ecf31fb9d93b43b9bfb245b94de606b9197811b8e91a81b8b0812fb894ea29b890f4c8b8901199b86f08e6b853971ab8137917b7b13c00b771ece7b7419924b6ff513fb6cd3d62b65a762cb63ff792b6124365b58b6df3b567d43ab52fe4b3b4d444bfb4491df3b448b4a8b3c73a14b38821bfb3673293b275a364b24853e4b21c58e0b13d53e9b1325975b0a8fdb7b0a7c5dab082f8efb025ab54b01a020db017c727af98ac23af7b895faeee447aae39f5c5ae15d251adda1acbad26c969ac9ce7e7abd10e74abb732aeabb6540fabb3c79eab7cccc3
  | 7, 11 => 0xcad33f65cab93b56caa27132ca79a586ca72e381ca4ebe1eca449eedc9ee5049c9c3f026c9b84af5c9b74744c85dbe6cc840c67ec812572ac7f48873c7d0537ec7ab31eac777b013c7672c3bc70ba1b6c61783a2c612afe9c5f65da9c5eac0e2c5d8dcdcc5159d4ec514432bc4ffdb0dc4d1b16bc48a34fac488faf2c4673a31c44232fac3de8bc7c2b02888c2988ce0c283c7dbc250cd29c244a299c224999ec1e43bf5c19d3f0fc18d519dc12ccb6cc0e07b03c09083c8c084974ebfd70f83bfbc6065bfbbf779bfb2877dbf63bc84bf3186f5bf22d453bf182b31bf14b2c8bed0e5d2bebf66eebebe9f57be8e7eb4be1f0121bd6e8511bd5ca7fdbccfb5f2
  | 7, 12 => 0xdde74577ddd3eaf0dc777c0edc62855bdc3211b7dbd5f6e8db9777a6db9413badb74171edae18082daa16bcfda562b45d98b9850d91cf544d8f37048d8848f65d87a3226d854e7e3d84834fdd838c965d82765ead8048941d7793404d6ec3235d689c9ded681480dd65cfa79d656cf2cd5e7937ed59d3ae5d54de56bd4dbb4f3d4962732d492b436d48802bfd3dee363d31ab4cbd20aa370d1c459c0d1aa087dd170bc00d1603445d0cb1687d0abfae2d09d8879d05c61bcd00bf52dcff254fccf9d4f0bcf90e6c8cf85dfe4cf083cc2cebec51dce55b313cd58f6b2cd575358cce45d33ccbf7fa1cc877899cc3faac3cc22c83fcbab54a4cb1a46fdcb16889f
  | 7, 13 => 0xed70092fed63dcf9ecf00231ecd3174fecc1d01cec810111ec76612bec5cae6cec47c212eb91387beb645036eb01331aea0ac446e9ffe44be96fa448e947ed49e8f5bf9ce8917277e854822ce83835d2e8267f0ae7ec662de7c99acce75332cae7510cd1e73f40fee65aa275e65811b2e6442540e62cee48e5b0ab00e59d83b9e557cddde5369175e4fb1b31e4ce660de4ca4b6de47dfa97e479b24be4709823e45e7a81e430e159e423f6e2e40b725ce396e8cbe33f54c6e30d1348e20acd34e1f5a7f4e19e1df7e11cdd0ae10b8b91e104ec55e0c43cb8e09c5d49dff9b781dfbcfb42df8e5964df1c2c09def61d56ded3e9cfdebcb3a8de78e584de2f08e4
  | 7, 14 => 0xfbcf30a9fb7103f8fb454301fb0ad37cfaeaa8a7fa9ae3d2fa7c6152fa0144e6f9d4f6bcf9586108f92906faf917d800f90e6017f8ccb9cdf89bec52f89b7128f88c82c3f8783112f8746d9df84b2063f703abe2f701acb3f6c7ba2cf6b089a4f5d4c601f5c26bd3f5c0234df59e6c71f5806632f5788437f48cc598f434caa2f434c944f3e73998f37a0ca6f373a908f32bc1eff2ede6a1f2cd938df2c2b5abf2c17530f281f8abf25dc3abf2423e50f20ad487f1e181bdf1540e32f1189149f0eb5010f0893b34f0664531f0056d30efd3a77befd07ccdefbd2108efbc964cef5df852eec31b09eeab3ce4ee94f64bee5b9354ee37432bede4f91feda289ea
  | 7, 15 => 0xff69f3a0fefa9436fef7ff0afe612d1ffe05e64efdd709c4fda2187efd52254bfd4cd55dfd477a07fd0884e8fcf791a2fcde3c27fc88ac8dfbfd8da8fbe3a55a
  | 8, 0 => 0xf2c2b5abe396e8cbd689c9ded31ab4cbcad33f65ac9ce7e7a9bff0a69c350ceb8b94a2a87d15ff187bfe5683778eff3e726ed4483d5d087d0ea0e5d5040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x28a84101c2080204
  | 4, 0 => 0xa8182401453008080084080d250c206002102080000000e126490342080204a2a104070932481800608800010510300212201093008168284101d250c206000000074542080c0084081c04c1203a019240400000018000000100000000001802035130080a1860102c24812000018020a0042040e1042102000c9100a21924040000000908401020000000042100409092048028a84101d250c2060018220000420412104010251508203a2a10407092048029260101000c0105841004094943081a9082900d3101201809824060030440e0260901c2080204002102034943081a026090180000006a819240509324818008408180108104
  | 4, 1 => 0x108104a898040341310800006408242080204a4a1840c004244000040082430c020500210206000000068a84101800c0105841084080030041610401024208020484100409513208068a8410190440202
  | 5, 0 => 0x190208004304180000000000000070021820a000000040000002800000020000000c4110080a9a4210041504201a6102403481048000000000000c110384100408000000080084081800c010500210209452008000000003800c0105a80824030920480000000000010510300000002000000140080881001081030021820c000000100060881d304120000192200000000180060881b04c0200a88804040000000c0000002000000060018020a003004140000000515082030018020a0042441800420824248120000210206001044029880900801081040000000800304400008288180081101849924000042441a9a4010000109105
  | 5, 1 => 0x75010480a8a4010000000006849024014c424800008608300000002649904000042040c008488300109100a610a40000300414006088000000001000000000042441a988490053101202a60824014930080800600828000000100188208001004040000003530412010021820c0000001400848830010910500000009093248000064082425082010021220c000000128242100b04c0200a62024034c4248018260100000000048498240150304800000000000000006a60824020000000c0084081800c910300000006000000180060082d444020000000006004204100060880000801040000000600424418000000054440201
  | 5, 2 => 0xc0000000800600828010910500210206000000140000003800000040010820200000010000000300000005849024000030440e980110000105103002122014c10480aa260100800000030008220041100800008408200108104a810a4040000000ea2421009044020080180403493008080084882800000020021220a002004100060881d05082030000000d4c1048040000002d44402020000000c0041440c0000003d3041200a41824080042040c0000001d30412020000000e00000008000000251508203000822000031041000000000000000682a084040041440c008408200000000001922060040440c0060881800c0105
  | 5, 3 => 0x200000010000000380000002a89804040000000c008408200000002a40824000042041000000020000000700210208003044021040102001051030018020a000000180084883000c0101849924000042040c008288180000004a2a104060041440c00860830000000400210206001044000000003000c1100849924000000000a1040102000c91020000000c0000000c0086083540852010021220c000000150a42100000000060021020600000000000000100108103a89084014530080a8a84100c24812000000000e004204110a4210053041200001822010c30081582601000000000200188208004304180060081000c4104
  | 5, 4 => 0x4290840200324400008408080108104a2a104060000001800000010010810400000006000000158260100000c1103a218240000000000004008200108103409004000000000c0000001800c4104000000000021041000000030000000664990400003044000000000800801040000000ec13008000000002800000030018020a00424414000000000000006000000054c104808004008200000007a4a1840c004204069880901304c0200001922060000001000000018010c105a010a402003004150a42100001081010021820a0000001c00600828010510300210206004204100060082c05002020021020800310410008488300101103
  | 5, 5 => 0x1002080041440c0062082001081030000000800000016a26010142080204000000060000001c0062082001081030021820a0030440000848830000000500210208003004140000003000801040021220b4c404804000000280000007a2a104074c10480800620825244020000182206004244010240100000c11030000000a0042040c00000014250820200000006002004118040100800000070000000c0042040c006008080000001000000060000000000600828000000600182200c53108029286103000000010000000e004204129a421000000000400210208004304140084082000000060021220c00420410000000051480200
  | 5, 6 => 0x210207513008060a82100800c910000000003512108040062082001081040021220c0000000c0000000800000070021820c004204100000003424c9200600824020030440e8a8010100000002001882080000001800000028000000200000003512008021040102524c0202a2a1040709304800000000380000000a88804040042441800600828000000284a10402004304180062082000c01050021020909324800008608300109106001822000041440c0064883000c010500212201502148080084883001081040021220a004244180060880000c410400000002000000088220100a1484200a89804040000000a902090000000006
  | 5, 7 => 0x20041440e0a82101400c02010021820c0041440c008408180000003208804000042040c000000080000000a89804034c104800006088000000004002022068521080a028010080000001a808240545300808008488300000001a09884000000000c0084081801051030018020a0041440c0064082000000040000000b4c2148029880901000c0105000000080042440000000031044020280180403092108000000003000c4104001882090130480c0084081d31012020000000c0032441a9842900430c0205a48804000000000800000008010c10600210209513008080020880000c9103841084080042040c000000180000001
  | 5, 8 => 0x208804000000000c00000008010810300000005502148040060880000c91030000000d0820081000000028000000000000008000000000000003304c02000018020a0000000aa264101000c0105000000060000001800000038010510300188206003044000086082d3041201a8980404003104100086083504842000000000685210804006088000109106000000000032440800848800010c105a49804040000000c0064080800c1100002102060030440e9a2010000000007a88804040000000c000000100108103000000080000000c000000180101103a62024040000001000848805244020084100408c5310800008408200108101
  | 5, 9 => 0x20a2060030041682421001044020284902400004244140084082000000068498040b082108129842900540c120000000006004204100084880530412020021820c00000002a264100d24c02020000000c0043041400600810008010400210209402148040064082000c8101609804000000001000840818010810300000003513008040086082800c0105a68804000000001c0000000801091000018020b09324800008488300109101a8182408000000000000002d304120180a004040000001e98209008010810300000008004204100000002800000060021220a00424400822010100000003001002080042040c000000380000003
  | 5, 10 => 0x822014c1048000060080800c4104000000000042040c00608805304120200000000000000180062082000c11030021220081200800000000100109106a8980404004304180084082000c91060021820a842008121264900000c110000210209093048029a4010021484201a6202402411008080000001204802000000000d092048000000001800c41040021820d513008040084882800000040021220c00300414008408200000004000000000000000a922010000000005
  | 6, 0 => 0xa810a402003004080000002800000040000000600000014000000180000006a6880400000184080020880001081040021220a0000000c000000100000004a810a4040000000c000000080000006000000080042040c000000300000004001802054c10480800860828000000382a08402000000180060080000061010000000c0000001800000008000210280a0040200000010000000080108104000000080041440400428808000000400102200c5310800000000300105103a09084040040440400000010010c10500000002004204040000002001091060000000e0000001aa020900800000034090040200000018000000300108104
  | 6, 1 => 0x190200004244140086082800c11000000000c00000000000000280000004000000080043041aa2201000000000600000006000384080000001d44c82020018820400000016028010100000003000000060000001800000028004110100000000000000140000003000000064290840400430418000000280101102000000020000001aa260101000061010000000c0000000c0000000800c01050000000f51100804000908120480200000802020041440c0000001800000060000000800000010008608280000006000000040010040800800808000000300180204000000190240100800021020001c200003004040084081d44c8201
  | 6, 2 => 0x400000010000000300085102000000080000000c0000003000000050021220c000000140000001000000060000000c00210404000000180108103a48804000000000400000020000000400004200c93208000000000000000040000000d4c214802982090080109105001902080000001c00608800000000200188208000000180082881800c9100a810a404004104080007080000000050000000e0042040c0000001d44c82010010220000048404000000200000002000042000000000c0000002800000030000000a000384080000000800000060001c2000041440c0000001800000050000000c000284080000002544c0202
  | 6, 3 => 0xa608240000000018000908100000005000242040000000c0000001001051030021220a00200401926410000108104a4082402000000180000000000c1100000000060043041800400820000000300000008000184000000003800000040008220000000000000000080109100429084020041440800000018000000400024200003104000000001801081040000000600424414000000080000003001882000000000c0009080001091000018a200004244190240100000851000000000200000008000000200000007000000000000000000428800000000100000006000000180000000000000070000000e00008408000000180000001
  | 6, 4 => 0x21220c002004000003080000061020001c20148104804000000180000003000000094c10480400000018010c106a60824030931080000000028010810300000000000000100000002001051020021020200048408000000300081100000000060031040400208800000000100210206000184018a62100000c01010000000c00100408000000300000004000000000000000000030810000000300180202000000180000003800000050000000400000000000000380006100000000060000001c000308080000006000000040000000c0000002000000000000000a003004019264100000000020000000600000010000000180000007
  | 6, 5 => 0x600000010000000180000002000000070942080800000028000a102001082020000001000000028010910000210206003144000000002d31012020000000c000000150a42100800000060010a2000042040c0000002000401020000000a003044000000002801001020000000a000000000000003000121010000000cc531080000608800000000042908404000000100000001d44842010000000000200408000000180000003000000060000000d0240101001091020000000e000000080086082d344020000000006004304180000003800c1103001882094810480000000020000a1010000000800000012982090000000005
  | 6, 6 => 0xa00000000000000200109100a89804040000000c00000028000000500000004004204100000003d2041200000000080000001000000028000000100000000000000100001081000c1103000000020000001c00600800000000600210206004244140020080000000040000000a00424400004008080000002000000060000001400840820000e10200082202000000100064880534402000000000c0000000c000000300109106a6082404000000100000003801081040000000b412108000064880000000040020a2060042440000000000000000600082204002144040000001800000036298840000048400000000300000004
  | 6, 7 => 0xc200004304180000000000000070000000600320408008288180000004000000000002840000848800010810300000000004204100000002800000070000000a00424418000000280000002000000080031041000000010000000400200204000000180000000000000020000000c00000018000000380109106000242030541080800000020000000000000008001044000084082000000040000000a00000014000000380000001002102060000001aa22010100000006001802020001840400000000000a10000000005412108010a421000000000400000006000000180000001540412020008220149430808000000200000006
  | 6, 8 => 0x212201481048080000000000000060021820c003004080001081000061000000000e004204100000002800000040000000600000004000108000000001000000060000000400000030000000700000006004104040000003001051030018020ac020080400000018010c1060021220a002104100000001801091020000000a0000000c008408200000006000042040000001c000000000000004000042040000000c0020880540852010021820200430414000000180109100a8880404004204100000002800000040000000c0000001000000000000000700000004000000100000000000021000010820000008400000508000000005
  | 6, 9 => 0x192201094208040000003800000050001c2000000001c0060880531012010001c200002044080000002d15002020021220a0000000c00000030010810100004204000000180000000000000030001c202004044080064880000411000000000c000000140000001000000050000000c000000140060880000000030000000c0000001c0000003000c91000000420400210410000000180000000000000060000000c0084883000401020000000a000000080000000d04842020018820200000018000000290440201000000060000001c00600800000000400000008000000040084082000000030000000a00000018000108000000000
  | 6, 10 => 0xa000484080064080000000040000000c00000004006408080000006000802040000000000648800010c10500000002000000100000002000000000000000400038402984290080041102000000000010440400000029044020000014205402148040000003800121020000000a000000000000003000851020018220000000018008408180000004002102060000001c000000180000003a68804000030440000000018010910600190200000000100000002000000070000000a000000100000001000121020000000c0000000c000000180006100002102080000001c0000003000000050000c20345200800008488300104101
  | 6, 11 => 0x21820a0000000800848800010110300100208003104000000001800c91000000000c0000001c0000002800061010020a206000000100000002800c4100000000060042441a9840900c1504201002122000000001800050808010810300208204000184080000002000c01010021220200000018000000300000005a020a40200000018006288000000000001922000000001800000020000000400210208003004040064880000000000000000e0000000c004008000085100000000080000000c00000000010910000000008812008000040080000061020000000741210804008488000000003a80824034c404808000000000000002
  | 6, 12 => 0xc2000041440c0000001800000030000000685210804000000280000005000000055130080400000020010910100000006000000140042082544842020000000a0042040800620810000000500000008000000140007080800021010000000a004304140000001800000040000000b5010480800000008000000500000003453008080000001d44402010000000e411008000000003000000030000000e00324400000000080000000002022020000001d0240100000000000018820200104400000000200000002000142040042040c0042880544842010000000a000000100000000800000030000000600424400006008100000006
  | 6, 13 => 0x210206001004000082080800c5100000000060042441400840818000000200000006000000140000001800c91000018020a0000000ea220101000000030010a20400008400006408000000006000000020000000c0000001800061000000000800424400000000280000003000142020000000c0000002800c01010020a2074d2108000000001000000040000000600324400000000300105101a090840200000008008488280000003000000000000000c00000038010c106000822040000000c00848828000610100000006000000100000003000000010001c200004144080000003000c010100004204000000180000003c1504202
  | 6, 14 => 0x2122014810480000808808000000300208204000000040020081000061010000000400100400008488000000004000000080000000c0000002000000040021220c0032440c0000001800c01020000000c0032440c00000000000000320880404000000100062880001081040000000a001044080000003000000050000000e0000001400000004050020100218204000000180000000a04802020000000e0000000c0084880000851000000000c0000000c008008080085100000242020041440c0000001800000030000000e0000001c006088000000006000000020000000c0000002001001020000000c00000010000000300109100
  | 6, 15 => 0x6411008000000001d44c020100000000000000140005080000000030000000c0000000c000000200000004a4082400004244000000001800000000000000c0000000c00000020000210000000001502148098260100000000030000000a00008400000000300000006000000000002840000840808000000300000001014008040009081000000060000000000000014000000000000005a899040400420410000000200000001002122000002840400000028000000300080204000000140000002800000040020a20600424400006088000000006a810a4020000001c0064082000000020010220400424400000000380040100
  | 6, 16 => 0x4003144000084880425082010020a2060010440000000030000000600102202000000180000002000000030000000a0000001c008408180000004000042000000001800000018010510100000002000000140000001800000040010a202000000180084880000000000000c20000000000000000280000003002102080000000c000000300012100002022040000001c82201008000000300082200002004100000001800000000000000c000000180086082d30852000020a2040002840000000020000000200000000000000140000001d40852010000000c003104080040082000c4104001802034c404809024010080000001
  | 6, 17 => 0xc00000000006008000000006000000080000000800000000000000600000008000000040064880000061000000000600000018008408180000006000000020000001400010800000000500188209481048080000000000000060000000d49300808000000380000000000000080000001c0000002000000000021020600000018008488280002101001822000000000c000000300000004000000020040440400030800000000200212200004244180000003800c110000210208003104080062880000000050000000a004244000000002000000000000000000214400008008100000007001082000000000c000000200000004
  | 6, 18 => 0x1922060000001800000018000000200000006000000100082881800c010000180200000000180007080000121000000000a0001840800000020000000500000008004244000001080000c410400182209054108040000000000000040000000c000000180042880000000010000000800000008004088000006102000000080000000c000000180000000000142034c10480400000038000210000000006003004040084081801001010000c2040000001c0000002000000010001c202000484040000003000000040000000c0000000c00000030000210200100208812008040000001800000040021820a00000010008288180000000
  | 6, 19 => 0x8000000000000003000c91030000000c0000000c0084880000411000000000a00300400000000180105103000042000000000c00000008000a1000000c204004244029820900800000070000000148104804000000200000005000000020000001c0000000800c11000000c20000000014008488280109100a8880402000000100084882800000050018020a000000190a42100800000030010a2000000001c0000003000c9100a898040200000018006008080000005000242000000001c000000380105103000000080000000c00000018000210200000006000284000082880800841000000000200048408000000280002101
  | 6, 20 => 0xc000000300000006609804000021041000608818010c1060021220000000018008608280000006001902020043040800000030000a10100024204000000180000001000000030000000c0042040c0000003b004120142908400000000140001080000121010010020000000010000000200000000001822000000000c0000003800000070000c2000000001ea2601008000e100000000020000001000000030000000300000009003008040003080001091000000000e002044000000001800000050000000600000018008488300000005208804000030040400000008000000300182206000000100000002a1484202
  | 6, 21 => 0xa000000180084883000000040021220a0000001c000000280000006208804040000001800620820000000700000006000000180062880000000040000000e00028400000000180105102000000060030040400400820000000600210206000000180000003000021000000000e000000100060880000c5100a40824020000001698429000010810400004202000484080000003800000040020820200420410000000200041100000000080041440800000038010810400000009014008040040082000000040000000e0000000400840818000e10000000002000000140000000800841040000000600048408006088190440200
  | 6, 22 => 0x84a10402004244000007080000c41020000000e00000012988090080000005000822000002840000000018000000300004200000000080001081000000010020a20600104400000000280000003208804040000000400600808000000300000008004244000000003000000060000000a00000010000000200000002001802000000000c000308153484200000822040040040800000028000000300000002004244000060082800c01020000000a0000000c000000200000003000000080041440c0000002001091000000000c0000001800428800000000400082202004004080000002214842000000000800000010000000300000004
  | 6, 23 => 0x10a2040042440400000030000000000000006000000100042080d348420000000006000000180000000001091000000420000000010000000180109100002102080000001400000020000000500000006000000140000002c2508202000000060000001400608818000000300210208000000140086081000000030000000c000000100005080801081030000000a004304161264900000c0102001822074d21080000848800000e102000142000000000c0000002800000040000000e00000004000000300000004000000094c1048080000000000000060000000600204400000000100000004a49884000000001000000008000a101
  | 6, 24 => 0xc0000000c000000080000003000822000000000c000000300000005000000020004840800828818010910582a08402000000140000002000000030000000c00000005826010000000007000000020000001aa260100800000052088040000000008000000080000003000000044110080400000020000e1020000000a0000001c000000100002101000000060004840800090810001210100000002001004059264100001081010000000a00000000006088054041201000000060000840000808810000000784a104020000000400000038000000000188204003004140000001d31012010000000e0000001d0a4210100000003
  | 6, 25 => 0x200300400000000100000006000000080000001800000008000000400000006000000180000001304c020000000008000000040060880000000060000000400000014000000200000004000000000000000c000000180000004000000014c104800000000354484202a88804020001840400000038000610200000008000000080000001001041020021220150104804000708041504202a610a4000000000a9880900800000010000c20200424400006088180000003000000074c10480400000018000000400000008003044000060880000c910000000008003204100084082000841010021020600214400000000180000006
  | 6, 26 => 0x19020041100804000000380000007000000060000001c0060081000000060000000c0000001c0000003800061020000000a003004040000002800000040000000400000018000000354085201000000080043040400848830010c10500000008004244000000002530852000000000c000484000000001504842010000000e0041440c00050808000000000000000001044000003080001081030000000e00000000000000000085101000000060000000c0000002000c11030010020000000010008488000006102629884000000000c0000003000c51000000000d51300804000000200000007a899040200000010006488000000001
  | 6, 27 => 0x6000000100003081000000040000000a0000001400000034248120000000006000000040040080000c0101001882090140080800000010000a100000000094121080000000008000e102002122000000001000000030000000300000008000000100082881800000030000000e000000080000002800000040000000c0000000c000308000000005000000060000000c000000200006100000822000020440000000028000000700000004000000100000001000000060021220a0000000c00000028000000300000006000000000000002000000050000000000000016984290000000003a688040000000008000000100084100
  | 6, 28 => 0xa000000180000002001001010000000a00210400000000280000001000000080000000c00428800004110000218204000000180000003800c0105001822000001840800000030010810400000000000384000001080000801000000000a0030041400600810000000400182200001004080000003000000070000000e000000100000000540852020000000c0042040c000000180081100000000020000001c0000002000811010000c2000000001000010808000000400000000000184080084082000c11000000000a0000000c0000002000061000000000c003044000000003000000030000000600000010822010100000005
  | 6, 29 => 0xa62024020000001c0000003800000030000000600000010000000000000007000822000010040298209010000000600180202000084080000003800000020000000e000000100000002800851000000000e00000014000000200000005429084000000000c0060880000c1100000000000000001800428800000000700000004000000100000000000c41040000000c00000018000000200000004a89084020000000c0000002d0484200000802040000001400000030000000700218204000000000000000800000030010a2000000001c006488000000005001822000000001c0000003000000060021220000420410000000000000005
  | 6, 30 => 0x80042440400000038010c1050000000c0000001800000030000a10042908402000000140000002000121010000000c000000000000002000000010000000885210800000000080000003000000080000000c000000200108104001822000000000c00030800000000700000008000000080007080800000040010a20000000016888490100000004000000080042440000600828000a1010000000c0000000c00000018000000400192200000000100040880000000050021820c000000100000002800000030000000c0010040000000038000000300188202003044000003080800000040021820c0000000c000508100000006
  | 6, 31 => 0xc8521080000000030000a10000000006003044000001080530412000000420400018408000000280000004
  | 7, 0 => 0xa001004040000001000021020000000e00000014000000000084102000000000000000c00840810000000000212202000000100000000800000030000000a0000001400000030000e1000001420200000018000000300000003000000000000001000030800008510000000004000000000000002800000060000000000214404000000300085100000000040000001000000000000000200000006004304040000001800000000000000a0000001000000008010410200000000000000100000003000c810000000000000000100000001000000040010220000008400002008000000004000802020010440400000030010c102
  | 7, 1 => 0xe0000000800000028000000300014202000000080000002800000050000000000104400006208100000004000000080000000c0060080800000000000000a00000010000708080002101000802040031440000000018000610200000008003004000000003000000000000000a000000100080880801091000000000a0042440800000008000e100001882020000001800000018000000300000006000000140042881000000030000000800038400000000100000004000142020000000c0000002000000040000000a000000000060080800c51000000000c000000100000000800000050000000600000014000000180081102
  | 7, 2 => 0xc0000001400030810000000400000000002044040000000001041010000420200048400008408080080101000000080000001000000008000610100000000000000080082881000021000000c2020000000c000000180000006000000060000001000000020000000300024202000000000003080000000010000000a00000018000000100000004000000000021440400000018004110000024204000384040084880000000000000000c0000001400608800000000300000000004044040060080000000000000000e0000000c000708100000005001022020000001000010808000000400000000000000000000002000c5100
  | 7, 3 => 0x1c2040000000c00000008000000400000008000000040000002000000050010a2000000001800640808000000500188204000000100000002000000000010a2040000000c000000200000005000000080000001400420800000000100024200000000140000002800000060000000800300408000308100000005000000020000000c00408810000000300004204000000040000002800000050000000000000010000000200000000000000040000000c0000000800851010000c20000000010000000380000004000822040000001c0042881000000040000000a004304040000002800000030001420200400408000000300000003
  | 7, 4 => 0x142000000001400800808010110100000008000284040062080800000000000000c000184000000001000000030000000a000084040009081000000040018220000000008000000000000000000000020000001c00000018000000300000002000000000005081000000040000000a003004040000002800000000020a202000000140000002800000000000000e0000001c006208100000006000000060000000000000018004010100000006002104000000000000061000000000600028404000000180000003000000060000001000000028010910100000008000000000000000000841000002420200018400000000180041101
  | 7, 5 => 0x1000000000000000300208202002104040000001800000040000000c0000000c00000000000610000000004000000180040080800000050000000a0000001000090810000000400014200000184080000001800411020000000a00000000000000000000006000000000000000c008008100000005000242020000001000000038000000600024200000000040000002000021000000000c000000000001080800000050000000800000000000000200000005000000060000000c00050808010510200000002001044040000000800841020000c204000000100007080800000030000000c00000008000000080006100
  | 7, 6 => 0x400000018000000000000007000000060000001400640808000000000108202000000180000002000000010000000a000000100000002000000030000000400000014000000000000000000142040000000400608800000610100000008003104000000000000851010000000c0000000c000000380000004001002000000000c0000000000801010000000a000000000000000000000020020820400430408000000200000001000000060000000c0000001800000060000000000008400000000200000004000000060000000c00840808000e10000000008000000000000000000000040000000a00048404000308080000002
  | 7, 7 => 0x2420000300408000000180000002000042000000000800000018000000500192200004244040000002000000040020a20200018400000000080000007000000060030040800000008000000400000008000184040000000000000050000000800424408000000200000004001902020000001800000000000a1000000000800000010000000280012101000802020000001c0000003800000020000000c0000001400000020000000300000006000000140000002800121000000000a0042440400640810000000000100200000000100000000000000030000000a00000004000000280002102000000080000000c0000001000c1100
  | 7, 8 => 0xa003104040000002800401000000c20200048404000000080000004000142000000000800860810000a101000000080000000c0000003000000040000000e0000001000000008000e1000000000c00000014000000000000004000000080000001400600808000000000000008000000000000001800000040020a202000284080000003000000050000c2000000001400000000000000400000006000000140000002800000030000000a00000008000308000006102001002040040040400070810000a101000000000000001400010808000000000000002004044080020080000000050018820400000018000000380000004
  | 7, 9 => 0x2044000000000000000040000420000000000000508000000005000000060020440400010800000000000004202001004080000002000000030019020000000018000000180108101000000000000001800428808000a10000000006000000000000000000000030000000400000010000000180000003002102040000000000000020000000100014200000000140064081000c01010020820200204404000000200002101000000020000000c0000000800061020000000e0000000c0000002000c410000210202000384040000001800000010000000800000004000000200000003000000080000000c000000280000005
  | 7, 10 => 0x8002004000000001800000040020a2020000001c00050810001210200080202000000040000002000811000000000e000084000000002800000030000000a000384080000002000061000000000e000000080000000800000040000000a0010040000050810000e1000000000a0000000c00808810000000300188204000484040064880000000050000000800000018000000300000005000000080000001800010800008510000108202000000100000002800000050010a20200000014006008100000000000000080000000400000018000a1000000c202000000140000000800000000000000800214408000000080101101
  | 7, 11 => 0x180000003000811020000000a000284040000000800021020000000400018408000000000000002000000060000001400000030000000300188200000000040000002000000000018a20000000014002088080000003002182020000000c00000020010510100100200000000100000001800000000000000a000000000080080800021020001c200000000140000001800000040000000600000008000000000000005000000060041440800000038000e10000000004002144000000002000c4100000000080001840400000028000e10000000008000484040000001800000000000000400000014000000300006101
  | 7, 12 => 0x10a20000000010000000180000000000000040000001400050808000000200000004000000100084880000021010000000a00000010000000000000004000000080010040000000030000000400208204002044000001080000c4100000000000000001000000020000000400192200000000100040081000000040000000c00000000000308080000001000000000000000c0001080800000030000000a0000001c00000000000000000082200002144080000000000000010000000c0004840800208808000000300000006000000180000003000c0100000000000000001c0000002801001010021220000000014006208000000003
  | 7, 13 => 0xc00000004000000280000003000000080003840000000028000000300000006000000000042081000000010000000000000014006408100000001000802040000000000000028000000000000004000000080000000000000050001c20200000014000000200000003001082020002840800000038000a10000000006000000180000002800000030000000c0000001c004008080000000000042040000001000620808000000300000002000000040001080800000040000000c003244000000001800000010000000000000010002008000000004000000060000001400208800000000600180202000000140000000000c9100
  | 7, 14 => 0x80001840400000030000000100218202000484080000002000c0100000000060000000c00000000008110000180202004244000082080800c8101000042000000001800030808000000000000006000184080000002000c81000000000a0020040400000018010510100000008000000140000001800000020000000e0000001000000008000000100000000000000040000001800000010018a2000000000c0000002000000030000000e00018404000508000040102001082000000000c0000002800121010000000e0000000400000018004110200024202000000180084881000000050000000800000000000508000002102
  | 7, 15 => 0x1082000021440000640800000a1020000000a0000001400000028000000700000006001044000000000800000070020020200018400000000180000004
  | 8, 0 => 0x200000008000000000000000000000000000000400000000000000200000000000000000000000800000020000000200000004000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 93
  | 5 => 289
  | 6 => 659
  | 7 => 371
  | 8 => 29
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 2
  | 4 => 85
  | 5 => 688
  | 6 => 1996
  | 7 => 976
  | 8 => 16
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 307, 9, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 72 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 84 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_84 : ∀ i, 84 ≤ i → i < 96 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_96 : ∀ i, 96 ≤ i → i < 108 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_108 : ∀ i, 108 ≤ i → i < 120 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_120 : ∀ i, 120 ≤ i → i < 132 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 144 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_144 : ∀ i, 144 ≤ i → i < 156 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_156 : ∀ i, 156 ≤ i → i < 168 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 180 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_180 : ∀ i, 180 ≤ i → i < 192 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_192 : ∀ i, 192 ≤ i → i < 204 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 216 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 228 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 240 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 252 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 264 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 276 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 288 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 300 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 307 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 300 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 307 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)))) (range_split (range_split (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180)) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))) (range_split (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 tagChecked_300)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 18 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_84 : ∀ i, 84 ≤ i → i < 93 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 93 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 289 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 289 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split z5_108 (range_split z5_120 z5_132)))) (range_split (range_split (range_split z5_144 (range_split z5_156 z5_168)) (range_split z5_180 (range_split z5_192 z5_204))) (range_split (range_split z5_216 (range_split z5_228 z5_240)) (range_split (range_split z5_252 z5_264) (range_split z5_276 z5_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_648 : ∀ i, 648 ≤ i → i < 659 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 648 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 659 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312))))) (range_split (range_split (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split (range_split z6_360 z6_372) (range_split z6_384 z6_396))) (range_split (range_split z6_408 (range_split z6_420 z6_432)) (range_split (range_split z6_444 z6_456) (range_split z6_468 z6_480)))) (range_split (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split (range_split z6_528 z6_540) (range_split z6_552 z6_564))) (range_split (range_split z6_576 (range_split z6_588 z6_600)) (range_split (range_split z6_612 z6_624) (range_split z6_636 z6_648))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_360 : ∀ i, 360 ≤ i → i < 371 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 11 360 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 371 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split (range_split z7_180 z7_192) (range_split z7_204 z7_216)) (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264))) (range_split (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312)) (range_split (range_split z7_324 z7_336) (range_split z7_348 z7_360)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 29 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 5 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 10 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 10 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 10 :=
  dat.lower 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction23
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eac0eae0eac0eee0eac0e8e0e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 9, 73)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (317524098861467636644062225697725278400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, Top.dom.testBit r.val = true →
    Top.roots.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    Top.goal.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ Top.roots, Avail mask256 Top.roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates Top.roots hfan 0 Top.roots Top.roots rfl hsup0
  set out := (execN C.gates Top.roots).getD C.output 0
  have hout : out &&& Top.dom = Top.goal &&& Top.dom := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : Top.dom.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Top.dom < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates Top.roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates Top.roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates Top.roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates Top.roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : Top.dom &&& mask256 = Top.dom := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& Top.dom = Top.goal &&& Top.dom := by
    rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63, hout]
  have hncT : ¬ IsConst Top.dom Top.goal := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst Top.dom (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail Top.dom Top.roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach Top.dom Top.roots 0 Top.roots from rfl) hwsD
  have hL := Top.lower q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.L_meta_115433

theorem PEqualNP.Outside.L_meta_115433 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524098861467636644062225697725278400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524098861467636644062225697725278400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524098861467636644062225697725278400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524098861467636644062225697725278400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115433.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
