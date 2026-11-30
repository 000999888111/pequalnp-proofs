import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114773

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
def dom : Nat := 0x2200220022002200
def goal : Nat := 0x2200200020000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 29), (13, 45), (25, 29), (25, 57), (41, 45), (41, 57), (9, 29), (9, 45), (9, 57), (13, 61), (25, 61), (41, 61),
  (9, 61)]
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
def dom : Nat := 0xaa00aa00aa00aa00
def goal : Nat := 0xaa00a800a8008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9799982325021313024, 9, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0x2222222222222222
def goal : Nat := 0x2200200020000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(2449995581255328256, 21, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0x3300330033003300
def goal : Nat := 0x2200200020000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f000000000
def goal : Nat := 0xe08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe0800000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(264913582817280, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xe8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0000000000000f0f000000000
def goal : Nat := 0xe0c0000000000000e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824342769790856724480, 38, 102)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xea00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800e800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30),
  (28, 29), (28, 30), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (8, 11), (8, 14), (8, 15), (8, 27), (8, 29), (8, 30), (8, 43), (8, 45), (8, 46), (8, 57),
  (8, 59), (8, 61), (8, 62), (9, 63), (10, 63), (12, 63), (13, 63), (25, 63), (26, 63), (28, 63), (41, 63), (42, 63),
  (44, 63), (56, 63), (58, 63), (60, 63), (8, 63)]
def dictW : Nat → Nat
  | 0 => 0x5f005f005f005f00550055005500550033003300330033000f000f000f000f000a000a000a000a0003000300030003000000ff000000ff0000000000ff00ff00
  | 1 => 0xcc00cc00cc00cc00aa00aa00aa00aa00aa00aa0088008800aa00aa0000000000aa008800aa008800aa000000aa000000a800a800a800a800a000a000a000a000
  | 2 => 0xff00cc00ff00cc00ff000000ff000000fc00fc00fc00fc00f000f000f000f000ee00ee00cc00cc00ee00cc00ee00cc00ec00ec00ec00ec00cf00cf00cf00cf00
  | 3 => 0xff00ff00cc00cc00ff00ff0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x24400000e1c0c923fff0870e0638ffff83f80ff03ffffc003fff
  | 1 => 0xffdffffffffc7fecdfffff8f03b6ddfffe73e7f36d9fffce7cf87
  | 2 => 0x400000001c000200000000e0000800000000e00040000000070
  | 3 => 0x248800063060301320000070fc40800000038000040000001c000
  | 4 => 0x268800063e60312640003183e1892a00018c18ed6d9fffce7cf87
  | 5 => 0x75c8001f31fc338e0000f80fe01b6e0007bc78fc9260003183078
  | 6 => 0x1fa20007ff980cfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc9231a341800020008408000000e383d80be00000fc003dbf
  | 1 => 0x2ed77bb7478001122a50a03000054825326c00001924634683
  | 2 => 0xfffdcbab1abd9fffee185845e83fff66ea95abe7fffa251089170
  | 3 => 0xfffeadf6b364ffffeedd5af5fcffff766ad78da7fffbb016bc240
  | 4 => 0xfffffdffff76ffffff7ffddfefffffefffbdfbfffffddbef76e9f
  | 5 => 0xffffefffbbfdfffffe38f84fe83fffefffbdfbfffffe6db9cb97c
  | 6 => 0x3fffff7fffddbffffff03ffc240
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x526b3b52694c522b4
  | 4, 0 => 0x317a45ca0cd24e4c569272da8f6a14147b5498a3d495
  | 5, 0 => 0xc5a917b9b16a3dc96c5a8f711818b3dc45c5a8f70d818bd1e650628e2854187b8815051ee501716a3dc76c5a8f709818b50c55062cf311717a3dc46b568f731b16a41ee6062ef7114147b8205b51ee611816a39855059ee611419a3dca505a8f301416a4dee5062ce291717a3dc8605a8f735419a3dc15
  | 6, 0 => 0xc5a8f711818b51c55062cf711418b51ee5c5a8f721818a3dc15062d4799418bd1ee5c5ab47b9816a3dcc5
  | 7, 0 => 0x18b51ee5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x44057ab71e57a35f1283ac60
  | 4, 0 => 0xc445f783b196ad877013593c5ae9a5484c7a0bd440d4c2ae
  | 5, 0 => 0xfa07c586f892109df575fb24ef9d3fa7d53c3828a8acd504a24408d09cf11c0c9c0d6598947dae3a79632db86f11afa969bec2e5667b1b86653de29e63a6631460a260095fa7ae9a49020ab6487c3bfd43294f393ceebaba2c7555732b8993dd27073aae26b47e9d043759c3008903bc
  | 6, 0 => 0xf575fb24f4f02c6bef9d3fa7bd863164b5af5e3b6ada0dc937a7b4a22e8b51c611b1d30c111240f6
  | 7, 0 => 0xbd863164
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x7993668e67e8ed066298dff33d866f783357666320c0494c
  | 4, 0 => 0xd9f34c24d87d973bc91cd398c8231ee1bd863164b748e806af553491addf7fa888e6bc417e439a39753c7a2571cbf787585d9bec5720f13a4529693c2e8b51c62b8993dd23cc154915432740111240f6043759c3031bfa9100abc339
  | 5, 0 => 0x82b6f36e82b0e4b3817555c2799e108970d588c36afccd466ada0dc9690b33296876236965f54ccd54b19596525e3491513528164e5492e94cb61c184a23b6564a1161e446e1f1ba3f526f613c61d33e3a28f92837a7b4a2373884c63708b71936b5e36136a69c843506135034e40dbb33caf5472fbb99262e8b51c62caaa58628f029a6263be06a25b07738246c7844233b8797222b479d2161480520c24a7c1ab7506d1a50533c1a233d3e17c0dcb615f54c8412ff09ea12f49e3a11b1d30c113c73d9111240f60f7641450df16c140db84c7d0cbc3b320c73ae980b269b230a9335b70a4cc468093b6dcd03dcd0a101d66a9f00e99d8800accc0e003aa911
  | 5, 1 => 0xfacbd459f7761527f4f02c6bf19d59aaeb3095d5e3ac7534d91e95f4d54a6bd3d499c70bc43a47b9c41f6d37bd863164bb168246b5af5e3bb36757e2b03bb6a5a7e848aea5391630a255d8819bb71ad09a402b399947a4069864480f96347a7b95a8b2538fe47d268b285da08570ae338347a8b8
  | 6, 0 => 0xe3ac7534d91e95f4b36757e29bb71ad09947a4068fe47d264a1161e43a28f92836b5e3612fbb9926263be06a1a233d3e12ff09ea0df16c140b269b23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x1022090030080201609024010530080e006290120040201
  | 4, 0 => 0x1004040020080800c0105000000000000000200629020004110000082200003044020a60101800c010100102200002004040060880000c010100000002000000100062881000c110000000000000000140000000800c1100
  | 5, 0 => 0x20000000800628818000000000000000000000000000001000c51040008220000000004000000080000001000000060000000c000000080081100000000020030040800600818004010100000002000000000000000000000020000000400000014000000280000002001002020000000000000008000000000180208000000080000002000000010000000400000008000000000000002000000000000000c00000000000000300000006000000100000000000000010000000400000000000000180000002001802020000000400000000000000000180206003144100000000000000000000000a00000004000000180000004
  | 5, 1 => 0x200000004000000080000004000000000000000000000000000000000000002000000040000000000000010000000000000004006288200000001000000080000000c00000008008110000000008000000040000001800000020000000000204400004008080000000
  | 6, 0 => 0x100000002000000100000000800000010000000a000000080000001000000020000000000000014000000180000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 28
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 6
  | 4 => 23
  | 5 => 93
  | 6 => 15
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 26, 5, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 26 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 26 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff00000000
def goal : Nat := 0xe88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(264913582817280, 41, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00000000000000000000000000
def goal : Nat := 0xe800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110), (104, 107), (104, 109), (104, 110), (105, 111), (106, 111), (108, 111),
  (104, 111)]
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff0000000000
def goal : Nat := 0xe80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xe8c8000000000000e88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 102), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45),
  (44, 46), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109),
  (108, 110), (32, 35), (32, 39), (32, 43), (32, 45), (32, 46), (32, 99), (32, 102), (32, 103), (32, 107), (32, 109), (32, 110),
  (33, 111), (34, 111), (37, 111), (38, 111), (41, 111), (42, 111), (44, 111), (97, 111), (98, 111), (100, 111), (101, 111), (105, 111),
  (106, 111), (108, 111), (32, 111)]
def dictW : Nat → Nat
  | 0 => 0xeeee000000000000eeee00000000ee00000000000000ee0000000000e0e0000000000000e0e000000000cccc000000000000cccc00000000aaaa000000000000aaaa00000000888800000000000088880000000055550000000000005555000000003333000000000000333300000000
  | 1 => 0xffff000000000000000000000000ff00000000000000ff0000000000f0f0000000000000f0f000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x192a0003c431a00000000000039b57fff0ef396ed5fff9f398d
  | 1 => 0x3b7e000fdcffe60c0001e01e0020600003003e112a00060c672
  | 2 => 0xfe00007ff8001c38000fc0fc0264c00187187c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeebd7cd73ffffcd38a98a5c000450a0ca300000410940908
  | 1 => 0xfffffffffffffffff8e7f07ea3fffedaebcebe7fffbef6bf6f7
  | 2 => 0x1fffff07ff8103ffff1cfe0fd47fffdb5d79d7c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9524
  | 4, 0 => 0xa86435a95435a98725
  | 5, 0 => 0xa984326a9843160a983050a98415a984306a987436
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xa49d094
  | 4, 0 => 0xc6cd7912a330dc3f72df490e
  | 5, 0 => 0xfb0574e2d0b0b48dbc240d9c2b9cbaf726fe6cc30bc654b9
  | 6, 0 => 0x83fe27d0
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xad7242e58d01395383fe27d0820f7400558929273db8ac932066fef2
  | 5, 0 => 0xfa01e9bff3c50d6df2cf6d4eea01748cd94860fad6c05e1ad63c30c2cc2abe0db679876eb65c827a9c5e223b86bbc8a98696e2f183fe27d07fc15a0574c38ae763d8824560eff6034daedf9146ed4d7146490da23f8b05f73b3ae329262300e6256fa0c423dc17831e266529094c6c0409466efb08d2d88e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3489
  | 5, 0 => 0x40237405c713871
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
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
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
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xea880000e8880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xea88e88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaa88a888a8888888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9838263505978427528, 1, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0x3333333333333333
def goal : Nat := 0x2200200020000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(2459565876494606882, 28, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe080e080e080c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361376567555522560, 13, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xe8880000c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(264913582878960, 10, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffff
def goal : Nat := 0xe888c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction22.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xea88e888e888c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45),
  (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29),
  (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46),
  (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (53, 55), (53, 61), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (0, 3), (0, 7), (0, 11), (0, 14), (0, 15), (0, 19), (0, 23), (0, 27), (0, 29), (0, 30),
  (0, 35), (0, 39), (0, 43), (0, 45), (0, 46), (0, 51), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (1, 63),
  (2, 63), (5, 63), (6, 63), (9, 63), (10, 63), (12, 63), (13, 63), (17, 63), (18, 63), (21, 63), (22, 63), (25, 63),
  (26, 63), (28, 63), (33, 63), (34, 63), (37, 63), (38, 63), (41, 63), (42, 63), (44, 63), (49, 63), (50, 63), (53, 63),
  (54, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x11111111333333330f0f0f0f0f0f0f0f05ff05ff05ff05ff030303033333333300ff00ff00ff00ff0000ffff0000ffff000033333333333300000000ffffffff
  | 1 => 0x22222222222222222222222200000000222200002222000020202020202020201f1f1f1f1f1f1f1f131313131313131311ff11ff11ff11ff1111333311113333
  | 2 => 0x55555555ffffffff5555555577777777555555555555555533333333333333333333333300000000333300003333000032323232323232323030303030303030
  | 3 => 0x8888888888888888808080808080808077777777555555555f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a57575757575757575555ffff5555ffff5555777755557777
  | 4 => 0xa0a0a0a080808080a0a0a0a000000000a0a08080a0a08080a0a00000a0a00000a000a000a000a0008f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8888aaaa8888aaaa
  | 5 => 0xaa00aa0088008800aa00aa0000000000aa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a8a88888a8a88888a888a888a888a888a0a0a0a0a0a0a0a0
  | 6 => 0xaaaa888800000000aaaa0000aaaa0000aaa00000aaa00000aa88aa88aa88aa88aa88aa8888888888aa888888aa888888aa880000aa880000aa00aa00aa00aa00
  | 7 => 0xaaaaaaaaaaaa0000aaaaaaaaa8a88888aaaaaaaaa0a08080aaaaaaaa88888888aaaaaaaa00000000aaaaa8a8aaaa8888aaaa8888aaaa8888aaaa888888888888
  | 8 => 0xc0c0c0c0c0c0c0c0afafafafafafafafafafafaf0f0f0f0fafafafaf00000000afaf0f0fafaf0f0faaff00ffaaff00ffaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888
  | 9 => 0xcfcf0f0fcfcf0f0fccccffffccccffffccccccccffffffffcccccccccccccccccccccccc00000000cccc0000cccc0000c8c8c8c8c8c8c8c8c800c800c800c800
  | 10 => 0xe0e0c0c0e0e0c0c0e000e000e000e000dfdfdfdfdfdfdfdfdddddddddddddddddddddddd55555555d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcf
  | 11 => 0xeaeaeaeac0c0c0c0eaeac0c0eaeac0c0eac0eac0c0c0c0c0ea00ea00c000c000e888e888e888e888e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0e0e000000000
  | 12 => 0xee00ee0000000000ee00e000ee00e000ee00cc00ee00cc00ee00aa00cc000000ee000000ee000000ececececececececececececa0a0a0a0eccceccceccceccc
  | 13 => 0xeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceeccccccee88ee8888888888ee00ee00ee00ee00ee00ee00e000e000ee00ee00cc00cc00
  | 14 => 0xf0a0f000f0a0f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeee00000000eeeecccceeeecccceeeecccc00000000eeeeaaaacccc0000
  | 15 => 0xf0f0f0f0a0a00000f0f0f0f000000000f0f0e000f0f0e000f0f0c0c0c0c0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f080f080f0a0f0a0f000f000
  | 16 => 0xf800f800f800f800f5f5f5f5f5f5f5f5f5f55555f5f55555f3f3f0f033330000f3f33333f0f00000f1fff1fff1fff1fff0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 17 => 0xfa00e000f000c000fa00c800fa00c800fa00aa00f0000000fa000000fa000000fa000000f0000000f8f8f8f8f8f8f8f8f8f8f8f888888888f888f888f888f888
  | 18 => 0xfa00fa00f000f000fa00fa00c800c800fa00fa0000000000fa00f800fa00f800fa00f800f000f000fa00f000fa00f000fa00f000f800f000fa00f000aa000000
  | 19 => 0xfafaf0f000000000fafac8c8fafac8c8fafac8c8f0f0c0c0fafaaaaaf0f00000fafa0000fafa0000fafa0000f8f80000fa00fa00fa00fa00fa00fa00f800f800
  | 20 => 0xfafafafaf0f0f0f0fafafafac8c8c8c8fafafafa00000000fafaf8f8fafaf8f8fafaf8f8f0f0f0f0fafaf8f8aaaa8888fafaf0f0fafaf0f0fafaf0f0aaaa0000
  | 21 => 0xfe00cc00fe00cc00fcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcf0f0cccc0000fcfcccccfcfcccccfcccfcccfcccfcccfafafafafafafafafafafafaf8f8f8f8
  | 22 => 0xfef00000fef00000feccfeccfeccfeccfeccccccfeccccccfecc0000fecc0000fe00fe00fc00fc00fe00fe00cc00cc00fe00fc00fe00fc00fe00fc00ee00cc00
  | 23 => 0xfefef0f0eeee0000fefeeeeefcfcccccfefeccccfefeccccfefeccccfcfcccccfefeccccfafa0000fefe0000fcfc0000fef0fef0fef0fef0fef0fef000000000
  | 24 => 0xff00fc00ff00cc00ff00f000ff00f000ff00cc00ff00cc00ff000000ff000000fefefefefcfcfcfcfefefefeccccccccfefefcfcfefefcfcfefefcfc00000000
  | 25 => 0xffaaff88ffaaff88ffaaff00ffaaff00ff88ff8888888888ff888888ff888888ff00ff00ff00ff00ff00ff00f000f000ff00ff00cc00cc00ff00ff0000000000
  | 26 => 0xffff0000f0f00000ffff0000ee000000ffff000000000000fff0fff0fff0fff0ffccffccffccffccffccffccccccccccffccccccffccccccffaaffaaff88ff88
  | 27 => 0xffffa0a0ffff8080ffffa0a0a0a0a0a0ffff8888ffff8888ffff888888888888ffff5555ffff5555ffff555555555555ffff0f0f0f0f0f0fffff0000ffff0000
  | 28 => 0xfffff0f0ffff0000fffff000fffff000ffffe0e0ffffc0c0ffffddddffffddddffffccccffffccccffffccccccccccccffffc0c0c0c0c0c0ffffaaaaffff8888
  | 29 => 0xffffffffddddddddffffffffccccccccffffffffaaaa8888ffffffffaaaa0000ffffffff55555555ffffffff11ff11ffffffffff00000000fffff0f0fffff0f0
  | 30 => 0xffffffffffff0000fffffffffcfcccccfffffffff0f0f0f0ffffffffee00ee00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8f1e3c3fffffe0fe03f01f80fc07f01fffffff000fff8003ffe02ad5d5fffff800673739be4b0003ffffffffc000001ffffff
  | 1 => 0xd0815757fffff901800ce6f92d9b36667fffff3873e19f0c38efd7af2ffffff9ff98fcc7e1bf2246aeafffffc20c3839cdf25
  | 2 => 0xf3e7cdcfffffff0ffc3fe18f1e8d1a2a3fffffc83ce0e7044877e7cf4ffffffe7fe0ff07e23fa15606affffff20339b800f25
  | 3 => 0x52a5654000000361cd0e6f12829500000000001b0e6800000014015000000000d800039a000081024200000006001800ce04
  | 4 => 0x55aa0000000019379cd0000002a80aa0000000c9b000673400116ad5d50000060de73739be4a891226200000306301980cf04
  | 5 => 0xfad5ffffffffffc9e32fffffffd6affffffffffe4f197ffffffeb56a6afffffff278cbc643b5ab56aeaffffff26f39b9cdf25
  | 6 => 0x49b36564000018c79f1cf889cfdfbf6f7ffffffe7ff9ffcc7efebfeafffffffff27fffc65ffff5ff57ffffffff93fffe32fff
  | 7 => 0x3fffea6affffffffffffc643b5f7efdbdfffffff9ffe7ff31fb
  | 8 => 0x2000000000000000070059b36667fffff3873e19f0c38c0489111000000018704382042005404a80000000039a000e25
  | 9 => 0x40800000000003000c0000000204000000000018006000000010004000000000c0000018000080020000000006000000c000
  | 10 => 0x40812100000003000c006702020008000000001800000300000000080000000000000001c00081024200000006001800ce04
  | 11 => 0x200000000000001c000000000100000000000000e00000000000100000000000000038000000008000000000000001c0000
  | 12 => 0x200000000000001c000000000002000000000000000700000000100000000000000038000000408480000000003801c0e20
  | 13 => 0x50000000000003600000000002802a000000001b000073400010014000000000c000039800000408480000000003801c0e20
  | 14 => 0x52a0000000000361cd00000002842a000000001b006073400014015000000000d800039a0000a0000000000006c000000000
  | 15 => 0x52a5400000000361cd0e6800029508000000001b0e6803000014a84000000000d87340180000a5400000000006c39a000000
  | 16 => 0xb766dccfffffe73e7c33e7871c78f3e1ffffff07f01f87fc07c14a95950000000d873439bc4a0a54a8000000006c39a1cd000
  | 17 => 0x8102020000000c003001800c5bb76f6ffffff39f3e79f3fb9eddbb333fffff9cf9f3cf861c66edc000000000e7cf9e000000
  | 18 => 0x2a540000000006c8632000000150054000000036400018c800020408080000003000c00600300000000000000000000000000
  | 19 => 0xbb66eccfffffe7ce7c33f9871d57f55fffffff364fff98cbffea957ffffffff9b218cbfffffe54a9515000000d90c646320da
  | 20 => 0xfad5a9abffffffc9e32f190ed7d6ad4d5ffffffe4f1978c876922448480000063060c306023176edd9dfffffcf9cfe67f30fb
  | 21 => 0xc103020000000f003001e00c00000100000000000000003803efdfb7bfffffff3ffcffe63f7f5ab5357ffffff93c65e321da
  | 22 => 0x20000000000000000700060c19180000007801e00f387030608080000003c00f006003018300000000001e0078000000
  | 23 => 0xd3a2020000000f61fd01800c06883a100000007b01807f406020c08080000003007c00600300040000000000000380000000
  | 24 => 0x2000c000000006000003e0000172e5d5c0000037c31f18fbb78b970484000001be18f8019c0854a9555000000d90c64632eda
  | 25 => 0x20600000000006007c000000010006100000003000001f038008103020000001801800f801804041000000000c00380600000
  | 26 => 0x20600000000006007c000000010306160000003003e01f03b808180080000001801f00001c0040c1010000000c00f806000c0
  | 27 => 0x2f00fc00000006fe0003ff800153a7574000003643f91fcbbe8a9d2a2a000001b21fc8c641b454a9d15000000d90c647f20da
  | 28 => 0x2f7e0000000006fe7ff00000017aa7e540000037f3191ffc368bd50000000001bf98c80000005e55500000000dfc39a632000
  | 29 => 0x4481130000001831800c067802040818000000c00c006003c00bdfbfbf000001bf9ffcfffdfe5efd515000000dfcffe6320da
  | 30 => 0x4c013000000018f0000c1e0002448919000000c60c1860c3c6112240c00000060c6033001e008912060000003063019800f00
  | 31 => 0x4c981000000018f183c006000264c000000000c78c1e00000013004c800000063c0003079c0098204040000031e0060030018
  | 32 => 0x5dab3000000019f79cdc1e0006fcf9f9ffffffcffc1fe0ffc7f3e7cfcffffffe3fe0ff07fe3e99326660000031e307983cf1c
  | 33 => 0x4081030000001801800c007807f6eddddfffffffcf1f78fbf7bfb56e6afffffffe78cbc7c3b4bb32a800000033ef0799cd000
  | 34 => 0x4001000000001800000c00000264c999800000c78c1e60f3c7132600000000063c60f00000008102060000003003001800f00
  | 35 => 0x4001000000001800000c000002000a00000000c000006700001008400000000600070300000080028000000030000019c0000
  | 36 => 0x4081030000001801800c007802040a18000000c00c006703c0102040c0000006006003001e0081008000000030030001c0000
  | 37 => 0x40a10300000018019c0c007802050000000000c00ce00000001028000000000600670000000081028600000030030019c0f00
  | 38 => 0x4d017400000018f6000cfe8002680980000000c7b00060f000102850d0000006006703381e408142060000003003381800f00
  | 39 => 0x4d980000000018f783c0000002688ba1000000c7b01867f40613444c080000063d80c30780309a566000000031ec39b83c000
  | 40 => 0x4d993330000018f783cc1e78e26cc2a0000000c7bc1e07340013665dcc0000063de0f33fbe389b30a800000031ef0781cd000
  | 41 => 0x4dbb3330000018f79fdc1e78e26dd101000000c7bcfe80c006136e80000000063de7f40000009b32ee60000031ef0799fdf1c
  | 42 => 0x6e55b8a800001ef8632f1f06d356ad5d400000f64f1978cbf6936edddd0000063de7f73fbe7a9b766660000031ef3fb83cf1c
  | 43 => 0x6041c08000001e00600fe0060376edddc00000f7cf1f78fbf79bb72a2a000007be78f8c641b4dd31500000003df3078632000
  | 44 => 0x60e1838000001e01fc0f007e03070404000000f00fe0180030183070e0000007807803f81f80c181810000003c03c007c00c0
  | 45 => 0x6c01f00000001ef0000ffe000357af5f400000f64ff97fcbfe9a957a2a000007b218cbfe41b4d403d00000003d90001ff2000
  | 46 => 0x6f55740000001efe632cfe8003780dc0000000f7f00078f8001b3e7cfc000007bc7ff3ff9ff8d9f0000000003de3ff8000000
  | 47 => 0x6f98fc0000001eff83c3ff80037bfdc5400000f7f3fff8f8369bd57f2a000007bf98cbffe1b4deab715000003dfcc65e3e0da
  | 48 => 0x6fffbbb800001effffff1f7ef37ff545400000f7ffff98c8369bf77fee000007bff8fbffffbcdfb8000000003dffc7c000000
  | 49 => 0x70c1c08000001f01e00fe00603840e18000000f80c007f03c01c107020000007c01803f80180e003800000003e00001fc0000
  | 50 => 0x70e1c3c000001f01fc0fe07f03870818000000f80fe06003c01c382020000007c07f00c00180e1c0000000003e03f80000000
  | 51 => 0x75e1d7c000001f37fc0fe6ff03af0ebe000000f9bfe07f37f81c380000000007c07f00000000e003800000003e00001fc0000
  | 52 => 0x7af5ebe800001fc9ff2ff97fd3d7a545400000fe4ff918c8369e957a2a000007f218cbfe41b4ebd7878000003e6ff9bfc0fe0
  | 53 => 0x7f01300000001ffe000c1e0003f80600000000fff0001f00001fc00000000007ff8000000000f9f3e7e000003fe3ff9ffcffc
  | 54 => 0xffd5fdabffffffffe32fff8ed7fead4d5fffffffff1978c876bfd9b333ffffffff9f0cf861c6fe03f80000003ffc001fff000
  | 55 => 0x7f09fc0000001ffe00cfff8003f84090800000fff0060033811fc07f00000007ff8003ffe000fe00000000003ffc000000000
  | 56 => 0x7f55fca800001ffe632fff86d3faa545400000fff31918c8369fc40808000007ff80c0060030fe57f80000003ffc39bfff000
  | 57 => 0x7f99fc0000001fff83cfff8003fc0ff8000000fffc007fffc01fc67f08000007ff80f3ffe031ffabfb57ffffffffc65fff1da
  | 58 => 0xffffa9abffffffffffff190ed7fff9e9ffffffffffffe0fc47dfff8000000007fffffc000000ff33fe6000003fff079ffff1c
  | 59 => 0xffffa9abffffffffffff190ed3fff545400000ffffff98c8369fff9500000007fffffc39a000fffca80000003fffffe1cd000
  | 60 => 0x7ffffc0000001fffffffff8003fffdc5400000fffffff8f8369fffcccc000007ffffff079e38fffd858000003fffffe7c0ee0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x318c605a01700b8078000000007c1f000f7f8002ffc00000000108000022211118000000000000ffc000001eff7ff
  | 1 => 0x20000000044420000000000694a51871a18d0c18c00000000c631816805c02e01e0000000080400208200988400
  | 2 => 0xd294a30e3431a18318000000020000082080040000000000000c631816805c02e01e0000000008000001110000800
  | 3 => 0x1442009249884c460000000000a20004924c4040200000000005008024904013108000000000208401041110888c00
  | 4 => 0x14400092498808040000000000a0100492080262100000000005108024926213118000000000208401041110888c00
  | 5 => 0x2087ff481420f7fbff8000000104308a40a1072a164000000008210452050828403200000000288401249310988c00
  | 6 => 0x2dad5b78f763bb18f98000000124208ac2a905480640000000083f0fd207bfe8417fe0000000418822903951420990
  | 7 => 0xfffffffcb39ee25a25712b937fffffffe1085202800a00508300000000d310476976a2a4132000000005b5ab6f1eec77631f3
  | 8 => 0xfffffffd042208208884447007ffffffe79cf71af1ab8d5c9bffffffff3ce7b8d78d5c6ae4dffffffff96f3dc4b55be257a6f
  | 9 => 0xfffffffd250a487089c00a5067ffffffe9280043844e0002003fffffff484a921c0051138c19fffffffa405010e000089c400
  | 10 => 0xfffffffdb7beea7aadf56ff37fffffffed9df753d12bab7d9bffffffff6defba9eab7d5bfcdffffffffa4a5490e113889ce0c
  | 11 => 0xfffffffdc6128b24bc81a05307ffffffee30005925e40402003fffffff708ca2c90d01790cc1fffffffb80601648200bc8400
  | 12 => 0xfffffffdf79eeb7ebdf1abd37fffffffef9df75bf1abaf7d9bffffffff7c0f02df84017be801fffffffb8c651649790bc8e60
  | 13 => 0xfffffffdf3800b7e3570800007ffffffef81e05bf0802f7d003fffffff780e02dd04017b8801fffffffbef7dd6fd7bebdfe6f
  | 14 => 0xfffffffdf7800b7ebdf0804007ffffffefbdf75bf5efaf7f9bffffffff7cefbadf8d5d7becdffffffffbe73dd6fc6ae35726f
  | 15 => 0xfffffffdf7bc0b7ebdf5efe007ffffffefbdf75bf5efaf7f9bffffffff7dea92dfaf7d339c19fffffffbef3dd6fd7be357a6f
  | 16 => 0xfffffffdf2bcab7e3435efa31fffffffef8de35bf08baf7d03ffffffff7defbadfaf7d7bfcdffffffffbef7dd6fd7bebdfe6f
  | 17 => 0xfffffffe294b54d1434a1a1ce7ffffffefbdf75bf5efaf7f9bffffffff7de52adfaf7c6870c7fffffffbef0016fd7be100800
  | 18 => 0xfffffffebb8016db6770000007fffffff582e0b6d00059dc003fffffffaef7fdb6d9decee7fffffffffd14a72d02cc16603f0
  | 19 => 0xfffffffef2dcb7de343bbb831ffffffff5feffb6df7fd9deffffffffffaefffdb6d9dfdfeffffffffffd77bfedb6cef6773ff
  | 20 => 0xfffffffebbc116db677a100c87fffffff14a5aa68a1a50d0e73fffffff8a52d53450d2868739fffffffdf7bfefbeeef7773ff
  | 21 => 0xffffffff296b5cf1434e5e3ce7fffffff86318e50e5472a3e43fffffffbef7fdf7dddeeee7fffffffffd77bfedb6cef6773ff
  | 22 => 0xffffffffbffffefbefff7ffffffffffff96b5ae78e5e72f3e73fffffffcb52d73c72f2869739fffffffe5a0039e3978000800
  | 23 => 0xffffffffffcb5ffffffa9a5ce7ffffffffcbfafffa9a7ffde73ffffffffbd2d7fd7ff2a69739ffffffff9c863f4bfd1520b90
  | 24 => 0xffffffffc0701fa4100ff42007fffffffdfffff7df7ffbffffffffffffefea97befbfd139c19ffffffff7ffffdf7dffefffff
  | 25 => 0xffffffffce001fa5fe80804007fffffffe6398fd2ed47fa3e43ffffffff29ce7e95d83fd0fe1ffffffff8ca03f49791760800
  | 26 => 0xffffffffff9efffffff1abd37ffffffffe739cfd2ff47fa3fc3ffffffff398c7e97fa3b51f21ffffffff9ca73f4bfd1760bf0
  | 27 => 0xfffffffff07c1ffe100fffa007fffffffffffffffffffffffffffffffffff7fffffffeeef7fffffffffff7fffffeeeffff7ff
  | 28 => 0xffffffffff801ffffff0804007ffffffffdffffffbbbfffdfffffffffffee007ffdddc200001ffffffffefb83ffd7bf777800
  | 29 => 0xffffffff2c6b1cf1ca8e5e7c87fffffff86318e50e5472a3e43fffffffffffffffffffffffffffffffffffbffffffff777bff
  | 30 => 0xffffffff20681cf0000e5e2007fffffff96b5ae78e5e72f3e73fffffffcb5ad73c72f3979f39fffffffe5ac639e3979ca8f90
  | 31 => 0xffffffff2d281cf1cbc44e6007fffffff96800e78e5e0002003fffffffcb1ac73c72a3979f21fffffffe5296b9e286943439c
  | 32 => 0xffffffff64681df4988ede6007fffffff9ef7be7de5ff2ffe7ffffffffcf7bdf3ef2ff97ff3ffffffffe5ad6b9e3979cbcf9c
  | 33 => 0xffffffff8e739ea1ee8f747f87fffffff96b5ae78e5e72f3e73fffffffca1a473c5083978b21fffffffeda403bebb78988c00
  | 34 => 0xffffffffc0601fa4100ed42007fffffffdfffff7df7ffbffffffffffffefe7bfbefbfc4af4dfffffffff7ffffdf7dffefffff
  | 35 => 0xffffffffcc631fa5da8ed47c87fffffffe539cfd2bb07fa1fc3ffffffff19807e92f23b51801ffffffff80e03f48201fe8400
  | 36 => 0xffffffffce631fa5fe8ed47c87fffffffe6398fd2ed47fa3e43ffffffff31cc7e976a3fd1f21ffffffff98603f4bb50bc8c00
  | 37 => 0xffffffffce631fa5fe8ed47c87fffffffe729cfd2ff45d82fc3ffffffff38007e97fa0201001ffffffff9ce73f4bfd1fe8ff0
  | 38 => 0xfffffffff07c1ffe100fffa007ffffffff83e0fff0807ffd003ffffffff39ce7e97fa3fd1fe1ffffffff9ce73f4bfd1fe8ff0
  | 39 => 0xfffffffffd001fffdbc0804007ffffffffdffffffbbbfffdfffffffffffefad7ffdddfb78f39ffffffffefd03ffd7bfdbcc00
  | 40 => 0xffffffffffeb5ffffffede7ce7fffffffffdf7ffffffaf7f9bffffffffff5fd7fff6f3ffff39fffffffffa783fffb78bdfc00
  | 41 => 0xffffffffffeb5ffffffede7ce7fffffffffeffffffffdddeffffffffffffe007fffffc201001fffffffffffffffffffffffff
  | 42 => 0xffffffffbbfffefb677f7fbffffffffffdfffff7df7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 43 => 0xffffffffca739fa5760ff43f87fffffffdfffff7df7ffbffffffffffffeff7ffbefbfecef7ffffffffff7ab83df7979677800
  | 44 => 0xffffffffce739fa5fe8ff47f87fffffffe729cfd2ff45d82fc3ffffffff39ce7e97fa3fd1fe1ffffffff9ce73f4bfd1fe8ff0
  | 45 => 0xffffffffe0781ff4100ffe2007fffffffffffffffffffffffffffffffffeffffffdddfffefffffffffffe0f83ffc201fff400
  | 46 => 0xfffffffffbfc1fff777fffa007ffffffff83e0fff0807ffd003ffffffffbdef7fd7ff3ff9ff9ffffffffde003febff8100800
  | 47 => 0xfffffffffd7c1fffdbcfffe007fffffffffffffffffffffffffffffffffeffffffdddfffeffffffffffff7fffffeeeffff7ff
  | 48 => 0xfffffffffffffffffffffffffffffffffffeffffffffdddeffffffffffffffffffffffffffffffffffffff003fffffe100800
  | 49 => 0xffffffffce739fa5fe8ff47f87fffffffe6398fd2ed47fa3e43ffffffff29ce7e95d83fd0fe1ffffffff80e03f48201fe8400
  | 50 => 0xffffffffce739fa5fe8ff47f87fffffffe7318fd2ff476a3e43ffffffff394e7e97fa2ec17e1ffffffff9c003f4bfd0100800
  | 51 => 0xfffffffffffffffffffffffffffffffffff3fcfffff47ffffc3fffffffffe7bffffffc6af4dfffffffffe7fdfffc6affff66f
  | 52 => 0xfffffffffffffffffffffffffffffffffffeffffffffdddefffffffffffeffffffdddfffeffffffffffffffffffffffffffff
  | 53 => 0xfffffffff0681ffe100ede2007ffffffff8380fff0807fa1003ffffffffc0007ff8400200001ffffffffdef7bfebff9ffcffc
  | 54 => 0xfffffffff87d1fff520fffac87ffffffffc208fffa905480643ffffffffca52fff8d0c6860c7ffffffffe0f83ffc201fff400
  | 55 => 0xfffffffff57e5ffe99cffff067ffffffffa952fff4ce2673833ffffffffcffbfff8d5fffecdfffffffffe73dfffc6ae35726f
  | 56 => 0xfffffffffbffffff777fffbfffffffffffdefffffbbbdddcfffffffffffe52d7ffd4d2a68739ffffffffeffdfffd7bffffe6f
  | 57 => 0xfffffffffd7c1fffdbcfffe007ffffffffe3f8fffed47fffe43fffffffff5fd7fff6f3ffff39fffffffff7fffffeeeffff7ff
  | 58 => 0xffffffffffc11ffffffa904c87fffffffffc63ffffff845e03ffffffffffe007fffffc201001fffffffffafebfffb79ffff9c
  | 59 => 0xffffffffffdffffffffbbbdffffffffffffeffffffffdddeffffffffffffefbffffffd7bfcdfffffffffff783fffffebdfc00
  | 60 => 0xfffffffffffc1fffffffffe007fffffffffffffffffffffffffffffffffffad7ffffffb79f39ffffffffffe73fffffffe8ff0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x8f4c4136c563c3d1563c3766c3c3d85c293886d3638068323d86d5b3e356333d86b5b3924c3e3e3675b37674323776c3c388742c38868363934c403d8685b3c55a333dd675b3
  | 3, 0 => 0xe9766c2b476674c394914c3c364766d361f4764c3c2c480766d394d8cb5d2b4764c3c354766d4c394766d392e4d8564c334d868561f4806c6a3c4cb8874364df984c41480682c1f4d8876d414806c68414cb8072334764c3c314d1806a3c4d88874304d2c55a414d18068414dd67561f4e98865414d38068394766c3c364766c413c4d8b8561f4e68d4c414d176753c4
  | 3, 1 => 0x766c3c3d17674414c98072344c6834c414d8aa5c414caa24c414d86d561f4d1cb5a3c4cc76744148068631f4d376723c4e3766e3c4e0914c414764c392f4d87e691f4c5806e3c4d8cb5f294d86b561f4764c3b324c88872414ca904c414e3cb5a334784c392e4d8766c3c4e5974c414ee6c56414884c362e476654c3c4e367561f4eed15641467564c394c8564c394
  | 3, 2 => 0x6763561f4d8675b4c4cba44c3d4cd8065414e97d631f476742c1f476746c414974c39264d8675b1f4ee7672344cb766c3c47668361f4
  | 4, 0 => 0xe9cb8060395eed37672415c580684c415e9766a4c395806a634c3c5d86d564c415e3cb80743458068634c415d2cb807241594804c3b395764c3b39305e9d6806a1f5c88065411f5cbc847362b5d3c98072415cbc0574c415764c41362f5e9e87b6a1f5c8874c41365c5764c413c5c9766f4c415edcba34c415e3764c412f5f1cb904c415e9cb564c395e9d8b9561f5c496804c415cb80653b1f5cb80742c1f5cb9f574c415cb80746c415d4764c3b395
  | 4, 1 => 0xd1cb80753c5764c3c362f5e9d8826a1f576744c412c5cb814c3b395c8c5a94c285cb884c3b365cb764c3c2c5dfcba84c415e9c5564c41500764c3c2c476684c41365cb806c4c3c5c9804c412d5cb804c423c5e9764c392e5eed1cb5a415e376684c41500cb806d394cb76734c395c8764c39285d8cb806d2b5968c804c415e9934c41395cbc85a4c395e96a564c395c47674411f5cb7a4c3b395e9cb8872415cba84c36275c5a5764c415cbc4a64c285
  | 4, 2 => 0xd3764c3c365d88d764c415cb76724c3c5d8cbaa5f415ead8806a1f5e9b7564c415e9af764c415f1cb844c415d8b3594c415d87668411f5d8765c4c415d876644c415c8764c3b395c8c55a4c415e9927f4c415ee63564c415e992574c415806a67631f5e9d867561f5e9d880661f5eecb9e4c285c4764c3b2b5cb784c3b395e9944c41255cb473b362b5f1cba24c415d8cbae5d415cb806c413c5e9944c39285eed38065415e9b7806a1f597804c3b395
  | 4, 3 => 0xc976724c415958c764c415e3764c3c305ee806c6a41500d867561f4cb804c3b325e9e7806a1f5cb7674361f5e9d87d6a1f5c4b2804c415c8806a4c395c5804c3c305d87674301f5d868564c415f0d880671f580684c412c5cb794c3c365cb80654c3c5c876754c395d8764c2e2b5764c3c362c5764c413c2c5c4c2764c415c4a6764c415d8cb8a6d415c8765e4c41580764c3c2c5c4805c4c415cb806d361f5e9b0804c415e9d7806a1f56763564c415
  | 4, 4 => 0x764c412e125d88067561f5d867564c1f5e98e764c415cccb8074415764c362e1f5cb764c3c395d86a67561f5d3cb80723c5e3cb806e3c5f3d5806a1f5e3c8564c415cb804c392f5d8cb472e2b5d8874c412e5cf804c3b2d5
  | 5, 0 => 0xe99280724c416e9c7ad804c416978b804c413b6cb804c41392e6d8cb765f4c416cb804c362e1f600cb80723b1f5e9cb764c3b396e3cb76744c416e9cbc55a4c41600cb764c3c365e9d8806a1f00600cb804c3c395d3cb804c3b396d8cbc3594c416d8cb804c3c2b6cbc89e804c416d898804c413c6e9cbae47412c6eed8cb564c416cbbc804c413b6e9d8994c41106d8cb5f4c4128600d8806a671f5cbc580744c41600e9806a1f025d8cba94c28136e9cbad804c3a6cb804c3c3603600cb806f4c3c5cb80743b361f6cbc8bd804c416
  | 5, 1 => 0xcb804c412e126d8cba7594c416eee399804c416cb9f764c41366cbc4805f4c416e9b599804c41600cb803b39145e9cba0764c416cbc8ae4741366eed86a564c416cecb804c3c366d8cb804c3b2a6e9cb80724c2b6cbc88072411f6e9cb804c3923600cb4c3c36065cb9b804c41136d8cb80623b1f600e9cb9e4c28500d867564c415d8cb8074281f600cb804c36165eecb80654c416e9cb805a4c396e9806a654c416e3806a674c416e9cb8e804c416d8cb8a4c412e6cb76744c41366cbc8804c362b6cb80744c41396e9cb4741362b6
  | 5, 2 => 0xcb80724c3b39600d8cb5a4c3c500e9806a4c395cb804c3b362b6eecb766f4c416e9cbc447412b6cb804c3b39306e9d8806a4c2b6d8cb80724c3c6e9d8807e6a1f6d86a67564c416e3cb804c3b2b6d0cb804c3c366ece992804c416cb804c41362f6cbc5804c413c6e9cb76754c39600cb804c3c195cbc9806f4c416d8cb7674411f699958c804c416e9d8cb473b2b6e9b499804c416e3cb804c412f6cb804c3c3628692804c413b366e9cb80624c396f3e9d8806a1f6d4cb804c3b396e9cba2804c416e3cb804c3c286e9cb8072301f6
  | 5, 3 => 0xe3cba5764c416e9924c413628600cb804c3c2c5cb80684c41366cbc88a4c41366d8cb764c3b2b6e9d8cba9621e6cb804c3b39256d8806d6a4c416cb804c3c36066e9cba34c41396eee3cba94c286d88067564c416cbc8804c39286cba4804c3b396cbae47413b366e9cbbb804c416d8cb80734c2b6cb764c413c366cbc5a5804c416cb804c413c396d8cb804c411d6d8cbc86247416d8cb764c3c286cb9a804c413c6eed3cb8072416e3cb764c413c600804c3b39035e9cb806a4c396e9d8b9806a1f6cb80764c3c366e9cb84804c416
  | 5, 4 => 0xe9cba44c41256d8cb874c413b6d8cb8068411f6ee998c804c416d8cb805c4c416d8cb6247413b6d8cb80644c416cba1804c3c36600e9d86a1f065e9d8d5806a1f6cb9d804c413b6e9d8cb4c281b600e9d86a561f5d8cba84c3c286e3cbc8a94c286e9cb9e764c416e9cbbf804c416cbae804c3c366d8cb8074361f6e3cbc2804c416d8cbc9a94c286e3cba6804c416cb804c3c362f6e9cb8074361f6efe4cb804c416e9b180724c416e9d8b9564c416cb80744c412c6e9cbbd764c416e9998e804c416cb804c410e0d6f0e9d8806a1f6
  | 5, 5 => 0xcb805e4c413b6cb80744c3b396e3cb804c3c306cb764c4136136e9d8806a1f096d8cb76704c416e9d8806a1f066e9d8b68048416e9d8806a561f6cbba80744c416d899804c41136cbc880754c396806a67634c416e9d867564c416d8cb804c2e2b6cb9f80724c416e397804c413b6e9d8cb47302b6d8cbbe804c416cb764c3b361f6e9b7806a4c416e9d8826a4c41600e9d8801f095d8cb8d804c416f1e9d8806a1f6cb8074724c416e3cbc85a4c41600cb80724c3c5e9cbaf804c416e9d8806a671f6cb804c3c3616600d8cb473b2b5
  | 6, 0 => 0xf2d8cbab804c41700e9e3cb411406600e3cb4c413b06600e9cb804c41206e9d8cb624741287e9cb804c41361c7e9d8cbac804c417eee3cba9804c417eee3cb804c41157e9d8cb80751f06700e9d86a564c41600e9cb5a4c41026e9cb80724c41287e9e3cb804c411c7d8cba5804c4a417e9d8cba94c4b287e9dad8cb804c41700cb804e4c4100600d8cb8a4c413b600e9d8cba94c1c6d8cb80744c4136700e9cb80413914600cb804c413b39600eecb804114026eecb804c413606700e9cb80151412600d8cb80754c3c6e9d8cb804c412a7e9cb804c41360f7e9cb807e6f4c41700cb804c3b361f600cb804d4c41366
  | 6, 1 => 0xe9d899804c48417e9d8cb805e4c41700cb804c413617600e9cb803615146e9e3cb804c412b7e9d8cb804c4122700d8cb804c41076e9e3cb80544c41700e9d8cb6247416e9d8cb807b751f700cb804c4136136eecbae804c4136700d8cb80704c41600e3cb804c41176e9d8d5cbae47417e9d8cb804c4108700e9e3cb801514600e9cb41361406600e3cb804c3b15600cb4c413b3606600ebd8cb4c15066d8cb804c413c067e9cb80724c41087e9d8cb804c410b7e9d8cb5a584c41700e9d86a4c4106600e9cb4c150602600e9e399804c416e9cb807e4c41397e9d8d5806a4c417e9d8cb9c804c417e9d8cb804c45417
  | 6, 2 => 0xe9d8804c4109600d8cb807441146e9d8cb80534c417e9cb80724c4106700e9cb804e4c156e9cb807e4c41127d8cbae804c413c7e9d899804c41147d8cba8804c413c7eed8cb805a4c41700d8cb80151400600d8cb804941006eecba1804c41367e3cb804c413b28700e9cb4e4c41066e9d8cb89804c417e9d8cb85804c41700d897804c413b6e9cb80724c4139700e9d8cba928146e9d8cb8074411f7e9cb804c41362b7e9d8cb80594c41700d899804c4100600e9cb804c3928600d8cb734c4106600d8cb411406006e9d8cb804c41047e9d8806a674c41700e9d8cbae4715600cb806f4c41006e9d8998c804c417
  | 6, 3 => 0xe9d8d5cb8049417d8cb804c413c167e9d8806a564c417eed8cb80624c41700e3cb804c1500600cb4c41360600600d8cb4c4113066d8cb804c413c367e9cbae80724c417e9d8d599804c417d8cb804c3b281f700e9e3cba94c28600e9d8cb5a4114600e3cb4c410600600d89995804c416e9cb804c4139257d8cb804c413b077d8cba74c413b287d8cb80724c413b7e9cbc180724c41700eecb80724c416d8cb80704c413b700d8cb8a4c4100600eedbcb804c156e9cb807241361f700e9cb80411914600cb80411413026cba7804c413b36700cb804c4139006e9cb8072574c417e9e1d8cb804c41700e9cb80751f026
  | 6, 4 => 0xe9d8cb806247417e9ded8cb804c417e9d8cbad8047417e9cba180724c417e9d8d5cb8a4c41700d8cba94c2800600e9d8804c4105600cb80744c4136600e9cb4c413906600cb80413b14026cb804c413b3606700d8cb4c4441066e9d8806a4c4109700d8cb804c17156e9d8806a4c41067e9d8cb804c410c700d8cb805f4c41600cba5804c41026e9d8cb7e5a4c41700e9cb804c3b39600cb804c4112006d8cb80504c413b700cb804c361500600d8cb804c151360000cb804c3c365e9d8cb804c4138700d8cb4c4117066e9d8cb804c3b2b700e9d8cb1514066e9cb8072714c41700e9cb9b804114600d8cb4c3b15066
  | 6, 5 => 0xe9dcd8cb804c417e9d9d8cb804c417d8cb805f4c413b7e9e3cb80504c41700eecb804e4c416e9cb804c413928700e9d8cb47412b6e3cb80744c413b700cb9f804c41366cbae804c413b367e9d8cbae4741157e9d8ae806a4c41700e9e3cb4c15066e9d8cb804c41017e9cb804c410f0d7d8cb804c413b10700e9cba0804c41600cb804c4119006e9d8cb80554c417e9d8807b6a4c417d8cb80734c41067e9d899804c4a417d8cb804c412813700e9d8cb8a4c156e9cb804c434136700e9e3cb5a4c41600eecb804136146e9d8cb804c411a7e9d8cbae47413b7e9d8cba94c2814700e9cb804c3915600eed8806a4c416
  | 6, 6 => 0xe9cb807e724c417e9d8cb804c41217d8cb80594c413b7d8cba9804c41137d8cb804c4115137e9cb804c3b361f700e9cb804c4118600e9d8cb8041116e9e4cb80544c417e9d8d5cb5a4c41700cb8041361413600e3cb804c413c6eed8cbab804c41700e9dbcb801514600eecb806f4c41600d8cb80744c15600cb80411402006d8cb9c804c413b7e9d8cba94c281e7d8cb804c4113067e9cb9b804c4114700d8cb744c41066e9d8cba94c2826700e9cbae474102600d8cb8074411f6e9d8cb80754c2b700ebcb804c15026d8cbae80734c41700d8806a674c41600e9806a4c41026e9d8d5cba94c287cb80744c413b367
  | 6, 7 => 0xe9cbad804c4136700d8cb41141306600e9cb9e804c41600cb80724c4100600e9d8cb751f066e9d8d5cb80751f7e9cb804c413b12700d8cbae47413b6e9d8b699804c417e9d8cb5a4c410b70000e9d8806a1f500cb80413b3614600eee3cb804c15600e9d8806a41146e9d8cb80704c417d8cb4c47413b28700e9cbbd804c416e9d899804c41057e9d8cba9624c287e9d8cb80544741700eee3cb4c41066cb804c47413b367e9d8cb80514c41700e3cba5804c416e9d8cb807c4c41700e9cb8041140d6e9cb804c413937700d8cb804c3b2b6e9d8cb80614c417e9d8cb8050411f7e9d8cb8a4c413b7d8cb80624c413b7
  | 6, 8 => 0xcb804c413b36147e9d8cb8062411f7e9d8cbae5a4c417eee3cb804c41067e9d8cba94c281c700e9d899804114600cb804c1502006cb804c413f3b36700cb4c410602006eed8cb80724c417e9d8cb5a4c4106700e9d8cb4c41226e9d8cba94c41107e9d8cb804c41117e9d8b9806a4c417e9d8cb80524c417e9d8cb625a4c417e9d8cb8062411e700e9d8cb4c410b600e9cb804e41146e9d8cb804c410a7eee3cb804c41287e9d8cb804f4c41700d8cb807341146
  | 7, 0 => 0xe9d8cb807e4c4741800d8cb804c41360070000eed8cb804c156e9d8cb804c4128248e9d8cb80624c4128800e9d8cb804c3b157e9d8cb804c41281f800e9cb804c41140270000d8cb80413b1460000e9cb80724c4160000eed8cb4c410660000e9dbcb804c15600e9d8cb804c150670000d8cba5804c41600e9d8cb4c413b0670000cb804c410200600e9e3cb80754c41700d8cb804c47413b7e9d8d5cb804c4106800e9d8cb805a4c41700e9cba1804c4136700e9d8cb804c1f157e9d8cba9804c41148e9d8cb804c411514800d8cbae804c41007e9d8cb807b4c41148e9d8cb804c4a4128800e9d8cb4c464106700e9d8cb4c411f06700e9e2d8cb804c417e9d8d5cb804c411f8e9d8cb807e754c418
  | 7, 1 => 0xe9d8d5cb80754c4180000e9d8cbae47416e9d8cb804c411f06800d8cb804c47410070000cb804c413b366e9d8cba9804c4a4180000e9d8806a4c41600e9d8cb4c4741287e9d8cb804c4a411580000e9cb804c150260000e9e3cb8041146e9d8cb807b4c412880000e3cb804c413b60000e9cb4c410602600eed8cb804c41287e9d8cb804c4a413b800e9d8cbae804c157e9d8cb804c413b288e9d8cb804c4a4106800e9d8cb807e4114700e9d8cb80624c417e9d8cb804c413614800e9d8cb807b4c15700e9d8cbad804c417e9d8d5cbae804c4180000e9cb80411412600d8cb80754c4100700e9cb804c4b4136700e9d8cb4c4115067e9d8d5cba9804c41800e9d8cb7b4c41067e9d8d5cb804c41158
  | 7, 2 => 0xe9d8d5cb804114700e9d8cb804114107e9d8cbae804c413b800e9d8cb804c471570000e3cb804c4100600eed8cba9804c41700eed8cb804c4115700e9cb804c411f02700e9d8cb804c411c700e9cb80724c41367e9d8cb807b4c413b800e9d8cb4c4741067e9d8d5cb804c47418e9d8cb804c411506800e9d8cb80544c157e9d8cb804c41281c800eed8cb804c4106700e9d8cb804c4b15700e9d8cb804c410f700e9d8cb80744c417e9d8cb804c413b068e9d8cb807b4c411f800d8cb804c413b1470000e9cb804e4c41600e9cb807e4c4136700e9d8cb4c4b4106700e9cb804c41280270000d8cb80734c4160000d8cb80411400600e9e3cb807e4c417e9d8cb804c413b1f800e9d8cb754c41067
  | 7, 3 => 0xe9d8d5cb804c411480000e9d8cba94c28600d8cb804c413b1f700e9d8cb86804c157e9d8cbae80754c418e9d8cb807e4c4a41800e9d8cb80411413700eed8cb804c4136700e9d8cb80412814700e9cba9804c41027e9d8cb804c413b36800e9cb804c411502700d8cb804c413b287e9d8cb80754c410680000e9d8cb8a4c4160000e9cb804c41396e9d8cb804c474128800e9d8cb804c412b700e9d8cb80544c417e9d8cbae804c411580000d8cb804c411760000e9d8cb80151460000e9d8cb804941600e9cb804c41060270000d8cb804c3b1560000cb804c41360060000d8cb804c41136e9d8cb807b4c411580000e9d899804c41600eed8cbae804c4170000e9d8cb41140660000d8cb4c413b066
  | 7, 4 => 0xe9d8cb804c41281e80000e9d8cb80751f6e9d8cb804c411406800e9d8cb804c4110700e9d8cb80754114700e9cb807e4c4102700e9d8cb804c2815700e9d8cb4c4128067e9d8d5cb804c4128800e9cb804c413b3670000eee3cb804c41600e9d8cb8041140f700e9d8cb80504c417e9d8cb807e7b4c4180000e9d8cb4c1506600e9d8d5cb804c15700e9d8cbae804114700d8cbae804c413b700e9d8cba9804114700e9d8d5cb4c4106700e9d8cb804115147e9d8cb804c41281480000e9d8cb5a4c41600e9cb804c4b41027e9d8cb804c474115800e9d8cb80413b14700e9d8cb80411406700e9d8cb804c1514700d8cb804c413b067e9d8cb804c47413b800e9d8cb504c4106700e9d8cb4c4114067
  | 8, 0 => 0xe9d8cb804c15600e9d8cb4c41066e9d8d5cb804c417e9d8cb804c4114700e9d8cb804114600d8cb804c413b6e9d8cb804c47417e9d8cb80754c41700e9cb804c41026e9d8cbae804c417e9d8cba9804c417e9d8cb804c41157e9d8cb807b4c41700eed8cb804c416e9d8cb804c413b7e9d8cb804c41067e9d8cb804c411f7e9d8cb804c4a417e9d8cb804c41287
  | 9, 0 => 0xe9d8cb804c416
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xc8940c0dc2d47214b9f55eb9b8378497b80e841bb0574381a18bbfa39ed6dd9283112679768d64dc51cd6eaf5121f73d4ac55be5457f666739600d2f30ccdd07294b374d1f4c7718117b5b020ff37cbb
  | 3, 0 => 0xb8378497b71ab28eb1d65061ad59b7acaca4254bac20a7519bb1d9ce9ba7c0ba9ac97180996eb2a88dadf1ae8c3a509c839911c980e8e768803b08bb7a1f413776bb2479736861186b192dbb668aeb2b665fa8ca64c3887a64b5048d617072295ac86b97557faddf51fa41cb51ad6b034dfcf3794ca09a8444e4f82c44d4ac863d40114f3a480aaf38ecf0df381d52ff363e89d12f5f0c322b29faf62a95260527c587fc26a0b1b41eed472c1c2773541bc348cb1b33975c19c3fc7b17ec806b17e0ac4916c029a715eaf81913f09e1812e4357011da745111538c270de1164c0cce78f70a6cbc0609fa4bf10878d8d706ef23e005cbd636052b6f8b02dffa9d
  | 3, 1 => 0xf8b308eeecfe17f0cfe6940dc8f678e4c5821c1ec1261cadbff9c5e9bf853d0fbedb08c3be4d53a2bbff2246b892ec85
  | 4, 0 => 0x440d18b041ef707f3e3abce53e00cb233d72cab13c1513783b8769323a062780399ed81836cf73fb363e89d1356d9afb35095a553372e5893104dc6830404de72e52fc852e2dcb452d4dee642ce1d4262beebba929d81e392802b40c271bf9d026870e8726839dd12624289325fecade25db365524eff3d524b1e2e722ff928e20f94efd20592d791c12bbe01be6b0541b4c8042188c88441847d6321649611e15c3293e157c776b150039a514ce03d4140f9e6d13e9d10b13e22a380e3449e90e1b60e10d1609f20d0001af0c41b6190a873e5208c039c706db912b0637b6660424f7b00289a6d5028529930271361d02533ac0017d5e000126e3fc0031ab97
  | 4, 1 => 0xb222ffc9b067286fae8187ebae6e8496ae345c81ac464bceaa76a2a2a2f9a6daa129b3819eca3de79dc3833d9c66788699a083cf990221ca96ceb41d94c72ee19401f1b192da89168dbf486a8a4dfe70867fde1184f6291a845c371d821153057fd34a817d681b6d797cc5b27971a3db794a7112772e7e5c759bff5e758db7647448d805740790c86d1be5526b50c5a96b3c9b1e69dad4bf68eca594667ef851627379f8604225205cc93caa5c2516ca5a7d2a2459318ad255f295ca5508e5565454339651a1dfa550b0dbcd4fef93e24fe88c414f566ef54e422bf44e3bac054d3b6a554bf8b4ed48f132bd481c41f3462c4c5b4617d13d45eefd004515adf1
  | 4, 2 => 0xfae90900f1729862e9d9142ce1fdf389dbf68f93d9c05149d99739ced45aa051cedb0fc1cd676eafcbaeb001cac75649c216057bc06d79efb983aa93b7f71849
  | 5, 0 => 0x3c1627133a06ffb139b86ea238d252d0381e4439359c365b342923db327e552331b108d230b07cb930ab1763308680a42f89f26e2f7e18bc2f16b76e2d039cd52cd839d02bf0c9d32be5c0242b0f0af72b0dbd3026cd4d792585c4e1254df7e323e19ee523c678a6232b119c217648cb1fd455501ef7739f1ebefb841e2a1dcf1e187a1e1e05567e1daabc9c1da88bf71b75dd081aed6f5c1a1812bd19cd754e1894859a1881d5fc181213fe17f2cbf316fcba3214b4d81c13e8fa2c1386ea07109bf1331027415b0f2dc9cf0e51d6980abc550907f4f5f507541e2b0723333806797635055ca57804f9d86404f89dca0333366502e5a43f00a4925900853988
  | 5, 1 => 0x77fa105f77876989776ba7e4769ab90e74f29fe773db25d7725e5e70718bad77717b5efb7041d8b670395d936ee8ba886e4d46d86d1bd9bc6b60d35e6b02a21c675a2e3766d1845f66c9b34765df00fa65b4597b64c32ba0646c3c6b62c0a9f06241658261864b8c5f89e3915eaa7aba5d13ce675b787d8c5b504fdf5ab06b0b5a019bfa59915f1f594c30b858490ce9582b5fa656649dee562d57b855d6608d53ba53485220df9251354ec751093d3350784a354fea81ca4f487ef44d6ed42c4d0f93944c266c734bb45c654aa8df754a69b4ad48af82f348587f764808af3e472e910246d7949944d879af41b90496415ec9aa402a27a73feec14c3dc60840
  | 5, 2 => 0xf7e6d2caf04cc756efaea5fee097049ddf01b117deb24236dd65d961d81a774ad3113e07d00125f7cfc98c7eceec667dce7c8e1bcd8b8a43cb7b1c83cb41a488cb0857b4c9e0f92ac7f54ca8c34d78b0c2c9ab76bb156b5bb8db6d47b534aedbb424dd80b243a708ac79b84aaa8165b6aa19c3a7a99fb284a958fc60a63303a7a42007f8a310d1faa16f43339eb048f09df65abd9dbdd5b59d5234dd9b85d5539a279d809846ad5692f54a3f91302e558fd302268fc33e6e8f5d40f08ebf1e4a8b9c90e0899ee933899814d0860f055b85439feb83c42143831c8e9282dba68a82b30c3f81a5a1e77f64554b7f2de9367ea8669f7c007fc77a770f2c786d59c2
  | 6, 0 => 0x236a7c392356d48d233e38872294559a21f7f0ad216b4034210908322049495f1ff4e9e61fa1c28c1dfc85011c4a24fe1c17c29a1bfe68d11bdc67e81b7f7a681b5485e41b1eb9f819aac43e1974f852196e03a817f111511791b26a178522f71772f59317024bf616665a5515b5a285152a746515215bcc143a82f21430c7d513fbc25f13deea421235289c11cee02f11abe686118bf15a1029a5340f2799120e9c43d50e8ebca10cadb09c0afadf380ae0d2040a4c21a40a2776ea0a04109408a1077907a7b056073bd28306d2481d0672c3460517d755036e15af034e275f02ed14810287168601f6b7150175341e01713eec01135e7200b2f914009f7442
  | 6, 1 => 0x511995e0510834fb4febec7d4f0558974ebc90094e86c41d4e8026c64d68213d4d512a354b9823d64b618f064ae5ee6b47ac7c424746f46745a94367427a60f1414e734d4036a8e1402baec53e8e75983d2ca1813c5d2db53c4d9e4e3bc12a943b481a773a4189963927dc3338c64ed0387fe17a37eef05136f56965368588b835b61bbd35a41c7b3551127a33f419b833ce9cd133980f81314e21ce310470ad30021cf82f7ad6cb2e66a6862e4935312e31111e2c601cc92c59012f2bce073a2b5b83632b3fc0bc2af04f742a9004e82a8adf252937c06328e45bed28c7c32728a4873727fd6fc826f10ae426df2acd267a60fa2532f3b42468cb8723e66a65
  | 6, 2 => 0x7b34657d79bbe8fb7920c88778e58c3c78cfc4d9775c26807721b721763f71197637d334761044b073ea92fd739d9854736de0e272eea2217047d0557026af7a6fe3d5876da993bb6d3b6a196b538dc26b3baba96a7d88ac68ab1af368748ac9682ffc74680265c567957da266b8c5496676baba6634bc9364a6cdf563790fa0633325c7619c28ab5f459a005f3816555f1dfefd5df80f0d5d6d6d395d39d5b45d3132535d1447115cb334335c793c785bdc5f8d5b3775ee5a4087d758ea7b5858db5d6c58580a3657bf19525732f5b256ed7c9656e5e11355fc5fbf55f5c26855779462543cdb7853c1da4c53bd25875317f75f530bf7f1526e6654516e35b9
  | 6, 3 => 0xce1d6761cdf2d43bcc249eaecc048cfecb5080c0c96f9096c4583017c3fa3b6ec2deca23c2a75462c29b950dc15b9d54bfe4a48cbee8f0f8be9441e6bd2e9ae8bc0de703ba0a7913b908468bb8b14bb4b86f08eab5be40d7b5623950b55f90c3b42229c8b26942eeb2178f4fb140a63bae3912d7aaf9e617a9b851cfa8cb7849a8af1fe9a81251e7a6ad47bca538b6eea4ad61b1a32f7860a2bf43e29e37b6179e2904cb9de4e7169d6f32769cef63f5985d906897310bec9590e00a9533131b922612dc92036ec191cf23a391be62a78e131dff8dbd777989108d8d88f2600a880e5fd986ff43cd84a30ba08498bc2683fde1ae823753ee80c86fbc7d7f40cf
  | 6, 4 => 0xfd0054fffcdf7d4dfc61239efbad44cbf88944bdf55fb902f1b5097ceda506f5ea3f6ddae6658f13e3041321de2d0453dd642065d9dc6dc2d8532c02d6dfddc1d624bde5d60fa0ffd446e716d43fa631d3792f3dd299fd17d1d149a2cfe414ca
  | 7, 0 => 0x464a3f0c46314f9f45638a3443c7a5f441e8efdf3fecb31c3f7643833f65af193f615ddf3eda51e23c52e1cf3aabe4413aa920293764b64032d1661f31ed859c304096482f14051d2c725ed52c0f955c2b028c7a287056c227f68bb6271500b326ea0a7c238572712379de5d2306bd31225ce93321074e462080f014207bf909207238df2033a93c201c0d941ff8eaa61cb9891a1c5eac921c5042801af012ed1a5336a61929d56418a671f217be5e7716e385cb1596f9cb14e910f012b365671067bdbb0eb5da290d8cf9ff0b780aae0a2e4501099ae9f506739b1d05e845e00419a9cd040c4cc1035f1721022acfee02254e5300d7798f00445e2900247148
  | 7, 1 => 0xadda1acbab1d5773a86231afa5d5264fa4c67b94a12d650698e34b14915bbdbf8e4147778e1d46688d9e5cbd8d91f12b8c9785d18b696b178972e6b485a529e082a3eafa822f59b58080b2677ef835917c35d1d97b8beeec7b6e7d977aa2f22179e22d4676fabbaa76f41e5376ae2aff75ed0b8d7541be507416534a726c91a47235632071d0712071845d4e6fee926f6fbaebf46f5f021a6ed3acdd6d5a564b6a838aac696b29a4693a52bc6878f6cd669806a3659b25145f82567c5c3a874c5be4add35afffa985a68d83e58adee5258274cd15676901f55f7ee5154ccf8bc53a54e95538a5ef6518faa6d507167554f6502714c657edf4adeb0fb482b2f36
  | 7, 2 => 0xf5806632f3c4784df2f946d6f25dc3abf011d438ef5df852edd03e17e65aa275e479b24be4656f2be0e30077d9db85b3d91cf544d87a3226d3a549ead1c459c0d0b19fa8cf07de02cacee372ca4ebe1eca438e35c9e5ff22c839cecdbebf66eebea631b8bccfb5f2b7548f2bb730a697b5aacd85b1325975b0a8fdb7afbb0af5
  | 8, 0 => 0xfc194177f4a3a5d5f2c2b5abd82f02829c8a4ad79ae0893190ecee5a709f26c35fd8adcd513ef2334b5c35fd4ad0e0c048f4e7a1411a697f3d5d087d37e1e1b62a9945e011a81a810ece9a02
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x5ca222d457bae9cb50748d204ae2c0623e6bbd21393a1a922de11bdd2d4dee64
  | 4, 0 => 0x737e7c8a70966acd6f3b742d6e40ed066bc2441867cdcfc7671b83fb64f595af642dd7e2636d2b2a6315f7e75bc3e1cb5bb90f1059915f1f58247bd056fec8a355779462551dbc2b50dc06204ed78d364cba70904cb7b6884ac8bdf94a6bf7d949ddb3ba4935c1ae46b9694d45fb9a9f4577e6d243bd2b8b3df4f49839cad71b3955f36839543ebc380abf4a3568f892346b3e4d311d0d972f9b991e2b6e4ff22b29218b28fa3bea25e3b7fa255e16d0247c4fda22578df11efe06961cd08f231a1812bd193095d6181213fe170a1f9116fcba32130d569b1304981f0fd3cc600da4370a0d64d95d0d2d4dfd087947730612881f04adbcb202e5a43f02e30a0c
  | 4, 1 => 0xf2d87f54ebc5c6d5d8cbc50bcbd5d5d6c9280c26c57c6205c30dfebbc29b950db2abae1caecf0508ae55f338abb2fc96aa8165b6a63303a7a079ae689b99aa1d8c0fde758a796fb58a3ca059891b40937e91469f7e8acee37c5e56897b7528c27b0c2454776ba7e475164a0b
  | 5, 0 => 0x1c03dee91a4086721929d5641908e0c518c66a5418bf005317dba8d516ea4e1916bcb54b1596f9cb14e0c0b1141c8a8613aae3f113a96293139d2f8712fb951612b0ba67124fce9111869a9e11520a7d113c826a108ef9820f2dd8420f0992540ee9c0de0df6b75c0df06da40d7667ff0d6b99060ce1ebb80cc3d3d60c2d77400ba07dc30b1736310a8e4c820a81764e0a5a00570a3bf72a0a0dad4c09d386eb0872bdb30843c303083dffc707bddbbf073fb7e0073bd28306e6c0a7069ebb75063dd53105a1f15304f7caa604f2aaf704d350d303d1b3df0399d357036e15af0341a69802a8ee180269a53101f6b71501df510301804bf60167d28500abe3eb
  | 5, 1 => 0x3aa9202939e7497039df569839d6d2d238f797d238e3926138bcba6237f9e94e379c948037303b013720cf9836b2eb9d36925c573647bf7c359745633556007334d1575834b2e9333303865032f6957930c75b4b2f16c6872ef6de5f2decdb082d9b735e2d7703c52ccf9a382ab84e3f2a7b7ee3293b7dac29263d9228e6434228dc3de528a48737288bc75e27f8274727f591bb2751511826407f3a24eb505f24555d3623e92c76238cbe47229008a8228cb85822632c90224318d521fba4ab2135b18320f901ab20a4957620a125a6206a02822010aa881ff4e9e61f85731e1f50bf8e1ed40e671e8e59bc1e2ee2191dfc85011d9bef8d1d179d621c28d9ac
  | 5, 2 => 0x58db5d6c57620f895732f5b256b48bfb566d2da055fc3b2855dad2815577946255377277547e197f5431b632519d43885100ea73507167555044c59a4fde86a74f446a934e2336754d87f9d34d4596c64cab5ed84a9e6b8349ed8a7d49c4765c493dc0dd4894a98748895e774868986946b9694d46b39777469c4fa546314f9f4602ba9c45f3749445dadac5457a370444b49d8c448ea58a4474b4b0443bc0eb4437291743f7b60343c0847e43bffd5b43654ad442cc615042c7eae34280e343424387a142004ef841e8efdf40f83e584053ec723f7643833f669cc73f39e0ac3edda41c3e3eed323db67fea3d2ca1813d2c96a03c1760b93c090a243abfefc6
  | 5, 3 => 0x8481988b83f0833683bc2cfd8330d7c081f50fa9817cb97c80f80ec97f0026817e454f017e2486497c56285a7bf1a1397bb262cd7b6e7d977b35c1cf7a9d5f6d79bef170798b1992793c07747759b55c7721b72176f41e53767fb3347637d33476288a3e75ed0b8d73df936c72351a40718d641c6f23fc056d6cf0d66d0e42666bd52fce6b1427466ab98dcf6a5d6c10688ff5c0680265c567eb7ecc6710d60d66a1e5066592b2b864dfc94b6498664162f93ce062716f9a62642c0561d66c9f61a8344f618a1e85608be87b5ffe3ebc5def63f85d39d5b45c8a57465c81326e5c5b34be5c5204cb5b7dad325b7d64cb5aa16a845a5ae6b75a2a58bf593b9c4e
  | 5, 4 => 0xc7acfc24c1062035c0e3f32bbef09eaebd31d920bd0db79ebc0de703b4307267b348d914b18dca52b140a63bb0a09967b023ef39b014dc62af3415c2ae9c6828ae443931abdbd1a1aba6b729ab1d5773aa3b2fdaa94d613da7326748a5c3d278a2b283c6a1bf4e0da15bce7aa0626f579e302e5d9e20b3189cef63f59c67c0b39c4702f59baa48379a16bfa09a0d56f5992e3abe982be6b6974d1f3e96fabd8d9590e00a9554747895042b5694f9e0cf9345019892b09b4592993b53928601a88f6b9df18db68ee88cde49f18c0531e28ba928668b0ad1cd8a769c6b89f7a52e89f0b8688972e6b4880e5fd987fe4e1e87a4de2385a529e0852b8eb784ed3405
  | 5, 5 => 0xff8048abfcd79341f6c2e9def574c411f3c4784def56ffbcecb1aa15e7356005e4b6019be1f21cf9e0e30077de8aa16fdcfc82f3db9f85e2d91d5d62d64dc018d47724f9d2ff7ff2d230619ed14ce9c1cb77b9d1c839cecd
  | 6, 0 => 0x8683b48083b2116083055040816d0db07ba634d078e146e07873927074df66b0738774f07230db007149661070d7c6006fc4e2506e2680706daf3f906da157b069cdf8f069b4fde06837bb3067968d80657e780062d31210626d21405f8741105f58eec0596b85205725612055c53b905514453052c5c6b0523d361051fa9270507b87204de154304836f7b047c7ad104512167041126b203f2c59e03ea51f603c9699203bfc75f039c719703965699038b11e8031b013302ff887a02f97e1d02a8ee18029a2e2c01f05b2701ceb2110190f7c80182f8c40174d17e0140517a01286b920124f9ca00de5be600b4fc3d0081f1d900748e5900324c56001da735
  | 6, 1 => 0x11429fec113b5357110bd602110700a610a8d0e210a83fb91083a0451048c2d50fad6d400fa98f5b0fa472bd0f9404980f7024ba0f51e5360f1ce9bb0f1459d50efffe7b0ece9a020ea775eb0ea2b01b0e90bef70e67d2ab0e10eb800dba52830d15f0f30cdded860cd688080cc04ab60cb121520c7458bc0c2d77400bfea27a0bf2fe8e0bb7a51b0b88cc750b780aae0b74e8780b64d1a30b37045d0b28a3500b1bb9290b1030610af3c81c0ab31dd70aa8757b0a8f8ec30a5539730a4573470a3a60820a2e68940a16e3af0a0eda1009f836ad09e393d109d245db09b8f867097437a8092aeeff08e5942908cd7eb108cd178a08bce11008acc96d0890563d
  | 6, 2 => 0x186affa5185c32c118550252184ba5b8181c9c6f17f93be717e815f417e1b4f617c7446a17be5e7717a78d711794082817730b64176778581763ecdf170468e516d9398116c1c54f16bcb54b166768c816642d8916608fc8163fce311633d23f162fd0bc16231e6e1618ff131608e93415dc138b159b363e15262338150a554814d4dcd614cc971f14bd7b0114a1cf4a14235b4314103b2e1409e36814001a6c13bfed25139d0ad713846869130be6f11304f53f12b88f1d12745375125e5f71124d7d24124022e612376b4012253c0c12144cec12082a2e12052a6511ff820d11eebb1311c6a65f11a81a81119e9f1211998489119509291160713811533456
  | 6, 3 => 0x1e7e17261e77e7981e657be31e0a579e1df7bc401dd7c2d91dbb0cb81d9447c91d9105b31d6c38181d5e691d1d1c72e01d179d621d0357da1cf5723b1cf398361ce55ee91ccd14551ccb34301cae4de71c8d5b451c6095f81c4dec801c2e1ea41c21cb331bf6dfcb1bc1582e1b8218411b6fb5481b632af91b5518071b486dee1b416e7f1b37148f1b2af0121b27506e1ac7017f1ab8afe91a7fbdf71a759cbc1a6cc9e11a3b6c6319fdcffa19eabc1d19c2ef6a19c193db19aef048199a5cb9197d403419773af619727abd19709d9f196017d81944673a1932e1731929d56419061d1f18f8313918b4528018b37e58189c564318926ded187b230d18726f55
  | 6, 4 => 0x257ff3402574366c256281eb2547e62b25431d97250bf41124f7293824da45ac24ba82f024b762c424afc05624ae744c2465cc4c2460ee97243e297d24197b0523d6319a23c2adc723857271236e7e9423619ae9233d0d1f231b30192318a24922f4d8c222f412b322dfdb2722b130a922a977672276e4452263b255225f2fab222151bd21d80ea821b0c0b521a55d6b219e9e42219cf1fa21804dc42124e2022112a0d520eebffe20ea93f420e822a720e130ff20b436d320ab4de4207d819420487961203a5c2b200237141fdc25f91fced6831fba277d1faf7c351f49b5f01f2a2d1a1f0290e11ef2a86b1ed9d58a1ec204f21ea895e61e8cf1931e7f2d6f
  | 6, 5 => 0x2cdc5e392c72e25b2c6c18452c40c6252c32689c2c2258832c1dc5ba2c05a9402bef65142b8a05442b7041802b6b65982b653aab2b5205302b0802ca2b062f702b028c7a2ae9c8062ae0105b2ad3b79d2acbc72d2aae94722a9ec77b2a9945e02a5f252d2a5b6ad52a5426082a3ac6fc2a06bffe29e73e5629c21cb2293b7dac29382278292a1f9a29210e092915e57828f0507128ebee4328e6434228de6df828dcc1b028a6b168289939f72838308327ebcd1e27cc35af27912b562789191527774c63276bb9b12747d473272087ee271e4240271c0b3226c1c8ee26ab7de22683424026791d8e2673806a2629d62d261c7f9e2612f93925ef495025827e75
  | 6, 6 => 0x33ce9a8533ac60d433a7febf339fec7f33992bd23372385233683a523366eb083360cbe33360231432ff9e5c32fa1a9532f6957932c663dc32abee5532556b90322b4d9c322534ab321a210a32162b2b320b837331f981b6319025e331719500316e2c79316b29f3312d402330ff8bf630f1051530e4444430cff53630be30b330664acf3062317630613e1f30456ff63039d5193000e8b22fb44e222f9c1f7a2f992e342f730b6a2f399d482f12fc7e2f10ca3d2f0f476b2f075e6b2ede17722ec95e382e8c71722e41ee062e396c792e1d2d2c2de8992b2de2eddc2de1beaa2dafe4b02d8d465c2d731abb2d4d37812d4689bf2d2521702d1e0a482ce31bcf
  | 6, 7 => 0x3c6c56f63c6b65523c6175b23c3b46e03c0f1fc53be873683be7ecf03baa598e3ba841493b82e3973abfefc63ab329813aa2a1f83a5a56b63a31f4363a24dfd039abbf0b39953b46398e9def395ba1f43943965638e580a538da077438d9f46138bcba6238a9a93338878b2938478fe0383bcad2380d5f5637fa147c37e84c3f37e1e1b637de22a237dc3dec37a5b8e737a406ab377584cc372e88b73703c9dd36f543e736d5163036b6d4133685e2b736796cfe366b96c1361c82e935e1a42d35cbf75e35a11b19357edbb0355e34cd354ede8f353ad51e3514242134e0aa1334cdcbf6348dacee346e22f2346a89d83467e27f343f7c3a342a14ea3406c0a2
  | 6, 8 => 0x476e6dff476849e547573e5646e318c246d109d7469ca0474693b65c4645e001462851874602ba9c45d7df5045d5dcc345a35f88458319e1454ecc144518ef5345071fa34501e47444fad0b344ebad0444c9d951448a4bd4446d6dab43fa3b2043db9bb843cf057443c187ae43b0e2824383a3a2435e0f0a431b320342e5133042d9c24a42cd32a942b3e1fc427c3d96422863f54174440a411a697f40f4fcaa40e1622d40dc8e7440bc8f0040a9f8cb4081dba6404d79ee3fc4244b3f75fe1d3f17565c3ed051753ec9cd9c3e9099393e6041213e266e883e1fbc343e08fd333df1ac573d7369bc3d5d087d3d5aa93c3d1f2d723cbeab663c99d1a13c7cace2
  | 6, 9 => 0x53329de05315ca935312138852fa860a5281372d525ba0055244ba23520b85ec51e445d851c44d0451af787151a7cf32517261c35150ca9b513ef233512d56845101172850c4a4ae50b5a32c50ae565e507167554ff2321d4fef5d334fe60f064f7c34544f72f44c4f6bb3214f6a985d4f32056d4ece90cb4ea597864ea193984e0f64a44da8b2724d7914004d4596c64cf7ec014cd6d2d14cbb55c24cbb3f874c9f369c4c6f9a394c6148a64c3a9a8b4b70295f4b5c35fd4ad0e0c04acdd78c4ac56f3b4a7a0e6449c67179497bad2a49744073491baf33490d4c9249048c1548f4e7a1485ac5cc483fa97c482ac8a7482131e347c1ab5c47883e8e477f3a1a
  | 6, 10 => 0x5b99a1915b85bb6e5b78b8a65acfa0c25aced5b95ab164645a986b7b5a7021ac5a68d83e5a5837ef5a520d275a4399b05a15dc6559c99104599931845994005a59490ee7593d02ed5925141358e7fd6558d8f9765881e5be587a345858340c2558237c9b581b8ea157dc100f57a850585770d43f573c727c56f9bfef56dbcc3a56b48bfb569fd57356663b0d5652a316564a22d2563b2bfa56370520562ecb1e5613679555f7ee5155f00dd155db77d8559cfd2155115bc754eeafa254e2221154df104054d2fbd354ccf8bc54b8516f54a1c542548a3bac546f50f1545867be53fb257853f63d5b53e3fbb453c1dc26539dab185386feb6536bfc1553593a17
  | 6, 11 => 0x6675fdc0665e3b1c661e910c661921ec65d84e0b65ce215a652767cf649a04a16483a0bf6476ebbf63ed1109636eaf5e63687b3662ee1c5062c40700629b1cd36293373c626fdd9162417d93622b59ee6222885161e7098a61bc530761b7b0e4619f3b8d61724082610172f060f117526055adec60481b0a6025735a601fc19f601a01b5600e18475fd8adcd5fc399345fbbae9e5fa40c235f9ccd985f7b2d3e5f73dbdb5f351ac25f16a1315ee190235ee0d08f5ecdd8245e987e555e7c580b5df30fd35da2cc965da127e95d8718355d85c83b5d43d1095d252eb35d143ac05d0df6d35cf85d6b5cdcccd75cb2ce0f5c89182e5c2366275bf821255be4add3
  | 6, 12 => 0x7131b0967112348070fc1df570f4adbe70b6d270709f26c370326499702d887a6ffefab66fdd20de6fa39b826fa2333d6f00bd326ed3acdd6ed0d3ba6ec7c8356e810c4a6ddb50836dc63a1e6dbaddc56dbadc1e6d99689c6d8b53bb6d3ed4f36d35b66f6d2f86e16d2d100f6d257a376d1018af6cf7c60a6ce40f336c98fbb16c8366af6c34866f6c247f236bee1a2b6bda6c9e6b9fe29d6afd15826afcb14b6aa2d3e66a9210656a8cabe46a838aac6a811b486a341bbc69fe99f869b0b01f696b29a468b5cd816879332467fcc4f667a4082d677e0fb667765400676ea81a67687b946740ad4f671b859866d6247d66a575bd669c193266866a68667ee3b3
  | 6, 13 => 0x7e2c54377e2aaab37e0363d37d994e3e7d61f3627cefbd337cccd9d07ccc39e87c6ca78d7c68d1427c404cac7c35d1d97bdc08c57bce61487bc5c70a7bc07b787b958d817b4e886a7b29e3547b20f5007aaeb88d7aab83cc7a90ddb879c2a74479b56b6b79b241b77911729d790a333f78d3bf4b78cbeea278c7fbef78454d2178108e8577f7997a779de28b76f41e5376b0934f76a7b521763ff351762870e17621c9da76140c3275f570d075996217756ce4b17513bac574cb237174bdd0ef74a965d4747db2ec74729a317415471773a77a5b73890f1c72e1e7d672d0057e7257b12a722dd321720ed1ac720e99de719ca2dc7194cae3718d641c7148d426
  | 6, 14 => 0x8bdc874f8bd559da8ba969d68b5f3d268b0696cd8ad704cb8ac793308a603e408999b17f8972e6b48940f67d893f5f968938ec1288f02615880a95d0880a040a87f5948987ef160287a9eedc8728aa7086d3e79285ae659085a529e085264abf8475c6d18465586c8413ff1183efbde383e272d083c5dd5e8387c37a837bd63c836eb40b8351a467835133ed8337e9b98337e6df8327969082eb619982a70112827c7dcc8259e1c9822f59b58208726c81abfb49819255618147391480f517b780e5740280ca345480b82cfe80b75ae28080b267806ccb91804773998039a01c8022c93c7fb569027f8cf6137f26af497eb5fff07ea0655e7e94219f7e6ba45b
  | 6, 15 => 0x9ae089319a7c0fb69a70187d9a5cf1479a552cf39a16bfa09a00094e99eda55f99b8d900998fd94a98eecf2c9863d15b9863841d985766e7981ca11a978694b89753ccd99739896e96f48f3296d8e37b9678e0f9965d816e9638c1eb963276a8961164e995de72309596387b95874a469579b3d895707940954b55a594358041941ca38e9415b60293fcbe0e939b78c29344552f9309b60892fdcce492a103909216d4819215ae5391de1ca091d37f0891a25d9e916270ae913bd8b6910a1e0190ecee5a90b74fe1908f7ac3908c88ac9000570f8fdceff58f942dbd8f9217108ee9be928ebda15f8e9ea27a8e35bc018e0166158d94ba378ca707ec8c6de55b
  | 6, 16 => 0xad321bc7acfbf24cac920b5aac5f0cdcaba84c16ab78d07fab490bf2ab1b7324aabd4fc9aa9bb6c0aa87c152aa14605ea9b31632a927c0f5a8a6d128a867b34aa78f0417a7704ed8a73b72e2a72f8146a6ffeec7a6d1fc19a68dc8a4a5a1678ba59d65cba5407aeba51c4450a4982a8da481ab83a43d2b08a431a428a3f8f0b6a3a64eeba37d8013a35dfd80a346844aa33a354da29cbfdba2133a2aa1e75195a194fca9a1801a50a160f490a0a8b17ba05ad01ca0347a3c9fe2ff909ee6a9b89e464c889e12ce2a9db87ca19d9b4de59d6b5e2c9d2540d79cd6b2829ccdd32f9c8a4ad79c6051bb9bfa65979bb774e09bb3e8b29b752d0b9b7248069aea9289
  | 6, 17 => 0xc899cc8fc876027ec839cecdc6f02cb3c6e12333c6d3823ac66332bcc622c40fc610ff2bc5bab7d3c5b7e048c54ebf28c50f3c89c4a2dca4c4473afac446b84dc40444c6c371f92bc337cf12c29ca7f7c1b262cbc1065f68c079044dc0450365c00a1017bed0e5d2be93b30cbd9a3b85bd3f2f52bca769bbbca39cecbc5bf401bc40e524bafd6301baa62d62ba5ff302ba0e3abcb9f0cb6db9c31740b9014b64b89efff1b866481bb82f67d7b7b77f4fb72c2a12b6e64ff3b65ef7e9b5c1e60fb5aacd85b53e5892b517e99bb4f84347b4ae54e5b34fd141b34b947bb2c66eccb220f209b1fd5cf4b073caa7b06fc90bb065f525ade27c29adbccc62adbc5f97
  | 6, 18 => 0xe0592af4dffffe80dfbcfb42dfa920cddee9e862de35133bde319a85dd887eb5dd54fb81dd19ba99dcfa7015dc7eb36adba20d3cdafc60c6daa4d0f2da76447dda69df00da136c43d91cf544d913ea21d8e38f52d8af77c7d82f0282d6bbfb86d5c42a5bd5bb774bd54de503d4ee9bbed4e16b5ed41b8ee5d38dcda1d2d052f1d2bc801fd2159ad8d1aa087dd19f926ad15059c5d0a61432cfb479f1cf19b66acf083cc2ce914323ce65c855ce128a4acdb12cb1cd28ee0bccb12295ccb0ae64cc6cfe38cc329e1ccc0575c9cbe851c5cbab54a4cb62c28ecaf107eeca9a52d3ca7ba7b4ca1c7c65c9d89cdac99ac18cc97494eec953f5b7c92521ccc8d3b478
  | 6, 19 => 0xffa5d469ffa37c1bfe404cb8fdb6c0c9fdac6673fc7e103afc194177fb5b1c5bfac3babafa8da8a3fa8bed20fa4aa531f99d33caf917c882f76a9751f67e6768f5f3122bf5c0234df50a7b16f4c506e1f4a3a5d5f40f1a38f3ecf1a2f2c2b5abf25dc3abf0f1569bf0cacf56f02553f3efa491e2ef56ffbcef43ce8fee8aa307ee64a8f5ed9d0c16ebdcf433eba2e921ea4f0a7be9c25c85e971486ae8e56208e8afde44e7ea980fe7c9c6e9e7ac3dafe7a830f1e6bbbbf4e63d31e8e639d680e57b74ede54dc0c0e48be301e448bf6ce3f44f0ce365e1cce35fd131e224e599e171512ee1421d76e11b20e0e0ed24d5
  | 7, 0 => 0x10caffd9105f9bcf1015e7e8100a5de30fcbce680faeeb520f74330a0ecfd2f40e4e26080df6b5990d944fd00d763ea00d6b605c0d21889a0c9b499d0c5657530c18363b0b8f673d0b83a1080b1030610b07501d0ab11eaf0a8e4c820a2ca8ba09dc2cad09ccb221095d8e7709119b5f08a6a9c708975695086317ae080638340742099c072d9590072bbdb9071449c306f7c6d906d8ea41069f9c320602943e055cd66c04f2aaf704ce6279047a2ae204430d3c03eddbd703dc53e603c9699203b4e91b035afcf9033162f402f0c35e0267141d01f41ecd01f1fcf401ec7d33015f4d66015786df014f8f1f0140517a00d3f82900ad6a6d0057e2750019b970
  | 7, 1 => 0x1eb251251e9fffea1e9765ec1e5ac8c61d95419e1d781eda1d7664661d7537d51d179d621cde96101cd9c2571cbc6e9a1ca72cae1ca655071c9fef4a1c228e531bc6ed7b1bc1582e1ba7ba601b503e971b19ed2d1b1493a51b0945681ac7017f1a932b1719fdf8ba19773af619709d9f1968c2b9194ada491917df9718f3d98618108453180207cd17be3d9c17b1a60717a78d711780d5fe176e82ba1766152817579636174cf5f61724c88316c581c8169343dd15f94f1715dbc53615803d5e1540ca3914ca4f3214a7557f141fe00713f4fc5313d971cf130820c612f8c3e012a4173612376b401216081511db816611c92b41118d17b111502c29114b1210
  | 7, 2 => 0x3081d9003072015d2ff4b9772ff3713e2ff0b6b22fe8b9722f692ff82f0f476b2ee650f02ed90e1d2e4d4cc62e41ee062dafe4b02d8639682c936f952c110c782bfdbb5f2bba57702bb68be32a9f1cca2a9ec77b2a65d3b62a5dda122a13c78d2a11533f29e7781e29b9f88629b3ef3f2998de56296b2a29296695772957067a29329e1b28cafaa62837ce6e27ff64cb279c8b0c2788dc7526cb1e1e26a23e2c262ab85625f25ad725ef495025061f3624eaa76a24a14de32450da4e241e65c62404bbe823dbdfb323cc6c9e236fb413235c5d90235c090b22e83e7022c544e822732d692227433a21804dc4216983a02139f5ef2130870c1f29c2ff1ed5b387
  | 7, 3 => 0x41500d5c40c6f6b9409093fc3ef7bc403ea8905d3e98d61f3e1fbc343e06536c3e012c293dba9d333db0e30e3da52a5f3d91ae963d5a29cd3d38f0303d13329d3ce57e703c87dd603c5a29333c576a833c454eed3bc43a353b7861213b232d033ae0f2ae3a7e301439453b2b391d6424391af85a38f797d238bcba6238b001f2385e4bea3832c404382d643837e1e1b637b3dcbf37717102375633fa373a0830371e722c3715bba336cadebd36556bd23613d2043583c616357082ff34a4666b343a676e3419f85e33d83d0b3339a65f3303865032b0395332a6645e32a636ca329d0956326c4fe83263cfac325007ce320b837332016dec31c4b29130b58552
  | 7, 4 => 0x53876df65363d64c5345ec8752c11761525a622952544c8251a96ecc5170785d5161f6405134f17a50a99c3d4fe20d904fa0cad84f1b07b14ef6359a4ecda31e4e9c11fd4e13c9394df54fcb4d3a17874d0f68634d0084964c9bd86f4c2ebd984c04537a4ba164b24ad0e0c04a5f1ad64a45ecda49fadcbb4988879e4947acae491ccb10490d4c92489c2b34488c74a348715c964868052e4819ec9146f324fc46f005c346cc7f9e46ac07c8467e4f2b467940504675700245cf6f5245bb4b2b457f597545690bcf451ac60144d48d8544761ee243fba86743f323394351393c433de1324335c3fa42f5eed342c83aa6427da1ec427c179641b4620d41a77796
  | 7, 5 => 0x6748fa00670f7cb966ff516766d438ae6675fdc06669455066267a5165ce215a65b1694a652fa3e264e94d5f64d755c6645c6af56425d0e863bf2bf563a722bf6320ab1b6309964062f2285462c9df2d629fff506256236362286f3661e96ec1613fbaf160aad6e15f84f75d5f779f815f24ca735eff940f5ec09ab15e5715ac5dcbfae55d7b08cd5c9aa8405c9924c05c8defeb5c17a32d5b7864b15a5889ea5a1f384559b1a5a75952ef9f58ddde7b5852893e57d01e8c57977ec55792f894576c39c3574c720b5717adb05690ec3b5690a353565c90b85652a316561f6d0655fc77535507672254a2078b5452b5ad544cc373540e457754093bba5408d6f6
  | 7, 6 => 0x80e5740280e36640809865ae7fd959a87f838ace7f6b08ef7ef5f0e77e639d7a7e20cf417d5887e97d4b9f487d1f7a347d1c3c727ce6ec577c34a6717bcd31a47b3e8a0a7b36b1007ac8abc17abb34437ab726ff79b4a93c79a5e3d4793666417915795b78d3bf4b77f7997a77dce9e0779eba8a7763b28c7758343f7739803c773321997677e240765260d67567125873c1155e739aca6a733204a6731c335072e34bc37257b12a71e0253471a67c3771433f0a708ed3a2708ba17a702fd5276fd1ab766eccfbb86d99689c6d5fa4916c0936876ba1a1186b9161a06b7f37516b164bdb6a9bd65d6a9646bd6a81d24e69fe99f86945fbde6867be0c67921247
  | 7, 7 => 0x9cb6b9ff9c94d5f39b76ed469b6a943a9b3d31509aea92899ac9821e9989a41099363be199164b269896e5e497e0436c974a6e6196f48f3296c5a9d796c56a9396474f5f961a872795d41f0895bb7c9a95a85e9195590f0495274f3694a247a494776d7c943996fd939fa35a9390b9b8931ebe9892fdcce49259439291ea3f7191a12efe911ac7f690e491de90c58a0a8effea828e35b6ab8e13934a8dec098b8c69d1a48bdfceb48b2b1af88a9f4f798a97a7968a649c27896f8b808912082a88eff2ad88c194bb888448d485eaa48585cd4c68857d6b798510a7bc849515d6835f7fc382f8f38d827636cd822fed55822306d6820d7eca81d6074a814bf919
  | 7, 8 => 0xb8b0812fb890f4c8b8901199b7419924b7133542b6ff513fb661291bb65febeeb656ae86b5958867b58b6df3b55d3547b52fe4b3b51aff79b13d53e9b0457b54b01a020dae39f5c5ae2b9889ae15d251ad7528cbac34e227abb732aeabb6540fab78d07fab5a97b3aad04e28aacf4276aa793f0caa0bf355a9d4e37aa9b6b569a9b31632a9a2cde2a8fbbf9aa8d942eca7f941d7a65ee6fca60d45cba5f4dd4aa5d397d9a56a93dba548429ca4500052a431a428a3f8f0b6a3d4062ba2eb4b04a2e02fdca2b495c5a2630654a25f47d8a0b944aea07e57aea0380e8aa00122a09f5387119ee3bf5e9e97aa299e6e96d89e586a219d9022c99d86ec5d9d5b6a33
  | 7, 9 => 0xe47dfa97e47477bbe44bfe1ee40b725ce1d5e60ae104ec55dfbcfb42dea8d01bde07bdffdde74577dbd5f6e8da32cb13d958c308d872402bd854e7e3d82f0282d8048941d7793404d68291d8d681480dd492b436d48d4a34d1aa087dd169199ed1603445d1558d69d10e0056d09fb404d09d8879d05c61bccf11e75acf083cc2cebec51dccb12295cc102732cbab54a4ca79a586ca055bc1c9ee5049c9b84af5c92521ccc8a737a2c899cc8fc840c67ec7d0537ec7ab31eac6d3823ac514432bc4ffdb0dc48a34fac3a61866c1e43bf5c0f74c09c075a908bf3186f5bf182b31bed0e5d2bebe9f57beb3c113bc8a3c05bc7a7806bb92b625b9197811b8c29e56
  | 7, 10 => 0xfefa9436fd4cd55dfd477a07fcf791a2fce5ccbefc88ac8dfbcf30a9fb4886cefb32f687fa7c6152f9d4f6bcf917d800f89b7128f88c82c3f805e098f5c0234df5503a51f4c4e514f48cc598f434c944f4333521f3e73998f32bc1eff2b5d385f2232462f197cf25f1540e32f0eb5010efbd2108efbc964cef75e924ef642440ee5b9354ed33c57cecd3174fec47c212e62cee48e5b0ab00e59d83b9e557cddd
  | 8, 0 => 0xdfb21cfed689c9decad33f65c70ba1b6c3de8bc7be8e7eb4a9bff0a69c350ceb8b94a2a87d15ff18778eff3e661921ec618eefe722f058df1d179d620ea0e5d509119b5f040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x19020d4940080a9280101414c8206a620a40d4c200812a04010250105207
  | 4, 0 => 0xa8100409002008128082903d0109201a020a40d4041481e0060102001001018008040900300812a04010240040204a898040a0040440c0060881c20c8206002002054041481a984010250105206801804090032081d0020102414c8206a819040d4c2008100060082c00402048299040e0030440e988290330040204000000054c41481c0082880c00c0204a61004094c200812884010200101103001822074c2008120064103d2500202600804094c2008100082880c00c0204001822074041481a006410130040204a020a4020030440e0064103400c8206a819040d4841481e92801014004020460080409053208180080881b2084203
  | 4, 1 => 0x10821080e884010250105202a40824040000000e92801008010010100000007003008119042101800c8106a2100409454008080080082d10802040019020c0041441a0020102000c110300100209003008121042101c00c0204a020a40f00300812a06010154080204
  | 5, 0 => 0x80180409502048080000003515002010020020d4c104804004008200040104000000080000000e808290380000005001822074c10480a0060102000411030018020b4810480692801008000000700180209003008100060881800c01040020220600000014008408180000004000802095010480a8082903800000070020020ec0100810000000080101103001002088120080a80829010000000500190207502048000060881800c8103000000060010440c0060082000c510500000004004004180080080800000010020a20481200804006008280100101001002080041440800000020004110200000007404148080082883d1500201
  | 5, 1 => 0x200203481048040060881800c11030000000500300810000000080000002a4880404001004100060082800000010021020a000000140060881801011030018020948104808000000080000006001822060040440c004008200100101a800c4040040440c0080081001001040018220600000010006408180000003a488240000200406006010220480200002022074c10480400800825250020200202206003204140000001000c0104002002094c204804004008200100107001002094041480a808290300000002000000034810480800200820010110300000002000000080040082001001070018020800400414000000000100105
  | 5, 2 => 0x20020800300410008008080000001002022060040440c00840818010010200180208003004100080083001011030020020c0000000c000000380100106429084020032041c0000001800000070000000540414808006088180100104a2a004034041480a9820900801011030019020c0000000800600820000000400000006852108040082883000c8107001002094c2048080060881d010520700202206001004100060881800000050018220600400416a040102001051050018020800000004000000180101103800804080000000ea0031010000000400082204411008040000001800c01040020020800000006a20110080000001
  | 5, 3 => 0xa21024020000000c0080881801011030020020800000004004008253081201000000040030440c008008300040104a4a004040000000e8082901000c110340900404004004100080082000c01050000000a000000120060102000c0105002022060000000c00408800008010400000006003144140000002c00c02048018040800414416808290154484201001002080030440c000000280100107a020a40c0010440c00800828004010480180408000000080040082214842010000000a0000000a8082900d0105201002002020040440e0a4090000105102000000060030440c0080881c00c020400200204004004100060881b0040204
  | 5, 4 => 0xa020a40c812008040000002d2500202a610240400314414000000320480201a8082402004004080080082d250020100000003481048040000001d444020100082206004144180064083800000030020020a002004128a801010000000200182206004004129020900001001070020020c00300410008288150105206000822074041481c000000180100101000822060042041a9820901000c81060020220600200412a240100800801040020220600000006a003100d2440201a6102404004004040080881800401040019020c0040041c0042081800c0105a608240200000010008088180084103a020a40200000004000000380000003
  | 5, 5 => 0x190440201001002094c2048080000001800000030021020600204400000000220480202000000080021040c0020082104402010020020c000000140042081c00c02044090040548104806884010200000003
  | 6, 0 => 0x2002054041480400828838000000500000006002004080000001000000030020020a0000001400000038000000700200208002144080000001d14c02000000000c00028404000508100000007a2a10400c0018800000000080105101a6082404003144140000002c00c020000210202000084040000003001051010020a2000000001600601005440220000200208000000100000001d1081200000000080040440ea003100000c0105a2824400000000028082900000000040020a20400000004008008100000007a8102403453008001c01100000000030020a2040030040180051000000000300004202812008080000002d14c0200
  | 6, 1 => 0x80209481048058a4290000000006000822040040041000050810000a1010000000c004004000000002001051000020020e000000080060082801001008418a4000000000c00600828000000200000006000000040001080800000060020020c00400404006008280105101a40824000000001400000038000000200082204004004080080082000000030000000a004004080084080d150020040900400000000180000002d1500202002002080002840400828815148020000000006000284020a6010000000003000000000000000c00600820010110300000006003004100000002000000050020a2020000000c008008152440201
  | 6, 2 => 0xa800c400000000000060082300852000500440000008408000000200080101000000080000000c000000180100106a6102401450388000000001800000060000000c004204040000002001011030002420400000012106010000000004a2a004000000000d802010000041103002022060000001000408808000000400000006000000100080082001001070010a20200400418000000180105106000000080000001c0080082540412000000000600000004002008080105105a018a4000040440c0009080800000038290040105028800000108084806200a48804000000001c0000000800000050000000e00400408000000380000003
  | 6, 3 => 0xa0000000ea003100828062000000c2040040440c00000025140a200a4082404000000080000001c00c020000000001400188000000001800000030000000600000008000000300000003000000090002880000828800000000762814400004004080000001d30412000000000a000000180000001515002000019020000000010000000351500201000000060000001c00828810008410200024202c02148000040881000000030020220600008404246290020480200629024000040040800010810000000400180208000000180000002514c020000200204000000140080083801001050020a20f00018800000000180100102
  | 6, 4 => 0x30044008521080288409005244020000202207400188020a01100001051010010020200200406a0031005150020000000006c0100800002088080000007800044000e018800000000200000004600144000000000e0a641000000000300000008000000100000001800000030000c2020000000c0000003800000000000000c00000018008408080000003000000080041441c0000000d44022000000000c123008000000001d40062000000000c004004000000002801001040000000e12314800008008080100107000000000000000c0080082530412000000000b453008000000002800000050000000c842008000000003c140a200
  | 6, 5 => 0x802080000001c0060082000000050020a204000000180005080d14c0200000000020000000a9820900801011038290a40000000014000000200000005a290040149100800008088180100101a020a40000200408000000180000003000000060000000c000000320480201002002080000000c000000300000004000000094420480000030808000000180108400000000100000001800c01040020020e000484040080080d20412000000000800000012982090000000003002002020040041000000030004010400000007403148000000001800c0104000000060000000c0082880859002000000000e00018408000000141481200
  | 6, 6 => 0x20a200001004040000002000000034090040000400408006288052440200a018a400000000080000003d30812000000000c0030440c0001080848c520042908402000384002c601000001210200000009052048000080080d1081200828044000000000c0000001d3041202409004000010440c000000080000007a800c4000030440c000000280000004000000080000000ea02090031481200a018a4000000000c008008080105106628044000000000692801000000000100000006000484040000003000000070020020c000284080080080d30412010000000d481048000000001800000010000000c852108002c4010000000004
  | 6, 7 => 0xa61024055010480400600800000a1020008020800028408000000100101103a018a400000000100000000800c51050000000a00000008000000300000007a000c40012300802a0031000010010182900400000000140000002d1412200000000020000000400408800000210120880401501048080060881800000050000000a0001840a0a4290000000006000142020000001e922010000000006a2990401480188029020900000000040020020c0000000400000010008010282814400000000058a429000000210200082205000188000000003800000030020a203000188000000001000000040000420400414404008008080080104
  | 6, 8 => 0x1822060000001e9020900800c11030000000a00000008000108080000006a020a4020000000d08401003140220000100204004144040000003800000030000000c0040041208601003140a200a010a400000000100000003000c110300000006000000140060881800021020020020e0000840a8a0110000041103a2a0040000000018006288000000005000000060000001400000010000a10100000008004144040060082000000048018a400000000000080881d244020000182206164008000082883001051076281440006008800000000251081200000000080000001000000010000000500000006c0214800008008240002200
  | 6, 9 => 0x200202000184080082880800000050020020c004004000082883400c4200409004014530080200051000000000709014400000000180000002000000050010a2020000000e9020900001011030000000600000012902090050105200000000020000000c000000380000003801004000000001a926010000101103a61024020000000c00000028000000700000006003004140082881000000000000000e004004058a0110000105106000000080000000c00000018000000782882400004004142c40100000c11030020020c41100808000000180000004000000020000000a80629000010010482980401003008000000002414c0200
  | 6, 10 => 0x80209501048042c801000000000103004401442048000000003000000030000000800414418004288080000007a600c400000000168a40100001001050000000a0000000a000110004802200409004014c104800002088080105102a010a400001004100082883d150020000208205051048000000003800000040000000200414404004008100000006a808240000400406a003100514c020000100204004004100000003d30062000020a204812008000000001d2041200628824000000000c000000080000004000000080e0288000040880d2500200002002050530080000010808000a1020000000c00028404000000202806200
  | 6, 11 => 0x6000000040000003000000010000000600000014008008100000001000000060000001a8a801000010510200080209500188040080082000000010020020200420418822010000041101000000094c2048040000002800061020000000f4021480000000018000000700000008004144168a80100000000040000000c004004080000000d1402200000000060000001400000018010510000200204000000098a40100400c52000000000200400402a040900b1402200000000060040440e8a60100000000030020a2040030440e8082900500c52000000000600400410008008100101103000242030030080000600820000a102
  | 6, 12 => 0x6290040000414400008008200100100000000060000000e00031000000000300000008004204080080881800000030008020800008408006088180006102a2a0040400000008008008300000006000000060000001e0a62900001001040000000a0000000c00800800000000300202206000000140042880d00c52000000000a001044080000001800c0100801004000040041400000024004020000000006000000100000001058802008280c400000000100000002000000030000000d491008000001080d3006200000000060040041c000000280000001a2102403051048000080080800000050010020400314414008008080000004
  | 6, 13 => 0x142040000000c000000202802200000000094c204802a00310000000003601084000040041c82201000000000707014400000000080000002801041010000000000000018000000280000000002002080040040800800835308120000100202001044060003100001051050000000f454008000042080c000a20000180208000000100000001800000048280c4000000001c0000002001001050010a204004004029020900420c0200a4880402001004060a6010000000002000000060000001c0000001800000040020a20e0000000c8220100a048020100000009481048028a80100000000054090040400000010000000180100104
  | 6, 14 => 0xe0000000c004008000000006a600c401053148000082880a04802008298040000000010000000183806200002002040000000c00828833000620000000004004144080000002001051050021020d4d0088000000000800000030000000800018406a04090000100101001002020000000c008288080000006000000060e008800002008200000006000000050501880000000028010010500200205053148000000002d4006201000000060040041000000028000000600000002c50188000000003d30812000000000641100800000000380100101000000060000000800600820000a102000000060000001e8a0110000000004
  | 6, 15 => 0x4003004100080082000000058298a4000000000c00420808000000300000008004004102460100000000050000000600000000008008380100104a2a104000000001c0000002000c01040000000e004004080000002800000030020020305300802984090000000003a400c4000000000c0001080800000058000440000000018008008200000001000000050020080000000018008110282980400000084080000001000000038010a4010531480014031005250020200000008000000168a09100001081020020a204000000140082880c000a200001802080042040a0a62900000000030000000800400402000510000000003
  | 6, 16 => 0x600410408004208080108101000000080000001c0000002800000048298040000000014000000280000005000000060000000c000000300000003000000020004840800000018000000380180401002008000000002000121020000c202001004100000002801011030000000200000014000000180000003000000070531480000000022048020000180208000000040080083c00c020000202206411008000000001a1484202a800c4000040040400000028000000382980401502048008220100001001060000000c0000001c000000300100101000000080000000c00000025140a2000000000600000010008288100000005
  | 6, 17 => 0x60010440800000018000a100000142040000000c822010000000004000000080040041c00828812148420100218200004144060003100001001040000000b454308028a0510040040200a6804400004004040080083800000030000c2020000001298209008000000400000006120388000000003000000040000000c00300414000000200000005000822060000000e902090154006200000000060040041400030808000000500082206004004008220100001051020020020b403148028a80101520062004290840000414418004008200040104000000080000000c0000003540412000020020345300800000000252041201
  | 6, 18 => 0x62804400004004080000001d1500202000000060000000c000000300000003000000075010480000000020000a1010000000b40414808000000200000004a2a00400000000140000002800c01046281440148104800000000200000007000000060000000c2407100500852000000000a0000001c0000003001001050000000800000018000000180000005801084000010440c00090808000000700000007003008000001080520412000020a20200000000000000200100104000000060000000c0000001d01052010000000a0000000e90209005150c20000000009403148000000002000000030000000600000010000000180000001
  | 6, 19 => 0xc8521080000400820000a101000000080000000c00000018000000300000008002004128840900800411002088040000000010000000280000003000000060000000e9840900800000050000000a162008010a4210000000001000000080000001c140110021484200801804000000000c0000002000000050000000945200802006010051402200a40824000000001400000020010510280180400000000100000002000000044290840105314800002088000108101000000064110080800600820000000500004202000000140000001800000030020a20a00018404004008000000003
  | 7, 0 => 0x200000010000000380084101000000000000000c0084081000c01000000000800204400000708000000003000042000000000400840800000000400000008003204000000001000000060000c20000214400000000080000002000802000003840000800800000000100208200003004000000002000000050010a200000084040000001000000020010020000000008000708000000005000000040000000400000018010410000000006000000040000001000000040020a20000000018008208100000005001902000000000800010800000000200102200003144000007080000000030000420000000010000000280000001
  | 7, 1 => 0xe000000040000001800411000000000a0000001000000018010410000000000003144000000000800000010000000800018400008008000040102000000080000000c000308080000007002102000030040000000008000000600082200000000080080081000000070010820000038400000000080012101000000060000000c00428810000000300000006003104000000003000000040020a20400300400000508000000002000802020000000800070800000000400100200000000040040080000c01000000000a002144000000001000000040000000c004144080000001800811020001420000100400000108100000004
  | 7, 2 => 0x10a200001004000000002000c0100000242000032040000000020000000100000004000000080000003800000060000000c000184080000002800021000000000c00000008000000200081100000000060000001c00000018000210000000006000000140082080000000060000000a000000140000001801001010000c200000000140000003000000060000000800400400000000180041100000000020041040000000010000610000000002000000180000001000c0100000000060002840400000020010410100200200003004000000002800000040001c20000000010000000080000001000000020000001000000020000a100
  | 7, 3 => 0x400010800000000700108200004104000000002000000010000c2000000001400000038000a10100000008000000140042880800000030000000a0000000c0001081001001000000000a00000004000000000000004001082000000001400000028000000000014200000000080000000800000030010820200214400000000200000005000000080000001400408808000000700082204000000100001080800000060000000a000000040082080000000030000000e00000014008008100041100000000020000001000030810000000400000002000000100042080000811000000000800000008000108000000004
  | 7, 4 => 0x1082000042040000400800010c1000000000800000014000000100002102000242040000001400010800004110000000006000284080000003000c81000000000800420400000000380000002000000000000001c00000030010510100000008000000100000001800841000000c20000028408006288000000003000000040000000c00800800000000600200202000000100000001001051000010820000038400000308000006100000000080000000c00000020000000300000008000000140001080801001000000000c000184040000002800000040008220000400400000000280000005000000040000000c000000300100100
  | 7, 5 => 0x80000000c0082081000c5100000000060000000c0000002800000050001c2000000001000000020000610000000004002004080000002800000040001420000018408000000100000004000000040000000c00208810000000100000002000184000000000800000020000c2000000000c0000002000c510000000008004004000009080000411010000000a000084000000003001081000000000c000000000000000800000030000000600200404000000380041100000000080001840400000028010810000000006000000080000003000c41000000c200000000140005080000000030018020000420404000000080000000
  | 7, 6 => 0x2000284040000002800000040000000a00430400000000200000004000000060010040000400800000a1000000000a0021040400000030000610000000002000084040000001800061000000000400204400000308000000004000000060000001c0000002000000070000000800048404000000280000005000000060010440000628800000000600014202000000100000003000000020018a200000000100000000800000040010a200000000100000003800841000000000a002004000000003800c51000000000a0000000c0000000800000060000000600314400000108000000001000000080000000c000000380000001
  | 7, 7 => 0x2182000000000c00000028000a100002002040000001400030800010c100000000020010040000840808000a10000100200000000100042080000000030000000c0002840000000020000000400000002000000000000000800801000000000c00430400000000000000002000142020000000c0005081000000040000c2000000001000000018000000100000006000000080003081000801010000000400420400000000100100102000000080000001000000028000000300000004000084000003080800061000000000c000000100000001800021000020a2040000001c0000002800000060000c20000000004000000200000005
  | 7, 8 => 0xc0002840000000020004010000000008000284040000000800000040000000a0020040000000018010c1000002420400400400004288000080100000000020000000c00000008000a10000000008004304000000002800851020000000e00204400000000080002100000000060000001000010800004010100000006000000100000001800000040000000600028400000108000100101000000060000001400000018000e100000000060000000c006288000000000000042000000001000030800000a1000020020000430400000000300000002001802000000000c0005080000000040000000600008400000000180100100
  | 7, 9 => 0x800000010000000100000003000142000000000000000018000a1000000c2000000001400000008000000400014200000000040020080000000040000000a0000840000000030008010100000000001004000000001800801000000000800000008000000200000002000822000021440400000028000000300000006000000140020080000000060010220200400400000108080006102000000060000000400000018000000300000006003104000000002800000040000000800000014000000100000003000042020000001c000000280000001000000080000000c0001080000801000000000400000004000000080080100
  | 7, 10 => 0x10a2000000000c00208800000000400000008000184000000002800061000010a20000028400000000180081100002182000000840000000020000000300102200000084000000001800000040000000a00000014000000000085100001022000000840000050800000000400000006001044040000002000000000000000a001004000000001800000030000000a00000010000508000000003
  | 8, 0 => 0x400000000000000000000004000000040000000000000000000000000000008000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def NN : Nat → Nat
  | 2 => 20
  | 3 => 76
  | 4 => 144
  | 5 => 192
  | 6 => 280
  | 7 => 160
  | 8 => 19
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 8
  | 4 => 91
  | 5 => 342
  | 6 => 1276
  | 7 => 680
  | 8 => 18
  | _ => 0
def facts : List SliceFact := [(Restriction11.dom, Restriction11.roots, Restriction11.goal, 8), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 6), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 244, 8, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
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
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 244 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 240 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 244 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)) (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 8 12 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 20 → dat.check 2 i = true := (range_split z2_0 z2_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_72 : ∀ i, 72 ≤ i → i < 76 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 72 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 76 → dat.check 3 i = true := (range_split (range_split z3_0 (range_split z3_12 z3_24)) (range_split (range_split z3_36 z3_48) (range_split z3_60 z3_72)))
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
private theorem z4_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 132 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 144 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60))) (range_split (range_split z4_72 (range_split z4_84 z4_96)) (range_split z4_108 (range_split z4_120 z4_132))))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 192 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 z5_180))))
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
private theorem z6_276 : ∀ i, 276 ≤ i → i < 280 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 276 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 280 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132)))) (range_split (range_split (range_split z6_144 (range_split z6_156 z6_168)) (range_split z6_180 (range_split z6_192 z6_204))) (range_split (range_split z6_216 (range_split z6_228 z6_240)) (range_split z6_252 (range_split z6_264 z6_276)))))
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
private theorem z7_156 : ∀ i, 156 ≤ i → i < 160 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 156 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 160 → dat.check 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → dat.check 8 i = true := (range_split z8_0 z8_12)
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
end Restriction24
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8e8c8c8c8ea88e888e888c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 6, 70)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312082531822081085447623209568998836360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114773

theorem PEqualNP.Outside.L_meta_114773 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822081085447623209568998836360 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822081085447623209568998836360 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822081085447623209568998836360 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822081085447623209568998836360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114773.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
