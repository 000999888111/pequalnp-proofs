import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114959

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
def dom : Nat := 0xf0f00000000000000000
def goal : Nat := 0xe0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 77), (70, 71), (70, 78), (76, 77), (76, 78), (68, 71), (68, 77), (68, 78), (69, 79), (70, 79), (76, 79),
  (68, 79)]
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
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe080000000000000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 13, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe800a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0a00000e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(4886793063879824342769790856724480, 69, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xea00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff00000000
def goal : Nat := 0xe8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeae8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46),
  (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (32, 35), (32, 37), (32, 39), (32, 43), (32, 45), (32, 46), (32, 51), (32, 53), (32, 54), (32, 57),
  (32, 59), (32, 61), (32, 62), (33, 63), (34, 63), (36, 63), (38, 63), (41, 63), (42, 63), (44, 63), (49, 63), (50, 63),
  (52, 63), (56, 63), (58, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0x3333333300000000222222220000000011111111000000000f0f0f0f000000000c0c0c0c00000000030303030000000000ff00ff000000000000ffff00000000
  | 1 => 0xa0a0a0a0000000008888888800000000808080800000000077777777000000007070707000000000555555550000000044444444000000003f3f3f3f00000000
  | 2 => 0xe8e8e8e800000000e0e0e0e000000000cccccccc00000000c8c8c8c800000000c0c0c0c000000000bbbbbbbb00000000aaaaaaaa00000000a8a8a8a800000000
  | 3 => 0xf3f3f3f300000000f1f1f1f100000000f0f0f0f000000000eeeeeeee00000000eeee000000000000ee00ee0000000000ecececec00000000eaeaeaea00000000
  | 4 => 0xff00ff0000000000fefefefe00000000fcfcfcfc00000000fafafafa00000000fafa000000000000fa00fa0000000000f8f8f8f800000000f5f5f5f500000000
  | 5 => 0xffffa0a000000000ffff888800000000ffff000000000000ffa0ffa000000000ff88ff8800000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x24880006306024923fff0870e0e38ffff83f80ff03ffffc003fff
  | 1 => 0xdb57fff9cf9c581220000070e0f644fffe7060116d9fffce7cf87
  | 2 => 0x49300018c183c7eddfffff8f1f092a00018c18e9ffbffffffff8f
  | 3 => 0x1fffffffffffff
  | 4 => 0x200000000386dabfffce7ce2c09100000387060000000000000
  | 5 => 0x20000000038001000000001c092a00018c18e80040000000070
  | 6 => 0x260000063e00010600003003e0092a00018c18e804c800001c3f3
  | 7 => 0xdb77fff9cf9fdec99fffce0c1e124c00063060f04dd8000c7cff7
  | 8 => 0x4a000018ce00020a0000c00ce0124c00063060f1fb77ffffe3c7c
  | 9 => 0x71c0001f01fc037fe000f7ffffdb6e0007bc78f896e800319f3fb
  | 10 => 0x7e00001ffe0003f00000fff0001c700007c07f00e380003e03f80
  | 11 => 0xfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x892212242800020008408000000e383d80be00000fc003dbf
  | 1 => 0x152494c9850000a924a64c2800000000000000001924634685
  | 2 => 0x3365ce5cb50001120a50a18000089052850c00003b6d6bd78f
  | 3 => 0xfffd12c84488d7ffe44d1091257fff00200000200006ecbbdbb6a
  | 4 => 0xfffe2494a14387ffeedf5af5e7ffff76fad7af3ffffb37d4ad59f
  | 5 => 0xffffbffef7effffff9b6e72e5ebfffab6dacd9ebfffd5b6d66cf5
  | 6 => 0xfffff81ffe1207fffe38f84fe83fffefffbdfbfffffffffffffff
  | 7 => 0xffff76ddeddbd7fff9b6e72e5ebfffcdb73972f5fffffffffffff
  | 8 => 0xfffff81ffe1207fffe38f84fe83fffefffbdfbfffffe6db9cb97a
  | 9 => 0xffffc71f09fd07ffffffffffffffffefffbdfbfffffffffffffff
  | 10 => 0xfffff9bffe36afffffc0fff0903ffff5f7d37f75ffff9f7e37fb5
  | 11 => 0x1fffff5bffd35a
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x9e350f4aa885c4ae785c4aa250f4aa76104aa75d14
  | 4, 0 => 0x2a9e55915b2975545676d65515aa79153d6a9d65515aa79143d6a9e56115ae775c396a9dd6515aa7953456a9e45505aa7795456a9d34505aa75512d6aa215515aa2754456389d5515aa79193d6b9e15515aa7656456a9e14d15aa785c456a92254f5aa99153d6a9d444f5aa7758396775c6ce5
  | 5, 0 => 0x277552805aa795d5516aa77554426aa7755450601d551040502a755281502a9dd651502a9e54d1502a9dd4475aa791d5516aa791d5116aa775544369e48dd5516aa77dd5516aa781d5516aa775944f6aa77554486aa775544a6aa77554456aa77554916aa785d5516aa975544f602a9dd54a5aa791d54f6ae775544e6aa799d5516aa7756551602a9d11c45aa775344e6aa775c44e6aa77554446aa775544d6
  | 5, 1 => 0xaa79554d160277511c0502a9dd2875aa77585516aa7755446602a7511c15aa77554d16a9d71a5516aa775544e6aa775544c602a9e454f5aa79645516aa7755449602a9d65515
  | 6, 0 => 0x2a9dd5515aa77554d16aa775544e6aa795d551602a9dd4475aa791d5516aa775544a6027755440502a9dd54a502a7554415aa77554446
  | 7, 0 => 0x2a9dd5515
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd8a498c7a85fd234825231c6787a9942540d3a064fe7a8d8
  | 4, 0 => 0xe2e4c1fc9c796e6097e753da9474b50a8b04351c88318fa27e922a6e764426866b8020fc6a07a6dc63093fa4621d4f945fc8218f54674b5551b5ad314a5218c84204230a34a47d2b2ba80cc32b33fd3d218c960b2106d3a41fb99a5f129b49840d7b1f0809c3a34201967c07
  | 5, 0 => 0xc8ee5ffdc592e74cc39714feb636e813b54d51dab3ec336aa1ac6481a136edc09e0938469690a3ad9474b50a8d8e300c8d22a3db8b04351c82f5153782179edc789b2be977d8198f734a33a3714e61556b8020fc6a07a6dc68c29ff7664c34905a090f2859e1078f51bb196a4cd5ff054b109c0249735716482a51af466a38fd4653e988450ed66b399c8e0b276a236f2624cde223f9ff8f1f9a01831f939a9e1a897fa118b3a7fb157e8acb14f8c8640ac6ab6406fc9ee1
  | 6, 0 => 0xcb5058dba1ac64819e09384682179edc68c29ff7664c3490466a38fd2820a0302624cde21679ec4e0ac6ab64
  | 7, 0 => 0xcb5058db
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe49b0306cb5058dbbea8cc3eb6bf3db5a5ef90b4a2d538569d2ab1a49b3737b87b7478ff62cd90ba597f4ce456953e305684deaf5330063d497addd34976ed55321775d2276a87601e52d9e60868d41f08155436
  | 5, 0 => 0xfdcbb879fd6dbe1ff3240c55dbe8a029d05a0d36cb5c366bcb5058dbc4663467b6bf3db5afc0af2d9b9c987295e4f9288c6a55fe8ac917f6884c27bc83fce5d46d3e86cb6c82f4996b17e37d6a94af7a6622dd58626c4d7556953e304d00bdba4976ed553d89100138915a4734d24ccf340607e1306abf262820a030228c3a612170acf61e52d9e61e08803c1679ec4e144db43410d3f5ce10abdce00e04d08805d03a3e048b5e8f00422fa7
  | 6, 0 => 0xfdcbb879fd6dbe1ff3240c55dbe8a0299b9c98728ac917f66c82f4994d00bdba34d24ccf340607e105d03a3e048b5e8f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x20a9613d73c
  | 5, 0 => 0x22ac62a281bc1306cf0509
  | 6, 0 => 0x8ed442
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 27
  | 5 => 46
  | 6 => 11
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 43
  | 6 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 45 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 36 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 45 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_36 : ∀ i, 36 ≤ i → i < 46 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 36 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true := z6_0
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eaa800000000eae8e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 41, 105)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8e8a8c8c8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446744069414584320, 5, 37)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (96, 99), (96, 101), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (97, 111), (98, 111), (100, 111), (102, 111), (104, 111),
  (106, 111), (108, 111), (96, 111)]
def dictW : Nat → Nat
  | 0 => 0xaaaa000000000000000000000000aa00000000000000000000000000a0a00000000000000000000000008888000000000000000000000000555500000000000000000000000033330000000000000000000000000f0f00000000000000000000000000ff000000000000000000000000
  | 1 => 0xee00000000000000000000000000ecec000000000000000000000000e0e0000000000000000000000000cccc000000000000000000000000cc88000000000000000000000000cc00000000000000000000000000c8c8000000000000000000000000c0c0000000000000000000000000
  | 2 => 0xfaf0000000000000000000000000fa00000000000000000000000000f8f8000000000000000000000000f0f0000000000000000000000000f0a0000000000000000000000000f000000000000000000000000000eeee000000000000000000000000eecc000000000000000000000000
  | 3 => 0xfff0000000000000000000000000ffcc000000000000000000000000ffaa000000000000000000000000ffa0000000000000000000000000ff88000000000000000000000000ff00000000000000000000000000fcfc000000000000000000000000fafa000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xfeffff1abff25ecff9c7c7ff07f
  | 1 => 0x10000e00000000000000000000
  | 2 => 0x20006004000c002000300400060
  | 3 => 0x20006005400da02000301500368
  | 4 => 0x40018008003000ac01b79500368
  | 5 => 0x4c018e080030013006382600c70
  | 6 => 0x7001f00e003e01b807bc2680c77
  | 7 => 0x7c01fe0f403fa1c407c3b800f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8148000a925800c8c6800703b
  | 1 => 0xff7eb7ffee1613fd32197f95129
  | 2 => 0xffab6d3ff42d03feadb4ffc4a60
  | 3 => 0xfff1f89ffdfdefff37397fd5b69
  | 4 => 0xffcdce5ff83903fffffffffdfed
  | 5 => 0xfffdfedffe3f13ffbfbdffe6e72
  | 6 => 0xfffbfdbffe3f13ffbfbdfffffff
  | 7 => 0xfffdfedfff7fb7fffffffffeff6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xd52074e51874d4d874d51674f51474d65074ed1864d35874d51274b51874dd1874d51c74d52244d55874fc9874d51874d5d874d61854a3d874
  | 4, 0 => 0xd50e24d518712834c385354628ea0d51834d518702ea8c38575461c6bed51875d51872aeb3461d7faa30ebac518750518702775461d754930ebaa4587506a8c3a6a8c391754620ebaa30e65
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfbf7e8d2f6b36b68d6f83ca5cd3337fdc80b5792ba9c79d7b3ba84cdaf04bcc8984c60ab762190e372276972644bbe5d6398808b59a9ee645012e91a3f7e256e11f3160c0d728911009ba2f2
  | 4, 0 => 0xeefb2e1ceabe6051e7ff0fa7d0cb992cceaa5551cd5f40bac4f0dddabf6fb868a884d7f8a7c12422a32987418fab096572e6bba7575b7ecb5605db4352db954552d57e073f7e256e3cc9bd3e2fa6186c03fbf3fe
  | 5, 0 => 0x3f7e256e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 32, 5, 112, widthAt, 1, 32, 0,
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 32 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 32 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 6 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 6 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 6 :=
  dat.lower 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeaa8000000000000e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 41, 105)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa80000ea880000e8a80000c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 5, 37)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xe8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800c800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 41, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeae80000c8c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction14.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xff0000000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (113, 115), (113, 117), (114, 115), (114, 118), (116, 117), (116, 118), (112, 115), (112, 117), (112, 118), (113, 119), (114, 119), (116, 119),
  (112, 119)]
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
end Restriction16
namespace Restriction17
def dom : Nat := 0xff000000ff00000000000000000000
def goal : Nat := 0xe8000000c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 85, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeae80000eac800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 81, 89)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0x22220000222200002222000022220000
def goal : Nat := 0x22200000220000002220000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (21, 53), (25, 57), (25, 89), (29, 61), (29, 93), (49, 53), (49, 57), (81, 89), (85, 93), (85, 117), (113, 117), (113, 121),
  (17, 53), (17, 57), (17, 61), (17, 89), (17, 93), (17, 117), (17, 121), (21, 125), (25, 125), (29, 125), (49, 125), (81, 125),
  (85, 125), (113, 125), (17, 125)]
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
end Restriction19
namespace Restriction20
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaa80000aa880000aaa8000088880000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181481159841763670529406540001512521728, 17, 19)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0x33330000333300003333000033330000
def goal : Nat := 0x22200000220000002220000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370289960440917632351635000378130432, 52, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff000000ff0000
def goal : Nat := 0xe8000000c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc, 30)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeac8000000000000c8c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 81, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eac80000eae80000c8c80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (25, 27), (25, 57), (25, 89), (26, 27), (26, 30), (28, 30),
  (29, 31), (29, 61), (29, 93), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (16, 19), (16, 22), (16, 23), (16, 27), (16, 30), (16, 31), (16, 51), (16, 53),
  (16, 54), (16, 57), (16, 59), (16, 61), (16, 62), (16, 83), (16, 86), (16, 87), (16, 89), (16, 91), (16, 93), (16, 94),
  (16, 115), (16, 117), (16, 118), (16, 121), (16, 123), (16, 125), (16, 126), (17, 127), (18, 127), (20, 127), (21, 127), (25, 127),
  (26, 127), (28, 127), (29, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (81, 127), (82, 127), (84, 127),
  (85, 127), (88, 127), (90, 127), (92, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (16, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000aaaa000000000000aa880000aa880000aa880000aa880000a0a00000a0a00000a0a00000a0a0000055550000555500005555000055550000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f0000
  | 1 => 0xffff0000ffff00000000000000000000ffff000000000000ffff000000000000ffcc0000ffcc0000ffcc0000ffcc0000ff000000ff000000ff000000ff000000fcfc0000fcfc0000fcfc0000fcfc0000f0f00000f0f00000f0f00000f0f00000eeee0000cccc0000eeee0000cccc0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2008800000000000e0000e061fbb7ccdffffffffe3e39ff0383b6ddb777ffffffe73e7cf39fcfcdb66d99fffffff39f3879cf87c7
  | 1 => 0x2489222000000063060c3180c0c0448332000000001c1c600fc7c40800400000000003800001c0000000048000000000000000071c0
  | 2 => 0x71c38f00000001f01f00f80ff80db76ddc0000003de3df9ef1f8f924c933000000063063c3183c1c1344991000000031f30618f8606
  | 3 => 0xfff80000000003fffffe0000001f80fc000000007ff8003ffc0003ae5d790000000f98f867cc7fc6
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffff44911488448e0422e0600000001121444a9428314a030300000001528540253270929b0d00000000193264918d1838c683c3
  | 1 => 0xfffffffab5eaff6b363db593cbfffffffeedebbb56bd7ceb5fcfcfffffffdd807602d782016bd0507ffffffb97ae6d58d5b3ac6f3d3
  | 2 => 0xffffffff1e3c71f09f42f84ff81fffffffdfbf7ffdefdfbef7f9fffffffff366cdb73973e39cbe1e7ffffffffafffffffb5efffbeff
  | 3 => 0x1ffffffffff8003fffffe0010403ffffffff80fe07ff8203ffd0507fffffffdfff7ffddfbffeeffdf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xe9844
  | 4, 0 => 0xec9865e97545
  | 5, 0 => 0xeb98766ed97646ec97656
  | 6, 0 => 0xedb9616edb976070edc97660edb97260edb7606edb976370eb97656edba9767
  | 7, 0 => 0xedb9766
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xa4fe0236
  | 4, 0 => 0xb1f9d09319dc2d97
  | 5, 0 => 0x512e8d504c43a69926d7fbf4
  | 6, 0 => 0xf26ace51ecf78a18d986143ebe3e05ada8df97caa784b4801cfa7d2114fc8298
  | 7, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xfb32837efa416bc4f079be36edda1764de75406cd88127f8cfa8956bb7be1a9b91fc8535684f192a4e881c5230636524080eb180
  | 6, 0 => 0xfe5404eef063ecf1e3117d6edc6ef227d4a698e3d497c199cfa8956bcae7803dbf381b8eb83b10aab62b5b51ade09bc8ac60ad1eac5ed09eac474e3dac2fd065a5c0cc0a9b7d09e18e412908895a01b9805768a97c8cf0b479df6cc778e182fd7674ed7672f4d2be6a1bbd5f678a03375163432e44aa9d7f3f0bdc963df766653d852d2f3d535d983b0e043d38a21b01358073662cbe2c892bfaa42a2460cc0d1e7aa7141afd31741225ba79
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x2000018000080000ac51010000180000000009001010000300000c0000400004
  | 6, 0 => 0xc000040000100000000002000000000000000000006000040000000000c00006000040000100000800006000000000000000c0000a00005000000000100000c00005000000000000000200004000010000180000800000000010000100000c00004000000000000000000004
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 13
  | 6 => 43
  | _ => 0
def facts : List SliceFact := [(Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 15, 4, 128, widthAt, 21, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 15 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 15 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true := z6_0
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
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 8 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction25
namespace Restriction26
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeaa80000ea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction26
namespace Restriction27
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eaa8eac8ea880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 70, 86)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Restriction27
namespace Restriction28
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0a00000e0800000e0a00000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 5, 37)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0a0e0c0e080e0e0e0a0c0c0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320260870308994712698952717649727979520, 6, 22)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000ea000000e8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction28.lower
end Restriction30
namespace Restriction31
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00ea00ea00e800c800c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 41, 57)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0c0e08000000000c0c0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 6, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac8ea8800000000c8c8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74567682349004793905062932720, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22202220220022002220202000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370289960440917632351635000378130432, 41, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa8aaa8aa88aa88aaa8a8a888888888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 1, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction34.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22202220220022002220202000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 36, 37)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction34.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0xff00ff00ff00ff
def goal : Nat := 0xe800a800c80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(71776119077928960, 6, 22)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction37
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eaa8eac8ea88eae8e8a8c8c8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 14), (6, 22), (9, 11), (9, 73), (10, 11), (10, 14), (12, 14),
  (13, 15), (13, 45), (13, 77), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (25, 27), (25, 57), (25, 89),
  (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (29, 93), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46),
  (38, 54), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57),
  (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73), (66, 67),
  (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (81, 83),
  (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94),
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110), (108, 109),
  (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125),
  (124, 126), (0, 3), (0, 7), (0, 11), (0, 14), (0, 15), (0, 19), (0, 22), (0, 23), (0, 27), (0, 30), (0, 31),
  (0, 35), (0, 37), (0, 39), (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61),
  (0, 62), (0, 67), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91),
  (0, 93), (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118),
  (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (9, 127), (10, 127), (12, 127), (13, 127),
  (17, 127), (18, 127), (20, 127), (21, 127), (25, 127), (26, 127), (28, 127), (29, 127), (33, 127), (34, 127), (36, 127), (38, 127),
  (41, 127), (42, 127), (44, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127),
  (70, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127),
  (98, 127), (100, 127), (102, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0x11111111333333331111111133333333111111111111111111111111111111110f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0333033303330333033303330333033300ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff
  | 1 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a222222222222222222222222222222222222222222222222000000000000000022222222000000002222222200000000202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1313131313131313131313131313131311331133113311331133113311331133
  | 2 => 0x3333333333333333333333333333333333333333333333330000000000000000333333330000000033333333000000003330333033303330333033303330333033223322332233223322332233223322330033003300330033003300330033003232323232323232323232323232323230303030303030303030303030303030
  | 3 => 0x55555555555555555555555555555555555500005555000077770000777700005500550055005500550055005500550050505050505050505050505050505050444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c37373737373737373737373737373737
  | 4 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00005f5f00005f5f00005f5f00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5757575757575757575757575757575755775577557755775577557755775577555f555f555f555f555f555f555f555f55555555ffffffff55555555ffffffff55555555555555557777777777777777
  | 5 => 0xa080a080a080a080a080a080a080a080a000a000a000a000a000a000a000a0008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888888888888888888808080808080808080808080808080807777777777777777777777777777777770707070707070707070707070707070
  | 6 => 0xaa88aa88aa88aa880000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa008800880088008800aa00aa00aa00aa000000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080808080808080
  | 7 => 0xaaaa0000aaaa00008888000088880000aaa8aaa888888888aaa8aaa888888888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa08880888088808880aaa0aaa0aaa0aaa00000000000000000aaa0aaa000000000aaa0aaa000000000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa888888888888888888
  | 8 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 9 => 0xbbbbbbbb00000000bbbbbbbb00000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0afafafafafafafafafafafafafafafafafafafafafafafaf8c8c8c8c8c8c8c8cafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf00000000afafafaf00000000af0faf0faf0faf0faf0faf0faf0faf0faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 10 => 0xcc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc88cc88cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbbbbb33333333
  | 11 => 0xd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0000cfcf0000cfcf0000cfcf0000cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccccccccccccccccccccccccccccccccccc0000cccc0000cccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 12 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e000e000e000e000e000e000e000e000dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdddddddddddddddddddddddddddddddddd55dd55dd55dd55dd55dd55dd55dd55dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
  | 13 => 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaea00000000eaeaeaea00000000eaea0000c0c00000eaea0000c0c00000eac0eac0eac0eac0eac0eac0eac0eac0ea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 14 => 0xee00ee00ee00ee000000000000000000ee00ee00cc00cc00ee00ee00cc00cc00ececececececececececececececececececececccccccccececececcccccccceca0eca0eca0eca0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeac8c8c8c8eaeaeaeac8c8c8c8
  | 15 => 0xeee0eee0ccc0ccc0eee0eee0ccc0ccc0eecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccceecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaacc00cc00ee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00
  | 16 => 0xeeeeaaaaeeeeaaaaeeee0000cccc0000eeeeaaaacccc0000eeeeaaaacccc0000eeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000eeee0000cccc0000eeeceeeceeeceeeceeeceeeceeeceeeceeeaeeeaccc0ccc0eeeaeeeaccc0ccc0eee0eee0eee0eee0eee0eee0eee0eee0
  | 17 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0f000f000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeee00000000eeeeeeee00000000
  | 18 => 0xf300f300f300f300f300f300f300f300f1f1f1f1f3f3f3f3f1f1f1f1f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c0f0e0f0e0c0c0c0c0f0e0f0e0c0c0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 19 => 0xfa88fa88fa88fa88fa88fa88fa88fa88fa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888f888f888f888f888f888f888f888f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f555f555f555f555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f300000000f3f3f3f300000000
  | 20 => 0xfafafafa00000000fafafafa00000000fafa0000fafa0000fafa0000fafa0000fafa0000f0f00000fafa0000f0f00000faf0faf0faf0faf0f8f0f8f0f8f0f8f0fac8fac8fac8fac8fac8fac8fac8fac8faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaac888c888c888c888faaafaaaf000f000faaafaaaf000f000
  | 21 => 0xfcecfcecfcecfcecfcecfcecfcecfcecfcccfcccfcccfcccfcccfcccfcccfcccfca8fca8fca8fca8fca8fca8fca8fca8fafafafafafafafafafafafafafafafafafafafafafafafaf8f8f8f8f8f8f8f8fafafafafafafafac8c8c8c8c8c8c8c8fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafac8c8c8c8fafafafac8c8c8c8
  | 22 => 0xff00ff00ff00ff000000000000000000ff000000ff000000ff000000ff000000fefefefefcfcfcfcfefefefefcfcfcfcfefefefeccccccccfefefefeccccccccfefe0000fcfc0000fefe0000fcfc0000fefe0000cccc0000fefe0000cccc0000fefafefacc00cc00fefafefacc00cc00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 23 => 0xff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ee00ee00cc00cc00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00c800c800c800c800ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff008800880088008800ff00ff00ff00ff005500550055005500
  | 24 => 0xff88ff88ff88ff888888888888888888ff88ff88ff88ff880000000000000000ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55dd55dd55dd55dd55ff550000ff550000ff550000ff550000ff33ff33ff33ff33ff33ff33ff33ff33ff33ff3300000000ff33ff3300000000
  | 25 => 0xffaaffaaffaaffaacc88cc88cc88cc88ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00cc88cc88cc00cc00ffaaffaacc88cc88ffaaffaacc88cc88ffaaffaa00000000ffaaffaa00000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000000000ffa0ffa000000000ff88ff88ff88ff88ff88ff88ff88ff88
  | 26 => 0xffccffccffccffccccccccccccccccccffccff00ffccff00ffccff00ffccff00ffcc0000ffcc0000ffcc0000ffcc0000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00000ffc00000ffc00000ffc00000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff88ff88ff88ff88
  | 27 => 0xffeeffeeffccffccffeeffeeffccffccffeeffeeccccccccffeeffeeccccccccffeeff00ffccff00eeee0000cccc0000ffee0000cccc0000ffee0000cccc0000ffeaffeac0c0c0c0ffeaffeac0c0c0c0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe000000000ffe0ffe000000000ffccffccffccffccffccffccffccffcc
  | 28 => 0xfffc0000cccc0000fffc0000cccc0000fff8fff888888888fff8fff888888888fff5fff555555555fff5fff555555555fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ccc0ccc0ccc0ccc0fff0fff0ccc0ccc0fff0fff0ccc0ccc0fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000
  | 29 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8080ffff8080ffffa0a0cccc8080ffffa0a0cccc8080ffff8888ffff8888ffff8888ffff8888ffff3030ffff3030ffff3030ffff3030ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000eeee0000cccc0000fffcfffcccccccccfffcfffccccccccc
  | 30 => 0xffffccccffffccccffffccccffffccccffffcc00ffffcc00ffffcc00ffffcc00ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000ffffaa00ffffaa00ffff8800ffff8800ffffa8a8ffffa8a8ffffa8a8ffffa8a8
  | 31 => 0xffffffff55555555ffffffff55555555ffffffff00000000ffffffff00000000ffffffaaffffffaaffffcc88ffffcc88ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00cccccc00cccccc00fffff0f0fffff0f0fffff0f0fffff0f0fffff0a0fffff0a0fffff0a0fffff0a0fffff000fffff000fffff000fffff000
  | 32 => 0xffffffffffffffff0000000000000000ffffffffddddddddffffffffddddddddffffffffccccccccffffffffccccccccffffffffc8c8c8c8ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffaaaaaaaaffffffff88888888ffffffffaa00aa00ffffffff88008800ffffffff88888888ffffffff88888888
  | 33 => 0xffffffffffffffffddddddddddddddddffffffffffffffffccccccccccccccccffffffffffffffffc8c8c8c8c8c8c8c8ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaa00000000ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff00ff00ff00ff00ff
  | 34 => 0xffffffffffffffffeeeeeeeeccccccccffffffffffffffffeeee0000cccc0000ffffffffffffffffe0e0e0e0c0c0c0c0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6cd9b36d99999fffffffffffff39f3879c3ce0739f3f0e1f1c3c1cd2a74a9a547457ffffffffffff873845c3e611d873878b03f2063638f1e3c71e1e1fffffffffffffc1fc1fe0ff07fc1fc03f803f00ff03f80fe07f00ffffffffffffffe001fff0007ffe001fffc0007fff
  | 1 => 0xd952ed5b226eeafffffffffffffce0c8867cf23bce0c011e7e7cc6eca952859111103ffffffffffffe706443221900670600810102002fbf6eedf7e6e77ffffffffffffcffcffe71f3f1cffcfff87cf0fe77dbbf6efb73f37ffffffffffffe7fe71f3ff9c7e7fe7e3c3ff878f
  | 2 => 0x4040004442000000000000000000003800380000001c0c38067fefdf9ffddddcfffffffffffffffffc7fe3ff03fffff8f1f9e3e0f6d5ab46daaaaa3fffffffffffff39f22f913c80f39f3c589c91303b6addab6c54d45fffffffffffff9cf917cf9e4779cf802c41c880d
  | 3 => 0x204485048ccca8000000000000007003838c03b0070f07c7c78c6810224282466654000000000000003801c1c601d8038783e3e3c63408112140000000000000000000001c00e0e300ec0000000000000004080000910000000000000000000e007000000000e1e0c0000000
  | 4 => 0x5346cd5a68ecea8000000000000c87c83e78f23bc87cf07e7c7cc6a8a14285143434000000000000064064032019006406780f381e6012c59b165abbbaa000000000000319f02f8f3c0ef19f3c5f9f9f31a9224c89244ccc400000000000018c1810c7860718c18023c1c780c
  | 5 => 0xdb56ed5b6aeeeafffffffffffffce7c8be7cf23bce7cf17e7e7cc6adab76a80000000000000000000673e45f3e791d8000000000000016d50002daa0000000000000000339f22e000000339f3c580000000b2a5ca9654dcd400000000000019c1910cf864719c19e23cfc798c
  | 6 => 0x24a912a495111500000000000003183741830dc431830e818183397fefffbffdfffdfffffffffffffffffc7fffff1ffffff8ffffffe3db66dd9b6cdddcc0000000000003de3c31efcf0f3de3c067e3efc1dffbffefff7fff7fffffffffffffffff1fffffc7fffffe3ffffff8f
  | 7 => 0xfdfbb7afb733357ffffffffffffff8ffc7c73fc4ff8f0f838387393e01d807e03fc000000000000007fc0003e380007ff8000fffe0001c70e1c38c0c0c00000000000003e03e01f00f803e03c000e001c00926449124c444800000000000018c18f0c0863818c181e04040870
  | 8 => 0xfffffffff7b7b7ffffffffffffffffffffffffffffff0fe38fc73fffffdfdffbd9daffffffffffffffffffffe3ffe3ffff87f1c1e39cff7effffeddffffffffffffffffffe3ff1ffffffffe3c3e7ffffffffbf76f5ffffffffffffffffffffff1ff8f8e7f89ffffffffffffff
  | 9 => 0xffffbfbfffbbbdffffffffffffffffffffc7ffc7ffffffe3f3c7f9bf01dc07e01dc000000000000007ff8003e3e0007ff80001f9e00012cd8b265baaab2000000000000319f1ef813c70f19f3fd89c913e3ffff7f7fff777bffffffffffffffffffff8fff8fffffffc7e78ff3
  | 10 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffe9264c9924ccccc00000000000018c18f0c7863f18c181e3c1c787c
  | 11 => 0x4040000000000000000000000000000000001c00380000000000002020000000000000000000000000000000000e001c002db366cdb666667ffffffffffffce7ce1e70f381ce7cfc387c70f0604081020911111000000000000000e007001800600e1e0c0e08181
  | 12 => 0x4040004442000000000000000000003800380000001c0c380600000000002020000000000000000000000000000000000e001c0000001010001110800000000000000000000e000e00000007030e018000080800000000000000000000000000070007000000000000000
  | 13 => 0x42424000000000000000000000000000000780e381c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x40400000000000000000000000000038003800000000000000000000000400000000000000000000000000000000007800000000000000000212120000000000000000000000000000003c071c0e300000000000000000000000000000000000000000000000000000000
  | 15 => 0x20048000000000000000000000007000038c0000000000000000000000000040000000000000000000000000000000000780000000000001010021312800000000000000000000e000e00003c071f0e318000080800000000000000000000000000070007000000000000000
  | 16 => 0x2040000488000000000000000000700380000000070f060000000010200002440000000000000000003801c00000000387830000000008100001220000000000000000001c00e000000001c3c18000000004009000809900000000000000000e000071800000e00038f88000
  | 17 => 0x20448500000000000000000000007003838c03b00000000000000010224280000000000000000000003801c1c601d8000000000000000811214102120a000000000000001c00e0e300ec01c0018031001a040890a0000000000000000000000e007071807600000000000000
  | 18 => 0xb6cd9b36d99999fffffffffffff39f3879c3ce0739f3f0e1f1c3c19b6600036cc00000000000000001cf9c3c0000001cf9f8700000002db366cdb676767ffffffffffffce7ce1e70f381ce7cfc3f7c7ef06040890a0919995000000000000000e007071807600e1e0f8f8f18d
  | 19 => 0x5b54000b6a80000000000000000ce7c8b8000000ce7cf16000000024893224913331000000000000063060431e181c6306008f071e032db376ddb67776fffffffffffffce7ce1e7ef38fce7cfc3f7f7ef1e6d9bb6e9222222000000000000073e70f3f79c7e63060103030602
  | 20 => 0x200080040004000000000000000007000001c000000e0000003800100040020002000000000000000003800000e00000070000001c36d5bb56dabbbabfffffffffffff39f22f9f3c8ef39f3c5f9f9f31bb6addab6d5ddd5fffffffffffff9cf917cf9e4779cf9e2fcfcf98d
  | 21 => 0x2081020410101000000000000003003001800c00300300018003001040810208080800000000000001801800c0060018018000c001800820408104040400000000000000c00c006003000c00c0006000c000040010008000800000000000000000e0000038000001c00000070
  | 22 => 0xb6cd9b36d99999fffffffffffff39f3879c3ce0739f3f0e1f1c3c1925489524a888a800000000000018c1ba0c186e218c18740c0c19c8900440120044000000000000000c6000060c0000c60000060600004142050828202800000000000006006e03001b8060061c03000670
  | 23 => 0xfdfbb7afb733357ffffffffffffff8ffc7c73fc4ff8f0f8383873924991244931112000000000000063063c30218e06306078101021c2dbb66edb766677ffffffffffffce7cfde70f3f1ce7cffb87c70fe66c03300d803300000000000000073e000387800073e00003e38000
  | 24 => 0xffffbfbfffbbbdffffffffffffffffffffc7ffc7ffffffe3f3c7f9fefddbd7db999abffffffffffffffc7fe3e39fe27fc787c1c1c39cbf7eedebedcccd5ffffffffffffffe3ff1f1cff13fe3c3e0e0e1ce4db766d5b6e666a0000000000001ef1ef8f0e7b89ef1e1f07070e72
  | 25 => 0x200080040004000000000000000007000001c000000e0000003800100040022022000000000000000003800000e00000070e001c1c00001010001110800000000000000000000e000e00000007030e018000000000080800000000000000000000000000000000038007000
  | 26 => 0x84848000000000000000000000000000000f01c7038c000102060022223000000000000000003801c00fc0000070e061c1f00080020010001000000000000000001c00000700000038000000e00040818008888c00000000000000000e007003f000001c3818707c
  | 27 => 0x22400804c8004000000000000000707380001c00070fe60000038011200002640000000000000000003839c00000000387f30000000008000001000000000000000000001c000000000001c000000000000040010018909800000000000000000e000003800001fc38e071f0
  | 28 => 0x2081424410545200000000000003003001b80c383003001d8c3b06011224682666674000000000000003839c1c60fd80387f3e3e3c7f408912340100010000000000000001c1ce0e307ec000038000000e004480100990008000000000000000e0e7000038000e1fcc0000070
  | 29 => 0x2081020000000000000000000003003001800c0000000000000000104081020c080800000000000001801800c006001801f800c00180092a54b9255555c0000000000000c60dd06ec37f0c60c3a7636ecfc495225492a222a00000000000006306e83061b8863061d03030672
  | 30 => 0x22854a5458dcda80000000000003073039b8cc3b3073f07dfc7bc6914281022c48080000000000000183981cc006001839f830c001800820408106161600000000000000c00c006003000c00fc077c0ef004102040830b0b0000000000000060060030018006007e03be07780
  | 31 => 0x20a102841c101400000000000003003701800dc03003fe01800338125489524eacae800000000000018c1ba0c186e218c1ff4ef8ddfc892a44a925444540000000000000c60dd060c3710c60c3a06060ce44802200900b200000000000000063000030600006300003be30000
  | 32 => 0x26011004c01100000000000000031f000183000031f000018180001254a9724eaeaf800000000000018c1ba0dd86fe18c1ff4efeddff88a940a117240500000000000000c1cdce6003700c1cff986000ce04142858838b8bc00000000000006006e03701bf06007fc3bf877fc
  | 33 => 0x26055854c01100000000000000031f0039bbc03b31f0000181800013028802644880000000000000018f801cc1800018f87830c0c0000980560130176000000000000000c7c0006ef0000c7c00077f700004c02b00980bb00000000000000063e000377800063e0003bfb8000
  | 34 => 0x26ad5af4951115000000000000031f3779bbcdff31830e818183391356ad78000000000000000000018f9bbcdde6ff8000000000000009ab44a937644540000000000000c7cdde60c3710c7cffb86060ce44d580009bb0000000000000000063e6ef000000063e7fdc0000000
  | 35 => 0x410244482064620000000000000c00c006383038c00c001e0c3c0620810204103030000000000000060060030018006006000f001e001040810208181800000000000003003001800c0030030007800f0004d5ab5e9bbbbbf000000000000063e6ef3779bfe63e7fdfbfbf7ff
  | 36 => 0x480260090066000000000000000c6000063c0000c600001e0e000020910244123032000000000000060063830018e06006070f001e1c10480022090001000000000000030031c00000703003038000000e08244091048c0c800000000000018018e0c00638180181c3c007870
  | 37 => 0x5142850a2868680000000000000c80c806403200c80cf01e703cc06cb976ed9337777ffffffffffffe7067c33e79fde706078f3f3e7f524c9932499999800000000000031831e18f0c7e318303c7838f0f8926000124c000000000000000018c18f000000018c181e00000000
  | 38 => 0xfdfbf7efb777777ffffffffffffff8ffc7ff3ffcff8f0f9f8fbf3f7efddbd7dbb9babffffffffffffffc7fe3e39fe27fc787cfc1df9cb6ddbb76dbbbbbbfffffffffffff39f3ef9f3cfef39f3fdf9f9f3fab6e80016dd000000000000000019cf9f700000019cf9fec0000000
  | 39 => 0x410204082868680000000000000c00c006003000c00cf01e703cc020810204143434000000000000060060030018006006780f381e60124c9932499999800000000000031831e18f0c7e318303c7838f0f88204081040c0c00000000000001801800c0060018018003c007800
  | 40 => 0x412204882c686c0000000000000c00c7060031c0c00cfe1e703cf82183262c3476754000000000000603e01f1c781de03e783f3e3e6350c193140000000000000000000301f00f8e3c0ec00000000000000860c0810d1c0c0000000000000180f807c00600180f9e0fc007800
  | 41 => 0x4b3400096e80000000000000000c67c7b8000000c67cff6000000025013404a03740000000000000063380031e60006338000f3f2000128098025019800000000000000319c0018f0000319c000783800009264c9924ccccc00000000000018c18f0c7863f18c181e3c1c787c
  | 42 => 0x4b366cd92666660000000000000c67c7be3cf1fbc60c0f1e0e3c3e259b36680200020000000000000633e3df1e78fd8000070000001c12cd99325bb9998000000000000319f1ef8f0c7e319f3fdf838f0f896680112dd000800000000000018cf8f700003818cf9fec0000070
  | 43 => 0x65ab56ecb575770000000000000f18f747bb3dfcf18f0e9f8dbf3f32d58b565ab8ba800000000000078c7ba3c19ee278c7874fc0df9c9860d1930c1d1c80000000000003c03c01ee0f0e3c03c007e30fc18966cd9b2dddddd00000000000018cf8f7c79e3f78cf9fefcfcf9fd
  | 44 => 0x6e03700dc077000000000000000f7f0007bf0000f7f0001f8f800037008806e0088000000000000007bf8000c180007bf80000c0c0001aed40835fa40400000000000003d9fdee6003003d9fffd86000c00db76eddb6eeeee0000000000001ef1ef8f7e7bf9ef1e1f3f1f7e7e
  | 45 => 0x71c387000000000000000000000f80f807c03e00000000000000003801c007003c0000000000000007c00003e000007c00000ff800001befddbb7ffdddc0000000000003dffdffefcf7f3dffffffe3efcfcdf7a255bff222a0000000000001effeff3061b89efffffc3030672
  | 46 => 0x71c387000000000000000000000f80f807c03e000000000000000038e1c38000000000000000000007c07c03e01f00000000000000001c70e1c000000000000000000003e03e01f00f80000000000000000e3870e1c6060600000000000001f01f00f807c01f01e0007000e00
  | 47 => 0xf7cf9f3ef9f9f9ffffffffffffff9ff87fc3fe07f9fff0fff1ffc1b8e1c3871c3c3c00000000000007c07c03e01f007c07f80ff81fe01c70e1c106040400000000000003e03e01f00f800c00fc006000c00e3870e082020200000000000001f01f00f807c0060060003000600
  | 48 => 0xfdfbb7afb733357ffffffffffffff8ffc7c73fc4ff8f0f838387393e01d807c03d8000000000000007fc0003e380007fc0000ff9c0003ef5fbd7debfbebffffffffffffff9fe2fff3f8eff9ffc5fff9ff1af7a8001ef500000000000000001fcff170000001fcffe2c0000000
  | 49 => 0x71c387000000000000000000000f80f807c03e000000000000000038e1c38000000000000000000007c07c03e01f00000000000000001c70e1c38e1e1e00000000000003e03e01f00f803e03fc07fc0ff01fbf76f5f7ef6fafffffffffffffff1ff8f8e7f89ff1fff3fe77ff2
  | 50 => 0x73c4000e7880000000000000000f87f838000000f87ff06000000038e1e3a71c3e3d00000000000007c07c03fc1f1c7c07f80ffe1fe31c7000038e000000000000000003e03e000000003e03fc000000000e3870e1c70f0f00000000000001f01f00f807c01f01fe03fe07f80
  | 51 => 0x73c7cf541010100000000000000f87f83ff8fe3b3003000180030039e3c3873c7c3c00000000000007c3fc1fe01f007c3ff83ff81fe01cf1e1c104040400000000000003e1fe0ff00f800c00c0006000c00e78a041cf120200000000000001f0ff073001801f0ffe0c3000600
  | 52 => 0x71e3878e3c787c0000000000000f80ff07c03fc0f80ffe1ff03ff83801c007003c0000000000000007c00003e000007c00000ff800001cf1f3d79e3f3ea0000000000003e1fe0ffe3f8efe1ffc1fff1ff1ae78f9ebc70f0f00000000000001f0ff07ff1fc77f01fe03fe07f80
  | 53 => 0x75eb97a49511150000000000000f98ff47c33fc431830e818183393ae1cb875c3cbc00000000000007cc7c03e19f007cc7f80ff8dfe01d00e403a01e4000000000000003e60001f0c0003e600007fc60000e3c70f1c78f0f80000000000001f01fe0f807f81f01ffc3fe07ff0
  | 54 => 0x73e4008e7c80040000000000000f87ff380001c0f87ffe6000003838f1e3e71e3e3f00000000000007c07f83fc1ffc7c07ff0ffe1fff1c7800038f000000000000000003e03fc00000003e03ff800000000ebd72f5d7af2fa0000000000001f31fe8f867f89f31ffd3fe37ff2
  | 55 => 0x77ef97aefdf97d0000000000000f9fff7fc33fc4f9fffefff1bff93bf689577ec88a80000000000007cfffbcc186e27cffff70c0c19c9df0e5c130044000000000000003e7fe01f0cf800c7c00006060000ec02201d8022000000000000001f3e0003060001f3e00003030000
  | 56 => 0x79f3e7c41410140000000000000fe0ff87fc3ff830030e018003383cf881479f080a00000000000007f07fc0c006e07f07ff80c0019c1e7c0003cf800000000000000003f83fe00000003f83ffc00000000f007c01e00fc000000000000001fc0000ff80001fc00003ffc0000
  | 57 => 0x7c01100f8011000000000000000ff80001830000ff8000018180003cf800079f000000000000000007f07fc00000007f07ff800000003f7eedebefcccd5ffffffffffffffe3ff1f1cff13fe3ffe0e0e1ce4f3e7cf9e7cfcfc0000000000001fc1ff0ff87ff1fc1ffe3ffc7ffc
  | 58 => 0x7f13fc4fe27fe20000000000000fffc087fff038fffc011ffffc063f01fc07e03fc000000000000007ff8003ffe0007ff8000fffe0001f80fe0130044000000000000003ffc001fff0000c7c00006060000fbf2255f7e222a0000000000001ff1ff83061b89ff1fff03030672
  | 59 => 0x7e03f84fc07fc20000000000000fff0007ffc038fff0001ffff8063f01fc27e03fc000000000000007ff8003ffe01c7ff8000fffe0001f804403f0044000000000000003ffc00060c0003ffc00006060000fc07f01f80ff000000000000001ffe000fff8001ffe0003fff8000
  | 60 => 0x7e07f85fc07f800000000000000fff003fffc03bfff0001fffc0003f03fc07e47fc000000000000007ff801fffe0007ff8783fffe0001f80fe03f01fe000000000000003ffc001fff0003ffc0007fff0000fc07f09f80ff840000000000001ffe000fff8071ffe0003ffff00c
  | 61 => 0x7eabfaafd57f950000000000000fff3747ffcdc4fff30e9fffc3393f41fd07e83fc800000000000007ff9803ffe6007ff9800fffe1801f81fe17f23ff2a0000000000003ffc00ffff00efffc3c1ffffe31afc0ff0bf80ff000000000000001ffe007fff8077ffe0003fff8000
  | 62 => 0x7fc3ff049011100000000000000ffff807fffe00318300018183003f99fe67f33ff300000000000007ffe3c3fff8fc7ffe078ffffe1f1fc0ff13f81ff880000000000003fff001fffc0e3fff0007ffff018fe07f81fc0ffc00000000000001fff800fffe001fff8003ffff800
  | 63 => 0xffffb7afffb3357fffffffffffffffffffc73fc4ffffffe38387393ffe0007ffc00000000000000007fffffc0000007ffffff00000001ff1ffd7f41fe400000000000003fffe0fffff8efffcc007fff0c00ff87fe1ff0fff00000000000001ffff00ffffc01ffffe03fffff80
  | 64 => 0x7ffc008fff80040000000000000ffffff80001c0ffffffe00000383ffe242fffc00000000000000007fffffc1c601dfffffff00000001fff0003ffe00000000000000003fffffe0000003ffffff80000000fff8001fff00000000000000001ffffff0000001ffffffc0000000
  | 65 => 0x7ffffff00000000000000000000fffffffffffff000000000000007fffdbd7ffd99abfffffffffffffffffffe39fe27ffffff1c1c39c9fff44abffe44540000000000003fffffe60c3713ffffff86060ce4fff8011fff00080000000000001ffffff0000381ffffffc0000070
  | 66 => 0x7ffffff04880000000000000000fffffffffffff0070f0600000003ffffff800000000000000000007ffffffffffff800000000000003fffffffedcccd5fffffffffffffffffffffffffffe3c3e0e0e1ce5ffffffe38f0f0ffffffffffffffffffffffffffe0fe01fc01f807f
  | 67 => 0xffffffffb733357fffffffffffffffffffffffffff8f0f838387393ffffffa4a888a80000000000007ffffffffffff98c18740c0c19c9ffffffc01000100000000000003ffffffffffffc000038000000e0ffffffe00800080000000000001ffffffffffffe00001c00000070
  | 68 => 0x3ffffffa6ec88a80000000000007ffffffffffff98f9ff70c0c19c9ffffffd30044000000000000003ffffffffffffcc7c00006060000ffffffe00800080000000000001ffffffffffffe00001c00000070
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x193264d32492518d1868c1c60718d1d0a0f0c1c180000000000000050a1020a08000530458304111053060a03400420000000000000001c3870c38e38c1ec1760bd05b41ec02f803f00be0000000000000001fc07e03f03e001f7f0007dfe001f6fc0007fbf
  | 1 => 0xa1400000000000025092120000001040208000000000000000000000000000000000000000000000000000000000000000000000074c9b34e9259477471a31f1c1c77476283cf078600000000000000366cc9a6cb24a35e31f1c38c4e35e3a3c1f1838b
  | 2 => 0x2244810449000422409230103042242158083004000000000000000c993269924928c68c3460e3038c68e8507860e0c000000000000002040810400000210208102080821030001800200000000000000000408000082000044012040004004400280100008
  | 3 => 0x3b76e5d76d9255af58faf1d6375af5f1f8f8f1c580000000000000152a50a2a48002532459384919253270ac341842000000000000000a95285000000129922c9c248c8000200410082000000000000000054a8000a9200094c916040004094c9c290502008
  | 4 => 0x2a54a145490004a648b27092324a64e15868308400000000000000142850a28400024224112849092422700c301840000000000000000a95285152400129922c9c248c929938561a0c2100000000000000044890208920008448124602060844842b0106008
  | 5 => 0x2a54a145490004a648b27092324a64e15868308400000000000000152a50a000000253245938491900004008201040000000000000000a95000152400129922c080008129938520a040100000000000000054a9428a9200094c9164e1246494c9c2b0d06108
  | 6 => 0x44810a0890248a50a605062980a50a0c03030630000000000000001dbb72ebb6c92ad7ac7d78eb1bad7af8fc7c78e2c00000000000000cd9b1659b64954ad436ac550d54ad4c7e263c5160000000000000054a9428a9200094c9164e1246494c9c2b0d06108
  | 7 => 0x44810a0890248a50a605062980a50a0c030306300000000000000022008406e0120528020283008077b024059580100000000000000010204082040822802881400a2028028100c0018400000000000000089021411204914a14c0a0c53014a141806060c60
  | 8 => 0x46850a08d1248a72a6952629a0a72a0d430b06340000000000000022c1870c58534d2cd32683b4c2d2cd065181e318c000000000000011207ffe241ffe942981f7fff7e9428305f5fbfee000000000000008902141bb24914a14c0a0c5301dedcda96562c68
  | 9 => 0x5db36edbb4b6dbddbe6dc7ef87bddbdca3f3c7f1800000000000002e80b605d01b05ee8202e3e0805ee82401f9e01000000000000000176cdbb6ed2db6f76f9b71fbe1ef76f728fcf1fc60000000000000099225493204915a95c4a8d57055a959806c60d60
  | 10 => 0xffffffffffffff912a54b226db7109114889444d109112a494c94bffffffffffffffc004081001249000008004002400000102020405000000000000001bb56ad3764923bdbbadddaeecbbdbbb56dacdad000000000000000cd8b1619b2491ce5cd2e6c7361ce5c5ab6166c68
  | 11 => 0xffffffffffffffa04891240a49240041021810584004221c04380a7fffffffffffffd02040820420820020010808082002100e001c003fffffffffffffe64e9d3cc9b6dc63465a327193c63474a93d3272fffffffffffffff3274e9e64db6e31a32d1938c9e31a3a549e99397
  | 12 => 0xffffffffffffffb36ed5b66fdb752b51dab9547d52b533fc9cf94fffffffffffffffd8b56adb176dba84a8a54caa2ea84a995e4a7ca5ffffffffffffffe893244912d2490890648e041e108908d7030e039ffffffffffffff449922400492484483247020f000000428085014
  | 13 => 0xffffffffffffffb97af5f00000058d596ad9d65f000080104020807fffffffffffffdc3870e38628a2c22c11684b092c22f80e781ce03fffffffffffffee1c3870811451611608b4258484006405340a701ffffffffffffff70e1c38000000b08b045a12c2400010020804100
  | 14 => 0xffffffffffffffba7cf1e0000005a659b2f8967a000080104020807fffffffffffffdd3e0003a78002d32cd81000102d32f9a41408023fffffffffffffee5ebd7dcbb6dd63565ab67597d6357caf3d3e72fffffffffffffff72f5ebe44db6eb1ab2d5b3acbe21232569a9d397
  | 15 => 0xffffffffffffffbb00f402205a05af0002f9c00010900014d4c0007fffffffffffffddbf2a5bb7edbad7acfc54a236ad7af9f65e6ca7ffffffffffffffee9f3c79d3d65969966cbe259e96997cd73f0e739ffffffffffffff74f9e3c40cb2cb4cb365f12cf420032429a85394
  | 16 => 0xffffffffffffffbb7e54b76fdb75af59f8a9446d5af5f3ecbcd94fffffffffffffffddbf0813b7e492d7acfc1400342d7af9f6160c073fffffffffffffeedf8001dbe0016bd67e08000816bd7cfa0a04011ffffffffffffff7601e80ec0b40b5e0005f38000b5e08039f98000
  | 17 => 0xffffffffffffffbb7ef5f226db75af59faf9d67f109192b4d4e9cbffffffffffffffddbf7af8012492d7acfd7ceb3f8000410a2214453fffffffffffffeedfbd7c18e28d6bd67ebe759fc0ac20fc133823fffffffffffffff76fdebe000000b5eb3f5f3acfe00010020804100
  | 18 => 0xffffffffffffffbb7e64d76f9255af59f8e1c6275af5f3e8f8d1c5ffffffffffffffddbf0003b7c002d7acfc1000102d7af9f41408023fffffffffffffee5cb975cb34d563561ab47585d6357c2f3c3e707ffffffffffffff76fdebeedfb6eb5eb3f5f3acfeb5ebe7f9f9f39f
  | 19 => 0xffffffffffffffbb7e00076f8005af59f82000205af5f3e82810047fffffffffffffd126489225a4921120c91c083c211211ae061c073fffffffffffffeedfbd7ddbf6dd6bd67ebe759fd6bd7cff3f3e73fffffffffffffff76fdebe44db6eb5eb3f5f3acfe21232569a9d397
  | 20 => 0xffffffffffffffd5ab1a2ab6edab59b74d0e29c8b59b1ea7070e3a7fffffffffffffe2448d144936d52853828714e45285070383871d3fffffffffffffeedfbd7ddbf6dd6bd67ebe759fd6bd7cff3f3e73fffffffffffffff76fd428edf000b5eb3f4e12464b5ebe7f0d06108
  | 21 => 0xffffffffffffffd1ab56ba36fbfb09b34d896ccdb09b16a794cf5bffffffffffffffe8d5a1451b78e584d9a6c01640584d8b53c807a83ffffffffffffff42850a2851c72c02c81600b202c02c501e403d41ffffffffffffffab56bd756dfff6b36e9b1edb9b6b363d4f2f9ef7
  | 22 => 0xffffffffffffffd9b366db34f3db8dba6dc1ee87b8dbd4a7f0cfd1ffffffffffffffead5af5d5b7ffdacdba6c7b6e6dacd8f53cbe7bdfffffffffffffff5405702a81f82d6410163d0402d640201e5f0081ffffffffffffffa952b5552cfbd6a16e0b1c5b916a163c0f2e1ef4
  | 23 => 0xffffffffffffffc4891a28926daa50a7050e29c8a50a0e07070e3a7fffffffffffffe2448d144936d52853828714e45285070383871d3ffffffffffffff76edfbeedbffef76fdb73fbf3ef76f7a9fdf3fefffffffffffffffba02f81740fc17ba080b9f82017ba0900fef8040
  | 24 => 0xffffffffffffffddbb7efbb6fffbddbf6dcfefcfbddbdea7f7cffbffffffffffffffead5af5d5b7ffdacdba6c7b6e6dacd8f53cbe7bdfffffffffffffff52852a2a51d72d42d81618b602d42c701e4c3dc1ffffffffffffffab56bd756dfff6b36e9b1edb9b6b363d4f2f9ef7
  | 25 => 0xffffffffffffffe6cd1a2cdb6dae72e7952e29e8e72e2f4f0f1e3e7ffffffffffffff264cd964d36d72873838f1cec7287170f839f1d3ffffffffffffff8b364cb16da6b88b8e5ce0e3e388b89d7c30f879ffffffffffffffc183061830c31c01c40e207121c01c483e007c20
  | 26 => 0xfffffffffffffff8f1e3cf1c71cf84fa27d0be92f84ff41ff03fd07ffffffffffffffbf7efdf7fffffbdfbefdfbefefbdf9fffcfffbffffffffffffffffdfbd7afbfffffdefdf76bdb7b7defcffbe7f7dffffffffffffffffcd9b3659b6db5ce5cf2e7c73f1ce5c5ebe1e7c7c
  | 27 => 0xffffffffffffffffff1a2fffedaffffffd2e29e8ffffffef2f1e3e7fffffffffffffffff0007ffc007fffffc1000107ffffff41408023fffffffffffffffc04603f81b03ffc1014b80403ffc1203cbc0081fffffffffffffff9f3f7df3cfbdfa9fe4fbd7fb5fa9ffc3fee7ff4
  | 28 => 0xfffffffffffffff2edd3ae5f79ef22f397b83cf8f22f375f9c3f5e7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe249b6bffffffffffffe942a385d1cbae9fffffffffffffffffebd7ffffffffffffb5edbdbffffffdf7fbeff
  | 29 => 0xfffffffffffffff8f1e3c000000f84fa27d0be92000080104020807ffffffffffffffc78a1478e38e7c27d12c016407c27fa07d80fa83ffffffffffffffdfbf7efbfffffdefdf7efdf7f7defcfffe7ffdffffffffffffffffefdebd7dfffffef7efbb5edbdbef7e7fdf3fbeff
  | 30 => 0xfffffffffffffffbfff7ff7ffbffaffbfff9fefffafff7fffcffdffffffffffffffffdffa147bff8e7d7fdfed016507d7ffbf7dc0faa3ffffffffffffffe7efdffcfbeffe37edbf67fb7fe37fdaffd3ff6ffffffffffffffff1e3c79e38e39f09f44fa17d25f09fe83fe07fa0
  | 31 => 0xfffffffffffffffefd5aafdf7deff6ffb5ae2de8ff6fff4fbf1f7e7ffffffffffffffefdffffdf7fffeeffb7efffeffeefff5ffbfffdffffffffffffffff7efffeadbffff77fdbf7fff7ed66e7adf5fbfeffffffffffffffffa03f81f40fc1fba080fbf8201fba0903fef8040
  | 32 => 0xffffffffffffffff015c0fe07e0fff0405af4100fff0480fbfc0207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd6abffff7bffffff6b8b7a3ffffffbefc7df9fffffffffffffffdfbf7dfbefbdfedff6ffd7ff5fedffebffe7ffc
  | 33 => 0xffffffffffffffff7ffdffe07e0fff5dffffd77ffff0c81fffe0a07fffffffffffffffbfae07f7ff07ffaefed7a0907ffafdf7dfe8123fffffffffffffffcaff2ff9bfdfffc553fff1537ffc56affff25affffffffffffffffe03f81fc0fc1ffe080fff8201ffe0903fff8040
  | 34 => 0xfffffffffffffffffffffab6ffffffffffffffffb59b9eb7d7effbfffffffffffffffffffff8000007ffffffffffff800040082010403fffffffffffffffffd7afffffffffffff6bdb7b7ffffffbeff7dfffffffffffffffffffc001fff001ffffff0400041ffffffd0502008
  | 35 => 0xffffffffffffffe2cd932c5b69ae22e3973838f8e22e275f0c3e1e7ffffffffffffff166c1862db0c71171cb981c58711713af841f0a3ffffffffffffff83060c3061863803881c40e2438038907c00f841ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 36 => 0xffffffffffffffe601980cc06c0e7204073e0100e720081f0f00207ffffffffffffff366cd966db6d73973cb9f1cfc739717af879f1f3ffffffffffffff9b3468b36db6b9cb9e54b8a7a39cb8bd3c3c78f9ffffffffffffffc993365934db5ca1ce0e3c73b1ca1c5c3e0e7c74
  | 37 => 0xffffffffffffffe8d1a34d18618e84ea2750ba92e84ee41f603e907ffffffffffffff366ddb66db6d73973cbbf5dfd739717afa79f5f3ffffffffffffff9b366cb36db6b9cb9e5cf8e7e39cb8bd7c3cf8f9ffffffffffffffcd980019b6001ce5cf20400041ce5c5e90102008
  | 38 => 0xffffffffffffffe6cd9b2cdb6dae72e7973e39f8e72e2f5f0f3e3e7ffffffffffffff260c5864c32c72873038b1cc87287160f819f183ffffffffffffffbb76edb76db6bbdbbeddfaefebbdbbbd7dbcfaf9ffffffffffffffddb8001bb6001deddf60400041deddde90502008
  | 39 => 0xfffffffffffffff9fbf7ff3efbff8dfb6fd9fedff8dff6bff4ffdbfffffffffffffffc78f1e78e38e7c27d13e85f497c27fa0ff81fe83ffffffffffffffdfbf7efbfffffdefdf7efdf7f7defcfffe7ffdffffffffffffffffe3d7af7c7df7fe13e69f32f9bbe13e6d7f29feb7
  | 40 => 0xfffffffffffffffdfbffffbeffffddff6fdfffdffddffebff7fffbfffffffffffffffdfffbffbffdffd7fdfffcff7ffd7ffbfffe7feffffffffffffffffefffdfe8dbeffebfefffe7fbfec26e5adf53bf6ffffffffffffffff7ff061effc31f5ff7fe607161f5ffeffe507c28
  | 41 => 0xfffffffffffffffffe000fff800ffffff8200020ffffffe82810047fffffffffffffff80fe07f03f07ff8203ffe0807ff8240fffe0103fffffffffffffffc06603f81b03ffc101cf80403ffc1207cbc0081fffffffffffffffdfbf7ddbefbdfedff6ffd7ff5ee5f7ebfbe7ffc
  | 42 => 0xfffffffffffffffffffffefffffffffffffffffff7bfbfffdffffffffffffffffffffffffffd5b7fffffffffffffffdacdcf5bebf7fdffffffffffffffffffe6cbfffb6bffffffcf8e7e3fffffffcbcf8f9fffffffffffffffffebd7ffffffffffffb5edbdbffffffdf7fbeff
  | 43 => 0xfffffffffffffff7efdfbeffffff7bf7dfbf7dfdf7bf3fff9fff7ffffffffffffffffaf5efdf5f7fffacfba7cfbeeefacf9f5fcbffbdfffffffffffffffcfbf5ef9ffeffcafcf7ee5f3f7cafcdffe73fd7fffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 44 => 0xffffffffffffffff01dc0fe07e0fff0407bf4100fff0481fbfc0207fffffffffffffff80ae07f03f07ff8202d7a0807ff82407dfe0103fffffffffffffffffd0a3fffc73ffffff680b283ffffffbee07d51ffffffffffffffefdfbf7dfffffef7efbf7efbfbef7e7fff3ffeff
  | 45 => 0xfffffffffffffff8f1e3c000000f84fa27d0be92000080104020807ffffffffffffffc00f007803807c20003e840007c20200ff800003ffffffffffffffffff7efffffffffffffefdf7f7fffffffefffdfffffffffffffffffffebd7ffffffffffffb5edbdbffffffdf7fbeff
  | 46 => 0xfffffffffffffff8f1e3ca1471cf84fa27d0be92b00b9417d02fd07ffffffffffffffc78f1e40830c7c27d13e85f495005420ba017483ffffffffffffffe3c78f0811453e13e89f42fa484006405340a701fffffffffffffff1e3c79020411f09f44fa17d2540150826804d20
  | 47 => 0xfffffffffffffff9f3e7df3cf3df8dfa6fd1fe97f8dff4bff0ffd1fffffffffffffffc78f1e78e38e7c27d13e85f497c27fa0ff81fe83ffffffffffffffe3c78f3c71c73e13e89f42fa4be13fd07fc0ff41fffffffffffffff1e3c79428e39f09f44fa17d256017282fa05fa0
  | 48 => 0xfffffffffffffffcf1ebca9475cfd4fe27d6bf92b50b9c17d32ff07ffffffffffffffe00f407c03a07ea0203eb40807ea0240ff980103ffffffffffffffebd78f3d75c73e9beadfc2facbe9bfd57fe0ff51fffffffffffffff5e8001eba001f4df560400041f4dfea90502008
  | 49 => 0xfffffffffffffff9fbf7f226db7f8dfb6fd9fedf109192b4d4e9cbfffffffffffffffcfdfbf8000007c6fdb7ecff6f800040082010403ffffffffffffffe3e7cfbc79e7be13ec9f62fb6be13fd87fd0ff69fffffffffffffff9e3d79f38eb9fa9fc4fad7f25fa9ff83fe67fe0
  | 50 => 0xfffffffffffffffbfe000f7f800faffbf8200020fafff7e82810047ffffffffffffffd7ef9f7afbcf7d37ddbfc5f7d7d37fbaffe1fef3ffffffffffffffebf0003d7c003e9beec0800083e9bfdd20a04011fffffffffffffff3f7effe7df7ff1bf6dfb3fdbff1bfed7fe9ffb7
  | 51 => 0xfffffffffffffffbfff7fa36fbffaffbfff9feffb09b96b7d4efdbfffffffffffffffdfff1e7bff8e7d7fdfff85f597d7ffbfffc1fea3ffffffffffffffefff8f28dbc73ebfefffc2facac26e5adf40bf41fffffffffffffff7fead7efff7ff5ff7fb52d9dbf5ffefdf79bebf
  | 52 => 0xfffffffffffffffcf9fbef9e7defd4ff27debfdafd4ffe1ff73ffa7ffffffffffffffe00fc07c03e07ea0203ef40807ea0240ffb80103ffffffffffffffefffdffdffeffebfefffe7fbffebffdffff3ff7ffffffffffffffff7ffeffe7df7ff5ff7fff3fdfff1bfed7fe9ffb7
  | 53 => 0xfffffffffffffffdfbfffab6ffffddff6fdfffdfb59b9eb7d7effbfffffffffffffffef8ffe7de3fe7eeff13efffc97eeffe0ffbfff83fffffffffffffff407f03e81f83f74101f7f0403f741207fdf0081fffffffffffffffbf7ffff7dffffbbfedfbfffbffbbffd7feffff7
  | 54 => 0xffffffffffffffffff1a2fffedaffffffd2e29e8ffffffef2f1e3e7fffffffffffffff7efdf7efbef7fb7fdbff5ffd7fb7ffafff9fff3fffffffffffffffbf0003f7c003fdbfec0800083fdbffd20a04011fffffffffffffffbf7ffff7dffffbbfedfbfffbffbbffd7feffff7
  | 55 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf5ffffffffffffed7b6f6fffffff7dfefbffffffffffffffffffc7ff3f81f83ffff89ffffe4bffc3207fff8281fffffffffffffffe02b81fc0fc1ffe080b5e8201ffe0901f7f8040
  | 56 => 0xfffffffffffffffefdfbea967deff6ffb7febffab50b9e17d72ffa7fffffffffffffff7ead57efbef7fb7fdad716f47fb7ffa7df8fbf3fffffffffffffffbf0003f7c003fdbfec0800083fdbffd20a04011fffffffffffffffc03f01f80f81fec080ffd0201fec0903ffe0040
  | 57 => 0xffffffffffffffff015c0fe07e0fff0405af4100fff0480fbfc0207fffffffffffffffff2a5fffedbffffffc54a236fffffff65e6ca7ffffffffffffffffbf4283f7c923fdbfed498a683fdbffd2cac58d1fffffffffffffffdfbf7dfbefbdfedff6ffd7ff5fedffebffe7ffc
  | 58 => 0xffffffffffffffff45fd0fe97e0fff4497ffd130fff4695ffff0247fffffffffffffff80fe07f03f07ff8203ffe0807ff8240fffe0103fffffffffffffffc07f03f81f83ffc101fff0403ffc1207fff0081fffffffffffffffffebd7ffffffffffffb5edbdbffffffdf7fbeff
  | 59 => 0xffffffffffffffff4dfd2feb7f2fff4597ffd178fff46b5ffff82e7fffffffffffffffa6fe97f13f97ffa2cbffe8bc7ff8250ffff4153fffffffffffffffd3570bfadfcbffd1656bd05a3ffd1ad3eff60b9fffffffffffffffe57f97fcdfefffe2a9fff8a9bffe2b57fff92d7
  | 60 => 0xffffffffffffffff7ffdffe07e0fff5dffffd77ffff0c81fffe0a07fffffffffffffffbffe07f7ff07ffaeffffe0907ffafdffffe8123fffffffffffffffdc7f73f91fd3ffd709fff5c4bffc7607fffa781fffffffffffffffedffb7fdffefffeabbfffaafbffeaf7fffff2df
  | 61 => 0xffffffffffffffffabfebff6ffffffb74fffedcdfffb5ebfffcf7bffffffffffffffffd0ff47fa3fe7ffdb03fff6c07ffdae0fffe7b83fffffffffffffffdfff7ffbffdfffd77ffff5dffffd7efffffe7bffffffffffffffffefffbffcdfefffebbffffaeffffe3b57fffd3d7
  | 62 => 0xfffffffffffffffff1ffcab47fcffffe27ffff92b59b9c17d7eff07fffffffffffffffe6ff97fdbfd7fff3cbfffcfc7fff37afffff1f3ffffffffffffffff37fcbfedfebfff9e5fffe7e3fff9bd7ffff8f9ffffffffffffffff83fe1ff0ff1fffcc0ffff321fffcd83ffffc60
  | 63 => 0xffffffffffffffffff0a0fffa48ffffffd2629a0ffffffeb2b16347fffffffffffffffff0007ffc007fffffc1000107ffffff41408023ffffffffffffffffffffffdbffffffffffffffffffef7affffbfefffffffffffffffffe3ff9ff8ff9ffffc4fffff25fffff83fffffe0
  | 64 => 0xffffffffffffffffff1a2fffedaffffffd2e29e8ffffffef2f1e3e7fffffffffffffffff7affffedbffffffd7ceb3ffffffffe7e7ce7ffffffffffffffffffb873fff453fffffebc258cbfffffff3e0e711fffffffffffffffffca97fffb6fffffff15288dbffffffd979b29f
  | 65 => 0xfffffffffffffffffffff000000fffffffffffff000080104020807fffffffffffffffffaf5ffffffffffffed7b6f6fffffff7dfefbfffffffffffffffffffd7afffffffffffff6bdb7b7ffffffbeff7dfffffffffffffffffffebd7ffffffffffffb5edbdbffffffdf7fbeff
  | 66 => 0xfffffffffffffffffffff76f800fffffffffffff5af5f3f86830847ffffffffffffffffffff9136dbfffffffffffff8848c95a6a74e5fffffffffffffffffffffe240923ffffffffffffe942a304d0c9ac1ffffffffffffffffffffe1c71c7ffffffffffffe0f6117e09fc15f
  | 67 => 0xfffffffffffffffffffffab6ffffffffffffffffb59b9eb7d7effbfffffffffffffffffffffd5b7fffffffffffffffdacdcf5bebf7fdfffffffffffffffffffffeadbfffffffffffffffed66e7adf5fbfeffffffffffffffffffffff124db5fffffffffffff4a151c2e8e5d74
  | 68 => 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81f83fffffffffffffffc3207fff8281fffffffffffffffffffff9b6db5fffffffffffffce5d5ebe9e7d7c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x5f20cce3845f21cce2b4751d8ce384
  | 4, 0 => 0x762f93a89222bf9d478340e15d4c84aa2c86b077b255123957f2f908681c2af906672d11d5d4be441a070aea5f1bc88335752f92a6f1c2b5d7c83339215d495449d870aea5f1a082385752f93a8b21aaf90e672d1215d4d84a9e88eaea5e255123957f3a978681cac1ddabe561d55d4c84ea2488aea5f19c82385752f92a891c2ba97c95458f95d4c84aa248eabe4aa2506385752f912671c2ba9ae76339215d4c84ea2c82add5f19cb44855f20cce4415aaf92a89438ad5d4be4ea248eb075f20cd2485
  | 4, 1 => 0x17c954396886aea5f2c0de475
  | 5, 0 => 0x5f2952a5a239059d4be4aa2d122b683ba97cac3a90d9d4d64a9688e416873f9d478340ad9d4d85f255124767f3a99e953f1219d4be4aa29122b683ba9909d449219fcea5e255183967f3b19095459219d4be5516882316702f12a5a24105a1cea4a9e0b4436872f906672d1219d4be4e9688e416752f96eb037921a0eea4aa24aa3967f3a8fa78341219d4be4ea24882b683ba97cb03910da0efe751a0aa3967f3a8f0682d11d9d4be4a9e8b44767f3a96e78340ada0efe751aca4336752f96052239059ecbe4a9688e41683bf9d478350ad9e8be4a968823f6753212a8b208ad9d4cf4a96882366
  | 5, 1 => 0x772f92a5a239059d4c84aa24882b6752f9606f24111a0eea5f2a0ea4867f30970952d1219d4e25e254b448675254f05a23905a0efe751e0a43366baf92a8941921a20be4199cb4486873a97c9d449219fcea68a54fc476753212a5a2210d97c95421688e41683c15d478340ad9aabe4a9688e41683bf9d48d400ad9d4be4a9f482396753412a5a208d59d4d75f224ce4865f20cce5a241119d4be4aa2c82396752f9485a239059fcfb75254fc4867f3a98ebe4ea31a0ad55e254b4486752f92a6f220ad97c9544a1cb4486873a97cb037921a0efe752b4a4366752f96e9d449219d4be4a9508e416
  | 5, 2 => 0x5f25510842d11d9d8be4aa2c822b683c0dd4be35121a0efe761e0d02b67f3a8f077340ada1cea5f254fc43683af8da672d121a0ebe581bcda486853f9d478340ada0ebe5820cce48683af93a894192197c952d11c821e67f35d2a843c121a0eea4aa24f02b6863a97cb0379219d4be4ea249044683c0dd4be390cd9e8be4aa24b4476752dcec672d1219d4d74aa20f04865f25512832d11d9fcea6427516486873a97c95448e5a1cfe752f8d03967f3a9aebe390c5a0ebe5999cb448683ba8f0682d10d9d4c84aa2c9041683c01d4be351219d4e85f25516486753212a5a239059d4be4499cb4476
  | 5, 3 => 0x752f12a5a208e5a0f05752f8e4336752f8ce5a23905a0eec5f27512486853a97c9d449219d4be4499c882b65f255065a2210d9fc95421f4f048683bf9d479340ada0f0577af95875683be12a5a208e5a0eed5f2b0b43167f3a98ebe4a9c99d495441f4f0486752f92a71208ada1cea6425512486753213a5a221059d4d85e25512486873f9d4c834121a0efe7528caa3167525510782d11d9d4be33968884367f3a9b0bc34121a0eea5f2c0e44267f34974952d1219eebe4a9648e41679af92a89220ada0eea5f224d24867535d7c6724105a0eea5f1bc90336752f92a89220cd9fcea6c254f6476
  | 5, 4 => 0x752f93a8b208ada0ebe4199c902b6752f92a89220ad9e8be4a9688e4367535d2a893b121a0f04752f8d4486762f92a5a2210d9d4e85e254b4486702f92a5a239059f8b64a9688e416752f92a5a220f99d49e4a9688e4166eaf92a892d1219d4be4a9f88e41683ba97c7537921a0eea4aa24ae36683b717c912d1219debe4a9688e41688af906672d1219d4d75f1a09041682b8178952d12197c95419688e41678af92a5a239059f0be4a9688e4165f2551283220ada0f05752f8d44866aaf12a5a24105a04f45f254b4416752f92a8b440ad9d4be4aa18b447683af90674339219d4be5825512476
  | 5, 5 => 0x83ba92a7a2d0e59fcea6b9e0d048683ba97c9d4610da0ef64a96882396752f92a891a0ad9d4be29110823365f2992a5a239059d4be4aa248e2b67f35d7c84341219d4e4469688e4167f3a990954611d9e8be4aa20b44767535d7c8834121a0ebe5299cb448683a5508782d10da1cea6c254f448683bb1909544921a0ef66c255124867535d7c9537921a14ea6425512486752f8ce44208ada14fe75320d04867531d7c95449219f4be499688e4167f3a98ebe341219d8be4a9688e416753612a55239059d8be4aa24882b6752f9565a208c19d4be341688e41688ba97c672d121a0ee95f19cb4486
  | 5, 6 => 0x1d4be4e9688843680bd17c952d121a0eea5e99cb44867f2f908682d11da0eed5f254ea4865f2dd06672d1219d8be4e96888416752f910682d11da1cea66254b4366752f92a6f2d11da0f00751e0d02b6
  | 6, 0 => 0x83bf9d4be461a856f07752f8d05a24055e0ee873af92a5a243c1e0aef5f254ea48783ba990954416890f07752f93a8c208ade0eea6c2551255243c1ddebe56168823177f3a9b0952a9208ef077f3b12a8c3c0addfcea4aa30f07715bc1dfcea64230d02b77f3a97c9d4622856f07752f9606e29121e14fe75255187815bc35d4be4a9509041783bf9d4d83415490f0e753612a5524105dd4be4aa4cb44720bbf9e8be4a9688e417883a97c672d12082eea5f255125a2411ddd4be4a968a44720bc1dfcea5f1c8a433786bf9d4be2a12062f07752f92a89220addd4be4a9688e41003ba97cb74aa24902b785c1dd4be3396890f0782ba97c95460cddfcea5f2dcb448143c1e0aea5f2b0ea317
  | 6, 1 => 0x752f92a5a2390462eea5f2d92a5a23905c00be4a9688e4100341e0aea5f148903377f3b17cb74aa3056f0775254b455208e5dd4be4e968884115bbf9d4be5d2c0a4487753417c952d11c82f0e753911a5a24105e1cfe752f8d04815bc35fcea5f250a848787415d4953c16890f057533d7c952d121e1cfe753212a8c243ba97cb7441a0b44877f3a97cb73a94890efe75361789546121e0eea5f2c0de4820bbf9e8be4a9689035783ba97c893a19c90efe752f918682d11ddd4be5ba54de5a243c1e0aea5f2c0e44877f25508783b96890efe752f96e8c340addd4cb5f254b44823bc1dfcea5f1a8a448783af968b24a96890eea5f254b44823855dd495441e0ee5a243801d4be4a9688e216
  | 6, 2 => 0x83ba97cb03392082f0e7f3a97c8c340ade0eea5f275124820bba9b0be4a9688e41783ba97c924496890f077f3a97caf29121dfcea5f2f16052243bf9d4b73c1a0b448783bf9d4be2a0d862f07753213a5a24105e0f05752f95875243c1dfcea5f2b0e65a783ba9c88d2d1202aefe752f92a5a240f1dd4be5bac0a44820bbf9d4be2912088337752f96eb44a96890f077f3a92a8c3c8ade0f05752f8ea68243ba97c95449688e4177f3a97cbb4a95090efe752f9605224119e0eea5f254e054243c39d4de5f254b4487873f9f8ea4a9f890f07752f92a89240cde0f03752f8ea52243c15d4d85e254b44877f2f96e843416890f07753911a892d121dfcea72234b44823bc39d4be4aa24902b7
  | 6, 3 => 0x7f3a97cb0291208ef07752f906672d121dd4be4aa24904415bba97c9529110822b7752f92a5a2390480efe752f8b448220a1e1cea5f2c0a44820bc39d4be5a254b44877f3a99e952d1206cf07752f93a8c440ade18fe752f8a44819bc1dd4be4aa24a64877f3b190b74a96890efe752f9789d2d121dd4be4a9688e411abc1dd4be581bcb448782ba9c8bc4a96890efe762f93a5a24111e1cfe5f210d05a243c1dd4be4499c902b783bbd92be4a96890f0c7f3a92a6b2d121e0f05752f8d04815bba97cb74e96890417752f92a5a2a91c82f07752f92a892b921e1cea5f220d05a243c39fcea5f1d4a448783bf9d4783416856f07753257cac2d0c5de8be4a968904720bc39d4be4a9bcb4487
  | 6, 4 => 0x83bf9d49d461e056f07752f92a893a921e0eea65af96052243c1dfcbe4aa310a2b7752f92a5a2403418f0e752f93a5a24105dfcef652dd2a5a243c1e0aea5f1d4a448782ba9c6be4a96890efc752f92a5a23905e0eea64255184115bbf9d4bc4a968903d7752f96e952a12082efe753212a8c450addfcea5f2dca84818bc1d7c9544a0c902b783ba97c6f3396890f07753657c682d121e0f05752f9186815bbf9d4be50a54b4487753917c952d11c82eea5f254b4480b031e1cfe751e0d05a243bf9d4ca5bab0b4317753797c952d12088eea5f254b4481d8e9e1cea5f254f45a243c1dfcbe4ea31082b783b79b8be4a96890f07752f9608929121dfcea5f2e53a5a243bf9d8c863254b4487
  | 6, 5 => 0x83ba996be4e96890eea5f2551244208ade0efe75235005a243ba97c9545220b42b783bf9debe3a94890f07752f96a672d121e1cea68a54b4411b3c39d4d85f255124877f3a97cbc4aa3056eea5f254b4411c8dddd4c84a968884115bc1dfcef62a54b44870041d7c833396890cfe762f92a8c220ade1cfe753617c68243c1dd4be4a968903e7752f954952d12082eea5f255185a23905e0eea5f2551262243c1dfcea5f230a4337752f956952d11c82eea5f2dd2a8c208addfcea5f2a8b44818bbf9d4be3a94890447853b17c952d12082eea672f92a5a23905e0f055f210d05a243c1dd4be4ea24b44877f3a988b84a96890eea5f254de5a24111e0efe75315585a18bbf9d4be5e254a8487
  | 6, 6 => 0x863f9d4be3a94890f07762f92a89240adc00ea70af12a5a243439fcbe4a9f8f8487853a97c954492056f0e82ba97cac2d0c5dfcea5f2a9285a243c1dd4d14a9686c157863a97c953796890f077f3b17c68240ade0efe753452a7e15bc1dd4be4b224b4487752f92a5a2c91c82f07752f92a892a121c01077f3a8f06815b3f9d4be4a95090477853f9d4be3412056f0a7f3a9909546121dd4be4a9688e411fbc39d4be4a9509041783bf9d4be3a95090f07752551a5a208e5dfcea5f2e52a8c15bbf9d4be5ba75182b77f3bd7cb75616862eea5f2c0a44822105e1cfe752f8a84818bba97cb44a96890447752f978954416890f07753452a892d0d9dfcea68a54b4471b3c1e0aea3c1a0b4487
  | 6, 7 => 0x83ba97ca93396890eea5f2551a5a23905e18ea5f2c0a44820bc29fcea5f230d02b783c017c954621056efe763212a5a24111e0eea6fa54ec5a243bf9d4d04a96890357803a97cb94a96890eea5f255105a2411de0eea6429d2a5a243c1dd4be33920822b7873f9d4be4a15090f0e82ba97c953f121dd4be5ba24ce5a243c1dfcea5f1d4a448783bf9d4a24a96872f077f3a97c94390ade0eea4a9e0b44115bc1dd4be4aa24b439783bf9d4be3c1a056efe752f9485a2411dc0107752f9606f2433a97c9d2d1208841783af92a6f3696890f075f25506672d121e1cea5f255184115bc3e0cea5f254b448783ba9cabe4a96890f077f3a97c682d0e5e1cea5f254b4411cbc1dfcea642b0b4317
  | 6, 8 => 0x873a92a782d12082f077f3a97c722d0cddd4cf5f254b44820bbc9d4be4a9688e41783c01d495461e056ebe5ba5512832d121e06ea5f254b448233c1dfcc84aa31082b7752f92a892d11056efe7534d74952d121dfcea642e52a5a243bf9d4c85ba74b44877bba97c952d11c82eea5f254b444208cdc00ea5f1688e4101b41dd4be4aa04b44877f3a97c952d11c1cf077f3a9606b29121c00ea5f254b441103001d4be4aa24b447683ba990954622056f077f3a92a78340ade0efe77af958752d3c0dd4be5d254b4487873f9d4d14a9f890f0782ba97c54240c5e0eea6c2551055243c3a0aea4f254b4487873f9debe5616862f077f3b17c8c340addd4be4a9688e410fbc1dd4be4a9fcb4487
  | 6, 9 => 0x83ba9bcbe4896890f07753212a892d121dd4be4a96888411cbba97c952d11c820178941dd4be3396890efe752f92a5a26121e0eea72235105a243c1e08ea5f150903177f2f92a8c421688eeea5f254b447208c1e0efe75320d05a243bd1d4be4a9688e41783bf9d4be4aa0856efe5f2dd2a8c420ade1cea64254b44820bc1dfcef5f1509031783bf9d4e44e16890f0e752f912672d121e1cea742f92a5a243ba9c2be4a9689047787415d4be3416890eea6c2f12a5a24105e0efe753911a8c15bbe9d4be4a9688e417752f92a8c441688ef07753857c682d121dfcea4a9e0b44823bc1dd4be2912082337752f96e954622056e0083ba97c9d449219fcea643193a5a243801d4952d11c82016
  | 6, 10 => 0x7f2dd2a843c16890eea722f12a5a24105e0eea4aa20f05a15bc1dd4be2d1208228783c01d4be4ea3090efe753216e95460ade0f03752f8e45a18bc1dfcea5f255002b7873a97c954622056f077f3a92a8c2a8e5dd4b74aa20f05a243bf9d4be4ea30882b77f3bd7cac2d11062f0e5f25512832d121dd4be58254b44720bc1dd8be4e9689041783ba97cae4aa2490efe7525518782d11de0efe7534560521b3bf9d4be5b9c8b43177f3a96e95461e056efe752f92a722d119e14ea5f274b44820bc1dfcea5f2b0ea2a7752f92a5a2390406f0782bbd7cac2d0c5dfeea5f2e12a5a243c1dfcea68a54d85a75f2dd2a884216890f0775254f05a24055e0efe752f8d45a243bf9d4783b9a0b4487
  | 6, 11 => 0x873a92a883c16890f07752f8ea5224105dfcea5f2dd2a7215bc1d7c894199cb44877538d7c952d12082f0c752f92a6e2d121dd4be5bac12a89243c39fcea5f1c8b4317873f9d495461e056f07752f9608829121e0eea5f1bcb44818bba97cb7339689041783ba97cb03794890f07752f93a89240addd4c84a968904420bba97c89339689044783bf9d4be5694890f0775254b457208d9dd4e85f254b448223bf9d4d85f2551847783ba97c954495890eea66af92a5a24105e1cfe753612a7b243c397c9544210b44877aba97c952d11c82f077f3a9a29d2d0d9e0efe75254f25a243bf9d4c863255182b7753457c952d11c82f0e7f2f92a8c420ade1d05753911a5a243801e8be4a9688e416
  | 6, 12 => 0x752f978a74a96890f077f3a93e952d121e1cea5f19cb44820bc1dd4be58a54b4487752f92a5a2390440f077f3a9607829121dd4be54a54b44720bc1dfcea652b0b42e783ba9b6be4a96890f077f3a95a952d0d9dd4be4a9688e411b3c1dfcea5f1486c33783ba97c9d4416890efe752f978ac2d0c5e0efe75254f65a1cbba97c952d11c8217783c157c954621056ebe4aa25065a24111e0eea732f92a5a243c41d4be4499cb448783bf9d4a34a95490f0e7f25508782d121dfcea64274b448223bf9d4d85e254a44870041dfcea5f12032cea5f2dd585a208c5e0eec5f255184115bc29d4be4aa30822b77f3b17c954622856f057a2f92a5a2411dc00ea5f255124415b3f9d4be4a9c8b4477
  | 6, 13 => 0x83c0dd4953596890f077f3bd7c722d0c5e0f03752f96072243c1dd4be4aa246c2b783bf9d4be5196862efe753212a8c220addd4be5b9a0b44820bc1dfcea6c2b0aa31783bf9d4be340d856f07763212a5a24105dd4be56254b44720bbf9d4be4a9ecb4477853a990952d12082f0782a5508782d121e0eea5f2b1125a18bbf9d4be561688e31787415d4be4a9d490f027f3d17c952d121e1cea5f2b0b44118bc1dfcea6d190b448783bf9d49d3c16890f077f3a97c5a18895e0efe75254fc57243c1dd4be4a9bc902b77f3a978952d12072efe7530d7c952d121e0f05752f8e45a18bc1e0aea4aa30f02b7762f92a5a2210456f0e752f9609544921e0eea5f1d8ce5a243c1dd4be4a9f8822b7
  | 6, 14 => 0x83bb17c954622056e00752f92a882d11d9d4be33968904420bc31fcea5f1c8b431783bf9d4c83412056eea5ba5512762d121e14ea5f255188815bc1e0aea5f2751848783ba93c954496890efe7eb3d7c952d121dfcea4f254b44823bc1dfcf05f1489033787415d4d14a9686cf0781ba97c52240cddd4be5e255125a243c39d49e4a9689041783ba9b0a74a95490f07752f9608933921e0efe75254f05a19bc1e0aea5f2c0d04877f3a97cbc3416890efe752f92a7e2411de0f00752f8d04815bbf9d4be4a9688e3d782ba97caa4a96890f07752f92a882d0e5dd4be53a54b44823bc1dd4be561686215783ba9b0953d16890f05752f92a8c2d11de1cea5f254fc4820bbf9d4be5b94890337
  | 6, 15 => 0xfe752f9565a240c1dfcea5f1a0b44823bc39fcea5f1489033783bf9d4be3515090efe752f96e68240adc00ea5f2548e410bb41dd4e15f255182b783af9609544a0c90f0e752f8d05a24105e0f00752f9186815bc1d7c83339689041783ba93c952d1202aeea5f255105a220addfcec5f2e52a5a243bf9d8be5ba74b44877f3d17c95461688ef0a7f2f92a8c420ade0efe752f9587515bc1dfcea5f1a8902b783ba990954492056f0e7f3a97c95460e5dd4be5e254b4480abba97cb04aa2490447
  | 7, 0 => 0x429fcec5f254b448783ba97ca74a968902b883ba97c95441e0b448883ba97c952d120822a883bf9d4be2d1489033800425fcbe4a9683e0077f3a97c952d1208e2080041dd4be2405c2a0370041dfcea5f168902d783bf9d4be4e968901f800439fcea5f274b44870041dfc95421e0b448783ba97ca94aa24b448883bf9d4be4aa30f02b87f3a97cbc56254b448883ba97c95449689036883ba97c9537168a44887f3a97c952d1208e36883ba97c95449689007883ba97c9544968901780041dfcea64255182b77f3a97c952d1208e1780041dfcea581489001783bf9d4be581c8b448883bf9d4be4aa30b4398873a97ca94a9689041883ba97c9544920822b883bf9d4be56168622b883bf9d4be341689036800439d4be4a9202e157873a97c952d120823680041dd495441e0b4487
  | 7, 1 => 0x41dfcea5f2b06217700439fcea68a54b43670041dd4be5825512487003f9d4952d1208a0170041dd4be2d1289003783bf9d49e4a968902b80041dd4be339689041783bf9d4be4a974902b883bf9d4be3a9a0b44880041dfcea4e9689001783ba97c95379689041883bf9d4be4a968902c883bf9d6be4a9689010883bf9d4be4a9c8b431883ba97c952d12c9041883bf97c95421e0b44880041dfcea5f264901077f3a97cbc4a968902b883bf9d4be34168900a883ba996be4a9689017883ba9b0952d1549041883ba97c952d12082278003f9d4be55254b4487003f9d4be4aa30b447783ba97c952d1206c15883bf9d4c85f255182b883ba97c952d1202a0e883bf9d4be581489001883bf9d4be4a9f8902b80041dd4952405c2a01783bf9d4be4a968900a883bf9d4be4a9687a2b8
  | 7, 2 => 0x83bf9d4c84aa30b448883bf9d4be51a54b44880041dfcea4f254b41f783bf9d4be47968a4488873f9d4be4a968903d883bf9d4d856254aa4887f3a97c952d148904680041dd4be53a549017783ba97c952d1609041883bf9d4be4a968902d883ba9c2be4aa30b4488003f9d4be5e254b41f70041dd4be561688231783bf9d4be4e9689001800439fcea5f254a8487873f9d4be4a9689010883ba97cac4aa24b448883bf9d4e446968901787f3a97cac4a968904780041dfcea689686c037873f9d4be57254b4488873f9d4be4a968901c80041dd4be53a54b41f70041dfcea5f254e42b7873a97cac4a9689041883bf9d4be561d4b44887f3a97cb94a968902b87f3a97cba4a968a4488873f9d4be4a9ecb448883bf9d4be4a96890328873f9d4be561689031883bf9d4be4a9d4902a8
  | 7, 3 => 0x863f9d4be4a9c8b448883bf9d4d14a9686c0380041dfcbe56168620070041dfcea5f1a0b41f700439d4be4a968821f70041dd49e4a96890417873f9d4be4a968900680041dfcea5f07c2e0370041dfcea5f2305603700439d4be4aa20b448783ba97c9546a20b4488003a97cbc4a9689041783bf9d4be4e254b448883ba97c9533968904187f3a97cbc4a968a44880041dfcea4a9509001700439fcea5f2543e17783ba97c953d1689041800439fcea5f255182b783ba97c9544968902b80041dfcea4f2549017783bf9d4be58168901c883bf9d4be4aa35182b883ba97cac4a9689015883ba97c952d1208233883ba97c952d1207a3a80041dd4be4c2549017783bf9d4d15f2c0a44880041dd4be4a9202e0c783bf9d4be34168902b8003f9d4be5e25490177873a97c952d120822b8
  | 7, 4 => 0x41d7ca74a96890007873a97c952d1489041883ba97c95479689041800439fcea2d1200601783bf9d4be3a968a44880041dd4be4aa249017783bf9d4be4a9b0b4488003f9d4be4a9208e17783bf9d4be34190b4488873f9d4be2d1489031883bf9d4be4a96890098003f9d4be5c254b41f783ba97c952d15c904180041dd49544168900170041dfcea6c254aa1f783bf9d4d158254b43680041dfcea5f1a09017700439d4be4a920821770041dd4be2d1043e03783bf9d4be461a0b42b883ba97c952d1208239883bf9d4be4a968900880041dd4be4aa24b41f70041dfcea4a87c2e01783ba996be4a968902b883bf9d4d15f274b4488003f9d4be4a9688e1f70041dfcea4aa305601783bf9d4be4a950900180041dd4be441689003700431fcea5f2c0a448783bf9d4be4a96890228
  | 7, 5 => 0x83bf9d4be4a9689c4880041dfc9e4a9689000783bf9d4be4ea30902b883ba97c952d120820e883bf9debe561689031883ba97c952d14c9041883ba97c952d120820780041dd495241042e01783bf9d4ca4a968902e800439d4be4a9689021783ba9c2be4a968901f8003a97c952d1208e41700439d4e15f254b44870041dfcea5f148903370041dfcea5f2c0901a783bf9d4be58148903680041dd4cb5f254b41f783bf9d4d85f2b0b43187f3a97cbc4a96890318003f97cbc4a9689000783bf9d4e446968902b80041dd4be341689041700439fcea4a9e0b448783ba97c9544968a4488003f9d4cf5f254b44877f3a97c952d1489047883bf9d4be4aa30560180041dd4be4a9683e15783bf9d4be39168a43180041dd4be241042e0370041dd4952d1043e01783bf9d4be34168a4488
  | 7, 6 => 0x41dfcea722349017783ba97ca74a968aa4880041dfcea5f2545606783bf9d4be4e968903680041dfcbe2405c06007873f9d4be4aa40b44880041dfc952d07c0200783ba97cb04aa20b44880041dd4952d120420170041dfcea641689003783bf9d4be56a54b44880041dfcea72234b41f70041dfcea5f2b0b427783ba996be4a968a448883bf9d4be58255182b800439fcbe4a9202e0070041dfcbe2d07c06007873f9d4be461a0b448883ba9b0be53a54b448883ba97c9544168900380041dd4be2d1204203783bf9d4be56168aa31883ba97cb02d1489041883bf9d4c84a968901f800439fcea64254b44870041dd4cb5f254901770041dd4d84a954904170041dfcea3c1689003700439fcbe4a9683e007003f9d4d85e254b448783bf9d4be4aa305603883ba97c954416890018
  | 7, 7 => 0x41dfcea5f1689028700421fcea4a9202e01783ba97c95311689041883bf9d4953c1689003883bf9d4d84a954903180041dd4e446968904170041dfcea5f1a0902b70041dfcd84a9549000783ba97c95449d8b44880041d7c5a2410406007873a97c95449689041883bf9d4be56168622e883ba97c95449689031883ba9b09546968904187f3a97c952d1208e3180041dfcea62254b41d70041d7c9544968900070041dfc952405c0200700421fcea4a9683e017003f97c952d1208e00783ba97c95341689041883bf9d4952d154903980041dfcec5f274b448783ba97c953a968904180041dfcea4ba549017783bf9d4be34168903187f3a9a0be4a96890478873a97c952d1208231800429fcea5f274b44870041dfcbe341689000783ba97c954716890418004397c952d12082007
  | 7, 8 => 0x83bf9d4c858254b448883bf9d4be34168aa488853f9d4be4ea54b4488873f9d4be4a974b4488873a97c952d1549041883bf9d4be4a9689014883bf9d4d851254b44880041dd4c05f2549017783bf9d4be561689010883bf9d4be4a9509036883bf9debe2d1489031883ba9b0be4aa24b44887f3a9b0be4a9689047800421d4952d12082017873f9d4be4a9f8b448883bf9d4c84a9689003883ba996be4a968903180041d96be4a9689000783bf9d4b04a9e0b448883bf9d4d85f1a0b4488873a9b0be4a968904180041dd4de5f254b448783bf9debe4a968902e883ba97c952d1206215883bf9d4be4a9686c3380041d7c952d1202a007003f9d4e45e254b44870041d2a5a24104020070041dd4be4aa24902b783bf9d4be4a9689011883bf9d4d14a9686c17883bf9d4be58240b4488
  | 7, 9 => 0x41dfcec5f255182b783ba97c95441689017883bf97c953f1f0b4488863f9d4be2d148903187f3a97c952d1208e35800429fcea5f255182b783bf9d4be4a9689028800425fcea4a9683e01783ba97c8933968904180041dd4be441a0b448783bb17c952d120822b80041dfcea5f1d4a448783bf9d4be4aa306c2b883bf9d4be4a9a0902b8003f9d4e35f254b44870041dfcea5f2c0a41f783bf9d4be4a9d4902b8853a97c952d120822b883bf97c952e970b448883ba9b0be4a968901580041dfce4469689000783ba97c952d1202a1080041dd4be4a9bcb448783bf9d4be4a984b448800425fcea5f1683e03783ba97c952d150904180041dfcea5f230d02b783ba97c9544968aa4887f3a97c952d1549047883bf9d4be4a9689004883bf9d8be4ea54b448883bf9d4be2d15090318
  | 7, 10 => 0x83bf9d4953c1689017883bf9d4d14a9f8b448883bf9e0be4a968903380041dfcea5f2749017783ba97c952d120821a80041dfcea3c1a0b44870041dd4be4a9e8b448783bf9d4c84aa30902b883bf9d4be4aa30d02b883ba9bebe4aa24b448883af92a894196890418873f9d4be4a9689027883bf9d4d14a9686c2b883bf9d4d45f254a848883ba9c8be4aa24b44880041dfcea5f274b41f783bbd7c952d120823187f3a9c8be4a968904780041dd4be58148904170041dd4be5a254b448783bf9d4e45f1a0b4488873a9c8be4a9689041883bf9d49535968a448883bf9d4be581c8a44880041dd4be4a87c2e1570041dd4be4a93c901777f3a97cbc4aa30b448800421fc952d1200200783ba97c9546168822b80041dfcbe421a0b448783ba97c954416890368863a97c952d14890418
  | 7, 11 => 0x83bf9d4be4a994b448883bf9d4be4a968900280041dfcea5f25518297873f9d4be4a968903380041dfcec64254b44870041dfcea5f254a81f7873f9d4d14a96890368873f9d4d85f254a44880041dfcea5f254901170041dfcea68a546c17783bf9d4d84aa30aa48800429fcea64254b448783ba97c952d1208229884bf9d4be4a988b44880041dfcbe58148900077f3a97c95461689047883bf9d4be3c1a0b448883bf9d4be4a988a448800439fcea5f2b0b43177f3a97cab4a9689047883bf97c95421a0b44880041dd4be4e9689041783ba99cbe4aa24b448883bf9d4be4d254b4488873a97c95461689041883ba97ca04a9689041883ba9c2be4a96890178873a99cbe4a9689041883ba9c8be4a9689015883ba97c95441a0b448883ba97ca92d1208231883bf9d4be4a9d4a4488
  | 7, 12 => 0x873f9d4be4a9689a488863f9d4d35f254b44880041dd4a74a9689001783ba992be4a9689031883bf9f2be4aa3cb448883bf97c952d1204e2680041dd4be4a95090417003f9d4be5e1689003783ba97c952d120821080041dfcbe4e9689000783ba97cae4a9689041883bf9d4be4a98cb44880041dfcea5f1509031783bf9d4d85f2c0a448800439fcea4f254b448783bf9d4be56168622a883bf9d8c85f254b448883bf9d4be4a9689248883bf9d4be4a9ccb44880041dd4be4a96890077853f9d4c85f254b44887f3a97cbc4a968901f80041d7c952405c2a0070041dd4d14a9688236783bf9d495469689039883bf9d4953c1a0b44880041dfcea561686201700439fcea5f254fc48783ba97c95461689015883ba97c9544168902b800439d4be53a54b448783bf9d4d14a968a4368
  | 7, 13 => 0x439fcea5f1a0b448783ba97c9544168a4488873a97c952d120821f883bf9d4be469a0b44880041dfcd14a9686c007873a97c95469689041883ba97c9537968a44880041dd4be4a9043e17783ba97ca74a968900180041dd4be4aa30822b783bf9d4be4a97cb44880041dd4be4a9688239783ba9c2be4a968902b800439fcea5f1202e03783bf9debe4a9689027800439fcea4a9683e017873f9d4be4aa3cb448883bf9d4be4aa08b44880041dd4be4aa209017783ba97c9546220b42b883bf9d4953c168902b883bf9debe4a968902a883ba97c952d120823d883bf9d4ca5f2b0b431883bf9d4e446a30b448800439fcea5f1683e03783bf9d4c856254b4488873f9d4be4aa30902b8873f9d4be4a968903980041dd4be4aa20b41f783bf9d4be561686201883bf9d4be5616862278
  | 7, 14 => 0x7f3a97cbc4a9689003883bf9d4be4a978b4488003f9d4be2d1208e03783ba97c952d1409041800435fcea5f254a84877f3a97cb84a968901f883bf9d4da5f1a0b448883bf9d4d84a954901f800439fcea6c254aa48783ba97c9d2d120822b80041dfcea4a9e0b41f783bf9d4be4a998b4488003f9d4be4a968902070041dfcbe4a9509000783bf9d4d84a9ecb448800439d4be2d1208203783ba97c952d15890418873f9d4be4a968900e883ba97c9544968901f800439d4be4aa24b448700439fcea4a9202e0170041dfcea2d07c060177f3a97c952d1208e1f883ba97c9546a24b44887f3a97c95469689047883bf9d4be4a9689005883ba97cb04aa249041883bf9d4be4a968900f883bf97c9546210b42b883bf9d4d85f274b448883bf9deca5f254b448883bf9d4d14a9686c318
  | 7, 15 => 0x83bf9d4be4aa30622b80041dfcea60a549012783bf9d4953c168a44880041dfcbe4aa305600783bf9d4be4a968723180041dd45a24104060170041dd4be4a920421770041dd4e15f2549017783bf9d4be57a54b448800439d4cb5f254b44877f3a97cbc58254b448883ba97c5a29120823180041dfcea64254b41f70041dd4954496890017873f9d4be51254b448883bf9d4be4aa00b4488003f9d4952d1208e017873a97c9546220b44880041dfcea4a9e0901770041dfcea6c1549003783bf9d495461e0b42b883ba97c952d1203e15800439d4be4a9689015783ba97c9546968901580041dfcea341689001700439d4952d120820170041dfcea5f275182b70041dfcef5f2b0b43170041dd4e15f254b41f700001d4be4a9688e4160041dd4be44968900370041dfcea2405c06017
  | 7, 16 => 0x873a97c952d1208203883bf9d4e446968901f800439fcea72234b448783bf9d4be58230a44880041d7c952d1043e00783bf9d4be3a9489031883ba97c95449689001884bf9d4c45f254b448800439fcbe2d1200600783bf9d4be4a96cb44887f3a97c952d1208e01883bf9d4be4a968900b80041dd4952d1202a01783ba97c95441689031883ba99c952d12082368873f9d4d84aa34b44887f3a97c952d1208e3080041d7c95441689000783bf9d4be3416890018873f9d4be4a9a0b4488873a97c952d1208201883bf9d4c54a968903180041dd4cb5f1689003783bf9d4d85f254a848884bf9d4be4da54b44880041dd4953c16890417873f9d4be4a9d4b44880041dfcea6425490177873f97c9546210b44880041dfcea5f254901870041dd4be2d1202a0370041dfcbe4a87c2e007
  | 7, 17 => 0x83bf9d4be4ea30b448883bf9d4d858254aa48883bf9d4953c168903180041dfc953c1689000783ba97c952d1202a03883bf9d4be561686c31883ba97c95481689041883bf9d4be561686217883ba97cb04aa24b448883ba9b0be4aa20b44887f3a97cb04a968904780041dfc5a2400c0200783bf9d4be481689031883bf9d4be57254a448883bf9d4d84a9549003883ba97c952d1202a01883bf9d4be581a0b4488873a97cb04a9689041883bf9d4be4ea55182b883bf9d4be4a9689023883bf9d4d85f255182b80041d7c95241042e007873f9d495461e0b448883ba97c95449689003800439fc952d120020077f3a97c952d1208e0380041dd4c84a968904170041dd4be4499cb4487873f9d4be4a988b448883bf9d4be4a968901380041dd4e85f254b448783bf9d4be3416890038
  | 7, 18 => 0x41dfcbe4aa31082b783ba97c952d1201c0c883ba97c952d1202e0c883bf9d4c85f274b448800425fcea5f2543e17783ba97c952d1046c2b87f3a97cbc4a96890178873f9d4d85f2551848883ba97c954499cb448883ba996be58254b448883bf9d4c84a9689031883ba97ca74a968903680041dfcc84a9689000783ba97cb54aa24b44880041dd4be4aa31102b783ba97ca74a9689017887bf9d4be4a988b448883ba9a2be4aa24b44887f3a9a2be4a9689047883ba97cb04a96890158003f9e8be4a9689047783ba97c9544168aa4880041d7c9544a0cb448783ba97c9529120822b80041d7c952d12042007873a9a2be4a968904180041dc2be4a9689000783ba996be4a9689003800421fcea2d1200601783bf9d4be29120622b883bf9d4be51254b43180041dfcea64274b4487
  | 7, 19 => 0x83bf9d4be3416890178873a97c952d1208217883ba990952d120822b883bf9d8be4aa30902b80041dfcea5f1c8b43170041dfcea4aa30f02b7853f9d4be4aa30902b883bf9d4be4a9689024883bf9debe4a9d4b448883bf9d4c84ea54b448883ba97c952d1202a12883ba9c8be4aa20b4488873f9debe4a9689031883ba97c952e9689041883bf9d4be58148901f800439fcea5f2c0a44870041dfcea5f168900a7873f9d4be4a9c8b448883bf9d4d35f2c0a448800425d4be4a968821f70041d7c9544210b448783bf9d4e45f255182b883bf9d4be4a968902f883bf9d4be4a980b448883bf9d495479689036883bf9d4be4aa30b433883ba97c953f1689041883ba9a2be4a9689015883bf9d4be561d4b431883bf9d49e4a9689017883bf9d4952d15c90368
  | 8, 0 => 0x41dfcea6c2551a5a2440020efe752f92a682d12200107752f92a5a241040300083bf9d4be4a9d4b44880041dfcbe4aa31085a2440020efe752f960952d07e20efe752f92a5a240c43f200873f9d4be4a968903180041dfcea5f254901701c0020efe5f254b4480f80220efe752f92a8d2d1206320000439fcbe4a968900070041dfcbe4aa34b4480040020eea5f254b4480b85620efe752f92a5a29120033077f3a988be4a968901f983bf9d4d15f254b44815c80001077532d7c952d121c01077f3a97ca24a968911077f3a97c9b4a968901f90041dd4be4aa31105a2440020efe752f92a480b806001077f3a97c952d07c070000041dd4be4a96890157000020eea4a968904100bc1dfcea5f254b4481b05e60efe752f92a5a2405c1d20083bf9d4be58168a44880041dfcea4a968a44800c0020efe752f92a5a0f80620efe752f960952d120572000041dfcea6c254aa487
  | 8, 1 => 0x41dfcea5f254b45424441dfcea652f92a5a240c640107753457c952d1208300083bf9d4be4a9202e12883bf9d4be4aa30f05a244c1dfcea5f254b4481880660efe752f92a5a240c44f3077f3a97c952d154901f90041dfcbe4a96890010040021cfe752f92a5a2a92220efe753457c952d1489120083bf9d4d85f1689003883bf9d4be4a968903115480001087f3a92a5a24005c01077f3a9a2be4a9202f1077f3a97cac4a9689036983bf9d4d85f254b4480fc8020eea5f2c12a5a241060010e7f3a9b0be4a968911077f3a97cac4a968901790041dfcea5f254b4512440020efe7525518782d122001077f3a92a5a240c4030000041dfc952d120020070041dfcea68af92a5a0fc0020efe752f92a622d12200107752f92a5a24104070000041dfcea72234b44870041dfcea5f2c12a480bc0020efe752f8b4481880e0000083bf97c5a2400c00f077f3a9c8be4aa30b4489
  | 8, 2 => 0x439fcea5f255185a24441dfcea5f2551a8c2d12240107752f952952d120830000041dd4be4a9202e1570041dd4be4a96890411b40020eea5f254b4482085e20efe752f92a5a2a9200720083bf9d4be4a968901a883bf9d4be4a968a4481b4c1dfcea6c2f960952d12260efe752f958952d1205720083bf9d4be4a9206c17883bf9d4d15f254b44818c8020efe752f92a480b83a001077f3bd7c952d1206300083bf9a2be4a96890008000020efe752f96052243c1dfcea6c2f92a5a2400e401077f3a97c9539168911077f3a9c8be4a968901f900439fcea722f92a5a2440020efe752f92a5a1b07e001077f3a97c952d07c2f00083bf9d4be4aa30b42b800431fcea5f254b4522440020efe5f2c12a5a24002001097f3a97c952d1203f00083bf9d8be4a968902b800429fcea5f254b44815c0020efe752f8b4552400e001077f2f92a5a2400c011077f3a97c952d1206c2b9
  | 8, 3 => 0x20efe752f92a8c15bc1dfcea5f254ea5a240c640107752f92a5a24104571077f3a9b0be4a9689017983bf9d4be4a9689017084c1dfcea5f255185a2400e401077f3a97c952d1207b0000041dfcea5f254a84870041dfcea5f254b44808441dfcea5f255185a24006401077f3a97c95240ac2f00083bf9d4be4a968901b80041dfcea5f2b92a5a2440020efe752f92a5a2407200107752f958952d1208300083bf9d4be4a9ecb44880041dfcea5f2b0b44818c0020efe752f92a512405e20efe752f92a5a240d86320083bf9d4be4a968561f80041dfcbe4a968903600400001077f3a9a2952d0d9e0efe752f92a5a240c42f20083bf97c952d1202e0080041dfcea4aa30b44800c0020efe752f958952405e001077f3a97c952d1205300083bf9d4be4a988b41f80041dfcea5f230b44801c0020efe752f958952d07e0000083bf9d4be4e96890f077f3a97cb04a968aa489
  | 8, 4 => 0x20eea70af92a5a243c1dfcea5f254b4480f8064010e7f3a97c952d1200300083bf9d4be4da54b41f8000020efe75254f05a243c1dfcea722f92a5a2405e60efe753617cac4a9689120083ba97c952d14890418000020efe75168900300b8020efe752f8b452240c620efe752f92a5a240c4573077f3a97c9539168a44890041dfcbe4a968902b0040000107752f92a482085dc01077f3a92a5a2407c0300000439fcea4a968900170041dfcea5f254a4480bc0020efe752f93a5a240ae0000083ba97c952d1043ee0083bf9d4be2d1203e038000021cfe752f8b44801b8020efe752f92a5a2401a001077f3a97c8d2d1200700083bf9d4be2e968900380041dfcea5f254b4520fc0000107752f92a882d121c01077f2f958952d12001000873f9d4be4a968901f883bf9d4be4aa34b4480fc8021cfe752f92a8d2d1220000083bf9d4be4a87c2ef077f3a97cb04aa30b4489
  | 8, 5 => 0x41dd4be4aa24b44820c0020efe752c12a5a24006001077f3a97ebe2d1200700083bf9d4be4a948902b800439fcea68af92a5a2440020efe753617c952d07e00107752f92a5a24104630000041d7c952d120820070041dfcea5f254b41f0dc0020efe75254b44801806001077f3a97c952d07c3900083bf9d4be4aa40b448883bf9d4be4a968a44818c8020efe5f254b4522400220efe752f92a8c2d1206d3077f3a97c95461689017983bf9d4be58254b4480fc8021cfe752f960952d122001077f3a97c95240c42f0000041dfcbe4a9202e0070041dfcea5f230d05a24441dfcea5f2752a5a240ae4000083bf9d4c84a96890f077f3a9b0be4a968902b983bf9d4be4a968901f01c8020efe752f8b448018060010e7f3a97c952d1200700083bf9d4be4a968621f8000020efe5f254b41f0038020efe753117c952d07e20efe752f958952d154912000041dd4be4a96890217
  | 8, 6 => 0x83bf9d4d15f2c12a5a2448020efe752f8b4481b00e001077f3a97c5a2405c071077f3a9b0be4a968903190041dfcd85f254b4480040020efe753917c952405e20efe752f92a5a240d83f200873f9d4be4a9689036883bf9d4d15f254b44801cc1dfcea5f254b4480f85e4010e7f3a97c952d1202f00083bf9d4c84a968902b883bf9d4be4aa34b4480bcc1dfcea5f255185a240ae401077f3a9c8be4a9683f00083bf9d4be4a974b44880041dd4be4a968aa4820c0020efe752f8b44d2400e001077f2f92a5a240c40100000425fcea5f254b41f70041dfcea5f254fc5a24441dfcea5f2c12a5a2400640107753617c952d120831077f3a9c8be4a968902b90041dfcea5f254aa480bc41dfcea5f25518682d12260efe753617c952d148913077f3a97c952d120060190041dfcea68af8b44801c0020efe752f92a5a2a87e001077f3a9b0be4a9202f00083bf9d4be4a9202e108
  | 8, 7 => 0x41dfcea5f254b44819c41dfcea5f2c12a5a240da401077f3a958952d120031077f3a97c952d120561f90041dfcea68a54b4481b40021cfe752f92a5a240ae20efe752f92a8d2d120573077f3a97cb04a968901790041dfcea5f254b4582440020efe722f92a5a2400220efe752f92a5a240d8072000041dfcea5f2b0b431783bf9d4be4a968901701cc1dfcea5f254b448188ba40107752f92a8c2d120831077f3a97c9531168901f900439fcea5f2b12a5a2440020eea672f92a5a2410620efe752f92a8c2d148913077f3a97c952d1202e0190041dfcea5f25518480bc0020efe753612a5a2a922001077f3a97c952d1204f00083bf9d4be4a9683e1d80041dfcea5f255185a0fc41dfcea5f254b455240c6401077f3a92a5a2405c0300083bf97c952d154900080041dfcea5f2652a480bc0020efe752f92a5a240aa00107753917c952d120831077f3a990be4a968902b9
  | 8, 8 => 0x21cea5f254b44820b8020eea5f2551a5a2410620efe753617c9546168912000041dfcea5f1202e037000020efe75254b41f00bc1dfcea5f254b4522407e4010e7f3a97c952d1489100083bf9d4be4aa3cb448883bf9d4be4aa34b452244c1dfcea5f254b4481580660efe7534d7c952d1489120083bf9d4be4a968ae4880041dfcea5f254901f0bc000010e7f3a97c952405dc000083bf9d4be2d07c06e0083bf9d4be4aa34901780041dfcea5f255184815c0020efe752f92a5a240e620efe752f92a5a2405c2520083bf9d4be4a9689a488000021cfe752f92a5a0fb8020efe752f92a8d2d07e001077f3a92a5a240ac030000041dfcea4f254b448783bf9d4be4aa30b44818cc1dfcea5f2b12a5a24006401077f2f92a8c2d1200100083bf9d4c15f2549017883bf9d4d15f254b4480bc80000fe752f978952d121c01077f3a97c5a240ac070000041dd4be53a54b4487
  | 8, 9 => 0x20efe752f92a8c2d154912000041dd4be2d120820370041dfcea5f254b4480740000107752f92a892d121c000083bf9d4952405c02e00003f9d4be4a968904770041dfcea5f168a44801c41dfcea5f254b4481580e4000083bf9d4be3416890e0083ba97c952d120821f8
  | 9, 0 => 0x83bf9d4be4a9689036883bf9d4be4a9689017883bf9d4d15f254b448883bf9d4be58254b448883bf9d4be4a9689003883bf9d4be4a968900180041dfcea4a968900170041dfcea5f1689003783bf9d4be4a968901f800439fcea5f254b448783bf9d4be4aa34b448883bf9d4be4aa30b448883bf9d4e45f254b448883bf9d4be4a968aa48883bf9d4d85f254b448883bf9d4be4a968903180041dfcbe4a968900070041dd4be4a9689041783bf9d4be4a968a44880041dfcea5f254901770041dfcea5f254b41f783bf9d4be4a968902b883bf9d4be56254b4488
  | 10, 0 => 0x41dfcea5f254b4487
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xbe0037078309eafc2a994602
  | 4, 0 => 0xfc773700f45d56dbf25d6583ec916ffce6c2932fe29c337cdfbccafcdbd41fcbd9c3ec33d6afc5acd5634326c07ddbadb575cdbba51bffada4963175a37fe741a1b4a8c08f236a5b8bb12924812cc2807cc4111d7870894b6170970d58fa1d434e4c5cbb48dcbec03838b3ec2d16eaa829cc60e2228aee7418e9178e0de672b50c1ffb0101d8788e
  | 5, 0 => 0x54fb86825339707d51e84ae351c4014250ee5e7b50d8092c4e0f6f564dba7e5b4b5a636648c542e545665bfd4425b9a441ca34c8413aca563ee84e1f3e1922bb3d80c1453c31aa343bbc49f13ab65892395f13d337a33ab035339275351a886132d3ccd730a4a796304c23ad2e5c6efa2da3b7d72c45a3202b74dd052a4a132f29ab07ba2929f1fa250389cc2429634c2335bd77228421aa2188cb292122f95020632a541f00e59c1e3b44001825f13716f3710a1538c2f9151a80c7142fec5f13b238df124fcebe11771ab3110d0ec30f9db8960edd8d870a6558c00966ef8709443e7f04a02e52041a5cd9029743ff021c69260204a19b0041c042002faf20
  | 5, 1 => 0x97335bb996fa521b9644720f95fc7eba93d88a9993219473925663928fc1fc988f83cf228d8b826d8d00bc828b880c168b11f55389c91dcf883247e18792bdb784d4027b8497952284207c8083c871c182b75bdc81b258be812553eb80d3682680cf26047c78ea357c5c90917c10f5737aee2df17a4edee379d856cb76691da575e2b6dc75db14a8759f5adb73cbe0347331317a731fe48b726c3de272619ca571a7ec137178be5e70ef591e701f577a6d59f6876ac4d41c6ab36b2e69aaef0968dcc276688228cf67c210ca676117be66b0a78466758de0665657df62e416a8621161ce5e3dd6395cc92ba858dfa08857ee8ce757ca2fe4565c4e19560c9cb0
  | 5, 2 => 0xf17bd062ef0f14a2ee61492aeaac24dae77c2ca9e66ccbaae507a17ce2955a61e23a6fa2df452997de29d7fcdd61eab4dc4190d9dbf9e10cdb140d8ddafb09bcd828e074d8105e43d7e0e7ccd604ec53d35969d2d292ab1cd209913cd14d9af9ce975005cbf5a27fca98987ac8d2c4e3c2fa3f56c2efe871c0d273e1bed06557be155e88bc8830c5bc597794ba63c7aab7f37261b7840df7b763892eb75a50edb4dffd92b40624cdb401bedcb2cdee93ad67762dabf690e8ab59dac2aac23757aa8f5b8ea93605eaa83e9b94a799a453a76b826da6e87ce3a51446eaa4ebdba7a3c59f47a3bcea80a02c96339e4a49099e09b3df9ce6db3698b8fd4d9785e7fa
  | 5, 3 => 0xff9dd30efe1860dffde8873cfd90b3c0fc8d4370fb2901cffa6d56e1f797d4f7f33dc42ef3372beaf319f086
  | 6, 0 => 0x1bb2546c1b76b4581b0d2fa21a83f6441a7a2e201a5fc01c191d002118d88b6d18ac0fab188b8a9318697a261800fe7c17cde1b51796334b177038f816ecb6fb15eae28314751063139d073c13654e1212f17a3212958e53128c0dee1232d75211f20fa41174741210019ad30f9f0bfe0cfb44400ca9e26b0bf930db0a6512080a4c9eb909b9d5410913ef7008ec035d0867710907e0763d07c3f985076ebaa00741c578071b9cac0680edf20662c16105b40bc0054228aa04f7a88b04cd67b80451b84e03def9760394477e0378ce4e03359529030b56a602f431e802dc739902ca7fe50275601b0248401201ea3c65018688210123cfa800b4cd360007d0ef
  | 6, 1 => 0x40c389d7407266a540204e69400929ab3f35b5e83eeadf3a3d60bdd53ce9dac23cd8dc1e3c8862c33be118f33bc885c73b0cd3953a179ea039fe01083998a944385e2fca371683df36d714bc36c0adaa366f6a83342d89c9341c0ace3384ce63324adf4131b0aa1f30de35f32fdc617b2f2aaee42d8b38152c80d5032c7d8ce62be910a22b65f30a2b5fab622a9413082a82f7852a16cda52a020f1a29ba3ac429add79e28731bb22798a88826b26cf2260f1667237db594236f3edd2315f8a822f85bca22d38b9a22a5e5e42120f9c82114923b20b8e93820981c5a1ed25c9d1de9c8f21d7770021d71627e1d1f97e31ce595c41c708aa21bee56951bdbbb5d
  | 6, 2 => 0x5e5191975e35f18b5df6bd8a5ddad7345db2e7a35cf85e665c12fe975bca82a65bb15ae55b5a1fd65b4961db596802195937563558b040245858416f57a0d81356d20608563fa4e9560e084f55eab3ee557dc9d1551e8aa854cf1e355420f48753ae3217537af9745289a564515b4d6a50d5486450c21ff25083cfab5031c5704f55e68c4e826be14e3c02114df990ba4da2f5504d764d5b4c4be1584b8ef2234ae071f94a38beb54a0cd7f74a0cd55e499ef53347e06d7a479c0d604764b87e47627f33474aaeba471883b246ae07fa45d2aaef458c1e5943abb9bc4367aeea4316efa942e1f05142ad50834281418c41c3a28b4145bde44140d136411f8cc4
  | 6, 3 => 0x7aff87af7afbf9b07a70712c79d821a6799507fe7942e59978dbecf1786576ef785497a877eb188b779ebe5576f8830976c40aef75b5034775617eb473f936e973a8dfb87352357d72d4c57a724b494c72447b8571dcbf7371c08d4571bae067713b71b47052936d6f1009a06f0f9af16ee8eac96ed908156e66493d6d7758f86cec14d26c71de1a6c09194f6b5497936a4de9f96a1045db6a059ccc69968a6b698d403d68ff9ce368eb0fc868d20ed5688e90c06775743a675292e566f3402d66dba8c265e267946546818f6390742b6327342f6310da8b62da8d7b62b478006242bc6361a550e1618d8c58612e6dce61299dce5ff7fea65f75ca995f5e4a64
  | 6, 4 => 0x93a70b769387af2492aadc4992a24b77929f965091deef1691504c879107407790e07038909390df90156ded8ff50e9e8fc482398fbf55f78fa2af158f6412808f5c0f0f8f52fdac8e8d3e718dbc7cac8cae5ad08ca786808bd8099e8b8bf6538ae7916f8acc6f828ab89c548a0be4e189c6772e8983316b8959d6a487b062d78755d052873cb2e0871e21e88699a47f8669acfe8605898885930d2484ada3468431939383f57974836d32f083471d758279db1481e8482981a366968121a4f67ff89bec7fd8b3897f849c177f447fd17eb4c47d7e6dd01d7dcde3327db2af597d6c1aa07d401d007ca3bb6a7c8c60f27c343b5b7bfc15c77ba945597b987f17
  | 6, 5 => 0xbbfdbcd8bb16e0c0baf2a07cbadbfacdba686096b996feeab6dac9feb6ae06e8b68579efb6257fc9b5b52458b5995413b53869fdb4ac27fab3e74221b39790b8b33415e8b2d228b5b2d1d17db2619cebb21d278fb06c5e31afaf7ea1af2917d8ae4cd816adc5c15dac863826aaf392e9a9bb1063a9b0d4efa9039bf6a8b9fe2ea8051ca9a7e61e67a77cb200a5e0cb73a5280a4da4e0d9baa44307eba40e429da3b7f626a22d49ffa20c3de0a0ea8a04a078ce679ff708809f95d9589e0c70189df5cd869db515389db031d79cbc87f09c93faf79c091a1e9be87bf79a61ffbc98bea3ce97e6cc0396b1b6b8966675c6953798e094d95c2693ff4b4593a72dbf
  | 6, 6 => 0xe4b2d775e4848d10e41547ade3fc06a3e3c3ec4fe316ebbee244ca75e1b3a359e089c56ce038d1d2defde84dde1b646cde14ddb1dda92c49dd7d3487dcfb007adb157d35daf37607d9983478d94a4139d9089318d6e7940dd42b44bed3eb3ce4d3dc88b7d29cc804d2609790d2380a97d0e2b641d0cc48f6d0c24dd0d0bbe70cd060eb1acfac5d69cf8ad30bcc341fd0cc042509c8f30392c8b0ae5dc859dbcac7fff633c7c11f9fc746a1ddc6f1b0e2c63b0f4fc63985bdc6304547c6050215c5636597c43b9b8cc305af2dc2fdbfcac2748692c1f69ba1c17d2f79c1299d62c04c1fb3bfa6b580bfa62c5dbd82383cbd79c1e0bcf8e666bc597794bc13babd
  | 6, 7 => 0xffa36c54ff99156ffed1659cfecd0944fe77fb2efe2ce616fda62fb5fc554617fc36496dfb4a2619fb13d02cf997db63f9115578f9068756f8e071dbf85fa410f823038bf7650d08f75025d5f6d889b4f633d320f5e867aef510dc02f44e18e3f42441b6f3cf6617f3bdba3ff366487df29e9883f22a24c2f0f667e6eff94f9eefa31061ef771b91edb4a016ec8b0ffaec66669fec49dbe9ec144f8febdb08b6ebb13b43e935fadae90c9867e8d79ab2e89fbde6e84dad35e7f961e6e74a176be72b0b31e72265d7e71bc04ce6effb29e6b7b64ce53cf1e4e4dfe6a4
  | 7, 0 => 0x1547f0f514f554c014e91e6414dd348014b4c6a8143c71b513a7a8791348eb4712e846a912a986991276dc4b123b3b991233ad0711e6198e116ac542110559af11049d23108cfe00104452cf1026a74d0fd3eae30fc941d00fb45c310f21fb120e108ead0de116c00de032930d85dfb30d65140a0d2ae08d0cd0bf8e0cbeb80a0c9088400be7bbfb0b0c7ae60b0574dd0ac657090910556d08ad5207071de44c071cd20a06a2691b0658a3840613710f05dc0f68059437fd04e59a8e047202e8041bfdb903efcedb039c3b350330632002ef2e2002ae2f130293f713027538170228c48d01f70f5901d50ac201c0569e00ffc1b100d9fd78008d02d9001a9246
  | 7, 1 => 0x3269cf10325478cc32283a81319b8e583128cf80303124fd2f5bbeb62eff9d632e36469d2d6aa2b22d071ca02c81b1482b12df282ac2e5b128dbe42928c3ad6928bbb68f28a69fe827f25fc927d0acca27c40c0c27b0bb2b278ed9b725c7d51d258761602515c5ae2511f6d2249ea49f24895989245e6b932414985723ebacbb23652a65227001202179947a2164bc74213fc2e2205fb82a1f92be471f6f56521f5f4aa51e380f421e1c2bfa1dca20c51db509e61d9b6f391c72ca541c48b5b41c2949581c13630f1ba7154b1b393b941acb3f9f1a959ecd1924dec01900f4e21844494917db094d17b6309617b2607c1761c56816a6bbfa1641617615c280ac
  | 7, 2 => 0x44a5626c44a455984489a33b44797c2d4417e79e43d8772543d4109443c42a2743ba5cba43ab73044385cc6a43432c05433c06d342ee3b0a42390775422a3619420413bc41af1de7419a06ad40f4e1e340b3acb940531edb4038267b401f92f3400078113f9d5ee63f352b7e3eac5b543e42b90e3db72de63d79b2953cad51bc3c4f9fde3c3a92e43c25c6cb3c002b623bd152e83b5847213ae07a083ad613143aa231613a37ab113a3163f339cbd28639c09b7d39bb85c739443e61392bae5637e605ea37734712376cb654375ae4773649f580361792c8350dcf8f350c99a434c6f0f734b43425348b9b82344342de33b5960933ae89863352c75532ed022c
  | 7, 3 => 0x5ec3219c5e3c9a135e1df9ad5d974a875d1424495ca860015c864f945c6eff7f5b9ed5895a9777725a675ac459b137c558ddb57758850552585b816a583aa1e6583890ad58375ac257f2228157b65ca0576e5c135708ed1a56eec64156925d3f56626415556b744055553ca954f8b56854cad22054c64f765487a8685453909e543b4710538d4f7d530297df523fc59f522a5e8151fc5ab351ece33051a0fc484ffc56194ec8ec124eaf92674df0cf7e4d4b17094d15d7204c28b95f4be677ad4bdfe6ef4bdbef4f4bd683444ac9c6be49ef59d84965ea204955af4248cecad54885053e484e8b4e47fbcee4467c0d4f459c001b4589dca9455183d544ad6e67
  | 7, 4 => 0x78888286781025057749890077475e6876a72e0676648e6575de5ed475b388a2754c4d1174fb0b617481cf7873f936e973d981e473a18ccc734ab6bf72c602c072c58df8725ddb5771e5526b715dffd8711b909c70e9eb5f709a62547054cce26fa68c616f8565986f82c8786f76404c6ef40c3f6e40bd866e0a03796d827dc56cbb5ed46c03ff156be60f586bdb3b496b91403d694ca733691d0a7f68f2fe9068cbe1076859ec6f680e313967bf7413673d400666a9b30465f7640c65e4294a65d3f9a4652ed4da646e8011644d32dc63da740462ef320b62956a33627c413c626d2d6161d71c7260c8749060a473b35ff890cb5fd523fc5f9ad7135f177711
  | 7, 5 => 0x9c1440d99b29825a9aefa0599a4ce21b991b27fb98f5b91698bc2b95985c8ae697fd07fd97c2bb1497a174c696f733da96e8ed4b9657cfba95f0c3de92e8d1e792ba77ca92a0108f927a8aa19226f6cf920f2762919322c990a65a7f8fb09c8b8f8605e58f79ee288de189268cc15a708c9c97bf8c1648998b2ea6cb8b1474218adda8ce89610c0d89301c95892609d88830865b87c88f2a86ca25f186b604f5869e05b0867b5adb85f057e5848ec28b843b20bd83ee021c82fe0bfa82db924682cf3b90827bd7ed817d93438106b0307f8bcac37f190beb7eb288987e14f8d07d5cec3a7c87d8097c27572a7b1ce39f7b04fb0d7af3ea2a7951c4cd794a463b
  | 7, 6 => 0xb5189f96b4ff54d8b4efa655b4b51984b4a304a0b4425aacb4123f0cb3f635d4b3e4bbb3b32cdf0eb2f6f34ab2831eabb281d2d0b27caea1b26548b3b23f3350b0eb4786b03a7e7eb0380906aface793af7df278ada17bc0ac7a4227ac67ebf0ac4e05e3ac32370fac236dc9abb9369eab0f763ba9ed9174a9bd5656a9811645a9664a9fa9619dfca8f2d313a8ebb905a82c5c86a7f4477ea7ad4999a78b18d7a78334f9a6065364a605bee4a5c0afa3a5aa61c6a577a744a4f6a5b8a4bd4952a40d109ba246836fa212ede2a1f7969da1e91c7aa190f79aa087ad58a02fd4059fba07899ee3cc629ecb6db69e1f480d9d0991b99cb06eaf9ca1effe9c8a06e6
  | 7, 7 => 0xc8453473c7d58360c7ccd8a1c7a00fa9c79b7410c73aaaa7c678d958c6096d27c5924a24c58124fac57d8b99c5722a56c507f400c4dbc3e2c4da5fd9c4843ee2c4598fd5c42df26bc3058ccfc3053673c27a6b5cc2733229c2296c92c1c5e680c16982abc0f6c3d3c0c2cc66c05110c9bfbef595bf7c5530becec7a1becd91b6bea6560fbe8296b9be4c9394be12a902bdafbde1bd92a95bbd5e3df5bd0b1536bcc14f9fbcbc1958bcbb153dbc98b988bc2dc915bc207a34bba4700ebae9c792ba2d18edb93efce8b8d4a664b88ae0cdb889aae2b8831a24b8527257b8275abbb7a526aeb6f161a3b6c5985bb63e1031b5a5c65cb58d36cab54c1e5eb548296a
  | 7, 8 => 0xe138c8abe0f7a935e08afb25dfe5d65bdf88909ede61acbcdd36d9f8dd200cf4dcc13a63dc9f35f8dc3f0656dbaddb42db33f225da87d5c6da2073abd96c3847d94ef92cd8dc3a54d7de099ed7ddf75dd726f30fd720f6f2d6fb7634d5ea04d9d569f46ed567d0ccd3bf8483d36fd31ad2e37a68d2e2a991d2aa13dfd277c3a2d20504cad1b7a653d16de0bcd1233925d0d67f60d02f3625cfcdac82cf7ad979cf5cf82dcf4d1956cf4b7875cf16dbc4ce7a4fa7cdbd775ccdb693ebcd4a860dcd3cbdddcd185292cc5b6b4bcc33dccecbe8ac73cbe4509bcbc50bcecba75d9acb9d55c1cb72a5c0cb57ddfacb526b92ca26d134c8e3bb46c86d5366c869666f
  | 7, 9 => 0xffbe21e9ff4b6311fee87b12fc4f595bfacadc56faa24f5dfa2b653afa2b28f3f92e6422f870af13f7f98a9ff7ddcddff794bc4bf715ba8ef68cd995f64313fef5b58256f55a1bb9f50cc7bcf49d24d2f345ed46f2658af6f23987b5f1f45d19f1e08101f166306df131e351f084fd33f04a31b4ef9c280bef7b55b3edcdaa5ded72b936ec617588ec475a7bec300be1ec0bf801ebecb456eba7fde7ea8b1052e9b77e90e8d7d9e8e8891219e832b51ee7d4e61fe7d4cb94e7477251e73a5ec4e6e6716ee6643d61e65fc628e5632b2ce4560231e413ddeee3a842e2e35922e4e301715fe2e9b6b3e2e04906e1b31a93e1a55b0fe1665daee15571db
  | 8, 0 => 0x2867bbc127c86ce0271e46cd2625bb48260a3442251dd74624e1973524bd5bfd2478b27c24739666237879ae2300b101201dca421f8c092d1eb12ddc1d0dc18d1d068fc41cf90fc21cbcca2d1bcc21c51b4f4f561b184ba21a2beea61986c9dc1866b64a17004fd61621da38158ab62a148bf6d1141ef2651379cd9b12db873b11675b7b1050b23c100581e10f74b3680e43a6a20e417f3f0e24d1280ddb0b910db4c1470d7fac5e0d77857f0d35e6c70cd260b50cceeee50c5fb4c20c5049be0b299385099dfa6808f735470872c606084ac7d9079868f0076a49b506464200051399410414db5503e47f3b0238056b016dcc22014df15e01045c7a00de250d
  | 8, 1 => 0x6c0f35376baab2a46808822967624c8066ee380765c7801a655c9850608f9fc260658b225fab27c35f9b69385f941f8d5ee8150d5eb2743b5c611eb75b7e9ad65a5e36e459ffe03c59c22dac5950f1a6591d08e259122a2e58808de457db691a54b93f2353f405c64fcb43744f66692a4eac42e24da98e344a7578f248a9effc48685c0e4804d5fc4613e4c744f6d2e644a9d8474368387f41d2ba724112dc8441040b2840f323c3406c6b6f3c3cbf563c369c323c0c633c3bb191b93b9177683a5fe96c3a1bee393976f127384527ab37fb621435f247c434b0a7fc33e75136322c9c64316c405d314651d02d6425a12b4031802ab77d3a2a950ad328b524ff
  | 8, 2 => 0x9e8430329e0f73929d5b89a39c8a990b9be3c788993fb8ef99158ad69870660c97fa38e197383e0897188d8f96193021956fbdb794ca98ed944f7e29930dde619208561491be907d90a871e590034d1b8ff8c4bd8cb9acb98ca1daac8c02962a8b31208a8b0ee9708ae75af38a5dfa5389b8d589888972e98811fef187c848728758dc418514c83384cb029c84abef318454fbe982a0e467805b32b880576852801d00d07e54807f7d20d78e7ceecddf7c7bb2c47b901c807a22df9379d919fc77ea4f61759e6f817545a4ee7415e35273cc1dbb73789424736897a9721f221d719fd7cf7187782070d44f526dd1fc7e6d6e766c6d24b0d56cd88bfd6c9eb5a4
  | 8, 3 => 0xde69b789dda5b298dd778287dd17c87bdcd90103dcce02e4dc6a7cd2dc6412d0d841a0ced7a911f4d6ce7d0ed697600fd58cdd46d511b8b5d3a2db53d32d3fffd1269f72d0de2fdecffd0e34cf7084efcb35c262c8b6410cc8ab97f9c4f802ddc4eb4ad0c4c66b10c47e9c4fc4214646c404dde1c3e7cb06c335e159c2bcb9dbc01a211ebfb33fd6be71a00ebd0f9ed7bc6a7a0dbac8c868b9b91e99b96f5902b942eb94b8777ed1b82db93ab7cad13bb7ca3328b7ae280bb47e50d6aff810b7afae15abafaa3173ad88bb71ad7f7afbaa14397aa9015c32a7f74972a7412e11a740fcbaa71401f5a4517c53a22a26a8a227ae5ca0f685289f8a30819f161c08
  | 8, 4 => 0xff53bb8dff069d00fd5bd256fca7b63bfca68050fc25822efb60cfe1fa2d26f0f9357504f90c7bc3f8c2b62cf85f301af79cef54f699840ff65c08bef566aea4f51ce90df5081cf4f4b962fbf410ce99f3e69ccbf2a2f1a6f09f62d2f0559d3bf04f0c7deff21729efd60c0cef2c4ba9edfdd747ed83200dea0b25a9e9a79f97e91ee5f9e9137b26e8bb30b8e8696b27e8160beee79cd046e68949dbe5640771e311e9b8e0bec56c
  | 9, 0 => 0xfd8c2e70fc4a8ea8e0009cf6d5db65ebcf043061c8e7d80abdf5ef6ab7e8f329b1eed1ecb1a50c55b14186438c85317c7c18378268906bd460d99f9b51f7e0ff5152bc353cdf8b9a3939be7b347272a92e27fb1720ead852154374e0
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x9becf707547109ca
  | 5, 0 => 0xfd75dd84f99156f3f63464d6f42441b6f14e124eecd74190d9838c53d46f42add278e33bd195d73dd1261eaccdae3f27cc9dd4b0c6ec5a89c68e1723c1f0e06ebf7c5530bc48cad2b7e55dfcb7374c7ab6f0894cb60e887caaea3bdfa216ef129e8215c39caec7c89a2b4c2f9900cc3497f5420c974c89119421aa0f8f46c9408983316b81dbce147f447fd171c08d456980886b6961c75968ae164a6875923963ee3bb3607bfa7c59559867570628864ca5bcd243a917774340ea9742a5d98b40af00ca3817d8b72826dc921d8d942411c1f6b10e0a0460010d9aab
  | 6, 0 => 0x12635510124cef6511f3d2cb1190b4b31162854a1106a3491058e29b101c598a0f687b6f0e70dfd40e604fd20dcf9ba50d44874e0d32e3820d199a880c64a4c40c3e56760c10b1450bf95a900aef53bd0aec2e4e0a6c7fa80a3adb4e0a1f4bc10a14db2009b5a3fe099dfa680921038a09175167089ecf7d07f228ee07cfa90507789b0d07392d7207023a5906fd0f6906b05c2506ad0a8a069571f90658a3840646420005fbe97e05aec2530591190e053c037b0514139904e0dda504b17fe6048e99b5047fe7b7044fe02704492048038ace3202ef2e200290d851028a55c3022bec0601fc68160180de61016f90780165b93200fd7a6800de250d001b497c
  | 6, 1 => 0x294c9a132932eaae28d16d6528bbd18b285390d328471d2b28238c82275acf9c275551d82723134726d30eec26697159257a4231255171f524ead63723d9b43b23a60b8423564e1022330287220443632204037921edd83221b0ce7a2169453820e1567120b3bfe9207adc79201ac078200c53b71fe00f581eec612b1e4e02781e38d52a1e2d0be71e0ac67d1df1b54c1dc0cf431db509e61d4f74491cb4bc191c7488231c72ca541c283b1f1aa64c2e1a11fe3219b24ede1900f4e2186f077817b1d32f1791f993174e0e72161747b715ebf667159cf0f7158ab62a14e91e641427a7ec14139a0013f3539613cabc4213a7a879131f0dbc12d1f0d31296f493
  | 6, 2 => 0x3f4070fd3debed113ddb6b3e3dd747233dc712553d809afa3d34e6363cd38be73cd01d9f3cae0d323c5063d33c295d533c2189743bdda4fb3b8fda4f3b5e1d2a3b3aabe03a9fb2983a5fe96c39cdfc0238b0ddda382d79d2381061ad37fcb6753658dcd6364ab5c5364958aa3644181535f57cc935725c9b3548946634eb543434d396a3349a82e4346bad183450b3c833c2c503331b234d32bee9b7324d9f90322e356e32131d8b305df35f2ffcc6842fc6deb42ec142ab2e84817b2dcd277e2cc60aee2cb262332c6d784a2c608d5a2bf7c2c52bd18e4c2b90aa952b360e6c2b1ecec82afe50902a426daa2a27a5142a19909529dbd1ac298de6b2295a1555
  | 6, 3 => 0x5573646a55342d9a5522c8ff54fe528d5474ca45535d295c53294f91529075bb528db542527ad226525cf66c520c08635205081751f0f4ce518a4b6f517ebbae5118272950d9195d50a98f034ee311d64ead03ed4e8955164d311ae64ca926d94c8a2a074c232fda4b37815a4ae449a94ab247674a7578f24a44c5164a18beec49dc962a4963179448c6d0dc4885053e47799b644748894b46f109db46e64c0d462dad0845cf646745aa5c1f44fea216447f4d91440f0dd744075a2d4383c8f143405632430c209b42ee3b0a42cbdae842c5656c4254df2f4217e67841e8862d41bff93440721b2240531edb4049fccc4043a6734038267b3fc2a50a3f938eb7
  | 6, 4 => 0x66f1e38f66eb208266d668c565dd6b8b65989a55658b777d652a7a3564c94be763bfbf1a63732e3a6367835c630936996304db3a62f168b6625ebdb06218a0c4618a9a4f6185cdfa6172dd99615a40d3608f9fc2601e9eb95ff890cb5f60ce9a5f5b92f75ec3219c5ebf18e25e79beff5e3dcffe5e1bb6e65e11495c5d9649745d8c0e705cf532945c864f945c85bd6f5c6b71615c5b0bf15c122ee35b8f80935b4128da5b1ba7c85b02a2655ad57e595acb8ec75ab8b6955a7bf58459ef7d2459827dab596bbabf59122a2e590eec5c58e8caba58deae445866709557c2fa5b57a2c54f570c18e056f6fe97565128cc562c1cf255c8e5f155bfeba55591bc3c
  | 6, 5 => 0x7bff361f7bdcd14e7bc3e94c7b4483c67ac24fb97ab004f77a821a307a812b5278b5490e7875ba6477edd3cc77d2428f775f83b77759a7ea76fb01ef76be881f768000117667e5ba765b8b667617f215753e0be074dad8c7749bbf7973f7219773e1ccc973924e0972f509af7272d5a27187782071685911715e39b371454eeb712b6512712661837113ffff70b0e33570ab9089709eb8eb709a62546fe680746fae515f6f82c8786e8cef146e359a3b6e106ead6e0eaca36e082c686db48c116d08ed116c0f35376bfe2d116bda12756ae4f8f06a7a56096a37163d69eb3f25699340ba69644b9f6951501e67f04cc867dc5bc367cd5f6d67227c9766faaa7c
  | 6, 6 => 0x8b16bdb38af0aadf8a2ac3b789d7c39e89a35425893ac78f88dbca7d88a3f1b38882c7e588702e4d8804b72687d507378758dc41873634a686ca25f18641b23585d21f6485cc2404859dc1e48531ce95852165b384fcd2a584fc2e8684e30f8b849b45f98454fbe983b5882a83a289fe838a22db835ef57e8306ec9582dddbb4829c9a338274e7498208c27f81bec0c781afd033816f8065814392ea808c37f28035a4f17feb4ddc7f82d8cc7f706d4c7f5128c67eff0da67eda5bdb7e662b617e00c56f7de3f7547d8a27d07d776e4a7d6616b57d5ea5587d47d9d27d19f6bb7cd1ead37ca5f6f87c9395747c874b937c6132b27c60c4837c44005a7c3e9526
  | 6, 7 => 0xa0264d499fbeb7859fbb3f939f69cb0c9f3baa209ed58c039eaa17609e75a55d9e1f480d9ddb184b9d389c6d9c92e1509bf6032f9b77ce079b2e73c99b0d53b89a9ab2659a98df539a14a47e99ffa9b998e6e5cb9889afbc9808a9ac97f65519978762db97492b50962a229395cc21bf95475e1b951efd2194e2360e9489bb4393d2299093138b2693057b1792fbd8c392cdb40d91e6693b91cff13e91ae356f91a4b380919322c991717fb4913668c390edbbda90ce4938907352a08fb1f6188fa927ff8f66b84c8edc33068ec476888eb68bc18eaa55178e7c1c1f8e1c99008ddbd1aa8da7d56c8d77ed7f8ca1daac8c18a0a78b717f818b47ee7c8b3ad061
  | 6, 8 => 0xb5ca5e5bb5afe635b57e861bb57b0f21b53834cab5189f96b4a266efb47407d2b444f57fb4180be9b3b9bd6ab3a2aa2cb32cdf0eb2831eabb22d26f8b1131eebb042aab2afe0edcbaf7b8d8aaf154f5aacc88478ac418bffac0b92b5abd29cc2ab9a635eab7a46b8ab6184ebab4df472aad6b3b0aa3f93dbaa26e070a9a4fa4ea90c9c92a909e434a7ad4999a6b6b62aa66a7fcfa63b4a8ca629b569a60af457a5be8562a5b9a906a5aa61c6a59dadc3a4f6a5b8a4c85283a4a9b847a4505480a3f0e0bea3a3f96ba355024ba350c07ca33cec45a32972eaa2ada099a23410fda20d99dda1bbf335a15213cba0dd032da09e6ea3a08043f3a07df351a02fd405
  | 6, 9 => 0xcbeff63ecb72a5c0cb182594cab4a39aca466ccac9f2b9c8c9ccf8d6c9a9e980c99b6ea0c93f57c0c912467dc8eb6da2c7d4fae3c6ec5a89c6d1891ec6c7e96fc6989c6fc5fbf0b1c5ad1b94c4d6a88ac4788eedc426aa34c424c5f7c3dfe82dc3d1650ac34164a8c2296c92c225b985c2119401c1f61105c1bc8440c14ec3cfc0c2cc66bff54f5abfbf04a6bf98901fbed258b2be9e00c0be7fb024be1e59a4bd9f61f5bd51f6c1bc595d49bc40741cbc370b7ebc1e5e92bb222f10b9b76950b9a973a2b9076d3bb8fcb6f7b8eb2d15b8d0d84fb8c57fe4b8a6daaab88ae0cdb81463e5b805d6edb710d7a3b6e11a60b6dd6733b6cbfb36b6a0724fb5e00f94
  | 6, 10 => 0xe08ce1b8e0424fe4e02edddfe0204fa1dfc17678df2c6d4ddea4fb7bde44c4bade323ca3de062c1dddee5ebedda32392dccaf2eadc1cf6dfdc0c7370db09e169da5c3b8fda2ce12ad9a5c89bd8b5a0d4d8b2a321d84be5f1d7514455d71ec3f2d697600fd5f528c4d5ba6652d543e388d50a9148d4e41f74d4d7c08bd490280ed48f82e1d3bf8483d37646c1d36fd31ad36daae4d363f50ad31d91e3d28e86fad28ccaeed20e54b6d1de4329d1931a06d14d33edd13fe255d13acdd6d10ab987d06a92d9cfea6cc5cfd5c733cfabe6f2cf93ef90cf8655d5cf1db82bcee63901cda54efacd3c19b5ccd633e4cc632c9dcc4a1b9bcc33ee18cc256770cc1160c4
  | 6, 11 => 0xf07dad76f02445abf003cb2ceffff2baeff3b6eeef8c1e07eebaa48ceeadad7fee991d66ee365af2ee265e8eee22d242ed3812bbecc80b9dec9176a9ec35a2ebec09381febb5c877eb485ed5eb1969baeb141e9aeac18e26eaac02c2eaa54bbfea97d5c7ea7378b4e91a5df2e9137b26e89c2bb8e7d4cb94e7a5f0a6e722fa3de70c31f7e6b01026e66166f5e66165ece63b2eade5f9bba0e5df32e8e5d8c8a3e5b68cc5e5694dffe5640771e53151afe4d987cfe426437ae40ef595e408519fe3e33420e377c854e310ad5ee2ef25bee2a8c5d4e2a5f2c4e27c66e6e21f2ad3e2173cb2e1ff3bd2e1e1d2c2e1bd73e8e1ab0b53e19508a5e0ecb93de0bec56c
  | 6, 12 => 0xffdc3e6eff3f04c9fecccd4efe15e29efd85bb9dfd4848a0fca7b63bfc6dc048fc60e0c8fc25822efba9ea62facadc56faa24f5dfaa1ea08fa38eeecf9b1cb55f9402016f9357504f8e4d822f8c2b62cf8410bdcf81e1e68f76f98abf73a6804f71dd672f71943b5f70e577ef62354cff61c6e7bf5da806bf5c1e1c3f59a9424f58cc875f5791298f56bf9d7f53bddfef451eabff3cbb6f4f368d454f357ab22f2b434e9f29e9c07f279ddbbf25f6f0ef22852edf20b5e9df1e6744cf1dd54c0f1892a90f1413d9ef12bbef8f114c2fef0f2b7d6f089da7df0804abb
  | 7, 0 => 0x6a5a764069dfb940665fa5d0662bcf8065c0091065a5ec906541da20646420005f51d7205cf9954055448a8053573fe04f9e0db04b4e6bf045b3910045930650450dd2d0443f4ad043d4e12041ee061040e5ca103dfbbbe03cba66803bcb681031dfa0402e72ec402e0ba9002dd382602d5ecba02d5249702bad85202b4293c02abe10d028d7eca0283f73b02814b5c026c19b9025736bc0253a5440252f40502248983022465be020bae4a01ed797901e080c80185cb270165cd22013245ac01179dfa0117549800f8c1d300efbb9500d9c0a700ce29cc00cb500b00c4bf4d00b1157500a41fd500a225d600946da80090351b006c31b700405889001ace55
  | 7, 1 => 0xc0684270bf1d0510be9696d0bd12fdb0bc0d08a0bbe5b1a0bae6e060baa8f740ba6f52d0b9d0d810b86c3bd0b7d0c700b4c88ab0b39014a0b21ff070b1e17670aee5e8c0ac05e020aab51a80aa4890c0a8551790a85270a0a655f2d0a51cb300a31937f0a057bbf09fa2dc309e789c009e502f209de831f09c2579e09ab27d409a1db52098c9b0c098a228109669d5009560288093d3a0d0912149808f7354708ebeb6908dc0d0a08b4001008950e43088f795f0885d2af084ac7d9084555190829006f07e1879e07df95230795015b077bc3f60766d1f2074e43ea074b5d110746046b07123cf9070f36df07026b9106fc50bf06dff5d806d1bb8e06b1cff9
  | 7, 2 => 0x118db2fb118c46061185bfaa1172c26e1168471511643508115876a61153d7dd11210e2b110cac6110f4dbf910ba8066108324591069b3331050b23c1039df41100581e10fe0a3c90f911d4e0f8420790f74b3680f6223ca0f57214b0f122bb70ef2969a0eca37970eaf9bbb0ea8c7150e7c4e5a0e55ba930e4fb8b50e1cc6960e03822b0e00e0d10debaf2e0dd917640dd44cc40dc70d370db54d5d0daf32000da7baf50d9fd3b80d8be33f0d72fed60d6481e50d5e51360d5744290d41eecb0d3231bc0d1c33200cd303cd0cceeee50ccc914b0c9b34fe0c9735b20c7e686a0c695fd50c5b3b640c325c530c2924e70c17d9380c14031d0c1139b30c082de3
  | 7, 3 => 0x184e3ab7184c8f1d17fece1817ee2a0f17e82fdf17e1abd117b892cb17b1f1c8179c48df17901b1b1789c94317810755177cea50177787b9173f755d1737508817288b3217004fd616f5cfee16b38b1a16b1fab3164e80b41621da3815ea543015cdaa6e1594ee9e156a3fbe154374e0153f1a57152170c71506159014f4850c14bbaaaf149b2fa714414c1c141721d1140f0ed413f56fbb13cbdd4713c49a721397818e138826351384ebaf137923ba1372cc3f1363f21713474cf313280508131eb4631315fa0812f8306b12bb919d12b0177b126c5e8d1238e16c121f1f30121545c611fc568611f676f211f5a4a611f0daeb11b739e311b36f4a11a227a2
  | 7, 4 => 0x1dab99971da945201d9adc831d81c81a1d7fd9871d7c1e091d73e0bc1d2a34b11d09052d1ce83cb21cbc8feb1c63a4d71c5b7cf31c5313d81c0fb0121c0f44421bfd11ec1bf3ae2b1bd94f571b98f26c1b8030d91b774a1f1b6806801b62f1211b4f4f561b3743ce1b184ba21afa74f51acca5451a9e91eb1a99b3b01a8dbaae1a87a70a1a4d88561a3b25501a3907311a2879021a11fe321a0f3cc719e1f92019d6158a19c7782819bc685719b9ac9d199eaec51997a34d19971dfa197f0cec197e446c1966c69419634af1193e88851920441d190c8b9e18f654ba18f1983d18c3fe3f18c24ac518b7082118a897be189b623518941aad1869479e1869384d
  | 7, 5 => 0x238d25a6238ba379238ab04e235b20ed23409a6223177abc2307bf3222f36f3522ed3a1422ed2a9d22eb5c6022bb0a6622b6b128229fe3b822924de222912db8226d7d8d22522214224f1211224913ec221a52f8220eac6a220b342c2204d20a21e3414b21d5daf421cb3b3c21bcc22f21ae08b721a11ebf218b6748217bec5d2165b714214bfa73213a9a222108538020ead85220dd868720c055a720ad4b1420ad4092208de7932057202420462c19203ff51a1ffe17481ff3dd4f1fe73d601fcf702f1fc70ef11fb992581fafd28b1f98ce0e1f899b8d1f791b291f3252a31f31ef861f2e66891f04d30f1ea944f21ea79a7d1e8f61481e8bdee31e2c2363
  | 7, 6 => 0x29b9f40c29a4c269298de6b2297bf9bf294a87db29306c52291f8d8528cb9cb528c009ae289b2dc02887cee3287b48c82867bbc12851f6ac283c2560282ff253282b700328121b11280cbb7e27d9411427ccac1427c1ca57277c3a41276e25af2760feae275daa27274e78bd272d90a5272bbf1d2721cb32271e46cd271ad90026fa33b226f6ea3726df965326993c54269416fd264ec3bf263ba265263175e0261c8af8260068fa25ffcd2625b89ca6257206d9255f65a72533f6972521cb51251e9084251bebd52503e6d224e0833a24d6b7ba24d195e52459c9cf244d6ef4244bb34d2436a22423f6aada23ef806b23b8a04d23b7c79023a672ec238ff61d
  | 7, 7 => 0x2e92d4392e8533da2e80c4612e7e54a32e7a0d882e6cc0122e504c4e2e4bc83a2e27fb172df625572de9fe032db468492dac58022d8519242d6b35722d6737792d6550922d5f0a762d5bb33d2d2b6d742cea59402ce46fc22ccdb1ea2cbe2aa62ca6a8922c9f40e52c8b57de2c89e8252c859eb52c5a37a32c50f7382c4e73d52c354b052c26b82d2c071b9c2c04fb872bdf66082bd3af932bb842dc2baa81232b8a005e2b87033b2b77e00d2b34244c2b30df8f2b24a47e2ae19a892ae0a1192ac773b92a9d36902a8efd1a2a7df1cd2a4aaf3a2a3f33442a27a5142a2282252a1f0c5b2a07838229fc7cac29e9720629e4b49c29deba5f29dde4ea29d61b0b
  | 7, 8 => 0x347272a934677af7345ab6b3343f631e342e4ebe34285189338adee333847d6033766556336a91f43363817b335176c43349e3453332b067332c539b331d4eb83314561032fffb6932fb98d232f16c0332ee024532e1bc853291bf37328547af32830d13324333fc32223f9631ff734f31f4f8b531f3f21e31f1f1c131ea705731d487173192220f31819a13316f388f314651d031409084310b7a473104051630fba6b330a7e568309a4a24309906273093e959308b9f773080456e306b17d130570fee3041d9e03001bbfd2ff7b87a2ff301122fe3fc252fe1a08d2f8741aa2f750b112f35ef4e2f154d282f0cbb1b2ed099662ed020992eb786172ea80e0c
  | 7, 9 => 0x3a85f4823a6211a63a51f76a3a351e7a3a102d6f3a05ba6d39d1ee6039b2781b39a7684f3976f12739726dca3945fbd8393ba65b3939e7cc3939d9e73939be7b38e503bd38af95bc38a7d11138a753a0389acd5a387d5445384d475f3844973d38255afc381ed65a380adbbb3800f4be37fb465c37b97ecf377f3dd737717fae376767763740730d372e9e203729dac736fa3f0236f3b5e336ed612f36c3b1d93685c0b4367dd047366c7df93663086936482f753634bb64362ff38e35fd5d1135d353a335d2698335b4163c35996528358ebba135598b99354c2e663548946635376a9b34d0471e34c74b6634bee40b34a63f7534a0c9e4349a82e43484fe04
  | 7, 10 => 0x3fbbdd2b3fb464903fb3f2ac3f861ded3f73a11d3f3a3ff23f31e5fa3f205c8a3f0fd2ab3ef16d103eda31d93ec7cbd73e96e5213e7c44a53e3caa643e3555fb3e3190923e29d6b13e26b45e3dfe63583dd8c6a23dd747233dd43aa23dc58a483db62f8d3da14df23d9719433d7d9c223d6c69f63d5885c43d4d6f4e3d4d67523d3e7ae03d08e3e43cf4c4a83cf2538a3cea84683cdf8b9a3cdaa87a3cb924943ca02a093c88dc553c5efc853c015fe63bf45d713bdd90943bd164e03bce5c4f3ba658743b9f909d3b9c92c13b927b5e3b8ea10e3b5f58783b5a4d753b573d723b3aabe03b230d9d3b0736703ae14be13ab634183aa7aacb3aa148663aa116f0
  | 7, 11 => 0x4567b7b8455b1a8d45497a6245423f1e453f00dd4515633a44fe3b4944f6d2e644f6175b44e4c03c44e2ab7344ba6c0f44b92ce04484312e448231be446e4737445601c54437a3c343f913dc43e1ced543b050ca43aa0fef43a4f07143922edc4368387f432d84b642fc608542e6806942d880c142cb788142ba19c742939bb4428207a1427d6dca42712677424b72b8424790db422efd4142060b3c41ff8b2a41ea082f41d70fd741cbe2ff41651e0e415e6699413bce024137778d4112dc84410243b040ebbff840e8965140bfa88940b75d6040a923ea409798c3408d48c04081ec12407d24dc4075dbcc40609e85403d747c3fd4a0693fcbd8653fbce55c
  | 7, 12 => 0x4aa64d304a9350554a82eae24a7578f24a73be304a6e048d4a6968de4a5e344e4a591ae44a5721204a5662254a4ef38c4a459a1e4a3943fd4a37f1dc4a18beec49e8f50c49be1eb849bd4d0b49b6671c49a5e856497feda74958d8e94946c26c49122ce248dadfdb48c74cea48b4e29c489d33e34875141b486f84c2483f57ee4836b4d448303fc74829fe4d48217f2c47e2ad1447df41844788efc2478772324761d00647530e97475281cd473acf724734e4c847288018471c73d1471be461471a631046f109db46bf85b8468d83c94676249e4656b54246514118464b421b463eb32c462c94804614c9d94602c4a045d70f9f45bb241c458a3b9d458455ee
  | 7, 13 => 0x50f4250250e16ba550c2a58750988a615090ab1b5082696e507bc54950649d0c5044ee1d5023599550232b2b5014df1e4ff44afa4fcb43744fb2b81a4f9f60904f9427f34f8ce9e84f6e29a84f6022a84f5fcdb84f145b194e8955164e6256ed4e5bb0454e5293eb4e04bd664e02c3b34dff654b4dccae254db6dd784db5ecb64dafd0474da0fdec4d540a664d3c07334d3bd9974d34f0af4d342abb4d00499b4ceea4194cb4ec5e4caf83244ca07d654c748c0b4c69e54a4c45d5dd4c429cfd4c36f2d54c0f58644c05e5144bec7e734bdcdfe24bb5c01c4bb00a364b61d8f54b2a0f1b4b0e4f5e4aee731c4aeabee84ad59c3c4ace5af54ac48e834ab24767
  | 7, 14 => 0x564df06a564cd9c55610943455f33a1155ea3bb955c62d1f55a4300755753779556d628c556150795541f1965532e5cf552fd42c552df22c550d6762550aa78c54c564cc54bd155454af35ab54a8f4bf54a398b7547833765471a31a5447fe16542b38fe541cc95854014b6b53b3476353a3494553a051c2539fb70c539dee265396ee69537b357c5376edde5375911853687d645341ecf05334e5fc531e5a6352edb78452e1ffe252c8c6de52ac70c7529923c8529562f85294374c528db542524a1c8e5244241e522b433f5227c60d522612fe521bf6f451f7e0ff51e9bc5151b6b99151af35be519fc1455193cd3b516ed5365152bc35511bf90050fe25d7
  | 7, 15 => 0x5b19aa105b113d475b106d935b027c2c5aeb2bc25adfb81d5ad962665acb8e025ac7c3ef5ac70a6c5ab9b1d85aa1f55a5a9e916f5a7ff8f95a7ed2885a6e9e215a6979915a2e80475a2df8155a209ca25a09784259fdd49e59fdbef559e6eba859cc7d8459bc7cd559950c41595aeaaa594eb5f8592c1d5f59281fb4592361a159202082590292e258ef825f58b17bcf58a5211e58a21563588f6a6458716460586dc39d5860d439585e63af5858655f5856fee35856a10c583291825820a4d6581fe15658064c0357b2bc0a579fa98e5799db11577af23057744a925757fb865757891856ffe3f856fecba256f5142f56d0854456909b9a568f65af5650c0c7
  | 7, 16 => 0x60658b226057fb06604f1a4a6044be6e602f275f60155a0960098afc5fe5b3495fcf36045fc7d0f35fc392f65f9e22345f9c5ee75f941f8d5f756e6e5f6f76855f4f83bb5f3ea5ae5efc7ea05ee8150d5eca51bb5ec6f8e15eb2743b5e9bff2f5e82a44c5e7c3e1d5e712e4e5e33d5905de0a86b5dde1cc05db3f3685d8c0e705d775d2a5d4253b25d3f84265d364f065d301c7e5d0f280c5d0b8c435ca103d65c9d2ee85c78d19a5c6667795c611eb75c60bdd65c59d6065c4d3a2d5c4490c35c3940a45c2f84695bfde45e5bf0bba25beab7235be5380a5be205375bc633535bb7da1e5ba815635b9f5b605b81a0f85b7e9ad65b66fd815b52fb1e5b1d37ea
  | 7, 17 => 0x6637286665f997b665dc17ac65d976a0659859906588dffb65747504656bcbf6655c985065278cf36525ff03652443fa65242f4d651d6829651d05e964fbbd9164f549d664cf69f264c5929564bfd7aa647cb9876469f7f4645dfdf3645c9ce164502de76443357b6439d754643795e66414bb5563e121ac63d104486386dfc763824a2c636e3136636deb846364b4b66309369962cc867b62c787a962abf66862969530628eb2db627d162d626cf92d626ad7e66253df936240a1286235f579622efa9a6229cb1761c75d4c61a2c38c6190b62a61611ebe6153c994614e90c3610f31ef60fc7bf360d99f9b60a38f91609b2adf608f9fc2607f25f060782624
  | 7, 18 => 0x6cc9984a6cb474c66c882f616c82449b6c7066416c6e429e6c5c1e9c6c5377976c51eaa56c3995ac6c38737f6c12a7fd6bcc73d46bc7fa976bbcbd7b6bba5d306b9ba2696b80ecab6b7b2ef16b5c601d6b2ef8c96b2763716b213c356b13e66e6add85e16aa1f2d76a9d439369fd14e269f70c0f69e0932769cce49069c1b81c6987dcfe69744c0b697308a86959f25f69544bb768ccdbde6895608568906bd467f0061067e0104067df3f5967d22a4c67c3e56d67b59fbf679a48a1679908556796398b678e8535678e7ff7678099df67726069676e1aff675a051e67358ad967184ca767151b2b66ee73d066c9887c66b6030866b0a071669ade2066465125
  | 7, 19 => 0x73b115d773adfbcd73868b3973846ad473811ae5737982c273789424736faf3b736512d87350610b7328086d73257ecf73193a7172cfdb7872cbac767297e21c726cd9957260039f724aa2e071f4b7f371c0b56671bb081a719b9ba4719797747194813271947caa7154f3b271536bb07142e9e6713f2db0711e73cf7105529270c2b15b70b91f1770496261702b0ab97020825b702070f66fae515f6f739b896f6670626f5099bd6f1f82ce6efde6bd6ef6cc8e6eedc6ab6ed34f626ece9c6c6e7432cc6e42b25f6e0e48506dd1fc7e6db0131d6daeeb5b6d9200016d62b2fa6d5c40f86d5aafc86d5782426d52ecea6d2730ba6d253b926ceeeb8d6cee42d3
  | 7, 20 => 0x7ae75c337ac227fc7aa039ff7a8fc3f67a8886487a6bd4a37a334c687a2473d179faf4b979f122c379f08dd179d634dd79b24ba5796eafdc7963b203793d48747929e2eb7918dfa57914cc1178fb506d78f9e04078eed5bc78dbb97978d8909078d3a26a78a2755d789823aa7893bd4b789069c578890ba9787c16e47873da067863fba77811327f778d617877821525774977f676edc17876ec276576e095df76d98ea3769c2df57697716c7640edbf763ee236763416e576295f2776040d02760166ee75dc2c3375c5b7e3759e6f81759486ed757c15b87570b5147549c9d8751961a77500338474f6ca9674f1c72474b5b8407466099473edad5573c39d39
  | 7, 21 => 0x7ff3c8af7fe983307fd6cadf7fcaf5987fca52fe7fb3d6997fab767c7fa99b9f7f7af2987f5cb0a87f57232f7f55d0537f4aa3967f4457d27eefbb447ededdec7eb5774a7eb0e9747eabedd07e99c12e7e91b32b7e6926327e4fa33c7e49e99f7e2afdd57e2392b67e15b55b7e0dd5017e0903ce7dfd07c27dc8f47b7dc5a2a37d7980cb7d4e3ecd7d2bd44e7d1b52f07ce3ae547cca044c7cbec3257cb256a97c8bee4e7c84e8077c6c84797c6785607c6116f37c5c54df7c23bad17c2029847c1837827bee520a7bdee2e67bafe2927ba20e8c7ba1a4927b9d69ad7b8142a77b8112ca7b7d03097b7ad1117b725d927b6851df7b4336137b2975f47b100bf3
  | 7, 22 => 0x866d90b08664ebe786540f02860c449285ffa2b885c832f485b0e42d85b0b0d7859b5c3e859b0a038587d9e085780f65856caf4f85544cfb854f3a698548a51485256cb78515363584dee9d584cb029c84996b9e8454fbe984429ce58441d08b840ba3a483f1de8983d6039583d30fb5837f1fb1837139aa836e47d08328c2f382ebe61c82bc480482b8fc5c82b07106829b3f638299cd7f8280f21582633a50826247e0823a1ca08237060e823378c78228e0da8217bcd08208c27f81ec6b0381e8d9de81d0caf481b4f33f81a9f4b480c3935280bf391a809785c580949afe807c3229805b63238056386b803db63a802f105f8025060b801132df7ffa7a69
  | 7, 23 => 0x8ba6b0fc8b90c8548b7bbfbe8b66b5888b3d5cd58b1141188b0ddf498af0aadf8aeff51d8ae75af38ab489f48a8847bb8a4ecccc8a4b54908a3bf7188a319f478a093cff8a042a4089ed0fb089d100fc89ccc4f089c6273089bbb13c8987a09589875e868982ea8f89812b6a8978c88b896a4d96895da1b28957ef5a89575b2089538c118943616d893ddc55892fc5558918490c88f0d9e788e0429088ceeab788aac8fb88a28900889ae865889184d18867d5818854030f882972d2881f071087c3573f87b5429a87b170c3878dcbf1878129aa877cfac68775983687641fc0874550ec87441c058740816887338d5d86f9e7c986e1ebb386d345e786b2724e
  | 7, 24 => 0x91090b3d9105143c9102ab8590e3dcb190bbd7459092b3a0907309a79040c77e90339a7e90303d07902cfc4c902131c5901fce55900429068ff8c4bd8ff841128ff450278feec8c28fd5d3498fc374748fbe14da8fbb92a68fad9f5f8f9c2e938f806c208f74cba78f608c758f46e4898f39a2b98f2328ee8f07063b8ecb14188ea0edc58e82fd0e8e7643018e5d24088e494e948e45e6d48e43c5278e2c474f8e1f01a08e1cef7c8e1bb8208e028cb38ddb50cd8d50cd4f8d4163d48d1ad4d68cfaab1f8cc22aa28ca663368ca1daac8c91e9898c85317c8c7ddcff8c630fda8c6253df8c6181fd8c1f48968bee0bed8bde98928bb896518babbb778ba80644
  | 7, 25 => 0x96f7b72796e9205996e8824696dde1ff96da8aaa96a0d5159695e8a89691be4b9690bbf79690687096738972965a48949643fb8f9619302196088c6c95e2937f95d8ad3895c7b1a9958416ed957d76f49572c14d954416e29512cfce95061a77950489d794caaeb994b637b794b3b8b294949d40946c2759945a63ed9448cecb943b95199425c85f9424cb6093e0426b93dfc97393c831c293bb4a7693893a0a936b05f493637fb49335de20932a879192e42b1c92d82bf692c450389252db5c92455a429240b817922a4c8b9228ca2d9225b6b69217048f92168f8a91fc0dbb91d2dd9791cbf2bd91c7b7a691b4818491968c2e91439cc49120fdae911df743
  | 7, 26 => 0x9ba846259b7d86409b5ebd0f9b5997b89b437fdc9b27209e9b11eefb9afe275d9afb36fd9ae6baa79acfd83e9ac54de19a78d5209a682cdb9a50dbb49a3787949a2e88599a24e66299fcc70299bb4e9599b78c5099b6cd9f9997dc6a99971e039994e5f39978ebf7996f37e1993a42ea9902a5ca98fe7ecb98fde86998f4eaea98a48de09898d07b98961743988b2fa99863d011984db4589840ab6f982ceb41982b3a1698274bf398086a2f98034cd49802e64297fc6cb797fbfdf497f28ed997cfa42f97cb7a5497cb1e45979a17989798dcc0979877399796b9309793c34c9786fdd3975e58639741036c9736c734971ade2f9717a2cf971492cc96f9c88e
  | 7, 27 => 0xa0e3abf1a0e2f2f3a0ba0d73a0a0cf39a08c63d1a08846cfa078ffeba0614a21a04bfc46a0425836a0415333a0410b78a02cfc659feed5859fe67e2e9f87a5dd9f814a4e9f774fc09f6392ea9f5f5ee89f4d7df09f2269149f068c749eea33e79ee48d169edfb8459ed58c039ed5739f9eb575c59e9961d59e98e2ee9e982bea9e9514a29e8094ff9e75a55d9e63c0919e1b2b1d9e01fc259dfad6f39df9cae89d9c9eac9d911d709d5879a09d51689a9d2a1c7c9d178d7c9cebb5959cd6c0c89ccfa9ac9cc9c6289cc7cbb79cc332399cac84219c92e1509c8ec9749c874b129c3e69ec9c3c9f569c24a15e9bde15109bd6aae89bbe73419babe06c9ba882a6
  | 7, 28 => 0xa5e994baa5d91130a5d01e12a5cadef5a5c4a36da5b9f1cba5a68cf4a5946c5ca55a8e35a5596a14a5406b4fa537bdbea51dd86ca4d83195a4d67f95a4cf5a09a4bdf210a4aa289ca4a79210a4931fa6a4809d38a47edaa3a45e5e51a444af26a429b105a4260b87a40f88a4a4077c7aa3ed6193a3d68f06a3cd363fa3bc4b50a3a7f6f7a3961a21a35d9ef7a35b8aa4a35854f4a32377b0a31b8e35a3188932a315cd09a2e5d6d2a2d57237a2bce295a2ba9f04a2b76995a2a94d78a2a868a0a29c44ada26f773ea247b094a23b7522a1efae8da1d6e96aa1d4f1bca1d0d9bfa1afd9fba1a2a3e3a181d8fda17be0bba15515cda135736ba10ad281a0f8489a
  | 7, 29 => 0xaa788568aa7442c6aa6935c1aa50993eaa3c7373aa34642caa3241b9aa315f39aa1a357baa14397aa9f4de27a9f0609da9f04727a9e519e7a9a2c84ea995c7d9a96def42a923826ba9076dbca903e65aa8ec3f60a8e62155a8ddfeaaa8d35597a8bc5aaca8ae6001a8618d55a856acc2a8505f9ea84a72cca837ed9aa82a43efa7dbe306a7d34bc2a7d0f710a7c1924ca7afa024a7a73d40a79003a8a78c2139a766ded6a7610cbca7527a4ea7411f92a721b0a8a71d5a49a70e3e24a708b4b7a70544dba7045a05a6dff239a6dfec6aa6da6f5ea6c281f5a6ba08bea6b1c964a6ab782ea6ab4e93a69bfac8a66fd81aa64b0fe6a636c8d4a6359b34a6336a6c
  | 7, 30 => 0xb0429751b035523cb02df9aeb0272785aff810b7afe88e58afe6703dafd75c08afc888ddafbfe02dafb134b8af9a308aaf8711efaf587d90aedb2019aec09a7faebde774aea83e2eae929545ae861c38ae737f24ae5b68c1ae556299ae2d1b49ae1a471fae18b08daddfb48eadb0e000adac4067ada6fa3bad9c8266ad981518ad81ab2ead751677ad54d23dad4c8562ad47e5e9ad2e737dacfcd794acce668facc4c8a2acb075e2aca4ff82ac8679b8ac80e19eac718d39ac4c4d5cac42d2c5ac15803dac11010aabcdda4aabb03100ab9d3071ab8fa602ab7a745fab79b9f2ab3a8c8cab38ee70ab2e5c94ab21bca5aae8e0e1aae1afd5aa98a20eaa86e1d1
  | 7, 31 => 0xb6511daab636d5d8b630e7cfb6135168b5ff72c3b5f0e7a4b5e96c33b5dc080ab5a9fbe2b59f6a6eb58f8410b57b0f21b56b7935b5651b66b562652db54336f1b540b6f9b5231c49b508f8ebb46ebc3db463be1eb4536302b3df7c99b3da1b4cb3ca98f1b3c9f28db3b2543ab38dfac2b3768a53b365ef48b32537e8b31cb9ccb30f4034b2fb0f8db2f024d0b2e8d5f8b2e580d1b2dedc73b2b035f8b2a188c4b2553031b2425dd6b2266ecab21e067fb20c7cceb1f72d7bb1eed1ecb1e8fe91b1db0833b1c72e4bb1ab36b5b1a50c55b173a894b1665f02b1418643b121d001b10611ebb105ed7cb1038972b1007491b0f96e68b0dbd112b0b876d1b06ec013
  | 7, 32 => 0xbc6daa7bbc570e35bc45a1b8bc442b1abc39716dbc370b7ebc32fae8bc23831bbc191cc2bc11e0febbee7829bbc03c10bbaef544bb96df71bb92ffdfbb7c5925bb787576bb1e7b6abaf833a1bae0e05dba963dfbba878c7cba788521ba4fcc6dba269edbba194a24ba01140ab9ef58b8b9eaaab4b9709f9db96cdbb1b933d3ddb9307575b92b8342b903b4d6b8fa71a1b8f1fb70b8cc834db8a560e0b89989bbb891945eb8913e5fb889fdb8b87e425eb8695e6cb856f460b82db93ab81385d2b80cd943b7fffb06b7fc08aeb7e8f329b7d68c06b7cad13bb7af2377b7a5259ab7673021b7194f4bb7190d93b7078f21b6e8cd53b6bf1dadb6a98743b678b77a
  | 7, 33 => 0xc1a0e0e3c19443b8c18e2560c180f680c17b6849c12d72bbc124079dc10976dcc0e6830ac0d84994c0d61b42c0c40d51c0b20827c0a93660c0a42101c08cf551c039d04ac02e61c6c018e0d8c013fa16bff96350bff2045dbfefa96fbfe0057bbfaeaed7bfa53c1fbf666772bf230812beffde7dbef66606beeabb5cbec82fdabebd0f86bea4f430be9e00c0be9cf1babe917527be8e6a7dbe830d09be7edff3be6b6911be681f3bbe1e59a4be1b2ffdbdf5ef6abdf52dcbbde0fb67bdbad392bd55d7aebd440303bd40faf0bd39449fbd25ab31bd09f73cbd027d30bd00bea1bcf9c2abbcdaa8efbcc59efebcb8b799bcb359f3bc89feeabc8076ecbc719643
  | 7, 34 => 0xc7d6890cc7d25d98c7be79dec7b3383fc7ad12f3c76bc746c72f3661c72edcb6c72d905cc720e6cbc6c263f9c6c206e3c6c1fcf5c6c1715cc6b3303ac6b29aeac6a5b4fbc6924f56c6773314c64e38cec62e748cc61896e8c61539abc5fbf0b1c5f81a96c5caea91c5c1b846c59322f3c573872cc567e2f5c56088afc5451627c52bf4e3c51d9ee8c51c52f1c518db47c4d2574fc4adb45ec4a247bfc48bb4b0c47838d5c474592cc46968f2c4624078c45dbd4fc446ad1ec4441e8ac3e7cb06c3dbaaf1c3db4fa5c3c5058ac373f89dc34761d7c33365dcc2fc9e6dc2f73149c2e4fa1dc256c011c255c9c4c23fa358c23e4c57c2374834c2202a69c1dab5f3
  | 7, 35 => 0xcc71f6d2cc5e7429cc507606cc40a2bdcc1fbd53cbfb8543cbd47caecbc422b2cbaab100cb926da4cb70ce8fcb705d7fcb4eee5ecb10e7f7cafd809fcad0b8f9cac74a1fca8bf1a7ca88cfa9ca7ea801ca6f3cb9ca6f0effca6be033ca59675bca38ace0ca36f72eca2ed9aaca24c723c9e8f972c9e3fc9ac9be702fc9ba4db0c99cd68fc9963a95c9925c92c98ae587c9657a82c9463b43c944ab7ac943c7e4c93b38c4c92cff4ec90ff267c8ef3d1bc8e7d80ac8e5c863c8cc598dc8c6cc26c8b7575ec8b21977c8ab97f9c8757159c86cee37c86ad1b1c864d72ec84b4898c83978e0c8352351c8231b70c809945fc7fb03cac7ecb37bc7eb5875c7e4c7b7
  | 7, 36 => 0xd22167e9d21ab676d1fc1d95d1ef991dd1d2080fd1b1a9bcd18a1ad0d1763c27d1668491d15aa91dd14f60e3d14f491ed13aec74d0cbceb1d0cb303ed0b9ccfad0aa3c19d094ae8ad076ca1bd0611855d05e7958d042a7b4d0379381d019b764d008f837d0015eadcffdc9aacfbcb103cfb9db81cfa2c2a4cfa0204bcf8f4852cf6dc58ecf55d13bcf540947cf497608cf341d99cf2e8a4dcf043061cefa6ab5cef40102cef3967bcee290eecec80e00ce85bc01ce7f4720ce791e3cce575219ce3d2434ce2f3f49cdf1c3f8cdde12f4cdcd594acdb1ea23cdaaddabcd81d748cd579cfdccedc630ccb2a447cc9e3b9ccc9dd82ecc9b804ccc8be1b3cc833a01
  | 7, 37 => 0xd768c2edd75716a5d7470b5bd743b827d73ba557d73279e8d73058a1d7250e5dd7166e94d6ed1ca6d6c141add68b2140d683c65cd676fcdbd6648e60d6622fb0d64f8305d63cd693d62dd692d60ba394d5dc0c90d5db65ebd5d8fcd0d5d05dd2d5c79e67d5ad9b8bd59455a9d57901dfd5634330d5612559d560f8b9d53e0a71d53dd31cd5373decd531e277d52fda92d50a9148d508bacdd4f18d90d4ea0417d4dae212d490280ed46015a6d43c3b8ad43823e3d4348a57d406b017d3e049e2d3dd1137d3c9ec50d3bb3d68d3b65625d3b455d9d3af9360d3a2db53d3833cc9d35e29d3d33d3138d32c1cb8d2caaf44d2845428d2676a31d255e323d22419e6
  | 7, 38 => 0xdc6b04c9dc5fc95cdc5bba46dc519506dc3c6363dc2c01e4dc25b370dc0178bbdbfb0b94dbcf903ddbcb8d38dba4c7f9dba43849db7d7db0db689cc1db5cccc1db4acf54db437236db34783ddb28d332db1feb3ddb07b11cdace6acadaad9165da905ee0da80fdb6da64b752da4ea314da3a94f5da294105da17dba5da05e62fd9fecd6bd9e8f72dd9d8c495d9d5c2f1d9cdc0a5d9c67952d9c31aead99da9d1d98f96bbd97d6980d975f183d95d32a2d959898fd958914ed9343961d8f37adfd8dcb922d8cb8ae6d8967328d8883c0ed886edb8d876ad33d873e047d844b2b4d80cdc4ad7f75df7d7e56c5bd7e3fe0cd7b3785ad7a026acd79f52c8d76c4e01
  | 7, 39 => 0xe2977cfee28c34dde26be65ce25fc309e254b33ae23c6b7ee2354d11e1ee4aaae1ec3727e1e2f7b8e1ba151fe1b12dd1e191d363e17e72fae14b1379e1430925e141c1a0e125d89ee11ec074e105e2abe0ff1667e0ef112fe0d910e1e08cf081e06c2d80e049007ae0311f7fe030bf19e006b017e0009cf6dfd7371cdf8b2068df8210aedf5f058edf575d0fdf567410df421012df2e5a9edeeb9f71deddbf48deb16d23de8656ebde69b789de49910ede3de148de09f41fddea9e3eddceb691ddbf3ea0ddb04f4bdda33d53dd838ff4dd7bb30add3076e3dd1a19d6dd131c61dd03dc07dccf73d9dccf52a4dcce3deedcce02e4dcc3f0afdca48874dc7bc5e7
  | 7, 40 => 0xe6e87e80e6e5f581e6e37b06e6d00d6ee6ab3c5de69eb9bbe69d68b2e69b83e1e68ac00be68088d5e674f5c5e66dff9ee64ac108e640948ee62a6f4be6043f62e602a5fde60236ede5eb8390e5d961dce5d8c8a3e5aca22ae594b457e587ecfbe570c6cbe56f571be559e419e53b56dfe4ffbc24e4ff6cd9e4cba201e4b54a5ce4b4cb75e49c7d86e4918de4e45de0e6e44ae653e43b7e97e43b3094e42abc36e3d81501e3bcbcdce3afc4dfe3abe3a5e3a1bae8e38edb7de3813bb6e3743037e37224fce36b8892e36832a1e35f64d3e35dbccbe3587f8ee3533b69e352fb71e304881ee2fbe6bee2ef1cbce2d3b84ae2bdd885e2aec9d7e29d60d1e29814c1
  | 7, 41 => 0xec51f2e9ec388732ec00b598ebf20c9aebc895efeb783921eb559068eb4c0947eb2d3a73eb128e3feb0f88d5eb0ebcaaeb05ab56eaf60514ead6a2caeacc0840eac98dbdea8a0300ea7a46d8ea5c8ed3ea55f624ea4ee0faea4945afea11b4fce9fe6699e9f31e99e9ec327ae9c5e798e9c5b806e970a04ce96ced0ae9475033e91ef2e5e9137b26e8feffc1e8fd16b5e8e6811be8c15cd3e8a56bf7e89a8c78e8891df4e8728577e84298e5e83e16d0e8264280e82373b6e811a72ce805f7eae8059061e8014ff6e7f8a7d2e7e7ebb8e7e66d76e7b2ef8fe79b9895e7933912e77b207fe7752a62e7653356e745df2ae743de85e70d12dfe70a6ea2e6f99355
  | 7, 42 => 0xf16602b1f140d8d8f13e303af11c8516f11c57ebf10673ccf0ddc7d3f0c0495bf0b519a8f08308f7f0786fdaf06a70bcf065cf0df02d3f7ff024da45f023c18ff00c1648f009e937efe5197aefd58caeefd579e7efca7bc8efc0bf40efb6a2d1efaea7f3ef9c7106ef897ed9ef8429c6ef745699ef6cb9c1ef3e2a81ef2e75cfef2c4ba9eec4e717eea0a1f4ee960b10ee7e08d8ee732456ee6b6440ee53d621ee1cf646ee1b4b3fedfbb6caedc93d7cedb91fe0ed8e5ed8ed83200ded716ec6ed5813cbed4e817fed4c9bfded2e541eed207164ecf84eb2ecf6ac83ecc5eafbecc436cbecb7bec1ecb02e4eeca11568eca0fd3cec79ea45ec6d350cec67248c
  | 7, 43 => 0xf6596642f658d84bf6567301f649b3bbf64997d6f632c59df6259d21f6183583f5df8decf5d9ba41f5c1e1c3f5c179bcf5b273c8f598b56cf5792c5ef5435171f5379427f537094af52ff459f51ce90df516c4e6f509c0bbf5081cf4f5057f26f4ef4994f4d38af1f4bffb24f4b58167f4775148f470f737f4528567f4223163f40950dbf40563c6f3dcb59bf3cb98b0f3a18b39f395392ff387b482f381ed9ff379ffa3f3499f4df30f6a5af2ebbb61f2e50a90f2cf32d9f2c92e9bf2c9047af2c37980f2ae06dcf2a9e726f2a2f1a6f2709a19f2594b6bf244a56af2296efcf2143535f2053edcf1bcef0ef1ae370af1ab8e89f191ebe5f18f1919f16e535a
  | 7, 44 => 0xfb899544fb770cf4fb700c94fb6fb766fb400940fb34881dfb2ae354fb03e1f8fafa3ca1faeea425facae7cafab4984dfa80d879fa73bcc6fa593347fa488ef3fa2c6a3cfa276652fa14bb24fa0dcea7fa00c6cdf9f872ebf9c30914f9ae877af9a10c7ef998b002f9945c23f9892df6f96e9569f96331a9f9586b22f93bb056f9357504f916f814f90c7bc3f90987e2f8c55a14f886cc74f86e7d4ef831f83df80a7535f7e316d2f7d692d8f7d65d9cf7b99884f7ab6860f78e2c79f78c69eaf7897856f760c01ef752ef7bf739571ef7280d74f72385faf721c467f71c5d18f6f8f982f6df16f7f6dbd9a6f6d6e1f2f6cb9ebcf6b1ebbef6accfe8f67f0c59
  | 7, 45 => 0xfffd76fbffea91a6ff7a0aafff66e6b4ff3f047eff2b1764ff0413a2fec9aafbfea6c954fe86355efe84e19ffe8276e7fe620a05fe52ca51fe0e587ffddc695afdd6aca8fd8c2e70fd704670fd6e72d9fd5d6f50fd5bd256fd20cd60fd20b065fd0dde38fd046c4dfcf60716fcf0ed91fcdb0634fcda3283fcc0b715fcbd7447fca7b63bfc94a001fc76d98afc661f1afc4fe27efc4a8ea8fc48ceaafc43e1a5fc2512d1fc22ac5bfc140678fc099cc0fc0951a0
  | 8, 0 => 0xc3e92340c082de30bd7b74b0bd00dad0bb3c2ec0ba1486e0b64fd180b2a6ba20b172fa80b0869270a82176e0a6ce5cb0a3be3dd09ebdb2b092b8f9c091d9dc208f86c7308ef2cbd08d6a123089539ba08950e43087a92bd082ff14507710613075fa7be06d4a10706b5d233068f62ed066a8eaf0644431b05bdf18305bdb6510577d0a305495f9e050a336704bf360b04904645043f37c40413f7c603fcdae90339774902cb4b3502b6199202883e7f02545a12023b2f12020de1b80189e0420158bbbb0130edf9011295f0010c547600ebb82900de6d8100d58d0700cd92f600c1da4c00b084d1008213cc00731478006abfe40046e71f0040588900173af1
  | 8, 1 => 0x1a67b98d19f3583919f04e9219678fbd19617c19195342a318d5444418a750cd1884d9661822065417ded4c91792595d174287f917419b011722cc2d16358f3816091848158359ff15777e8b14f566e3149f3611149a30471462bca9145f7d2214556bda145468ef14332865140be64413e3525113b047101386f6e3137204e11350c6a7132c00b9131c22af1310d67013104e3e127c0d19125bef45125528501211f22111d1d88811d01b4311a2a76411137f021101c41e10cf79b510b499f80fbb5b380e92f28b0e4fb8b50e3bbc5e0e01e1400de931140daf32000da7baf50d9f6b7d0d3be56b0cffca580cfa1c960ce3a1940cc041780c859f6e0c7c5c2c
  | 8, 2 => 0x24ed1fbb24e237322440c928242c3cd824188f442410105423d7257f23cfd49523c969c6237910ba235b4fbf2342f58f23372a76231d761923118a2822fca62922eca22922e9eb6b22d0bd6922cc87d822ae0416228e34cd2239d3432209d19c21d7fc3b21cbe984216ebe182163d27c2147529c207c9eca20788fb4203da2e62017e1021f4f14e61eeb40381e35f3271e32c8bd1e09e31c1e083b981e0782221df4b1791d90ce5d1d7eef7d1d3529e61d2354dc1d0749381cf87dfd1cd98f451cd92ebb1cd1a3d41c8006ca1c7609331c59441b1c25709f1c1d05681bc10fb61bbb5a841b4d2e0f1b3864871b2f53181b28d11a1adf64641a83070a1a68275a
  | 8, 3 => 0x33f2621c338d7836334f475232e1bc85321f9e9d3211652731d5c51331a832a4319a6640317a79d331695f9d31608b22315e6d0d31068c8b30fae6fb30dc582130c4797b30270e302fe0b9ca2fc44b4a2f9ab8592f626d3d2ee6632b2eb09cc82e9f1a022e76dd162e61ab732e402b722d21dd342d17b1c32cfe8baa2ce940be2ce5cc8a2ca5f3622c91b97a2c89ff622c6534b12bb00e802b8df1b82b3a2f9d2afe8f892aedf6af2a9d5e432a7df1cd2a60d84a29d4001429a4c269298d9c3929860cfb295570fc292a725a290dad4228ed15c028e8776f284791a4280a416127baf4132773853726090c9525f302ce25b927b025998c78252a7312251bebd5
  | 8, 4 => 0x3ed789053e9dade73e75c25d3e3f48e83e3944cd3e3190923e1548593daf50223d70ba303d5885c43cd7defb3cab3b713c8c6c9d3c7b23013c6175da3c34df3a3c184fef3c1289173bfdefc83bfafc1e3bdf20f43bb6621b3b871b053b7d958c3b66303d3b38d1943b15cef03acec12c3ab3211d3a944df23a5455dd3a50f01e3a38b3513a2fa8e23a05752039f6b43839e982553960505639126c7e38e726bc38dcd092388dcca5386f5ad5383f06d13827ee0d37b3d72f37a253e13797dc023751041d372c3fc8367185c235c19ef135976d0c3549db893504ed1c34d0a83334ce7dfc34a00cf7347c53183477f59b345b5df9341c5afa33ff95e233fc92fb
  | 8, 5 => 0x4aad6eae49f9e12749e94c6949af714b496bcee649555fd048e733bc48bed9b248b8297248b258ef48b221a548a138c248939e9148938a1b485649aa4827d8a547e94ede4798003a4747e3be473acf72472e7e7747283cfd4726c7da46d85e88465818dd46332378462e98eb462b12df4618a1c045fbdd3f45f771e2452200974510a4ff44e8257944890725444c45294404551e4396e01d431eface43078f8a42e6806942a55cae42868dda4279d60441a420be4179ed88416b837c410fe8db410dc2ff41015d3940c863e54093c6ec4070ae34406280f6405819524026722e4026270e4003b0793fc26b603f6e3bb83f1d96c23f16798a3f15bd663ede9eb3
  | 8, 6 => 0x580dde4e57edc10f57e926fa577513cf5760eeba5757fb86570461155651ed8f563374075594c6a355753779555a86205539458554d6727354d0b2f8549420bb546ba13c543b020354314da953f6f41853e07d8653cb4be353adf2bc53a4418f538572bb5381864c5351cf4e533f63ac533331dd531e003a52df7c0652cf270752caad67529923c85200b96a51f39fd2519ed554517b26a4516d1ac9514654295122e7135111f17050faf031509dfff5502359954faa22814f82b7604f3e2dc94ef289aa4ee2bc574ebd91194e9b85bb4d8f19884d5ee8f14cd27fc54c58b0ad4c45d5dd4b90ba874b351fe64b185ace4b11b40a4b0b20564af599194ab0cd16
  | 8, 7 => 0x63b6c334638bafba6373ede56332ef67632331bf630997f96303779762d8b2b462a76eed626d93cf6264b51e620e5e0562024a2361c86f056190b62a617824c86105122060fb2eb96097cf70607c86716079009c5fe79b045fd269615fb9fdae5fa4d81e5f7d64a05f3bbf1d5edbf8195ebb67595e97f68d5dfabd505dd164a65d918e7d5ce442d45c547b085c51b5f85c3ff5205c31bbaa5bfde45e5b99bfbe5b945d275b010d7c5aff28a95ab747e55ab618ce5aa291025a583a115a53c1d35a4409815a376bf659da9ec359c56d2059c099e659b785a359a1cb1259868d98595b672e58c8d45758c343a458bb519858b6f0545894d29f5844edd0580f5fc2
  | 8, 8 => 0x6ef8ac436e0f76f86e0c18906e09454e6db70c7b6d93889c6d3f51516d257f696cef759b6cc1d2c26cbc71756cacef1a6c89e82c6c4845716c078e116bd1d05a6b98395b6b8e49d56b6efd486aeaedb26ae8ba686ad983a46ac4f2876ac452016abd5e5c6abd067b6a9e37a76a8f7eed6a8d91556a81586f69edbb7d6998abfb691c4c0168eca5f068c0b16068a3ec48686e022067daac3967c29c5a678dbf05677f1198670c5de267082afa66c6fe036656f2b56637286665a7f1b46568cfe165266fab652528ee6502caa064b99d7b648737326462b50a645cca88643d719b6425cba3641b0421641aecb66410b2bd640412ce63edbcfd63d9eb8963b8310f
  | 8, 9 => 0x7ae6790d7ad3bdb17aa6ecf27a467e0479c4b23d79a6637a797593ea79544009793ff9c279061ea478dbb97978bf78cd788a64f7784884eb783b872478166bf177cd118577b7dfe2779f56d97796625a778056e977623a57773e5d8b76c3ecaf7608015a75e033d1751961a774ec57d074ea299274a292397492c59d748a949b745eaf4e744c5cc7743f0c27740297307400d19373a41718739f111e736fb8407332229672903af6725e3fe3723fed657212fac571fa139a71925a9871892d89717bdfe47179741c715c1a07714f526b713dd40870f5dbfb70f3e5f970e0aa5870de5ed77099da54708e54b0705ab8816f94b57b6f2c5a3f6f1918b96f08fe47
  | 8, 10 => 0x86e8295986aff2b386afaf73865afeb9864bd7ce85544cfb85480ab084a2e5e6848ab93c84677c8a844c6c598427055183f8944c83e2842f83a7478f839a5b0b836e47d08339980b82abde0182913f7981f2489081dd16ed81a8ce8d819c95a78193b2e781893f64817e227c811e8cb680f77de880f3754e80d3927180cf09a480a606268077f7d080537a45801132df80056adc7fab767c7f99ef7f7f599c087f2258ab7ef6c8f67eeda17b7e584fb77e2ce4147e174a9b7dfe730f7dec1d2a7db4ad787dac4b4b7d7f986b7d56af557d51b0c97d5127667d458f287ce5377a7ccece6f7c05a95d7c03ef607b803d507b65c4107b55b4627b493b557af43a03
  | 8, 11 => 0x94f7792d94c3cbe19429c94c9425c85f93b96263938aff16932e2af59322a3da9309a8f892e66b1392dbf52d9299023c9275bb0c9257562592168f8a9201b645918d9c9d916943e19161bb3c915b0a6b913dc06e91341b44912708dd906cd1d18fc696028f84cd5a8f7eae638f63c2f08f46e4898ed411f98e8c43ab8e8444958e5b58088cc7c5708c91e9898c8dea528c7af5e38c1f5b428be55dee8bdcf9e08ba359878b4562e58b0ddf498a83d4e18a3401928a319f478a225a3f8a05908d8a02fe1089848d26893ac78f893a5f558912d88688e3b4d688d7417d88ad97d0889f072c8873cb3188553b9e884897f58829c9218810e076871d45c08706f82d
  | 8, 12 => 0xa0758f3ba05d76a8a0120929a002903a9fffde659ff6874a9fe10f919fb5a3069fa6f5999f9478ea9f7dda0a9f68a8679f3a0d589f19213d9eff3b5c9ee48d169e3c3a429e27089f9e1dad089d90fc569d73e40d9d43c23b9d40370f9d34bf6a9cfae44c9cd4a2cb9c8e39ce9c76cc119c4f5c8e9c2d8d1f9be095859bd9afbe9b99ca9f9b9120009b8041769b4e3c859b4242899b13d1849ae4f72e9ac54de19a2d69a299fc660d99b818a899aa0465995c7e07994f1a64994468d698d9eac298d8ebcf983eef029838f0c69810b0c7980277519793c34c975135ef96c870f996b10cba96100360960fd34d958baaa495341da39525ea32950f3b3b94fcd598
  | 8, 13 => 0xadfadfd9adf24027ade15bcfad712125accc3484acc67250acb235f3aca85e22ac3eaf1eac103e19ac08488cac06c499abe0c65eabab84c4abab5aa3aba741d7ab887303ab724194ab5c56b6ab3ba194aab81ef7aaa63c4eaa2d017ca97efeaaa92eeb01a9100cf8a90f95a8a8ec3f60a8667fefa856acc2a834aa9da7ed4b39a7a4a166a70358c4a6b9760fa6aacc1fa69e6a00a699eb9ba69993e6a670b501a603838ba5def07ca55cca38a4f191e9a4c9dc0ca46e416ba3a58a7da36c5929a330d7a2a315ebbba2fe22daa2f89961a2cc2624a268a012a25e27d1a25bdda7a219cce5a2197813a1f99f92a1eb070ea1943298a0bf54d2a0a4390aa07d9344
  | 8, 14 => 0xbd392e7ebd2c63efbce2d9c6bcd3fec3bc98ec52bc87d7f0bc873f25bc23e9e1bb7ddf0abb664d64bb477f8abb354a2ebb2a57afbacfcfa2bac7849dbac284faba0ef1d9b9e80642b90bd2f0b8f31f33b8e4649cb8c595c8b7b85af0b7965830b73595dfb735207ab71feed7b711c482b68033b8b6032389b5f3f617b5d464eeb5b50a7ab5b1ac12b54842c6b5303672b4e670dbb4cd6360b4839dc9b482eac9b476c6dbb42bd361b42017b7b3efe003b3ede505b340995cb326933db2f024d0b2c8d7a1b1eed1ecb1de8627b0f56c2bb06ec013b035bc26b02493b6b020f96faf74ec45af686133af2bedffaf1db489af1d0939aee2f3eeae6cc2dcae19ea50
  | 8, 15 => 0xc7dbda26c7cc73b7c79bf51fc78b1d3ec77d264bc7027fbac6c56eabc6b6a2edc6b17d96c6800fbec5c03c17c4abe8d1c48acafcc476d9c7c46b9e18c3f62800c3d7592cc3a2b42bc373f89dc3645ed2c31187b3c2dc83ecc2c75249c2bf3a08c29e5fdac2795133c26c78aac26484bcc21abf25c1f11431c1b73913c1965639c149ce2ac13753f0c0efa638c0e63171c0d480dec0a0eae3c089b454c03029d0c02b4a30c0285a94bff50283bfe9b94bbfe5cb00bfd55b2dbfc24c01bf90143abf48148cbf351ba0bf2edc2ebf100d5abeed4ca9bee42264bed9bcd6bea81983be833bb1be55b070be17ca27be0d633fbde8fa0cbdd4b347bd87fe90bd829587
  | 8, 16 => 0xd537e7d6d521e9aad477408fd4208965d405a20ed3e049e2d3c4eec4d3a829acd3833d98d3607d44d279f976d2609a95d2491cbdd2461d6ed24594e7d1e2c1d5d1b141b7d1ab700dd17670d6d1706509d127b6c5d103437ad0c31960d0b224b7d09d23cad019a6b1d00ae15bd004750ecfdf21a2cf511c5ecf043061ceecdc4fced11fdccea57d58ce6ba23ace62e738ce4d24e7ce2cc8fdce234b17cd9e00d8cc9ae539cc8d94e3cc69bd2ccc464840cc293c90cc0e228bcbecae11cbc6697ecb926da4cae6eb23caa1a423c9fd13e2c9ca4098c99bcf93c9657a82c95bff45c93977c0c8e7d80ac8988117c888a0d0c85ea5f9c85a2fcbc81f031ec80e3117
  | 8, 17 => 0xe1531603e0c0605de0a42080e0930053e0507bd8e0152f3adfdc89dbdfb3be4fdf7b927ddf79e331df766d26df46d827dee2234fded13734de545d02de41bbd0de2c994eddb3ec0eddab8c32dd84ae39dce45980dce1acd9dcb44a84dc957bb0dc887696dc724c46dc480f84dbf056e6db34783ddb31683adb2b6a15db21a509db163872daad9165da943fc1da905ee0da41b0e6d9fce9a7d9cab7a8d9a671bad99765f8d98f96bbd95d8adad93e8c61d91cca71d905b277d8b9f75fd84e36bed840fac4d8327811d81296aad7da7904d7a0ffbbd7852c68d76a8646d752b38ed73a36a7d6641e43d6622fb0d65cc860d64eeca0d6011ce1d5efb305d53dd31c
  | 8, 18 => 0xeb83b444eb773a4ceb3a2fb7eb391cdaeb258a25eb1b118eea9e2ce3ea6ea30aea3d7e83e9e891b9e9763f82e8ac9d5be89d74d2e89cf02be882482be87f90a4e849cc8ce7d16286e7cae9a3e7b2ef8fe7a85513e77a5f36e7752a62e7631a8ae74cba72e732a277e72ff55ae70ad7efe6e16d9be6ca4e6ce68af3d9e66e16dbe65118bbe63c48d1e5f1c72ae5ccaf69e599c291e53efb9de4dc7b0ce4bda4a7e491aff4e45de0e6e45822c9e4435d46e439958fe3f997afe3e85e36e396119de348632de342017ce3016284e2e760aae2df2e6ae2d24b33e2b1ea10e2a2ceeee24bfa0be217ac61e1ffb00fe1f58345e1bce15be1adf2dee1818708e16a250c
  | 8, 19 => 0xf76ff88df6cffd84f688f309f6434438f63adbedf606c43af5c32c37f5c1e1c3f5bcfea3f57eb712f56b327ef55cf908f5597891f547d686f4bf6639f4babccef49da91ff470f737f40d7125f40563c6f3e98c99f3dcb59bf3d45af6f3b6c504f39e85fbf39b6382f38e5f5bf34cd559f34467cff32f362cf32e0685f2e325eaf1fcaee5f1c76d4bf191ebe5f1578a1bf146191bf12580fbf0b02ae4f08585f2f0764fc6f04a7ac4ef2b7e2fef10c195eefcef24eee6c193eeb4bfaceeb3483feea9ec6cee85c37eee1bda18edb29d47ed84b555ed71a877ed28ea7aecfa7975ecd9301aec6d350cec5cb156ec53250eebd223c1ebc412aeebb2ee0feb960920
  | 8, 20 => 0xfffe3a8afffcb939ffdd117effccff60ffc21532ffb82d63ff8bf32eff8b4189ff823013ff29201cff10122afec64c93fe6c91c6fe62c681fe49a1c1fe25f891fe249547fdf1af4ffda2f005fd9a9d90fd79f870fd510901fcf578c6fc4a8ea8fc3801bbfc37445ffc1f0c10fc00e577fbd1983afb974956fb3c6364fb0a1c8ffab4de0bfa660d3ffa379c3af9f8dd78f99bd50cf976364bf880938cf8154f0df802b2b3f7b9b46c
  | 9, 0 => 0xf9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e49264a9ddcf75e4d5e99f61cd579cfdc1fff3ebc1d182e6b8bf67a7b81f6c9eaf6b4932a85a4709a1649e549ed41d5397b38d5d979e5bba95c6afa98aab6e5f807e4b48805f7c7477cfa2d2757b427b672e5f966151ff5460f664b351bc40eb4faac72242e3220139d9d411388dcca529120b7428166d1d2675dec51c0587e806716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2808290560145201
  | 5, 0 => 0x185400814008088260145200ca0824084110080710829016304120000000015881048000000003e0145200c68804020000001c0000005001401010020820e005004130840903e0145207c028a40f854008170aa010300140100c2a0040a0041442b00a2903e31452070010820f8051481f1082901000c410aa00804038540081700a2903e1540204c2a0040b401008068020100e4440201c028a40f855008071020900e30412000028a2020031042b00a2903e0145207c2a0040b4040481300a2903d010520a002102158d10080400800850010810a
  | 6, 0 => 0x12000000280000004e50062010000001200000020000000463041200000000120051441f1a20101000c1105000000120040041400a0082104402010010820e0021041f1a201026314520200000010005144010240100e15402040020020400000004000000361500203c8192405911008070aa01008000000900000011805148030a80102e1540204ca1924098810481000a2883000000090000000e0000002b102090180000000a2a004078810480400828830000000500000003881048040000004e2041200c4082408000000272860902304c0200000000120000000c00420808000000a000000080021041c000000362041200
  | 6, 1 => 0x34010080400a28830010010a0028a20000000028008008500000000c018a4060030040c0000001b14c420200000013881048000000004e408120340900406000000270a8010100000001649904078d10080300a29012048020100000004000000200000004000000090000000ec932081000a2882d15002020000000d9500880000a008200000002c2182402000000230a801028010410700000010000000240080081000000090000000e8120080c0000004000000080000000a004004280062085640c120300210214004004280000002a144120000000006411008072860902000000090010820f91200804000000480000009
  | 6, 2 => 0xc028a4060000002b0a40100000000070000000a0040040b2240102000000050020021400000023102090180000007000000154540080c00800830014510600000010000000200000002a148420200000014812008130840903800000030000001281200804000000280000006c8082400000000140000003800000080028a20c0000001c0000004a04802040000001585400808000000400100106c68804020010440000800818000000a0028a20c000000240000004e3041200000000100000002800a008200000009c88804039001880b2840900800000070018220a0000000400000030000000a002002078d10080400000028010010a
  | 6, 3 => 0x200214812008080000004000000090020020c000000180042083d00402010000000e004004180000004001001056098040985500804006208510440203ca00c40389100804822010060145207000000140000000000000040000000400000012000000272803100800000090000000c0000001400000040000000a0000000c00400418000000500000009c2a804020000000400a288062441200c4082402000000290a4210080100105000000100000002310209008014010100000010000000000000002b04c020300082201942048100080085000000080000001194204804000000463145202000000100000002b0a8010180000008
  | 6, 4 => 0x2002159010480b0a80101000c110500000010c130080c000000400145103000000120051440d8260102000000050028a20b4540080902401000000000600108202001044008220101601452000000000a00000020822010000000008c810240400000024000000200000008c2a804080000002000000030684020000000002000000240000004000000080028a2078550080400a0080e5006201c808240600000023222010061500203c4082408005144000000005601452070000001200204400000000363145202c40824039510080000000010010010600000012000000232020901a04802030028a20c4110080f122010080000009
  | 6, 5 => 0xc2a8040994104810008008361500202c028a4058c51480000a2882d150020200000008000000188220100e2041202a2a004044110080400a28830014010100000010000000231a20101a1484201000000158c20480000828830000000ac4082406005144088220100104402010000000e0040040c00a28838010010ac628a400000000240000004800000090020020a005004130242100000000080000000c00000020000000480000007ca00c4038c10480f286490200000009000000120000002000a0080e108120100000013941048100000001000000090000001000000020008008500000008ca00c4080021041f18a290160145207
  | 6, 6 => 0x2002140000001b28031008014010100000004000000270a8010280000008000000100000001f2003101000000080000000a0040040c008008500000003000000100051441728031022148420100000005881048000000004e4006202002002140000002000a28838010010a0000000390104804008008500000009629884050031480c000000400140104c2102402000000070aa0102615402016298840800000020000000180000001429084039410481000a288164041200c808240780514808008008500145105ca08240200500413182090262041201ca082402000000240000004801451070000000e0000002000a288300000000
  | 6, 7 => 0x28a20d891008040000004e04842030028a20a00000000000000380140104000000140000002000000048014010142908408000000280000004801001030000000e005004100000002801401040028a20d8d2148030a801010000000a0028a200c93208098a6210000145103c48804020051441992641020010010ac8192406005144171a20100800401010020020c004004280080083650c9204c028a4060040041700a29000010010a0028a2058c10480c000000500000004429084038910080718a29000000000a000000138c1048131020900800000080000000e00000018000000500000006c2a8040200000024000000563041200
  | 6, 8 => 0xc09084000000001300a290380000007c2a80403881048072020901800000080000000a000000240000004800c1105000000100040041b1a20101001451020028a20c000000250a42100e04c4200c028a4058051481f122010265006201000000100040042b0840900800c110564990401911008040080082801451060000001200400414000000400000007000000159521080800200808004010100180206004004080000002e0145200000000140000002400a0080800000070028020800000020000000000145106c4880400000084071020900615402010028a20c0051441d926410000000000c2a0040a00210404000000300000008
  | 6, 9 => 0x802020000002000000048000000a002802020000002b1220102600c5203001882158540081712201010000000a000000120000002800a2882e31452070020020c00000010000000410440200c80824020051441800000048000000840900406000000200000004e10812040000001000000014000000480000004000000138051481c00000000000000900000012000000232820900800000090020020c003044172820900e1081202000000108521080800a2883a148420400000006411008050a42101000000090020020c00000028000000451441200c800c4060051441718a2901104402010000001400400418000000420480202
  | 6, 10 => 0x20020a000000228a80101400c5203c48804018420480b102090180000008a2a004060040042800000048000000200000012000000040000002e1081201000822000000001c00000038000000a0028a20a000000200080085000000000000000a0051441f22401000010010500000004000000240000004000000080000001000400418000000262041200000000118520080328209020000000900180200004004180000005634402010000001400000027282090080140101000000138c51481f18a290121484200ca8044040000000718a29018000000820880408000000250240100001451060021021589100808000000500000009
  | 6, 11 => 0x28a20f901048080080081e40062032088040340100804000000080100103c4082405942048128a8010165484202c8102406000000230a6010261540204ca1024039001880c000000400000008ca1024080000001482201015004020162988406000000230a8010100000005002802080000002000800818004110000210214000000270a8010180000005000000100000002b00a290180000007002802038d10080000000020000000a609804000000002502401020000000a00000010000000290240101e2041203000000038810480a8a8010180000001c2a00406000000250240100e0145203409004018051480d024010200000005
  | 6, 12 => 0x27280310080100102000000100000000400a2882800000070018220000400414000000264006202000000100000002000000008000000800000006005144180000004001401040028a20000000020000000400000009a298a4060000002800000020000000aca08240800000014000000180000000c2a804098c20480c0000004650412010018220a000000240020880e3081204c8182406000000100000002e24402010028a20d881048130a8010121484202c628a40780514808000000400145107c29004018420481c00a28828000000a
  | 7, 0 => 0x108521080400000050000000a000000000010040c0000002000000070000000a0000002000000030010010a0000001200000021926410180000008000000100000001c000000462440201c60824040000001f084090080000009a28044000000002800000048000000a000000120000002800050808000000900000011901048040080081e1081201c21024018801880400000028014010403004400c13008080000004000000080000000b840088040000004800000070000000000000014822010000000005000000140000001e8a03100028022000000000d880088040000002e10812010000001200000024000000280000004
  | 7, 1 => 0x28a20c000000280000004000000090000000e000000200000004b04c0200000000159430480400800810000000900000014000000100020881000000050000000a00500410000000500040103a00804020000001f2a01100000c5100c2a804020030040e8020100a0480200c4082402000000280000004e2041200000000120000002400800818010810a0000000a000000140000003000000084090040195008800008008100000005c2102402000000240000004650062010028a20a003004100064880000061010000000a0000002400000032048020100000011903248081403100650812010000000a005004041c01100324c8200
  | 7, 2 => 0x15941048040000001e50812010000000c003244000080085314c420000082209812108000000005000841070020020a001044071020900000000070001c200000000228a6490000000008c29004000000002800000050010010500000014060088040000004801401040028a20c0000002800010808000000a0000000a4110080482201000000000a00200206000000280000005000000050000000c0000001f2220100e244020300000014005144170aa0100e00c5200000142020e0188031220100000000090000000180514800000000200000009000042058d1008080000004000000050000000841100804000000400006100
  | 7, 3 => 0xc202001044000000001000000070000000e0000840f18a29000000000800014203891008040000005000000050028a204005144031a20100d00022010020020d850088032803100e24402010000000c001004080005080000000050020020c0000001834209008000000500000010000000240000005000000010020020400000028000000300000000208804020002840400000040000000900004206000000180001082650412010000000c0000001f224010061081200000000020000002800000030000000a0020020c0050040400000038000a1030000000c0000001c0000002a14842000000001400000020004088200002101
  | 7, 4 => 0xa282440000000028008008350006201000000118550080400a288280000008000000080051441c00000040000000a000000100000001582601018000000500000014000000232240100800000070000000e00000027184090000000007000000100000001c0000004000000020010a2020051440b202090100000009429084020040042b00a290061081201000000080000001c0000002800061030001420200000028000000100000008000000100040040800a00820000a104002002040040040902401010000000a0000000c0000000000428818000000a0000000c0000001c0000004000000090000001200000021926410063440200
  | 7, 5 => 0xc21024060000840b20409016344020000000008003004080000002800841030000000f842048030aa0100800811040000000a0021041c00628818000000742908402004004180080081d0084201000000120e0288071220100620c1202409004000001840800800828008110300200214000000271a2010000000007000142020000002834421008000000a000000120000001800000018008510100200214002044040040880210802010028a20f4510480000a28810000000a000000000000002800000008000000500102208000000271020900e148020000000010000000242401100000841032088040000000028000000400006103
  | 7, 6 => 0xd2804020000001c0000002e31452020000000c8521080c000000400000008000000140000002800a0080800000000000000a0000002400000046314520200000014000000180080082e5484203421004000040041800000020014010400000012004204280020080800000090000001200000028000000400002104002802098c1048040000000801001030020020c0000002b12a0100e304120000000008c932080000a00821044020100200204004004170a80101b04c0203ca00c402000000140000003800000010000000a0040042800000050000a101002002040000001400000040480a20040900400000000140000003d0006201
  | 7, 7 => 0x2002140000001400a008263440200c028a40041100800008008180000008000042000051440000000028000000800004208000000200003080e30412020000c208005144170aa0100800000050000000000028413084090080000000c6880402000000140000002e5006201c40824000000001c0000002800000050008020200000028000000480000008c610240400000024000000304802201c4082400852108028a409000000000aca08240200214404000000380000003c89004018910080400000028000000600000006005144180000005000000020000001000000018240710062041201000000038530080c000000180006102
  | 7, 8 => 0xc200000000080000004000000070000001400000028008008280000004000000140000002400a2881000000040000000ec5310800000000280000005c09884000032040b28649008000e1040000000a0000001d024010163145200c4880402004004080000003000000080900c402812008000000005620412010000000a000000280000004800000090000001000200408000000500100106c4880400c13008000005082000c810400200206000084090240100e40c9202000000120051440b2a07100000000080d080402005144180080085000000090000000e005144140000005104402030020020a00000014000508080000007
  | 7, 9 => 0x1140048807286090080000009000000060000002400000028000000600014204000000200001080e2440203000042000000002a8a6010180000005000000100000002000420810000000a0000000e000084108220100e3440201c21024004110080c000000300000008c400c400000000240000005000851040010020600028410000000500000009ca00c402000000231820900000021010001420585320800000000500000000c40044018c20480000000028004110000004202005004100000004800000060010a202000000000000002800000070028a2000040041400000040000000a0000000c000000200000003e4041203
  | 7, 10 => 0x1000038408000000500006100c2a004058d100800004008180140104000000158051480800000040000610442908400841008040000004e0145200000000158910080f10209008000000a000000140000001c0000004e5041201000042008521080320209018000000a0028a2000000001c00070826204120200000012003204000000002e00c920000000010000000028a801016408120200000008000000210a42100e20412020028a20a0000000000800828000000a0000001000008413122010000000009a2a00404000000180000003000c5103000000140040042a8040100800000050000001394204804000108180000004
  | 7, 11 => 0xa2804400000000140000002801401040000000e0000002800000030000610062988404000000140000001d14c8200000000020021040400a288181802200000000120000001000000050000000300014200c53108088220100000000090000c200000000280000005000000090000000b95008800000000090440200000000020000002800000050000000500000002004004280000002000c11040000c2080000000d0240100000000050000001400018404000000480000009002102140001840c0000004e1500202c2102402000000140000003e2006201000000100000001f0aa010080000009c028a40400000028000000400006101
  | 7, 12 => 0x1c2040031440c0000005000000050000c2020051441400a0080e40062020000000600500413206490180000008000242080000002014011008000000a0020020c0000002400070800000000600200204000000140080081e0145200c800c40400000028000000480000001c21024020000002800000050000e104001002014010080400a00808000000600000010c9320800006288200000001000000060000001b18209018000000800280208000000280003080801401010020020a005144000000000000c810000080205881048000000003634402010000001400000028000000480000009000000058810480400a0080e00c9201
  | 7, 13 => 0xc628a400005004040005081631452000000000e0a01880400000056304120307004402000000180040082000000080020021400000024000000463440203000000140000001a8a421000000000800000012000000280000000000000090001420800000017202090000000009629884018810480f1220100640c12020000000a0002840800000048000000800000012000284000000004818022010000000e00000004000000400000008c4880403903048080000002801001062088040200000004000000561081200000000100000001c00000035140a200000000141a1048000000004800801044290840000000020000000500000006
  | 7, 14 => 0x100a01880400a2881800000064210040189100804000000300000001a000440200000023102090080085104c40824040000001800000048000000a0020020d454008080007080000000020000000a00214408000000563081200000000144110080400000040000210200280208000000200000000801001050000000c0000001000a28830000000a0000000a000384000000004620412010020020c000000100000003644402010000000c41100800000000500000007001882060000001c00000028000000800280208000000180000002e140a2010000001194104804008008500006101a281c40000000008000000380000009
  | 7, 15 => 0xe00000028000000080002100c48804000000002318209000000a100000000120000002800640800000000a00000014000000140000003000000080000000a0040040800a0080800000090000000a0000001c0003081634842000018a2098d100807282090080000008000000100000001400000008014510700000006000000168005100e3440203409004038540080800000040000000a000000120000001000408818000000600000010c9320808000000500000008c028a4040000001c1c05100000000080010a204000000280000000800000040000000e00000020000000100000005c628a401855008041c03100a0480202
  | 7, 16 => 0xc400c4000000002000800830380a201ca00c4020020440400000040000000ac6880402000000188220101800000030000000e000000200000004000801040028a2060000000680071008000000a0002420800000020000000400000002000042088420080400400818000e1000000c2080000001400a00820000000100000012002004040000005000000080000000d800188040040080000000080002420200000024000908000000008a281c4000e0188040040082000000090000000c000000140000004b04c0200c608240000000008000000500000008a000c402000484100000002800000060000001000008400000000500145100
  | 7, 17 => 0x13940188040020080e20402010000000c000000240000002801001030000000a0040041b000310080002100ca8044018c5148080000002000000080000001000000027102090000000008000000158810480000000028000000a000142000000001800a2882e34402000000c202000000230840900650c120100000014000000240000000000000080000000b942048040064882324c82000000000f842048068a05100000000080020020400000027200310100000008c4082404000000200000004000851000000000a0002840102401018480220000000010000000180000003214842010000000a000000168042100e4081202
  | 7, 18 => 0xc68804028521080000000048000000900000000c53108000000001000000070028a20c004004140000002314c4200000000120030440000200808000000a00000010812008032040901800000050018a20800214400000000521484201000000038810480034401008000000a0000000a1200880400000050000000a609804000000001c000000100000009a290a4018c2048080000004800000060d2804020000001800000040000000900000013805148000080083048062000020020c000000271020900650c92010000000a0003840300a290000100103000000120000001400000028000000a0000000c00000028000000500000007
  | 7, 19 => 0xa000000272820900a14842030000000f4530480000000040480e20100000014000000231a2010000000008000042020040041800000048000000900000004000384018a62100000411030000000a0040040c008008300000006000000100000002000000028000000900004206000000140000000e10812000000000f89100804000000384806201000000100000002800000030000000a0000000c411008000000003000000090000000c0000002400000050000000a0000001400000024822010080002101429084018831480300a29000480a20100000006000000200000004000c5103000000060000001c000000180000006
  | 7, 20 => 0xc204000000180000003000000020000000e00000010000000300000005000000158520080000a28800000a10200080200852108040003080d0080201000000040000001800000048000000200004203881048080000005104402010000000c000000168009100800000080000000a812008068a80101204802000000001000000024000308180000008000000140000840400000040000000600102208812008040000000e20c520100082206001004072064901801001030000000e00000010000000380000009a0082402000000200000001800c9104000000080000001c0040880800841010000000c0000001c000000380100105
  | 7, 21 => 0x120000001400000040000000900000014000000140009080204802020000000c0040040a8a011000000000a0018020400018404000000400000007c2a804020000002b0aa010080000000000000100000002000a288180100103001082020000002902401000000000a0000c2040000002b1a20100624402000028a204060088010a421010000000500180209891008008220100a10402010000001241100800000000300000008c2a00404851048000000002800000060000000a0050041300a2901000000050000c2080000002882201000000000600000014000000240000004e3440203c290040188104807122010080100103
  | 7, 22 => 0x19220800314408000000500000006c800c40400000024000000480000006001002020a0088000000004800411040000000e000000140080085001451050000000b9500880000000028000000a000000120000002b1020900d140a200001082038810480c0000004e2041201a2a004060000840400000020000000100000012002004130840900650812010000000e0051440c0020082001451000000000600000023282090080100102000042080000002400000050000000800082204005004040000001614c0200ca102402c93208018a621010000000800000007802148071a20101800c51030000c20200000020000000280100103
  | 7, 23 => 0x200206000000200000005304c0200000000140000000c000000000000006c610240000028404008008280000005a281c4000000002400000050000000500000010004004280000000e408120200000010000000280003080800000020000000e0000001800a2881000c110000000010000000272864900e40c120200180200000000240000002a0480200000000140000002310209000000000a00000000000084080000004800c9103000000060000002400a2883d00c5201000000060000001c00a0080e140a200429084000000000000a288361500203c2a804020040041b18a290063041200c89004018051480f084090080000009
  | 7, 24 => 0x11453008032003101e5006201000000120e02880000a0082204802010000001400000018000000380000003c2814402000000180000004000c51010000000c000000200080085000000090000420800000018000000480000001000000138102880400000048000000a0008020200000018000000100000003c68804020021040718a290100000009002002040050040400a288100145102c4082400000000240062081644402000000420200500413122010100000009000000140000002400000038000000600000010000000232a42100615402010000001400000020000000500000009ca88040000000024008008503802200
  | 7, 25 => 0x1400200404000000500000008000822080000001c0000002800000050028a20a000000200000004a14842020002420200000018000308200000006000000120000002800000000000000900000014c9320808004008180000000000000158c1048000000004000000040000000c00000018000000321484201ca18240200018404000000480081102c210240181210800000000300000001000822000040041400a288380000009c2102400003004000000004104402010028a20c0a008804000000300140101c61024040000001400000040000000100000012000000188220100800000070000c2018420480400a288280000006
  | 7, 26 => 0xa0000002400a2881801451060000000388104807102090050002201001902078910080400420820000000400000001942048040080085000000090900440000514414002088200000004000000140000002000000050000000440900406000000100000002e20412010018a2060010440c0000002204802000000001400400414000000382806201000822020e0088040000002e54842000028a201881048040000002e00c5201000000158c5148000000002634402010008220200000013282090080000009000822000000002b122010000000006000000120000840c0080083000000050000000e0051441800a288180000006
  | 7, 27 => 0x1400000028000000180145100000000000000000c24031000000000800000012001004103440100001451070000000a000000200000004000401020000000000000000000000490440200c000c4020000002400400818000000200000009940188040000000000000050028a20f85500804000000083806201000000120000000400a008210440200000000118051480000a2883800000000000000c0051440c0005081e3440201609804058d1008000000004000000080000001400200404000000410440201c2a80402005004040000003801451060000000a000184040009080b04c0202002002140000000f184090000002103
  | 7, 28 => 0x140040040800000040000000a0000000d854008080040883a1484200000000020051440c000000460145202000142020000002000010800004010100000013940188040000002800000050000001000000027122010080000008429084020000001f1020100800000050000000e0000002000000046408120300000002005144168064900e1081202000000140000841280031008000000a0028a2060000001502401008000000a62988400004004080020081000000070000001000000003102090165041201c028a404000184068a80101000000070028a2000002840c000000500000008002802020000001800408805000a201
  | 7, 29 => 0x1400000028000000500140101ca0824020032041000000010000000a000000020000002b2a011018000000900000012005004100080085001451050000c202000000000000002800000090000000c0000000c000000506880201a29024000040041718a2901800000050028a20b855008072803100800000070000000e0000001000000048000000a0001c206000000280000001a04802030028a200000000080001081000801010000000a0051441c008008100145102a001c402003004000000004800000080000000a005004100000003800000080000000b842048000009080e2440202ca00c402000000280000001304c0200
  | 7, 30 => 0x20020b901048040020880104402020000000a0000002800010810000000900000014005144180040082000000030000001200000024822010165006201c028a4000000002400000040000000940900404000000180042080a04802000000000a0001840c0000002e10812000000000c0000001c00840850000000a0000001400514414008008500000007c028a40000000027284090080000005000042040000002400000000010010a000000140000001f0a0110000100102ca00c4038c20480f10209000000000900000000000000180000003800000090000000a000000100000004001001060000001400008410000000500000005
  | 7, 31 => 0xc2a8040200100400000308100000005c010a4000000001c000000300145100c488040190104808000000500000007090144020000000800000040000000500000010000000140000005304c0200000000139010480800a0082001401040000001000018410000000100080104629884000040041400a0082000000050000c20400000028000000280012104c68804038810480720609010000e103000000138810480400a28838000000900004202004004180000004650062010028020800000010004008080000001c628a40785200804000000280000009000242038d5008040000004104402010000000200028410000000500000006
  | 7, 32 => 0x120000002800000010000210400000014005004131020901801451050000000c000000100000003d15002030000000c003204131020900001001020901c40200400418004208161081200000000100000002b08409008000000800000012852108080000002800021000000000c000000240000004800000092088040000000027100110000000008c2804402000000240000004801001050001c2080021041000000050000000ac2192402000184040000004d000a201ca1924020000001800a008080000005001082040000002400000010000000a64990400000000280000000000000090001c20881200807182090065041201
  | 7, 33 => 0xa280440000000014000000400000008002802080000002800000018000000aca10240200000014000000400140101409004038c20480000000038000000a0000c200000084031003100e1402200002002158d1008032803100d1500203000000138540080c0001082601452030000000f8d1008028042900e3480201c6a80402812008040080081324c8202c010a4020000001700a2900000000090028a2040000840c00a2881800000090000000d950088000000000000c8103c688040200000027020310080002101002002158c104804000108000000008c628a4000000002400000028014510000000003842048088220100e4041201
  | 7, 34 => 0x2002060000001c00000040000000a0000000c411008000000000000000080000000b8c1048080000003e00c520000000014060088040080083000000020000000e000000200020080800121040000000a000000240000002800000042088040200000020000000500000005c4082402000000200005082620412030000000a000000190a42101e040a200a2a004060000002982601000000000a0028a20b0030080e80201008000a1030028a20ac130080000000048000000962988406000000270a801018000210000200214000284040005080000000020000001000000008000000280000005000142080000001000000048000e104
  | 7, 35 => 0x20020a0000001400a0080800000070000000a000000180000003610812000000000c000000180000002e5041201c2a004040000002400000040000000500000012005004100000003304c02000001c206000000170840901e1081201000000120000000f1220101640c92020000000a000000180003080000c11030010820f9120080400a2882801451060000000a000000280000000e400620300000014000000140080083000401010000000d85500807284090080145103c2a004060000002434401000000000ac60824040000001800800818000e1040000000b8051480d92641001044020200000008005004068a0310002802200
  | 7, 36 => 0x4209900188080000002800000060000000c0020040c0000003e30412000028a20a0000002800400820010010500000004000000171020900634402020002420800200408140110080000009000142080000002800a2883000000090000000200000020000000400100103c408240000000028002088180000008c6880405911008070062900a1484200000000154000880400000028000000a0028a204000000280000004800000060010820000000028000000300000002000000120a0188001c0110000000007002802020000001800000046404120200000000c531080c0000004e0145203c41824019030480c0c0110080000009
  | 7, 37 => 0x1400104404000000390440200000042000000002400a28810000000700000010000000101403100e3145200070044020000001c00800850000000600000015891008000000004800000040000000c00000014822010080000006000000039030480c0000003d00062010000000c0003840c0000004000000090000000a000484071220101e20c1201000000044110080b0003100000000080000000a00000028008008103806200000000158c51480c004288200000009000000120000002700a290000080102000042020000002000000040000000900000012000384100000003e10c1201ca00c40200000017200310180000007
  | 7, 38 => 0x40000002800a28832148420142908400000000280000000800000080028a2060000001c000000500000009000000000002840f0242100800000040000000d40018804000000280000004000000140000002000a28800000000500000013901048090a421008000a101000000100000001c00050800380a2010000c2020000000d02401000000000800000012000000271a2010000000001000000140010440502401006204120100014208000000000000004000c110400000012c13008090240100b24c8203002002140000001d8a62100001401010000000c0000002400000000000000800000014000084008220100000c1105
  | 7, 39 => 0x60000002000a0080a14842010010a206000000280000005000000050000001200500410000308186940201c4804400000000180080081e2041201ca1924020021440400000000000000a0028a20a002144000000004e04c820000000013842048080062882000851040000c20200000018000000200000005000000158910080000000030000000140900403400288040000004000000090020020c00000018000000280000000000000140000002000030800010010a001002000000001f2240100e000620120880400000000140009080634402010000001185500804000000483806201000000120000001800000050000a104
  | 7, 40 => 0xca00c4020000001400000040000000500000012000484032a201000010010ac68804020051440c000000465006201000000120001840c00000030000610342908402005004100000004640412000000000e00000024000000280145107a29004018d0088028003100d000e2010000000c0000001e8a0910061540201000000020000000400a00820000000700000012000000280000005001451004290840000000018000000500100102090044020000001400070810000000800000012000000280000004000000040000000a000000140000003000851040d1084020000000f024210000000008ca102402005004040000004800c5102
  | 7, 41 => 0xc488040000104404000000063081200208804058540080c0003080610812030000000a00000028240510000000009000000158051480c00a0082000000090028a2060000002312201008000000800182208003104080000003000000080000000c00000014240310080000008ca1824020000002400000038000000900000010000000140000001b20c52000000c205911008000000005000021000028a20a0000002318a29000000000ac890040200000028000000100000008c4a804020000001c0000005000c4104c4082400000000140000003d150020300280202000000280000003800c010300100200812008030a4010000000004
  | 7, 42 => 0xb9010480800000048480e2000000000c000000040000005000841020000000c000000171020900e20c520000000000004004280001081e20412020000000c0040041b182090000145103000000100000002400000038480620162988407852008071820900001401010020020a000000280000004000000070000000c0051441c000000061402200002802080003840800000046500620100000012001044100000005001001050000000a00400408000000280000005c48804018c10480b00a29000000000a64990400852108032803100800000060010220e0000002800000010000000a0018a2000030440c0000002e2440201
  | 7, 43 => 0xa00000014000000300000007a0014402000000280062880624402010000000b8c51480000000006304120000000014000000270840900000061010020021400000020000000100000009c800c4060000840c0000003000000080000000e0000001400a2881800000060000000c000484068a62900001451024290840200000014000000365440203090144039410480400000048000000a000000080000002000a2881e5484200000000120000001800800830010010ac01924038c1048000000003800000060000000d40048804000000000000005c4082400c53108003420100800061020000000c00000014000000500000005
  | 7, 44 => 0x12000000200040080000c9104000000118810480400000048000a10300000014c1300800000908000002101a2804400000000140000005000000060000000a0000001800000050010010a0000000e0051440000000028480e2010028a20a00400428000000063081200000042080000000c000000500145107c4082400000000280000004000000050000000a000000280000004634402000000000a000000108220100634402000000000c0000001c000000280100106000000140051441c000000400000008c28044020000002b2a07100104402010028a2040004840508201000000000a20880406005144148220100800c0104
  | 7, 45 => 0x90000000a0000002b00a29000000000700000011805148000000004e15402010000000600000028000000380002104a01024038d1008000062080000c91020000000c00000028000000421484203c000c401402148040000003e24402000000000e0000002400a28802048020100014202000084050a4210000041100ca082403881048000000000a048020100000012000000232020901e50412010000000b8810480000a288300000009
  | 8, 0 => 0x82204000184000001080800000060001c2040020040400000030000000a0001c200000000100000005000c41000000001000314408004288000140101000802020040040c00000050000000a0000000a0000001400428800004010000000012000000180000002800851010000001000000028000000280002100001082020000001400050800000000400100200000000140000004001001030000000800000018006288000000002000142000000000c00070810000000500014200000000180020080800000010000000a000000280000000000000060001c204000184040003081800000060018020000018408000000280000004
  | 8, 1 => 0x140000001400000050000000900108202000000140000001000851020010220000204400000708080041101001022020010440c0020880800021010001c200000000140000000000801030008020600018404000000480000007001002000000001800000050000000500014204000484000000002800c5100001822000000002400000028000000200000002000000140000003800c110000080200000284040005081000000090000000a000000280042080000c1101000802060010440400010808000000a00180200000084080000002800000060028a2040000002800070810000610100000006000184000000002000c5101
  | 8, 2 => 0x28020200000018000000280040100001822040000002800628818000000a00000012000000140001080000061030000000c0002840000a28800008510000100206001004040000005000c110200190200000184040000005000000050000001200028404002088000000009001082020000001800000030000000800000006000084000000000000801010000420000000018000000480000005001922000004840400010800014510000004200005004040001081801451000000000a000000140003080800c81000000000c0002840000000050000000800000004000000080001080000000050018820000000020000000500000002
  | 8, 3 => 0x600000008000000500000007001002020000001400428810000210200080202000484040001080000401000028a2040000840000640810000000a00000014000084040060080000851010000c200000384000000001800c91000000c2000010440400208800000000a00182200000000180003080800c510300000004000000140000004800411010000000a0040040c006208180000005000142040000002800000018000000600108200002004080000003800801000001c20000028400000708000000006000142020004840000000000008410300192202000000240000000000000050010220000018400006488100000005
  | 8, 4 => 0x420200008400000000300000005000000120000002800000000000e102001082000000001c000000300002103000042020021040000a28818000000600000012002004040000003000000060000000a0000001800408808000000700000014002104040000001000000050000000200000014000708000000005000142000000002000400808000a1010018220200048404000000300000005000000060000000800628800000000200000010000184000005081000000050000c2000000000c00030808000000a00082204000000180000002800000040000000c0031040c00000050000e1000000001400038400000000300002101
  | 8, 5 => 0x180200000000180042080800841000000c20000000010000000300000008000000140000001800000040000e10200102200000384040000003000000050000000a0020440000000028000210000080202000000040000003000021000000000c0000001000208808000000a0000000a0000002800408808000610100000010000184000000001800000060000000c00000014004008000000006000000140002840c000000280012100001802040000001800000028008510000000000003144040040081800000010000000a0001840800600810000000600188200000000280000004800000060008220000018408006488180140101
  | 8, 6 => 0x140002840400428808000000a00188206000000100000001000000060000c20200214408000000080000005001002000020040000000040001210000004202001004000009080000801010000420200008400006488000000006000000140051440000090808004010000000014003204000000005000000060000000c00000018006288000002101000802020000001400608800000000a000000120002840400000020000000a0000000c0031440c002088180000006000000140010440000050810000000600280202000000240005080000000050000000a00304400006088000000006000000120000000400000050000000a
  | 8, 7 => 0x802040002840400000028000000100280202001044000001081800c5101001002020020040000408800000000a00024202000484000000002800021000000000e000284080042881800021000000000a000384040007080000c11020000000800210404000000500002101000000040000001400000050000000a0000001000000028000508180000006001922020000001400030808000000200000000000084080000002801451020000c202002004040000001000c81020000000c0000000400050808000a100000142060031040000000028000000a0000000a000000100020880800000050000000a0010440c000308100081102
  | 8, 8 => 0x180200000000240020080000000050000c2000050040400648800000000800000014000000100000002000411010010820000000014000000200000006000042020021040000000048000000a001922060000001800428800000e100000000080000001800608808000000a0000000a0002840000420808000e10100180200000000280060080000000060000000a000184000003080000061000000c200000000080007081000061000000000c0000002800000050000000a0000c2020000000800200810000610000004200000000240000003801451000000000c000000180020880000000020000000c000284000064080000c5100
  | 8, 9 => 0x142060010040400050808000a100000000100000000400000050000000000000014003104000000005000000060000c2040021040400400808000a1020010a2020021440000000050001210100000004000084040003081000000080000001400214404000000200002103000000140051440c00208808000000a00000004000084000064081801451000000000c000000280000005000000050000001400000024004208180002102000000000003840800050808000000a0000000a000000140020080800c5100001022040002840400010810000a100000000020000001800070800000000a001022000020440400000048000a101
  | 8, 10 => 0xc202000000140000000800841000000001400000014004008000012100000000120000001800400800000a1010000000a0000001800090800000000a000000080001840c00400808000000a0000000c0030440000000028000a1000000c2000000000000428808000000a002002040003840c000000280000001000000140020440000000050000000500000014004004080000005000000060000001400324400004288100000009000042020032440400010818000000a0028a206000000200000003000c01030010820400000014006008100040102000000040021040800030810000e1000000000c00000020000108000000009
  | 8, 11 => 0x1c2060020040800628800000610100000012002104000062880000841010000000a000000280000002800c1100000000140010040000010808000a1030018a202000000280005080000000050000000c00018400000000080006102000822000021440400050800004110000000014000000280000003000411010000c202000000140000005000c9100000802000010040000070818000000900000010000000180000000000000050000000c0000001400010810000e1030000000c0000840000a288000000005001822040000000400640800000a10100000006002144000000004000000060000001400008404000000500006103
  | 8, 12 => 0x28a2060000000400640818000610000102206000284040000002800061000000c200000084000000005000c010000000000002004000000004000000040000c2020001840000070808000000a000000080020040000000038004110100082200000000140000001000021020000c202000000200000005000000050000000a000000040000003000000010001420200000014006208000000004000000060000840400010800000000a00004200000000280000005001001020010a2060000001800428800000a1010000000a00000018004088080140101000000140000002800400810000e1000010820400000018000000500081102
  | 8, 13 => 0x18a20000200408000108100085100001922020003840c0020080000c41020000000c0030440c000000480000008001002020000001800000050004010300080202000000140062081000121010000c20200210400004088000000005000000140002840000000050000000600000002000000140000003000061010000000a00000028000508180000009001802040002840000000028000000200000014000184000000004800c51020000000a002104000062881000000030000000c000000200060881800000090028a2000032040000000030000000a0000c202002144040001080000000050000000e0000002000200810000e100
  | 8, 14 => 0x8220200200400000908000000006002002040000001800090800000000a000000140000000c00000048000000400014200000000140005080000c51010001c2000002840400000050008410200004206000084040007081800c1100000000140020440400408800000a1010000c2020021440400030808004010000000012003104000040880800021000028a2000000840000a2880000000060000000a00018408006408000000005000042020000002800000030000000a00082202000084000000005000000060000000c0000840400600800000000a00000012003244000005080800000050001c2000001840000648800000000a
  | 8, 15 => 0x1022000000001400800818000000400280202002144000000002800000030000000c0000000000000050008510300000014000000280000002800841030000000a00000010000108000080100000042000010040400200800001210000004202000000280000001800021000028a2000000002800640800000000200004202000000180020080800000080001c20000000018006008180000005000142000030440400070808000000a00000004001044000000000800000050000c2060000001000030818000610100280202003244080020880000061000000000a002044080000005000000000010a2020002840c000000280000005
  | 8, 16 => 0xa003004000003080800c410000100202000184000062080000000060008020000048404000000100000002000000040031440000050800000a1000010020400000014002088080000008000000100002840400000028000000600082204000084040000003000021000000001400104408000000280081101000000100000002800070800000000a000000140000840400420800000000200280202001004040062880000000070000000c0031440000000030000e1000000000c000000280000002800000090000000c0030040c0000002800061000019220000000018000508080006101000142000001840c000308100000006
  | 8, 17 => 0xa000084000000003000c5102000000080001840400000020000000500000006000284000000003000000060000000800500404000000100000005000142020000002800000050000610200280202000000180040081800000050000000c000184040000000000121010000000c0000000c004208080000002001082000000001400200808000000a0000c2020031040000010808004110000000014000000280007080000841010010a200000000240042880000000050010220600008404000000300085101001022000000002800000028000000700004204000184040000003000000050000c20000324404000000380000005
  | 8, 18 => 0x31440400000038000a100000000040001840c00000048000a10000014200000000240000001800000060000000c0002840400a00808004110200188204000084040000003000000050000000a00000018000000500000004001922000000000c000000300006100001002000000840c0000002800411010010a200000484000080081000000000000001400008400004208080000000000000140000001c00030808000210000000014005144000020081800c8100000802000000001800000020000000a001822000000001c004208000002101000000120000001c00608808000000a0000000a0000000c004088080000001
  | 8, 19 => 0xc2060001840000a0080800000070000000e000084080000005000000000028a204001044080040880800000050019020400028404000000280002102000000040051440800640810000000a00100202000000180040080000000060000000c00008404000000500000006000242020004840000000050008410100100202000000180000002800121010001c2000000840c000000500002100001822000003840000000050000000900000014000000180000002000c01000001c202000000140003080800000050000000a000184000020080800401030010220000000014006008180000005001082000000001c000000280000006
  | 8, 20 => 0x80000005002002060000002800000030000a1010000c2000000002800000040000000900004200005144000000000800c81000000c20200000028000000200041100000000120020040400000050008110100024202000184000000005000841030010a202000284080064881000841000001c2000020040800050810000210100004206000000000000005000801000008020000104400000000200041100
  | 9, 0 => 0x1000000000000000000000018000000100000002000000000000000800000030000000600000000000000080000000000000020000000800000008000000000000002000000000000001800000010000000200000008000000000000000000000000000000800000008000000000000004000000080000000000000000000000200000004000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 203
  | 6 => 503
  | 7 => 639
  | 8 => 298
  | 9 => 23
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 55
  | 6 => 823
  | 7 => 2925
  | 8 => 1322
  | 9 => 39
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 9), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 9), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 8), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 8), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 8), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 7), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 7), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 6), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 6), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 275, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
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
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 275 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 264 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 275 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 (range_split tagChecked_72 tagChecked_84)) (range_split tagChecked_96 (range_split tagChecked_108 tagChecked_120)))) (range_split (range_split (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156)) (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192))) (range_split (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228)) (range_split tagChecked_240 (range_split tagChecked_252 tagChecked_264)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 203 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 203 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84))) (range_split (range_split (range_split z5_96 z5_108) (range_split z5_120 z5_132)) (range_split (range_split z5_144 z5_156) (range_split z5_168 (range_split z5_180 z5_192)))))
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
private theorem z6_492 : ∀ i, 492 ≤ i → i < 503 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 492 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 503 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 z6_72) (range_split z6_84 (range_split z6_96 z6_108)))) (range_split (range_split (range_split z6_120 z6_132) (range_split z6_144 (range_split z6_156 z6_168))) (range_split (range_split z6_180 (range_split z6_192 z6_204)) (range_split z6_216 (range_split z6_228 z6_240))))) (range_split (range_split (range_split (range_split z6_252 z6_264) (range_split z6_276 (range_split z6_288 z6_300))) (range_split (range_split z6_312 z6_324) (range_split z6_336 (range_split z6_348 z6_360)))) (range_split (range_split (range_split z6_372 z6_384) (range_split z6_396 (range_split z6_408 z6_420))) (range_split (range_split z6_432 (range_split z6_444 z6_456)) (range_split z6_468 (range_split z6_480 z6_492))))))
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
private theorem z7_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_636 : ∀ i, 636 ≤ i → i < 639 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 636 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 639 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split (range_split z7_108 z7_120) (range_split z7_132 z7_144)))) (range_split (range_split (range_split z7_156 (range_split z7_168 z7_180)) (range_split (range_split z7_192 z7_204) (range_split z7_216 z7_228))) (range_split (range_split z7_240 (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312))))) (range_split (range_split (range_split (range_split z7_324 (range_split z7_336 z7_348)) (range_split z7_360 (range_split z7_372 z7_384))) (range_split (range_split z7_396 (range_split z7_408 z7_420)) (range_split (range_split z7_432 z7_444) (range_split z7_456 z7_468)))) (range_split (range_split (range_split z7_480 (range_split z7_492 z7_504)) (range_split (range_split z7_516 z7_528) (range_split z7_540 z7_552))) (range_split (range_split z7_564 (range_split z7_576 z7_588)) (range_split (range_split z7_600 z7_612) (range_split z7_624 z7_636))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 298 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 10 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 298 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split z8_36 (range_split z8_48 z8_60))) (range_split (range_split z8_72 (range_split z8_84 z8_96)) (range_split z8_108 (range_split z8_120 z8_132)))) (range_split (range_split (range_split z8_144 (range_split z8_156 z8_168)) (range_split z8_180 (range_split z8_192 z8_204))) (range_split (range_split z8_216 (range_split z8_228 z8_240)) (range_split (range_split z8_252 z8_264) (range_split z8_276 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 11 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → dat.check 9 i = true := (range_split z9_0 z9_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_6 : ∀ i, 6 ≤ i → i < 11 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 6 = true)
private theorem rootChecked : ∀ i, 6 ≤ i → i < 11 → dat.root i = true := rootChecked_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 11 :=
  dat.lower 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Top
def target (x : Fin 7 → Bool) : Bool := (312248723351691336178156739075276064904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114959

theorem PEqualNP.Outside.L_meta_114959 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248723351691336178156739075276064904 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248723351691336178156739075276064904 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248723351691336178156739075276064904 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248723351691336178156739075276064904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114959.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
