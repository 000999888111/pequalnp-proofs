import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114569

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
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000c000c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (13, 15), (14, 15), (14, 30), (14, 46), (28, 30), (29, 31), (29, 61), (44, 46), (45, 47), (45, 61), (60, 61), (60, 62),
  (12, 15), (12, 30), (12, 31), (12, 46), (12, 47), (12, 61), (12, 62), (13, 63), (14, 63), (28, 63), (29, 63), (44, 63),
  (45, 63), (60, 63), (12, 63)]
def dictW : Nat → Nat
  | 0 => 0xa000a00000000000a0008000a0008000a0000000a00000008000800080008000500050005000500030003000300030000000f0000000f00000000000f000f000
  | 1 => 0xe000e00000000000e000a000e000a000e0000000e0000000c000c000c000c000c000c00000000000c0000000c0000000a000a000a000a000a000a00080008000
  | 2 => 0xf000c00000000000f000a000f000a000f0008000f0008000f0000000f0000000f0000000c0000000f000000000000000e000e000e000e000e000e000a000a000
  | 3 => 0xf000f000f0000000f000f000c000c000f000f000c0000000f000f000a000a000f000f00080008000f000f00000000000f000c000f000c000f000c000f0000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd6ff93dfbfffc6cff9c7c7ff07f
  | 1 => 0x200060010001802000300000000
  | 2 => 0xa401b09000300
  | 3 => 0x20006005200d84200030010000e
  | 4 => 0x40018008003000ac01b79480361
  | 5 => 0x4001800da03dc53006382600c70
  | 6 => 0x7001f00e003e0138063f2600c70
  | 7 => 0x7c01fe0e403e39c007c03c80fe1
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x95138008190000c8c58007037
  | 1 => 0xff60e81fed5d8ffd23307f95123
  | 2 => 0xffb1311ff1a0d3fdabb1ffb5763
  | 3 => 0xfff1f91ffdfddfff373a7fdf9bf
  | 4 => 0xffcdce9ff83903fffffffffdfeb
  | 5 => 0xfff1f91ffdfddfffbfbbffe6e74
  | 6 => 0xfffbfd7ffe3f23fffffffffeffc
  | 7 => 0xfffdff9ffffffffff7fe7ffdfeb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xd52244ed1894d35894bd1894d4d894fc9894f51694d51cc4d520c4d51894d51864d65494a3d894d61894d55894d59854dd1894d51884e51874
  | 4, 0 => 0xa31204d51892aea8c48975462d2a0d31214d524c4aeb3462579aa312baa4589506a8c4a6a8c4817faa312a0d51224d518922ea8c49d7daa312baa31495d51890a835460d356a312baa31235
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf5b7d720e5427685e05822bdd04d13c1b9e7a81eb36b3301aaeaa81c9a028634906d6dbe7f9474337c32b8f177868c767385c84663cbff1e43a4e7301a22a1360ec81fbc09049da007633a84
  | 4, 0 => 0xfd14646ef916f9e8f7f68aa9d5b4c84ecb672cf9b7428af79d722e2a9ccc75e8900a1d2d7f9474337ec4c94d769d33196b6b5a2969f68b7d6404ca856305e9605f63b4fc4496def6140667c011f8fa550c2f9497
  | 5, 0 => 0x7f947433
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
  ⟨dom, goal, roots, pairs, 32, 5, 64, widthAt, 1, 32, 0,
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xff00000000000000
def goal : Nat := 0xe800000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62), (56, 59), (56, 61), (56, 62), (57, 63), (58, 63), (60, 63),
  (56, 63)]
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
end Restriction1
namespace Restriction2
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xe8000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686479671623680, 29, 61)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xe800c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xe800c800c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (13, 15), (14, 15), (14, 30), (14, 46), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61),
  (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62),
  (8, 11), (8, 15), (8, 27), (8, 30), (8, 31), (8, 43), (8, 46), (8, 47), (8, 59), (8, 61), (8, 62), (9, 63),
  (10, 63), (13, 63), (14, 63), (25, 63), (26, 63), (28, 63), (29, 63), (41, 63), (42, 63), (44, 63), (45, 63), (57, 63),
  (58, 63), (60, 63), (8, 63)]
def dictW : Nat → Nat
  | 0 => 0x33003300ff00ff0033003300330033003300000033000000220022002200220011001100110011000000ff00ff00ff000000ff000000ff0000000000ff00ff00
  | 1 => 0x7700770077007700770000007700000070007000700070005500ff005500ff005500550055005500550055000000000044004400440044003300ff0000000000
  | 2 => 0xbb00bb00bb00bb00aa00aa00aa00aa00aa00aa0000000000aa00880088008800aa000000aa000000aa0000000000000088008800880088008800000088000000
  | 3 => 0xe000e00000000000e000c000e000c000e0000000e0000000dd00dd00dd00dd00cc00cc00cc00cc00cc00cc0000000000cc000000cc000000cc00000000000000
  | 4 => 0xee00ee00cc00cc00ee00ee0000000000ee00cc00ee00cc00ee00aa00ee00aa00ee000000ee000000ee000000cc000000e000e000e000e000e000e000c000c000
  | 5 => 0xff00aa00aa00aa00ff008800ff008800ff000000ff000000ff00000000000000f000f000f000f000f000c000f0000000f000c000c000c000ee00ee00ee00ee00
  | 6 => 0xff00ff0088008800ff00ff0000000000ff00cc00ff000000ff00cc00cc00cc00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xc440fff8104011fffffc0ffffe3c3fff81f81fc07ffff000fff
  | 1 => 0xddfffff9f3fffbbabfff3e79154340006607200cca8000f1c45
  | 2 => 0xe66afffe1c774cc00003c3800088a8001830dd2f80000cff000
  | 3 => 0xffffffffffffee1e0003f03f0133300061c71e77b7ffff3f3bf
  | 4 => 0x109000018188020000003000000000000000000000000000000
  | 5 => 0xddd5fff9f3c8a332a0003c711464000007880008000000c0000
  | 6 => 0x222a00060c3744400000c180008080001800c01000000300000
  | 7 => 0x80000006000001100000030e002000000060073357fff0e3ba
  | 8 => 0x30b0000781b806040000f0060022300001861e0404000030038
  | 9 => 0x3b2a0007ee3747600000fdc000cae8001e36fd1cda8003f1dc5
  | 10 => 0x4ccc001871c78818000300380100200060001c1ddf8003f7dff
  | 11 => 0x7995001fe388ae1e0003f03f01c3c0007e07e03800000fc0000
  | 12 => 0x7f00001ffe000fe00003ffc001cbc0007e37e03915000fc61ba
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fc07dffc00007180f817800001f0007df
  | 1 => 0x43e941fbe000080128200000010025040000002004a0800
  | 2 => 0x891418660000110283008000022450619800002e04bf820
  | 3 => 0xc91d596600001823a82c4000032475659800004eba1f33f
  | 4 => 0xffff628bc1981fffec01782003fffcdb8a9a67ffff9141404c0
  | 5 => 0xffff76ebe799ffffeedd7cf33ffffdd02f9c007fffbb75f3ccf
  | 6 => 0xffffbff6befffffff782d7c083fffe8e5a03e87fffd00b40000
  | 7 => 0xffffd81d79041ffffb6baf3cf3ffff0c7507887fffdffb5f7ff
  | 8 => 0xffffe39fc1fa1ffffc73f83f43ffff6d75e79e7fffedaebcf3c
  | 9 => 0xffffffffffffffffff83ffe083fffffffffffffffffbfff3fdf
  | 10 => 0xffffdb5d79e79ffffb63af3cc3ffff6d75e79e7ffffffffffff
  | 11 => 0xfffff6ffe799fffffefffcff7fffff8e7f07e87ffff00fe0800
  | 12 => 0xfffffeffff9dffffff83ffe083fffffe7ffff87ffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x1f7513
  | 3, 0 => 0xae68d14ca175147dd6d64b668514cad7914ced8514
  | 4, 0 => 0x32b616d15cad8564573bab6d65cadae74572a9b6965cada214572b606d65b6ba264572ae46d35cab8db4572b696d65cadadb5173b6ba115032b614532c2b6565b6b6d621728e16d65ae68db5972ae26d65cad6d6357285d6d65cab9595972adb58e5
  | 5, 0 => 0xcadadb5846cafb6b6d66cadae66d66032ad61815cadadb5836cadadb5d66cadadb5826cadadb58c6cedadb5916032b6b2c65cb1adb6966032b6ba115cb0b6b6d6602b6d60405caba236d66cadadb6166cadadb5906b6cadb696602dadb2c05cadadb5516032ae36d65cadadb5926cadadb5856cadadc6d66cadadb58f6cadae46d66cadae86d16cadae76d66cadae85916b6b6da5956cadadb58a6cadadb5896
  | 5, 1 => 0xcada216d66cadadb5876032b616d65
  | 6, 0 => 0x32b6b5865cadae86d66cadadb58b6cadadb6966cadadb5866cadadb5916032adb5815032b6b6cb5cadadb5936cadb2b6d66
  | 7, 0 => 0x32b6b6d65
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x21f3653b
  | 3, 0 => 0xb2f2beb5a3bb271497d2e9305253e6925225c9a139c256ee
  | 4, 0 => 0xf90a8951f3ba7c3ed1e51f359c9de1b9827a04ee7869debc726303166ddd3ce55e93fcb959a9617456044995557b691a554bad4152439aec386c2f983540319c335ee48128d242aa2266670b1cc47161199aab09188dc31b1519ae52
  | 5, 0 => 0xee4962b1d0fa8e11c8231ee1c57a8813be8db52aa48a4edba24408d08bcd838d82c3251c7bc7a9367bc1a29e776339286f11afa96dd7fd5e6dccf13f6b08e6d55fa7ae9a4ee83ad449ecf19b3981f434352935172c75557328ed7d3728c1f7042782e07620104bf71f02b5a119e2971e16514aa81493dfa4127d65ae0f43d29106f3677406838cbd0269233d
  | 6, 0 => 0xf4f02c6be3ac7534d91e95f4b36757e29bb71ad08fe47d266ada0dc937a7b4a22fbb9926263be06a
  | 7, 0 => 0xbd863164
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x75fc906371620c7c36ffde153676fd9a
  | 4, 0 => 0xc01256d3bd863164b6929e17b362ba6cb20d0f57ae4a5aa85cc004ec581c566956f89325554fd27f4c047b55436988873e0ded772ffc2c6028c1f704182e735a16db48fe0efdbd8c0889844d087e74f60544db02
  | 5, 0 => 0xf9427f04f5344828e696c8abd91e95f4d5c2b4add57a4653d54a6bd3cdfbda5eca782c34c717eb15c2440ae8bd863164aafce80ca7e848aea504ed669d091ce59cf11c0c9bb71ad09947a4068fb349498facbf79846a6ee87e6908427cc71a6977f6d6e075a8bf4173db290272e2379269bec2e56953f305617d7ba654e8cff953694d3451ad069e4e23eaf04a2151c8416c159e3708b7193673adde35e847da3150b81f308db8362b315d4d2aa11034285b924027073aae206f76c416efbe0813a6857f0ce643470b7b2ec308f4b60e073774ea0596a0d7031bfa910072ab3f
  | 6, 0 => 0xf575fb24ef9d3fa7bd863164b5af5e3b9947a4065842c4724a1161e43a28f92836b5e3611a233d3e12ff09ea11b1d30c0df16c140b269b23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x208804010831480a1062900c00c5201
  | 4, 0 => 0xc010200000000000000088220100000000028608240000314408822010000000002000000000031440400000008000000284880401081048000000000000000028408240041100800006008080000001
  | 5, 0 => 0x32040000200800000210000000004001004000000000000411000010020000000000000000100000000000000040010040000000010000000100014200000184000000001000000010000c200000000040020880000000020000000200100400000108000000001000042000000000800000010008410000000002000000000062080000021000000000400200400000308000006100000000020000000000000008004010000004200000184000040080000c810000188200000000040000000000000000000000200028400000000000000001
  | 6, 0 => 0x10000000000000000000000080000000000000000000000000000000000000080000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 23
  | 5 => 35
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 4
  | 4 => 21
  | 5 => 56
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 52, 6, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 52 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 52 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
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
private theorem z4_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
  · exact fun i hi => z2 i (Nat.zero_le i) hi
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000c000c000c000e000c000c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221622894147016390082560, 14, 78)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00000000000000ff00000000000000
def goal : Nat := 0xea00000000000000e800000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 57, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000c8000000e8000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 29, 61)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00c80000000000e800c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f00000f0f000000000000000000000
def goal : Nat := 0xe0a00000c08000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (85, 87), (85, 117), (86, 87), (86, 94), (92, 94), (93, 95), (93, 125), (116, 117), (118, 119), (118, 126), (124, 125), (124, 126),
  (84, 87), (84, 94), (84, 95), (84, 117), (84, 119), (84, 125), (84, 126), (85, 127), (86, 127), (92, 127), (93, 127), (116, 127),
  (118, 127), (124, 127), (84, 127)]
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
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0a0c080c080c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320260870308994712681591341082172456960, 101, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00c800c800c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00c800c800c800e800c800c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (13, 15), (14, 15), (14, 30), (14, 46), (14, 78), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31),
  (29, 61), (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (57, 59), (57, 61), (57, 121), (58, 59), (58, 62),
  (60, 61), (60, 62), (73, 75), (74, 75), (74, 78), (76, 78), (77, 79), (89, 91), (89, 121), (90, 91), (90, 94), (92, 94),
  (93, 95), (93, 125), (105, 107), (105, 121), (106, 107), (106, 110), (108, 110), (109, 111), (109, 125), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (8, 11), (8, 15), (8, 27), (8, 30), (8, 31), (8, 43), (8, 46), (8, 47), (8, 59), (8, 61),
  (8, 62), (8, 75), (8, 78), (8, 79), (8, 91), (8, 94), (8, 95), (8, 107), (8, 110), (8, 111), (8, 121), (8, 123),
  (8, 125), (8, 126), (9, 127), (10, 127), (13, 127), (14, 127), (25, 127), (26, 127), (28, 127), (29, 127), (41, 127), (42, 127),
  (44, 127), (45, 127), (57, 127), (58, 127), (60, 127), (73, 127), (74, 127), (76, 127), (77, 127), (89, 127), (90, 127), (92, 127),
  (93, 127), (105, 127), (106, 127), (108, 127), (109, 127), (120, 127), (122, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x550055005500000055005500550000003300ff00ff0000003300ff00ff000000330033003300000033003300330000000000ff00ff0000000000ff00ff000000000000000000770077007700770000000000000000005f005f005f005f00000000000000000033003300ff00ff0000000000000000000f000f00ff00ff00
  | 1 => 0xff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff0000000000ff003300ff000000ff003300ff000000ff000000ff000000ff000000ff000000f000f000f0000000f000f000f0000000cc00cc00cc000000cc00cc00cc000000aa00aa00aa000000aa00aa00aa0000005500ff00ff0000005500ff00ff00
  | 2 => 0xf000f005f005f000f000f005f005f000f000f003f003f000f000f003f003f000f000f000f00ff000f000f000f00ff000f000f000f000f000f000f000f000f000c00cc000c00cc000c00cc000c00cc000a00aa000a00aa000a00aa000a00aa000500550005005500050055000500550003000300330033000300030033003300
  | 3 => 0x1100110011001100110011001100110011000000110000001100000011000000100010001000100010001000100010000f00ff00ff00ff000f00ff00ff00ff000f00ff000f00ff000f00ff000f00ff000f00ff00000000000f00ff00000000000f003f000f003f000f003f000f003f000f000f00ff00ff000f000f00ff00ff00
  | 4 => 0x200020002000200020002000200020001f001f001f001f001f001f001f001f0015001500150015001500150015001500130013001300130013001300130013001100ff001100ff001100ff001100ff001100550011005500110055001100550011001100ff00ff0011001100ff00ff0011001100330033001100110033003300
  | 5 => 0x30003000f000f00030003000f000f00030003000300030003000300030003000300000003000000030000000300000002a002a00aa00aa002a002a00aa00aa002a002a002a002a002a002a002a002a002200aa002200aa002200aa002200aa002200220022002200220022002200220022002200000000002200220000000000
  | 6 => 0x3300330033003300330033003300330033003300330000003300330033000000330033000000000033003300000000003300220033002200330022003300220033000000ff00000033000000ff000000330000007700000033000000770000003300000033000000330000003300000033000000000000003300000000000000
  | 7 => 0x3300ff00ff00ff003300ff00ff00ff003300ff003300ff003300ff003300ff003300ff00000000003300ff000000000033003300ff00ff0033003300ff00ff0033003300ff00ff00000000000000000033003300cc00cc0033003300cc00cc0033003300770077003300330077007700330033003300ff00330033003300ff00
  | 8 => 0x44004400cc00cc0044004400cc00cc004400440044004400440044004400440044000000440000004400000044000000400040004000400040004000400040003f00ff003f00ff003f00ff003f00ff003f00ff00000000003f00ff00000000003f003f003f003f003f003f003f003f003f003f00000000003f003f0000000000
  | 9 => 0x5500440055004400550044005500440055000000ff00000055000000ff000000550000005500000055000000550000005500000000000000550000000000000050005000f000f00050005000f000f00050005000500050005000500050005000500000005000000050000000500000004c004c004c004c004c004c004c004c00
  | 10 => 0x55005500ff00ff0055005500ff00ff0055005500aa00aa0055005500aa00aa0055005500770077005500550077007700550055005500ff00550055005500ff0055005500550055005500550055005500550055005500000055005500550000005500550044004400550055004400440055005500000000005500550000000000
  | 11 => 0x70007000700070007000700070007000660066006600660066006600660066005f005f00ff00ff005f005f00ff00ff005f005f005f005f005f005f005f005f005f0000005f0000005f0000005f0000005500ff00ff00ff005500ff00ff00ff005500ff005500ff005500ff005500ff005500aa005500aa005500aa005500aa00
  | 12 => 0x7f0000007f0000007f0000007f0000007700ff007700ff007700ff007700ff007700ff00000000007700ff00000000007700770077007700770077007700770077007700770077000000000000000000770077000000000077007700000000007700000077000000770000007700000070007000f000f00070007000f000f000
  | 13 => 0x880088008800880088008800880088008800880088000000880088008800000088008800000000008800880000000000880000008800000088000000880000008800000000000000880000000000000080008000800080008000800080008000800000008000000080000000800000007f007f007f007f007f007f007f007f00
  | 14 => 0xa0008000a0008000a0008000a0008000a0000000a0000000a0000000a0000000a000000000000000a000000000000000990099009900990099009900990099008f008f008f008f008f008f008f008f008800aa008800aa008800aa008800aa0088008800ff00ff0088008800ff00ff0088008800cc00cc0088008800cc00cc00
  | 15 => 0xaa00000000000000aa00000000000000a800a80088008800a800a80088008800a000ff00a000ff00a000ff00a000ff00a000a000f000f000a000a000f000f000a000a000a000a000a000a000a000a000a000a000a0000000a000a000a0000000a000a00080008000a000a00080008000a000a00000000000a000a00000000000
  | 16 => 0xaa00aa0000000000aa00aa0000000000aa008800aa008800aa008800aa008800aa00880088008800aa00880088008800aa00880000000000aa00880000000000aa000000ff00ff00aa000000ff00ff00aa000000ff000000aa000000ff000000aa000000aa000000aa000000aa000000aa00000088000000aa00000088000000
  | 17 => 0xaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a0000000a0000000aa00aa00aa00aa008800880000000000aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa0088008800aa00aa0088008800
  | 18 => 0xb300b300b300b300b300b300b300b300b000b000b000b000b000b000b000b000af00af00ff00ff00af00af00ff00ff00af000000ff000000af000000ff000000aa00ff00ff00ff00aa00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff0000000000aa00ff0000000000aa00bb00bb00bb00aa00bb00bb00bb00
  | 19 => 0xbf00bf00bf00bf00bf00bf00bf00bf00bb00bb00ff00ff00bb00bb00ff00ff00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00aa00aa00bb00bb00aa00aa00bb003300bb003300bb003300bb003300bb000000ff000000bb000000ff000000bb000000bb000000bb000000bb000000ba00ba00ba00ba00ba00ba00ba00ba00
  | 20 => 0xc000c000ff00ff00c000c000ff00ff00c000c000f000f000c000c000f000f000c000c000c000c000c000c000c000c000c000c000c0000000c000c000c0000000c000c00080008000c000c00080008000c000c00000000000c000c00000000000c0000000c0000000c0000000c0000000c000000000000000c000000000000000
  | 21 => 0xcc008800cc008800cc008800cc008800cc00880088008800cc00880088008800cc000000ff00ff00cc000000ff00ff00cc000000cc000000cc000000cc000000cc00000088000000cc00000088000000cc00000000000000cc00000000000000c800c800c800c800c800c800c800c800c800c80088008800c800c80088008800
  | 22 => 0xcc00ff0000000000cc00ff0000000000cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00c000c00000000000cc00cc00cc00cc008000800080008000cc00cc00cc000000cc00cc00cc000000cc00cc0088008800cc00cc0088008800cc00cc0000000000cc00cc0000000000
  | 23 => 0xdd00dd0000000000dd00dd0000000000dc00dc00dc00dc00dc00dc00dc00dc00d500d500d500d500d500d500d500d500d000d000d000d000d000d000d000d000cf00ff00cf00ff00cf00ff00cf00ff00cc00ff00ff00ff00cc00ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff00cc00ff000000ff00
  | 24 => 0xe000c000e000c000e000c000e000c000e000c000c000c000e000c000c000c000e0000000e0000000e0000000e0000000df00df00df00df00df00df00df00df00dd00dd00ff00ff00dd00dd00ff00ff00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00cc00cc00dd00dd00cc00cc00dd00dd0055005500dd00dd0055005500
  | 25 => 0xea000000c0000000ea000000c0000000e800e800e800e800e800e800e800e800e000e000f000f000e000e000f000f000e000e000e000e000e000e000e000e000e000e000e000c000e000e000e000c000e000e000c000c000e000e000c000c000e000e000a000a000e000e000a000a000e000e00000000000e000e00000000000
  | 26 => 0xea00ea00c000c000ea00ea00c000c000ea00ea00aa00aa00ea00ea00aa00aa00ea00ea0088008800ea00ea0088008800ea00ea0000000000ea00ea0000000000ea00c000ea00c000ea00c000ea00c000ea00aa00ea00aa00ea00aa00ea00aa00ea00aa00aa00aa00ea00aa00aa00aa00ea000000ea000000ea000000ea000000
  | 27 => 0xec00ec00a000a000ec00ec00a000a000ec00ec0000000000ec00ec0000000000ec00cc00ec00cc00ec00cc00ec00cc00ec00cc00cc00cc00ec00cc00cc00cc00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00a000a000a000a000ea00ea00ea00ea000000000000000000ea00ea00ea00aa00ea00ea00ea00aa00
  | 28 => 0xee00aa0000000000ee00aa0000000000ee008800ee008800ee008800ee008800ee000000ff000000ee000000ff000000ee000000ee000000ee000000ee000000ee000000cc000000ee000000cc000000ee00000000000000ee00000000000000ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00cc00cc00ec00ec00cc00cc00
  | 29 => 0xee00cc00ee00cc00e0000000e0000000ee00cc00ee00cc000000000000000000ee00cc00cc00cc00ee00cc00cc00cc00ee00cc00cc000000ee00cc00cc000000ee00cc0000000000ee00cc0000000000ee00aa00ee00aa00ee00aa00ee00aa00ee00aa00cc000000ee00aa00cc000000ee00aa00aa00aa00ee00aa00aa00aa00
  | 30 => 0xee00ee00ee000000ee00ee00ee000000ee00ee00cc00cc00ee00ee00cc00cc00ee00ee00cc00cc000000000000000000ee00ee00cc000000ee00ee00cc000000ee00ee00aa00aa00ee00ee00aa00aa00ee00ee0088008800ee00ee0088008800ee00ee0000000000ee00ee0000000000ee00cc00ee00cc00ee00cc00ee00cc00
  | 31 => 0xf000000000000000f000000000000000ee00ff00ee00ff00ee00ff00ee00ff00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00e0000000e0000000ee00ee00ee00ee008800880088008800ee00ee00ee00ee000000000000000000ee00ee00ee00cc00ee00ee00ee00cc00ee00ee00ee00aa00ee00ee00ee00aa00
  | 32 => 0xf000a000f000a000f000a000f000a000f000a000a000a000f000a000a000a000f000a00000000000f000a00000000000f0005000f0005000f0005000f0005000f000500050005000f000500050005000f0000000ff00ff00f0000000ff00ff00f0000000f0000000f0000000f0000000f0000000c0000000f0000000c0000000
  | 33 => 0xf000f00050005000f000f00050005000f000f00000000000f000f00000000000f000e000f000e000f000e000f000e000f000e000e000e000f000e000e000e000f000e000c000c000f000e000c000c000f000c000f000c000f000c000f000c000f000c000c000c000f000c000c000c000f000c00000000000f000c00000000000
  | 34 => 0xf000f000f000f000f000f000f000f000f000f000f000f000c0000000c0000000f000f000f000f0008000800080008000f000f000f000f0000000000000000000f000f000f0000000f000f000f0000000f000f000e000e000f000f000e000e000f000f000c000c000f000f000c000c000f000f000a000a000f000f000a000a000
  | 35 => 0xf800f800f800f800f800f800f800f800f800f800f000f000f800f800f000f000f800f80088008800f800f80088008800f800f000f800f000f800f000f800f000f8008800f8008800f8008800f8008800f5005500f5005500f5005500f5005500f3003300f3003300f3003300f3003300f100f100f100f100f100f100f100f100
  | 36 => 0xfa00f800fa00f800fa00f800fa00f800fa00f000aa000000fa00f000aa000000fa00ea00fa00ea00fa00ea00fa00ea00fa00aa00fa00aa00fa00aa00fa00aa00fa00aa00aa00aa00fa00aa00aa00aa00fa00aa0000000000fa00aa0000000000fa008800fa008800fa008800fa008800fa000000ea000000fa000000ea000000
  | 37 => 0xfc00cc00fc00cc00fc00cc00fc00cc00fc00cc00f0000000fc00cc00f0000000fc00cc00cc00cc00fc00cc00cc00cc00fc000000cc000000fc000000cc000000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00aa00fa00fa00fa00aa00fa00fa00ea00ea00fa00fa00ea00ea00fa00fa00aa00aa00fa00fa00aa00aa00
  | 38 => 0xff000000aa000000ff000000aa000000ff00000055000000ff00000055000000ff00000000000000ff00000000000000fe00fe00ee00ee00fe00fe00ee00ee00fe000000ee000000fe000000ee000000fc00fc00fc00cc00fc00fc00fc00cc00fc00fc00cc00cc00fc00fc00cc00cc00fc00ec00fc00ec00fc00ec00fc00ec00
  | 39 => 0xff001100ff001100ff001100ff001100ff000000ff000000ff000000ff000000ff000000ff000000cc00000000000000ff000000ff000000a0000000a0000000ff000000ee000000ff000000ee000000ff000000e0000000ff000000e0000000ff000000cc000000ff000000cc000000ff000000c0000000ff000000c0000000
  | 40 => 0xff008000ff008000ff008000ff008000ff005500ff005500ff005500ff005500ff005500ff000000ff005500ff000000ff00550055005500ff00550055005500ff00550055000000ff00550055000000ff00550000000000ff00550000000000ff003300ff003300ff003300ff003300ff00330033003300ff00330033003300
  | 41 => 0xff00aa00aa00aa00ff00aa00aa00aa00ff00aa0000000000ff00aa0000000000ff00a000ff00a000ff00a000ff00a000ff00a000a000a000ff00a000a000a000ff008800ff008800ff008800ff008800ff008800ff000000ff008800ff000000ff008800cc008800ff008800cc008800ff00880088008800ff00880088008800
  | 42 => 0xff00c000ff000000ff00c000ff000000ff00c000c000c000ff00c000c000c000ff00c000c0000000ff00c000c0000000ff00c00000000000ff00c00000000000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff008800ff00aa00ff008800ff00aa00ff000000ff00aa00ff000000ff00aa00cc008800ff00aa00cc008800
  | 43 => 0xff00cc00cc00cc00ff00cc00cc00cc00ff00cc00cc00cc00f000c000c0000000ff00cc00cc00cc00f000c00000000000ff00cc00cc00cc000000000000000000ff00cc00cc000000ff00cc00cc000000ff00cc00aa008800ff00cc00aa008800ff00cc0000000000ff00cc0000000000ff00c000ff00c000ff00c000ff00c000
  | 44 => 0xff00ee00aa00aa00ff00ee00aa00aa00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00c000ff000000ff00cc00ff00cc00f000c00000000000ff00cc00ff008800ff00cc00ff008800ff00cc00ff000000ff00cc00ff000000ff00cc00f0000000ff00cc00f0000000ff00cc00ee00cc00ff00cc00ee00cc00
  | 45 => 0xff00ff000000ff00ff00ff000000ff00ff00ff0000000000ff00ff0000000000ff00ff0000000000f000000000000000ff00ff00000000008800880000000000ff00f000ff000000ff00f000ff000000ff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ee00ee00ff00ee00ee00ee00ff00ee00cc00cc00ff00ee00cc00cc00
  | 46 => 0xff00ff00a000a000ff00ff00a000a000ff00ff0088008800ff00ff0088008800ff00ff0088000000ff00ff0088000000ff00ff0080008000ff00ff0080008000ff00ff0055005500ff00ff0055005500ff00ff0055000000ff00ff0055000000ff00ff0033003300ff00ff0033003300ff00ff0011001100ff00ff0011001100
  | 47 => 0xff00ff00cc00cc00ff00ff0080008000ff00ff00cc00cc00a000a00080008000ff00ff00cc008800ff00ff00cc008800ff00ff00cc000000ff00ff00cc000000ff00ff00c000c000ff00ff00c000c000ff00ff00c0000000ff00ff00c0000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa000000ff00ff00aa000000
  | 48 => 0xff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00f000c000ff00ff00f000c000ff00ff00f0000000ff00ff00f0000000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00ee000000ff00ff00ee000000ff00ff00e000e000ff00ff00e000e000ff00ff00cc00cc00ff00ff00cc00cc00
  | 49 => 0xff00ff00ff00ff008800880088008800ff00ff00ff00ff008800880000000000ff00ff00ff00ff008800000088000000ff00ff00ff00ff008000800080008000ff00ff00ff00ff005500550000000000ff00ff00ff00ff005500000055000000ff00ff00ff00ff003000300030003000ff00ff00ff00ff001100110011001100
  | 50 => 0xff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00cc00000000000000ff00ff00ff00ff00c000c00000000000ff00ff00ff00ff00c0000000c0000000ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff00a000a00000000000ff00ff00ff00ff00a0008000a0008000ff00ff00ff00ff00a0000000a0000000
  | 51 => 0xff00ff00ff00ff00f0000000c0000000ff00ff00ff00ff00f000000000000000ff00ff00ff00ff00e000e00000000000ff00ff00ff00ff00e0000000e0000000ff00ff00ff00ff00cc00cc00cc000000ff00ff00ff00ff00cc00cc0088008800ff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00cc008800cc008800
  | 52 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f0000000ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00f000a000f000a000ff00ff00ff00ff00f0000000f0000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000fffffffffe000001ffffffc000777bffffff000000fe79fee0002effffffff80000067e7fff0000cffffffffc000000f8ffff
  | 1 => 0x86660cd5fffffe03871c00e3bd46ff8dffffffff073fff01cfffe37746eaffffff839f3c80e790b01fe03fffffffc003ffc001fff
  | 2 => 0xccc19980000000e1c30038e3e0111022a00000000c1860030de826644ca800000031e3880c710b0dfe1bfffffffc073ffc01dfff
  | 3 => 0x8fff1ffffffffe0ffffe03ffff87f80ff000000007ffe001ffe023f7c7efffffff83ff3f80ff9ff1e1e3c3ffffffc1fc07c07e07f
  | 4 => 0x2222445400000061830c6061bd048c99150000000630710f88216d8993157fffff9ce0c718386f523ba4757fffffc20f9e4383c85
  | 5 => 0xb37766f7fffffe71e7de7c73fdd9ffb3f7ffffff38ffff3e3fe1eccfd99fffffff9c78ff9f1c7ff6666cccffffffce3c79cf8e383
  | 6 => 0xbf3f7e7ffffffe7fe3fe7ff1ff9f803f000000003ff0003ff8002fcfdf9bffffff9ff8ff9ffc70f67fecffffffffce3fffcf8ffff
  | 7 => 0xd4448881ffffff92041180820028204040000000c80200c001001111222000000060810460208017ffefffffffffcfffffcffffff
  | 8 => 0xdf4f9e9fffffff9fe43f83f23feb23464affffffc9c20ec0711eb53fe27fffffffe487ffe023fffa9bb1357ffffff2439e7011c85
  | 9 => 0x88811080000000c1820030c027bbbf773fffffff9f3effe79e0fd99b3317ffffffce1c77838e05aaab5547ffffff24c9a7392481
  | 10 => 0x999332a0000000c78e21f1c4284cc9995000000063c710f8e2142664cca800000031e3887c710a1200640000000018c0003e2000
  | 11 => 0x4ccc99980000018e1c31838e3e26664cc4000000c70e18c1c7011030206000000060070060038001332665400000018f1c43e3885
  | 12 => 0x50f0a1e0000001901fc19c0fc0287850f0000000c80fe0ce07e0143428680000006407306703900a0014000000003200003380000
  | 13 => 0xddddbbabffffff9e7cf39f9e42aee85dd0000000cf3e60cfcf2017402e8000000067980067e4000b3b3675400000338f9c73e3c85
  | 14 => 0x5dff00000000019e7ffe0000002e915d2a000000cf3186cfc8deb77feeffffffffe79fffe7e7fffbbbf777fffffff3cf9ff3f3cff
  | 15 => 0xdfffbfffffffff9fffff9fffffefefdfdfffffffcffe7fcfff3fd7c02f8000000067f80067fc001bbff77ffffffff3cffff3f3fff
  | 16 => 0xffffffffffffffffffffffffffbf807f00000000fff000fff8003ffffffbfffffffffffffffff0efe01fc00000003ffc003ffe000
  | 17 => 0x2222445400000061830c6061bd1111222a00000030c1863030de880810100000001800c0180060000000020000000000000000078
  | 18 => 0x44cc8998000001821c31808e3e22224448000000c10208c0411e101020200000006001006000800444488a8000000c30618c0c37a
  | 19 => 0x7262c4d4000001f1870de063bd387860f0000000f80fe0f007e01c1830300000007c01c07800e00e0018000000003e00003c00000
  | 20 => 0xf666ccd5fffffff3871de0e3bd3b306660000000f9c380f071c01d88b3150000007ce0c378386f4ec019800000003e70003c1c000
  | 21 => 0xf6ffcdfffffffff39fffe0efffbb4ce695000000f9cc71f076217dbff37ffffffffce7fff83bfffecdf99bfffffffe70e7fc1c77f
  | 22 => 0x7070e0e0000001f007c1fc03c07fffeffffffffffffffff1ffffffdbf7b7fffffffff9cff8fcefef2d3a594000003f8ce47c62705
  | 23 => 0x4ccc99980000018e1c31838e3e15ddbbbf00000036fdf73fbefffdfffbfffffffffcffffff3ffffeeefddefffffffe7cfbff9e7fb
  | 24 => 0x7fff0000000001fffffe0000003f807f00000000fff000fff8001c3c38780000007c07f07f03f00999933300000031c3863071c7c
  | 25 => 0x70f0e1e0000001f01fc1fc0fc07fffffffffffffffffffffffffdfc03f800000007ff8007ffc001ffffffffffffffffffffffffff
  | 26 => 0x1ffffffffffffffffffffffffff
  | 27 => 0x0
  | 28 => 0xb3336667fffffe71e3ce7c71c184848905000000063011018801603fc07fffffff8007ff8003ffe004400a800000000061800037a
  | 29 => 0x800100000000001800000c0000400080000000000c00000600000000000000000000000000001a8891103ffffff240823010400
  | 30 => 0x88811080000000c1820030c0204400880000000060c000186000200040000000003000000c000010002000000000180000060000
  | 31 => 0x20000000000000001c00000400080000000006000001800023e3c7c7ffffff83fe0f80ff0fe11982330000000183860061c7c
  | 32 => 0x80ff21fffffffe001ffe1c0fff807810f0000000000fe00e07e000240848000000000630070310000004000000000000000380000
  | 33 => 0x90032000000000c60001f100000481090000000000c600e062000000800000000000000070000000004000000000000000380000
  | 34 => 0x99900000000000c78e200000004cc8000000000063c7100000002640cc8000000031e3007c71001200640000000018c0003e2000
  | 35 => 0x89ff33fffffffe0c7ffe1f1fff84ff8000000000063fff00000002664cca800000031e3887c710a1332020000000018f1c4001800
  | 36 => 0x8fff3ffffffffe0ffffe1fffffc7cf9f9fffffff07fc7f0ffe3fc3c00f8000000003f80007fc0011bba7757fffffc1cf9e43f3c85
  | 37 => 0xddddbbabffffff9e7cf39f9e42a6664cc4000000c70e18c1c7012effddffffffff9f7fff9fdfffe61e0c3c0000000e03f80f81f80
  | 38 => 0xddddbbabffffff9e7cf39f9e42a87850f0000000c80fe0ce07e01434286800000064073067039009bbb77540000031cf9e73f3c85
  | 39 => 0xffffffefffffffffffffffffc3eeffddffffffffcf3fffcfcffff7776eeaffffffe79f3ce7e790abb3376540000033cf1c73f3885
  | 40 => 0x0
  | 41 => 0x80ff01fffffffe001ffe000fff806600cc000000000e1800071f0000000400000000000000000f000000000000000000000000000
  | 42 => 0x20004000000000600000600000100020000000003000003000000000000400000000000000000f000000000000000000000000000
  | 43 => 0x2020404000000060030060018010002000000000300000300000283fd07fffffff9807ff9803ffe40408080000000c00600c00300
  | 44 => 0x2222000000000061830c0000001110222000000030c1803030c008801100000000186000181800044008800000000c30000c0c000
  | 45 => 0x2f005e000000006fe00063f000517fa2ffffffff30cfff3037ffc88891150000001860c318186f444440000000000c30618000000
  | 46 => 0xbf3f7e7ffffffe7fe3fe7ff1ffd7ffafffffffff37ffff31ffffebcbd797ffffff9bf8cf98fc6ff5e1ebc3ffffffcdfc07cc7e07f
  | 47 => 0x7600cc00000001f38001e0e0003333666a000000f1c38ef071debd99b3357ffffffce1c77838ef488891120000003040823010478
  | 48 => 0xf6ffcdfffffffff39fffe0effffb33666afffffff9c38ef071de9d88b3150000007ce0c378386f5eccd99abffffffe70e3bc1c77a
  | 49 => 0x800110000000001800000c3c0000000800000000000000001e002000400000000006000003001eeefddefffffffe7cfbff9e7fb
  | 50 => 0x88011100000000c1800030c3c0400080800000006000001801e0222044200000003060800c300810002000000000180000060000
  | 51 => 0x20000000000000001c00000444088c000000060c1001861f0233046600000003070c00c38f81110223000000018304006187c
  | 52 => 0x9021300000000018c01c0c7c04cc9995000000063c710f8e2142664cca800000031e3887c710a01204240000000003180381880
  | 53 => 0x90032100000000c60001f103c04cc9995000000063c710f8e2142400c8000000003180007c40001200640000000018c0003e2000
  | 54 => 0x999333a0000000c78e21f1c7e84cc8884000000063c7101860102664000000000031e3880000001332665400000018f1c43e3885
  | 55 => 0x2a8855080000006d9820636c0215002a0000000036c00031b00008a891550000001866c3181b6f4444488a8000000c30618c0c37a
  | 56 => 0x202060400000006003007c0180100030000000003000003e00000aaa95570000001b66cb18db6fc5444a8a8000000db0618c6c37a
  | 57 => 0x290072000000006c60007f1000105830b0000000300de03e06e0083c18780000001807f01f03f004160c2c0000000c03780f81b80
  | 58 => 0x220064000000006180007c600014dcb9b5000000363df13f8ee14a481c900000001b18c01fc46005332e654000000d8f1c4fe3885
  | 59 => 0x22b20100000000619bcc000c001159000000000030cde6000000088899150000001860c31f186f44440c880000000c30600f8c300
  | 60 => 0x2b99772a0000006df8e27f7c4295803b0000000036f0003fb8000ac01d800000001b78001fdc0004564cae8000000c33798f8dbfa
  | 61 => 0x2bb077600000006dfbc07f7dc015913b2a00000036f1863fb8de8ac880000000001b78c300000005640ec80000000dbc600fee300
  | 62 => 0x2bbb00000000006dfbee00000015dd800000000036fdf70000000aec9ddd0000001b7ef31fdf7f45772eed4000000dbf7c4fefb85
  | 63 => 0x4000800000000180000180000057dfbfbfffffff37fdff3ffeffcaeedddf8000001b7efb9fdf7fe57760200000000dbf7dc001800
  | 64 => 0x4444889000000182041180823c607fc0ffffffffc00fffc007ffd0302060000000600700600380080010000000003000003000000
  | 65 => 0x48c891880000018c1c21830e0224444884000000c60c10c186011200240000000063000060c000089891320000003043823011c78
  | 66 => 0x480090100000018c000183003c206040c8000000c00e00c0071e1000200400000060000060000f080010000000003000003000000
  | 67 => 0x4c4498900000018e041183823c26004c00000000c70000c1c0001232246600000063070860c38f89111223000000318304306187c
  | 68 => 0x4cc099800000018e1c01838e0026444c8c000000c70c10c1c61f1300260400000063800060e00f0991132100000031c3043071804
  | 69 => 0x4ccc99980000018e1c31838e3e26660000000000c70e180000001333000000000063870c0000000999800000000031c3860000000
  | 70 => 0x40c08180000001801c01800e007b7366eafffffff9cf8ef077deb7776eeaffffffe79f3ce7e790bb9993333ffffff3c3863071c7c
  | 71 => 0x4ccc99980000018e1c31838e3e26664ccc000000c70e18c1c71f1300260000000063800060e0000999933300000031c3863071c7c
  | 72 => 0x4999b32a0000018c78e39f1c42a4805900000000c63000cf880010342868000000600730670390081214240000003003183381880
  | 73 => 0x4cdcb9b80000018e1cf19f8e7e26485c90000000c70c60cfc62012766cee800000631f38e7c79fa93b3675400000318f9c73e3c85
  | 74 => 0x4dddbbba0000018e7cf39f9e7ea6ecddd5000000c73e71cfcf2153666ece800000639e38e7e71fa9b3376540000031cf1c73f3885
  | 75 => 0x62e2c5d4000001e19f0de06fbd316062c0000000f0ce00f037001888b1150000007860c378186f4c0418080000003c00603c00300
  | 76 => 0x60b0e160000001e01bc1fc0dc037716eea000000f7cf86f1f7de9b88b7150000007be0c378f86f4d5d5abb8000003db3e5bc6df7e
  | 77 => 0x7090e120000001f018c1fc0c4038307060000000f80380fe01c01c0038000000007c00007f00000df77fefc000003dff7dffffbff
  | 78 => 0x70b0e160000001f01bc1fc0dc038407080000000f80c00fe06001c0838100000007c00c07f00600e001c000000003e00003f80000
  | 79 => 0xf4f4e9e1fffffff21fd1fc8fc0387870f0000000f80fe0fe07e01c3c10000000007c07f01800000e1e00200000003e03f80001800
  | 80 => 0x7660ecc0000001f38701fce3803b007600000000f9c000fe70003f7f7efaffffffff9ffcffe7f0bfbbbf757fffffffcf9e7ff3c85
  | 81 => 0x70f0e1e0000001f01fc1fc0fc07b7b76fafffffff9cfeefe77fe9dbc3b780000007ce7f07f3bf01eccdd9abffffffe70e3bf9c77a
  | 82 => 0x70f0e1e0000001f01fc1fc0fc0387870f0000000f80fe0fe07e01c0838100000007c00c07f00600e001c000000003e00003f80000
  | 83 => 0x7999f32a000001fc78e3ff1c42bc807900000000fe3000ff88001e3e3c7a0000007f07f87fc3f08f111e210000003f83043fe1804
  | 84 => 0x79f9f3ea000001fc7fe3ff1fc2bcf879f0000000fe3fe0ff8fe01e7c3cf80000007f1ff07fc7f00f241e480000003f8c603fe2300
  | 85 => 0x70f0e1e0000001f01fc1fc0fc038007008000000f80000fe001e1c0038000000007c00007f00000e001c000000003e00003f80000
  | 86 => 0x7220e440000001f18301fc618039487290000000f8cc60fe36201c8039000000007c60007f18000e1e1c3e0000003e03f83f81ff8
  | 87 => 0x7222e454000001f1830dfc61bd39114000000000f8c186c000001c88a0000000007c60c36000000e4440000000003e30618000000
  | 88 => 0x72f0e5e0000001f19fc1fc6fc0397872f0000000f8cfe0fe37e01cb039600000007c67007f1b800e565cae8000003e3379bf8dbfa
  | 89 => 0x7b99f72a000001fdf8e3ff7c42b97972fa000000f8cfe6fe37fe9cbcb8780000007c67f37f03f00e5e50000000003e33f9b000000
  | 90 => 0x7cf0f9e0000001fe1fc1ff8fc03dfdfbff000000fefff7ffbfffdeeefddf8000007f7efbffdf7fef645eca8000003fbc61bfee37a
  | 91 => 0xff0ffe1fffffffffe03ffff03fbf807f00000000fff000fff8001fc020000000007ff8006000000fe000000000003ffc000000000
  | 92 => 0xff66fed5ffffffffe71dfff3bd3fb07f60000000fff380fff9c03ff77feaffffffffff3cffff90bfe89fd03ffffffffc823ffe400
  | 93 => 0x7f88ff08000001fff821fffc023f807f00000000fff000fff8001fc03f800000007ff8007ffc000fe01fc00000003ffc003ffe000
  | 94 => 0x7f00fe10000001ffe001fff03c3f807f00000000fff000fff8001fe67fca8000007ffe38ffff10aff21fe40000003fff183fff880
  | 95 => 0x7f22fe00000001ffe30dfff0003f910800000000fff1860180001fc83f900000007ff8c07ffc600fe41fc80000003ffc603ffe300
  | 96 => 0x7fbbff7e000001fffbeffffdffbfd87fb0000000fffde0fffee01fe23fc60000007ffe087fff0f8fe45fca8000003ffc61bffe37a
  | 97 => 0x7fff0000000001fffffe0000003ff87ff0000000ffffe0ffffe01ff03fe40000007fff007fff8f0ff81ff00000003fff803fffc00
  | 98 => 0x7fffcc00000001ffffffe0e0003fffe060000000fffffff001c01fffe6620000007fffffe0e3809ffff1103ffffffffffff010400
  | 99 => 0x7fff0000000001fffffe0000003fff8000000000ffffff0000001fffc0000000007fffff8000000fffe0000000003fffffc000000
  | 100 => 0x7fff1108000001fffffe030c023fff8800000000ffffff0180001fffc0400000007fffff8003000fffe0200000003fffffc001800
  | 101 => 0x7fff4040000001fffffe6001803fffa000000000ffffff3000001fffc0000000007fffff8000000fffe0000000003fffffc000000
  | 102 => 0x7fff4440000001fffffe6061803fffa200000000ffffff3030001fffd1000000007fffff9818000fffe8080000003fffffcc00300
  | 103 => 0x7fff8000000001ffffff8000003fffc000000000ffffffc000001fffc4000000007fffff80c0000fffe0200000003fffffc001800
  | 104 => 0x7fff9980000001ffffff838e003fffcc00000000ffffffc1c0001fffe4620000007fffffe0c3808ffff0300000003ffffff001c00
  | 105 => 0x1fffff800000007ffffffffc000ffffc3c0000003fffffff81f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc90000001cacb180000000000056d000000b279ecc000000000010f8000002283f3e000000000004fc000000486f9f
  | 1 => 0x9209003061800c3380000000001f81f0007bf0003f7c000000000000000000000000000000000007e07c001efc000fdf
  | 2 => 0x1b61b4070e3801c73e000000000ff8ff03d7bf00fbffc000000005b45b812a59804d31e0000000017e17c061efc018fff
  | 3 => 0x1ff1fe07af7e01f7ff800000000fc0fc03d7a000fbec00000000071c7181e80f807c0de0000000038e38c0f407c03e06f
  | 4 => 0x5cf3ce27a17e25f0f7800000003a69a71a70f31a9863c000000002082000c00600300c000000000400000208100200000
  | 5 => 0x65b25a30e7de3433e9800000003249251870e31a1860c0000000193c938c387f8d0c39e00000000c9249461c38c686183
  | 6 => 0x7cf3ce37e1fe35f0f7800000003e01e01bf0401af808000000001924928c38718d0c30600000000cfe4fc61dffc686fdf
  | 7 => 0xffe7fc6fdffc6befff
  | 8 => 0x1c71c607a03e01f0378000000004104001800c0060180000000000fc0f8003df8001fbe00000000000000000000000000
  | 9 => 0x8004008810008a0800000000003249251870e31a1860c0000000000000000000000000000000000400000208100200000
  | 10 => 0xe4964ab8f1c6be38c1800000005a2aa34e78534d9c03c000000028010026142026820000000000140080130a101341000
  | 11 => 0x836434881e388a0f2e0000000040020044080045040000000000200100220400228200000000001cdacdd71f3cd7c798f
  | 12 => 0xa38438985fc09a0fc8000000005082084c2b404d05840000000028010026142026820000000000140080130a101341000
  | 13 => 0xa004009850809a0800000000005002004c28404d04000000000028010026142026820000000000140080130a101341000
  | 14 => 0xa3f000985ffe1000200000000051fa1f4c2fff4d07f7c00000002849042615a62682ca00000000140e80d30a17d34104f
  | 15 => 0xbff5fe9ffffe9bffff800000005e3ae34ff85f4dfc1bc00000002f017027fc2026fe0400000000147e87d30bffd341fdf
  | 16 => 0xfcf7cebff1febff8f7800000007e03e05ff8405ffc0800000000392592ae3c71af8e30600000001c80c8171e1017c7000
  | 17 => 0x10bf8bf430f7f40c7ff80000000849448a1830ca0619c000000004042045001805000c2000000002125122860c32818670
  | 18 => 0x10b68b5430e3940c73e00000000849448a1830ca0619c000000004042045001805000c20000000029b75b6c74ebec9e7f3
  | 19 => 0x109289143061940c3380000000081c41ca007a0a003e4000000004042045001805000c2000000002001002800002800000
  | 20 => 0x109289143061940c33800000000848448a18300a0618c00000000424a2450c1865030ce000000002101102860002818020
  | 21 => 0x10bf8bf430f7f40c7ff80000000856c57a184b3a0626bc0000000424a2450c1865030ce00000000212f12e860c7e81867f
  | 22 => 0x1618a197047c17403c8000000008ffcffa3d7bfa0fbffc0000000475e75d1e98fd07ccfe000000022ab2ae894c4e82661f
  | 23 => 0x1892c91cb1619cacb3800000000d49648edab4ced659c000000005bfebfdcfbffdd3dffe00000002db75b6e7cfbee9e7f3
  | 24 => 0x1a92001db569810002000000000d40640eda840ed6408000000006843047615a07682c200000000316d96b963c73959e7c
  | 25 => 0x1e18e19f857c1fe0bc800000000debeebeffb5fedfd9fc00000006f037077fc2076fe04000000003525923b6ad33b59670
  | 26 => 0xfffffffe4002002000002400007fffffff0920920204100082033fffffff808008000200000100000000003db7db7f7efbffdf7f3
  | 27 => 0xfffffffe56d36e24a9662534c7ffffffff2b41b41254a0129a603fffffff9500d0092800094c001fffffffc850450401280480980
  | 28 => 0xfffffffe76d36e34e9e63534c7ffffffff2b69b71254b3129a63ffffffff95fcdf892bdf894dfbffffffffcafe6fc495efc4a6fdf
  | 29 => 0xfffffffe9245248c18208b0c067fffffff410210440c004506003fffffffa001002204002282001fffffffcada6dc4952cc4a698f
  | 30 => 0xfffffffe9245248c18208b0c067fffffff490290460c004586003fffffffa4914923060822c3019fffffffd200a01182001161000
  | 31 => 0xfffffffee00600b85080be08007fffffff6b6bb7565cb3579e63ffffffffa79d79a3ee0fa2ff0dffffffffd26ca69183c71161e5c
  | 32 => 0xfffffffee3f63eb85ffebe0fefffffffff71c31c5c2fe05f07e43fffffffb8a18a2e16702f83301fffffffdc50c5170b3817c1980
  | 33 => 0xfffffffef40740bcf080bf38007fffffff7b6bb75e7cf35f9e63ffffffffbdb5dbaf3e79afcf31ffffffffde80e8179e1017e7000
  | 34 => 0xfffffffef6d340bcf9e63530007fffffff7b68005e7cf30800003fffffffbda1da2f3e702fcf301fffffffdedaedd79f3cd7e798f
  | 35 => 0xfffffffef7f77ebcfffebf3fefffffffff7bf8005e7fff0800103fffffffbdb5dbaf3e79afcf31ffffffffdeda84179f3cd341800
  | 36 => 0xfffffffefff7febffffebfffffffffffff7f7bf75ffcff5ffe7bffffffffbf01f02ffc202ffe041fffffffdedaedd79f3cd7e798f
  | 37 => 0xfffffffeb245249c58a09b0c067fffffff492292460c104586033fffffffbdfddfaf3fffafcffbffffffffdc70c7170bf817c1f90
  | 38 => 0xfffffffee28628b859c0be0cc07fffffff71c31c5c2fe05f07e43fffffffb8a18a2e16702f83301fffffffdedaedd79f3cd7e798f
  | 39 => 0xfffffffef6d76ebcf9e6bf3cc7ffffffff7bfbbf5e7fff5f9ff7ffffffffbdb5dbaf3e79afcf31ffffffffdedaedd79f3cd7e798f
  | 40 => 0xffffffff1a49a547082141c4167fffffff8c04c0a38000a0e0083fffffffc0c20c5003805001c21fffffffe001002800002800000
  | 41 => 0xffffffff1bf9bf470f7f41c7ffffffffff8db4daa3871ca0e39f3fffffffc6da6d51c38e5071cf9fffffffe3613628e1c02838e30
  | 42 => 0xffffffff428a296009416404c07fffffffa00500b00000b200003fffffffd7feffd9ebdfd97dffffffffffebdb7decf52cecbe9af
  | 43 => 0xffffffff57db7f64af676537cfffffffffab6db7b254b3b29a63ffffffffd0fe8fd803dfd901fbffffffffe871472c01e82c80f90
  | 44 => 0xffffffff5ff12567af7e0104267fffffffafc5fcb3d7a0b2fbec3fffffffd7b6fbd9ea59d97d35ffffffffeb81782cf4002cbe020
  | 45 => 0xffffffff5c0bc167a00165f0107fffffffaffdffb3d7bfb2fbffffffffffd7feffd9ebdfd97dffffffffffebff302cf5efe838060
  | 46 => 0xffffffff7ffbff77efff75f7ffffffffffaffdffb3d7bfb2fbffffffffffd7feffd9ebdfd97dffffffffffeb8f78ecf407ecbe06f
  | 47 => 0xffffffff5c0bc167a00165f0107fffffffaffdffb3d7bfb2fbffffffffffc6da6d51c38e5071cf9fffffffe36d36a8e1c72838e7c
  | 48 => 0xffffffff5ffbff67af7f65f7ffffffffffaffdffb3d7bfb2fbffffffffffd7feffd9ebdfd97dffffffffffeba57a2cf4c32cbe670
  | 49 => 0xffffffff9b6db5cf1e39cbcf3e7fffffffcdb6dae78f1ce5e79f3fffffffe0c30c7207807283c21fffffffefff7feefdffeebefff
  | 50 => 0xffffffff9b6db5cf1e39cbcf3e7fffffffcdb6dae78f1ce5e79f3fffffffe6936973c60872f3059ffffffff301b039e2003979020
  | 51 => 0xffffffffe30e31f85e81fe0f087fffffffeffffff7dfbff7ffffffffffffe6db6d73c78e72f3cf9ffffffff36db6b9e3c73979e7c
  | 52 => 0xfffffffffbefbdff5ff9ffcffe7ffffffffbefbffe7ff3ff9fe7fffffffffdb7dbff3e79ffcf31fffffffffc71c73f0bf83fc1f90
  | 53 => 0xffffffffff6ff5fffeb9ffff3e7fffffffff6ff7fffcf3fffe6bffffffffffb7fbfffe79ffff35ffffffffff81f83ffe103fff020
  | 54 => 0xfffffffffffffffffffffffffffffffffffffa92ffffff4d86133ffffffffffc007fffff8400081ffffffffffbfffffffcfffffbf
  | 55 => 0xffffffffde4fe5efb821effc167fffffffee07e0f7d800f7fc083ffffffff7fffffbefdffbfffffffffffffbfffffdf7effdfffff
  | 56 => 0xffffffffe38e39f85fc1fe0fc87ffffffff00700fc2840ff04003ffffffff7fffffbefdffbfffffffffffffbfffffdf7effdfffff
  | 57 => 0xfffffffff40f41fcf081ff38007ffffffffbefbffe7ff3ff9fe7fffffffff8e38e7e17f07f83f21ffffffffc71c73f0bf83fc1f90
  | 58 => 0xfffffffffc0fc1fff081fff8107ffffffffbefbffe7ff3ff9fe7fffffffffde3de7f3ff07fcff21ffffffffedbedff9f3cffe798f
  | 59 => 0xfffffffffffc31ffffffda0f287ffffffffff800ffffff0800103ffffffffffffffffffffffffffffffffffff1ff3ffff83ffffb0
  | 60 => 0xfffffffffedfeffff9e7fffcd7ffffffffff6ff7fffcf3fffe6bffffffffff03f07ffc207ffe041ffffffffffffffffffffffffff
  | 61 => 0xffffffffff8ff9ffffc1ffffd87ffffffffffffffffffffffffffffffffffffc007fffff8400081ffffffffff1ff3ffff83ffffb0
  | 62 => 0xfffffffffff36ffffffe3534e7fffffffffff800ffffff0800103ffffffffffffffffffffffffffffffffffffbfffffffcfffffbf
  | 63 => 0xffffffff800c01c81001ca08007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff863ffffffb41e50
  | 64 => 0xffffffff892c91cb1619cacb387fffffffc1fe1fe40fbfe507f7ffffffffe0c30c7207807283c21ffffffff061863903c03941e10
  | 65 => 0xffffffff934d35cc1e21cb0f0e7fffffffc92692e60c10e586033fffffffe4034073040072c2001ffffffff165963963c33959e70
  | 66 => 0xffffffff9b6db5cf1e39cbcf3e7fffffffcdb6dae78f1ce5e79f3fffffffe6db6d73c78e72f3cf9ffffffff301b039e2003979020
  | 67 => 0xffffffff992d91cf1619cbcb387fffffffcc06c0e78800e5e4083fffffffe6db6d73c78e72f3cf9ffffffff36db6b9e3c73979e7c
  | 68 => 0xffffffff9b0db1cf1e01cbcf187fffffffcdb6dae78f1ce5e79f3fffffffe6db6d73c78e72f3cf9ffffffff349b4b9e304397982c
  | 69 => 0xffffffff9b6db5cf1e39cbcf3e7fffffffcdb418e78f1ca003943fffffffe6d84973c78e0041099ffffffff36c0039e3c70000040
  | 70 => 0xffffffffd7df7fecbf67ef3fcfffffffffc59658e58f0ce5679c3fffffffe8c30c7617a07683c21ffffffff36db6b9e3c73979e7c
  | 71 => 0xffffffffdfffffefbf7fefffffffffffffefb7faf7df1cf7ff9f3ffffffff7b7fbfbee59fbff35fffffffffb7df7bde3ef3df9ffc
  | 72 => 0xfffffffff6df6ffcf9e7ff3cc7fffffffffa07a0fe7840ff9c003ffffffffdf7dfff3ff9ffcff3fffffffffc71c73f0bf83fc1f90
  | 73 => 0xfffffffffffffffffffffffffffffffffffd47d4fface0ffe6683ffffffffffffffffffffffffffffffffffefbefff9ffcffe7f9f
  | 74 => 0xffffffffffffffffffffffffffffffffffffeffffffff3ffffefffffffffffffffffffffffffffffffffffffdbfdffff3cffff9af
  | 75 => 0xffffffffdfffffefbf7fefffffffffffffef87f8f7df00f7ff8c3ffffffff7fffffbefdffbfffffffffffff871c73d03e83dc1f90
  | 76 => 0xffffffffe38e39f85fc1fe0fc87fffffffeffffff7dfbff7fffffffffffff7fffffbefdffbfffffffffffffbfffffdf7effdfffff
  | 77 => 0xffffffffe28e29f859c1fe0cc07ffffffff08708fc2b40ff05843ffffffff803807e14207f82001ffffffffffffffffffffffffff
  | 78 => 0xffffffffe38e39f85fc1fe0fc87ffffffff18718fc2f40ff07843ffffffff8e38e7e17f07f83f21ffffffffc61c63f0bd03fc1e10
  | 79 => 0xffffffffe38e39f85fc1fe0fc87ffffffff1c71cfc2fe0ff07e43ffffffff8e2807e17f05d00001ffffffffc70843f0bf81341800
  | 80 => 0xffffffffe90e91fb5681fecb187ffffffff40740fda840ff64083ffffffff8e38e7e17f07f83f21ffffffffc01c03f0a103fc1000
  | 81 => 0xfffffffff3cf3dfc5fe1ff0fce7ffffffff5d75cfdafecff67fc3ffffffffae3ae7ed7f07fb3f61ffffffffd25d23f6ad33fd9670
  | 82 => 0xfffffffff7df7ffcffe7ff3fcffffffffffbc7bcfe7fe0ff9fe43ffffffffdf7dfff3ff9ffcff3fffffffffedbedff9f3cffe798f
  | 83 => 0xfffffffff6df6ffcf9e7ff3cc7fffffffffa07a0fe7840ff9c003ffffffffcf3cf7f17f87fc3f39ffffffffe49e4bf8b143fe180c
  | 84 => 0xfffffffff7df7ffcffe7ff3fcffffffffffbefbffe7ff3ff9fe7fffffffffde3de7f3ff07fcff21ffffffffefbefff9ffcffe7f9f
  | 85 => 0xfffffffffb8fb9ff5fc1ffcfd87ffffffffdb7daffaf5cffe79f3ffffffffec3ec7fd7a07ff3c61fffffffff01f03fea103ff9020
  | 86 => 0xffffffffff8ff9ffffc1ffffd87fffffffff6ff7fffcf3fffe6bffffffffff03f07ffc207ffe041fffffffff7df7bfebff3ff9ffc
  | 87 => 0xfffffffffffffffffffffffffffffffffffffed8ffffffede79c3fffffffffff607ffffff6f20c1ffffffffffe003fffffc200040
  | 88 => 0xffffffffffdfffffffe7ffffdfffffffffffc7fcffffe0ffffec3fffffffffc3fc7fffa07fffc61ffffffffffffffffffffffffff
  | 89 => 0xfffffffffedfeffff9e7fffcd7ffffffffffffffffffffffffffffffffffffffee7ffffffff3fe1fffffffffffb03ffffffb79060
  | 90 => 0xfffffffffb8fb9ff5fc1ffcfd87ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 91 => 0xfffffffffc7fc7fff0bffff837fffffffffe07e0fff840fffc083fffffffff03007ffc207682001fffffffff80683ffe1006a6000
  | 92 => 0xfffffffffd2fd1fff699fffb387ffffffffe87e8fffb40fffd8c3fffffffff03f07ffc207ffe041fffffffff81f83ffe103fff020
  | 93 => 0xfffffffffe4fe5fff8a1fffc167fffffffff6ff7fffcf3fffe6bffffffffffa3fa7ffe707fff341fffffffffc9fcbfff143fff82c
  | 94 => 0xffffffffff6ff5fffeb9ffff3e7fffffffff87f8ffff40ffff8c3fffffffffb7fbfffe79ffff35ffffffffffd1fd3fff383fff9a0
  | 95 => 0xffffffffffffe5fffffffffc367ffffffffffa92ffffff4d86133ffffffffff7fffffff9fffff7fffffffffff1ff3ffff83ffffb0
  | 96 => 0xffffffffffffffffffffffffffffffffffffc7fcffffe0ffffec3fffffffffdbfd7fffae7fffcf9ffffffffffffffffffffffffff
  | 97 => 0xfffffffffff001fffffe1000207fffffffffc7fcffffe0ffffec3fffffffffdbfd7fffae7fffcf9fffffffffe1fe3fffd03fffe30
  | 98 => 0xfffffffffff881ffffff50c0307ffffffffffc08ffffffa801943ffffffffffd007fffffa682081ffffffffffe003fffffc200040
  | 99 => 0xfffffffffff36ffffffe3534e7fffffffffff9a0ffffff1a98103ffffffffffc8a7fffff8d01381ffffffffffe24bfffffc22084c
  | 100 => 0xfffffffffff525fffffe9b0c267ffffffffffa80ffffff4d84103ffffffffffd497fffffa6c3099ffffffffffe843fffffd341840
  | 101 => 0xfffffffffffa39ffffff7407e87ffffffffffd00ffffffba00103ffffffffffe607fffffd4700c1fffffffffff063fffffea00e50
  | 102 => 0xfffffffffffbf9ffffff75f7f87ffffffffffdf7ffffffbafa7bfffffffffffef07fffffdd7c0c1fffffffffff6fffffffeea6fdf
  | 103 => 0xfffffffffffc31ffffffda0f287ffffffffffe00ffffffed04103fffffffffff607ffffff6f20c1fffffffffff863ffffffb41e50
  | 104 => 0xfffffffffffdb1ffffffdbcf387ffffffffffec0ffffffede4183fffffffffff4d7ffffff6c3cb9fffffffffff863ffffffb41e50
  | 105 => 0x3ffffffffffff07ffffffffe0c1fffffffffffc73fffffffc1fd0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xae45d64854d1c5d6a854cdc5d6a854c9db9a0a94d0db952814d14e5528d4cdc5dda8d4af45d6a8d4c9cf9e2a94d05b9a66f4c3c2564854d14f952884d1cd5528d4
  | 4, 0 => 0xc3dda971f7eae1eb7175aa1572b3e8bad510b879c45dacb55ccc5dc6b546ae4e7cdb6a2d57456e9f36cdeb97afc5d608d5c3cfa22f137adba7cfb661bd71f3e78b30deb87b145dec6f5c5cda2eb546ac5df4f1721bd7416e8bbc0deb8f9f47de2b55cbd6e2eb546ad767d175aa3570f358bb616ab879f449e26f5c3db9c8ce37ae1edd1769abd6dd3e7d338deb97b745d6a855c9cfa56f15aae1edd01699bd70f3e79330deb87b742558855c55662eb546ae52b3175aa357416e52a04deb878bbb5648d5
  | 4, 1 => 0xcdd7e2eb546ad72b7175aa3570f868bbb4deb6e9f365986f5c3db998ac432e1e87175aa3570f175aac90aba0b74ad6a865d05ba4eb5432e1edcc75621972f7c8bbc11ab87acc5da4b55c5cfa2eb5442e1edd4b8fbd970f3e8ea950eba0afc5d608d5c3db9a0cc37ae8a732b5aa357416e5aa950cb87afc5d64855c3cfa2ef6542e1eab175aa3572b388bad51ab6e8bbbd6a8d5c3db9c6ca37ae1e491775ad57416e69ad51aba29cad54a8d5c3bc5c8cc37ae1e2eec5aa3567cfa78b30deba0b745d6a855
  | 4, 2 => 0xd1cd656b546ae8e2eb5469fd6dd3e7731cdeb9b8bad51a7f5d1cd56aa546ae1e7cf1661bd70f1789ad50ab879f3c5946f5d05516aa546ae8a2ee35aa357436e9f36d6ab9bafc5d648d5b74f9b6da5aae1ebf095923570f8684ad50ab999f45dec6f5c3caa2eb53fae6eb7175aa3570f7672330deb99b145d6a885bb4f9f4cc37ad7eb9175923570f5b84ad51ab86ae45d6a855c3db998af40ae1edd1f732d572f6e8bbb51ab87bb47dc8b55d1d7e2eb546ae1e7d176aad570f6e63abd02ba1b74ad6a815
  | 4, 3 => 0xb74f9f4cc37ae1ead135aa3570d5c84ad51ab93b74f9b66f5
  | 5, 0 => 0xc3d7e7d1758235b0f6eb3445588d6c7dba7d0a5aa35b0f5f8bc39588d6c3dba7d0c5aa35b0f799f45da8b56c6df27d175aa35b0f6e9f331026f6c3dd27d176dad5b2f3e8bbc56a8d6c9e1edd3e6dad5b335f9f45d608d6c3dba97115aa35b416e9cc5d6a8d6c3dba7d2d52a35b0f6e9f435fa6f6c3cfa2eb0468e9b276e9f4296a8d6d14d62eb556235b45879cc5d6a8d6c3dba7d106dad5b0f6eb345da4ac6c3dba1ae45aa35b3380b145d6a8d60065edd175aa196dd3e86be96a8d6c3dba37175aa05b276e9f36d6aa56c3d6e73175aa35b0f3e78b296a8d6c3d6e6b175aa35b0f769f45db66f6
  | 5, 1 => 0xc9e027d1758235b333e8bbd9608d6c3cfa2efd58a1db0f80acc5d588d6c3dda7d177b1bdb0f6ea54796a8d6c3d7e7d0958235b276eb145d6a8d6c9dd27d175aa35b0f6ea5c7dfab56c3c5dd6e45aa35b3d869ac5d6a8d6d14fa2ef15aa35b0f79b345d58876c3cfa2ed4529bdb0f3e8bad510506c3de697175aa1db0f868bb896a8d6c3dba2eb54a235b0f6e9f45dae6f6c3dba41115aa35b2f6e8bad51a866cce1e7d175aa21b0f598bad51a4d6c3e027d1754235b0f6e723311a6f6d15ee7cb552a35b0f709f3316a8d6b74f9f4cc469bdb416e9f4bd4a8d6d05ba49175aa05b416eacc5d6a8d6
  | 5, 2 => 0x68a73175aa3570f869ac5d6a856d061edd175aa19b0f3e8fbc56a6f6c7cfa2ef15a9bdb216e9f2d54a8d6c3dba96fd661bdb0f3e8bbd9648d6c3dba951f5aa35b0f6ea5c7d6a866c95e67d175aa1db0f5f9cc5d608d6c7dba7ccc5aa35b0f668bab11a3d6c7dba95175aa35b1f6ea5c5d6a866c3df22eea5aa05b396e9f3316a8d6cbdba2eb5469fdb0f6e6db416a7b6c9dba7ccc5aa35b0f6e8bc05e06f60065eb3175aa3570f6e8bbf5c86f6c7e027d1758235b0f6e9f45cde5e6c3cd62eb552235b0f6e8bbc1588d6c7dbac5175aa35b0f6e9f4956a7b6c7dd27d175aa35add3e7731d6a8d6
  | 5, 3 => 0xc3cf9d6c75aa35b353e8bad562876c3d8a2eeb5aa35add3e8bbf16a8d6c3d6a7d175aa1db353e9ac5d6a8d6c3dda7d1f5aa1db2f6e8bbc16a8d6c3e0e7d17789bdb1f769f45d6a876d261ebf1758235b0f6e9f47de06f6c3dba7ccb5aa35b334e9f45d6a8d6c3dba7ccc61235b0f868bb8d6a8d6c7dba7d17781bdadd3e8bbc1dc6f6c3d7e6b1759235b0f6e9f429fa6f6c3dda971f5aa35b0f6e9f45df26f6c3c5da8d05aa3580193b74f9b6b55c3cfa2efd791bdb1f76a5c5d6a8d6c3cfa2ef35aa21b0f3e8bad5226f6c3dba14e45aa35b0f3b8bbc56a8d6cbdba2eb5409bdb0f3e8bbc56a866
  | 5, 4 => 0xc3dba2ed25aa05b277f9f45d6a8d6c5cfa6b175aa35b0f6e8bad51a616c55bacd175aa35b0f808bb91608d6ca5bacd175aa35b0f6e9ac5da4b56c4dba7cb552a35b453e5aa951a876c55ba8d175aa35b0f6eb145dfa6f6c3dba2edb681bdb0f749f45dfa6f6d05ea7d175aa35b0f3e8bbc56a886c3dba7cdb3d9bdb0f6e9545d6a816ccdbacd1756235b0f799f45daeb56c3dda7d176dad5b0f709fc5d6a8d6c3dda7cb54697dadd175aa391a826c3df22eb556219b336ea5c5d6a8d6c9dba7cdb5aa35b0f6e8bad51a326d05ba7cb546929b0f3f8bbc56a8d6c3d7e2eb559235b0f6e9f4c94a8d6
  | 5, 5 => 0xc6dbacd1756235add3e6db656a7b6cb5bac5175aa35b0f6eabc5dacb56b75727d095aa35b116e9f4616a8d6cbcd62f0e5aa35b0f6e9f3754a8d6c3dba7ccd5aa35b0f1775ad5588d6c9dda7d175aa35b1b6ea5c5d6a8d6c3dba2f015aa15b0f6e9f3f5986f6c3dda97175aa05b0f1778b916a6f6c3dba95177e9bdb0f6e9f40d6a8d6c3dba2eb54d235b0f75b345d588d6cbdba7d177e9bda7d177d3c56a6f6c7dba7d175aa19b0f6e9d3316a8d6d05ba6ab552a35b2f6e8bb916a8d6c3dba41175aa35b0f358bbe16a8d6c3dd697175aa35b0f3e8bad51a3d6c3dba2ef6719bdb276e9f45d6a866
  | 5, 6 => 0xc3dba7d175aa41b0f769f3311a6f6c3dba7cfd671bdb45809f2d54a8d6c9d667d175aa3580187be45d6a865cce02c51758235b416e8bad51a8660061edd175a961745398bc396a8d69f45db2d45aa35b196ea3c5d6a8d6c3dba7cb546981b0f6e80b4d6a8d6d15ba7d177e9bdb1d6e9f4796a8d6c3e067cc85aa35b196ea5c5d6a8d6c3cfa2ef1529bdb0f679f45d6a846ccce62eb558235b0f6e8bad542866ccdbaaf175aa35b0f628bad50e6f6c3dba7d176e235b0f6e9f4754a8d6c3dba2ef0721bdb413e8bbc56a8d6ccdba7d176b2d5b0f76a5c5dfa6f6cb6027d1758235801a0b745d6a865
  | 5, 7 => 0xc3dba7cf0639bdb0f769f45dfa6f6d0dba2eb546a05b0f7b9f45dacb56cbdba7ccc5aa35b0f768bb916a8d6d0dba6b175aa35b416e8bad51a7f6c3d6e2eb559235b0f6e9dc5dfa6f6c3dba7d095aa35b453e8bad50e6f6c3e027ccc58235add3e8bb6db26f6c357eb9175aa35b0f7c8bad51a866c3ce62eb551235add3b8bbe96a8d6c5dba8b175aa35b0f6eb13316a8d6c3cfa511778ad5b0f3e8bac14a886c3cfa3efd789bdb1d6e9f47d6a8d6d154e6b175aa35b1f3e8bbf5e26f6c3dba2ee35a9bdb1f599f45d6a8d6cd5bac7175aa35b456e9f4296a8d6c3d6e2eb558235b0f3e8bbad6a866
  | 5, 8 => 0xc7dba7d1f7e9bda2efa78b916a8d6c8dba7d0a5aa35b0f6e9f45dfaa86d2e1e7d177b1bdb456e9f3316a8d6d05ba2ef05aa35b0f809f45de66f6c3dbabf1756215b0f6ea4c5d6a8d6cccfa2eb5468d5b0f6e9f45db6af6ccdba2eb5468cdb1f6e9f47d6a816c3cfa2ed66a2d5b0f6e9fc5dfa6f6c3dba02b552a19b37358bad5648d6c3dbacd17721bdb2b6eabc5d6a8d6c6dd67d175aa35b0f6ea9c456a816b74fe2efa5aa35b0f6e9f405b66f6c3dba2ee55aa35b2b6e9f45dacb56c3dba2ed05a9bdb456eb145d6a8d6c3cf9e2cc5a9bdb0f7babc5d6a8d6c3dba2ee65aa35b0f73a2c5d6a8d6
  | 5, 9 => 0xc3cfa2eb55421db0f7ab345d588d6cddba2eb546a05b0f6e9f4956a776c3dda7d177e9b5b0f6e9f391986f6d157e7d175aa35b0f3e8bac54a876c3e027d1758219b0f6e9f2951a7e6c3dba7d0a5aa21b0f3e8bbc96a886c3d8a2ef65aa35b0f6e9f31d6a866c3dba97177b1bdb0f3e8bbb5608d6c3dba2eea5aa05b0f3e8bad50e566c75ba7d177e9bdb11709f45d6a8d6c3ce651175aa35b0f6e9cc256a8d6c3d667d177e9bdb0f6e8bbc1586f6c3c5e1ce35aa35b0f177ebc5c86f6c3e1add17781bdb0f598bb916a8d69f45dfafa789bdb0f6eab4056a8d6c44fa2ef15aa35b316e8bad51a816
  | 5, 10 => 0xc3c5d6a8d31185b0f80b145d548d6ccdbaa7175aa05b2f6e9f45d6a886c3cd655175aa35b0f6ea5c7d6a876c3dba2eb54699db0f6e9445dc8b56c3d2e2eb546989b0f7cafc5d588d6b74fa3efd7d1bdb0f3e8bad51a656ccd8ab3175aa35b456e9f45d6a866c3df22ee45aa35b0f6e893916a8d6c3dba2ef057a35add17783b9588d6ccd8a6b175aa35b0f799f45dec6f6cadee7d175aa35b0f769f3316a8d6b745deae35aa35b0f76a5c5d6a866c3e027d17799b5b0f86afc256a8d6d15ba7cdb5aa35b333e8bbcd6a876d0dba7cb552a35b0f6e9db316a8d6c3dba7ccc5aa19b0f5980ad54a8d6
  | 5, 11 => 0xc3e1a6b095aa35b236e9f45d6a866c3dda7d175aa19b1f6e9f47dfab56c3cfa2ef16b2d5add175aa3476336c3c5de0eb56235b0f799f45dec6d6c6dbaa7175aa05b1f799f45d6a876c3dbaa5175aa01b476e8bad51a816c3dd6a7175aa05b41809f45d608d6c9de67d175aa1db33358bad5588d6cce1e73175aa35add3e7d3316a6f6ca5f27d175aa35b0f359745d6a8d6c3db96a8d3097db0f3e7ebc5986f6c3dba2eb556215b0f599f3316a8d6c3bc5c8cc5aa35a7cfa78b316a8d6cfdba7d115aa35add649f45d6a8d6c3dba7d177b1bdb0f78a9c5d6a7f6c3e1a91175aa35b0f538bbad6a8d6
  | 5, 12 => 0xc3e1aad175aa35b0f428bad51a4d6c3dda2ee45a9bdb0f6e9f3315e8d6c3dba2efd56219b0f798bb916a876c3cfa1ca5439bdb0f6e683316a8d6d1dba7cb552a35b1f769f47d6a8d6c3dba43175aa19b0f6e9f3290e6f6c3e0a2ee25aa35b456b9ac5d6a8d6c3dba49175aa19b0f6e9f4a198b56c3ce62ef35aa35b0f6e9f2d51a5f6cacfa2eb546a1db0f6e88b916a8d6c3ce21cb552a35b0f769f45d6a856c7dba7cfd661bd801878bad51a0e5c3e167d085aa35b3b3e8bbc56a8d6c3d7e2f135aa35b0f175aac91a7f6c3dba3eb546985b116e9f45dfa6f6c3e027d176b2d5b1f6e8bad51a616
  | 5, 13 => 0xc7dda7d177e9bdb296eb345d588d6c3cfa2ef25aa1db0f6e9f3311a6f6c3dba67175aa35b0f6e9f34998b56c3cfa51177b2d5b416e8bad51a3160066e6b175aa356dd3e7ebe9986f6c45ba7ccc5aa35add175aa34c6616c3d9e7d175aa1db456eb2c5d6a8d6c3dba7cc7469bdb0f6e8bbf4de616c65ba7d176dad5b2f7c8bad51a816b757eb91756235b0f599f45d6a8860061eb7175aa3570f3e8bbc5986f6d05da7d175aa35b0f5f8bac1588d6c9dba7ca5469bdb0f599f45d6a856c3dba49175a9fdb0f628bbd9608d6c3df62eb557a05b0f6e7831d588d6c3dba7d175a8b1b0f6e8bb996a6f6
  | 5, 14 => 0xc3dba7d17769bdb173e8bad51a8760061ebf1759235401a39ac5d6a8d5ccd4e6b175aa35b454e9f45d6a8d6bf5ba7d175aa35b0f6ea9c5d6a856c3dba2ef05621980187c345d6a855c3d86b3175aa35b0f6e9f4c14a8d6c3dba7cce469bdb0f868bbb56a8d6c3e02971758235b0f799f3316a876c3dd28f175aa35b0f3e8bbd16a8d6c3dd297175aa35b0f79a9c5d6a7f6c3df22eb5468c5b0f799f3296a876cfdba73175aa35b0f3e8bbad6a8d6c3d522eb550a35b0f868bad51a306cbdba7d115aa35b0f79afc5d588d6c9dba7cdb5a9edb0f769f47dfa6f6c3dc27d185aa35b0f6e9f45dfa746
  | 5, 15 => 0xcccfa2eb558221b1f869ac5d6a8d6c3dba2ecf5aa35b0f6e9f3196a8d6d2e1e7d175aa15b0f3e8bbc56a9d6c9e1a6b175aa35b0f86a245d6a8d6c3cd626b552a35b456e9f45dacb56ca5ba6b175aa35b0f3e8bbc56a6f6c3dba7d176c2d5b0f6e9cc296a8d6ccdba95175aa35b276e9f2d51a4a6c3e1abf1755235b0f799f45d6a846d1cd62f135aa35b49878bbad6a8d6c3dba7cc75aa35b0f6eb045d588d6b74fa2efa661bdb2f6eafc5d6a8d6c65ba7d177e9bdb0f358bbdd6a8d6c3dbac5176b2d5b0f868bad51a856c7dba7d176d9bdb0f358bad51a526c3dda2efd721bdaed3e8bbf5f46f6
  | 5, 16 => 0xc7dba7ccc469bdb0f358bad51a0e6c3dba7cfd3797db0f6e9f4256a856c3cd629135aa35b276e9f3854a8d6cb61a6b175aa35b0f6e9f3e9986f6c3dba7ccc451bdb0f5fadc5d6a8d6c3dba7cdb661bdb0f6e9f45d6a856c3dba7d0b5aa35b0f869ac5dfa6f6c3c5e26b5469fdb0f5f9f45d628d6c7dba7d176dad5b1f6e9f2d51a5f60061e7cf1661bd741799f45d6a876cbdbab3175aa35b1d6ea5c5d6a8d6c3d4e2eeb5aa05b2f6e9cc5d6a8d6c7cfa2ef15aa35b273e8bbc56a8d6c3dba7d1768ad5b0f3e8bad51a426d14fa2f0e5aa21add5c9f45d6a856d15ba7ca5469bdb0f6e8bbc15e816
  | 5, 17 => 0x33d6e9f2d54a8d6c3e1abf175aa158016e9f3e9986f5c3d6673175aa35b276e9f45dfa6f6c3e1a2eb53f9bdb0f869ab316a8d6b74f96a8d3197db0f86a7c5d6a7f6
  | 6, 0 => 0xc3dba7d1f7ea34dee00c3d7e7d1758235b0f799f45d6aa543be1edd17722d51a2370061f0d355aa3428c00d05ba2eb546a05b1f6e9f45dfa8d37be1edd4b8bbf56a6f7c3dbabf3e8bab11af93b74fa2eb5469a9c0187b745da0b546b0030f3e78b316a8d6c3dba7d0f5aa34a6f87b754e2eb54094dc0187c058a2eb546b61e7d175aa49228d7c3dba7d17602d51ae00d05ba6b175aa35b0f6ea9c5d6a812cbe1edd668bab1548d7c3ddaa73e8bad51af87b74fa22b556235f0f6e9f45d86b546b8030f869ac5d6a536c3dba7d175aa34b6f879f45de2b5469edf0f6e8bad5648d40be1ee53e8bad51a537c7dba7d175aa3502f87b74fa2eb546945f0f6e9f45dfa6f363e1edd3e8bb9d6a8d7
  | 6, 1 => 0xc3ddadd3e8bbf4def87b752e2eb552a35f0f809f45d608d37be1edd539f45d6a887c3e0add17722d51af87be4fa2eea5aa35f0f6e9f48a2eb546be1edd3e8bad51a1e7c3dba7d1a8bad51af87b754e2eb5468c5f0f869ac5d6a8d29be1edd3e70ad54a8d7c3dba7d2c8bad51af87bccfa2eb55621df0f6e8bad5428d40be1eb33e8bc396a8d7c3dbac5175aa34def87ba4fa2eb5469bdf0f3e8bbd9608d43be56dd3e8bad5448d7c3de67d175aa1cf0f87b74d62eb550a35f1f6e9f45d6a8d353e82dd6d9f45d6a8d7c3dbaa7177ead502f87b75ae2eff5aa35f0f6e9f45dfcb546be1e853e8bad51a537c3dba7d175c2d51af87b74fa2f005aa35f0f3e9cc5e1cb546be1ef73e8bad5448d7
  | 6, 2 => 0xc3dba6f175aab11af879f45dd6b546a05f336e9f45d6a8d1e3e1edd3e8bad5388d70063edd175aa3418c00c3cf9e2b54685180187b745de0ac46b0031f6e9f45d1a376c3dba7d175aa20aaf87b74f998b5469bdf0f6ea545d6a8d37be1edd4b8bad50c6f70061ef9175aa3502d97b74fa2eb5469bdf0f6ea0c5d6a8d18be82dd668bc056a8d7c3dba7d2f852d51ae00c9dba2eb546831b0f6e9f4c62eb046b8030f3e8bbc56a5360064edd3e8ba346ed87b74fa69175aa35f0f6e9f45dd2b546b8030f3e8bad50c0460062edd3e8bad4a6d87b759a2eac52a35f0f3e8bbcd6ab043be1edd478bad54a8d7c3e1a6b177ead51af99b759a7d175aa35f0f6e9f45d6a8d3bbe1edd3e88ad51a377
  | 6, 3 => 0xc3dbabf358bab11ae00c3dba7d17692d5b0f6e8bb916a8d40be1edd3e9ac5dfa6f7c3dba7d176a2d51af99b74fa2eb546831f0f6b9ac5e1cb546be1edd3e8baf96a8d7ccdbac53e8bad51af879f45de2b54694df0f599f45e10b546be1ec5598bad5608d7ccdba7d175aaa91af8bb74fa2eb54694df0f6e9ac5dc8b546be1edd3e80ad51a4a7c7dba7d175aa34f6f87b74fa2edf5aa35f0f6e9f45d6a8d373e1edd3e94c5d6a8d7c3dba7cb552a34ecf87bb52e2eb5469bdf0f3e8bad5588d1ebe1edd3e8bad5568d70068b013e8bad51ac00c3dba2efd721bdb0f6e9f45d6a8d34be1edd3e6db316a8d7d15ba7d0e5aa951af87b14d62eb558235f0f799f45d6a871bb803116e9f45d6a8d6
  | 6, 4 => 0xc3dba7d1764ad51ae00c9dba7d175a94db0f6e9f45dfab54ebe1f013e8bac11a6d7c3dba97175aa3408f87b754e2eb5409fdf0f6e9f3d994b546be8a7d17872d51a877c3dba97175aa350ef87b757e2eb556235f0f6eabc5d6aa546be1edd628bad51a6d700682dd3e5aa951ad87b74fa2eb54692df0f6e9f4aa2eb546be1edd3e8bad51a1c7c3dba2efd72234def87b74fa2ed65aa95f0f709f45dfab546be4add3e8bad51a787c3dba7ce152a34f6f87b759a2eac468ddf333e8bad5608d43be5edd3e8bad51a6c7c3dba7d318ba891af87bd4fa2f015aa35f0f67accfa2eb546b8030f6e9f2d51a166c3dda7d175aa1cdefa2b74fa2eb5469bdf0f6e9f45dfa8137be1edd4b8bad51a377
  | 6, 5 => 0xc3e1a6b175aa341ef87b74fa2eb5431bdf276e9f45d6a8d29be1e7d1780bc56a8d7c3e1a2eb546a04fee00c7dba7cb546851b0f6e9f45de6b543be1edd3e8bad51a1270061edd468bad49ac00c3dba2f015aa19b336e9f45d6aac46be1f0d358bad51a7f7c3dda973e8bad51af99b74fa7b175aa35f0f6e9f4ba2eb546be1edd4a8bad51a6d7c3dba7d175aa340ef87b74f9feb552a35f0f3e9ac5e20b546be5edd668bad5588d70063edd3e8bad4a6d879ac5d6ab056235f0f6eb34e62eb546be1edd015aa951a817c3dbacd175623408f99b74fa2eb552a35f0f6e9f45d6a9746be5add3e9ac5d6a8d7c3dba7d177e9bcd4f87b74d602b552a35f0f6eb345d588d43be1edd3e8bb496a8d7
  | 6, 6 => 0xccdba7d175aa346ef87b74fa2efd3d9bdf0f6e9f31d6a8d40b802dd3e8bad51a0260061e7d175aa347ad87bd4fa2eb550a35f0f6e9f45d6a8d23be1edd468bad51a4d7c3dba2f015aa350cf8fb74fa2efd5aa35f0f759f45d6aac46be1e7d1778ad5608d70061edd3e8bad49ed87b74e62eb546831f0f6ea7cfa2eb53fbe4add3e8bad51a8770061edd3e8b9bc3ed87aa4fa2eb552a35f1f6eb64fa2eb546b8030f6e8bad51a616c3dba7d175aa6d1af87b745d6a8d1e0cdf276e9f45dfab546be3edd3e8bad51a5370061edd177e9bc18d87b754e2ef05aa05c01879f45d6a8d38b003413e8bad51a046c3dba7d1760ad51af87b74fa2eb54b235f0f79b754e2eb540b8030f6e8bb911a376
  | 6, 7 => 0x61e7d288bad50ed93b74fa2ee15aa35f0f6e9f45d6aa846be1edd3e8bafd6a8d7c3dba7d177eb091ae00c7dda7d175aa35b0f81b74f998b546be1edd3e662d51a8170061edd3e5aa344cd87b74fa2eb53f9bdf0f749f45d6a8d353e1edd3e6dad54a7b7c65ba7d175aa951af87c05ba97175aa35f0f6e9f435fab546be1edd3e8ba34de467c3dba7d175aa34e4f99b74fa2eb546a1df0f6e9f4d598b546be1edd3e8baed6a8d7c3dda7d175aa34c8f97b74fa6b175aa35c0187b74fa148d1bb61edd3e8bad51a667c3dba7d1758a951ae00c3dba7cfd661bdb0f869ac5dfeb546be36dd3e8bad5588d7c3de66b175aab11af8ab74fa2eb546935f116e9f45d6a8d0fbe1edd668bad51a4d7
  | 6, 8 => 0xc3cfa2ed45aa951afa2b74fa6b175aa35f1f6e9f45e02b546be1edd3e8bad51a4e70065edd668bad51ad8eb74fa2eb5469bdc01879cc5d6ab046b61edd3e8bb5d6a8d7c3d667d175aa34def87bccfa2ef15aa35f0f6e8bc056a8d3fbe1edd668bba9588d7c3dba73175aab11af87b74fa2eb546915f0f6eafcfa2eb542be8add6b9f45d6a8d7c3dba7cfd66234dee00c3dba6d175a94db2b6e9f45d6aa546b803436e9f45d6a8d6c3dda7d175aa34d8e00c3d662f015aa35b1f6e9f47d6a8d37be1edd3e8bad51a287c3dba7d0a5aa34f6f87b74fa49175aa1dc0192b74fa2eb546b666dd3e8bbcd6a8d7c3dbad33e8bad51af87b74e62eb552a35f0f80b759a2eac46b8030f769f47d6a8d6
  | 6, 9 => 0xc3dbaa73e88ad51af87a74fa2f0e5aa35c0187b745d6a8d11b61edd628bad51a7b7c3dd27d175aa34f6f87bcdba7d176dad5c01879ac5d6ab246b0030f808bac11a0c6c7dba7d175aac11af87b74fa2eb546869c0187c058a2eb046b64edd3e8bad51a767c3d7eb33e8bad51af87bb4fa2eb5469b5f0f6e9f45de0b537be1edd1780ad5026f7c3e027d175aa891af87b74fa2f025aa35f0f6e9f45d6a8d403e4edd3e5aa951a7b7c3dba7d175aa34eae00c3dba7cfd37851b0f6e9f45e0cb546be1e7d288bad51a877c9dba7d175aac11ae00c3dbac517468ddb456e9f45d6a8d40be1edd3e8bad51a367c3dba7d175aa3444f87b75662eb556235f0f6e9f45de08137be1f0d3e8bad51a357
  | 6, 10 => 0xc7dba7d175aa04def87b74fa2eb5468e5f456e9f45d6a8d0c3e1edd3e662d51a7b700636dd3e8bad51ad879f45de2e45aa35f0f6e9f45d90b546be5edd3e8bad51a7b7c3dba9717872d51af87b75027d175aa35c0187b74fa12b546b61edd3e8bb6d4a6f7cf5ba7d358bad51af87b74fa2ef65aa21f0f6e9f45e0ab546be1edd3e8bb816a8d7c3dba7d175aa3426f87b74fa2eb75aa35f0f6e9f45d6a8d3138030f6e662d51a0c6c3dba2f01782d51af87b74fa2ee25aa35c0197b745d6a8d0630030f6e9f3311a376c3dba7d1c5aa34d8f87c04fa2eb0469edc0197b74fa2e8d1bb61edd3e8bad51a5f7c3dba73175aa346ee00cc5ba7d175aa3580187b74fa14b529b61edd3e8bbf4de537
  | 6, 11 => 0x61f013e5823428da0b74fa5f175aa35f0f6e9f45e02fd37be1f013e9445d6a8d7c3dbaa7378bad51ae00c3dbac4b546851b0f6e8bc05c8b546be1f073e8bbc56a8d7c3e1a6b175aaa91af87b745dc8c55aa35f0f6e9f45d6aae46be1edd398bad51a807c3dba7d2d8bad51af87b756202b552a35c0187c04fa2eb029b0030f6e9f36d6a7b600632dd3e8bad51ac00c3dbac5175a94d8019bb74fa2eb546b63add3e8bad51a6d7c3dba7d0a7ead51af87b74fa2ef95aa35f1f79b74fa2eb546be1f0b6e9f4296a8d70068add3e8ba346ec00c3dda7d177e9bdb0f6e9f45d6a8d0cbe1edd3e8bb916a6f7c3dba7d0a5aa34a6f93bcdba7d175aa35f0f6e9f47d6a8137be1edd668bc39588d7
  | 6, 12 => 0x61ef33e8bad4aec00c3cfa2eb556a3580187b74fa2e861bb61edd359245d6a8d70061edd17752d502d87b74fa2eb546875f0f6e9f45dc6b546b8030f175aa451a0c6c3dbac5177ead51af87b745db6d05aa35f0f809f45d608d29be1edd3e8bad510817c3dba7cdb5aa34f6f87b74fa2f0e6b2d5f0f6e9f45dfab037b8032f6e9f2d51a146c3dda7d175aa34d4f93b74fa79175aa35f0f6e8bb916ab046be8add3e8bad5688d7c3dbac5175aa34a6f92b74fa2f0e5aa35c0187b74f998b529b61edd3e9ac5d6a857c3cfa5117872d50ef87b74fa2eb553a35f0f769f45dfa8d37b8030f6e9f4bd4a8d60065edd3e8bad4a6c00cadba7d175aa35b0f669f45de2b546be3edd3e8ba951a6f7
  | 6, 13 => 0xc3dba2f135aa3502f87b74fa1ca5469bdf0f6e8bba96a8d40be1edd3e8bad51a7c7c3cfa2efd78ad4def87b74fa2ee85aa35f0f6e9f45d6a9d14be5add3e8bad5608d7c3dba6b17752d51af89b74fa2eb5468b9c0187bb4fa2e8d1bb61edd3e8bad50c7b7cbdba7d177ead51ae00c3d2e2eb546811b0f6e9f45d6a6f14be1ef53e8bad5588d7c3df2cd175aab11af879f45de2b546831f2f6e9f45e2cb546b803456e9f45d6a536c3dba7ccc5aa34a6f94b74fa2f015aa35f336e9f45e1cb546be5edd3e8bad51a537c3dba2ef671ad51af87b757ea7175aa35f0f6e9f45d988d37be1e7d175aa350e5070061f0d5f8bad51ad87b75327d175aa35f0f869ac5d6aa546be1f013e8bbf5608d7
  | 6, 14 => 0xc3dba7d268bad51af87c34fa2ef15aa35c0187b74fa08b529b666dd628bad5608d70061edd175aab10cd87c34d62eb5468ddf0f6ea9c5d6a81023e1edd689f45d6a8d7c3dba7d175aa3442f87b74fa2eb546949f456e9f45dfab546be1edd538bad50e817c3cfa2ef15aa951af8fb759a7d175aa35f0f6e9f45d4a8137be8add3e8bad51a537c3dba97175aa1cdef87b74fa2eb5469adf0f6e8bbc1c8b546be1e7d175aac10e6f7d05ba7d175aa3502f87bcdba7d177e9bdf0f6e9f45d6a8d02be1edd3e8bb796a8d7c9dbacd3e8bad51ae00d1dba7d175aa35b0f769f45d6a8d3dbe1eb33e8bad51a067ccdbaa73e8bad51af87bcdba2ee45aa35c0187b74fa2edb37b0030f6e9f45d6a556
  | 6, 15 => 0xc3dba7d175aa1908f8fb74fa2eb546831f0f6e9f45de0ac46be1edd175aab11a8670061eed3e8bad4a6d87b74fa65175aa35f0f6e9f45d6a8d08be1edd3e8bad510797c3dba7d175aa345ef87b759e7d175aa35f0f7c9f45d6a8d40be82dd3e8bad51a8c7c3e1a2eb546a1d02e00c3dba7cb54305180187b745d6a8d06b64edd3e8bad51a0c7c3dba7d175aa3480fa1b74fa2f075aa35f0f79a9cd62eb546be1edd3e80b316a8d7c3dba7d175aa811ae00c3d667d17468ddb0f6e9f3318ab546be1edd3e8bad51a257c3cfa6b175aac51ae00b74fa2eb546805b0f6e9f45deeb546be1edd3e8bb6d1a6f7c3dba7d175aa34aaf87b74fa22b5469bdf0f6e9f45d6aa346be1edd3e70b316a8d7
  | 6, 16 => 0xc3dba7d177b234def879f45de2b546811f0f6e9f45d6a8d3ebe1edd3e89ad54a8d7c3e027d17582891af87b74fa30b54687df0f769f45d6a8d29be1edd3e8bad51a247c3dbaa7398bad51ae00b74fa2eb546801b0f6e9f3316a8d133e1ef93e8bad51a3e7c3dbac5175aa891af90b74fa2eb5469edf0f6e9dc5dfab546be1edd3e8bbf56a86700682dd175aa3418d87b74fa3efd5a9bdf0f3e8bbc56a8d1bbe3edd3e8bbf56a6f7c3cfa2f0e5aa346ae00c3c5d1a3706011b0f6ea7cfa2eb543b8030f769f2d51a146d1dba7d1789ad51af87b74fa2eb54314df0f6e9f45dfae437be1edd3e662d5608d7c3de67d175aa1cdee00cccfa2eb546a1d80187b74fa2ef637b61eb33e8bad51a7b7
  | 6, 17 => 0xcf5ba7d1780ad51af98b74fa2eb557a35c0187accf96a8d0a361edd3e8bad5328d7c3e1add175aa04def87b74fa2eb54f235f0f6e9f45d6a8d153e1edd175aa34c8617c3dba7d175d2d51ae00c3df22eb546831b2f6e9f45d6aa146be1ef36e9f3316a8d7c3dba7d1779ad4def87b759a7d177e9bdf0f6e9f45d6a9d43b8030f599f45d6a536c3dba7d175aa3410f87b745d6aac469fdf0f6eb345dc8b546be3f0d6e9f45d6a8d7c3e02dd538bad502f87b74fa02db5aa35f0f6e9f45d8eb546be1f076e9f45dfa6f7c3cfa2ef378ad51af8fb74fa2f155aa35f456e9f45d6ab046be1eed3e8bbf56a8d7c7dba7d175aa951af87c1dba2ee45aa35f0f6e8bad51a6f30be4f0d6e9f45d6a8d7
  | 6, 18 => 0xc3dba7d175aac10cf87b745e0eb546a05f0f6e9f45dfa6f063e1edd3e8bad51a107c3d667d177ead51af87b745de0b556235f0f3e8bbc5c4b546b8030eb54685018046c7dba7d175aa346ef878bbf5e2e45aa35f0f6eb34056aa546b8030f3e468dc28046c3dba7d175aa347ef87c35ba2ef05aa35f0f6ea94fa2eb5443e8add3e8bad5448d70065ef93e8bad51ad87accfa2eb54694df0f799f45d6a8736be4edd3e8bad51a3770061e2eb52983008d87b74fa2eb54689df0f769f47d6a8d37be1edd3e852d51a7770061e7d17298dc08d8fbb4fa2eb5469bdc018bb74fa2eb546b61edd3e8bad51a5a7c3dba7d1d8bad51ae00c4dba7d17468ddb0f809f45de6b546be1edd3e8bb094a8d7
  | 6, 19 => 0xd14fa6b17872d51af87b74fa2eb546829f0f6eb34f998b546be1e6b17872d5588d70061e7cb52985008d87bccfa2ef65aa35f333e9ac5d6ab046be1f076e9f3316a8d7cf5ba7d177fad51af87c35ba7d177e9bdc0187b75162eb529b0030f6e9f2d51a736c3dba7d175aa3498f87b74fa2efd529bdf0f6e9f45de6b536be1edd175aabd1a817c3dba7d175ead51af87b754e2f0e5aa05f0f6e9f45d6a8d3d3e1edd3e8bc056a887cb5ba7d175aaa91af87b74fa22b546a05f0f6e9f39198b546be1edd3e8bbd91a6d7c3dba7d175aa34d0fa2b74fa2eff5aa35f0f7d9f45d6aaf46be1ef3519f45d6a8770061edd175aabd02d93b74fa2eb546a1df0f6e9f45d6a8d21b8030f6e9f2d51a5f6
  | 6, 20 => 0x61ef33e8ba1c6ed879f3f5e2cc5aa35f0f6e9f3316a8d063e82dd3e8bad5608d7c3dde7d175aa34f0f87b745dc8b546a1df456eb34fa2eb546b8030f6e9f3311a6f6c3dda7d1752a34def87b75427d175aa35f0f6e9f45d6a8d383e1ec5175aac11a877c3dc27d175aa343ee00c3cd62f135aa3580187b745d6a8d413652dd3e8bad5588d7c3dba7d177e9bc6ef87b74fa0eb552a35c0187b74456a8d063632dd3e8bad51a6f7c3e02c53e8bac11af879f45de2b54687df0f6e9f4a22efd5abe1edd3e8bad5228d7c3dbabf3e84ad51ae00c3dba7ce152a35b0f6eb145d6aaa46be1edd3e8bad51a177c3dba7d175aa3506f87c04fa2eb0468f1f0f6e9f4296aa546be8add3e9445d6a8d7
  | 6, 21 => 0xc3dba7d175aa48def87b74fa2eb5468d1c0187b74fa2efd3230032f6eb345d588d6c3dbac5175aa346ef87b74fa2eb5468cdf0f6e9f4922eb540be1edd3e8bad5126f7c45ba7d177ead51af87bc4fa2eb5469fdf4179b74fa2eb546be1edd3e98c394a8d7ccdba7d175aa3502f87c35ba7ccc5aa35f0f6e9f45d6a9546be1edd3e852d51a047c3dba7d175aa3440f87b74f998b552a35f0f6e9f45d6a8d2ebe8add3e8bad51a0c7c3e027d17582b11af87b75227d175aa35f0f799f45d6a873dbe1edd3e8bad51a7e70061e7d1775ad51ad87be4fa2f015aa35f0f6e9f3f598b537be1edd3e8cc5d6a8d70061ef3175aa1c18d87b758a2eb552a35f416e9f45d6a8d3b3e1edd3e8bbf55e8d7
  | 6, 22 => 0xc3e1a6b175aa34def879f45de2cc5aa35f0f6e9cc5d6a8d40be1edd3e8bad54a867d15ba7d175aa346ee00c3dba7cc75aa35b0f6e9f45d6a8d16be1f016e9f4296a8d7c3dba7d1770a34dee00ccdba2eb546831b0f6e9f45d6a8d05be1edd3e8bad5308d70061f0d175aa341ec00c9dba7cb552a35b0f86a7cd62eb546be4edd3e8bad51a5c7c3dbacd3e8bad510e00c3dbacd17468f9b0f6ea9c5d6a8d3fbe1edd3e8bad51a1570061f0d175aa34fed8db74fa2eb546a05f0f6e9f3316a8d1bb8030f799f2d50e146c3dba7d17612348cf87b74fa2eb546819f0f6e9f4d612b546be1edd3e88ad51a167c3dd67d175aa3502f87b74fa47175aa35c0196b74fa2eb546b002dd3e8bad51a036
  | 6, 23 => 0xc3dba7cb546990bef87b74fa2eb5468c1f1f6ea5cfa2eb546b8033d6e9f45d6a8d60065edd358bad51ad87b74fa2edb5a9bdf0f6e9f2d51a6f2fbe1edd3e8bad53e8d7c3d4e6b17872d51af87b74fa2ed25aa85f196e9f45d6a8d3dbe1edd3e8bad54c8d7c3dba2eb55623462f879f45de2b5469bdf0f6e9f45d6a861bbe4edd4d9f45d6a8d7c3dba6b175aa349ae00c3dda97175aa35b0f86afcd62eb546be1eed3e8bad5588d7c3dbaad3e8bad51af87b74fa4b0a5aa35c01879f45de2b537b61edd3e97ad54a8d7c3dba7cb552a345cf87b74f94a8d3d9bdf0f6e9f45dfa6f0fbe32dd3e8bad51a6a7c3dba7d175aa4d1af87b74fa2eb552235f0f6e9f45d6a88063e1edd3e88c056a8d7
  | 6, 24 => 0xc4dba7d175aa346ef87b74fa2eb546951f0f6e9f45d6a8d133e1edd3e8bad51a857c3dba7d1f5aa34d8f87b74fa2efd661bdf1f6e9f45d6a8d363e1edd3e8bad51a7170061e2ef1722d51ad87b74fa2ebc5aa35c018fb74fa3eb546b61edd3e9445d6a787c3dba7d175aa3492f87b74fa3eb546991f0f729f45d6a8d26be3edd3e8bad51a647ccdba7d175aa3516e00c3dba7d175aa15b0f6e9f45dc28d353e1edd3e8bb596ab07c3de6dd668bab11af97b74fa2f0e5aa35f0f6e9f45d6a8d15be1edd3e8bbb56a8d7c3dba7d177c2d51ae00c3dba7c531b851b0f6e9f3316a8d0fbe4edd3e8bad51a6f70061e2ee45aa3408d87b74fa15085aa35f0f6eafc5e02b546be1edd4b9f47d6a8d7
  | 6, 25 => 0x61edd3e8bc256a8d7c3dba7d175aa3488f8fb74fa6b175aa35f276e9f45d6ab346b803136e9f45d6a8d6c3dba7d175aa3490e00c3dba7d1f7e9bd8018fb74fa2efd37b64edd3e9ac5d6a8d7c3dba893e8bad51af9bb74fa2eb559235f0f6e9f45dfa6f323e1edd3e8bb6d6a6a7c3dba7d17622d51af87b74fa2eb5468e1f0f6eafcfa2eaa46be1f0d358bad51a7b7c3dba7d308bad51ae00c3e1a6b17468ddb0f6e9f2d51a7b253e1edd3e8bad51a097
  | 7, 0 => 0x61edd3e8bad51a3c70061edd3e8bad51a357c3dba7d175aa951a378c3dba7d17872d5448d80064edd3e8bad51a7b7c3dba7d175aa3418048c3dba7d175aa350e0c8c3dbaa73e8bad5608d8c3dba7d175aa34f66f80061edd3e80ad54a8d70061edd3e8bb096a8d70061e7d177ead51a0470061edd3e8ba751a377c3dbad53e8bbf56a8d8c3dba7d175aab14a8d8c3dba7d175aa346e0c80061edd175aa34de0c70061edd3e8ba34de377c3e1add3e8bad54a8d80061e7d175aa34a6047c3dba7d175aa346e298c3dba7d17872d5608d80061edd3e9445d6a8d70061e7d358bc396a8d7c3dbacd3e8bad51a048c3dba7d175aa346e358c3dbacd3e8bad51a878c3dba7d175aa35026c8000030f3e5aa34280460061edd3e8bb916a8d7000030f3e8bad4a6046c3dbacd3e8bad51a378
  | 7, 1 => 0x30f6ea5c5d6a8d6c3dba7d288bc396a8d80061edd3e8bad51a507c3dba7d175aa350e3780061edd3e8bad51a787c3dba7d177ead51a6f8000030f799f45d6a876c3dba7d175aa34de5380061e7d175aac11a0470061edd3e8bad51a1b7c3dba7d175aab11a0480061edd3e5aa34de1470061e7d175aac11a8770061edd3e8bbf56a6f7c3dba7d175aab11a878c3de6dd539f45d6a8d8000030f6e9f4456a8d6c3dba7d358bad51a818c3dba7d175aa350e788c3e02dd669f45d6a8d80061edd3e8ba346e2e70061edd3e8bad4de537c3dba7d175aa951a0480061e7d177ebc56a8d70061e7d1780ad51a047c3dba7d177eb316a8d8c3dba7d175aa951a8780061edd3e8bad5548d7c3dba7d175aab11a378c3dba7d17873fd6a8d80061edd3e8bad51a297c3e1add3e8bad51a378
  | 7, 2 => 0x61edd175aa34f60c70061edd3e8ba34f63770061edd3e5aa35021470061edd3e9aad51a147000030f6e8ba346e0c60061edd3e8bad50253700003336e9f45d6a8d6c3dba7d175aa951a4180061edd3e9ac5d6a5370061f0d6e8bad51a8170061edd358bad5588d7c3dba7d17872d51a0c8c3dba7d175aa34f66a8c3dba7d175aac11a6f80061edd3e8bbcd6a8d7c3dba7d17752d5588d80061f013e8bad5608d7c3dba7d1780ad51a6f8c3e02dd3e8bad5588d8c3dba7d175aa35027b8c3de2dd3e8bad51a818c3dba7d358bad51a7b8c3dbacd3e8bc396a8d8c3e02dd3e8bad54a8d80061edd175aa35020c70061edd3e8ba35023770061eed3e8bad51a6f70061edd358bad51a0c70061edd3e8bad51a4a70061edd3e9ac5d1a3770061ef33e8bad51a877000030f6eb345d588d6
  | 7, 3 => 0x61e7d175aa951a047c3dba7d358bad5608d80061edd3e8bbf51a3770061edd3e8bad51a417c3dbaa73e8bad51a3780061edd3e8ba34a6377c3e12dd3e8bc056a8d8c3dba7d17872d51a878c3dba7d358bc056a8d80061edd3e8bad4f6537000030f6e9cc5d6a8d6000030f6e9f2346e146c3dba7d175aa34a64d80061e7d175aa3418047c3dba7d17872d51a3780061edd3e8bc4d6a8d7000030f6e9f45ca63760061edf6e8bad51a0c70061edd175cad51a0c7c3dba7d175aac11a6d8c3dbaa73e8bad54a8d8c3dba7d177ead51a8180061edd3e8bad4a64d7c3dba7d17872d5588d8c3dba7d358bbf56a8d80061ecd3e8bad51a047c3dba7d175aa3502538c3de6dd3e8bad51a6f8c3dba7d17872d51a788c3dba7d175aa3502598c3dba7d2f8bc056a8d8c3dba7d358bad51a538
  | 7, 4 => 0xc3dba7d175aac11a7b80061edd3e8bad5248d70061edd3e8bad51a5770061edd3e7ead51a1470061edd628bad5608d70061edd3e8bac11a3770061edd3e8bad51a897c3dba7d17782d51a8180061edd3e5aa34a61470061edd3e8bad51a5c7c3dba7d175aa34de0c8c3dba7d358bbfd6a8d80061edd3e8bbf56a537c3dba7d1770ad51a7b80061e7d175aa346e0470061edd1780ad51a0c70061edd3e8bc051a377000030f6e9f2d4a6146c3dba7d358bad51a0f80061edd3e7eb316a8d7c3dba7d175aa35027f8c3dbacd3e8bad51a6f8c3dba7d358bad51a7f80061e7d175aab11a0470061edd668bc056a8d7c3dba7d177ead51a7b8c3dbaa73e8bad51a048c3dba833e8bad51a378c3dbaa73e8bad51a8780061edd3e8bad51a1f7c3dba7d175aa34f65380061edd3e8bad51a467
  | 7, 5 => 0x61edd3e9bc5d6a8d7c3dba7d358bad5548d80061ef36e9f45d6a537c3dba7d177ead5608d80061edd4f9f45d6a8d7c3dbaa73e8bc396a8d8c3dba7d175aa350e6f8c3dba7d175aac11a538000030f3e8bbc56a8d60061edd3e8bb316a8d7c3dba7d175aa751a378c3dba7d1780bf56a8d8c3dba7d175aa34de3780061edd3e5aac11a147c3dba7d1780ad51a5380061edd3e8bad55e8d7c3de6dd3e8bad51a7b80061edd3e8bad50e6f70061edd3e8bad5605370061ef36e8bad51a0c70061ef36e9f45d1a3770061edd539ac5d6a8d7000030f869ac5d6a8d60061edd3e8bc056a537c3dba7d176dad54a8d8c3e1add3e8bad51a6f80061edd3e8bc1d6a8d7c3dba7d175aa951a6f8c3dba7d175aa34f6768c3dba7d177ead51a538c3e02dd539f45d6a8d80061edd3e8bc296a8d7
  | 7, 6 => 0xc3dba7d175aab11a3e8c3dba7d177eb916a8d80061edd469f45d6a537c3dba7d358bad51a3780061edd3e8bbd96a8d7c3dba7d175aa34f60c80061edd3e8bb096a5370061edd3e97c5d6a8d70061edd3e8bad51a2e700682dd3e8bc056a8d7c3dba7d175aa951a6a80061edd3e8ba346e0c70061edd3e8bad96a8d70061edd3e8ba346e2970061edd3e8bad51a6c7c3dba7d175aab11a8180061edd3e8ba346e357c3dbacd3e8bad51a7b8000031f6e9f45d6a8d60061edd3e8bad51a6470061edd5f9f45d6a8d7c3dba7d358bad54a8d80061e7d17872d51a87700003276e9f45d6a8d6c3de6dd3e8bbf56a8d80061edd669f45d1a3770061edd3e8bb6d6a8d7c3de6dd3e8bad51a538c3dba7d175aa346e2e80061ee36e9f45d1a3770061edd3e8bad53a8d70061ef36e9f2d51a147
  | 7, 7 => 0x30f6eb145d6a8d6c3dba7d177ead54a8d8c3e1add3e8bad51a5380061edd3e8bad4a64a7c3dba7d175aa951a5380061f0d6e9f2d51a1470061f0d6e9f45d6a5370061edd3e8bad51a6a70061edd175aa350e0c7c3dba7d177ead51a0c8c3dba7d175aa34f63780061edd3e8bbf51a6f70061edd3e8bad54a537c3dba7d175aa34a60c80061e7d175aa3d1a0470065edd3e8bad5588d70061edd3e5aa34280c70061edd3e9cc5d6a8d7000030f6e9f45dfa6f6c3dbacd3e8bbf56a8d80061edd3e8bad4a60c7c3e1add3e8bad51a7b8c3df2dd3e8bad5588d8c3dbacd3e8bad51a538c3dba8d3e8bad51a5380061f0d6e9f45d1a377c3dba7d17612d51a538c3dba7d175aa350e8180061edd669f2d51a1470061edd3e8ba951a377c3dba7d175aac1448d80061edd669f45d6a537
  | 7, 8 => 0x30f175aa3418046c3dba7d177ead51a1f80061edd3e8bad51a0f7c3dba9f3e9ac5d6a8d80061edd3e8bad5648d7c3dba7d175aa34a64680061edd3e8bad51a7f70061edd3e5aa951a7b7c3dba7d175aa34f65c80061edd3e8bad4a6467c3dba7d175aa34de6c80061edd3e8bb856a8d70061edd3e8bad51a8670061edd3e8fad51a6f70063edd3e8bad51a6f7c3dba7d175aa34de648000030f6e9f45d6a866c3dba7d175aa95448d8c3dba7d175aac1588d8c3dba973e8bad51a6f800003456e9f45d6a8d6c3dba7d17872d51a818c3dba7d177ead51a378c3dba7d175aa34a6378c3dba7d1780ad51a1b8c3dba7d175aac1548d8000030f6e9f3316a8d60061edd3e5aa346e147c3dba7d175aa34a64a8c3dbab13e8bad54a8d8c3e1add3e8bbf56a8d80061edd3e8bad4a6377
  | 7, 9 => 0xc3dba7d175aa34de6a8c3dbabf3e9ac5d6a8d80061edd3e8ba951a6f7c3dba9b3e8bad51a7b80061edd3e8bbfd6a8d7c3dba7d358bad51a6f80061edd3e8bad5448d7
  | 8, 0 => 0x30f6e9f45dfab546be1edd3e8bad51a5370061edd3e5aa3428c00c3dba7d175a94db0f6e9f45d6a8d3db8030f6e9f45d1a376c3dba7d358bad51af87b74fa2eb5469bdc01879f45d6a8d02361edd539f45d6a8d7c3dba7d17872d51af87b74fa2eb546a1df0f6e9f45d6a8d1bbe1edd3e8bad5588d7c3e1add3e8bad51af87b74fa2eb552a35f0f6e9f45d6a8d063e1edd669f45d6a8d7
  | 9, 0 => 0x30f6e9f45d6a8d6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xefe000b2e9323015d33943f4a676b13e9898c56471adcd4d5ce2534642f1f0c5206e8d14184a60340c5730b408a2bffb07144212
  | 4, 0 => 0x7ea983ed7e6418137b94aec1791376167813fd0577e2f2277726a3c67488125073509b3671de045a6ce3118968151f90646d79b86043930460177f935f30ffd45d1b61445d04b81b5b130d6a56fe02935427e10f53e0542450bd624c4ea119234e24aa0d47b2e83745be984c438fb3354188708c4163881e410030153d1a83f23b6c480d3a11d9fb3721daf935bf825d353b6a833323fbc232560aea2f2fb33f2e927bea2c42e87e2bece9c42ab841562659dfd725884baa230439d92153fb40183c25541553aa8212e30f00100324620e37493f0e1966ad0daf08c80d19375d0bc577e209b5776c0834ced6057c4b4c0470620d03f5abd40122c2bd00cfb318
  | 4, 1 => 0xfee3cc22fa67a7ecf8e2a28df626593ef26b2ce0f1deb1dce2cbc8e3dbe5c5bbd8f627fad7133d1ad46f6b3ad315aed9c6d4236bc5ad0911c2adf8e9bda5e55eb9e78a1fb7c770adb4906475a992f292a4a6f9c0a0b9bcc6a006de2a9fd91a519f7e9db39b5040ab9adb481598193473981063f69790a3d396c246af956defa694a2700e92914d3e91da6b4b83efb032
  | 5, 0 => 0x100e0ab9100af16e0f5459c60eaab00a0e9bb2290e54e16d0dc935280dc46eb20db3c7220da0008d0d31a9330d0f2afc0cfb98b80caae3780b2bf5800ae700770aadf1370a5b2b1b0a3f85390a1f050409b4bdb6098d34e508d1c2d907e2a1cf07b35a25073659460713049306c99f7606ae18cf0647155d0638f3d605ed3ed305ca1e2905a4557405711d98052d84ca04b8223f049fef1c048c0009045a20520422a37b03fa519303ddd8ca03b9bafe03a76333039e6ae303972688037d2dd40334652f02c8faa502c48e2e024e6eb90249a921021eab3201e1969801dd42ac01c2e83801595621010b8131009ec1c60095c0ec0089e6f10086f943000f4598
  | 5, 1 => 0x227394f322313bc221d1615a219e56ca216845b0215e916520faed1f2077255c204584c3202a5bdb200b81a31f47961c1f2bf1bf1e8ed7e51e8859c91e8162e01e7704d81da840951d7321db1ca83b9c1c801c051c7ff2171bf638981bd044a91bccb9bf1baf8ac11b94c5861b628f8d1b0ca4601aad93041aa1279c1a79b7151a40da981a3c15a319d1c8ee199eed3c18ce5bf818a16dcb1838ef111813ef4617db955d17c4a43417a91fde17894ed71744bde917142f0d170b041916f412f0160523d11603259015c5b92414dd1ac5149c9af6146f5111138e67631303f78212b62dac115dca4010e814ce10db224c106c91a51066a757105bea15104000fb
  | 5, 2 => 0x310b8f3030d52f973035c4f8302d9c533004f75e2fd75da92fce67292fb65c842f6d960f2f5491d82f4a54aa2f0e9cef2e859b2a2e7bdbed2e6ed8952e69e2c02e42221d2e2632182e11d7512df5ca602deeb84e2de1a2492d36ffcc2d2cf78d2cde7bd72c5321122c4867092c3f7d6d2bf8d81f2b5a29a82b2c3fbf2a8edcd929cd8dd0297d929a29641e8928d57b8528b5fc812851b474283b464828150ed22808ba4a27d2b37227adae0727a3afa92798fc24279308192781dbcb274e80b1270ea73d2685a11a26279b9c2603f0e225b93103255c0fe525126b7a24e3283e242fe577242aa95b239a91562382c6f92329e8cf2319e5a12296e3bf229206ef
  | 5, 3 => 0x49547760492995a148f61f5c48b259ba47cb057d478dfe65473da05e45c705b944a71c9844a1f9bf447d106143de2cce43c998df439110f64389746c4367b6e542dbab43427e220c42343cb8417ffcd84137220340a6d5c4405565f1404047833f9a4c703f84d4ad3f03aa823f027ef73ef8f5443ef8ac513eae81eb3e9bcf813e64a6ba3d5bf7653d4718933c88ce3e3c5a5c043b9d6a383ae10970398e817a3978184d38de75f737ee4d6a378ace8f3782f12e3729af8436efff7336b99393369e8bfb35f6660335f4a25a35ab01de35a18cdf359799ca34cdd0013491dd043461e31a343d263034128ba033fb9e2833bcff5e32e6a8c5327f60ff31c434cd
  | 5, 4 => 0x5e017cbd5ddaa05d5dc46d155c9c6ec55bb434d55b666bc15b2792c85a9dd41d59bbdac2595436b7594b944a5870126d582c796e5814725457bdf3bc56d1779356caad9356b8fda556a6d44356a2a9dc5646b090563c410f56399cfb5635744555e9690d55205b7554d88e38549e05bf54981afe547dd7dc54607f98531e689c5312aea852fc83c2526730bb51134f6250e8ac8f50cc4ca2507871f15024b5c950231d2b501268054f7a18a74f2516d34ed5dc664e9ade784d2119a24d0e4c5c4c7e24a24b794ebe4b6f681b4b2b7c424b0f55644af124e64aea74a94ac127924a71fc164a1aab9f49fcd37849f4205e49e1c72b49c32a5d49b0b29249a44d75
  | 5, 5 => 0x7b0583bd7a2d12ef78f824b378bc9a1377e9c67c7794efa677199eab76c6803f76585ea275ca8abd7487519373bd5936734299d2733dc1d5732267ca7252efa071dcd02b71b25633717fa84f7134ab4370cf1c0c70983fe0704bbe5e7015ea2a6efca8a46e74682d6e7053f76e1338d36e00e0986d1351476cfe603e6c2a501a6c0043a76b9de2696b746b0e6a9210fc6a39e3ee6a1d2eb269f77960698ff1826965d4a86827ea846825f4f96772fc08672d5abb66be8e85662da31265d02bf9651de87f64e60ab364cfbf22643be10b63b039a96305e2d062e2fe6d62b537d762af54fd6000a46e5fca43025f08233d5edc0ff65e7e46ee5e4a6aff5e49a3cd
  | 5, 6 => 0x9e03424b9dff37769df3d34f9cc125d49c65a52a9c51bdaa9bb4528399f9bb9699ae633c9868cee89831338298033ec0971ba12597124692968b2d2994e6463394d9b8ef94814be194755b4392dcf5a992dc31169292e19a927a0bc692623a409254704b915e7b32915696849130403290ca1ae29092417e8f5255a68f0b048b8e092ea88da7d4a68ce8505e8c71c8a08babe7ee8b6611858a9adb568a8f995c89a349d0879cb58b873d548386fb7bd186b8fec1859cace3851e12458507d5ed849fd2d8847799e9846fe888845f8381845c8d32844e73d883558897833c6b8882dd4ccd825fcb3f7fdfab337fd3258d7e7fb9737e54e6537e2823657daf282f
  | 5, 7 => 0xcc967f8dc7e01968c7ab2900c6bbbd18c69b6e3ec623921fc537f675c511a762c433631fc42e9decc3f59b16c3f4af4ec39030d6c256a19cc020f444bffa31b3bfb1ca01bf803eccbebb0253bcfdd93bbc351894ba7d3f45ba6370a2b8897756b84a1d8db69918cab4e24e22b45b9a23b44e20b1b3b916b9b39ec913b316889cb2b70392b1bb8747afc859aeafa74f5daf28ade2af007673ad7b395bad217ca0acba7c0cac914d76ac5fce28ac157bd7ab8c627aa908e6d9a7999426a6ddf5f0a6d3b91ba65ea6cfa53f508fa43eb22da3d2f101a2e067afa2c32df8a2bc75c1a158afcb9ff310269f4a444d9f2874b99eea1c5f9ed3d38f9e6fc99d9e656ef4
  | 5, 8 => 0xffd5903dff373654fee3cc22fbe802fbfac04dc7fa982136f8f3849bf3a55d24f26349dcf19ad27ef0e733b5f0886497ebb2b946e9a13ec9e905cc4ce7a94cbbe6f16043e65d3461e58219f4e5618be4e3b3a247e2785063df17376cdd1bed01da3d5ba0d9f80c1cd9514693d7133d1ad6521ee6d5ebf23ed4531cb9d3c34a98d39d1e4ed37409ffd0cbe70cd09bce67d06a130dcfd368a5cf3b8944ce8421f7ccb6e2fd
  | 6, 0 => 0xb87207c0b0989a30b011fa80a9a563f0a8695ac0a66887b0a6603ac0a3117010a077e700a00b44409d6748409a2cca609919fa709835952091b873508c66dac08b783a108a6dc11081d858407c74e8607b7c565076308370762381d074c20130709d0ff06e8dfa706e6d17d06be0cea06bc43bf068e3533067799bc065efca106034eab05ca1e2905bf5b3005730540055bc698054822380532bd67051a614504e7d36e04ba152a04a2817f0487753204631cbd0454d5ff03eda5d7039aa7210392f793038fa33a037f6ab002b6c56a02810474027ccb4e026b8c60020c27d701d06dfc01b4350b01b1cce70162573b00baed3700ab066d0090f9b500681d5c
  | 6, 1 => 0x16983c731664a5cd165673ff16398c3d162f3b561600a68c15d90cdf15bb15c0157ce0f8156a651b153298d415100ebb14ec5cda14e6e8fd149df5011495000714717dc21469e08714416ccb14268cec13ffdd5313fa7cbd13eca4e713db4e8a1339f5a11303f78212e0d22d12d5c3fc12cba8c112b2732212a426b212441ba5123139d0121fbcec11fbec5111edd82310f0573910efb72f10db224c103c649a0fdf71b10f8fafe50f55f6150f3f04ec0f2157a30f028c460f0241740ea1a6770e7efd8a0e4834460df6ce690da0186e0d9441a70d8a08ae0d46c6740d3085120d1c9c500d067be40cead73d0c9df22f0c8b6f840c5e09960bcd98860b9d98ae
  | 6, 2 => 0x25d7ae522581f1c8257f8adf2566b56024a1166823acffe623761143236453542355a11c232f4c052300117622e8976a22d03d3f228ead2b21e1cd1921e09549210b0cc120c77d78207624e320667d16205d61252035a3a0202d9d6f2002120d1f68bb921f3c13541eeffa161ecba18c1e9956211e49930f1e3a2fb21e2ef27a1df0ceec1db53e321d8c30f21d8bbedc1d6bc9511d66f8e51d64a24c1d2176341c3d3d711bbbfe571bacb0491b4222d51b2e12d21b127a9c1ae705c41acfcb9a1ace442f1a9bdfa61a618a5f19fd227f19ee1a4b19eb476619e48d1c19e02345192089a218ecf30318ec20ad18b5ac6818754dd71803d36b17f20b3b17ee5525
  | 6, 3 => 0x32bf642032857dc03227235a32237138322044b231f2779d31ed261b31ce586a31bcc5b631ba7607318ccf7c31870fc53107cffc30f3583d30f165ec30964cad3082fd3c306fc7223015d96c30024b8b2fc66df22f88b5cd2f7c2f7c2f5c3ab02ec37aba2e7bdbed2e0118372de4050a2cfbde192c7416f42c62ddab2c283c432c20ded62ba89bc62b985fbf2b67e2172b5a29a82b5540c82b48cfb52b1fedc92af998b22adca8d22ace403a2a6cae2a2a5e218829d03a6529859ead29386c182928835028ece64028d8593228d57b8528c750a3287495ab283485df2827add22827753d2818651d26c2322826b26c25262e319c262a8a59261d598725d7eb62
  | 6, 4 => 0x3f5289903f3cd66f3f0372a63eacbcb13e9c15213db6eac03d9bc30e3d75322f3d29f6e13cfc56993cf16c9b3ce28e6d3ccebb2b3cc808cd3c6be23f3c0d8b693bd4c64c3bbc855d3b69a6583b18336c3af0f2c73ae41dea3aa81f1b3a89b0cd3a81d3ee3a77a3893a427bf039bdcadb396cd2ce391e793f39009f5938c0110438a02d983889fcf23823fe1737ed5f3737d401d737baa83b37b1f00a37933d1c374d70f33732e8a337321cf136e617a236cfa54f36a2a3d636598b253649ceb93646289a36243df63599bf95358d3759351b009834facb30342682a0340fd74f33b148a43370fbeb33363b2d332dc9da331c1030330ba72d32f04a7e32c308e1
  | 6, 5 => 0x5031dadc4fc6c6d14f5b1c1b4f3fcb994f06f8124de83ed54dbf84df4db9bcdb4d8533614d3ec8594d2e74034d28d7064d16d7fc4cecece44ce23c1b4cb892a84c3952df4a98a0144a5b85124a45476f4a1c73b449f42a2f49f0315a49ca2d2d49c3f353492995a1487801224847ddf5476778b447480e6746e5d07446d59a2646153f3045f3d37e45b659f74584e8f5455189cb4509efef44f9a67a44f7c55644d8a7e544c1030c447d10614442f12444317fcd44293c0c42dd7af2425c273e4253895042154c9242064c5f4203c26c41e38929417d7fec41769ecd414fcfcd414c1e1e40f658b840c2ac2e3ff73e693ff072af3fb580993f9d2c073f5ecbd6
  | 6, 6 => 0x5efa945b5ec081f35e94fa405db3af205d79b2145d57f6cc5d38e2e45cf32a345cdc7b425c6d91025bfd89815b772ad85b62f0665b0e3e765b0a00135ab316375a40ff165a2d6daa5a10b47359e4efde593b190559118a1c590b319658adf56658a077d75891bc995840ca5458350e0658018d6f57fdb23357d4e9db576183c857540a4d5743ce18574211b056e980b256caad935678a62455a3b7b155a0eec15517e7c1550d343c54ac88c8549563e95482df55546afde8546114e55433477a53235d0452e9fa8952c57da952aa3bd85262ecc151d3d68c5170cc58515e6a74515cff7f5149f5e250f3e24e50e5d48a50e3a8b950cb4278508ad0b4507c37be
  | 6, 7 => 0x6ceee4c66ceab6616cd581746cbfbbe66c1e860c6c11b8636ba4b37d6b97181c6b61859a6b4147c26b1bb6cb6adaea706ac11ca76ab2acfc6a824df16a42936e6a17a6ce69d21b5769d19c5b6937694a6922f266690d90db68b6acc4689554556810c50067e4c1ee67463aa0673ec0b4672b4e55670eeeb566e5163f66410be66603317e65cff2876557b8256554d2a564f56f3964b9b55d64b58b0464970d8e649425416466388f6464378b6386ff246368da726348196b633b859261af3c8b61978f6a618f701a6186c3b8614f42406142816061274f5e610778e160ad800f609ff678605471336032a2a95fdb33e75fd5cfb85f8bb8225f7474075f6101a8
  | 6, 8 => 0x7d530fab7c8ac20b7c7e2c277c7849e37c76c8907c2a10ca7bc9909c7b831e847b6ca9987b5120cd7b1293707b039c8d7a987efe7a7f376f7a095f17792e8d667911180178f8402578e3a033788d3b3e783d19f078355faa77b4bd1477ae2396775a90f8773fb54876b1859a769dcdb97626232976128c5a75fa1a2b75e5184b75cb2d4575cb1a2075bfbdb174e084f574d88d10742ffd6c73e8d2b973c633b273a5639173436df173298213731f4d48728ef109726c6ce4721631d771e255e87177eb6271078c0f704da5f47036facb702817316fce9b0d6fa5a4ec6f6e24cd6f6824296f2d5ae86efe56aa6e3d62146e157cb96e123c476e00e0986d42aa03
  | 6, 9 => 0x94ca0d76945c1242945b849e9300ee2a92ac404591b01923918d245e918a70c5918163198fc459428fa10ffc8f87e16c8e8fae508d5d412d8d231e328cbc22d78c56cda88c2269988c2064ca8bfe74c98b9fa002894d973a88daa3d98855cc7987a5e06f85d9e03e852b7f8c850a74bd84f1d62a84b1b4048495bb77847799e9842fa3f7842bc5638421d46583c1b65983add51383a9ac5d8399e3df833f3659830aeeab8294938d828f3e41828b43ba82599610824cc650821473ce81db40d3811863de80f8da1380a01bed8062cbb87fef97987fea20d77fe7a7877fe710127f3ba4f97f1716437e16e1377e0685ff7dbcd7a47d9ea03b7d98ede17d69bf09
  | 6, 10 => 0xaf6ab4e8ae9cde87ae17c869ad97f305ad462d9aace09eb9acd2122bac0e4855abc91e6bab6fc39baa77c583aa10f190a9d0dd62a9a0a671a9314853a7c82db9a7bbd5c2a7398e5ca7224ac0a672451aa66efc41a420b50fa40ab5c9a2d3e82ba2bc75c1a284c7aba14a65fea108ba78a0898f40a0616218a0124589a009b3899fd59ca19e0c77f89dfe21949db18b0a9d1be40f9cf55dbf9ccfa8249cc125d49c3d5ca59bff43249b55c5d19b09dbe09afb499f9ae48a829ad7bc049ad7ad509a420caf9a11b5fd9983013c995df18598ebcbc398b91f5b989fc0d69865c86f9722f93f96d442959611ab9e95e05d0d95c2948b956ad71c9565ee0b95464620
  | 6, 11 => 0xd7253ce8d71564f7d70f1858d686b7a0d38e56a5d242fe18d19c388fd10ef96ecfd6ac6ccf994b9dcf532a95cdd9fb51cd2af602cbbefbfbca109bc1c896ee17c7e29111c6d5de17c5ac559cc5ab4632c52b8379c4b0385ac3f4af4ec3b45e9bc3808154c33cbe4ac2ad8616c243e4f0c1f812b4c19536a4c0c52d13c0b6a81ac02b0b64c00719b2bda0713bbd2bd03fbc927d64bc351894bb9916c5bb4fbca5baaa089eba064764b9b5d3ebb8375beeb82ce625b7fe5bb6b7f6340ab77d029eb722901db70c6130b5cdfe67b58d3fdfb53dcf3db4b4d0f6b41e59deb34637edb25d80a2b2305afcb227d88eb1a1a795b19f0c26b13fc069b120d95fb0cccafb
  | 6, 12 => 0xfffcb4e1ff727ba7ff026e39fefe16c3feb9e1adfeb296d0fe3901fefd6870bafc5a4b46fc33fc33fc267094fb3c670ffb28f183fb1b24b8f82c4320f6d41ed2f6204474f5952d4bf1eb2b4cf0e27fb2f078eda3f06d2a4cee03bd89ed3c6a36eb7deef4ea2a6cf5e9fb806de959dbb1e91fbd03e90f90c7e8bda3e8e701e3fae5e1a562e53a7d4ce4d5da4fe4467e1fe405490be3c73abee3b3a247e38ffc09e19fb35ee0d08a15e07b88ffe05a39bce02b3baadcec9f43dcbdcce3dc89d345dbd421bfdbc65ec4dba13775d9f5db23d7dfa99c
  | 7, 0 => 0x263b0c862582a61c249067f6243372ec2344e0b423279ace20f0de1320729fce1d237c271c4a79c71c41316c1bf7f1e21bf4f0471b5d4e211b12a58c1a7ebe3119ea500f198c08ba1947119f1926b8781916674518a85321187d334a181f601b181d835d176fb885174ea76a16fcc00516c3bd401616403a15afae1a1566d733140c4f7c13e806ad12ffbf1e1217a0cf11c95acf0f41c6820e133aa20db883b80cbc6fbe0c992a0a0b69cbfd0ad62e180ab639670a58c4dd09def1be09c45256093b49350887569608820bb1082133180762f6b906ede59606e50abd0668d213059f298c059b4f4c04709dac03e3763203a6852c02ed8bfc0056e66b0021b560
  | 7, 1 => 0x561fa86f55fb126454e7bab6547164fc53997b825232bfb651bd38d1511dc5ac50f5199a4e9d8c314e3d2a104db811ca4d022fd24ce43ba74ccedd604b91ac584a68730949f295434909ace947ff881146b4b000456643534537e32543ae100043adc45543419eb142b14853423b235641e27c1341dbdd044131de0940f8c9553f3082453e7c8fa63e369a673c7e1b693afb691d3ae6fba63a6d9637393fe219392e7ca8371c769736c0dda636aea51635a263293574e8dd353e2d0533be8d7c30ab0b13306ef0132fc8c0582efb18432d4e6af52d4299452d0c08202c04c2362b79f1ba2ac5ff1b2a3d699929c172bc29484c7c290d801d28bb2ac02837fec7
  | 7, 2 => 0x85991db984a78832841c3fc981d54cfd816dc0ae8083ce427fa4c8f37f2051fd7e9a5d557deab5bf7d84c3787ccf54337b55e0a77aa5a4117a1a593379533ad478305c6677da7c467756055074af35dd73fb433e73969be873066cbe72500c8671b7293c70d82d3a70c2dd606e7115256dcadc6c6cd303ee6c9e7e9a6c17156e6b6a21ed6a1062ef68e3568768585602676535d0673508c566b3f65c6674d77165a35b02654b78e76535a85d65236d086508b741636dcbbf630473f162e3029a622f0ffb5dd90e555cfa03235bf014055bc36b395b930b675a0aec3b59e3a691594065a4591cd3de5916efae589b08b257e863ce569cbb685667d8de56403818
  | 7, 3 => 0xbb92e4fbbad17945ba83965ab84e0795b81c7e45b608e86eb2b949adb2888b73b218db7ab1960c7db14b19b7b05910bdb0523198aee1117dada8fbafaa7068dfaa666391aa378938a88ec410a7f36f87a716c4d0a6cd664aa6a875baa53e7487a436260da2984d22a239d3c3a1e37178a0c3c69ba031350d9f4c56459d7427da9c7752499c728ec29c6bd9609bdc0a2e9b7518b09b2ae16d9a6f87169a6585fe9a31a8b798ab92409757089096f5c845969b61a594946ca894802f079473bbcc92ccc53b918844779157a60c8f2b9c618f23e2408ef73eac8ec03ad18eaf83198e9b87768d532b4f8ce8ac1f8be68c768be4f1568bdeb57b8bd17ad9876bde8a
  | 7, 4 => 0xffad2a19fcceaa6dfba28b14f97f3c16f778a4dbf74d6035f37a0570f0e9dc7ff021be2eef4f3af6ef1888dbee48e4e4ed103fdeec60240ee8e6a9b5e865509de545f331e1a4cdade053f409e0279fcfdf4cd5f6de7c44b2dc503b07d85d5322d848828dd0e2c576cf5a0a54cadf34c5ca7edbecc7b644c7c50149c7c316d1d2c2cf10dac26b113fc0869bdbc0185442bd9a9881bd38915abd36fd1a
  | 8, 0 => 0xd602fc28d34e0128ced3533ccb83b47bbf97d118bb62b7f0aa28c18f89a2980871512b5261e632e35b1b94c132802a4d2e314201251074a123b38e94214c767f181109b70e6e6cc1
  | 9, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x7c696e9720405c70
  | 4, 0 => 0xffea3a88fe6403a4f357140fe61c75ced006ef49b96083a0b8c249bbb0607913afc859aeac914d76ab0e6a76aa774a0d9da0e8de99ae633c94461b9d92dc31168eb60b7d7f875cca7c01eba4772b45d546f3b95d3b9d6a383aadeb6731c434cd310db6ed30c652382ebcdbde268e2e39224c277a1d8ccae61d34cbad1bd044a91a40da9816d77396138e676301c2e838
  | 5, 0 => 0x1580275714e362821474322f13e82d5713a964b61386bef013730dd41339f5a1130b652e11cb22b211a64ea3113d22e9112c7b591126cfd3109a833e0fc6743e0f690a6d0f51fa640f2157a30ef0af360ee492bc0edc415a0da312480d8ddd970d77a04e0d4cc99d0d185bab0c50929c0ba1ae850b6a95f10b19cc770ad880c10a4cbb6b0a3f4c130a0a27150a000b0009f2d4c70995fb5009365707088bac9e07e2cd2007b66ef90611cda7060e903b060267aa05ebf61005659a930538097f0510536f050637a504a2817f049bdd8d0447518703eda5d703b4a82c0397a1620247065e0231b07a01f7afca0167a8210155fa8b00db056a009b54e30011b8a5
  | 5, 1 => 0x2dddf8812da08b192d90c8592d7fc8e82d36474c2cd6e7442cbf44772caf0d7a2c683b892ba178d02b7c7a6f2aaedb062a6754f42997dc43293c54f12837fec727cf751227c973fd271ef56926a02233265fa727263b0c8625f3c3aa257fd7f62515151a24dc996a2475430a232f4c0522e60f0c229b85ce21b16a912149a3f820f0de13208972b31ef6325e1ee07ae81ebc66491e898cdf1d7fb09a1d730f181d4542711d36151c1bd187fd1b5603b71aa30b071aa1be6d1a8463e91a5dc3481a50bd501a1a771b1a17321d19ea500f19dee2d0194a952317bc874b17b81047178f18b417882b8e177d21611749af301704c3cd16ac25a41664a5cd162dfe68
  | 5, 2 => 0x4360a6c642ea0748424a461d423bc4fb417dbf304147b85840f2d93940cb3ff44043674c40188bd53fdad3673fd3103b3fb580993f1aebb63e50cb693e2395233daf2cc63da0651d3d9bc30e3d73b4c33cadc5e13c7df9623c77b3893c523fb13c416a513c0c327a3ab744223ab4477d3a6d963739e45a3f39d7b43039c5110d3977963b3972d3ff395b9f00395536233927a3bb390c5b1a390a40a337b1f00a36fae8a636de332c36cbb35d369f2eed364ed0b935cc8ff5358c7f3934facb30343ffaf333cb657c32bf6420322fb8ae321672b13213513e3182eeab3119d54a300307312fac5c872f49aeb12f4176942f30cf042e32818b2e134c6e2e079110
  | 5, 3 => 0x5a06a71f5a051f0f59c644b8596cca9959484f55590213d55901d70658ea5fc258d86a5957723ebb55fdd3245564eb61555ab327554f8e52553b2e375539bbf154dc8f0f5415c54853faf5a95313f15352cdc405527a35d0524c9a5d5206566c50e5d48a50c75c8c4fa03b244f8cf1a54f6b0e984f6a90974f4551e74f00d8734e3d2a104cc11d344cc07a424cb892a84c468e2e4c3dbc654c2f81b94c0be4bb4bdb42fe4a5b851249774cc5494b57e3491128d748f615bf48bb7ef748a6bcd347cf879f4705bdee46d8739d46c7295c465380bd4637d95b45f393f345d2955e45afa016458fb242454a6a724484d26144782a8344380ef1441e692343657fb7
  | 5, 4 => 0x767121a5756f54957513a6b774d8e5dd748053567472b7e573d25e1b73425e0273066cbe72d7d942727c35aa725e968470f6099370f425ce70cf974d701c17396ffeaf6a6fef2d046fee05246f8fab636ea9dcb76e1c16176d9314f76d7f0e966cf30c066b7a06566ac1daed6a82d93c68aac4c26881ad6267d559dc66c349cf65f8b1c165f3298864f56f3964cca4756469eb22643660c764341692632e16b5632ca977627e291e6123129460c0bb9e6059cddc6034adc060075e165fcfb3be5fa529dd5f7474075f0920195e8e53bb5e10b12f5dd763e65cdfc1a35c5b9cc05c2db68c5c0bee175b824d395b4541965b42cbf05b375faa5b24c8d85a113b66
  | 5, 5 => 0x914779479105543390aa6f518eaf83198e847cc48e3f2bd78dc6ebc48d545fc98d1c57118c7ca8b18addd10e8a896b368a7cb5c08a63a6f68a2a83f78a1337668a0905ff883e23ad881a60148711a07686acf0d88645768085ccee4f84f1d62a8498bb8b8454385e83dfcba683d4a6f683d103fd8351cec5833ef5c5831e1e4681edc32081bbf75d80dc879980a599cf8005706080003b4c7ff1562c7fd7c79c7fb24c317f38f4087eb6c51d7e9a5d557e16e1377dc35dcf7c7ac4fa7c42b87a7befe98e7ab01cc37a11c64879d3deab79b1970579a64d8779976a567995a5f77894a3e8785114dc78511318781fcb9b77dc1f4377c0bc2d77bea8b3769b1c01
  | 5, 6 => 0xac24a877ac15e0ceabc71eeaababbc9dab9b00c4ab6bc93aaa8cc4c5a8af320fa8932701a88ec410a832dd81a7596088a6ccbaaba687ae2ea66aec5da64d6aa5a60e7301a60378eca4c2fbeda4443d41a441bc4ba3184eb6a2f6ff09a1e390cda1cb2d7ba0a798c4a0a2e664a03e4fe19fb426a99e1554d09cc6487a9c2d9f599b78cffe9b2c337f9ad7bc049aa487ed9a54841299b61e6f9972754f9941dc1f98ee9418987416029822825697b4e37e976c632696fdeee096d44295967c0e919666c85a965d949e959566a8953f111d94b641a8949f6fac948787c19438f72f94137b13933a5b2a931aaa6c92b645ee927965cd92283750922509929157a60c
  | 5, 7 => 0xeb5b0d3deb30a29ce7d40339e7753dd9e6b4fe57e459c107e3d165a2e19124abe159fc84deb111b8de4db92fddcd7901dda86805dcf35fb9dc369231dbeec5f8d8912f11d85d5322d7293c99d6984391d6808c9fd557a874d4449b43d3e5e571d3ca08b9d1f5df50d1b2a75fd1364de5d107b547d0a506dcce4d69aace399d14cc8e3a42cadf34c5cad9fed1c8b0aaacc8142d6bc6731b23c635ad96c6220614c3d51bafc2e9bc30c26b113fc0216aa9c007abbabff0c57abfeb31cebfe7e478bf255639bca9325dbc4222bebc20ba74bb92e4fbb5ab94d0b57642dfb53dcf3db51eb1f5b4711c7bb32145beb2d5853fb0975c5eb02c8afbae928ed7ad65fdba
  | 5, 8 => 0xfeb9e1adfde3dca4fd6870bafc836077fa9161eefa285f6ffa085e56f9ee7b2ff9990d19f85df89af74a3929f616cc64f5a39974ebabda92
  | 6, 0 => 0xae964030ab3c8f50a939d0b0a0a27150a065bde09f6df0f0992522d0967e3550921c19f09103ef708d6845f08a82a72088d7540085499d108429025083837280832c96107fb7be107e7d30f07d4d042078e1543071b18da06eb3e8f06e50abd06d5b55e06a18788069e79730670bb57065b43f70645e4a605f4c86705e2dbdb0569136e05659a930549ada5051e488a04ff085204aebe9404994fd6046a35c704282a5c03df1c1e03cfb81d033ba6f302ed8bfc02e135f902dd352302881a89023487f70233839d01fdcc2801e0960b01ce1cdb01b66ef6018b7e7b01581aee011fe54100ec264c00ca6ace00b67318009b54e300973db8001b9c21001132bd
  | 6, 1 => 0x138cfcbb13118e4812d6d92812ca250b12c89893127bb70b1239c81e11e4d40111d473c211c95acf11c0e87d11c07b6e116ddd741152f3c01149944911382e65111b0cda110cf5de10fdd1e410e01fcf107cd5941073054b104c16bb10466a9b10400f9910342413102ec2e0101374800fec80fa0fb2ebfa0f42dc3c0efefa4c0ee924ac0ecd87c50e8fa3830e6e6cc10e1b61570e1761c00e0cd1b40de9a7fb0da312480d9245100d869fed0d77a04e0d73f4170d70a1b80d68d8a50d661e470d211eb20cf9f6ed0cf940350cea8c2b0ca611c00ca3e60d0c65790a0bf6add40beff36e0bd951e40bb17f5c0b9d58e80b93de430b7cf6000b6b6d1d0b69cbfd
  | 6, 2 => 0x1da201a31d9acb7a1d715e001d2eef761cbc2d2b1c3f6c621c2f65ba1c10eff91bfd78e21beb01961bd289581bd187fd1b43cf4e1a905a931a86ed641a5f184a1a58bf991a560aff1a4603b81a054eae1a000bbe19ea500f19d2c4c919c966e819bc307319a8a99d190acdc718d4c62018b4331f182dd2121820631e181f601b181109b717d71a2317c5a9c617b6e528178d4423178b2654178234fd1772792e174773b617102db316fcc00516d6b7db165a570d1657943c15ce338815bcc3e915afae1a1590dfe615420f0614cc6ee514af2ac6146cd27614693bd81465985b145f7c5f14512644141e27b91415b48a140c4f7c14039ac213e806ad13d16c79
  | 6, 3 => 0x27ba1886276e923f2765e0e42753a20e26d333902699f49a267c9395267b80ca265e3e6a263eeaf3263b0c8626371d0c2632517c260e2ef026039d8a25eee18b25ca49a8254faaeb251074a124d5fa4f24d1584024b87bc224a29bc6249067f6247e8e89242e440e2426a8d623ffc4ea23b38e942368d5c1235ee1732344e0b42317d18c2264e8f1223daaba21b286b321a32b69214c767f2133f685212df2692120a9212104dcf320e6f4fd20aa358d209a96511ff99b6f1fe6e0821fe195f81fd633c51f8fd2261f7576aa1f608eba1f545bca1f3460161ee853871ed8bd931eca86b21ea7a7e51e4e64971e42391b1e14c56e1ddea78d1dd753281db1edbe
  | 6, 4 => 0x315942c930fa06a430e6438b30ad385d308ccb3c3077654d30581ad33034afcb3030221b2fc53c282f6493de2f621a582f3e2c4f2f36aab62f0110512eb4bf712e7f262d2e5a30122e3142012e05f5992db6c3ca2d8d27de2d74e2392d5f1dec2d3921352cefda502c6b7bf12c58043a2c40ada72c0eedf72bff9c762bb7625b2bad3a162b9b48c12b9610d82b87492f2b2d36da2af6eb092af62c262aedc94d2abb36cc2ab311462aae42392a91d2b12a6e6f712a4119d52a3d69992a02aa3529c3ae5c29a408602988825b2984c41329484c7c2941c5be293dad282935f23a28f83f162892e50a282c11ff2805e05f27ea1ddd27cf751227c3345f27c314ba
  | 6, 5 => 0x3bf01e8b3bc8a0623b8f2d873b204acd3ae27c493ac17b653abaff913a859a833a3c825e39a540e9398a044b3977af61397716f338f48f5b38d8d69938d3dba438c0463738b1183a38a6d3e13887eb6e38805fe53819b0423807879c37fe1ba137fdd0a737c2dbf037c1933237be97f537a8928f3764eef437212c60371c769736e5e29836de332c36c7729536a847cf36a3a5c0369885c5366e871f365e33dd363b1d7435e433be35a4599d357bdb243572bf423570a776353e2d05347e25d33478ccec3473d4353446e70034390db4341843a4340c0eb23372e58d335dc2b1329eb2e53281819f32802a4d3274578e326919333254ba09319e530231767dd5
  | 6, 6 => 0x4b3a3d984b31ea334ac393204ac0c29e4a1a85174a044dac49b6519949b18dc14957360a4934fa71489ce6ef488669b74862055447c09a4d47b6009447ac8728476f5d4c4729306746fc92c146e467f146bee62346081b4f45fd393345e245244571f63c456de6db4567e33c4525e1ee44a7fd79449955e644782a83444383ee443f5afb442127e043f20855436cd42d42dc698c426a3bc1423bc4fb41f5161441422e134141fc0e40fb6c0e40ec619d40b50a74409e9cfd407b9aae40469b534045fc3f4016a4c23fc6c16c3fc5520f3f3246143ef915013eef6f5c3e1f7d423dfa88253da0651d3d3af4233cf7e0d63caae7a13c7df9623c3e27403c0469a8
  | 6, 7 => 0x581db77058152be757d39a7a57346ff656eb649356c87c2f56aeec48569cbb68567e67df56403818563e1e18561fd0685617497855dcc7c05554b7c9552fa8ea54df394a54cc110254ad495454ac86f9548d38525474853253747ba753548d95533b2d885335d0a85330154f532a58f552cc011f5253e715523d3d32521b3ced5204c7bf519129ca514cc902513acaf650000ab84fe2e28d4fd1a0e64fa85e444f6a90974f25f6814ec276a64e9915c44e85e9194e3d2a104df90c7b4de1f2e44dce91454dc8cad94d6ace324d3744684d0a8b7f4ce592f04cc2eba54c80ac134c7aacfd4c76b63c4c3883a64c2a78f94c16c2ea4bddc6264ba346074b4b9d58
  | 6, 8 => 0x66b390526690a45e662e79e06624755866227c9765e4854665bd071d65a6ffef6564377b64ef33e46491a853644e728164468d986418aaaf641608266409399263b84de263b04e17632ca97763089e9e61e632e361a7881961a64f8e60d83bcd606494ef6031fcb060075e165fadafdc5f4e1c695f338f9f5f0377ab5e3a06385e1d3bc15df60cfc5d78a8ea5d7039735d5e593f5d438b5d5d42155d5d348e9f5d3477fc5cc302a45c8dc77c5bfedbd05bf014055ba67c0f5b8503fe5b6ddf605b448ff35b3305d35b1b94c15aeaf09c5ad43d655a4c237f5a113b6659e6c29f599bcc42594065a458f575c758d7496a58ad2fa4587982d75838172a581e5e52
  | 6, 9 => 0x7405b8fb73969be8737e003673776fdd7315346773038a1072e5aa9272bea28a7281a5cf7257394d720bae3771512b527149eec17105490e70c2dd6070b65709709bf3ff704e4d22702ba46c7009a78a6fbc030e6ec5dc6d6e5af10b6e4fad826e42de0d6dc5b3fb6dbb47a56d6245786d5dd07d6d36f4f26d06a6246cdac56f6cda7ef76cbc87266cae36a46c6f37576c17156e6ba3fff86b64fb816a850b8c6a1062ef6a0c477769fd991f69f4a91969c1837a69721b58695fd36e6938611c6925f7ff69089da968e3568768c51649687815e7683f5add683c2a1b681e6fc7681afcd767bf4e6967b74304676535d0673eaef26728970966e95d3666b3f65c
  | 6, 10 => 0x82356bae823495c6821cfe5a821a1fb4820c531681fdfcb281b342fe817dbbbb816dc0ae815dbfc4813b302280e2ac4a80dc8799805c36927fc0d2757f99544c7f7737737f0c30ad7eeacfe07eea7f377ea4f9757e9a5d557deab5bf7ddfc8467d67c7347d42c5857cdddf587c7ac4fa7c626aa17bb5872e7b8590857b3862057b35c8217b0ac40f7aabc93d79f35e6e79f26a8079de5b3c799317e37976207c795dcc8279533ad478c1280878982918789675ea7890131f78778bf0785b5fbc78290bf377c2f80077a2214876fe0ba376f6b46d76ce0a6d76656460762760c476161c2675f4378175ca15a0759671cc758a4be374de724d743044df7414db4d
  | 6, 11 => 0x94f375b294c4673294802f07941664b493ec6d3493b950be9350a3269321b69192cb0957919f452f916169b491504d5c9141167391046d9390d34d779088e1c9900f29a38f9b280f8f6e291f8f2b9c618f23e2408ef006168ec0764c8e9d7efc8e9ba6408e9ae0978e974aac8e89b1708e5589db8e1a451a8dd407048dae3a0c8da0818f8d973afc8d1f552f8cf3051c8ce8ac1f8bd17ad98bbf9b508bbacf948b5c7c6c8b39697a8b37aeb389ce4c6389c23af689a298088939330488f539cc88d6b61c88a18360880d77d287b45fd8867d0ad285ccee4f85b92d5985991db9854a411c8511d27183db7fef838e3d6382f8e80782e9bc5f82a301268261fb04
  | 6, 12 => 0xa6d24613a663b2c3a512295aa4930571a425603aa3a69b6aa3100cf3a2f17dffa2c87a2da281887aa1dfd39aa1da96eea1cb2d7ba1366c5fa097900ca04509bda011623aa00befd79fda81339fd543549f9e50859e675c959e5a7fb29df596f69dcaa80c9d54b47e9d3c69b89c8f2f3d9c0443279bf1d2839bb9d0319bac8fa69b7518b09b48d7af9b2ed9df9acbf71a9a6585fe9a5466e39a4e609f9a470e009a31a8b79a047cfa999ac44599962236992e6d809929ec2d98c5543298c16ce398ab9240987220b3986adf48981e34fc979b45f29762202d974ec02b974d65089725f550969b61a5967fbf2295b0a88c95a58726959e53b1958b962f9561ddb4
  | 6, 13 => 0xbe795d27be59c8c9bd83a86dbd106e9fbce10641bc07fd1dbb9beac6bb92e4fbbb62b7f0bb517b59bb19c803b9d666feb9b8a67eb944b30bb9062029b8123d71b7ab3213b71004d1b5957466b46650aeb45c7ed3b4586b8ab450faeeb441690db415ad04b400780fb3f06377b399a8f9b386bae3b32145beb2cb1cd7b2c3a1c6b2888b73b214c9f7b1cf6feeb014cc82b00f9768afadb1e2af7172feae96f9bdad33a706acd44878ac89d727ac5661bfac44deffabbf4eb0ababbc9dab541f97ab166650aafb6becaa7068dfaa4dc681aa378938aa28c18fa9957a28a90b1a70a8c47af3a8c46d42a876231ba7e89356a7918712a78a3588a763e5efa70f1b9b
  | 6, 14 => 0xdbeec543db1f7415d8f757f2d85d5322d6a0d525d6247243d602fc28d34e0128d2bb4d8cd282db5dd173609cd15e90a8d094e471d000b88fcfe43562cfb787d2cf9bb1b0cf22124ecf0f781bcf0456d2cef352a4ced3533ccd9b63accd1446e4cd076491ccd0e741cca76a06cc6f5bafcc37f8aecb83b47bcb78c965c99e9e51c922b6c8c84f0997c835fcaec81ff695c819e8b5c715b441c689659cc64b30b2c632aeeec5dd0700c5381d0ec46cc7f8c448cd9ec3d51bafc3cfad94c2da847ac2da8175c29de008c26b113fc2391aa8c20ff190c14326e6c10d4874c0db6b18c0ae9342c089ae63c0200eb9bfa7cedcbf97d118bf92e854bf5a82aabe944bc1
  | 6, 15 => 0xff30769cfe595f9cfdd566eafd5129a1fbf894effbb5c059fa894b2cfa51afc6fa0457e0f9f51f4af9ac3c6ff8d05b43f8291f74f778a4dbf73b7180f663c26af443efb9f3963e2cf38f8b03f37a0570f2396d2bf212d875f1ee5cd9f1a48948f16abd53f153456cf12fe7c7f111b5f8ef4f3af6ee4d86f3ee48e4e4edb40bc6ec987c48ec60240eec44aa8dec117c69eb1f3d95ea1d6a75e96ee756e7d7a8bae7d116aae7462721e6c775cee6916ef6e57604dbe495e8dee40516a3e3517978e299abe9e23ccb95e216ce6be20463a7e1c6f720e18c3062e053f409e0279fcfdf2ca466de7c44b2de4cd245de251acddd700ed9dcf5863adc848173dc24f0d1
  | 6, 16 => 0xffd2ff7d
  | 7, 0 => 0x18aac5881849d7ce181109b7179526ba178d4423169682241655a49f16548bba1567f64414c329fc146196bc13b5c074136c703912360a7011c07b6e1177441310fe2c5210f6e46e10d08e3e10b30b1b0dcae7860d7d05c90d6ccf720d661e470cf9f6ed0cc9132a0cb1eec40c81c7c80c4609d30bc10a5d0b9d58e80b0c7b9b09eba8e9098e31660937b64a090c0f5d08d6845f08b28aee0879b4dc0864ff6c072b89b506f9155906a7283c06a582a2069e797305b729a60576f6c20491617104648826040a53c502e2ea1d027fd6af025bae9b01e7eccc01b45e3d01ac8fa0014a7a550141c2b001280e760104ad0d00d3296200a384f60060eb930007412a
  | 7, 1 => 0x2e1261362e0c693c2defe75b2dc172df2dbe1a3c2c74c4042c12fe012b88cf462b66448a2ad492e52ab85d612a4fc8b12a28764f2a0e781929e9b6a029b0e71829aa16fa29864fa728ffde6328d8125028b1920c28afd03b28a576fa27fd8344277b2c43276957622722cf97267d094d264a79f7260e2ef0257a5bb62514142e250dc11e24b45c6224a29bc623d7fa822353f6a422fb150c227b2a58224d627e221d032f21f710972122ff82206484312039ae761f8ff8821f1475f01e730d151e3fc8e51e0e586c1d4374711d0221fb1cea0fb51cac10541c7bfd381becc0371bd8a7661bd7bec01b0fee131ae44b5f1a2d118e19b5bf7f1958b2d519085fa2
  | 7, 2 => 0x45e1010745a37344450f15de4447f7c7442c7af642eb830a425129f341bf771d4118082c40855f423fefef233fea11de3f6d98223e6eedec3e6701e43e0788cd3da9b64f3d7943383d71458c3d3876043d06800d3cbc83143c7df9623c67f16a3b9a94003b204acd3b067d283aedc7633a39d4c43a00d95539b6a57138d3dba438acb9a5386d9ac837d30708377e2dc53647c7fc3625489135e433be35d393ba3563f79934dcff5834b0aca7343e2ced33d6a64233cb1345332f45793314bca232c7418a3279c6a031f8dfb0319e7a92311f4fc7311ce093311a66d330c56c8d30c3ac503004986f2f4ccd682ee7eeda2eb5c87e2e7f6e5f2e6bda4b2e314201
  | 7, 3 => 0x66e4365b66642923662ed7c765fe4cd565e6081165d3e07865add0926557ed8863ef503662c14cdd62511c0962216e4161b7de44615c0161611283ea6029b4e6601998395fd4c7fb5ee332705e8c0cd95ccd888a5c99647d5c436b1b5c2532005c15823a5b131c0d59719cc9595f16c458f575c758d6cbf858bad5e55896ff2f5886c084570a84b456f0167f567cd5725540274754da18fc54c45674549f9718548c95ee524c518c52251dfc51ed2af25126975f4f25c9d24e3a33db4e0e9cee4de98b8e4dcf17ec4da7dbd04c3ebeca4c3448914b348d234a78ae224a5ad14f49eb4b8f4996d3d64989c3ca491bc815474f72d946e5a4d746d0db15467cdfea
  | 7, 4 => 0x86372aa085bbd1e484aa2f6383e6858782356bae813a783580f2f7c180b92661809e910d805528a7803a0bdd7fa0747a7f979d3b7f7b2d547e8134d57e76d0877de9960d7d1f8e047d11359d7cc614257c8f06227c1934ee7c0977097c06405b7c012ec57b92a4b27b8d84197a85a0ae7a4387e8796ee82179653a2d795cf57f7890fafd76d59e4f76bd173a76656460764f2eca761f4960759fab47755c12fc7519e9ce7518c9017436e21873cff79772b2d1b971888cee6f94ad556f4f84e26f2174d96e0a92156d45ed516ca2ebce6c228baa6c0e4f706bac2f7b6a5b52a76a3365fd697764f1695fd36e69127123690f839a683e388267f23dd66757049c
  | 7, 5 => 0xadf05f3eaa4dc681a9ea78cfa949d0a6a8f9c89da86c4392a7e89356a70f3987a66aec5da644cd9da57e8d44a55ca196a5373018a46d04a3a4664e35a3e79175a2823518a256fadea1ca1fb1a1817a62a097900ca03f01d59f3fe6059e7a80f09e07872c9b68e2699acc7a769ab7e86b9a5bdb8299ef5136986adf4897883921963bfb9893def0cf9358bd5e9350a32693313f3592ebdf1c928e9d8d927dfd0092283750915e56c1907c4435902ac0c48f748f708ecc05088e78807e8e5984658e4ccc598e3db9588dcc1e708d95a1098d6a35b78d108d868d0b34e08a96ebe08a52f7bc8a058e2889c23af689b8582d88b1f788888fa83f87e61a0b874a2263
  | 7, 6 => 0xe3150011e139ed12e0e1d1a1e03f54efdfe6cfc4de7ab98cdd8a59efdb51daa6db08f342d9f2b195d9ca99d7d8ccd6e6d84c33eed7779662d71cc17ed7159ed7d5c00d42d5831c25d57e7a16d53f4cc4d4a03761d4467e2bd4171ac6d34e0128d29af0ebd191832bd1497a0ed0bcb54dcf4b522ace4f2379cbe80b64ca1219bac9d429dfc9c7367ec97ffc8ec97f2d61c689d8d3c5e2cb1dc59f10b7c35f6ec7c2dd2465c2ac9e9cc10a194bc0200eb9bf60a63dbf2a559fbddb531bbdbb7c5dbb4716acb9a639f3b937ad25b90a01a6b6b7c596b611066eb57ce4ebb4651a56b3b3c393b3a1d059b2ecc8e6b218132eb1574721b06869f0b03347b6b02c8afb
  | 7, 7 => 0xfbf8bf2efb8f1cc9fa9161eefa776340fa0457e0f9d6eef0f9d3ba98f7fdbfe9f6aa5b09f555df4df44342f4f30895eef1bd05b6f120c625f0c3c698ef080ab6eeb75efeee4d86f3ed4e4dafec0263feeb5f850eeabbfdcaea8d5ccae84491fce73dbe09e53126ffe4381751
  | 8, 0 => 0xf9ac3c6fe7198e47b2b9bc048de4549c8a52f7bc723c0797583802f055325c3849e74b6146ba5229404597113c7df9623ac17b650f74c5d70bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x28282100d2500202
  | 4, 0 => 0x21820800430412a02090080101101a018a404004304100062881b20842000018a205403148080062881d00c5203a018a404004144088220100800c5102002182094c42480c0086082500c5202a018a40600314408008488100109102641084014031480a0220900d30412010021a202004304128062901404412010021220600000008008288100105102
  | 5, 0 => 0x2122040000000000628818010910300000006c5310804008688080109103a6880402000000040000001d24c4201a6880402000000100000001800c51030000000800000004006008180000000841084014d2108040086880800c5102000000060000000e0280100520c52010021220540314802a24210080109101a8880402004204000000001b14c4201000000080041440e8242100d00c52026499040349310806908290000000004000000080041440c000000100000004a0190401511008069020900800c510300180206003144080084881204802010000000400414408008408000109103a488040000000008000000100101101
  | 5, 1 => 0x190200000000100060081000000030000000800314404006288100000004a018a400003144040082881b04c020100000000000000069a20100800000020000000505410800822010080000002000000080000000aa242100d350420000180204000000100062080000000020021220400314408008288100000000000000060043440688641000010510300000008411008040084881000c0103000000015031480000000005304120100000007481048069062900000c510340900402c53108040000002000000030000000151320804822010000000000a4082403512108061a6010080000004000000020041440e824210080000001
  | 5, 2 => 0x80031440a806290000000003a880c4030d3008040082881000000040000000800434404822010053085201000000094031480400000005444020100000006000000080000001000c5101a6082402000000000000002000000000021a2020031440800000008000000200000008000000000000001d31052000000000200300408006288100000001a4880403012008040060081000000030018a20600000008008288153041201a09084020030040aa2421008000000200180204000000098260100d20c5200a8900402003144080000002324c820100000000000000080080880d24c4201a68804020000000aa220100d0085201
  | 5, 3 => 0x60041440c000000080000004a68804000042440aa220100d04c42010020a2060000000a1a62900d04c4201208804020000000e9884100000c51030010020150314800000000180000004a8980402000000008220100800000040010a2034d100804006008180000003a8880402000000040000002544842010000000600000004000000180041101a88804000042440ea260100d00852010018a204000000100082881000000010018a2040031440a806290180000002429084035110080000000015008520184990402000000029820900d2440201a6880403402148048220100800000020000000600000008000000100000003
  | 5, 4 => 0x6000000040000002000c410000000008000000040000000544c820100000004003204029062900d24402010020a206004244080000000d44062010018a20600000010000000100000000a89084020000000c0000001c0441201000000000042440ea020900000c0102000000094c21480400000008000000400212205402148040000001000c51020020a2040000000c0000002404412010000000000314404822010080000002000000080041440c0000000c24c820100082202411008040000001c350c200000000054c2148040086880800000030018a2060041440c0000000b14c42000020a2040031440c000000000000001
  | 5, 5 => 0x60031440c00000008000000400000005403148080060081000000044090040200000002028010000000002a80824000000000202801005048420120880402000000100000002000c81000000000200000010000000180000002000000080000000400000018010910300000006003144080000001d04c4201a018a40200430410000000180000001000000000031440ea242100800c01020020a2040031440a9a20100d4041200000000080042440400000010000000362988402000000080062881000000010018a205493108068262100d3440201002182095120480690209008004010080900402000000029842900b04c0201
  | 5, 6 => 0x60000000c0000001000000000020a20400000002926210080109103000000024110080000000010010510300000005481048000000000000c010200000008000000129a20100d444020100000007513248040000001d444020100000004000000100000000521052000000000400000009904210053041201000000014d10080400600818010810000000005513108000084880800c8100000000060031440800000020010c1040000000400314408002088080000002000000020042440c0000002314c420120880400c1300804008288180000004a418a402411008069820900001051030021220200000004000000000000004
  | 5, 7 => 0x800000012a0209000000000464990402004044040062881204802010018a206000000100000002500c5201649904030d430800006288100109102000000060000000aa262100800c51030000000400104406982090080000002000802000000000800828818004110100000008c932080690209005204120000000006000000100000002324c820100000006000000118a621001044020100000006000000100020880800000040000000400000004000000054440201409004024110080400000020000000100000004004144080000000800c010220880402411008000000000530412000000000800000006902090054480201
  | 5, 8 => 0x2500c520220880400c9320804000000080000004000000095110080400000010010c1040018a204c93208048220100a1484201
  | 6, 0 => 0x40000000c000000200000003000000000000000c0082881524c42010018a204001044000000001800000000019020000000010008088080041101000802020000000c00000018000000200000004000000100000001000c11010000000750300800000000100000003000042000000000ea262100540c52000010820000000008006288080000003000000054540080000000018000000200000002000000000000001b2084200a608240141048802a06290000000000000000000000000a90629000000a100000000040000000800400808000000100000007404148000000001d44c42000000000400104404000000100000002
  | 6, 1 => 0x400310406a220100304c02000000000241100800000508080000000000000060020040000050808000000300000005453008029020900000c0102000000060001840400000015304120000212202001044000000001800000000008220200000012a2201008000000000000007512108060a82100001041000000000600000008000000000000002a018a4000000000c0007080800000010021a202411008000080880800000030010820000000008000000180000002000000080000000e9a821000000000100000002120388000042880d30412000900c400001004018a62100800000030000c202c01008029062900d1402200
  | 6, 2 => 0x86a18400000000100000001d3041200000000060030040ea26210084802200000000060000001000000008000000000000008000000080000001800c51030000c2000000000c822010000000003a88804000000000c000000100000003001882030c3108000000000800000040021a2020031440582601005404120000000004000000000000000800c5101000000040000000c0000001d44c42000021220400320406a062100000000040000000400320400006008000040100a000c400000000040000000800000010000000751310800000000152041200000000040000000800000008010c1000b2084000000000aa00310052041200
  | 6, 3 => 0x3481048008220100800c5101000000040000000c0060880a14842010008020200000000000000100040101a010a40200000004000708040500200a40824020001840000000010000000200000005014008000000001d4002200a48804034831480290829000000000300000004000000000001080800c010100082202000000040000000800841000020a206000000069882900000021010018a204004044040062881c31082000000000000204406a062900314c4200000242000020040400840800480a20000000004c1300806908290000000003208804000040040000000018000000200000004000000080064080d2105200
  | 6, 4 => 0x600000004000000100000003000000054d1008000000002324c82010000000400028404000708080000003000000000000000e806290000000001a8880400c13008040003080000851010000000400000004004008080000004001902020000000ea062900520412000021a202000000018a62100504c4201000822020000000800000018000000380a00400000084040000001534402010019020281200804000000200000000001822020000000aa22010053440200a018a4000000000c00000008008010000004202000000100000001540412000000420200000008000000100000000000000020000000a982090000000004
  | 6, 5 => 0xa60824034c104806a0629000000000200000002000000042c82100000000010019020301400800000000080002100001002020000000400000020000000300014201513108069020900000000030000000600000012028010053105200a610a4020000000c0000001000c810100014203491008040042880800000020000000400000008000000200000003000000060000000c002008080000000001002000000000a9082900001011010000000600008402828210000000003001022020031040400000020000000182a084000031440c0040080001051000018a2020000000c0000001b14c420000000008003144080082881d44c4200
  | 6, 6 => 0x3004080000001800c11010021220200000000008688080041101000000040000000000000010000000300000008000000080020080800c91010000000200000008000108080000002000000040000000a1a8610053440200000000020000000c000000100105103001082020000000000000018000000100000006000000058a62100000c5102001802020000000c0000001d344020000082202000084000000000314c4200a89084020000000d826010000000002a018a40000000008000000080000003000042020000000e9a2010000000003001882020000000800010800000000280a0040000000000006008080000004
  | 6, 7 => 0x18820141210800000000150085201000000000000000e02801000584120086182401440088000000001c11002000000000548314800000000180000002000000060000000000000018000000100202202003204000040080d4440200a620a400000000080000001104402000000000800104404008208041504200a620a401501048000020080800c810100000008c83148029a82100521052000000000200000000000000100000002a88804020000000c008688080000004a8082400000184040000001000c810000000000000000080080880d20c52010010a202164208029820900000000030000000400404404000000100000002
  | 6, 8 => 0x20000000e9a8210000000004030044004110080482201008000000400000004000000040000002000000046499040200214404000000100000003000000060000001000000000000000200000004000000080000002000c51030000000400000004000000080000001000000080000000400808804310820000000004c5310800000908000000002000000074831480000000018010d101000000020000000c0000001000c4101a4082401483148040064080501052000000000948314800000000080000003a600c400000000000000000800000030000000600000008000000180040101001002034c414800000000100006101
  | 6, 9 => 0x8000000080080880800c8100000000060000000000000008004110100188201014008028a86100000000036499040341210800000000100109101000802020000001000000020000210100000000c1300804000000180000003000000080021440400050808000e1000000000400000006902090000000003a60824000000000ea02090000000000000000040000000c000000180000003000000040000000c000000100080101000000040a018800000000080000003a89884000000000c2c80100000c110182a084000000840400640808000000200000008003144040062080535042000000000400310404000000080000002
  | 6, 10 => 0x400304404004288080000002a808240000038400000000180081101a0a1840000000004000000000000003000000060020040000208808004110100180207512108040000001000000010000000350104800002088080000003000000070d430802982090080000002000000040042040082201000000000300000004c53108068a86100000000040000000400000004140110000006101001922020000000a92621008000000200000000000000040000000000c510080a0040041100800000000180000000000000030d4308000000001530412000000000800000008002008000000004a88824000000000c000000080000001
  | 6, 11 => 0x1822015031480298201000004110100000006000000000000001800000000000000348104800000108080000003841084000000000e0a82100000000000000000751100806a06290005840200a2a18400000000021a861000000000300000006004244040020880d350420000192202000000100000001000000030021a2000000000c00000018010110100082203410188000005080c350c20000000008002104000007080000000020000000400100400000000080000000a8082400000000040086880d4440200000042020000000c00000020000000320880400000000040003080d20c5200a018a40000000004000000154041200
  | 6, 12 => 0x208804020031040692201008000000200000004000000040000001800000010000000551100804000308080000002000000040000000c0000001000021010000000684200802988090000041101629884020010440680629008000000400000007493108040000001000401010010a2020000000c008008000000004a2a004000000000c0000000000000020010a203501048029086900534402010000c20200000008000000100000002000000080000000800030808000000300190200000000100000001000061000000000400324406a02090000080101000000040000000c00000008010c100629884000000000a8042900d2041200
  | 6, 13 => 0x30040c00000018000000100000006000000121862100000000020000c200000000080000002524c4201208804020041440c000508080000004000042000000000c000000100000003a408240350104800000000180000001000000080000000800000014350c20000102202000000008220100000c5103000802020042440e922010000000004a888040000434404000000180000000002102000043440400640801044020000000004002004000000000500c5200000000080000000c006208000000002000000060000000800000010000000486a1840000200404000000180000002a018a40000018400000000221484201
  | 6, 14 => 0xb10040000104404000000180000002a010a40200028404002088000002100000000040000000c0080880d2041201a80824015010480000000018000000100000007481048029220100000000020000000400000004000000080000003000000040000000290209005304120100000008000084000040080a04802010021a2020000000082201000000610100000006000000100000000000c5103a40824014810480000000014350c200208804000000000c008488141504200000000040032040290209000000000100212206411008000000001b24c82010008220216104800000000080000001000000020000000a9a8210000000004
  | 6, 15 => 0x61610080000000008004010100000006000000048220100000000040000000441100800000000080040100a40824000032040400000011044020186a18400001044040020080000c4101000802020000000698429008000000100004202000000040000002500c52000b21840000000008000000100000004000000075030080000030808000000000000004001044040000000d204120000000006004144080000002421002002088040000000010000000180006101a018a40000000002a220100000c51020019220200000010002088080000002a88804020010040082201005204120000000008000184040080880d00c5200
  | 6, 16 => 0xc8101
  | 7, 0 => 0x18a20000000004000000100000001000000040000000c00000018000a101002002000000000800000008000000200000004003144000000001800000020010020000000004008088000000000002022000003840000000008000000200000006000184000042880800c11000000000400104400000000180000000000142020000000400030808000210000000006000000080020080800000020018220000300404000000180012100000000040042040000800800000a1000018a202004104000000001800c1101000000020000000400800800000000100108200000084000003080001041000001c20000000008000000180000003
  | 7, 1 => 0x2102000000000c008688000000003000000020001840400000018000000100218200004044000040080801081000018a2000031040000000018000000300210200000184000000001800c410000000004000000080000000000411000021a2000010440000628800000000200108200000000040000001000841000000420000008400000000180041101001082020000000400820800000e1000000000400324404000108080000002000142000000000400408808000000100000002004104000001080000c0100000042000000000c0000000000121000001c200000000080000000000000030020a2000000000c0001080800c8100
  | 7, 2 => 0x108200000000080005080000121000018a200003044040000001800021000001c202000484000020880000000010021a200000000040000001800000020000000600000008000000180000003001082000040040000000000010d1000000c2020000000800208800000a1010000c2020000000400820800000000300024200000184000003080001001000020020000310404000000100080100000000060030440000640800004010000000004000384000003080000000030000000400000008000308000006100000000020000000800608800000e100001802020000000c0062080000401000000000200038404000000180006100
  | 7, 3 => 0x400000004004008000006100000142020000000c0060880000000010000c2000000000c0000001800000010000000000038400004208000081101002102000031440000840800010410000000004001004000042880800000000000000200018404008688000000001000000060010040000000010000000100000006002104000001080800c010000000004001044040086080000c5101000000040000000c000108080000001001802000000840400800800000000300000004000384000000000800411000020a200004004000000001000021010000c200004004000001080000000020000000200018400002008080101100
  | 7, 4 => 0x40000000800000010010010000000004000384000000001800c810000082200003004040000001800000020000c20000000004000000080000002000042000043040000860800000000100208200000000080000001800061010000420000000000000908000000003000000060002840000200800010c1000000c2020042040000400800000000200024200000084000000000800000030021a2000004840000010800000000100108200003244040007080800000020000000200000000000308000000003001822000000000c000000080000002001002000003840000000008000a10100100202004004000084080000c8101
  | 7, 5 => 0x218200000000080009080000401000008220000320404000000100012100000000000000840000620808004010000082200000184000000000800841010000420000100400000508000041100000000040000000400000008000210000014200003204040020080800021000000000600000008000000100084100000000040010040000208808000000300082202004104000040080000c4100000000020000000800010808000000100000004002004000000000000061000000000400008400000000180000003000802000043040000090800000610000000002000484000000001001001000000420200320400002008080000001
  | 7, 6 => 0x8006488080041100002182000000000400010800008010000080200000000040020880000061000000000200100404000308000002100000042000000000800000010000a1010000000000104404000308000002100000142000000840400000010000000000004200004344000042080000c4101000000020000840400000010000000200080200004304000003080000801000021820000038400000000080000001000802000001840000000008000000000208200000184040000000800c51000000c2000000000400000010010c1000018a20000000004008408000000002000000060000000c000000100000001
  | 7, 7 => 0x80086080000000010000c20000000008004008000000001001902020043440000400800008410000000006001044000003080000000020000420000104400000000100104100000042000001840400860800000a1000000c20200008400000000000002100
  | 8, 0 => 0x4000000000000000000000000000000400000000000000000000000000000040000000000000000000000000000004000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 3 => 13
  | 4 => 100
  | 5 => 553
  | 6 => 821
  | 7 => 295
  | 8 => 18
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 2
  | 4 => 36
  | 5 => 526
  | 6 => 1025
  | 7 => 475
  | 8 => 15
  | _ => 0
def facts : List SliceFact := [(Restriction4.dom, Restriction4.roots, Restriction4.goal, 8), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 422, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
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
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 312 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 324 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 336 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 348 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_348 : ∀ i, 348 ≤ i → i < 360 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 372 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 384 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_384 : ∀ i, 384 ≤ i → i < 396 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 408 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_408 : ∀ i, 408 ≤ i → i < 420 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 422 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 420 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 422 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))))) (range_split (range_split (range_split (range_split tagChecked_216 tagChecked_228) (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)))) (range_split (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)) (range_split (range_split tagChecked_372 tagChecked_384) (range_split tagChecked_396 (range_split tagChecked_408 tagChecked_420))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 13 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 100 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 100 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96))))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_552 : ∀ i, 552 ≤ i → i < 553 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 552 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 553 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 (range_split z5_144 z5_156)) (range_split z5_168 (range_split z5_180 z5_192))) (range_split (range_split z5_204 (range_split z5_216 z5_228)) (range_split z5_240 (range_split z5_252 z5_264))))) (range_split (range_split (range_split (range_split z5_276 (range_split z5_288 z5_300)) (range_split z5_312 (range_split z5_324 z5_336))) (range_split (range_split z5_348 (range_split z5_360 z5_372)) (range_split z5_384 (range_split z5_396 z5_408)))) (range_split (range_split (range_split z5_420 (range_split z5_432 z5_444)) (range_split z5_456 (range_split z5_468 z5_480))) (range_split (range_split z5_492 (range_split z5_504 z5_516)) (range_split z5_528 (range_split z5_540 z5_552))))))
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
private theorem z6_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 821 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 821 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 (range_split z6_180 z6_192))))) (range_split (range_split (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240)) (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288))) (range_split (range_split (range_split z6_300 z6_312) (range_split z6_324 z6_336)) (range_split (range_split z6_348 z6_360) (range_split z6_372 (range_split z6_384 z6_396)))))) (range_split (range_split (range_split (range_split (range_split z6_408 z6_420) (range_split z6_432 z6_444)) (range_split (range_split z6_456 z6_468) (range_split z6_480 z6_492))) (range_split (range_split (range_split z6_504 z6_516) (range_split z6_528 z6_540)) (range_split (range_split z6_552 z6_564) (range_split z6_576 (range_split z6_588 z6_600))))) (range_split (range_split (range_split (range_split z6_612 z6_624) (range_split z6_636 z6_648)) (range_split (range_split z6_660 z6_672) (range_split z6_684 (range_split z6_696 z6_708)))) (range_split (range_split (range_split z6_720 z6_732) (range_split z6_744 z6_756)) (range_split (range_split z6_768 z6_780) (range_split z6_792 (range_split z6_804 z6_816)))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 295 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 7 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 295 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split z7_108 (range_split z7_120 z7_132)))) (range_split (range_split (range_split z7_144 (range_split z7_156 z7_168)) (range_split z7_180 (range_split z7_192 z7_204))) (range_split (range_split z7_216 (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 18 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 6 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → dat.check 8 i = true := (range_split z8_0 z8_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
end Restriction12
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaac888c888c888e8a8c888c8888888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360492699998064329424640, 22, 30)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311926108798634430104930980022752675976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114569

theorem PEqualNP.Outside.L_meta_114569 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926108798634430104930980022752675976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926108798634430104930980022752675976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926108798634430104930980022752675976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926108798634430104930980022752675976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114569.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
