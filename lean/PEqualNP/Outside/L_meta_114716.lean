import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114716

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
def dom : Nat := 0xc0000000c0000000c0000000c000
def goal : Nat := 0xc000000080000000800000000000
def roots : List Nat := [226854911280625642308916404954512140970, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (15, 47), (15, 79), (46, 47), (46, 110), (78, 79), (78, 110), (14, 47), (14, 79), (14, 110), (15, 111), (46, 111), (78, 111),
  (14, 111)]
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
def dom : Nat := 0xc000c000c000c000c000c000c000c000
def goal : Nat := 0xc000c000c0008000c0008000c0000000
def roots : List Nat := [226854911280625642308916404954512140970, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(255211775250124969497064266827487510528, 14, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xc0c00000c0c00000c0c00000c0c0
def goal : Nat := 0xc080000080800000808000000000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3894222644807815086319950360526848, 102, 110)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xc0c0c0c000000000c0c0c0c0
def goal : Nat := 0xc080808000000000c0800000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (14, 30), (15, 31), (15, 79), (22, 23), (22, 30), (70, 71), (78, 79), (78, 94), (86, 87), (86, 94),
  (6, 23), (6, 30), (6, 31), (6, 71), (6, 79), (6, 87), (6, 94), (7, 95), (14, 95), (15, 95), (22, 95), (70, 95),
  (78, 95), (86, 95), (6, 95)]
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xc0c0c0c0c0c0c0c0
def goal : Nat := 0xc0808080c0800000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal : Nat := 0xc080c080c0808080c0808080c0800000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 39), (7, 71), (14, 30), (15, 31), (15, 47), (15, 79), (22, 23), (22, 30), (38, 39), (46, 47), (46, 62),
  (46, 110), (54, 55), (54, 62), (70, 71), (78, 79), (78, 94), (78, 110), (86, 87), (86, 94), (102, 103), (102, 110), (118, 119),
  (118, 126), (6, 23), (6, 30), (6, 31), (6, 39), (6, 47), (6, 55), (6, 62), (6, 71), (6, 79), (6, 87), (6, 94),
  (6, 103), (6, 110), (6, 119), (6, 126), (7, 127), (14, 127), (15, 127), (22, 127), (38, 127), (46, 127), (54, 127), (70, 127),
  (78, 127), (86, 127), (102, 127), (118, 127), (6, 127)]
def dictW : Nat → Nat
  | 0 => 0xc0c0c0c080808080c0c0c0c080808080c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c00080808080808080808080808080808080404040404040404040404040404040404000400040004000400040004000400000000000c0c0c0c000000000c0c0c0c0
  | 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2800000003bffebfffffffe2024400000e381138ffffe1f81ff
  | 1 => 0x63a8000f03f3bb1c0000781f801490000330c3001260000071c78
  | 2 => 0x1fe00003fffc00f800001ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffabbd54d37b8002a215596420001510aacb2100000f0e1b81dd
  | 1 => 0xffffbfdf6ff7bffffc3c791f88bfff999f34d333fffaaad575d78
  | 2 => 0x3fffffe3fffccdfffff01ff9044
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x865315
  | 5, 0 => 0x86543268765436986543608654250854305
  | 6, 0 => 0x865435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x8f681dac
  | 5, 0 => 0xe9054fe553a946ff51d9e90e1adf66a20aad8415
  | 6, 0 => 0xb1421884
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xb1421884ad422df6a0d496f97cae5b58
  | 5, 0 => 0xce9eeb24cb673b0bc2c89f28bee6c84ab5ba9f6bb1421884b035b828a8357e8190538bc76a76be54683e2492666972a962e1437d4ec2ec233f05f8ed3391694029b569b4274caa952517697c22e27e23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2e
  | 5, 0 => 0xc44041448d
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 4), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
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
  · intro i hi; change i < 0 at hi; omega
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def goal : Nat := 0xc800c800c8008800c8008800c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000e000e000a000e000a000e0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (24, 27), (24, 29), (24, 30), (25, 31), (26, 31), (28, 31),
  (24, 31)]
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 25, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4278190080, 11, 27)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xcc00cc0000000000cc00cc00
def goal : Nat := 0xc800880000000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xf000f00000000000f000f000
def goal : Nat := 0xe000a00000000000e0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00aa0000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 73), (11, 27), (11, 75), (13, 29), (13, 77), (14, 30), (15, 31), (15, 79), (25, 27), (25, 29), (25, 89), (26, 27),
  (26, 30), (28, 29), (28, 30), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94), (88, 89), (90, 91), (90, 94), (92, 93),
  (92, 94), (8, 27), (8, 29), (8, 30), (8, 31), (8, 73), (8, 75), (8, 77), (8, 79), (8, 89), (8, 91), (8, 93),
  (8, 94), (9, 95), (11, 95), (13, 95), (14, 95), (15, 95), (25, 95), (26, 95), (28, 95), (72, 95), (74, 95), (76, 95),
  (78, 95), (88, 95), (90, 95), (92, 95), (8, 95)]
def dictW : Nat → Nat
  | 0 => 0xff00000000000000ff000000f000f00000000000f000f000cc00cc0000000000cc00cc00c000c00000000000c000c000aa00aa0000000000aa00aa00a000a00000000000a000a000550055000000000055005500330033000000000033003300
  | 1 => 0xff00ff000000000055005500ff00ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x370000003ef800a0000000363ff23ffffff041ab4bfff92e719
  | 1 => 0x70e0000f83f80264e00063983e0a968000da31cc10300000c00e0
  | 2 => 0x3ff23ffffff040fe00001ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7fb5bd7efffffa652188b60000201290a0400000aa492a619
  | 1 => 0xfffff0ffc3fb57fffe67739cbe3fffeab6dab3cdffff1194c50e0
  | 2 => 0x3fffffd3ffa96bfffffe1ff8495
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x976535
  | 5, 0 => 0x87654368765326876531608763050876515
  | 6, 0 => 0x876535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xaf6bf06f
  | 5, 0 => 0x86c1d88d55edd6ba53bf93602ac56e17033d0efb
  | 6, 0 => 0x1ac9aed4
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x384397ed1ac9aed41ac1906b0e0f673b
  | 5, 0 => 0xfcb12d7cf68b2176eb016d8be5440a45d8500d52c4832d29bba9d762ad547b43936d5fe088f00be6815bc2657f44ffd8719c589861e10b7049efb56a3bc94ec71e1107811ac9aed40ef8edcf0bf78255
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xca
  | 5, 0 => 0x1614019108
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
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
  · intro i hi; change i < 0 at hi; omega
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00aa00e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal : Nat := 0xc888000088880000888800000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3909434452014095614000887666622656, 106, 110)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000aa000000aa0000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00aa00ea00aa00e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 41), (9, 73), (11, 27), (11, 43), (11, 75), (13, 29), (13, 45), (13, 77), (14, 30), (15, 31), (15, 47), (15, 79),
  (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30), (28, 29), (28, 30), (40, 41), (42, 43), (44, 45), (46, 47),
  (46, 62), (46, 110), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94),
  (78, 110), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (8, 27), (8, 29), (8, 30), (8, 31), (8, 41), (8, 43), (8, 45), (8, 47),
  (8, 57), (8, 59), (8, 61), (8, 62), (8, 73), (8, 75), (8, 77), (8, 79), (8, 89), (8, 91), (8, 93), (8, 94),
  (8, 105), (8, 107), (8, 109), (8, 110), (8, 121), (8, 123), (8, 125), (8, 126), (9, 127), (11, 127), (13, 127), (14, 127),
  (15, 127), (25, 127), (26, 127), (28, 127), (40, 127), (42, 127), (44, 127), (46, 127), (56, 127), (58, 127), (60, 127), (72, 127),
  (74, 127), (76, 127), (78, 127), (88, 127), (90, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (122, 127), (124, 127),
  (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x440044004400440000000000000000003f003f003f003f0000000000000000003300ff003300ff0000000000000000000f00ff000f00ff00000000000000000000000000ff00ff00000000000000000000000000f000f000000000000000000000000000aa00aa0000000000000000000000000055005500
  | 1 => 0x3f003f00000000003f003f00000000003300ff00000000003300ff00000000000f00ff00000000000f00ff000000000000000000ff00ff00ff00ff000000000000000000ff00ff00aa00aa0000000000000000005f005f005f005f0000000000000000005500ff005500ff0000000000000000005500550055005500
  | 2 => 0xf000f000f000f000f000f000f000f000000ff000000ff000000ff000000ff0000000000ff00ff0000000000ff00ff0000000000ff00ff0000000000aa00aa00000000005f005f00000000005f005f00000000005500ff00000000005500ff000000000055005500000000005500550000000000500050000000000050005000
  | 3 => 0x33003300330033003300ff003300ff00330033003300330033003300ff00ff00330033003300330033003300330033002a002a002a002a002a002a002a002a0015001500150015001500150015001500110055001100550011005500110055000f000f000f00ff000f000f000f00ff000f000f000f000f000f00ff000f00ff00
  | 4 => 0x440044004400440044004400cc00cc0044004400440044004400440044004400400040004000400040004000400040003f003f003f003f003f003f003f003f003300770033007700330077003300770033003300770077003300330077007700330033003300ff00330033003300ff0033003300330033007700770077007700
  | 5 => 0x550055005500550055005500ff00ff005500550055005500550055005500550055005500550055005500550000000000550055005500550055000000550000005500550055000000550055005500000055000000550000005500000055000000500050005000500050005000500050004c004c004c004c004c004c004c004c00
  | 6 => 0x88000000880000008800000088000000800080008000800080008000800080007f007f007f007f007f007f007f007f0077007700770077007700770077007700700070007000700070007000700070005f005f005f005f005f005f005f005f00550055005500ff00550055005500ff0055005500550055005500ff005500ff00
  | 7 => 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a00000000000a000a000a000a000a0000000a0000000a0000000a0000000a0000000a00000008f008f008f008f008f008f008f008f00880088008800880088008800880088008800880088008800880000008800000088008800880000008800880088000000
  | 8 => 0xaa00aa00aa00aa008800000088000000aa00aa00aa00aa008000800080008000aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa0088000000aa00aa0088000000aa00aa0080008000aa00aa0080008000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000
  | 9 => 0xc0000000c0000000c0000000c0000000bf00bf00bf00bf00bf00bf00bf00bf00aa00aa00aa00aa00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa00a0000000a0000000
  | 10 => 0xc800c800c800c800c8000000c8000000c000c000c000c000c000c000c000c000c000c000c000c000c000c00000000000c000c000c000c000c0000000c0000000c000c000c000c0008000800080008000c000c000c0000000c000c000c0000000c000c00080008000c000c00080008000c0008000c0008000c0008000c0008000
  | 11 => 0xcc00cc00cc000000cc00cc00cc000000cc00cc00c8008800cc00cc00c8008800cc00cc0088008800cc00cc0088008800cc00cc004c004c00cc00cc004c004c00cc00cc0000000000cc00cc0000000000cc008800cc008800cc008800cc008800cc000000cc000000cc000000cc000000c800c800c800c800c8008800c8008800
  | 12 => 0xcc00cc00cc00cc00cc00cc0000000000cc00cc00cc00cc00cc008800cc008800cc00cc00cc00cc00cc000000cc000000cc00cc00cc00cc00c8008800c8008800cc00cc00cc00cc00c0000000c0000000cc00cc00cc00cc008800880088008800cc00cc00cc00cc008800000088000000cc00cc00cc008800cc00cc00cc008800
  | 13 => 0xea000000ea000000ea000000ea000000e8000000e8000000e8000000e8000000e000e000e000a000e000e000e000a000e000e000e0000000e000e000e0000000e000a000e000a000e000a000e000a000d500d500d500d500d500d500d500d500cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000
  | 14 => 0xea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e0000000e0000000ea00ea00ea00ea000000000000000000ea00ea00e0000000ea00ea00e0000000ea00ea00c8000000ea00ea00c8000000ea00ea0000000000ea00ea0000000000ea00c000ea00c000ea00c000ea00c000ea00aa00ea00aa00ea00aa00ea00aa00
  | 15 => 0xf0005000f0005000f0005000f0005000f0000000f0000000f0000000f0000000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00ee00ee00ee00ee00ee00ee00aa00aa00ee00ee00ee00aa00ee00ee00ee00aa00ee00ee00ee00aa00ee00ee00cc000000ec00ec00ec00ec00ec00ec00ec00ec00
  | 16 => 0xf000f000f0000000f000f000f0000000f000f000c0000000f000f000c0000000f000f000a000a000f000f000a000a000f000f000a0000000f000f000a0000000f000f00080008000f000f00080008000f000f00050005000f000f00050005000f000f00000000000f000f00000000000f000a000f000a000f000a000f000a000
  | 17 => 0xf000f000f000f000f0000000f0000000f000f000f000f000e000a000e000a000f000f000f000f000a000a000a000a000f000f000f000f0008000800080008000f000f000f000f0007000700070007000f000f000f000f0005000500050005000f000f000f000f0000000000000000000f000f000f000a000f000f000f000a000
  | 18 => 0xf800f800f800f800f8008800f8008800f800f800f8008800f800f800f8008800f8008800f8008800f8008800f8008800f5005500f5005500f5005500f5005500f000f000f000f000f000f000f000f000f000f000f000f000f000f000a000a000f000f000f000f000f000f00000000000f000f000f000f000f000a000f000a000
  | 19 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00f000f000fa00fa00fa00fa00fa00aa00fa00aa00fa00fa00fa00fa00fa00aa00f0000000fa00fa00fa00aa00fa00fa00fa00aa00fa00aa00fa00aa00fa00aa00fa00aa00f800f800f800f800f800f800f800f800
  | 20 => 0xff00aa00ff00aa00ff00aa0000000000ff00a000ff00a000ff00a000ff00a000ff008800ff008800ff008800ff008800ff005500ff005500ff005500ff005500ff000000ff000000ff000000ff000000ff000000ff000000ff00000000000000ff000000ff000000aa000000aa000000ff000000aa000000ff000000aa000000
  | 21 => 0xff00ff0000000000ff00ff0055005500ff00ff0000000000ff00ff0044004400ff00ff0000000000ff00ff0000000000ff00ff0000000000aa00aa0000000000ff00ff00000000000000000000000000ff00c000ff00c000ff00c000ff00c000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000
  | 22 => 0xff00ff0088000000ff00ff0088000000ff00ff0080008000ff00ff0080008000ff00ff0077007700ff00ff0077007700ff00ff0055005500ff00ff0055005500ff00ff0055000000ff00ff0055000000ff00ff0050005000ff00ff0050005000ff00ff003f003f00ff00ff003f003f00ff00ff0015001500ff00ff0015001500
  | 23 => 0xff00ff00aa00aa00f0000000a0000000ff00ff00aa00aa000000000000000000ff00ff00aa000000ff00ff00aa000000ff00ff00a000a000ff00ff00a000a000ff00ff00a000a000ff00ff00a0000000ff00ff00a0000000ff00ff00a0000000ff00ff0088008800ff00ff0088008800ff00ff0088008800ff00ff0088000000
  | 24 => 0xff00ff00cc000000aa00aa0088000000ff00ff00c000c000ff00ff00c000c000ff00ff00c0000000ff00ff00c0000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa000000ff00ff00aa00aa00ff00ff00a0000000ff00ff00aa00aa00ff00ff0088000000ff00ff00aa00aa00ff000000aa000000
  | 25 => 0xff00ff00f0000000ff00ff00f0000000ff00ff00ee00aa00ff00ff00ee00aa00ff00ff00ee00aa00ff00ff00cc000000ff00ff00ea00ea00ff00ff00ea00ea00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0088008800ff00ff00cc008800ff00ff00cc008800ff00ff00cc000000ff00ff00cc000000
  | 26 => 0xff00ff00ff00ff000000000050005000ff00ff00ff00ff000000000000000000ff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff00aa00ff00aa00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000aa00aa00aa000000ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000ff00ff00f0000000
  | 27 => 0xff00ff00ff00ff008000800080008000ff00ff00ff00ff007700770077007700ff00ff00ff00ff005500550055005500ff00ff00ff00ff005500000055000000ff00ff00ff00ff004400440044004400ff00ff00ff00ff003f003f003f003f00ff00ff00ff00ff001500150015001500ff00ff00ff00ff000000000055005500
  | 28 => 0xff00ff00ff00ff00aa00aa00a0000000ff00ff00ff00ff00aa00aa0088000000ff00ff00ff00ff00aa000000aa000000ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff00a0000000a0000000ff00ff00ff00ff008800880088008800ff00ff00ff00ff008800880088000000ff00ff00ff00ff008800000088000000
  | 29 => 0xff00ff00ff00ff00ea00ea00ea00ea00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc00cc00cc000000ff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00c0000000c0000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa000000
  | 30 => 0xff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00fa00aa00fa00aa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000f000a000a000ff00ff00ff00ff00f000a000f000a000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ee00aa00ee00aa00ff00ff00ff00ff00ee00aa00cc000000
  | 31 => 0xff00ff00ff00ff00ff00ff00cc000000ff00ff00ff00ff00ff00ff00c000c000ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff00aa000000ff00ff00ff00ff00ff00ff0088008800ff00ff00ff00ff00ff00ff0055005500ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00aa00ff00aa00
  | 32 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f0000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x800007ffffffff800000007ffff8000027000000000000000303f80000006e0000000000000001fdff00000c8fffffff00000000f0100
  | 1 => 0x15240000000000000dd180804001df9fffffffc00001f1ffc3fe000bf7fffffffe00000cff9ffff0003f7ffffffff000001ff3ffff
  | 2 => 0x3f9b8000000000003ff87f7fc001ffafffffffc00001ffffc47e000ffbfffffffe00000fffe1fff0007fc8fffffff000007fff0100
  | 3 => 0x81dc073fffffff801f1c007f87fc0be02ffffffffc00cfe0033fffe03f00ffffffffe001ff0007ffff0007ffffffffff000007fffffff
  | 4 => 0x81fc075fffffff801ffc007f88fc0fe037fffffffc00ffe003c3ffe07f0191ffffffe007ff001e0200026008800000000031e000c0100
  | 5 => 0xb6cd9b1fffffff9ce70ce19f80fc71e3c7fffffffc1f07e0fc03ffe07f01ffffffffe007ff001ffffe03f80370000000003ff8000feff
  | 6 => 0xffdfbe07ffffffffff1fe3f80006fbf7e23fffffff3fcff9ff00402dbf66ffffffffe739ff3867ffff6d9bf7ffffffff39ce19ff3ffff
  | 7 => 0xdb56fdffffffffe739173fe7fffedab57fffffffff39c8b917fffff6d5ab4bfffffff9ce45c8b9e1c600000270000000000000000f0ff
  | 8 => 0xdf7efd6fffffffe7f9ff3fe78f1edff57b7fffffff39fff917fc78f6dfab7ffffffff9ce7fc8b9ffffb6affedfffffffce722fffff1e3
  | 9 => 0x24a952d000000018c6e8dd1878e1254a9200000000c63746e8c0400008101000000000003807000201ffbf7e7ffffffffffe3fc7ff0ff
  | 10 => 0x7fc3fe000000007fff03fff800038e1c3000000003e0f81f03c000124c991000000018c63cc79802004952a4a0000000318dd1ba3011c
  | 11 => 0xfffffffffffffffffffffffffffffffff23fffffffffffffffc0401ffffe000000001fffffffe00000ffff0c00000000ffffffc0f0000
  | 12 => 0x493264600000006318f31e600f07fffffafffffffffffffffffc47ffffffbffffffffffffffffe1ffffffffdfffffffffffffffff0fff
  | 13 => 0x4000000000000000003803fffffdfffffffffffffffffe3fffffffedfffffffffffffffff1e3
  | 14 => 0xb6cd9b9fffffff9ce70ce19ff0f8000004800000000000000003870000000000000000000000000000000000000000000000000000000
  | 15 => 0xa000000000000000007700000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x400000000000000000380000000000000000000000000000000000200000000000000000f000
  | 17 => 0x400000000000000000380000000000000000000000000000000000200000000000000000f000
  | 18 => 0x1000000000000000007800000000000000000000000000000000000400000000000000001e000000000000000000000000000000
  | 19 => 0x7fefdfdfffffffffff8ff1fffbfe00001ffffffffe00000001ffffe00000370000000000000000feff
  | 20 => 0x2000800000000000e00000700000020000000000000000e000000000102000000000000007001c00000001000000000000000000e00
  | 21 => 0x2000000000000000e00000000001020600000000000700e003c00008100000000000003807000000004000000000000001c00000000
  | 22 => 0x2401500000000018c000dd00000104081480000000c0300600c3870820408000000006018030060000004001200000000001c00000e1c
  | 23 => 0x2481520000000018c600dd180001200a8480000000c60006e803870900542400000006300037401c384952a4a0000000318dd1ba3011c
  | 24 => 0x24a8000000000018c6e80000000125400480000000c63740000387092a00000000000631ba000000004902a520000000318c01ba30e1c
  | 25 => 0x24a9500000000018c6e8dd00000125481480000000c6374600c387092a40800000000631ba3006000049500120000000318dd00000e1c
  | 26 => 0xa000000000000000007707fffff63fffffffffffffffc3c0092a54b40000000631ba37461e384952a400000000318dd1ba30000
  | 27 => 0x10000000000000000078000000000000000000000000000000000102800000000000007001dc0000080000000000000003800000
  | 28 => 0x40000000000000001c00000000020000000000000000e00000000810700000000000380701fe0000000370000000000000000feff
  | 29 => 0x2041f80000000000e01c07fff8010000000000000007000000000008000000000000003800000000000080000000000000003800000
  | 30 => 0x24a951b800000018c6e8dd07f7f9240a9dc0000000c63006e8ffbfc9205480000000063180374600004952a5e0000000318dd1ba30ffc
  | 31 => 0x493264400000006318f31e6008020810200000000300c018030000092a54fe0000000631ba3747fffe4952a5a0000000318dd1ba30f1c
  | 32 => 0x480260800000006300031e0070024993220000000318c798f300401200980000000018c000c780000082040940000000c0300600c0ee0
  | 33 => 0x490264000000006318031e60000240130000000003180018f000001200982800000018c000c7801dc09004c000000000c600063c00000
  | 34 => 0x493264600000006318f31e600f024993220000000318c798f30040124c000000000018c63c000000009204c940000000c630063cc0ee0
  | 35 => 0x493204000000006318f3006000024980050000000318c7800003b8124c002800000018c63c00001dc092600100000000c631e00000e00
  | 36 => 0x493264e00000006318f31e607f024993050000000318c798f003b8124c980000000018c63cc780000092640940000000c631e600c0ee0
  | 37 => 0x493204900000006318f3006070e24813248000000318c018f3038710408124000000180600c0181c39fffffc8ffffffffffffffff0100
  | 38 => 0x493204000000006318f30060000248132dc000000318c018f33fbfd040816e000000180600c019fdfe9264c9e0000000c631e63cc0ffc
  | 39 => 0x6dbb76f00000007bdefbdf787fe249932fc000000318c798f33fffd24c993800000018c63cc7981fc092640b70000000c631e600cfeff
  | 40 => 0x71c387000000007c1f03e07f80038e1c0000000003e0f81f0000001c7000400000001f07c00001e000e0070200000000f80007c00f000
  | 41 => 0x71c380000000007c1f03e00000038e1c3d00000003e0f81f03ffb81c70e1e40000001f07c0f81ffc39fffffe8fffffffffffffffff100
  | 42 => 0x7e0000000000007fe000000000038f1e3e00000003e0ff1fe3ffc01c70e1ee0000001f07c0f81ffdfee3870e00000000f83e07c0ff000
  | 43 => 0xfe03fe47ffffffffe003fff80803f01fd200000003ff001ffcc0401f80fe000000001ff800ffe00000fc000000000000ffc0000000000
  | 44 => 0x7fc3fe000000007fff03fff80003f99fe200000003ffc79fff00403ff7ffcfffffffffffc7ffffe1ffffbffc0ffffffffffe3ffff0000
  | 45 => 0x7e03f8000000007fe003ff800003f01fc400000003ff001ffc03803fffffdbffffffffffffffffe3c7fffffc8ffffffffffffffff0100
  | 46 => 0x7e03f8000000007fe003ff800003f01fc000000003ff001ffc00001f80fe240000001ff800ffe01c38fc07f000000000ffc007ff00000
  | 47 => 0x7e0200000000007fe00300000003f0000000000003ff00000000001f80fe400000001ff800ffe1e000fc07f140000000ffc007ff00ee0
  | 48 => 0x7e03f9000000007fe003ff878003f01fc000000003ff001ffc00001f80fe000000001ff800ffe00000fc070200000000ffc007c00f000
  | 49 => 0x7e8000000000007fe60000000003f11fc600000003ff071ffc03c01f80fe000000001ff800ffe00000fc07f370000000ffc007ff0feff
  | 50 => 0x7eabfad00000007fe6ebff9878e3f55fc480000003ff375ffc03871fa0fea40000001ff980ffe61c38fd07f400000000ffcc07ff30000
  | 51 => 0x7f03fc000000007ff803ffe00003f41fddc0000003ff301ffcffbfdfa0fe800000001ff980ffe60000fc47f3f0000000ffc1c7ff0ffff
  | 52 => 0x7fc3ff000000007fff03ffff8003fe000800000003fff800003c001fccff380000001ffe3cfff81fc0fe67f800000000fff1e7ffc0000
  | 53 => 0x7ffc04400000007ffffc00600803ffe00000000003ffffe00000001ff0ffee0000001fffc0fffffdfeff870e00000000fffe07c0ff000
  | 54 => 0x7ffd52400000007ffffcdd180807fffdf9ffffffffffffff1ffc3fffffef81fffffffffffff8fe0001fff80c8ffffffffffff800f0100
  | 55 => 0x7ffc00800000007ffffc00007007fffffb7ffffffffffffffffc78ffffff91fffffffffffffffe0200ffff0c00000000ffffffc0f0000
  | 56 => 0x7ffc00000000007ffffc00000003ffe00480000003ffffe00003871fff00000000001fffff00000000fff80000000000fffff80000000
  | 57 => 0x7ffc00000000007ffffc00000003ffe00000000003ffffe00000001fff00400000001fffff0001e000fff80140000000fffff80000ee0
  | 58 => 0x7ffc40c00000007ffffc1c007803ffe00000000003ffffe00000001fff006e0000001fffff0001fdfefff80200000000fffff8000f000
  | 59 => 0x7ffc41f80000007ffffc1c07fffbffea9680000003ffffe6e8c3c71fff54800000001fffff37460000fffa0400000000fffff98030000
  | 60 => 0x7ffe04a00000007fffff00607703fff02000000003fffff80300001fff40ee0000001fffff3007fdfefffa0400000000fffff98030000
  | 61 => 0x7fff87000000007fffffe07f8003fff02dc0000003fffff8033fbfdfff99380000001fffffc7981fc0fffcc140000000fffffe3c00ee0
  | 62 => 0x7ffff8900000007fffffff8070e7fffff23fffffffffffffffc0401ffffe000000001fffffffe00000ffff0f70000000ffffffc0ffeff
  | 63 => 0x7ffffa000000007fffffff980003ffffc600000003fffffffc03c01ffffe6e0000001fffffffe1fdfefffff200000000ffffffff0f000
  | 64 => 0x1fffffc00000001fffffffffe000fffff800000000ffffffffc0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x780000000799920000000000000380000000388c800000000000001600000000a64480000000000000400000000a0100
  | 1 => 0x4020000028850080000000000001dcc00000b1d5c1b400000000000be40000049e8c8d2000000000003f1000000cf1544d
  | 2 => 0x7fd800003efabb36800000000002cd40000174ed4434000000000011e800000a3f40a920000000000080400000510a0100
  | 3 => 0x3b801800b1c002d85b00000000017c0080049e0012a2c80000000007e002000cf0003312c00000000000fff000007dff776d
  | 4 => 0x5980280174c005c88b00000000023c01000a3e002826480000000010000800510001402000000000008000400288000a0100
  | 5 => 0x19999988c630c618e80f800000003c3c3c01f05e0bc0336c000000001fe01e007df001f776c000000000ff00b003ef8005bab6
  | 6 => 0x200000014040080000000000000667e662318cf1863b13e000000033333f118c618cf1d45f
  | 7 => 0x2aaaaf925291527a727580000001555557d2948a917fcf9c0000000aaaaaa494a4548a9c1c6000000077777735ad63ac75f0ff
  | 8 => 0x2eaaaa927a99532a707180000001575555929eaa917b878c0000000aabeaa494a4f48a9d1e600000005555d564a522f55ee1e3
  | 9 => 0x4440406d294c2985898200000002220201294a614c280400000000111010094a530a6140200000000077777735ad63ac75f0ff
  | 10 => 0x44404025294c2985008000000002020201280a2144280400000000111010094a530a61402000000000aaa2a25b5ad95b2b111c
  | 11 => 0x4440407d294c2987999200000002220201294a614c280400000000111010014a530a600000000000008880804a5298530a0100
  | 12 => 0x6662623739cd39a710f000000002eececd6f7be77cef447c0000001111f0094a53fa6141324000000088808f4a529853fa0549
  | 13 => 0xfffffff901010488020040089027ffffffc002022000010020038000000001ffefeefffff7feffe3fe0000000ddd5d56ef7baf75ee1e3
  | 14 => 0xfffffff999d9dc8c632c658ef0ffffffffc88a8aa44211422847873ffffffe44544122108a10023429fffffff22202a91084008a1160c
  | 15 => 0xfffffffa22626521083106217707ffffffd11313010841883003303ffffffe88988148420c40085541fffffff404040a4010020042220
  | 16 => 0xfffffffbb903fcad6201678ab26fffffffddc21fe16b010b3c13927ffffffeee00fe0b580059e08893fffffff707070b581602c05f224
  | 17 => 0xfffffffbbbf904ad6b3c400cd4b7ffffffdddfc2216b59e02023a4bffffffeeefe000b5acf00011125fffffff77707fb5ad602cf5f66d
  | 18 => 0xfffffffbbbfbfdad6b3d67aff7ffffffffdddfdfc16b59eb3c3336fffffffeeefee16b5acf580bf56dfffffff777f40a5ad67a004aab2
  | 19 => 0xfffffffc04040650144288501807ffffffdddfdfed6b59eb3d7fbffffffffeeefeffeb5acf59fffffffffffff777f7fb5ad67acf5feff
  | 20 => 0xfffffffc4440445294e014007007ffffffe220223294a614e281c03fffffff10111114a028a7001c01fffffff808888ca028c518a0f00
  | 21 => 0xfffffffd555506dad6ead858d8a7ffffffe222223294a714e283c03fffffff11111014a538a7001801fffffff888880ca529c530a0b00
  | 22 => 0xfffffffd5005505ac082dd002047ffffffe8aaaab6c2b3566ac7c73fffffff414141b60590b2162609fffffffaaaaaadb5add5bab1f1c
  | 23 => 0xfffffffd550556dad6c2dd58b867ffffffeaaaaab6d6b756eac7c73fffffff54555536b0aab7423c39fffffffaaa2aa5b5ad95bab151c
  | 24 => 0xfffffffd5554065ad6ea98505887ffffffeaaa8aa6d6b742a847873fffffff55544136b5ba14023429fffffffaaaaaadb5add5bab1f1c
  | 25 => 0xfffffffd5555505ad6eadd0060c7ffffffeaaaaab6d6b756eac7c73fffffff555541b6b5bab6163629fffffffaaaaaadb5add5bab1f1c
  | 26 => 0xfffffffe266667711c738e717f07ffffffe222223294a714e283c03fffffff555555b6b5bab7563e39fffffffaaaaaadb5add5bab1f1c
  | 27 => 0xffffffff878787fc1f43e87f9927fffffff838383fc0f21e43ccc93fffffff999999dce73ce79c5fc1fffffffccc0ccee739873ce2760
  | 28 => 0xfffffffffd07fefff6c3ffdaba6fffffffffc03fc3ff041ffc11127ffffffff1f1f1ffa7f8ff1ffe49ffffffff7ffffffafeffdffffff
  | 29 => 0xfffffffffffffffffffffffffffffffffffffff03bfffffcc3aaecbffffffffffe001fffff04011125fffffffffc0ffefff987ffe6769
  | 30 => 0xfffffffffffffdffffffffaff7ffffffffffffffffffffffffffffffffffffffffffbffffffff7bfbffffffffeeeeeeff7bdf7bef3ffc
  | 31 => 0xfffffffe460607729cc398711907fffffff030303b80e21c4388c83ffffffffffffffffffffffffffffffffffffffffdffffffffbdfdf
  | 32 => 0xfffffffe6046647380a39e007207fffffff32033139ca61cf281503fffffff9801981ce020e7800881fffffffc4ccccee238e71ce2fe0
  | 33 => 0xfffffffe660667739cc39e713b07fffffff32033339ca61cf281d03fffffff9899995ce22ce7885dc1fffffffcc40ccae711073c42660
  | 34 => 0xfffffffe666623739cf39a714f07fffffff33320139ce794c282603fffffff9998001ce73c04001101fffffffccccccee739e73ce2fe0
  | 35 => 0xfffffffe666607739cf398715d07fffffff333333b9ce79cf38bf83fffffff9998995ce73c45885dc1fffffffcccc088e739e02800e80
  | 36 => 0xfffffffe666667739cf39e717f07fffffff333332b9ce79cf10bb83fffffff9999981ce73ce7801981fffffffccccccee739e73ce2fe0
  | 37 => 0xffffffff777757fbdefbdd79fde7fffffffbbabbbfdef75efbcfdf3fffffffc5d5d5fe179af35e7e79fffffffc8c0c0ee5398730e2320
  | 38 => 0xffffffffffffff7ffffffff77fdfffffffffffffffffffffffffffffffffffefffffff5fdffbfffffffffffffeeeeeeff7bdf7bef3ffc
  | 39 => 0xffffffff777777fbdefbdf79ffe7ffffffffffffffffffffffffffffffffffffffffdffffffffddff7fffffffffffffffffffffffffff
  | 40 => 0xffffffff878787fc1f43e87f9927fffffffc3c3c03e0fa1f4030003fffffffe1e0e17f07d0580be449ffffffff070f0bf81607d05f224
  | 41 => 0xffffffffbffff87d7f7fef8666dffffffffd3f3f3fe8fb9f73fff93fffffffe5f5f5ff17dafb5ffe79ffffffff8f0f0ffd3f87f0ff324
  | 42 => 0xfffffffff800007fe08010000007fffffffe3e3e3ff4ff1fe3ffc93fffffffefffffff5fdffbffffffffffffff7ffffffafeffdffffff
  | 43 => 0xfffffffff807fa7fe083ffd22a4fffffffffc03fd3ff041ffe91527ffffffffe01fe1ff820ffe08893fffffffff007f0ffc102ef04449
  | 44 => 0xfffffffffc07fa7ff4c3ffd22a4fffffffffe03fd3ffa61ffe91527ffffffffeeffe7ffae7ffebe9fffffffffff00ff0ffc107ff04449
  | 45 => 0xfffffffff907fcffe283ff8ab26fffffffffc23fe3ff051ffc13927fffffffffabfedfff75fffdcbd7fffffffff80ff4ffe987ffa4549
  | 46 => 0xfffffffffa67fd7fe8b3ffa3774fffffffffd03febff441ffd199a7ffffffffe55ff3ff8aaffe2bcbbfffffffff2aff9ffc557ff15e5d
  | 47 => 0xfffffffffbfe057febbf98255597ffffffffdfc003ff5de0802224bffffffffee1ff7ffae0ffebecdbfffffffff4cffaffd167ff46ee9
  | 48 => 0xfffffffffbfffdffebbfffaff7ffffffffffdfffebff5dfffd3bbefffffffffeffff3ffaefffe3bdbffffffffff7ff0bffd77ff05fab6
  | 49 => 0xfffffffffd03fcfff6c1778ab26fffffffffe23ff3ffa71ffe93d27fffffffff01ff9ffd30fff48e93fffffffff7fffbffd77fff5feff
  | 50 => 0xfffffffffd57fefff6ebffdafaefffffffffeabfe7ffb75ffc57977fffffffff55ffbffdbafff6bebbfffffffffa0ffdffed87ffb574d
  | 51 => 0xfffffffffe07ff7ffcc3fff33b4fffffffffffffffffffffffffffffffffffffffffbffffffff7bfbffffffffffffffffffffffffffff
  | 52 => 0xffffffffff87ffffffc3ffffbb6ffffffffffc1feffffe0bbd7d9b7fffffffff99ffdfff3cfffcdfd3fffffffffccffefff9e7ffe6fe9
  | 53 => 0xfffffffffff8027ffffc10544c97ffffffffffc003ffffe0802224bffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 54 => 0xfffffffffffc027ffffe98544c97ffffffffffddcfffffeb9d7e3ffffffffffffe001fffff04011125fffffffffff004fffff820a8992
  | 55 => 0xfffffffffff8447ffffc14047497fffffffffff55bfffffdd7ba7cffffffffffff009fffffa6151325fffffffffff804fffffd30a8992
  | 56 => 0xfffffffffffa057ffffd10255597ffffffffffcaa7ffffe2a867a7bffffffffffe553fffff15433d3dfffffffffff209fffff8a019a96
  | 57 => 0xfffffffffffbfd7ffffd77a777dfffffffffffdfe7ffffebbc77b7fffffffffffee17fffff5c0bf56dfffffffffff4cafffffa2c4aef2
  | 58 => 0xfffffffffffc467ffffe9c547c97ffffffffffe033fffff4c2a2e4bffffffffffeff7fffff5debfdfffffffffffff7fbfffffaef5feff
  | 59 => 0xffffffffffffffffffffffffffffffffffffffeab7fffff6eae7e7bfffffffffff55bfffffb7573f3dfffffffffffa0dfffffdb0b9b96
  | 60 => 0xfffffffffffe677fffff9e757f97fffffffffff03bfffffcc3aaecbffffffffffffffffffffffffffffffffffffffffdffffffffbdfdf
  | 61 => 0xffffffffffff87fffffff87fddb7ffffffffffffffffffffffffffffffffffffff99dfffffe79d5fe5fffffffffffccaffffff3c4aef2
  | 62 => 0xfffffffffffffcffffffff8ef6ffffffffffffffd3fffffffeb376fffffffffffffe1fffffffe199b7fffffffffffffffffffffffffff
  | 63 => 0xfffffffffffffeffffffffdefefffffffffffffff3fffffffeb3f6ffffffffffffff7fffffffebfdfffffffffffffffbffffffff5feff
  | 64 => 0x3ffffffffffffffffffffffffffffffffffffffffeffffffffeeffb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x4d97c9868f3c930d9076261bb0e84c3
  | 3, 0 => 0x6b1c8dc4c4569d4dc4c47821cd24c46a24cf84c47ba4cf24c466a3cd24c4569d8b24c4762b4d84c46b1f8e64c469a6cd24c46b33cae4c4
  | 4, 0 => 0x56a7cea6f262ab5469c349215acc8519b498ad251a4cd24a555aa1267c262bc95aa33b8e95e4ad5196098ad6519d0d24c56b3211e56262b599ea33b8e9600f24997c98ac051a4cd24a556a8d3669262b5946933d10d59e93329308aad651a4cf24c5762b50e56262ab54676349315e4ad4497c98af9409f8ca4c57932d265f262c019e93329315acc84796c98af256a78be4c57ca24fc5f262b595aa34a9dd5eac8479a498af24997c984157bbb99e56262b59908f3e931584a3479a498ad66423ca84c5
  | 4, 1 => 0x74a8d265f252b593e72379315e4ad2f94898ac451a4cca4a57cbb10e69262be59e93329315cea3439a498af269b2cac4c5
  | 5, 0 => 0x6b2b546771f8e99acce51a4cd2436792b54669260a597ead51a4cd24c6733214693349319c6ad51a4cf04c674ab5469d349299acad519b4d24c66b2e94c93349319ac93391bcd24c66b33d4669260a59e4ad51a44d24c66b2b54088349319acbb51a3cd24c67fbdd9093349319acad449f8be4c66b2b4ee6f348fd9acbd51a4cd24a6762b5468e349319accf51a44d24c66b3214693291319acc151a4cd24c656a8d1e69261219acad4ca4cd24466b33d469a349319acbc51a1cd24c67634da293349319acc851a4cba4c66b33d46932f131a00d651a1cd24c66b2b54697349319acad51a58d24c6
  | 5, 1 => 0x6cab54693349319acae51a4cd24c66b2b546933b9699aca34997c984366b2b14690349319acad519f8ee3a672ab54693349299d2ad51a4cd24767cba546932f9319e4ad499a4be4c67bbd59093349319c2ad51a4cd24c66b2b53293349259aead51a4cd24c66b33d2669329319acad51a4cf438651a4cea72349319acad5424cf84c66b3214656260fd9d2c451a4cd24a656a8cee75348fd9f2ec69a4cd24c6702b54a93349319acad43964a44c66b2b5469c348f59f2c451a4cca4c678ab546933491d9acad47964a84c67bb599e692b1319acc451a74d24a66b2b5027e329319e4ad51a34d24c6
  | 5, 2 => 0x7934d5a692b1319d8d656a1cd24c6792b5469c349319acad51a3cb04c66b2b50e592b1319acc651a4cbe4c66b33d5a93329319acc45424cd24a66b2b54693321319e4ad519dcd24c67cab5267e3293197cad51a20d24c674ab55093349299c2ad51a4cbe4c66b33d4677349319acad47964ac4c67fab54693329319acad51a4cb84c67fbb1a693349319acba51a4cf04c66b28cee72348fd9acad51a70d23f6793094693349319d2d351a4cd24a6732b54693349319acb851a4cd24c66b31d4693349319acad51a4cbc4c66b2b5466d2f9319acad51a4cb04c66b2c14693349319acad51a2cd24c6
  | 5, 3 => 0x792b54656260e99f2d251a4cd24c656a4cea6f349319baad51a4cca4c67bb114693349299aca34997c984a67cb014693349319acad51a74f84c6722b5468f349319e4ad519a4a84c6003599e93329315acb451a4cbe4c67cbdd9e93349319acc451a4cd2436003b15a87349315d6ad51a4cca4c656a8d2665261299acad51a4cf43a66b2b546952b1319acad51a4c982767cb59267e2f9319acad50a40d24c6
  | 6, 0 => 0x6b2b546932f9305ce006b33d46692b1319acb956a8d2656263b595aa349994982e76b2b546933295098ed656a8d267c26129c00d651a4cd24c0733595aa3499307e2877db595aa3499a498e006b2b5465f2605d9acac51a4cd262263801acad51994981760024cd24c0b05418c0051a4c981d0a8319acc956a8d2669263801acad51a4cbe2e66b2b546913f1a498ed656a8d289334931c00d656a8d26651733595aa3439a498197003595a8f3496498cd661ab5469334931db4d656a8d2669263bddc8ad51a4cd24c76b2b55293349005ce0067a8d2669260319e4d656a8cd256263801eed667a4cd24c66b2b546933b96498ed659a8d2669260b9dacad51a4cbe52263ba5acad51a4ccc4c7
  | 6, 1 => 0x7bb595a7e3495898e007928d2669260559acc456aa52669203b595a9334964984977cb595aa8499a498ed656a8d266b34931dfed656a8d2669263bd1acad51a4cd24c7003595aa4499a454cd656a8d268c34931dacd356a4cb256263c01accf51a4cd24c779b595aa3499a498e006b2b50e692c9319eedd56a8d2669263b595aa349a0cd24c70028d26691705418cd667321469334931dacad51a4cf45f263b595aa3499e0983c7003c95aa33495898cd656a8d349334931dacad51a4cd24c06bb595aa3469f8d24c76b2b546933494c98ef66b2b5469334931dacad519f8d24c14bb595aa3499a4983876b2b546933493014ed656a8d0e69260fddf2d656aa52669203af95aa3499a4ba4c7
  | 6, 2 => 0x6b2b546933493004e006b32146932f9319f8d656a8d2669263b595aa3499a4981a76b2b5267e3497c98ed656a4cfc6932931c00f956a8d2665263359a6c651a4cd24c7003595aa3499303ecd656aa9266927931daccf51a4cd24c1d3bb1acd356a4cd24c76fb595aa3499a498ed656a8d266926109df2e456a8d2669263b5988ad51a4cca4c76b2b546933115898ed656a8d265d2c931ddad656a8d2669263b595aa33b9a4ac3f7003c95aa3479a498cd656a8d264c1d099dacc856a8d2656263be1acad50a4cd24c76b3115aa34998098ed656a8d265d2b131df2d651a4d0e69263b5994ad51a4cd24c76b2b548933493054ed656a8d26692603de00f256a8d2669263b595aa349a08d24c7
  | 6, 3 => 0x6b2b546932f93070edb6b2b5469334931dacad54a4cd256203b595aa3499a4984677cb59a6933f1a498e00762b54693348b99acc451a4cd24c253ba5acad51a4cbe4c7003b1a6ad499a498cd656aa8fc692b131c00d656a8cee691fb001acad499a45c1660035946933493028cdc56a8d2669260b9dacaf56a8d2669263801acc451a4cd24a66b2b546933493044ee956a8d266926129dacad51a4cd24c033b557cad51a4cd24c76b2b546933493058e006e2b54693348b99f2d656a8d266925bba5acad54a4cd24077f3595aa3499a498ed656a8d266930931dacad51a4cd24c19bbc95aa3499a4983a76b2c95aa3499a498ed6622d1469334931c00e956a8d26692533c95aa3499a498047
  | 6, 4 => 0x3599ea3499303acf9762b5469334931dacad51a4cd2512638015a93348b82c0c66b2b54693349308eef97bb11469334931c00ad51a4c5c1d063001acad519fcd22e66b2b546933493056efd6b2b5469334929dacad51a4cd24c02bb595aa3499a4983976b2b546932f95898ed6682b5469334931deed656a652669263b595aa349994ac4c77cb595aa3499a098ed656a8cb256260fdc00f96b28d265f2633599cad51a4cd24c77cb5978a3499a498ee96b2bd469334931de4ad51a4cd263263bb15aa3499a4982e77cb594693429a498ef97bab5449334931dacc551a4cd2562638015a93260742c0c66b2b54693421a498ed656a4cee6f34931dacad519dcd24c1fb801d8ad519a498176
  | 6, 5 => 0x359464c0e85c2acd656a8d266926081dacad51a4cd24c03b801ac93348b82c1566b33d4693349305ce006b28d262e0e8559acd351a4cd24c253b595aa5499a4983777cab546933498898ed65b2b5469334931db0c456a8d26692638015aa3499a4980566b2b54693349307ceec622b5469334931dd2dd56a8d2669263bc5d8ad51a4cd24c7003599ea3499a45ccd656a8d266926041dbcd656a8d2669263b8d5aa3499a4983f776b595aa34997c98ead51a4cee7534931dacad51a4cd24c0c3801ac93260742c1566b2b546933493000ed656a8cfe69260b9dacd35a28d2669263b5998ad51a4cd24c7792b546933493090ed66428d268634931c00ad519303a170633595aa3499a4981b7
  | 6, 6 => 0x3595293349002acd667b11469334931dacad51a4cca4c1cbbe5acbd51a4cd24c7723595aa33495898efa6b2b5469334931dacd056a8d1e69263b59a6bc51a4cd24c76b2b550933493094ed656a8d00692b131c00ad51a4cbe4c0633a95aa3499a4ac4c76b2b546933c13064eec74ab5469334931dacad51a4cd24c17bb595aa349a28d24c76b3214693349301ced66428d26692610dc00d656a8cd24c1db3596ea3499a4983a77cb599ea3499a498ed656a8d266a34931dacac51a8526692638015aa9499a4800c66b2b546933493024ed656a8d2669260d5dacbd56aa52669263801acaf51a4cd24c6003595aa34993042c006b2b54669260cd9acad49a00d24c203b595aa3499a498137
  | 6, 7 => 0x6b2b54656260fc74ef974b11469334931c00d856a8d26692633595aa3499a4944076b2b546933494898e0056a8d26692602d9d2d667a8d2669263b595aa349a48d24c77cbdd5a933f1a498ed656aa52669200e9dacad51a4cd255263b595aa3499a4981976b2b54693260c850ed656a4cfc6926111dacad51a4cd24c183b595aa3479a498187003594693329302acd65aab5469334931db0d656a8d2669263b595aa951a4cee6977cab546933499498ed656a8d268634931dacad51a4cf669263b5978ad51a4cf04c76b2b54693389a498ee46b2b546933c131dacad5328d2678263b595aa3499a4c64c76b28d2677391a498ed65628d266926021dacad51a712669263b595ea3499a498087
  | 6, 8 => 0x6b2c55aa3499a498e006b2b55293200759acad499bcd256263bdd5aa3499a4984a772b595aa9499a498ed656a8d388f34931df2e956a8d2669253bbdacad51a4cd24c76b2b546933493038ed656a8d2669260b5dd0d656a8d2669263b595aa3439a4983a7003595aa3170742ecbe56a8d409334931dacd556a812669263b5980ad51a4cd24c77cb955aa3499a498ef86b2b1469334931dacad51a4cd254263b595aa3499a49c4c76b2b546933493086ed669ab5329334931dacad53a8d2669263801acad260742e1666b2b54693349303cebe56a8d266926045c00d656a4c5c1d0b33595aa3479a4983a76b2b546933493002ed656a8d2665260e9dacad51a4cd250263bddaccf56a4cd24c7
  | 6, 9 => 0x6b2b54693349304aed856a8d266926045e02d656a892669263b595aa3499c0d25676b2b546933b9a46ced656a8d266926025c00d659a8d2669173359a4ad51a4cd24c76b2b54695499a498ed656a8d26692608ddf2e969a8d2669263bddd6ad51a4cd24c76b2b546933493062ed656a8d266926931df2d66228d2669253be5acd35124cd24c7
  | 7, 0 => 0x6b3115aa3499a4981186b3115aa349a14d24c874b595aa3499a498088003595aa349930801d77cb595aa3499a4ce4c8003595aa3499a4982976eb595aa3499a4982e87cb595aa35124cd24c87eba5acad51a4cd24c86b2b5469334930742e8003595aa349a44d24c700375acad51a4cd22e700395acad51a4cd24c7003595aa334930741776b3115aa951a4cd24c8003595aa3499a4742e7003595aa3499a4980370035946933f1a49815774b595aa350a4cd24c8003598cad51a4cd24c7003115aa3499a4980c76b2b54693349307e3a8003595aa33f1a4ac4c7003595a9334930741676b34d5aa3499a4ac4c8003594693349305c1577cb595aa951a4cd24c87eb5988ad51a4cd24c8003e5acd351a4cd24c700001aca3349302e15674b595aa349a34d24c800001aca3499a45c156
  | 7, 1 => 0x3595aa349a1cd24c700001acad499a45c166003117cad51a4cd24c700001acad51a4c5c1d67bb595aa3499a4982e80035968ad51a4cd24c76b2b552a3499a4ac4c875b595aa3499a4ac4c8003595aa34ca4cd24c7003595aa3499a45c2a7003a5aca3499a4981576b2b5469334930802e86b3115aa3499a4983a8003ddacad51a4cd22e7002b5469334964980c70034d5aa3499a4980c7003ddacad499a4b24c76b3115aa35024cd24c8002b5469334958980c700001acad499303a166003595aa3499a4802e76b2b546933495898248003595aa349a3cd24c77bb595aa3499a4983f86b2b54693349307e36874b595aa951a4cd24c8002b54693349302c0c7003ddacad51a4c981d76b2b546933f1a4983a86b2b5469334930803f87cb595aa3499a4983a8003595aa349a34d24c7
  | 7, 2 => 0x3595aa3499f8d22e76b2b546933b9a4ac4c86b34d5aa3499a4983a8003e5acad51a4cd22e7003595aa349a00d24c7003e5eead51a4cd24c700359a6ad499f8d24c76b2b54693349307e3c800001acad54a4cd24067bb5988ad51a4cd24c8003595aa3499a498447003595aa3499a4983276b2b5469334930741686b3115aa3499a498408003595aa3499f8981d7003e5acad499a498167003adacad51a4cd24c7003e5acad51a4c981d774b595aa3499a4983a87c3a5acad51a4cd24c8003a5acac51a4cd24c7003595aa3499a4984a7003595aa3499a4980870035946933495898157003595aa3499a498247003595a93349305c167003595aa3499305c1d77cb595aa3499a498408003f5acad51a4cd24c700001acad519303a1766b2b54693349305c2a8003594693349302c157
  | 7, 3 => 0x359a6ad51a4c981d7003595a933495898167003a5acad51a4cd22e7003595aa451a4cd22e76b3115aa3499f8d24c8003595aa3499a4984977bb595aa3499a4ac4c86b2b546933495898368003595aa3499303a1670035952a3499a4981576b2b546933495898408003a5acad499a498167003a5acad51a4c981d700375acad51a4cd24c7000014693349302a0c6003595aa3499dcd24c76b3115aa3499a4982e87cb595aa3499f8d24c80035988ad51a4cd22e774b595aa3499a498408002b552a3499a4980c700001acad51a4cbe4c600001acad51a4cca4c66b2b546933f1a4982e80035978ad51a4cd24c77cb595aa3499a4982e800391acad51a4cd24c7003595aa3499a498117003595aa9499a498407003595aa349a14d24c70035988ad499a4981670035988ad51a4c981d7
  | 7, 4 => 0x6b2b54aa3499a4983a8003e5d2ad51a4cd24c700001acad51a4cd22e674b5988ad51a4cd24c8002b5469334930800c77cb595aa3499a4ac4c8713595aa3499a4983a800001d8ad51a4cd24c66b2b54693349305c2980035946933493074157003597aad51a4cd24c76b2b554a3499a4ac4c87cb595aa3499a4980387cb595aa3499a49816800001acad499a4981666b34d5aa3499a4982e880be5acad51a4cd24c8003595aa3499a45c2976b2b5469334958982e874b595aa3499f8d24c800359a6ad51a4cd22e7003595aa3499a498367003595aa3499a4ac2e76b2b552a3499a4983a86b2b54693349305c168003599ead51a4cd24c7003b1acad51a4cd24c7003595aa3499a45c1676b35588ad51a4cd24c874b595aa3499a4982e8002b5469334930740c76b2b548a3499a4982e8
  | 7, 5 => 0x7cb595aa3499a4984a86b2b5469334958981686b2b552a3499a4982e874b59a6ad51a4cd24c86b3195aa3499a4ac4c874b595aa3499a4ac4c87ebe5acad51a4cd24c8003595aa951a4cd22e700001ac93349302c156002b54693349305c0c76b2e55aa3499a4983a874b595aa3499a498168003595aa334958983f700001accf51a4cd24c6003ddaca3499a498157000015aa3499a45c0c6003595aa951a4c981d70035946933493080157003595aa34c1a4983a76b2d15aa3499a4982e86b2b5469334930743486b2b54693349589e4c86b3115aa3499a4ac4c8003e5acc451a4cd24c7000015a93349302c0c6000015aa3499303a0c60035968ad51a4cd22e7003595aa3499a4982e76b3115aa3499a498168
  | 8, 0 => 0x1acc456a8d2669263be5acad51a4cd24c76b2b54693349305ce006b2b54693348b9800d656a4cd24c0b3001acad51a4c981d67bb595aa3499a498ed656a8d266926101dacad51a4cd24c1d3801aca3499a4981566b2b552a3499a498e0056a8d266926031800d656a8d26692633595aa3499a4b24c76b34d5aa3499a498ed656a8d26692b131dacad51a4cd24c0b3ba5acad51a4cd24c7
  | 9, 0 => 0x1acad51a4cd24c6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x665e264928a26b6d1a79b28c0957f3bb
  | 3, 0 => 0xdd77130baa3ff8e19ed0cf6f9655fc995f9974dc4e59bbf543d1b78d361e65a8216356280e975a0a08ca2589
  | 4, 0 => 0xb9c09207aad64d149e78d5409e3b1d8d9c5f68e587a5e792836a11bb7bf57fa7779f32ea70ee4c6c6935a7af63ae99d55b52792d5956105a539bf2d952c0e8b65102bcb7500a2c1049e63d2c4620dd6b45b9aedb344cf7ad33c6ebfa2d65a5832b778ffa2a082587239df0c5231d4f181d3bfd5a19c31c491806906f17a51a010fe33fd30fbf1d5a0fa998600885e28e0705820505b942600477a07302ef2249
  | 5, 0 => 0x5206566c515c55394f2516d34d7389fb4d52b2544ac127924aaf1795499c507f494b5f1e47afc68f46a0a1cf40cb3ff43de8b06a3d6945183d3caef23a173bee37ee4d6a36896439355295e2335cbbe430d52f973000efa12f0e9cef2ef2d7202e1127c42dc5eaa42da08b192c47274a2c239202294de0f928431742280c492e270ea73d26f1e51f2329e8cf20ac19862087e7e6205a05c41dfc18da1cc9bb821c59ebc91bf6389819de048518b407f617d939a6171b612515196bc9150907fd14dd1ac5114822aa0f97aa600f6823ac0e0122d10dce077a0cb0ceaf0baa68d20b7cbdcd09e90b330992b5a3092f73db0887573f051708860307be3b00b16fc7
  | 5, 1 => 0xf5842767f33966ece8bf1e6ee4055355d6a1b211d6a1a660d5abaa82d3ffc211cdf43c4ccd1a7864ca6e24e1c4835365c00c7c16bf45672bb9779ceeb6da1de7afca69c7af78672babed3467aa579025a9341fada8042435a66948dca185310f9d2bbdd298ff0fb98eaa16fb8e5f52048ccbafbc8bd78321871c714086ca4872825ce31480a918488085bb027fc7a1657d7e64287a5ac1b87972c02f7913775871e8c59f6f745089640c49c1631a080862a1bc3461f9c5c8614d71a85f6304105c97181f5c71fab65bc61cf359ba5686585813a857a0ea13
  | 6, 0 => 0x26da8d8426b26c25261d5987258a5a0b25274fc524743b9923ab263223877a3b2355a11c2266089e224b9db71ff5e1741d9acb7a1caa23ef1c6be7d91c4634b01c10eff91bfd78e21be900b41bb8754c1b2e12d21ae705c419cba4e9197760661965b0de16d6b7db1495000714416ccb13757638132bdf8e12ca250b12b42b7f124a629911e22e88117648da11232f46110e0a2f10aa3b10104c16bb0efde4750ed6a16d0dcfb4ad0cbf2c040ca8815a0ca3e60d0beff36e0ab3c8f50a8015ec0a1f1f2e0a077e700958e29909214e55085aceac07cd865c071b18da04eb45bb0454d5ff044d5f79033ba6f302d4b96502ac9d4d0162573b00919815004f05df
  | 6, 1 => 0x533dce3c52cc011f52534b56518da69b516d536e50e3a8b9503dd03d4e7127484d1923aa4cecece44cb892a84b1c65a84a582d3e498ff010494373344873839045f3d37e44ec081e4448a270443e2ac443d4a60541c5a36341c4e3be407b9aae404f4ea7404badf13ff73e693f03d8db3ef915013e1f7d423d21bb713c0469a83bae4e7c3ab4d11139bb0ad1396cd2ce391addc737f3aa74378aea31369885c536901a933606620c35b7f4913526b7cb3446e7003408c78d33f4d9eb32ebb2ce32e30a4b328778dc3269193331870fc53123f36830964cad3015ed872fa914bb2ee634f32ec37aba2e79784f2d17fcef2b1fedc92b050ba72941c5be2912b977
  | 6, 2 => 0x828b43ba823579368160eb3b7fef97987f635db17f3ba4f97edada217e3d422b7e1ad9f07ddfc8467b758bdf7b2f7d717a7a57f77a7678ee7926f1ac78d8f4af7799110477838f74759671cc726c6ce471657aa47105490e705482cd6fce9b0d6de5b7576d2204d26cbc87266b64fb816adaea70698200ff69721b5868955455677814796723447266e5163f66d66f36667d64d8662c7f2866227c976557b8256466388f63c926a9633d1192630ea0b76048d7f05fa331e25f7a7b275f21a49d5ec85f845eaa9ae35e6226ca5cc302a45b9a538f59dcb4ce59cfbc5558adf5665810b38856fe8cd256ef181556b572ab5524ba97550d343c5482df555433477a
  | 6, 3 => 0xc33cbe4ac2e788fbc2dd0091c19bca48c19536a4c0253eb4bb8a2260bb37ba75bac37798baa96cdfb8f82365b58d3fdfb4b18c44b185ef3fb10c42aaaf993c00af265970ace776d1aaea94b2aa8698f3aa597442aa478ac1a9fdd5daa9b9f82ea7d75b21a7c487d0a76cd4f6a46e7b82a43c6338a3f272b7a34a217fa27e4ce9a2580029a12be139a0e3ced5a0d2efc1a00befd79f5e3f269ee7eb159d8a91ef9d66cf5b9a11b5fd973464619713af2e9652e97d94d4ba15934dba5091ec5f4191e417d4900f29a38f87e16c8f6063a18dd8acbd8c56cda88ae1f3f5893ed7c788df4cf487a5e06f8758fe2386e5e859855db90f847799e9842bc56383600392
  | 6, 4 => 0xff727ba7fbd2e51dfbd03819fb3322eafb28f183fab96a9cf9980a8ef85f2f16f56ce5dbf39b0d86f18492dfef40b26bee03bd89edbec2d6edb8da62eda868a8ec987c48ec698cc7e970fe9ce830fe4be66ffc54e28edab2e2671243e18c3062e05a39bce005302ddd700ed9dd36a67edcbdcce3db89c18adb6e4c22dad172acda39e4acd4f7a2dad338dc11d10ef96ed0d4b365d0744db7cfc02961cd50c2f7cb9af541cb6481bfca012436c8e7513bc7b6f5d4c777c626c64402cdc5324440
  | 7, 0 => 0x4b91ac584b1c65a84b0728814a6873094989c3ca47e47ccf46b4b00045e10107453917ad4537e3254447f7c742b14853423b235641bf771d40ca7e2f3f6d98223f51d81b3e31a9073d06800d3afb691d3ae6fba6393fe2193742571535d393ba35a2632934dcff5833cb1345319e7a92306ef0132efb18432ee7eeda2e2aacdb2e0c693c2dc172df2b0d2a672ac5ff1b2aa1ed8b29484c7c250dc11e24cabd792105696320729fce1ed26ba31d4374711d0221fb1bf7f1e21a7ebe3118a85321183f6c04181d835d11fcaba511c07b6e10d08e3e0cbc6fbe0c992a0a093b493508820bb108213318072b89b506a7283c069b5a8b03a6852c012179500056e66b
  | 7, 1 => 0xa2984d22a0e527ac9e7a80f09c6bd9609be2dcbb98f23df4978839219757089096f5c84596b964d390afbdaa8f0d77048e5984658e3db9588d0b34e08ce8ac1f8be68c76888fa83f841c3fc97ed80d027da03c717b7a5ad37a5327807a1a593378b28798789357fa76bd173a7573ddee754f1ae67528e79174af35dd73fb433e72500c8671b7293c70d82d3a70c90b4d70c2dd606ff17eb56e8587776dcadc6c6d84ce396b52475266b3f65c654b78e76535a85d6479cbdb622f0ffb615c0161611283ea60a80ec25c99647d5c125a8a5b50da9c5a02cfca58165df2561fa86f547164fc52e6b2555232bfb65126975f4e0e9cee4db811ca4d022fd24ce43ba7
  | 7, 2 => 0xff48269cfcdf86d4f8b63aa9f6aa5b09f68ef88bf44342f4f353f3c0f0ebedfcf0e9dc7fef080ab6ec9af474eb07d62ce8e6a9b5e89355ebe78cedf4e73dbe09e0caf171e0b4727ddf4cd5f6deb48495dc503b07da811c4fd9e501cdd7fe50a7d7d0b41dd71cc17ed6ea37e8d34e0128d0a99505cf5a0a54ccac8888cb83b47bc80d5125c79b4a1bc691cd51c689d8d3c1ddeda0c0185442be75c9f8bdeb23cabd9a9881bd84c2d6bd566089bc16aa8fba83965aba0880ceb84e0795b81c7e45b6411de2b2b949adb2888b73b0523198af0ad189aee1117daaf0e0c6a9eb81c1a716c4d0a6e61241a644cd9da55ca196a436260d
  | 8, 0 => 0xf51684b0e1c35034d34e0128cb83b47bbc16aa8fbb62b7f0b2b9bc04abe1408d89a2980871512b5261e632e3583802f03c7df962251074a123b38e94214c767f181109b70f74c5d7
  | 9, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xaeaee4a29b86c2b27a659f1f68c1f9b2599eecb45225592d2f9e6c562e28ef7c16da76c90b9f9fd7
  | 4, 0 => 0xe825e560a9346d17a11028809d5377349095f62379ffe75b78a814f6751c9aa173dd97d568a6ecaf658cf9775ec4b4de4fce191f494c2cea4708307e42506b5e374ad7df34f7a4d82ecc6aaf2babc08e1dff2b1c1b4e3af41425f5b111f8eb010ed6fd6c08d575b904c35a66020a5bcc00689560
  | 5, 0 => 0x1bfd15a31b5cfcf21b2e12d21b2d9df41b1ca4f01960efd817fd6eff178f18b41704c3cd1664a5cd165d998b162dfe6814c50522145911e313e1d4aa12d59a771276aa8d123c10c211e22e8811cb22b21189dc7f10dec4b30fa816cc0f30fbf50f2b59280ea714920dba02650cebd3480cc4e9bc0cafe6830c434c8a0be749dc0b20a2710b19cc770b018454097048080910313908a1f8c007e8fde607641aed0748a58506abcc0f06308585058e5d8a04a2817f043967ad03d7a7220397a16203692243036480340326a37d02707835020e3c2b01f3f8ba01eff9c901bc7d8701bc2c4e018c9c7701769d8f012db8e0012802500068956000639de600104121
  | 5, 1 => 0x3b9c41bb39940238398dc35f3966ad6f391bebf53866900c382f026d37a542f2379339ff378aea313729af8436b76f9d3631c6d735fbe47035881fe33587d4933573500434f7a4d833cb657c33a7dfbf33872d86337b881a33363b2d331c77b432ec402b31386bb3310fdb0030e06fbe2e974e612e7de77c2de6ab202dc96f592cbfe0362c39b15d2babc08e2b4a8f822ab874772997dc43296a4a952959212828a68e9f28578408284f7cc12696816b25f3c3aa2546e0c92419cf3c23a5ae682385b05d2355edaf23458b3022cbec5b229206ef226f3b4022406e53222e7a1020ffb02b20f0de1320f0278e20994d0d1f2a94371d25cddb1d189ccc1d0538f9
  | 5, 2 => 0x6834245367c5964466be47b0668df8b26632023e66038ca265b6cd0465376df764cdec6862a2a40c6218f08d61c20f3d60075e165fa529dd5f6dcc6f5ec60c315e6226ca5df004e35c62f4885b83e39c5a95cba05a615e2359eda98259afbe6b5905163754f6348b54a420995371b27d52d689a9517ce34550d7b30350754b20504ec9ff4efd99de4efa15344bec50924a8514a14a47800549f7754b49f064b949d7ea6a494b57e348743b26486d97f947fe76c047897823468a6883455189cb449d30e44405b3a34219729840a9e7833fe5f19d3f3b28a53f1e64063efe89453ee2fcf03e83f9bc3e6cdff33de56f3f3da4e1cd3d4958ed3cb04bcf3c7df962
  | 5, 3 => 0x905f19218fcd8f508eac8e148e5290238c348f508c15851b8aee51c88a1337668a0905ff88fdd03688923b9d885a0e27883e1278881a601486e5e85986abf9a8868d660f863549ec85b9d8398586c9f484e62e7e847799e98391747882846b5c82288fe6815393298138266c80bdc9ba7ff819c27fe1f8f37eafd98f7dc0033e7bad94897bad20697b9821ed7b7a5ad37b298bc17a8661367a5327807a08ba8179035fff78a38a447851131877999aaf77828b6d777c98f877747ee975828c4e74fc7cc173cf9c5f7399f1f573994e5b73371f717261b03f72209af8713a7cec710340437034cd246d8569f86d84ce396c2d807e6bb114746a924f75686b7446
  | 5, 4 => 0xc2dd0091c2c6203bc22fe44fc1ddeda0c1a48d5dc119786ebf6841eabf3cd2f5bdd1506ebdb42814bc3d256dbc351894bb6b2f3ab98308b2b960e2feb81c7394b65a2a41b5615ed0b44e9099b39b6c8cb3335786b317d478b2bfe84ab2b82da8b2453211b120d95fb11cfc69b10ea97aafffa1b4aeeb0e5bae5a3541ae4c8fa9ae205cbfad65fdbaacca232babc71eeaaba84edfab41783aa9cd652ea88ec410a8256fd5a74fe542a6f32cd4a650d251a39949fda0ad32209e8c3ecf9e7a4a9f9e6427619d55b1c29c7f8cec989dd49097b5ea45976c632695bbbe4d926e9d3391fef1b091cc55cb917be11491378f2791129f029095f6239086dd43907efae2
  | 5, 5 => 0xffe55d8af4a8c643f4893e55f20c39fcf01a602fed95e8c0ed6515f2ec706e61e89355ebe808332de77af371e664df3ce5cf2c91e5b6f942e3ed48b8e26665cce1335fd2e1244981dfdf628edb7795c5d976bd04d8912f11d692fd95d651fd0cd5b41b1ad043cb51cf5514acccd2c608cc2f7d24cbf68d34caed2102c945c88bc909bfd0c7566f98c68e5ad8c4e67688c427541ac375720a
  | 6, 0 => 0x8bd1cad08aa5fd508a82a72088eea6d088a485e0873b9890863f9f2083837280832c961080b3e5107f2bf5407ef5bb307d3480907c8b0c3077833ed074c2013073eccb50730f14a0709d0ff06e50abd068022130670bb57065efca1064dca7a0645e4a60605260d06034eab05f9266705f4c86705bf5b30058e5d8a0569136e055bc69804e9ff1004e5d38d04a2817f048e70de045571be04282a5c03f214da03e119d103dfb921037f6ab003589a1d0318e20502ed8bfc02b5874c02881a890233839d020c27d701d1e45e01d06dfc01b2127501a09a6a018b7e7b0161bace0147b8c100e83e9000b870d200b6731800973db80090f9b500681d5c0056e66b
  | 6, 1 => 0x15bb15c0158874e91547b55b15420f0614ff5d99146cd27614693bd81456c41f141c70a7140623f814039ac213f50fba13db4e8a13d82a46134448da12e0d22d12d5c3fc12cac0ca12c89893123139d012074e6011e4d40111c0e87d116ddd7411535bc110cebe4410cc659c10b005d4107cd59410466a9b0ff402ac0fb2ebfa0faab9050f74c5d70f028c460ee924ac0e0ed7a50e0cd1b40dfb8f6c0de9a7fb0db395280da6195e0d661e470cea8c2b0cafe6830caf63560c8d370e0c123fbb0b87207c0b73e5dd0b69cbfd0b564daf0b3f641e0ae964030ad10e6b0a939d0b0a7fd3f909d6748409a2cca609835952097bf92a0921c19f091b873508e7f35e
  | 6, 2 => 0x24eebc6524d26dc5249067f624113b9023e6c84a23b38e9423a084ae235ee17322af8b33228f0aa0227b2a58226ee8552246b2de21ed8af42174584c214c767f212df269211f7f8b20dcbe0520bfb1a520b2c7c9209a96512002120d1ff99b6f1f987e521f8fd2261f545bca1f2a15ed1eca86b21e9956211d66f8e51d5856cb1d46585f1d0221fb1cb0abd91c90d08e1c705beb1bc8c09b1bc19db41bb7d98d1a9ae4001a560aff1a15422619ee1a4b19571f0e19318789192fbc3c19145d2318ef34b418d4c62018889d4d1820631e181d08b4181109b717f20b3b17cf984e178d4423178234fd175fc940174773b616afa4a9164b6b7c162f3b561627718c
  | 6, 3 => 0x366e871f36685445365e33dd354689c834d07fc634bc366434a317b83478ccec34390db43412e6213360b3403281819f32802a4d315942c9314134cb30a0eab93021d0b52fc53c282f88b5cd2f6493de2f36aab62f2666322e32839c2e2aacdb2deef4782c4857812bf49ea92ba89bc62b98d2842aff19702af6eb092ab311462a3bde5829a40860299bcb9129970a9e2950144329484c7c293ea4f928ec990c28ca1f3128ab788728a9829d285784082827753d2818651d28023e51279d486a2795036a274caba826684d9d2662bc10265e477a265e3e6a26371d0c26257855261df5462615efb8257e93be252f4f922529960f251074a12502fb5f24fb84bc
  | 6, 4 => 0x4591d0d84584e8f5453917ad449d30e443f20855437795c44359b7a342dd7af24213b8c542064c5f41a5479341769ecd416d5e1641296f9940f2997540c2ac2e40b50a74409bee7c407c366d404f926a3fdafa743fd2b44c3fccd4573fb4388f3f5ecbd63f3246143f05df303e7ddb3f3e0360b83d0880f83cd06e1a3cc808cd3cb902293caae7a13c7df9623bf33af13be458ad3b60e3053b204acd3afb691d3ae41dea3ad22ba53ac17b653aad9cbd3a90e69a3a48f84e39f9b12539f29152397d451b395f590e393f0cbf393af53e393090fc3929d2c638f48f5b38cf29e438a89de038a02d9838805fe53819b04237816a8d3742571536de5fe336a2a3d6
  | 6, 5 => 0x54bb25e454baff2a54b2487c544c514a53d1b07b53b103ce5394a2eb52eff97c511d0ad550f25e0c50e5d48a50d7b30350cbba1c50a3256b508d0e2b501a5f1d4fd830434f6b027f4f6a90974f5b1c1b4f06f8124ee352d44e900c924e0e9cee4e08f6d24dd41ae24db325f44da8f0b04d6ace324d49f3f54d2b99a64c9650984c8b99d14c7aacfd4c48692e4c439adf4c16c2ea4b91ac584b488e834b3c2efb4aae8ec34a68730949f42a2f4993d26d498d6dfa49875b70492b7bcd49187a4d48dd0e46486311d6484c1add4834490147e47ccf473645194729306746fc92c146bee62346ba5229468a68834683eab946591794465350c645fd39334597bbfc
  | 6, 6 => 0x65f3eeb9656569a864b58b046491a853641ebdbc63ed1e7c63994de56386ff2462aff3bc62aff0056260184d62027b3761e632e3618dfcb96188bcb261274f5e60a9abc6609ce0a76031fcb05fadafdc5f9522df5f91f5a55f3816d85ecf188d5d76b6535d7039735d63fd4b5ccf42285ba571e15b62f0665b1b94c15b0a00135ac803395a95cba05a67e00159e6c29f59d1bda2599bcc42596644af5902f39f58d7496a58d4a28758a1ffb0587e49505838d5755838172a583802f0581e5e5257f69d1657d4e9db57abf8515763c8f95743ce18570d6b28570c2bfb5689a594567a78aa564addeb563e1e1855e637d555d1bd605571e1cd55325c3854df394a
  | 6, 7 => 0x76e181e476bd173a768c598b7665646075efac5375bfbdb1756e937075645927755a954e7556692a752d7d257528e791738b2611731703dd72e5aa9272ab179e7281a5cf7183e44b717c8bbe71633dbc71512b52714c6be871078c0f70ee8a5e70c2dd6070b657097055586b7009a78a6fbc030e6f8fa3596ed32dde6ebba1e56e157cb96e01ad886e008bf26d9960886d75fb346d2da3726d288b446cc53ca46c7982856c271fa46c11b8636c06701f6b870eca6b2954cc6a17a6ce6a0c026a696130cb693df69e6938611c68e4c9eb68cd64eb68c5164968aa45ab683f5add682c0718681e6fc767d41ade67b7430466e47c0066d978df66b3f65c6684ea6d
  | 6, 8 => 0x89a29808899dd406893f7386891b8e15890be53288f539cc88eb1bc8872a223287249341867afe4c865ae9148639310f8625165585991db9857b54bb857123b6856f0d07850b73378451e3308421d46583d29b6383c9d43a8323577082b3dae58293e3cf825d1b38821858b181c55077816dc0ae80edd53c80d06b5b80785e4b7fe1f8f37f512af87f41f8827f0c30ad7eea7f377ecbe4be7eabce917e8134d57e7ef6967e1ac52f7deab5bf7dbfea0e7db028927d8dbff47d8aaedb7d69bf097b8590857b7a5ad37b6d837b7a9d2e2e7a8f8c747a6021327a5327807a2244eb78e423a378d5c9bf78b28798785ce79b783d19f07789a2a6774920cd773d1a50
  | 6, 9 => 0x9c563b1d9c4787cc9c0c47e19b3ceec09aca538f9a8c516b99fbadcb99eab1b39931462198f23df498ab9240986abb7a97d641399762202d972ca0b5966b79c4960d310e95bbbe4d95a4c30c959220419565ee0b953d72669503a17c94f3577a94c9890c94802f079477156b9437ee49942ebda9941c238593ce60ff93b950be93078a5692eda37992cb095792beb31b927f88699234b2af91d7fa1291d22b129112219090a6c7da908664369054253e8fc459428f5fadf68ec0764c8e974aac8e3db9588e0f39408de4549c8d007dc78cf3fc838c9ba4d38bd17ad98bbf9b508b65a4948b643cfb8b0440da8a59f0048a30d25c89e218e789d7d81389ce4c63
  | 6, 10 => 0xb632280cb5d463d4b5a145afb44172bbb441690db3180e2eb2ecf5bab2b9bc04b2888b73b25de986b25d80a2b2570198b1fcb954b1b93600b14964fab12045a8b05004e9b04d8cc3af1f00e3adc6acd3adc247a8ad835b22ad58bd33acd2122bac69814aac572da8ac4957cbac306c39abe1408daaf0e0c6a9eb81c1a9a11170a91382d2a8cd8da1a8c66aaea882fe23a6f32cd4a6ac6abda6540485a6437b3da5d67233a5c198f8a4ece929a45d70fea3ff40bfa284c7aba268e9b0a2589be8a22a2d87a1c9b237a15630aea14e3751a0e29454a097900ca0898f40a04509bda01bb2e2a009b3899fd59ca19fbb61019db18b0a9d70fdf59d5c6cee9c7acf1a
  | 6, 11 => 0xd6d3f8a0d661d167d6529a95d594c47cd4c11583d34e0128d2c06ba4d27895d9d205f092d1a37e56d13552ead0738b86d00934e4cfc8eb1dcf88ae2ece2f87face050aa8cda8e2ffcd61d308cce1c524cce0b60dcbe69489cbb982bacb83b47bc99b100fc81ff695c7092700c6dbf118c60ab928c5a58b4fc4a9a1b5c4266640c3cfad94c2ac8adfc21995edc1ddeda0c0d46ad9c03924ccc02b0b64beeb2973beb3ee7fbe795d27be27dee9bdeb23cabda0d4f6bd423bbebce36460bcdf5508bc16aa8fbb76651bbb62b7f0ba6a4f0dba2262ecb9a4d85eb9363825b90eaa6bb7ecc514b7e01e8bb7d6d6b4b7c789dbb7c0e5d9b71004d1b6ffa53ab6902ac8
  | 6, 12 => 0xff23415afd125becfc83ee68fb2cb4bff9ebd8adf7bd5552f51684b0f4b1c270f4a8c643f3e7aa88f18fc9daf0e9dc7ff09bf170f08eea22f08de555f0232a1bef11951aeef1f8a1ee4d86f3ec9fc4d0ec5af39aeb5ae245eadda1fee9b66eabe9252300e89355ebe7fdefade73dbe09e53126ffe4ffbcebe4cc7330e3abee99e3517978e29152afe2574ec6e24dd7cae21f757de1c35034e1359bb9e124b205e066876ee015de53dfc412b6ded195c2de9586d6de310455ddf4dab4dbdc581bdbb8c5bfdb4c073fd9b3bfe9d937c65ed8d88a2bd7d0b41d
  | 7, 0 => 0x16c3bd401696822416548bba1566d733156645fd14c329fc1472c94f13b5c07413b4200f133c638612ffbf1e1177441310fe2c520f74c5d70f41c6820f2e00960e6e6cc10e133aa20dcae7860db883b80db847da0d7d05c90d6ccf720d661e470cc9132a0c81c7c80c4609d30bb22d520b9d58e80b69cbfd0ad62e180ab6396709eba8e909def1be09c45256098e31660937b64a090c0f5d08b28aee088756960879b4dc0864ff6c07fb10a506a582a2069e7973068c65280576f6c2049161710420173e040a53c503f214da03e37632027fd6af025bae9b01e7eccc01ac8fa0014a7a550141c2b001280e7600d3296200a384f6008eba5e006a36180060eb93
  | 7, 1 => 0x2ab85d612a28764f2a0e781929e9b6a029c172bc290d801d28d8125028bb2ac028b1920c2837fec7282928ad277b2c43264a79f7260e2ef0257a5bb62514142e251074a124b45c62249067f623e4c70a23b38e942353f6a42344e0b423279ace22fb150c22c9556e224d627e221d032f21f71097214c767f2122ff8220f0de13206484311f8ff8821f1475f01dae65771d0f0d2f1cea0fb51cde17d61cac10541c7bfd381c4a79c71c41316c1c12831d1becc0371bd8a7661b5d4e211b12a58c1b0fee131ae44b5f1a2d118e19b5bf7f19b11e9e198c08ba1958b2d5191ad7e41916674519085fa21885bfc8187d334a181109b717815e69174ea76a16fcc005
  | 7, 2 => 0x43ae100043419eb142eb830a425129f341dbdd04417bfcda4131de0940f8c95540782794404597113fea11de3f2bd4c13f05df303e6eedec3e0360b83df4f20e3da9b64f3d7943383c7df9623c67f16a3b204acd3aedc7633ac17b653a39d4c43a00d955392e7ca838795ca436aea51635e433be3574e8dd3563f7993533feec34b0aca7343e2ced33d6a64233be8d7c33aeb62d3329ab6e3314bca232c7418a32802a4d3279c6a032526d31320705b43190d8d8311ce093311a66d330c56c8d2fc8c0582f984e8e2f4ccd682eb5c87e2e7f6e5f2e6bda4b2e3142012e1261362defe75b2d4e6af52d4299452c12fe012c04c2362b88cf462b79f1ba2b2ecf65
  | 7, 3 => 0x61b7de4460db2111609a6d086088844e6029b4e65e8c0cd95e10be6d5dcdc2535d5550e95ccd888a5c2532005bc36b395bbd60545b930b675b1b94c15ace82d65986140f591cd3de5916efae5910d46458d6cbf858bad5e55896ff2f5886c084583802f057ff12d657e863ce57b39162575834a456f0167f567cd572567b84f3559bad555540274755325c38551fc258548c95ee5438e88e53997b8252ad989852251dfc51bd38d150f5199a4f6e18614f68bfbb4f25c9d24e3a33db4de98b8e4da7dbd04c3ebeca4ab799024a5ad14f49f2954349eb4b8f491bc8154909ace9474f72d94736451946d0db1546ba5229467cdfea4668484c45a3734445664353
  | 7, 4 => 0x7e8134d57dff38b07de9960d7dd1b3ec7d1f8e047d12aa467c27965d7c012ec57b4852fa7b15747d7aa5a4117a9a95b97a7c3154796ee8217944ed9c78cd8cf07756055076656460764f2eca761f4960759fab477519e9ce7518c9017436e21873eda18473afcc3373066cbe72e572fb72b2d1b9724daa2671512b52710340436fe7ff116fe26d846e7115256e0a92156da70d946d8569f86cd303ee6c9e7e9a6c0e4f706b6a21ed6a3365fd6a1062ef6992aa5a697764f1690f839a6858560267e8fb6466e4365b66b23f7466642923662ed7c765add0926508b7416442c1f7636dcbbf635d7433630473f162f04ea762e3029a62c14cdd62aff00561e632e3
  | 7, 5 => 0xa1e37178a0c3c69ba078947aa031350d9fb219959ef193419e44fce69d94892c9d7427da9c7ef73d9c7752499ab7e86b9a6585fe9a5bdb8299ef513698ab92409897c97a962b16e194b9444494946ca894802f079316d5bf92ccc53b926e9d3391884477915e56c1907c44358f5fadf68f569a868ef73eac8ea09b808e9b87768e4ccc598e071dee8de4549c8d6a35b78c6569268c5ee5198bdeb57b8b4ade7f8afeec9e8a96ebe08a058e2889a29808891b8e1588b1f788885a0e27877450e2874a226385bd69dc85bbd1e485b0887985991db984aa2f638228f5e381edeff4813a783580d354d380b926617fa4c8f37fa0747a7f8566a77f7b2d547f2051fd
  | 7, 6 => 0xc97f2d61c970fbbcc9503213c8f8e566c8e9f003c5e2cb1dc58d0982c495a363c44ab8a0c2b7868cc2b47146c1d3afb7c185e566c114ae07c10a194bc060bb68bfde483ebf60a63dbf2e1efdbf2a559fbefd6b25be957767be956ce6bb62b7f0bb606fbcb9363825b7b7bf7cb68159b3b632280cb57ce4ebb4ba1ca9b4b5350db3b3c393b396230fb34c8e1db347675ab2b9bc04b29374bbb27e855db244c7bdb218db7ab164e8dbb14b19b7b0f78424b0df4405b03347b6b02c8afbafa8de3cae83c796ada8fbafabe1408daa28c18fa9ea78cfa8bbecefa88ec410a65eb86aa5ecf46ba53e7487a5040c11a3e79175a34c3fc1a311fd58a2823518a256fade
  | 7, 7 => 0xfa0457e0f9aee442f9ac3c6ff8de225ff5b29f32f51684b0f37a0570f2e7c284f0b3a36cf08eea22f080aa6fee99f949ee4d86f3edd43339ed2168edec60240eec47417beb18b59be9f9f92de9a9141ce8896cc8e7453da7e6c153ace58aede3e53126ffe34e68eee2fcc5ebe1c35034e17ee410e139ed12e0e1d1a1e0b3d74fdea8f9c7de7ab98cdc4c19e2dbf32e5ada705ef6d8f40cffd8cc1b64d84c04a0d848828dd821f585d7c5811fd7159ed7d5831c25d53f4cc4d4cb0d65d4a03761d27895d9d1497a0ed11b256fd081b7f3cfac0986cfaa2b5bcf90fb10cf4b522acf00cbe6ce73c592cca308e4cbdcccaccb6e9395cb6e1edaca7ebdf3ca59e416
  | 7, 8 => 0xff5750b7ff469ee9fd7d59c2fd479bc7fbf8bf2efa148828
  | 8, 0 => 0xf9ac3c6faa28c18f8de4549c5b1b94c155325c384736451946ba5229417bfcda404597113ac17b6533aeb62d32802a4d2e3142010e6e6cc10bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x2a262902d44c5205a81084094c2108100086882d4041204a4a0040b4c2048128a6010280084104
  | 4, 0 => 0xc4102000000060031040e98421020010d1050008220140434816a04210200000002a090840800320410000000280104104002122020040040aa262902d44c920500108209412108100042082000c510500000000004244140000002000c9100a021a40a0032440400848800010d105
  | 5, 0 => 0xa000000140084880d44802000000000544324800006488052041201000000020000001000640818000000000212201412108019062101c24842000000000200000004006488080000001000000040000000882201000010d105a4182404c9210802a2621010004110100000006000000100000000800c81030000000751210806028010180000000a21924035132080e8884900c00c02026098040540434808000000100000005000000080000000c0062081204802010021a20a0043441400000010004110000000008004344169a801004248420000000008003244040000002800000050021a20a00434416908690100000003
  | 5, 1 => 0x192201093248068864900a0441200a2004403444248040000000000c9101609804040031040c004208251480200000000074830480c0062882d210d203a2a00404002104100000002d010d202a808240309324804000000153041200000000080000000e9a421008000000000210208c831080c000000280084104001922014443480c0042082534842010000000a0000000590621010000000300000000000000168884900c0500202a89084000000000c000000280000004000000040042440592421009044020100000001484348080000002544c0200a221a4040000000a8886901c350c2020010820800000006a26410180084104
  | 5, 2 => 0xa8990406003244169820900d010d2020000000200000008000000000000005000000000000000288849000000000200000002001044068242100d110d20200188205512108000086882c34c82020000000b4843480a80869018000000500108208003144169a42100544c4202000000020000000c0000002510c9200641884050d310808000000200100103002082080000000a8801100d3500202a890840200000006a262101510c9201609804060042440400000020000000400000005444348080064882800c9105001882054830480800640815010d2030020a20b5132080c000000200000005000000014d200802126490000000000
  | 5, 3 => 0x40000000e9a80101d100220000200204004144140082882d0484200208804000040040e0280101000000020000000751210806a201101d44c820200000008000000080000000800c41048698840744008802888690100000004a221a406004244000062082544c4202000000020000001400420820004110100188209494008040000001800000050000000a004104100000002800c410300000004004344169020900524c0200a21824060040040a9a421000000000100000005093248000064882801041040021a20a00310410000000200104104000000074443480c000000000000004a89904060000000c000000200000004
  | 5, 4 => 0xa8804404004344169a80101000000040021220344324800004208200109101002002040000000a908690100000000a8804406000000158260101434c8203000000054843480c0000000000c91016098040551210800000000200105105000000080000000800620825010d205a221a4074d4008080000001d34802000000000151200806888490000000000409004014d21080400648808000000000188209510088080000000544c42020020a20a00414415024010000084104002002040042440400000028010d1050000000200000000000000280000003a09084094d2108000000001b04c0203a890840200434414006488000000003
  | 5, 5 => 0x2a02090000000003a818240551008808008208200100102a22124010030080c0000002000000040000000b0030080a9a4210000000000a408240081104805024010000100103000000035100880c00000018000000000000004000000140000002000c4103a890840200000010000000200000004a6908402000000080000001800c41020021220285210802a201101304c0203
  | 6, 0 => 0x80000000c0000001800000050000000a000000100084880800411010008020200324404000708100000002000042060032040c0000001544c82020000c204003244050240100000000020010820800324400004208100000005a69004000002840c002088000000003a89884060021040800000028008410300014204000000100000002800000040000000a00008400000000080000003002022060000001400000020000a10300000008000000000001081800000030000000a00008408006008180000004000000060000001400400808000000100192202000000040000002000000040008220000200400000000100002102
  | 6, 1 => 0x20040e888490000000001001922014d210804000000280000005a290040600000000000000280000002000000080042440000620818000000400082200004344000000000800000040001c2060000000c0005080800000050000c20600000014000000100000005002122020000000c0000002544842010000000a0000000c0084880000c91010019020400038404000000200000001000000080000000c00000028000000100000008004244040000002000000020018220000200408000000000000002000000080000001400800810010910100004206000084080000000000c41020019220200000010000000200000004
  | 6, 2 => 0x1882060010440000000010010010200000008000000080082880000021010021a202000000140000001000c91000000000a0031040800010818000000000004202000000140086881800c4102001922020000000c004208200081101001882060020040000000028000210200212200001004000000002000000010021a2000000001000848808010010300108208001044000000000800000040000000800310408006208180040100609804040032040c0001080000c110000080201512108040080881304c020300202204000000100040080000c810300000004003004080001081000000040000000400048404000000100000004
  | 6, 3 => 0x80202003244040000001800801030020220200310408008488080081101000000020031040800000028010110200000004000084080000002510c92010000000a0002840000000020000e1010000000000320408008488080101101002022060040440c00608810004010000082202003244040001080a048020000080206000000080080881d10c920000190204000084040001081801011020021a206000000080064081800000050001420000000010000000054484200a421a40400310408008488000084104001902060010040400200805110d202001822014443480c0000000801001030000000200000000000000000000003
  | 6, 4 => 0x4001004000000002000000020002420000400408000000200000002000000060000000a8242100800000040000000800400408000000100109100a89084020032040c008088000109101000000060000000c000000180109101000042000000840000000020010110200000004000484080000002800401026098040400048408000000000101100001902040000001400000028000a1000000c200004244000000000d210d203000000080000000aa2641018000000400000006004344140080081000c8103000000080000000400000008010d10500192200002104080060880800000040021220000000014000000280000004
  | 6, 5 => 0x4204003244000000002d148020200000004001004080000001000000000000000a0000000c000000000000004000042060000000c00000008010d1030008220000410408000000080084100000000080000840c00000028010110200000008004344000000002d44802010000000a0031040c00848800000e10300192202002144000064081800000050000000a000000140000001c2484200001882040000840000000000010c102a69084020031040e88869010000a100001922000000001000868800000000200004204000000000000002800021000000000a00000004000000200000005001822040043441400808810010d105
  | 6, 6 => 0xd82601010000000000180206000384080000000b04c0202001002060000001400000028000000500000009503048000000002800c110086990404000000100000000800000000000000a000000110240100000000040000000a0000001400000018000000100000000004244000000000800000000000000800000014004208080002102002022060020040800868810008410300080202000000040000002000841030021a2060000001400000018000610100000008002104080000000800000050000000400000014000000180000005001882060021041000000020000000500108206004344000000000d44c4203
  | 6, 7 => 0x200204004044040020080000000050018020400000010000000100002103a221a4060000000c0000001000c110100180206000000000000000800c4102002122014443480800620810000000300000004c130080c0020880001011010000000a004244068886901000021010000000600000008000000280000003000802040003840c006288080002102a221240000324400004208132484201002122000000001400000000010910000000004000000080000001000c01020010820000310408000000200000003002002060030440000000020000210100000008000000140000002000000040019020600400408000000280000004
  | 6, 8 => 0x14000908000000005002002040000000c00608805010d20200000001444248000060081a04802010001c204000000100000001000061020018a2000042440000000028000a100002022000000001400808800000000200202206002104129a42100510c920000000004000000100020080000000050000000a0000001688869018010910000000002004004080080081000000010021a2020031040c0000000000000000000000a0000000c00000008000000000202200000000140000002000c9100a69084020000000000000028000000200000004000000080060880800000054090040000000000000000200084103
  | 6, 9 => 0x200000014000000200000004001902040040440c000000200101102001082000000001400000020010d10000202204003244000086881000c1103001882060000001400000018000210200000000003244000000001000000030021a20a00000010008488080000003a219240200000010000000200000003001882060020440000000008000000400000007444248000000001800c110100188206000000140040880000c01020019220000000010000908100041100000042060040440c000000180000002000000020000840c00000000000a10000000007512108000000002801011020021a20400210404000000200000005
  | 6, 10 => 0x800000010000000200000005000000020040440000000020000000300080200000000100001080510c120200000008000000100064880d10c1203a021a4060031040800620810010d105001822040032440000640810000000400212202002004080000001001011010000000800000010000000200000004000000080020040800648808001210300000000004244000064880001011020002420600324404008008180000004002022060000001000000018000e10000190204000000140000002800021020000000a000000080007081000021010020220000204400000308100000005a8990404000000100001081000c8103
  | 6, 11 => 0xa000000080000001000811000020a200000084000060881000000040000000a003204080086882800000040021a20a00000010004208000000003a620240200000010006488080000002a221a4060004840000620818000210000000008000184000000002800000040000000a0031040c0080081800000040000000800000014000000280000004000802060000000c0020081304c0203000000080000000c002008180000004001822070d32080c00808818010010300000008003044040000000000000010000000a0000840c0000000544c420200182203513108080060881800c81020000420400000010000000000000005
  | 6, 12 => 0x2800c41020001c204004344080000002800c0102000000040000000c000000180101102001802040003840800070818000000500000006000000140000001000000040000000a00008406a264101800841020000000a000000140000002800000040000000a0000840c00000018000e100001922000031040c0003080000000050000000000048408000708100000002000000020000000000600818008010300190204004344080064081000000050000000600000014000000153484200000000060000000800000020000e103
  | 7, 0 => 0x80005080800c91000002420000000014000000180000005000000040000000c000000000000004001002060000000c00070810000000500000000000384080060880800c1102002022020003840c0000000800000050000c2060030440c000000200000002000000000000000000070800000000000014202000000000005080000000010000c2020000840000000020000000000080202000000140000002001011020000000a000000080080881000061000000000600048408000000180000004001822020000000400000008000000100108206000084000080880000000040000000800424404008488000000002
  | 7, 1 => 0x100202000484000000002000000020000000800018408006208180000002000000080000000000000018010d1030010820600000004000000200084103000000000000840c0000001000000020000000400210404000000100000000000000000002840000070818000000400192202000000000001080800000020000000800000004004088000101102000000080000840c0080880800c11010000000600000010006208100000003000242060003840c0000000000c4102000000060000000800808800000000200000006000000100001080800000020000000000210400000000280084102000000080000000c004208100000002
  | 7, 2 => 0x18820400038400006088080000002000000080000000c0000002000021020000000a0000000c000000080000003000000080000000400000010000000500000004000000100000000000c91010000000a00028404000000080006101000000020000840800000020000e1020000000a000000000000001000000010019020600000000000000280000004000000040000000c00808818000000500000004000000100000002800c8103002122020000001400608810000a10100000000004344040062081800000010001c200000000080000000001011020021a206000000100040081000000020000000000000004000000200000003
  | 7, 3 => 0x60000000c00000010000000500102202004344080000001800000030000000600000010000000180000004000000060000000000000008000000000000008001004000060881000000030008020400000014000000080000002000000060000000c0060881000c0102000000040000840400600818001210100014200000000140000000801011010000000000000014004088000000004000042020000001000000020000000200024204000084040009081000000050000000200424400000000100002101000000080004840000000028000000400000002000000000000000000000010020220600320408000000200080100
  | 7, 4 => 0x20000001400010818000000400202204000000100000002800021030021a20000300408000508100081101000000060002840c0005080000000030000420400000014000908180002103000000020043440c000908180002103000000040000000c00000010008410100108206000000140000001000000030021220000000010000000000000003000000040000000000010800008110000192200002004080040081800000040000000a0003840c0040080000061000001c20400000010000708180000001001002060030440c00010800010d10000080200000000140007080000121000000000800000008000000280000005
  | 7, 5 => 0x180204000184000000000800000000020220600434400000000200080100000042000000001000000020000210200000000000000080000002800000040000000200000014000000080000000000000080000001000000000000000300080200000000080001080000000040000000a002104080020081800c11000000000800000014000000180040103000000080000000c00000000000e1020000000a000184080007080800000000000000a000084000000001000000040000000200000010000000200000003000000080000001400000008000000300000008001004080000002000401020000000a00000010000000080002102
  | 7, 6 => 0x8000000000001081000000020000000400048408000000200080101000000040004840c00010810000000200004204000000100000000800061030001c206000000000000001800061030000000000000000000000100000000000042040000000000000018000000300000008000000140000001800000040021a2000000840800608818000e10200000006000184080064081000c11000001c2040001840800200800000000200000008000000100000000000c01030000000a000000080000002000000020021a2040043440800000000008010200000008000084000000002000841010000000a00300408000108100040101
  | 7, 7 => 0xa0000000c000000000101103000000080000000800000010000000200000002000000140042081000000020000000a0000000c00000028000000200000004000000080000001000000040000000a0003840800000018000000300000006000000080000001000000020000000a000000140064880000000030000000600000000000000100000003000000060000000800000028000210300108204000000140000001000021030000000a000284000005080800000030000000800000010000000200002103000000000000000c000000200002103000000040000000c008088000000004000000040000000c000108100000004
  | 7, 8 => 0x280000004000000060030040c000000280101103
  | 8, 0 => 0x1000000030000000400000004000000000000003000000060000000c0000000800000020000000400000000000000000000002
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
  | 2 => 4
  | 3 => 11
  | 4 => 40
  | 5 => 118
  | 6 => 304
  | 7 => 189
  | 8 => 18
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 10
  | 4 => 29
  | 5 => 358
  | 6 => 822
  | 7 => 518
  | 8 => 15
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 258, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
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
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 258 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 252 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 258 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 (range_split tagChecked_72 tagChecked_84)) (range_split tagChecked_96 (range_split tagChecked_108 tagChecked_120)))) (range_split (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180))) (range_split (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216)) (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 11 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → dat.check 3 i = true := z3_0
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
private theorem z4_36 : ∀ i, 36 ≤ i → i < 40 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 36 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36))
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
private theorem z5_108 : ∀ i, 108 ≤ i → i < 118 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 108 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 118 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 z5_72) (range_split z5_84 (range_split z5_96 z5_108))))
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
private theorem z6_300 : ∀ i, 300 ≤ i → i < 304 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 300 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 304 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split z6_192 (range_split z6_204 z6_216))) (range_split (range_split z6_228 (range_split z6_240 z6_252)) (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300)))))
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
private theorem z7_180 : ∀ i, 180 ≤ i → i < 189 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 180 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 189 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 z7_180))))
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
end Restriction18
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaaeaaaeaaaaaaaeaaaaaaae8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360492699998064329424640, 22, 30)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311926801104881932514844959854389886976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114716

theorem PEqualNP.Outside.L_meta_114716 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926801104881932514844959854389886976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926801104881932514844959854389886976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926801104881932514844959854389886976 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926801104881932514844959854389886976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114716.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 13]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
