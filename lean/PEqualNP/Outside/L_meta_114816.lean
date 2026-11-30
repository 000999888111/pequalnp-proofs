import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114816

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
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0c00000c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (69, 71), (70, 71), (70, 78), (70, 102), (76, 78), (77, 79), (77, 109), (100, 102), (101, 103), (101, 109), (108, 109), (108, 110),
  (68, 71), (68, 78), (68, 79), (68, 102), (68, 103), (68, 109), (68, 110), (69, 111), (70, 111), (76, 111), (77, 111), (100, 111),
  (101, 111), (108, 111), (68, 111)]
def dictW : Nat → Nat
  | 0 => 0xa0a0000000000000000000000000a0800000a0800000000000000000a0000000a000000000000000000080800000808000000000000000005050000050500000000000000000303000003030000000000000000000f0000000f0000000000000000000000000f0f00000000000000000
  | 1 => 0xe0e0000000000000000000000000e0a00000e0a00000000000000000e0000000e0000000000000000000c0c00000c0c00000000000000000c0c0000000000000000000000000c0000000c0000000000000000000a0a00000a0a00000000000000000a0a0000080800000000000000000
  | 2 => 0xf0c0000000000000000000000000f0a00000f0a00000000000000000f0800000f0800000000000000000f0000000f0000000000000000000f0000000c0000000000000000000f000000000000000000000000000e0e00000e0e00000000000000000e0e00000a0a00000000000000000
  | 3 => 0xf0f00000f0000000000000000000f0f00000c0c00000000000000000f0f00000c0000000000000000000f0f00000a0a00000000000000000f0f0000080800000000000000000f0f0000000000000000000000000f0c00000f0c00000000000000000f0c00000f0000000000000000000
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
  | 3, 0 => 0xd51894d35894d52244d55894f51694dd1894d59854bd1894d61894d65494ed1894d520c4d51cc4d51864a3d894d4d894e51874fc9894d51884
  | 4, 0 => 0x1ab5189506a8c4a6a8c48979aa312baa31695d518a4aeb346257546246baa31245d51893a83544893546242bed51895d522c4a828c48101a62429aa3125506a8c1a6a8c4817faa312baa49895
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf3b9f8eee9502cfdcef2c13fce318b63c5695a06b464db09b41aabc2b294c813a07955629685415b8f9c663f7eb5c38b7e7e59bb67723bac63409048282aad761ecb553a130660350dc67b08
  | 4, 0 => 0xfcb71bccf3b9f8eef2c93038e7b7bb68e3e1ebeca9262ae7a3a3a36e79dea2bf7420cb7e5bfcf7a25bafe43b5774f4af494c813839e2d15b3409080f2c03aca02acc67a225a10c1010fad642080c06a0071768c5
  | 5, 0 => 0xf3b9f8ee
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0c00000c0800000c0c00000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793065017619517236196000399360, 45, 109)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0c0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (5, 7), (6, 7), (6, 14), (6, 22), (12, 14), (13, 15), (13, 29), (20, 22), (21, 23), (21, 29), (28, 29), (28, 30),
  (4, 7), (4, 14), (4, 15), (4, 22), (4, 23), (4, 29), (4, 30), (5, 31), (6, 31), (12, 31), (13, 31), (20, 31),
  (21, 31), (28, 31), (4, 31)]
def dictW : Nat → Nat
  | 0 => 0xa0a00000a080a080a000a00080808080505050503030303000f000f00000f0f0
  | 1 => 0xe0e00000e0a0e0a0e000e000c0c0c0c0c0c00000c000c000a0a0a0a0a0a08080
  | 2 => 0xf0c00000f0a0f0a0f080f080f000f000f000c000f0000000e0e0e0e0e0e0a0a0
  | 3 => 0xf0f0f000f0f0c0c0f0f0c000f0f0a0a0f0f08080f0f00000f0c0f0c0f0c0f000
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
  | 3, 0 => 0xd51cc4d59854fc9894e51874d55894d51894dd1894d35894d520c4d61894d51864a3d894d52244d65494ed1894bd1894d51884f51694d4d894
  | 4, 0 => 0xd31214d51890a83544893546240bed51895fea8c4a8354625354624ebaa31235d668c4aea8c5257549312baa31255e6a8c4aea8c4897548b12a0a31204d5a8c4aea8c49175462d2a0d51834
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf730f36cf527f95fe629f8aae601b224e2c02f2fd80ebdf5a6f17e8692f1016892192ce48d6760e588166c7984029c025122c13e4258c4df280312c91e98cd0c100b1e7b0dd4585c09a630f3
  | 4, 0 => 0xfc297946fb59ce60f85b89a4ed14d176e228d526d8bfa19bd80ebdf5d5be05b2d5795dadbdb06641bc4ec54990a3fe226192031f60c97fa658c2dd4043d54682411a3d7237518a8a12400d88101c28cb08fcdc72
  | 5, 0 => 0xd80ebdf5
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
  ⟨dom, goal, roots, pairs, 32, 5, 32, widthAt, 1, 32, 0,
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
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0c0c0e0c0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641477096079360, 6, 38)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0c0e0c0e0c0c0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(320260870308994712681591341082172456960, 70, 86)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0c0e0c0e0c0c080e0c0c0c0e0c0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 7), (6, 7), (6, 14), (6, 22), (6, 38), (12, 14), (13, 15), (13, 29), (20, 22), (21, 23), (21, 29), (28, 29),
  (28, 30), (36, 38), (37, 39), (44, 46), (45, 47), (45, 61), (45, 109), (52, 54), (53, 55), (53, 61), (60, 61), (60, 62),
  (69, 71), (70, 71), (70, 78), (70, 86), (70, 102), (76, 78), (77, 79), (77, 93), (77, 109), (84, 86), (85, 87), (85, 93),
  (92, 93), (92, 94), (100, 102), (101, 103), (101, 109), (108, 109), (108, 110), (116, 118), (117, 119), (117, 125), (124, 125), (124, 126),
  (4, 7), (4, 14), (4, 15), (4, 22), (4, 23), (4, 29), (4, 30), (4, 38), (4, 39), (4, 46), (4, 47), (4, 54),
  (4, 55), (4, 61), (4, 62), (4, 71), (4, 78), (4, 79), (4, 86), (4, 87), (4, 93), (4, 94), (4, 102), (4, 103),
  (4, 109), (4, 110), (4, 118), (4, 119), (4, 125), (4, 126), (5, 127), (6, 127), (12, 127), (13, 127), (20, 127), (21, 127),
  (28, 127), (36, 127), (37, 127), (44, 127), (45, 127), (52, 127), (53, 127), (60, 127), (69, 127), (70, 127), (76, 127), (77, 127),
  (84, 127), (85, 127), (92, 127), (100, 127), (101, 127), (108, 127), (116, 127), (117, 127), (124, 127), (4, 127)]
def dictW : Nat → Nat
  | 0 => 0x5000500050005000500050005000500030f030f030f030f030f030f030f030f0303030303030303030303030303030303000300030003000300030003000300000f000f000f000f000f000f000f000f000c000c000c000c000c000c000c000c00050005000500050005000500050005000300030003000300030003000300030
  | 1 => 0xa0a0a0a0a0a0a0a0a0a08080a0a08080a080a080a080a080a080a080a080a080a000a000a000a000a000a000a000a00080808080808080808080808080808080800080008000800080008000800080007000700070007000700070007000700050f050f050f050f050f050f050f050f050505050505050505050505050505050
  | 2 => 0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c080c080c080c080c080c080c080c080c000c000c000c000c000c000c000c000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 3 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f080f080f080f080f080f080f080f080f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e080e080e080e080e080e080e080e080e000e000e000e000e000e000e000e000
  | 4 => 0xf0f0c000f0f0c000f0f0c000f0f0c000f0f08080f0f08080f0f08080f0f08080f0f08000f0f08000f0f08000f0f08000f0f01010f0f01010f0f01010f0f01010f0f000a0f0f000a0f0f000a0f0f000a0f0f00000f0f00000f0f00000f0f00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 5 => 0xf0f0f0f0c080c080f0f0f0f0c080c080f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f080808080f0f0f0f080808080f0f0f0f080008000f0f0f0f080008000f0f0f0f010101010f0f0f0f010101010f0f0f0f000a000a0f0f0f0f000a000a0f0f0f0f000000000f0f0f0f000000000f0f0c080f0f0c080f0f0c080f0f0c080
  | 6 => 0xf0f0f0f0f0f0f0f0f0f0c000f0f0c000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c000f0f0f0f0f0f0c000f0f0f0f0f0f08080f0f0f0f0f0f08080
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6cd9b3fffffffce7387ce19c7c0020008000000000001e00001e9248892fffffffc21087820847adb166c7fffffff39ce01386701
  | 1 => 0x49122440000000318c083026083fffffffffffffffffffffffffffff7ffdffffffffffff87ffff8524c99300000000c631e0c798e0
  | 2 => 0x124c99300000000c631e0c798e0ffdfbf7fffffffffff8ffe3fcff6d6ab5bfffffffce723ec8b93e
  | 3 => 0x24a502000000000c63704c01800008102000000000001c00700c00020408000000000007001c030000000000000000000000000000
  | 4 => 0xfff7ffdffffffffffff87ffff86dbb76effffffff39cfdf3f67dfb6e5db9fffffffce73f04fd9f0492954a40000000318dc13746c1
  | 5 => 0xb6cd9b3fffffffce7387ce19c7c0020008000000000001e00001e00000000000000000000000000000000000000000000000000000
  | 6 => 0x2840a000000000007781c037892954a40000000318dc13746c10020408000000000007001c0300008102000000000001c00700c0
  | 7 => 0x6db776d00000003def787df7b8524c99300000000c631e0c798e0493264c0000000318c7831e638092b54ac0000000318ddf3746df
  | 8 => 0x75c797100000003e6f807e17c05c70e1c00000000f83e00f81f006dbf76f00000003def7ffdf7bfd24e99380000000c631fec798fe
  | 9 => 0x71c387000000003e0f803e07c01c70e1c00000000f83e00f81f0071c387000000003e0f803e07c03ef4ebd3ffffffffe7e20f8bf20
  | 10 => 0xff53fd4ffffffffffc883ffe481fa1fe840000000ffcc01ffe6017e03f8000000003ff0003ff8001c70e1c00000000f83e00f81f00
  | 11 => 0x7e03f8000000003ff0003ff8001f80fe000000000ffc000ffe0007e03f8000000003ff0003ff8001f80fe000000000ffc000ffe000
  | 12 => 0x7fff87000000003ffffffe07c01fff00000000000ffffff0000007fc3ff000000003fff803fffc01ff0ffc00000000fffe00ffff00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3332666463186c618c6c0000000ccc999918c61b18631b00000001110222021086020846000000000000000000000000000
  | 1 => 0x8885090a1080920240900000001ddcb9b97bdf9b7e6f9b0000000444080818c660198320000000011102020631980660c80
  | 2 => 0xfffffff0008101000010004010000000033316262e739a4e69ca40000000bbb76f6e7398fe63ccfc00000026654aca8c623c88b13c
  | 3 => 0xfffffff666ad4d5ce770ddd3b0fffffffd99ab535739dc3774ec3fffffff444890918c67019c3303ffffffc88a9515108443114243
  | 4 => 0xfffffff666ad4d5ce770ddd3b0fffffffdddebdbd7bdfdb7f6fdbfffffff666ad4d5ce770ddd3b0fffffffd99ab535739dc3774ec3
  | 5 => 0xfffffffbbbf7f7e7399fe67cdffffffffeeefdfdf9ce67f99f37ffffffffaaaf5d5e52919e47499fffffffe2234646842064819064
  | 6 => 0xffffffffffffffffffffffffffffffffffbbbf777f7bde7f7dee7fffffffeeefdddfdef79fdf7b9ffffffff3336666e739e4e79ce4
  | 7 => 0xfffffffeeefdddfdef79fdf7b9ffffffffbbbf777f7bde7f7dee7fffffffcccd999b9ce7939e7393ffffffffffffffffffffffffff
  | 8 => 0xffffffff2f3e5e7e2fa2fe97e2ffffffffc3c7878f83e88fa1f88fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 9 => 0xffffffff8fdf9fbf0fbb3ee7fb3fffffffcbefd7df8becbfb5fcbffffffff0f9f1f3e0fb23ec7f23fffffffc3c7878f83e88fa1f88
  | 10 => 0xfffffffff01fe03ff0443ff8043ffffffffc8ff91ffc513ffe213fffffffff01fe03ff0443ff8043fffffffebfff7ffcbeeffbdfef
  | 11 => 0xfffffffffafff5fff95dfffc9dfffffffffe37fc6ffe174fff074fffffffff2bfe57ff154fff894fffffffffc27f84ffc150ffe050
  | 12 => 0xffffffffffff9fbfffffffe7fb3ffffffffff8000ffffff040000ffffffffffdfffbfffff3fffff3fffffffffefffdffffdbffffdb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xca9a1b4c1d58f4
  | 4, 0 => 0x32be258d5ca9a163572a626565cf17564172a666165ca999d6d72ba258e5ca989b5572a6781a5
  | 5, 0 => 0xca999d7166caa89d5906ca989f6d66cb099d5906cae8a05106cac89d5906caf89d5906ca999d70c6ca989640a6ca989e58e6ca99dd6966ca991d5906ca98a06966ca999d58d6ca98a050e6ca989d5916ca995d5906ca989a58d6cae9dd5906cae8a05906cad89e5906ca989d7156ca989858c6ca989d6cc6cab89d5906ca989654d6ca989e70c6ca9a1d5906ca989f58e6ca98dd5906cae89640d6
  | 6, 0 => 0x32a625880db2a6275b5907ca989d71631c0ca98985906ca98a175641f2a627565507ca989d5902dc0ca989f58d6ca989e75641f2a627564047ca989d59241f2a627564d07032a6275a5980ca989d70c6ca98a075441f2a6281d58e7ca989d59025f2a6275a5947ca989d59001f2a627dd58d7032ba275641b2a627564067ca989d59005f2ba27565107ca989d59009f2a6275640e7032a6775641b2a6275634c7ca989d5901dc0ca98901436ca989d5d641f2a6281f5907
  | 6, 1 => 0x32a6675640c7
  | 7, 0 => 0xca989d59035f2a627564057ca989d59021c0ca989d4056ca989d71641c0ca989d5886ca989f75641f2a627565107
  | 8, 0 => 0xca989d5906
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x793e059127054b87
  | 4, 0 => 0xf028f72378f8e23a76bcc27b5fcda1d153073299507915c92088b7ab0f5a269003296290
  | 5, 0 => 0xe7a8eb35da9ffbc2cfc8edbdce282aa5c1f4ffb8a03b609284c4c3297256f7c0695b1f0a6647910861c9956a53c899955055883b5033f27247d16f7c474d1fc03a8f01153318119332126c82209e5f531f3bac2b1e91c3c4193e806716b0639713c4386d0f1503390f0cc81a0d94ae400569bbea03d7f5e90360e8ab
  | 6, 0 => 0xf776033bf0db5d0fe8385648ade03903a74e9660a4d37abca3b0cf3f976c10948c0bedae81858ed27f152dd87404c0347044ff2c6b7dde5d6a685c4b630f6d4661fa7397582ac467504c5b7a4fbc72aa478b922e3bc6b5752c9a2713230430f02095329220551e271dd9247517ad3590166b40400e2bd19d0b4c967a0aa499fb057f6392
  | 7, 0 => 0xa47b56398c0527e28a5210fb488d4b2a3bf04efc2e1c11bf20a7b9b4062ffba0
  | 8, 0 => 0x21617e83
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x9fb3c6809f49b87597b6de0897afa20d955551188dc4afce85a06a0d847a84598447112684070fc3837b85878260f285814b70738033e6ef800e4bf37f2a15af77d548126b7dde5d6ae0611d6891b078650aa93663f52724637900726370d0f562637e6061c0316d606104745a24f09d571ab3eb54d59c2052a9c99d526b911a50c6279e4b60d5563f6e4a043991b3543553804e350db5d533c1d78a335fc6812e6700b52c5029572be0b31327796e2521f3666f21617e83210efeb61df3be5a1da0eb5a1d68f1a41d3eb68814ff0cd0123ccce4113a00690ff0df290fafacc30fa857a50eb9b9360c2596470a56f41d098dbc1006151bfd01b256e400dc5800
  | 5, 1 => 0xf46d0411f18740e0d4bfbc92cc1b1f59c6398f30be31aa88b48b4d85b322172eb31c2b2faa778df6a909781ca74e9660a2ef01d6a0db6139a00caeb2
  | 6, 0 => 0x75fdb39470de9d9d6de72d9b695b889860b6eb5f5f705f525d379fad5bc527de5a47aacc5a2e9eb55868c69c57e87e2957305b9352d363244c81e0364c6f6acd49482c7b47388f2c44ff25e7439e6ad840886d3f3f9fce3c3ce4d3aa3a62cefa39f2e4eb383b36aa378acddc362481db357d19d533eb71112fadedac2f9699712cd498b72c65d0ff2a19e34429d7c05927a8dc98261733d425a0638d242ffb7e21617e831dbcaf0a1d359c9c1b0258cd19c7b45818a2dbc918553b8c184fcb0e175955b216af77c6163fb4f0161a6021122bcca911aa2c970d0d211c0cdc6c9c0a6c9bc5082865d5080184b607c5503006a9c7c4066a7bee01c7fe8c015f8259
  | 6, 1 => 0xf715c242f65bfd73f4663e45ee67430eed2f251dec3610f4eb7844e1e914329fe78289dbe48a87e4d5b9d23bd4b8f6c6d305dfdfd300a97cd1c3e9cfcf9489d7cc14598dca6142a6c7fb9287c7f88532c50a444dbb5e6a61b748f744b2017af5b0ee618dad333348a9a0c56ca2e83c0aa1352523a118210e9c76784e97fbbb5c964c511d9578240691411a0e8e4441b08c0527e28a5210fb89fac1b78908d017889c7cd5840049f783dedbd4824d33107f27a5697e35ad697b1bf91d
  | 7, 0 => 0xfe5c5798eb47f42fd2dd2e01d21051c1ce45d9ccc82dd68ec73b7667b4ec301bab3067579a7222d494d6bacd8ed28c2789c294e67ac4db557033902c6a154d6767187509649fba646170b02e53f02c7648f420993fff19e23e4ac20938a7f43a384492ab2a0c2e8621617e83195ca098026c869b018f4fc5
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x8010a40748104806804290080000002a6880404000000010a42101d4484202000000028120080400000015048420020880400000000069a42100d04842010000000541210800000000090440202a09084024110080682421008000000120880402812008069a42101520412008010a4060021040e9a4210000000001a09084040000000c00000018000000200108206000000040042081a0480203a4880403402148040000001d34402024090040200000002a242101000000010000000400000004822010052041200429084034d2108050a42100d2041201a6908403491008080000000500852020000000149100802804290020480200
  | 5, 1 => 0x81200804000000120480202409004014d1008029020900000000000000000641100808822010000000002a408240081200802902090080000002
  | 6, 0 => 0x42040000000c0000000800811020010220000018400000000080084100000000060010440c0040080000401010010a206001044000005080800000020000c2000000000c0001080000000000000c2020000000c004288000080101001002060010040800408800000a1030008220200104404000308080040100000142040021440400428808000a100000042020000840400000018000a10000000000000000080000000000801030000420400204404002088180000000000000040002840400000010000000100100200000000000000001000801010010a2040000000c0005080800000010000000400100400004288000000001
  | 6, 1 => 0x40040880800061010000c2060020040800030808008410200080202001004040040080000000010000c20400008408000000000006103000000000001840000010800008110300000002000000040040080000000010010a200000184040042081800411000000c2000000840000010800008010100000000000000080040880000061020000c2000001840000010800000a1030010220200018400000308080002101000042020000000c000000100006101
  | 7, 0 => 0x18000000000000000000000000000000000000000000000600000004000000000000001000000000000000400000008000000100000000000000080000000000000010000000000000004000000000000003000000060000000c0000000000000010000000000000004000000080000003
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 31
  | 6 => 33
  | 7 => 8
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 79
  | 6 => 111
  | 7 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 52, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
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
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 9 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → dat.check 4 i = true := z4_0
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 33 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 9 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → dat.check 6 i = true := (range_split z6_0 (range_split z6_12 z6_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → dat.check 7 i = true := z7_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction5
namespace Restriction6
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xe800000000000000c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 45, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xe8000000c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe8c80000c8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (70, 71), (70, 78), (70, 102), (73, 75), (74, 75), (74, 78), (76, 78), (77, 79), (77, 109),
  (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110),
  (64, 67), (64, 71), (64, 75), (64, 78), (64, 79), (64, 99), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110), (65, 111),
  (66, 111), (69, 111), (70, 111), (73, 111), (74, 111), (76, 111), (77, 111), (97, 111), (98, 111), (100, 111), (101, 111), (105, 111),
  (106, 111), (108, 111), (64, 111)]
def dictW : Nat → Nat
  | 0 => 0x333300003333000000000000000033000000ff00000000000000000033000000330000000000000000002222000022220000000000000000111100001111000000000000000000ff0000ffff000000000000000000ff000000ff000000000000000000000000ffff0000000000000000
  | 1 => 0x77770000777700000000000000007777000000000000000000000000707000007070000000000000000055ff000055ff000000000000000055550000555500000000000000005555000000000000000000000000444400004444000000000000000033ff000033ff0000000000000000
  | 2 => 0xbbbb0000bbbb0000000000000000aaaa0000aaaa0000000000000000aaaa000000000000000000000000aa88000088880000000000000000aa000000aa000000000000000000aa0000000000000000000000000088880000888800000000000000008888000000000000000000000000
  | 3 => 0xe0e0000000000000000000000000e0c00000e0c00000000000000000e0000000e0000000000000000000dddd0000dddd0000000000000000cccc0000cccc0000000000000000cccc000000000000000000000000cc000000cc000000000000000000cc00000000000000000000000000
  | 4 => 0xeeee0000eeee0000000000000000eeee0000cccc0000000000000000eeee0000aaaa0000000000000000eeee000000000000000000000000eecc0000eecc0000000000000000ee000000ee000000000000000000ee000000cc000000000000000000e0e00000e0e00000000000000000
  | 5 => 0xffcc0000cccc0000000000000000ffaa0000aaaa0000000000000000ff880000ff880000000000000000ff000000ff000000000000000000ff00000000000000000000000000f0f00000f0f00000000000000000f0f00000c0000000000000000000f0c00000c0c00000000000000000
  | 6 => 0xffff000088880000000000000000ffff000000000000000000000000ffcc0000ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xc440fff8104011fffffc0ffffe3c3fff81f81fc07ffff000fff
  | 1 => 0xddd5fff9f3c8aa1e0003303f014340006607200cca8000f1c45
  | 2 => 0xe66afffe1c774cc00003c3800088a8001830dd6feffffcffe7f
  | 3 => 0xffffffffffffefe00003ffc00133300061c71e77b7ffff3f3bf
  | 4 => 0x109000018188020000003000000000000000000000000000000
  | 5 => 0xddd5fff9f3c8a332a0003c711464000007880008000000c0000
  | 6 => 0x222a00060c3744400000c180008080001800c01000000300000
  | 7 => 0x80000006000001100000030e002000000060073357fff0e3ba
  | 8 => 0x32ba00078dbf46160000f03700c080001e00c00446000030c3c
  | 9 => 0x3bbf0007efbfe7654000fdc6e8ee54001fbe229d800003f7000
  | 10 => 0x7000001f8000099980030e38f130000061c0002004000c00038
  | 11 => 0x722a001f8c374f32a003fc7115c3c0007e07e03878000fc0fc0
  | 12 => 0xfe00003ffc001fc00007ff8003978000fc6fc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3fc07dffc00007180f817800001f0007df
  | 1 => 0x4009410000000871283f4000010025040000002004a0800
  | 2 => 0x891418660000110283008000022450619800002e34bf82f
  | 3 => 0xc91d596600001903ab208000032475659800004eba1f33f
  | 4 => 0xffff628bc1981fffec01782003fffcdb8a9a67ffff9a0153000
  | 5 => 0xffff76ebe799ffffeedd7cf33ffffdd02f9c007fffbb75f3ccf
  | 6 => 0xffffbff6befffffff782d7c083fffe8e5a03e87fffd00b40000
  | 7 => 0xffffd81d79041ffffb6baf3cf3ffff0c7507887fffdffb5f7ff
  | 8 => 0xfffffffffffffffffc73f83f43ffff8e7f07e87fffedaebcf3c
  | 9 => 0xfffffffffffffffffffffffffffffffbfffe77fffffe0fff820
  | 10 => 0xffffe01fc1001ffffb6baf3cf3ffff6c75e7987fffedaebcf3c
  | 11 => 0xfffffffffffffffffedffcf33fffffdfff9feffffff1cfe0fd0
  | 12 => 0x1fffffdffff3bffffff07ffc107fffffcfffff0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x1f7513
  | 3, 0 => 0xc628114aa48914c6c79147dd6d64c6d8114b207d14
  | 4, 0 => 0x32b6a6d65c6281b5971b205915c6075b596a9226d65c6c81b456fb2a6965b2a6d63971b286d65c6a89b4571b1b58d5b2a99a5971b1e6d65c6ca9b5171a9b5865031b20452caa56d55c6caa34572b2a9d15c6c9e0456ca5b6565c6a85b5971aa78915
  | 5, 0 => 0x31aa26d65c6ca9b6166c6a9e26d66c6ca9b5846c6ca9b5d66c6ca9b5856c6ca9b58a6c6caa75916b2a6da5956c6ca9b58c6c6caa76d16c6ca9c6d66c6ca9b4d16c6ca9b5886c6ca9b58f6031a961c15031b2a9d15c6caa46d66c6ca9b5906b2ba9b6966c6fb2a6d66c6caa66d66c6ca9b5826c6ca9b5926c70a9b6966c6caa56d66031a9b2c15c6eb2a6d66c6ca9b5836c6ca9b5896c6da9b5916031b206d65
  | 5, 1 => 0xc6c9e06d6602a6d60405031b2a2c75
  | 6, 0 => 0x31b2a5875c6caea6d66c6ca9b58b6031b2a6cb502ca9b5805c6ca9b6966c6caa76d66c6ca9b5916c6ca9b5876c6ca9b5936
  | 7, 0 => 0x31b2a6d65
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x4a218365
  | 3, 0 => 0xcc34e031b6835f9b7963c40d19b3f0fd0c9648c607651db3
  | 4, 0 => 0xe035ebb09bc74dc98dbd157b8a52e5548615cd33822d6d117cf883fd7c40bd5f773205516a6cbbed556c0e7a523b04f948f631a544cc075833f3180931db399d2dca38ec28ffbfe625240f6c2116da1a1b72816615542298095628f6
  | 5, 0 => 0xf0a947b2f06550e9ef5008dee9acf611e0a0c33bd8e8968ed7d82a13d302b87bcff5a4d2cf44e277cade5e40c4ed6352c0cecc69bf4eb5d6b54440459dfa44a8899b9a44860206cb7a5cd2856efc826262aaa8164c9ee74d4a2bc22a487606b31db887af14f70bb413d11e0d102d4c660fd5332a0be376a60b2ff3590acf16180ab6c24906b00060016da735
  | 6, 0 => 0xd68e5a1dc557116cc3f6da1c6814fe3e4c96d8814b1681b23e8eeffa2bf4f13726e08d911d3a7ecc
  | 7, 0 => 0x4f534f7d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xda034ab3a11d3d906eb73f9717ae90b3
  | 4, 0 => 0xe9acf611c5e9ba52bb12d4779a5e63c0959db88072613ef25dd9f85e589478894fb042cd4f534f7d4cb0cf88416b80903dbc564c336e1f922c1c12a524dd33931591b425137f5aa912f05ab111eeb33b024b8c72
  | 5, 0 => 0xef4249abea87d9e0e915611edcaed128d60021add577f94ecfba220dce184afacac740d9cabfba35c3f6da1cb37034f2a61bff50a4923cb69a2e4d3a98c32daa957c27ea91f83df38dda5faf8ce3da4d8bd984498b4405e489a791828665be31833dcb887c695dfe75f4859b7594a3877478160772bc09c070b1deb567aea91f6630cb2262b0bf54592514a1590135bf529627554f534f7d4e6286c74c83ad6640ea521e4031daec3e4c715c3c91a6d92b5a5e2829fa26d826e08d912450ac081aec0d3f146a1a31139e94ca0fb1af210a030650057adc8704bf8176022628d2
  | 6, 0 => 0xed34170fe66c9b7ad1c62b1fc2a5050db5569c39a390e62c8b4405e4884f473265d4abd44f534f7d411c9a743403d03d2c451db00813eaa0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20880401083148060062900c20c5201
  | 4, 0 => 0x4204120020880400000000000000001104402000018a202003144080000000c204120000000000003004080000000800c0101000000030d1008021820900000000010000000200000004000000010440200
  | 5, 0 => 0x20000840000000010000000000000004000084000020080000021000000000000000004000108000000002001802000010440000000008000000200082200001004000000001000061000000000200000004000000000080100001002000000000800000000000a1000000000000100400000000000000002000000020032040000050800000610000080200000000000003080000000000010820000000008000000080006100001902000000840000030800004010000000002000000040042080000000020000000000000008004208000000002
  | 6, 0 => 0x2000000040000000000000000000000400000004000000000000000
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
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 51, 6, 112, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff00ff0000000000ff00ff00, 24)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 51 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 51 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xe8c80000c8880000c8c80000c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217631581220737063458250424320, 45, 109)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8e8c8eac8c8880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 70, 86)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeac8c8c8eac8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361641481138401520, 10, 14)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xe8000000c8000000c8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958386924543016960, 77, 109)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00e800ea00c800ea00c800ea00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 9, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffffffff
def goal : Nat := 0xeac8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4042322160, 10, 14)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xea00e80000000000ea00c80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 41, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeac8e8c800000000eac8c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958310939602478784803873775702507520, 49, 57)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00ff00
def goal : Nat := 0xea00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30),
  (8, 11), (8, 14), (8, 15), (8, 25), (8, 27), (8, 29), (8, 30), (9, 31), (10, 31), (12, 31), (13, 31), (24, 31),
  (26, 31), (28, 31), (8, 31)]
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
def dom : Nat := 0xffff0000
def goal : Nat := 0xeac80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction20
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8eac8c888eac8c8c8eac8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (6, 7), (6, 14), (6, 22), (6, 38), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14),
  (13, 15), (13, 29), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30),
  (28, 29), (28, 30), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46),
  (45, 47), (45, 61), (45, 109), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (65, 67), (66, 67), (69, 71), (70, 71), (70, 78), (70, 86), (70, 102), (73, 75), (73, 89),
  (74, 75), (74, 78), (76, 78), (77, 79), (77, 93), (77, 109), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87),
  (85, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109),
  (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118),
  (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 11), (0, 14), (0, 15),
  (0, 19), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 35), (0, 38), (0, 39), (0, 43), (0, 46),
  (0, 47), (0, 51), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 71), (0, 75), (0, 78),
  (0, 79), (0, 83), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 99), (0, 102), (0, 103), (0, 107),
  (0, 109), (0, 110), (0, 115), (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127),
  (6, 127), (9, 127), (10, 127), (12, 127), (13, 127), (17, 127), (18, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127),
  (33, 127), (34, 127), (36, 127), (37, 127), (41, 127), (42, 127), (44, 127), (45, 127), (49, 127), (50, 127), (52, 127), (53, 127),
  (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127), (70, 127), (73, 127), (74, 127), (76, 127), (77, 127), (81, 127),
  (82, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (101, 127), (105, 127), (106, 127),
  (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff33ff33ff00ff00ff33ff33ff00ff00ff00ff00ff00ff00ff00ff00ff003300330033003333333333333333330000ffff0000ffff0000ffff0000ffff00007777000077770000777700007777000033ff000033ff000033ff000033ff00000000ffffffff00000000ffffffff00000000333333333333333333333333
  | 1 => 0x1111111111111111333333333333333311111111111111111111111111111111110011001100110011001100110011000f3f0f3f0f3f0f3f3f3f3f3f3f3f3f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f00ff00ff55ff55ff00ff00ff55ff55ff
  | 2 => 0x2222222222222222222222222222222222222222222222220000000000000000220022002200220022002200220022001f1f1f1f1f1f1f1f3f3f3f3f3f3f3f3f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f11ff11ff11ff11ff11ff11ff11ff11ff1155115511551155115511551155115511331133113311331133113311331133
  | 3 => 0x3333333333333333000000000000000033333333330033003333333333003300333333332222222233333333222222223322332233223322332233223322332233003300770077003300330077007700330033003300330033003300330033003300330033003300000000000000000022aa22aa22aa22aa22aa22aa22aa22aa
  | 4 => 0x33ff33ff33ff33ff000000000000000033ff33ff0000000033ff33ff0000000033ff000033ff000033ff000033ff000033cc33cc33cc33cc33cc33cc33cc33cc33773377337733773377337733773377333333337777777733333333777777773333333333ff33ff3333333333ff33ff33333333333333333333333333333333
  | 5 => 0x5555555555005500555555555500550055555555444444445555555544444444554455445544554455445544554455445500550055005500550055005500550044cc44cc44cc44cc44cc44cc44cc44cc444444444444444444444444444444444400440044004400440044004400440033ff33ff33ff33ff33ff33ff33ff33ff
  | 6 => 0x707070700000000070707070000000006666666666666666666666666666666655ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa55775577557755775577557755775577555555557777777755555555777777775555555555ff55ff5555555555ff55ff55555555555555555555555555555555
  | 7 => 0x7777777700000000777777770000000077770000777700007777000077770000770077007700770077007700770077007700770077007700000000000000000070f070f070f070f070f070f070f070f0707070707070707070707070707070707070707070707070404040404040404070707070707070700000000000000000
  | 8 => 0x88cc88cc88cc88cc88cc88cc88cc88cc88aa88aa88aa88aa88aa88aa88aa88aa88888888888888888888888888888888888888888800880088888888880088008800880088008800880088008800880077ff77ff77ff77ff77ff77ff77ff77ff7777777777777777777777777777777777777777777777770000000000000000
  | 9 => 0xa0f0a0f0a0f0a0f000f000f000f000f0a0a0a0a0a0a0a0a08080808080808080a0a0a0a080808080a0a0a0a080808080a0a0a0a0808080808080808080808080a080a080a080a080a080a080a080a080a080a080a080a08080808080808080809999999999999999999999999999999988ff88ff88ff88ff88ff88ff88ff88ff
  | 10 => 0xaa888888aa888888aa888888aa888888aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa008800aa008800aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa000000000000000000aa00aa00aa000000aa000000aa000000aa00aa0088008800aa00aa0088008800aa00aa00880088008800880088008800
  | 11 => 0xaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaa88aaaaaa88aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8800aaaa8800aaaa8800aaaa8800aaaa0000aaaa0000aaaa0000aaaa0000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa888888888888888888aa88aa88aa88aa880000000000000000
  | 12 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa8888aaaa8888aaaa8888aaaaaaaaaa88aa88aa88aa88aa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa888888888888888888888888aaaaaaaa880088008800880088008800
  | 13 => 0xaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaff0000000000000000aaffaaffaaff000000ff00ff00ff0000aaffaaff00000000aaffaaff00000000aaff0000aaff0000aaff0000aaff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 14 => 0xc000c000c000c000c000c000c000c000bbffbbffbbffbbffbbffbbffbbffbbffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0000000000000000bbaabbaabbaabbaabbaabbaabbaabbaabb33bb33bb33bb33bb33bb33bb33bb33bb00bb00bb00bb00bb00bb00bb00bb00aaffaaffaaffaaffaaffaaffaaffaaff
  | 15 => 0xcccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc00cc00cc00cc00cc00cc00cc00cc0088008800cc00cc0088008800c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c000c0c0c0c0c000c000c0c0c0c080808080c0c0c0c080808080
  | 16 => 0xddccddccddccddccddccddccddccddccdd55dd55dd55dd55dd55dd55dd55dd55dd00dd00dd00dd00dd00dd00dd00dd00ccffccffccffccffccffccffccffccffcccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00cccccccc88888888cccccccc88888888
  | 17 => 0xe0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c0e0c0e0c0e0c0e0c00000000000000000e0c0e0c000000000e0c0e0c000000000e0a0e0a0e0a0e0a0c000c000c000c000e000e000e000e000e000e000e000e000e000e000e000e000c000c000c000c000ddffddffddffddffddffddffddffddffdddddddddddddddddddddddddddddddd
  | 18 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0e0e00000c0c0c0c0c0c00000e0e0e0e0e0c0e0c0e0e0e0e0e0c0e0c0e0e0e0e000000000e0e0e0e000000000e0e0e0e000000000c0c0c0c000000000e0e00000e0e00000c0c00000c0c00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0
  | 19 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea88ea88ea88ea88ea88ea88ea88ea88ea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8c8c8c8c8c8c8c8c8e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 20 => 0xee00ee00ee00ee000000000000000000ececececececececcccccccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaeaaaeaeaeaeaeaaaeaaaeaeae0e0eaeae0e0eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea0000eaea0000eaea0000eaea0000eac0eac0eac0eac0eac0eac0eac0eac0
  | 21 => 0xeeaaeeaaeeaaeeaacc88cc88cc88cc88eeaaeeaaeeaaeeaacc00cc00cc00cc00eeaaeeaaeeaaeeaa0000000000000000ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88cc88cc88cc88cc88ee88ee88ee88ee88cc00cc00cc00cc00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00
  | 22 => 0xeecceecceecceecceecceecceecceecceecceecceecceecceecccccceecccccceecceecceecceecccccccccccccccccceecceecceecceecc0000000000000000eecceecc00000000eecceecc00000000eecccc00eecccc00eecccc00eecccc00eecc0000eecc0000eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 23 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeee00ee00eeeeeeee88888888eeeeeeee88888888eeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000
  | 24 => 0xeeffeeffeeffeeffccffccffccffccffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeeeeee0000cccccccccccc0000eeeeeeeeeecceecceeeeeeeeeecceecc
  | 25 => 0xf050f050f050f050f050f050f050f050f050f050f050f0505050505050505050f040f040f040f0404040404040404040f000f000f000f000f000f000f000f000f000f000f000f000c000c000c000c000f000f000c000c000f000f000c000c000f000f000c000c000c000c000c000c000eeffeeffeeffeeffeeffeeffeeffeeff
  | 26 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c00000000000000000f0c0f0c0f0c00000c0c0c0c0c0c00000f0c0f0c0e0c0e0c0f0c0f0c0e0c0e0c0f0c0f0c000000000f0c0f0c000000000f0c00000f0c00000c0c00000c0c00000f080f080f080f0808080808080808080
  | 27 => 0xf0f0f0f000f000f000f000f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f00000c0c00000c0c00000c0c00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0e0f0e0f0e0f0e0e0e0e0e0e0e0e0e0f0d0f0d0f0d0f0d0d0d0d0d0d0d0d0d0
  | 28 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f080808080f0f0f0f080808080f0f0f0f080808080c0c0c0c080808080f0f0f0f0808080808080808080808080f0f0f0f050f050f050f050f050f050f0f0f0f0f050505050f0f0f0f050505050f0f0f0f0505050505050505050505050f0f0f0f0404040404040404040404040
  | 29 => 0xf0f0f0f0d0d0d0d0d0d0d0d0d0d0d0d0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0c0c00000c0c0c0c0c0c00000f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f0c000c000c0c0c0c0c000c000f0f0f0f0c000c000c000c000c000c000
  | 30 => 0xf0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f0f0f0c000f0f0f0f0f0f0c000f0f0f0f0f0f0c000c0c0c0c0c0c0c000f0f0f0f0f0f08080f0f0f0f0f0f08080f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0
  | 31 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f8f888888888f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f05050505050505050f0f0f0f0f0f0f0f00000000000000000
  | 32 => 0xfafa0000eaea0000eaea0000eaea0000faeafaeafaeafaeafaeafaeafaeafaeafaeafaeafaeafaeaeaeaeaeaeaeaeaeafaeaf0c0faeaf0c0eaeac0c0eaeac0c0faea0000faea0000eaea0000eaea0000fa00fa00fa00fa00ea00ea00ea00ea00fa00fa00ea00ea00fa00fa00ea00ea00fa00fa00ea00ea00ea00ea00ea00ea00
  | 33 => 0xff000000ff000000ff000000ff000000fcf8fcf8cc88cc88fcf8fcf8cc88cc88fcf0fcf0cc00cc00fcf0fcf0cc00cc00fcccfcccfcccfcccccccccccccccccccfafafafafaaafaaafafafafafaaafaaafafafafaeaeaeaeafafafafaeaeaeaeafafafafaeaeaeaeaeaeaeaeaeaeaeaeafafaf0f0eaeac0c0eaeac0c0eaeac0c0
  | 34 => 0xff00ff00550055005500550055005500ff00f000ff00f000ff00c000ff00c000ff00f000ff00c000ff00c000ff00c000ff00ee00ff00ee00ff00cc00ff00cc00ff00e000ff00e000ff00c000ff00c000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff000000ff000000ff008800ff008800ff008800ff008800
  | 35 => 0xff00ff00ff00cc00ff00cc00ff00cc00ff00ff00ff000000ff000000ff000000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00ee00ee00ee00ee00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00cc00cc00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00880088008800880088008800
  | 36 => 0xff44ff44ff44ff444444444444444444ff33ff33ff33ff33ff33ff33ff33ff33ff11ff11ff11ff11ff11ff11ff11ff11ff11ff11ff11ff111111111111111111ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00cc00ff00cc00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000
  | 37 => 0xffaaffaacc88cc88ffaaffaacc88cc88ffaaffaacc88cc88cc88cc88cc88cc88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff888888888888888888ff88ff88ff88ff880000000000000000ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff555555555555555555ff55ff55ff5500005555555555550000
  | 38 => 0xffccffcceecceeccffccffcceecceeccffccffccaa88aa88ffccffccaa88aa88ffccff00ffccff00ffccff00ffccff00ffccccccffccccccffccccccffccccccffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000cccc0000cccc0000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaeeaaeeaaffaaffaaeeaaeeaa
  | 39 => 0xffccffccffccffccffcccc00ffcccc00ffccffccffccffccffcc0000ffcc0000ffccffccffccffccccccccccccccccccffccffccffccff00ffccffccffccff00ffccffccffccccccffccccccffccccccffccffccffcccc00ffccffccffcccc00ffccffccffcc0000cccccccccccc0000ffccffccff88ff88ffccffccff88ff88
  | 40 => 0xffeeffeeffeeffeeeeeeeeeeeeeeeeeeffee0000ffee0000ffcc0000ffcc0000ffee0000ffee0000eeee0000eeee0000ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffc0ffc0ffc0ffc0ffe00000ffe00000ffc00000ffc00000ffddffddffddffddddddddddddddddddffccffccffccffccffccffccffccffcc
  | 41 => 0xffff0000ffcc0000ffcc0000ffcc0000ffff0000eeee0000eeee0000eeee0000ffff0000cccc0000cccc0000cccc0000fff0fff0ffc0ffc0fff0fff0ffc0ffc0fff0fff0ffc0ffc0ffc0ffc0ffc0ffc0fff00000ffc00000ffc00000ffc00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffccffccffccffcc
  | 42 => 0xffffaa88ffffaa88ffff0000ffff0000ffffaa00ffffaa00ffff0000ffff0000ffffa0a0ffff8080ffff8080ffff8080ffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff5500ffff5500ffff5500ffff5500ffff1111ffff1111ffff1111ffff1111ffff0000ffff0000ffff0000ffff0000
  | 43 => 0xffffccccffffccccffffccccffffccccffffccccffffcc00ffffccccffffcc00ffffccccffff8888ffffccccffff8888ffffcc88ffffcc88ffffcc88ffffcc88ffffcc00ffffcc00ffffcc00ffffcc00ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000
  | 44 => 0xffffeeeeffffeeeeffffccccffffccccffffeeeeffffeeeeffff0000ffff0000ffffeeeeffff0000ffffeeeeffff0000ffffee00ffffee00ffff0000ffff0000ffffe0e0ffffe0e0ffffc0c0ffffc0c0ffffe0e0ffffe0e0ffff0000ffff0000ffffe0e0ffff0000ffffe0e0ffff0000ffffe0e0ffff0000ffffc0c0ffff0000
  | 45 => 0xfffff0f0ffffc0c0ffffc0c0ffffc0c0fffff0f0ffffc000ffffc0c0ffffc000fffff0f0ffff8080ffffc0c0ffff8080fffff0f0ffff0000ffff0000ffff0000fffff0c0fffff0c0ffffc0c0ffffc0c0fffff0c0fffff0c0ffff0000ffff0000fffff0c0ffff0000fffff0c0ffff0000fffff000ffffc000ffffc000ffffc000
  | 46 => 0xffffffff00330033ffffffff33333333ffffffff00000000ffffffff00000000ffffffff00000000cccccccc00000000ffffffff000000005555555500000000ffffffff000000000000000000000000ffffffccffffffccffffccccffffccccffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000
  | 47 => 0xffffffff1f1f1f1fffffffff1f1f1f1fffffffff11111111ffffffff33333333ffffffff11111111ffffffff11111111ffffffff111111111111111111111111ffffffff0f3f0f3fffffffff3f3f3f3fffffffff0f3f0f3fffffffff0f3f0f3fffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff
  | 48 => 0xffffffff555555555555555555555555ffffffff555500005555555555550000ffffffff55005500ffffffff55005500ffffffff550055005555555555005500ffffffff550055005500550055005500ffffffff444444444444444444444444ffffffff33333333ffffffff33333333ffffffff1f1f1f1fffffffff3f3f3f3f
  | 49 => 0xffffffff88888888cccccccc88888888ffffffff888888888888888888888888ffffffff888888880000000000000000ffffffff88008800ffffffff88008800ffffffff880088008800880088008800ffffffff80808080c0c0c0c080808080ffffffff55ff55ff55ff55ff55ff55ffffffffff55555555ffffffff55555555
  | 50 => 0xffffffffc000c000c0c0c0c0c000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaa8888ffffccccaaaa8888ffffffffaaaa8800ffffffffaaaa8800ffffffffaaaa0000ffffffffaaaa0000ffffffffaa88aa88ffffffffaa88aa88ffffffffaa00aa00ffffffffaa00aa00ffffffff88888888ffffffff88888888
  | 51 => 0xffffffffcccc0000cccccccccccc0000ffffffffcc88cc88ffffffffcc88cc88ffffffffcc88cc88cc88cc88cc88cc88ffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00cccccccccc00cc00ffffffffcc00cc00cc00cc00cc00cc00ffffffffcc00cc000000000000000000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0
  | 52 => 0xffffffffee00ee00ffffffffee00ee00ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffe0e00000ffffffffc0c00000ffffffffddddddddddddddddddddddddffffffffccffccffccffccffccffccffffffffffccccccccffffffffccccccccffffffffccccccccccccccccccccccccffffffffcccc0000ffffffffcccc0000
  | 53 => 0xffffffffff008800ffffffffff008800ffffffffff000000ffffffffff000000fffffffff0c0f0c0fffffffff0c0f0c0fffffffff0c00000ffffffffc0c00000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeee0000ffffffffeeee0000ffffffffeeee0000ffffffffcccc0000
  | 54 => 0xffffffffffff8888ffffffffffff8888ffffffffffff8888cccccccccccc8888ffffffffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ffffffffffccffccffccffccffccffccffffffffffcc0000ffffffffcccc0000ffffffffff00ff00ffffffffff00ff00ffffffffff00cc00ffffccccff00cc00
  | 55 => 0xffffffffffffffff8800880088008800ffffffffffffffff5555555555555555ffffffffffffffff5500550055005500ffffffffffffffff1111111111111111ffffffffffffffff0000000000000000ffffffffffffccccffffccccffffccccffffffffffffcc00ffffffffffffcc00ffffffffffffcc00cccccccccccccc00
  | 56 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffeeee0000eeee0000ffffffffffffffffccccccccccccccccffffffffffffffffcccccccccc00cc00ffffffffffffffffcccccccc88888888ffffffffffffffffcc88cc88cc88cc88ffffffffffffffffcc00cc00cc00cc00ffffffffffffffff8888888888888888
  | 57 => 0xffffffffffffffffffffcc00ffffcc00ffffffffffffffffffff8888ffff8888
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x80fe03fc07f80ffffffffffffffc003ffe001fffc003ffe001fffc05f01be037c06fffffffffffffe0019ff000f3fe001e7f000e7fe0007fff0001ffffffffffffffff0000007ffffff0000007ffffff0002eeaddddbbabffffffffffff80000033cfcc2e79f9e73cf985
  | 1 => 0x8f1f7f7c787dfdfffffffffffffc1fc07f9ffe7fc1fc03f9ffcffc78f1e1e3c3c787ffffffffffffe0fe03f07f00fe0fe01f07f01fe3468d05bbbb7757ffffffffffff07301c8398005cf3f3ce79f30b01fc07f80ff01ffffffffffffff8007ffc003fff8007ffc003fff
  | 2 => 0xbf7efcddf9fbf37ffffffffffffcffcffe7fe1e1cffc3fe7fe3c3d9b3ffefffffffbffffffffffffe71e7c7fffff0fffffffffffe1ecd9fff76667ffdfffffffffffff38f3e3fffff8738f0f3fffff0f1e3ffb78f0ffedfffffffffffff83f80ffffc73f83f807fffce7f
  | 3 => 0xd4895102eeeddd5fffffffffffff24301192020033cfcf39e7cc2ea44a8815112a207ffffffffffff921808c901001920208c9020014205040a0814100000000000000c80c006400800c8010064010017efdf9bffffffefffffffffffff9ff9ffcffc3c3fffffffffff87
  | 4 => 0xf7efddcfbbbf773fffffffffffffe7ff9ff3e3e0fe7c7dff3e7c1efcfbe9f7d3efa7fffffffffffff9ff83fcff10ff9fe21fcff21ff5a3564aac8d592bffffffffffffc9cc0764e087ac9c10764e10f5bb36ea2dd4dba8bffffffffffffe79e0e73cc402e7988673cc805
  | 5 => 0x93226544cc8995000000000000018c3e20c7c61418f8e20c78c28499132a000000000000000000000c61f1063e30a00000000000000080090012002400000000000000000e00007180000e300006301efdfbb9ffffffeffffffffffffffcfff3fe7c7c1fffffffffff87
  | 6 => 0x50a1c3c286870f00000000000003203381f01fe03203cc1f01fc02850a1a1434286800000000000019019c0c80f301901e60c80e60142850d000000000000000000000c80ce06407980000000000000012644ca8999132a00000000000003187c418f8c2831f1c418f185
  | 7 => 0x5dbb7754000000000000000000033cf3f39e7e6140000000000002edda1a1777686800000000000019e79f9c80f3019e7e79c80e60176e8995bbba2654000000000000cf3cfc831f185cf3f3c831e30ab366cead9d9b3aa000000000000671e7c738fcc2e71f9c738f985
  | 8 => 0xdfbf7f7efefdfdffffffffffffff3ff3ff9ffe7ff3ffcff9ffcffeeddffff7777ffffffffffffffff9e79f9fffffff9e7e79fffffff76edfdfbbbb7f7fffffffffffffcf3cfce7ff9ffcf3f3ce7ff3ffbb76eeaddddbbabffffffffffffe79e7e73cfcc2e79f9e73cf985
  | 9 => 0x5fbf7f7c000000000000000000033ff3ff9ffe7fc0000000000002fdf00017f7c00000000000000019ff9ff00000019ffe7f00000017c05f00be017c00000000000000cff00067f8000cff00067f8000a54a96d52d2a5b4000000000000646671b233cfd646799b2339fa
  | 10 => 0x224488a9111222a0000000000000c30c0c61819e8c3030c61833d112244548889115000000000000061860630c0cf461818630c19e881020204040808000000000000030030018006003000c01800c01bf7efefdfdfbfbfffffffffffffe7fe7ff3ffcffe7ff9ff3ff9ff
  | 11 => 0x76cdc183b3370600000000000003e73c1df003803e7071df007003b664455d9991150000000000001f39e0e30c0cf5f3838e30c19e9cb1726ae4c5c9a8000000000000f8cf037c60e7af8c1c37c61cf4e1838307060e0c00000000000007c07803e007007c00e03e00e00
  | 12 => 0xffdffdbffb7ff6fffffffffffffffffc7fffe39ffffc73fffe73ffb66ffffd99bfffffffffffffffff39e0effffffff3838efffffffdb37f6feccdfdbffffffffffffff9cf077ff8e7ff9c1c77ff9cffed9bb357666ecd5fffffffffffffce783be7073d7ce0e3be70e7a
  | 13 => 0x4c980002666000000000000000031c307000000031c3c3000000015bb577eaeed5df80000000000006de7f736feffe6dfdf736fdfffff7ff6ffedffdbfffffffffffffffff1ffff8e7ffff1cffff9cfef3a7cb2f969f2ca0000000000007f1f8c7f8c702ff18e47f8ce05
  | 14 => 0x4c9933326664ccc00000000000031c30718e1e1f31c3c318e1c3e264c9999333266600000000000018e1838c70f0f98e1e18c70e1f13264ccc00000020000000000000c70c1c638787c00000000000f099326660000000000000000000063860e31c3c3e0000000000000
  | 15 => 0x7ffe0003fff80000000000000003fffffe0000003fffffe0000003f80fe01fc03f800000000000001ffe000fff0001ffe000fff0001c3870f0e1e1c3c0000000000000f80fe07c07f80f80ff07c07f00e1c3878000000000000000000007c07f03e03fc00000000000000
  | 16 => 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff800000000000000000007ffffffffffff8000000000000
  | 17 => 0x2040828101020a000000000000003000c01801e803000c01803d0489120a242448280000000000000c6031063000a0c601106300140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x20004000800000000000000000000001c0000038000018000000010000000000000000000000000000000e00000000000000035225440a8895103ffffffffffffc90c046480800c9010464810011e3c7878f0f1e1fffffffffffff83f80fc1fc03f83f807c1fc07f
  | 19 => 0xc1832306060c0c00000000000001c00700e1c1f01c00300e003e04081108000000000000000000000c0030060e00800000000000002040000111000000000000000000600180000000060e08000000010200000000000000000000000003000c00000000000000000000
  | 20 => 0x20024000000000000000000000000380001c60000000000000000100000000000000000000000000001c0000000000000000000000080000012000000000000000000000e00000000000e30000000000400000000000000000000000000007000000000000000000000
  | 21 => 0x100120024004800000000000000001c0000e300001c60000c6000080090000000000000000000000000e00007180000000000000000400480000000000000000000000007000038c00000000000000
  | 22 => 0x90024004800900000000000000018c0000c6000018c0000c600000100120024004800000000000000001c0000e300001c60000c6000080090000000000000000000000000e00007180000000000000000400480000000000000000000000007000038c00000000000000
  | 23 => 0x93224144848905000000000000018c3e20c6001418c0220c600284901320240048000000000000000c61c0063e3000c6000063000024009001200240000000000000006300003180000630000318000120048009001200000000000000031800018c000031800018c000
  | 24 => 0x93202404cc8090000000000000018c3e2001c60018f8e20018c004990000266400000000000000000c61f100000000c7c71000000024c8000000000000000000000000630f88000000000000000000012640000000000000000000000003187c40000000000000000000
  | 25 => 0x93226540000000000000000000018c3e20c7c6140000000000000499132a000000000000000000000c61f1063e30a000000000000024c8900120024000000000000000630f88318000063000031800012640480090012000000000000003187c40038c00007180003180
  | 26 => 0xf003c007800f0000000000000001fc0000fe00001fc0000fe0000499132a26644ca80000000000000c61f1063e30a0c7c71063c61424c8995120024000000000000000630f8831f185063000031800012644ca8900120000000000000003187c418f8c2831800018c000
  | 27 => 0x8f3e3e7c7878f0fffffffffffffc1fc3fe0ffc7fc1fc03e0fe03f879f1f3e000000000000000000000fe1ff07fe3fe00000000000003cf8f001e1e3c0000000000000007f0ff83f800007f00f83f80001e7c0000f9f000000000000000003f87fc00000003ff1fc000000
  | 28 => 0x59b36756cecd9d5000000000000338f3e39c7e61738fce39c7cc2eeddbbab7776eeafffffffffffff9e79f9cf3f30b9e7e79cf3e61542850d0a1a14340000000000000c80ce06407980c80f3064073011e7c7cf8f9f1f3fffffffffffff83f87fc1ff8ff83ff1fc1ff1ff
  | 29 => 0x6fdfbfbf7f7efeffffffffffffff9ff9ffcfff3ff9ffe7fcffe7ff76eddd5bbbb7757ffffffffffffcf3cfce79f985cf3f3ce79f30abb76eea80000000000000000000679e7e73cfcc28000000000000
  | 30 => 0x2040000101000000000000000000c00c000000000c00300000000000000100000004000000000000000000000000f000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 31 => 0x2200880110022000000000000000c300006180000c30000618000110044008801100000000000000061800030c000061800030c000081020204040808000000000000030030018006003000c01800c004081010202040400000000000001801800c003001800600c00600
  | 32 => 0x224488a9111222a0000000000000c30c0c61819e8c3030c61833d112244008889100000000000000061860630c000061818630c000089120204444808000000000000030c303180060030c0c31800c0044880002222000000000000000018618180000001860618000000
  | 33 => 0x72c5c9ab931726a0000000000003e33c0df1839ebe3070df1873d7b66ecd5d99bb357fffffffffffff39e0ef9c1cf5f3838ef9c39e9c307060e0c1c180000000000000f80f007c00e00f801c07c01c015ebd797af2f5e5fffffffffffff9bf98fcdfc33f9bf867cdfc67f
  | 34 => 0x20004000800000000000000000000001c0000038000018000000010000000000000000000000000000000e0000000000000003ff7ff6ffedffdbfffffffffffffffff1ffff8e7ffff1cffff9cffed9bb357666ecd5fffffffffffffce783be7073d7ce0e3be70e7a
  | 35 => 0x22000000080000000000000000000001c1e000000000003c0000011000000000000000000000000000000e0f000000000000000000000010000000000000000000000000000000000e00000000010204420000000000000000000003000c01838020000000000000
  | 36 => 0x810000044400000000000000000180060000000018382000000004080000000000000000000000000c00300000000000000000000020008000000000000000000000006000003000000000000000000000004400800110000000000000000000000383c0007000003078
  | 37 => 0x8102230000000800000000000001800600c1c1f000000000003c04081118000000000000000000000c0030060e0f800000000000002040800000000000000000000000600180300000000000000000010200440888011000000000000003000c000383c0307040003078
  | 38 => 0x8102230000000800000000000001800600c1c1f000000000003c060c1918323064600000000000000e0038070e0f80e1c18070c1f03060c8c1818303000000000000007001c038707c07000c03800f810204460888111800000000000003000c018383e030704018307c
  | 39 => 0x93226544cc8995000000000000018c3e20c7c61418f8e20c78c280100120024004800000000000000001c0000e300001c60000c6000080090012002400000000000000000e00007180000e30000630010204460888111800000000000003000c018383e030704018307c
  | 40 => 0x91026304800908000000000000018c0600c7c1f018c0000c603c0499132a26644ca80000000000000c61f1063e30a0c7c71063c61424009001200240000000000000006300003180000630000318000004004c0090013000000000000000007000038fc00071800031f8
  | 41 => 0x206082c000000000000000000000c00f80601de00000000000000152a555c888911500000000000006d863636cecfc61818630c19e824c899d133226740000000000000630f8831f1fd063e38831e3fa12644ca8999132a00000000000003187c418f8c2831f1c418f185
  | 42 => 0x206082c101020200000000000000c00f80601de00c0030060030010304160808101000000000000006007c0300ef00600180300180081820b0416082c00000000000003003e01807780300ef01806f0040c1058202040400000000000001801f00c03bc01800600c00600
  | 43 => 0x2972a6d501020200000000000000d8cfe26c7de14c0030060030014b9536a808101000000000000006c67f1363ef0a6001803001800a5ca9b5000000000000000000003633f89b1f785000000000000040c105820b041600000000000001801f00c03bc01807780c03780
  | 44 => 0x2264000115900000000000000000c30f8c0000000c33bcc000000112044408881110000000000000061860030c0c0061818030c180088022004400880000000000000030c000186000030c000186000052e54daa9b9536a0000000000001b19fc4d8fbc29b1f7c4d8f785
  | 45 => 0x22648ae915922ba0000000000000c30f8c619dfe8c33bcc619bfd11324574888911500000000000006187c630ceff461818630c19e889922ba444488a800000000000030c3e318677fa30c0c31860cf444c915d000000000000000000001861f18c33bfd0000000000000
  | 46 => 0x2b44aca95912b2a0000000000000dbcc0c6de19e8dbc30c6de33d15805600ac0158000000000000006de00036f00006de00036f0000ac02b005600ac0000000000000036f0001b7800036f0001b780005601580220044000000000000001b78000dbc0001860000c30000
  | 47 => 0x2b76a6d55dda9b50000000000000dbcfee6c7de14dbfbee6c7bc295bb4160aeed05800000000000006de7f7300ef006dfdf7300de00add80005776000000000000000036f3fb800000036fefb800000056ec0002bbb00000000000000001b79fdc0000001b7f7dc000000
  | 48 => 0x2b76aefc00000000000000000000dbcfee6dfdffc00000000000015bb5600aeed58000000000000006de7f736f00006dfdf736f0000addab004444880000000000000036f3fb9b7800030c0c3186000056ed15d2bbb45740000000000001b79fdcc33bfd1b7f7dcc337fa
  | 49 => 0xaf7ebefd797af2fffffffffffffcdfcffe6ffdffcdfc33e6fe33f95bb577eaeed5df80000000000006de7f736feffe6dfdf736fdffcaddabbf5600ac0000000000000036f3fb9b7f7ff36f0001b7800056ed5dfa22244540000000000001b79fdcdbfbff9860618c3067a
  | 50 => 0x4081030000000000000000000003003001801e00000000000000020400001030000000000000000018018000000001801e000000001020000000000000000000000000c00c00000000000000000000015efd7dfafbf5f7fffffffffffff9bf9ffcdffbff9bff7fcdff7ff
  | 51 => 0x4489132226244c80000000000003043011821e1e3043c11821c3c2244899111122240000000000001821808c10f0f1820208c1021e102040c800000020000000000000c00c00600787800000000000f0810206040c081800000000000006006003003c006007803003800
  | 52 => 0x4080022206000880000000000003003000001c1e3003c0000183c20400001030000000000000000018018000000001801e000000001000400000000000000000000000c00000600000000000000000008102060000000000000000000006006003003c000000000000000
  | 53 => 0x4081032206040c80000000000003003001801e1e3003c01801c3c2040819000000040000000000001801800c00f0f000000000001e102040c800000000000000000000c00c006007878000000000000081020000000000000000000000060060030000000000000000000
  | 54 => 0x4891233246448cc00000000000031830618c1e1f3183c218c1c3e24489199030206400000000000018c1830c60f0f9801e00c00e1e122448cc11102230000000000000c60c18630787c060e0803060f88912264444488900000000000006086023043c3c6080823040878
  | 55 => 0x4c9830306060c0c00000000000031c30700e001f01c00300e003e264c0001333000000000000000018e183800000018e1e180000001326000000000000000000000000c70c1c0000000000000000000098000000000000000000000000063800000000000000000000000
  | 56 => 0x4c9931326264c4c00000000000031c30718e021f31c04318e043e264c8891333222400000000000018e1838c1010f18e1e18c1021e1326444888891120000000000000c70c1c6080878c1010460810f099300040000001000000000000063860e000003c0000000000078
  | 57 => 0x4c982212666088400000000000031c30700c1c0131c3c300c1802264c0001333000000000000000018e183800000018e1e180000001326000000000000000000000000c70c1c0000000000000000000099300000000000000000000000063860e00000000000000000000
  | 58 => 0x4c980000000000000000000000031c30700000000000000000000264c0001333000000000000000018e183800000018e1e180000001326000000000000000000000000c70c1c0000000000000000000099300000000000000000000000063860e00000000000000000000
  | 59 => 0x4c991122222444800000000000031c307182021e304041182043c264c1818303060600000000000018e183807000f80e001807001f1326000899980020000000000000c70c1c0000078c70f0c00000f099300040000001000000000000063860e000003c0000000000078
  | 60 => 0x4c99032206040c800000000000031c3071801e1e3003c01801c3c264c8181333206000000000000018e1838c00f0018e1e18c00e001326088c99982230000000000000c70c1c030707cc70f0c03060f899304460888111800000000000063860e018383e030704018307c
  | 61 => 0x4c9930226004c0800000000000031c30718e001e31c00018e003c264c9801333260000000000000018e1838c7000018e1e18c7000013264c0000000000000000000000c70c1c6380000000000000000099326004ccc980000000000000063860e31c000063878631c0000
  | 62 => 0x4c9933326664ccc00000000000031c30718e1e1f31c3c318e1c3e264c9998000000400000000000018e1838c70f0f800000000001e13264ccc88891120000000000000c70c1c638787cc1010460810f099326660000000000000000000063860e31c3c3e0000000000000
  | 63 => 0x4c9933326664ccc00000000000031c30718e1e1f31c3c318e1c3e264c0001333000000000000000018e183800000018e1e1800000013264ccc99993330000000000000c70c1c638787cc70f0c63870f9b932e665cccb999ffffffffffffe7860e33c3c3e67878633c387c
  | 64 => 0x490124004800900000000000000318c0018c6000018c0000c6000205081a0024004800000000000018019c0c00f300001c60000c601028009081a00240000000000000c00ce00007180c00f30000630081400480090012000000000000060067000038c00007180003180
  | 65 => 0x4d002400480090000000000000031cc0000c6000018c0000c600024d993bb27664ee80000000000018c79f1c63f3fb8c7e71c63e7f526cc9dd13322674000000000000c63cf8e31f9fd063e38831e3fa93024e409001210000000000000631e00318fc3c031800018c078
  | 66 => 0x4dbb27566eec9d500000000000031cf3f38c7e6171cfcf38c7cc2a6dd133b37744ce80000000000018e79f9063e3fb8e7e79063c7f536e899d13322674000000000000c73cfc831f1fd063e38831e3fa9b3048409001210000000000000639e0e018c03c031800018c078
  | 67 => 0x7001c00380070000000000000003e00001f000003e00001f00000366c4041b3b10100000000000001ee1e383000c01ee1f983001801b362020d9d88080000000000000f70f1c1800600f70fcc1800c00c58b17522224454000000000000786781bc33f3d1860618c3067a
  | 68 => 0x7001c20380070000000000000003e00001f01c003e00001f000003820e041c0838100000000000001f00600f800c01f00180f801801c087090e001c000000000000000f800e07c07180f800007c00000e0038007000e0000000000000007c00003e000007c00003e00000
  | 69 => 0x70e1c18383070600000000000003e03f81f003803e00701f007003840e181c0038000000000000001f01800f80f001f00000f800001c207000e001c000000000000000f80c007c00000f800007c00000e0c38587020e0400000000000007c01f03e03bc07c00603e00600
  | 70 => 0x70e0808387820200000000000003e03f806001803e03fc06003003870404080810100000000000001f01fc03000c006001803001801c380090e1e00240000000000000f80fe00007180f80ff00006300e1c0000000000000000000000007c07f000000000000000000000
  | 71 => 0x70e1c08381070200000000000003e03f81f001803e00301f003003870e001c0038000000000000001f01fc0f800001f00000f800001c3820b0e1e082c0000000000000f80fe01807780f80ff01806f00e1c105820b041600000000000007c07f00c03bc01807780c03780
  | 72 => 0x70e1c3c387870f00000000000003e03f81f01fe03e03fc1f01fc03870e1e1c0838100000000000001f01fc0f80ff01f00180f801801c3870f040408080000000000000f80fe07c07f803000c01800c00e1c3878000000000000000000007c07f03e03fc00000000000000
  | 73 => 0x72e5cbe9111222a0000000000003e33f8df19ffe8c3030c61833d7efdfbebf7f7efaffffffffffffffe7ff9ff3ff0bfe7ff9ff3fe17d3a74f0e9e9d3c3fffffffffffff90fe47c87f80f90ff47c87f01e9d3a785444a881fffffffffffffc87f23e43fc06480823240800
  | 74 => 0x70e1c3c000000000000000000003e03f81f01fe000000000000007b76edf5dbdbb7d7fffffffffffff39fcef9cfff5f39feef9cffebdbb76faeccdd9abfffffffffffff9cfe77ce7ffaf9c1c77ce1cf4eddbb007666ec000000000000007ce7f3be700007ce0e3be70000
  | 75 => 0x79f28083cfca0200000000000003f8ffe26001803f8ffe26003003cf9404080810100000000000001fc7ff13000c006001803001801c3870f0e1e1c3c0000000000000f80fe07c07f80f80ff07c07f00e1c3878000000000000000000007c07f03e03fc00000000000000
  | 76 => 0x7201c80390072000000000000003e30001f180003e30001f180003900e40088011000000000000001f18000f8c000061800030c0001e7cf9f5f3f3e7d4000000000000fe3ff8ff1ff85fe3ff8ff1ff0af3e54daf9f9536a0000000000007f1ffc4d8fbc2ff1ffc4d8f785
  | 77 => 0x72e48aeb97922ba0000000000003e33f8c619dfebe33fcc619bfd39720121cbc80480000000000001f19fc6000e301f19fe6000c601cb872f0e5e1cbc0000000000000f8cfe07c67f80f8cff07c67f00e48b9157222e4540000000000007c6181be3033d7c6061be3067a
  | 78 => 0x72e5c8ab911722a0000000000003e33f8df1819ebe3030df1833d3972e441cbcb9100000000000001f19fc6f8c0c01f19fe6f8c1801cb9720044448800000000000000f8cfe37c6000030c0c31860000e5cb87872f2e1e00000000000007c67f1be03fc07c67f9be03f80
  | 79 => 0x72e5cbeb91072200000000000003e33f8df19ffebe30301f183003972e5f5c8039000000000000001f19fc6f8cfff5f18000f8c0001cb972fa444488a8000000000000f8cfe37c67ffa30c0c31860cf4e5cb97872f2e5e00000000000007c67f1be33fc07c67f9be33f80
  | 80 => 0x78f1e3f387870f80000000000003f83fe1fc1fff3e03fc1f01ffc3c00f001c0038000000000000001fc0000fe00001f00000f800003dbb76faeccdd9abfffffffffffff9cfe77ce7ffaf9c1c77ce1cf4e5cb97d72f2e5f40000000000007c67f1be33ffd7c67f9be33ffa
  | 81 => 0x7bf7effd5ddabbf0000000000003fbffeffdffffcdbfbee6dfbffbd80f601c8039000000000000001fde000fef0001f18000f8c0001ec07b005600ac00000000000000fef0007f7800036f0001b78000f1e3c7e78f8f1f80000000000007f07fc3f83ffe7f07fc3f83ffc
  | 82 => 0x7cf9c3e387870f80000000000003fc3ff1f01ffe3e03fc1f01ffc3e00e001c0038000000000000001fe0000f800001f00000f800001efdfbfff7f7effc000000000000fefffbff7fffffefffbff7fffef7efdfff2f2e5f40000000000007f7ffdffbfffffc67f9be33ffa
  | 83 => 0x7f01c80390072000000000000003ffc001f180003e30001f180003f805600ac015800000000000001ffe00036f00006de00036f0001fc0220044008800000000000000fff000186000030c0001860000f9f387c7cfce1f00000000000007f87fe3e03ffc7f87fe3e03ff8
  | 84 => 0x7f01fc03f807f000000000000003ffc001ffe0003ffc001ffe0003fe0fec1fd83fb00000000000001fffe00fff1c01ffe380fff3803fe27f40fe89fd03fffffffffffffffc047ff8800fff1047ff9000fe03f807f00fe000000000000007ff8003ffc0007ff8003ffc000
  | 85 => 0x7f21fe43f807f000000000000003ffc381fffc603ffc001ffe0003f90ff21fc03f800000000000001ffe1c0fffe301ffe000fff0001fc47f00fe01fc00000000000000fff0187ff8000fff0007ff8000fe03f807f00fe000000000000007ff8003ffc0007ff8003ffc000
  | 86 => 0x7f41fc83f907f200000000000003ffcc01ffe1803ffc301ffe3003f80fe01fc03f800000000000001ffe000fff0001ffe000fff0001fccff95ff33fe54000000000000fff0f8ffff185fffe38fffe30afe67fcaff00fe000000000000007ff87c7fff8c2fff8003ffc000
  | 87 => 0x7f45fcabf917f2a0000000000003ffcc0dffe19ebffc30dffe33d3fa2fe41fc8bf900000000000001ffe606fff0c01ffe186fff1801fd17f00fe45fc00000000000000fff3037ff8000fff0c37ff8000fe83f907f20fe400000000000007ff9803ffc3007ff8603ffc600
  | 88 => 0x7f11fe33f807f080000000000003ffc061fffc1f3ffc001ffe03c3f88ff19fc03f800000000000001ffe030fffe0f9ffe000fff0001fc47f00ff11fc00000000000000fff0187ff8000fffe087ff8000fe23f807f00fe000000000000007ff80c3ffc0007ff8003ffc000
  | 89 => 0x7f77fefff917f2a0000000000003ffcfeffffdfffffc30dffe33d3fbbff7ffc03f800000000000001ffe7f7fffefffffe000fff0001fddff00ff77fc00000000000000fff3fbfff8000fffefbfff8000fec3fd87f00fe000000000000007ff9f03fffbc07ff8003ffc000
  | 90 => 0x7f81ff23f807f080000000000003fff001fffe1e3ffc001ffe03c3fc0ff91fc03f800000000000001fff800ffff0f1ffe000fff0001fe07f00ff81fc00000000000000fffc007ff8000ffff007ff8000ff03f807f00fe000000000000007ffe003ffc0007ff8003ffc000
  | 91 => 0x7f99fc23f807f080000000000003fff071ffe01e3ffc001ffe03c3fccfe01fc03f800000000000001fff838fff0001ffe000fff0001fe67f00fe01fc00000000000000fffc1c7ff8000fff0007ff8000ff33f807f00fe000000000000007ffe0e3ffc0007ff8003ffc000
  | 92 => 0x7ffe000000000000000000000003fffffe00000000000000000003ff2fff5fc8bf950000000000001ffffc6ffffff5ffe186fff19e9ff87ff0ffe1ffc0000000000000ffffe07ffff80fffff07ffff00ffc3ff87f00fe000000000000007ffff03ffffc07ff8003ffc000
  | 93 => 0xfffe3417fffddd5ffffffffffffffffffe0e60017ffffff9e7cc2bfff0001fffc0000000000000001ffffff0000001ffffff0000001fff800044440000000000000000ffffff800000030c0c30000000fffc000766600000000000000007fffffc0000007ce0e38000000
  | 94 => 0xfffefcdfffffff7ffffffffffffffffffe7fe1e1fffffffffffc3ffff7e6ffffdf9bfffffffffffffffffff3ff0f0fffffff3ff1e1ffff8f0ffffe3c3fffffffffffffffffff83f807fffffff83f80fffffc7878f0f1e1fffffffffffffffffffc1fc03f83f807c1fc07f
  | 95 => 0xffffddcfffff773ffffffffffffffffffff3e3e0ffffffff3e7c1ffffa881fffeeeafffffffffffffffffffc901001ffffffcf3e617fffd440ffff5103ffffffffffffffffffe480800ffffffe481001fffea205444a881fffffffffffffffffff2404006480823240800
  | 96 => 0x7fffc18383070600000000000003fffffff003803e00701f007003fff445488891150000000000001ffffff30c0cf461818630c19ebfffddd5ffff7757ffffffffffffffffffe79f985ffffffe79f30bffffbb9ffffffeffffffffffffffffffffe7c7c1fffffffffff87
  | 97 => 0xffffd9abb33766affffffffffffffffffff3839ebe7071df3873d3fffec01d99bb000000000000001fffffff9c0001f3838ef9c0001ffff060ffffc180000000000000fffffffc00e00fffffffc01c00ffff8307666e0c00000000000007ffffffe007007ce0e3be00e00
  | 98 => 0x7ffe000000000000000000000003fffffe00000000000000000003fff000000000000000000000001ffffff00000000000000000003fffff6ffedffdbffffffffffffffffffffff8e7ffff1cffff9cffffffb357fffecd5fffffffffffffffffffe7073d7ffffffe70e7a
  | 99 => 0x7ffe000111100000000000000003fffffe0000000c3030c0000003fff000000000000000000000001ffffff00000000000000000001fff800000000000000000000000ffffff80000000000000000000fffc0007fff00000000000000007fffffc0000007fffffc000000
  | 100 => 0x7ffe2403fff89000000000000003fffffe0c60003fffffe0c60003fff0121fffc0480000000000001ffffff000e301ffffff000c601fff8090fffe0240000000000000ffffff8007180ffffff8006300fffc0007fff00000000000000007fffffc0000007fffffc000000
  | 101 => 0x7ffe000000000000000000000003fffffe00000000000000000003fff132bfffc4ca8000000000001ffffff063e30bffffff063c615fff8900fe442400000000000000ffffff8318000fff0c30318000fffc4807fff12000000000000007fffffc18c0007fffffc18c000
  | 102 => 0x7ffe808111120200000000000003fffffe6001800c3030c6003003fff404080810100000000000001ffffff3000c006001803001801fffa02000000000000000000000ffffff98006000000000000000fffc004000000100000000000007fffffc00003c0000000000078
  | 103 => 0x7ffe880111122000000000000003fffffe6180000c3030c6180003fff4041fffd0100000000000001ffffff3000c01ffffff3001801fffa02040408080000000000000ffffff98006003000c01800c00fffd0107fff40400000000000007fffffcc003007fffffcc00600
  | 104 => 0xfffebcbd797af2fffffffffffffffffffe6fe19fcdfc33e6fe33fbfff4455fffd1150000000000001ffffff30c0cf5ffffff30c19e9fffa22a444488a8000000000000ffffff986067a30c0c31860cf4fffd1007fff44000000000000007fffffcc300007fffffcc30000
  | 105 => 0x7ffe82c3fffa0b00000000000003fffffe601de03fffffe601bc03fff1119fffc4460000000000001ffffff060e0f9ffffff060c1f1fff8800fffe0000000000000000ffffff8300000ffffff8000001ffffb357666ecd5fffffffffffffffffffe7073d7ce0e3be70e7a
  | 106 => 0x7ffeaefffffabbf0000000000003fffffe6dfdffffffffe6dfbffbfff577eaeed5df8000000000001ffffff36feffe6dfdf736fdffdfffab00fffeac00000000000000ffffff9b78000ffffff9b78000fffd5807fff44000000000000007fffffcdbc0007fffffcc30000
  | 107 => 0x7fffc003ffff0000000000000003fffffff000003fffffff000003fffe001ffff8000000000000001fffffff800001fffffff800001fffc0c8ffff0320000000000000ffffffe007878ffffffe0070f0fffe0007fff00000000000000007ffffff0000007fffffc000000
  | 108 => 0x7fffcbeb97972fa0000000000003fffffff19ffebe33fcdf19ffd3fffe401fffd1000000000000001fffffff8c0001ffffff30c0001ffff0f0ffffc3c0000000000000fffffffc07f80fffffffc07f00ffff8107f22e0400000000000007ffffffe003007ff861be00600
  | 109 => 0x7ffffc03fffff000000000000003ffffffffe0003ffffffffe0003ffffe0088891000000000000001fffffffff000061818630c0001fffff00fffffc00000000000000fffffffff8000fffffffff8000fffff807f00fe000000000000007ffffffffc0007ff8003ffc000
  | 110 => 0x7ffffffc00000000000000000003ffffffffffffc0000000000003ffffe55fc8bf950000000000001fffffffff0cf5ffe186fff19e9fffff20fffffc80000000000000fffffffff8600fffffffff8c00fffff90222244400000000000007ffffffffc3001860618c30600
  | 111 => 0x7ffffffc00000000000000000003ffffffffffffc0000000000007fffffffd99bb357ffffffffffffffffffffffffff3838ef9c39e9fffffffe0c1c180000000000000ffffffffffffff801c07c01c01fffffffd444a881fffffffffffffffffffffffffe480823240800
  | 112 => 0x7ffffffd11100000000000000003ffffffffffffcc3030c0000003ffffffe80810100000000000001ffffffffffffe6001803001801fffffff40408080000000000000fffffffffffff3000c01800c00fffffff800000000000000000007ffffffffffff8000000000000
  | 113 => 0x7ffffffff807f000000000000003fffffffffffffffc001ffe0003ffffffeac015800000000000001ffffffffffffe6de00036f0001fffffff444488a8000000000000fffffffffffff30c0c31860cf4fffffffa22240400000000000007ffffffffffff9860618c00600
  | 114 => 0x1ffffffffe41fc80000000000000ffffffffffffffff0c07ff8c00fffffffff00fe000000000000007fffffffffffffff8003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1900400480200039580013140002618000628000000000000000005c00c00e0060008bf000809e00101f000013c000000000000000001ffe000fff0000007ffbfbf0000007ffff7e0000000000000000005005002800000001309080261210130a100
  | 1 => 0xe3af1871d78c0f403e9fe85bc0f403e9ff0b7800000000000000071c38c38e1c607a01f03d00de07a01f03d01bc000000000000000000000a0050000000000000004c2420261420000000000000000003f01f01f80f8007bfc002f6f8005efc001edf
  | 2 => 0x3249929924c9461c68630e0e0c61c1c630e1c18000000000000001925c95c92e4a30e3435c74706b8e8e35c78e0c000000000000000c92e4a6497251871a1ae3a383187071ae3c7060000000000000001c78eb0e3c7581e807e8f463f81e807e8f4c7f
  | 3 => 0x2801400000000000000130908098508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000649325724b928c38d0c61c1c1ae3a38d71e383
  | 4 => 0x3249929924c9461c68630e0e0c61c1c630e1c1800000000000000071c38c38e1c607a01f03d00de07a01f03d01bc00000000000000010408008204001800600c006001800600c00c000000000000000000000000000000000000000000000000000000
  | 5 => 0x5082802801401309340985840130b08098508000000000000000028414000000009849a04c2c2000010000000000000000000000001420a00a005004c24d026161004c2c202614200000000000000000649325724b928c38d0c61c1c1ae3a38d71e383
  | 6 => 0x5086842803421309341d85b44130b081d856880000000000000002841401400a009849a04c2c2009858404c28400000000000000001420a000000004c24d026161000008000000000000000000000000b555a35a2ad1a73a6cd39f087a73e14d39e10f
  | 7 => 0x508280000000130934098584000020000000000000000000000002841401400a009849a04c2c2009858404c28400000000000000001420a00a005004c24d026161004c2c202614200000000000000000a10500500280261268130b080261610130a100
  | 8 => 0x5492a02a095013693589b5858136b0989b50b00000000000000002843521401a909849a0edada60985840edab4c0000000000000001420bc6a005e34c24d027fe12f4c2c2027fc25e000000000000000a10500500280261268130b080261610130a100
  | 9 => 0x5ebaf180000013fd37e9ff85bc0020000000000000000000000002f5c00178e0009fe9bf00080809ff85f0000100000000000000001780bc0bc05e04ff08027fa1204ff42027fc240000000000000000bd75e35e3af1a7fa6fd3ff0b7a7fe17d3fe16f
  | 10 => 0x8f3c75c75e3ae8f683f47a31fe8f463f47a63f800000000000000428a12212509143140ca1818e143030ca1831c0000000000000002041011010808a00a005000c10a001805001820000000000000000bd75e35e3af1a7fa6fd3ff0b7a7fe17d3fe16f
  | 11 => 0x851404424a0228628194003142860619400628000000000000000428a12212509143140ca1818e143030ca1831c0000000000000002145091092848a18a0650c0c70a1818650c18e000000000000000102080880840450050028006085000c02800c10
  | 12 => 0x851424424a12286281943031c2860619430638000000000000000428b522125a9143140ceda5ae143030cedab5c00000000000000021451d70928eba18a0651e8c7fa1818651e98fe0000000000000010a284884942450c503286063850c0c32860c70
  | 13 => 0xc59000624800396395800101039636180000200000000000000006acb523525a91db5dacedadae1db5b4cedab5c00000000000000023cf1d71d78eba3da0fd1e8c7fa3d18fd1e98fe0000000000000011658ab8aac55d12d04e89460fd128c4e894c1f
  | 14 => 0xcdb665665b32b9e3979cf1b1f39e3639cf163e00000000000000062cb123125891cb1cace58d8e1cb1b0ce58b1c0000000000000003165891092848e58e5672c6c70a1898650c18e00000000000000018b2c4800000072c72b39636380004000000000
  | 15 => 0xd590006a48003b6bb580010103b6b6980000200000000000000006a03503501a81db4100eda4241db4840eda8480000000000000003461a11a10d08ec2ed07616d10ec2da07615a20000000000000001a30d080000007617683b0b6880004000000000
  | 16 => 0xfffffffffffffff20410a10a08504004802004a004009402009400000000000000006fdf7af7afbd7dffdbfeffdaffdffb5feffb5fc000000000000003565a91a92d48edaed676d6d70edada676d5ae0000000000000001ab2d4800000076d76b3b6b6b80004000000000
  | 17 => 0xfffffffffffffff2e797b97bcbdc4f44be27a4bbc4f497e27a977fffffffffffffff9534adcada56e24a253125251e24a4b31254a3fffffffffffffffca9a56e56d2b7125129892928f125259892a51fffffffffffffffe54d2142b690a092894c40094009292cc401280
  | 18 => 0xfffffffffffffff48a24924912491811608c1c0311838208c18067ffffffffffffffa4512482481248c08b0460e0180414100204033ffffffffffffffca9a56e56d2b7125129892928f125259892a51fffffffffffffffe5cf2f72f797b89e897c4f497789e92fc4f52ef
  | 19 => 0xfffffffffffffff4cb26906183091e11788f1c1b00e20380700367ffffffffffffffa4512482481248c08b0460e0180414100204033ffffffffffffffd228124924092460458010500c460e080102019ffffffffffffffe91409209204923022c0082806010504008100c
  | 20 => 0xfffffffffffffff70c38a00000017097c0b85ce000020000000007ffffffffffffffb861c01c00e00b84be05c2c200b858405c28403ffffffffffffffdc30428e282145c25f008052805c2e700802501ffffffffffffffee1821421410a2e12f804029400805280401280
  | 21 => 0xfffffffffffffff7a6bdbbdb5edd79c6a6bcece3d79d9e6bcf9c7fffffffffffffffb861c51c50e28b84be05c2e700b85ce05c2ce03ffffffffffffffdc30e28e287145c25f02e173805c2e702e16701ffffffffffffffee187147003802e12f8170b9c02e1610170a100
  | 22 => 0xfffffffffffffff7a03d03d01e8179c200bce840179d080bcf0807ffffffffffffffbd75eddedaf6ebcebf35e7e71ebcfcf35e7ce3fffffffffffffffdebaf6e56d2b75e75f9af3f38f125a59892a51fffffffffffffffef5d7b70000002f3afcd79f9c78004000000000
  | 23 => 0xfffffffffffffff7ae851851428d79d7e604b003c09602604a007fffffffffffffffbd75eddedaf6ebcebf35e7e71ebcfcf35e7ce3fffffffffffffffde9af6ef6d7b75e71a9af3b38f5e7679af3e71fffffffffffffffef487b47b43da2f38d0179d9c02f3b38179f380
  | 24 => 0xfffffffffffffff7aeb8a3db5c5179d7e6b85ce0179f9e6b859c07ffffffffffffffbd74addeda56ebcebf3125a51ebcfcf31254a3fffffffffffffffdeba56e56d2b75e75f9892d28f125a59892a51fffffffffffffffef5d21421410a2f3afcc4029400805280401280
  | 25 => 0xfffffffffffffff7aebdb95b4add79d7e6bcfce3c49696624a947fffffffffffffffbd75edc000000bcebf35e7e71e0010000000003ffffffffffffffdebaf6ef6d7b75e75f9af3f38f5e7e79af3e71fffffffffffffffef5d7b77b6bdbaf3afcd79f9c7af3f3cd79f38f
  | 26 => 0xfffffffffffffff7e03f03f01f817fc200bfe84817fd080bff0907ffffffffffffffbd75eddedaf6ebcebf35e7e71ebcfcf35e7ce3fffffffffffffffdebaf6ef6d7b75e75f9af3f38f5e7e79af3e71fffffffffffffffef5d7b77a03d02f3afcd79f9c7af3e10179e100
  | 27 => 0xfffffffffffffff7efbfb871c38d7fd7febffcfbc0f603e07a037fffffffffffffffbf7dfdc000000bfebff5ffe7de0010000000003ffffffffffffffdfbefc01c70e05ff5ffaffe16003d80f81e80c1ffffffffffffffefdf0007f78002ffaffc0020202fff3fc000040
  | 28 => 0xfffffffffffffff7aebdbbdb5edd79d7e6bcfce3d79f9e6bcf9c7fffffffffffffffb861c51c50e28b84be05c2e700b85ce05c2ce03ffffffffffffffdc30e28e287145c25f02e173805c2e702e16701ffffffffffffffefdf7f77f7bfbaffaffd7ff9f7afff3fd7ff3ef
  | 29 => 0xfffffffffffffff81040c40c20628028014007042800e01400e087ffffffffffffffbf7dfddfdefeebfebff5ffe7debffcff5ffcfbfffffffffffffffdebaf6ef6d7b75e75f9af3f38f5e7e79af3e71fffffffffffffffef5d7b70000002f3afcd79f9c78004000000000
  | 30 => 0xfffffffffffffffa1410a50e0852c02c802004a02c00f402009407ffffffffffffffc69a36a36d1b547141ca3838f947071ca3871f3ffffffffffffffe34d0311b6818a38a0e5001c50a3838e50038a1fffffffffffffff1a60928db04951c507008082651c1c7008104c
  | 31 => 0xfffffffffffffffae6d7bd7b6bdecf44a767a4abecf496767a957fffffffffffffffd702b82b815c167a000b3d004167a000b3d0083ffffffffffffffeadb57f57dabfb25b29d929e9fb253d9d92bd3ffffffffffffffff428a1ca1c50e5805902c00f485801e82c01e90
  | 32 => 0xfffffffffffffffaf7d7fd7febfecf6cbf67a7bfecf4f7f67af7ffffffffffffffffd7beb82bff5c167b65fb3d00c167a7bfb3d0183ffffffffffffffebdf4395ffa1cb3db2fd801ed0b3d3dfd803da1fffffffffffffff5ef2b7aff95bd9ed97c494967d9e9efc4952cf
  | 33 => 0xfffffffffffffffaf7d7fd7febfecf6cbf67a7bfecf4f7f67af7ffffffffffffffffd2aa9729754b963164cb183de16307acb187bc3ffffffffffffffe851439438a1cb00b205801e90b003d05803d21fffffffffffffff5efaffaffd7fd9ed97ecf4f7fd9e9efecf5eff
  | 34 => 0xfffffffffffffffc1860c60c3063903941c81f043903e01c81e087ffffffffffffffe0c3062061031c81ca0e40f821401700a007043ffffffffffffffebdf5ff5ffaffb3db2fd9e9effb3d3dfd9ebdfffffffffffffffff5efaffaffd7fd9ed97ecf4f7fd9e9efecf5eff
  | 35 => 0xfffffffffffffffcdb66d46da36b9e3979cf1f1f28e2e39470e3e7ffffffffffffffe6db368000001cf1cbce78f8f80010000000003fffffffffffffff36c0019b6000e78e5e0004040e78f8e0000081fffffffffffffff934c9a81840c73072c3983e0e5005c02801c10
  | 36 => 0xfffffffffffffffcdb00066d80039e397800101039e3e380000207ffffffffffffffe6d800236c001cf1cbc000808147171c0000103fffffffffffffff3019811808c0e7800073c2020a3800051c0041fffffffffffffff9b6cdacdb66d73c72f39e3e3e73c7c739e3c7c
  | 37 => 0xfffffffffffffffcdb66d46da36b9e3979cf1f1f28e2e39470e3e7ffffffffffffffe6db368000001cf1cbce78f8f80010000000003fffffffffffffff36d9811b68c0e78e5e73c6060a38b8e51c00c1fffffffffffffff9b6cdacdb66d73c72f39e3e3e73c7c739e3c7c
  | 38 => 0xfffffffffffffffefff7fd7febffdf7dffefbfbfecf6f7f67af7ffffffffffffffffe6db36b36d9b5cf1cbce78f8f9cf1f1ce78f1f3fffffffffffffff36d9b51b68dae78e5e73c7c7ca38b8e51c38f9fffffffffffffff9b6cdacdb66d73c72f39e3e3e73c7c739e3c7c
  | 39 => 0xffffffffffffffffbefdffdf7efff9ffe7fcffe7ff9ffe7fcffcfffffffffffffffffdf7effefbf7ffcfff3fe7ff3ffcfff3fe7fe7ffffffffffffffffc71e39e38f1cfc2ff07e17f90fc2ff07e17f21fffffffffffffffdffeffefff7ffbefbffdf7f7ffbefeffdf7eff
  | 40 => 0xfffffffffffffffffb7fd7fdbfebfffb79ffff5f3fffeb9fffebe7ffffffffffffffff77fdffdbfefffebf3fffe75ffffcf3fffcebfffffffffffffffff81fc1fc0fe0fff0807ffa120fff4207ffc241ffffffffffffffffbefdefdf7ef7fd7ff3febffe7fd7ff3febffc
  | 41 => 0xffffffffffffffff1c78e0000003f0bfc1f85fe400020000000007fffffffffffffff7ffbfebff5ffefbefff7dfdff67b7bfb3d7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffff9ffefffffffff9ffdf
  | 42 => 0xffffffffffffffffbefdfd5f6afff9ffe7fcffe7ec96f6764af4fffffffffffffffffdf7efe871439fcfff3fe7ff3f6017a0b007a43fffffffffffffffc71e39e38f1cfc2ff07e17f90fc2ff07e17f21fffffffffffffffe38f1ca1c50e7e17f83f0bfc85805e82c01e90
  | 43 => 0xffffffffffffffffbefdfd5f6afff9ffe7fcffe7ec96f6764af4fffffffffffffffffdf7efe871439fcfff3fe7ff3f6017a0b007a43fffffffffffffffefbf7e000000fe7ff9ff3ff9f0008000000001ffffffffffffffff7dfbffbefdfff3ffcff9ffcfff3ffcff9ff9f
  | 44 => 0xffffffffffffffffff8007ffc003fffffe0010103fffffe0000207ffffffffffffffffa3ff3ff1ff9fff740fff7f61ffefe0ffffec3ffffffffffffffff81fc1fc0fe0fff0807ffa120fff4207ffc241ffffffffffffffff7dfbffbefdfff3ffcff9ffcfff3ffcff9ff9f
  | 45 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffafffffffffffffffb3dbdfd9ebdfffffffffffffffffffffff0000007ffffffffffff8004000000000
  | 46 => 0xfffffffffffffffff7ffffffffffffeebfffeffffffdffffffffffffffffffffffffff37fdffdbfefffe353fff675fffecf3fffcebfffffffffffffffff81fc1fc0fe0fff0807ffa120fff4207ffc241ffffffffffffffffc0fe0ae05707ff8403ffd09059e8002cf4020
  | 47 => 0xfffffffffffffffffffdfffffefffffffffcfff7ffffffffcffeffffffffffffffffffffc73fffe39fffffffc2ffa1fffffffc2ff43fffffffffffffffffe56ffff2b7ffffff892d2cfffffff892a59fffffffffffffffffff000fff8007fffffc0020207fffffc000040
  | 48 => 0xfffffffffffffffffffff8000003ffffffffffffc0020000000007fffffffffffffffffff83ffffc1fffffffffc2c1fffffffff8583fffffffffffffffffffc15ffae0fffffffffe160b3dbdfd9e80c1fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 49 => 0xfffffffffffffffffffffd7febffffffffffffffecf6f7f67af7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0fe0ffffffffffffffffc207ffc241fffffffffffffffffffffaffd7ffffffffffffffd9edefecf5eff
  | 50 => 0xfffffffffffffffc1860c40c2063903941c81f042802e01400e087ffffffffffffffe0c2063061031c81ca0a00b821c81f00a007043fffffffffffffff061031030818e40e505005c10a00b805003821fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0xfffffffffffffffc5962c62cb163963959cb1f1c3963e19cb1e387ffffffffffffffe2cb162125091cb1cace58f8e143130ca1831c3fffffffffffffff1658b1092848e58e5672c7c70a1898650c18e1fffffffffffffff830c18c1860c7207283903e087207c03903c10
  | 52 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6d800336c001cf1cbc0008081cf1f1c0000103fffffffffffffff3019811808c0e7800073c2020a3800051c0041fffffffffffffff934c9a09204973072c3983e0e010504008100c
  | 53 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6db36a36d1b5cf1cbce78f8f947171ca3871f3fffffffffffffff36d9b4000000e78e5e73c7c7c0008000000001fffffffffffffff9b6cc08db46073c72f39e303051c5c728e0060
  | 54 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6db36b36d9b5cf1cbce78f8f9cf1f1ce78f1f3fffffffffffffff36d9b59b6cdae78e5e73c7c7ce78f8e73c78f9fffffffffffffff9b6cda8db46d73c72f39e3e3e51c5c728e1c7c
  | 55 => 0xfffffffffffffffcdb061061830b9e397807101b00e20380700367ffffffffffffffe6d800336c001cf1cbc0008081cf1f1c0000103fffffffffffffff36c000000000e78e5e00040400008000000001fffffffffffffff9808c08c046073c00028e001051c00028e0020
  | 56 => 0xfffffffffffffffcdb465465a32b9e397947131f28e263947063e7ffffffffffffffe6da12336d091cf1cbca1898e1cf1f1ca1831c3fffffffffffffff36d091092848e78e5e50c4c70a1898650c18e1fffffffffffffff9b684884942473c72f286263850c4c32860c70
  | 57 => 0xfffffffffffffffcdb24966d924b9e39788c1c1339e3e388c18267ffffffffffffffe6d824b36c125cf1cbc020a099cf1f1c0204133fffffffffffffff36c1251b6092e78e5e010504ca38b8e0102099fffffffffffffff9b609209204973c72f0082826010504008100c
  | 58 => 0xfffffffffffffffcdb46046da3039e397947101828e2e394700307ffffffffffffffe6da06336d031cf1cbca00b8a1cf1f1ca007143fffffffffffffff36d0311b6818e78e5e5005c50a38b8e50038a1fffffffffffffff9b681881840c73c72f2802e285005c02801c10
  | 59 => 0xfffffffffffffffcdb46d46da36b9e397947171f28e2e39470e3e7ffffffffffffffe6da36a36d1b5cf1cbca38b8f947171ca3871f3fffffffffffffff36d1b59b68dae78e5e51c5c7ce78f8e51c38f9fffffffffffffff9b68da8db46d73c72f28e2e3e51c5c728e1c7c
  | 60 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6db06336d831cf1cbce40f8a1cf1f1ce40f143fffffffffffffff36d9b59b6cdae78e5e73c7c7ce78f8e73c78f9fffffffffffffff9b6cdacdb66d73c72f39e3e3e73c7c739e3c7c
  | 61 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6db36336d9b1cf1cbce78f8e1cf1f1ce78f1c3fffffffffffffff36d9b11b68d8e78e5e73c7c70a38b8e51c38e1fffffffffffffff9b6cd2cdb66973c72f39e383673c7c739e306c
  | 62 => 0xfffffffffffffffcdb66d66db36b9e3979cf1f1f39e3e39cf1e3e7ffffffffffffffe6db36a36d1b5cf1cbce78f8f947171ca3871f3fffffffffffffff36d9b5092848e78e5e73c7c7ca1898650c18e1fffffffffffffff9b6cda00000073c72f39e3e3e0004000000000
  | 63 => 0xfffffffffffffffefff7ff7ffbffdf7dffefbfbffdf7f7fefbf7fffffffffffffffff7fcadfbfe56fefbeff125a59fefbfbf1254b3ffffffffffffffffb7ddbddbeedef78f7e7bc7efcf78fde7bc7df9fffffffffffffff9b6cdacdb66d73c72f39e3e3e73c7c739e3c7c
  | 64 => 0xffffffffffffffffe07f07f03f83ffc201ffe8483ffd081fff0907fffffffffffffff8e3c73c71e39f85fe0fc2ff21f85fe0fc2fe43fffffffffffffffc71e39e38f1cfc2ff07e17f90fc2ff07e17f21fffffffffffffffe38f1cf1c78e7e17f83f0bfc87e17f83f0bf90
  | 65 => 0xffffffffffffffffe07f07f03f83ffc201ffe8483ffd081fff0907fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffaffb7fd7fff6f3fffebe7fffd73fffd7c
  | 66 => 0xfffffffffffffffffffdfffffefffffffffcfff7ffffffffcffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffaffb7fd7fff6f3fffebe7fffd73fffd7c
  | 67 => 0xffffffffffffffff007807803c03f08201f848403f09081f850807fffffffffffffff7feaffbff57fefbeffb25bdbfefbfbfb257b7ffffffffffffffffb7d439dbea1cf78f7e5805ed0f78fde5803da1fffffffffffffffdffeffaffd7ffbefbffdf7f7fd9edefecf5eff
  | 68 => 0xffffffffffffffff1878c78c3c63f0bb41f85f443f0be81f85e887fffffffffffffff8a3c73c71e39f85740fc27f21f84fe0fc2fe43fffffffffffffffc31e29e00f00fc25f07e17380fc2c207e14201fffffffffffffffe08f14f1478a7e10d03f099c07e13383f0b380
  | 69 => 0xffffffffffffffff1c4044042023f0bfc140130428026014006087fffffffffffffff8c3c63c61e31f85da0fc2fa21f85f40fc2f443fffffffffffffffc61e31e30f18fc2ed07e17d10fc2fa07e17a21fffffffffffffffe38f1cf1c78e7e17f83f0bfc87e17f83f0bf90
  | 70 => 0xffffffffffffffff1c50e78e2873f0bfc16017a43f0bfc1600f487fffffffffffffff8e2872871439f85fe0b00bd216017a0b007a43fffffffffffffffc70e29e38714fc2ff02e17380fc2ff02e16701fffffffffffffffe3821421410a7e17f804029400805280401280
  | 71 => 0xffffffffffffffff1c78e78e3c73f0bfc1f85fe43f0bfc1f85fc87fffffffffffffff8e3c03c01e01f85fe0fc2c201f85840fc28403fffffffffffffffc71e39e38f1cfc2ff07e17f90fc2ff07e17f21fffffffffffffffe38f1cf1c78e7e17f83f0bfc87e17f83f0bf90
  | 72 => 0xffffffffffffffff1c78e78e3c73f0bfc1f85fe43f0bfc1f85fc87fffffffffffffff8e3c73c71e39f85fe0fc2ff21f85fe0fc2fe43fffffffffffffffc71e39438a1cfc2ff07e17f90b00bd05803d21fffffffffffffffe38f1c0000007e17f83f0bfc80004000000000
  | 73 => 0xffffffffffffffff5d7ae424a123f6bfd9fb5ffc28626194306387fffffffffffffff8e3c73c71e39f85fe0fc2ff21f85fe0fc2fe43fffffffffffffffc71e39e38f1cfc2ff07e17f90fc2ff07e17f21fffffffffffffffe38f1c0000007e17f83f0bfc80004000000000
  | 74 => 0xffffffffffffffffbefdf8000003f9ffe7fcffe7c0020000000007fffffffffffffffaebd73d75eb9fb5fecfdaffe1fb5fecfdaffc3fffffffffffffffd75eb9092848fdaff67ed7ff0a1898650c18e1fffffffffffffffebaf408494207ed7fb3f6b0b050c4c32860060
  | 75 => 0xffffffffffffffffbed5ffdf6afff9ffe764b7a7ff9ffe764af4fffffffffffffffffdf6afeafb57ffcfff3b25bd3f64b7b3b257a7ffffffffffffffffefbf7ff7dfbffe7ff9ff3ff9ffe7ff9ff3ff3fffffffffffffffff7dfbf2b695bff3ffcff9ffcf892d2cc49528f
  | 76 => 0xffffffffffffffffe07f07f03f83ffc201ffe8483ffd081fff0907ffffffffffffffff03f82b815c1ffe100fff424167a000b3d0083fffffffffffffffefbf7ff7dfbffe7ff9ff3ff9ffe7ff9ff3ff3fffffffffffffffff7dfbffbefdfff3ffcff9ffcfff3ffcff9ff9f
  | 77 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdedfffef6fffffff5e7e79fffffff5e7cf3ffffffffffffffffff1ff9ff8ffcfffff07ffffb0fffff07ffff61ffffffffffffffffefffffffffffffdd7fffdffffffbfffffffff
  | 78 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffff9fffffffffffe1fffffffffffc3fffffffffffffffffffc15ffae0fffffffffe160b3dbdfd9e80c1fffffffffffffffffffbfffffdfffffffff9ffefffffffff9ffdf
  | 79 => 0xfffffffffffffffffffffffe3ff3fffffffffffffffffc1ffffd87ffffffffffffffffffffff81fc1ffffffffffffffff840fff8483fffffffffffffffffffff5ffafffffffffffffffb3dbdfd9ebdffffffffffffffffffffffcfffffe7fffffffffff87fffffffffff0
  | 80 => 0xffffffffffffffffdf7ef7efbf7bfebff9ff5fff3febff9ff5ffe7fffffffffffffffe03f03f01f81ff4100ffa4241ff4840ffa8483fffffffffffffffffffff5ffafffffffffffffffb3dbdfd9ebdfffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 81 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03f83f81fc1ffe100fff4241ffe840fff8483ffffffffffffffff81fc1fc0fe0fff0807ffa120fff4207ffc241ffffffffffffffffbefdefdf7ef7fd7ff3febffe7fd7ff3febffc
  | 82 => 0xffffffffffffffffdf7ef7efbf7bfebff9ff5fff3febff9ff5ffe7fffffffffffffffe03f03f01f81ff4100ffa4241ff4840ffa8483ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 83 => 0xffffffffffffffffe07f07f03f83ffc201ffe8483ffd081fff0907ffffffffffffffff03f83f81fc1ffe100fff4241ffe840fff8483ffffffffffffffff815c15c0ae0fff08059e8020b3d00059e8041ffffffffffffffffbefdefdf7ef7fd7ff3febffe7fd7ff3febffc
  | 84 => 0xffffffffffffffffe47fa7fa3fd3ffc681ffece83ffd9c1fff9d07ffffffffffffffff83fa3fa1fd1fff500fff5a61ffeb40fffb4c3ffffffffffffffff81fc1fc0fe0fff0807ffa120fff4207ffc241ffffffffffffffffc0fe0fe07f07ff8403ffd0907ffa103ffe120
  | 85 => 0xffffffffffffffffeeffbff03f83ffd7e7fffcebffff081fff0907ffffffffffffffff63fd3f81fc1ffebe0fffe741fff840fff8483ffffffffffffffffa9fe5fe4ff2fff4d87fff12cfffe287ffe259ffffffffffffffffcdff7ff6ffbfff8d4fffd9d7fffb3cffff3af
  | 86 => 0xfffffffffffffffff47fe7fe3ff3ffee81ffefec3ffdfc1ffffd87ffffffffffffffff83fe3fe1ff1fff500fff7a61ffef40ffff4c3ffffffffffffffffbbfeffedff7fff5f9ffff3affffe79fffe75fffffffffffffffffddff7fe07f07ffafcffff9d7fffe103ffe120
  | 87 => 0xfffffffffffffffff7ffffffffffffeebfffeffffffdffffffffffffffffffffffffffbfff3fffff9fff75ffff7fe1ffeffffffffc3ffffffffffffffffdffeffffff7fffbaffffb3effff7fffffe7dfffffffffffffffffedfffffeffffffdd4fffdfdffffbfcfffffbf
  | 88 => 0xfffffffffffffffffb7fd7fdbfebfffb79ffff5f3fffeb9fffebe7ffffffffffffffffdbfebf81fc1fffdbcffffaf9fff840fff8483ffffffffffffffffedfc1ff6fe0fffede7ffe160ffffae7ffc2c1fffffffffffffffff6fe0ffb7f07fff6f3fff0b07fffd73ffe160
  | 89 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81fc1ffffffffffffffff840fff8483fffffffffffffffffffc1ffffe0fffffffffe160fffffffffc2c1fffffffffffffffff8ffcfe07f07ffff83ffffd87ffe103ffe120
  | 90 => 0xfffffffffffffffffb7fd7fdbfebfffb79ffff5f3fffeb9fffebe7ffffffffffffffffdbfebf81fc1fffdbcffffaf9fff840fff8483ffffffffffffffffedfc1ff6fe0fffede7ffe160ffffae7ffc2c1fffffffffffffffff0ff8ff87fc7fff683fffe987fffd03fffd30
  | 91 => 0xfffffffffffffffffb7fd7fdbfebfffb79ffff5f3fffeb9fffebe7ffffffffffffffffdbfe3fedff1fffdbcffffae1ffff5cffff5c3ffffffffffffffffedfe5ff6ff2fffede7fff16cffffae7ffe2d9fffffffffffffffff6fe0fe07f07fff6f3fff0b07ffe103ffe120
  | 92 => 0xffffffffffffffffff8000000003fffffe00101000020000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1ff9ff8ffcfffff07ffffb0fffff07ffff61fffffffffffffffff8ffcfe07f07ffff83ffffd87ffe103ffe120
  | 93 => 0xffffffffffffffffff8007ffd403fffffe0010103fffffe9850a07fffffffffffffffffc003ffe001ffffff0008081ffffff0000103fffffffffffffffffe0015ff000ffffff8004040b3dbdf8000081ffffffffffffffffff0008490007fffffc00202050c4c30000040
  | 94 => 0xffffffffffffffffff992fffdc97fffffe30f0f0ffffffeb8f1e1ffffffffffffffffffcc97ffe64bffffff1878787ffffff1870f0ffffffffffffffffffe1c7fff0e3ffffff81ec06fffffff81e80dfffffffffffffffffff0e30e3871ffffffc0f603781ec07c0f406f
  | 95 => 0xffffffffffffffffff992fffcc97fffffe30f0f0ffffffe30e1e1ffffffffffffffffffc003ffea01ffffff0008081ffffff4c28503fffffffffffffffffe001fff000ffffff8004040ffffff8000081ffffffffffffffffff0000000007fffffc0020200004000000000
  | 96 => 0xffffffffffffffffffc044042023ffffff40131428026014006087fffffffffffffffffe122125091ffffffa1898e143130ca1831c3fffffffffffffffffea01fff500ffffffa616140ffffffa614281ffffffffffffffffff325fffb92ffffffc61e1e1ffffffd71e3c3
  | 97 => 0xffffffffffffffffffc24424a123ffffff43131c28626194306387fffffffffffffffffe102125081ffffffa1880c143130ca180183ffffffffffffffffff011fff808ffffffd004c50ffffffd0018a1ffffffffffffffffff8088494047fffffe80262850c4c32800c50
  | 98 => 0xffffffffffffffffff90a10a0853fffffe2014b004029402009407fffffffffffffffffc24a36c125ffffff020a09947171c0204133ffffffffffffffffff1d71d78ebffffffd1ecc7fa3d98fd1e98ffffffffffffffffffff848fffc247fffffe8626387fffffe860c70
  | 99 => 0xffffffffffffffffff95bd7fcadffffffe24b4b3ecf6f7e24a967ffffffffffffffffffcadcada56fffffff125a59e24b4b31254a3ffffffffffffffffffe56e000000ffffff892d2cf0008000000001ffffffffffffffffff214fff90a7fffffc4029607fffffc4012c0
  | 100 => 0xffffffffffffffffffbd07ffde83fffffebcf8503fffffebcf0a07fffffffffffffffffdedfffef6fffffff5e7e79fffffff5e7cf3ffffffffffffffffffee29fff714ffffffae173c0ffffffae16781ffffffffffffffffff2b7fff95bffffffc496967ffffffc4952cf
  | 101 => 0xffffffffffffffffffc0c46da063ffffff40171428e2e39400e287fffffffffffffffffdedfffef6fffffff5e7e79fffffff5e7cf3ffffffffffffffffffef6ffff7b7ffffffaf3f3cfffffffaf3e79fffffffffffffffffff7b4fffbda7fffffd79f9e07fffffd79f3c0
  | 102 => 0xffffffffffffffffffd0e57fe873ffffff6017b42cf6f7f600f687fffffffffffffffffe872871439ffffffb00bda16017a0b007a43ffffffffffffffffff438000000ffffffd805ed00008000000001ffffffffffffffffff8da8db46d7fffffe8e2e3e51c5c728e1c7c
  | 103 => 0xffffffffffffffffffd7057feb83ffffff67b0182cf6f7f67a0307fffffffffffffffffeafffff57fffffffb25bdbfffffffb257b7fffffffffffffffffff57f57dabfffffffd92dedfb25bd9d92bd3fffffffffffffffffffa1cfffd0e7fffffec02f687fffffec01ed0
  | 104 => 0xffffffffffffffffffd7fd7febffffffff67b7bfecf6f7f67af7fffffffffffffffffffebfffff5ffffffffb3dbdffffffffb3d7bffffffffffffffffffff5ff5ffaffffffffd9edeffb3dbdfd9ebdffffffffffffffffffffae0fffd707fffffecf60307fffffecf4060
  | 105 => 0xfffffffffffffffffff8e7fffc73fffffff85ff43fffffff85fe87ffffffffffffffffff36bfff9b5ffffffe78f8f9ffffffe78f1f3ffffffffffffffffff981fff8c0fffffff3c6060ffffffd1c00c1ffffffffffffffffffaffaffd7fffffffecf6f7fd9edefecf5eff
  | 106 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1ffffe0fffffffffe160fffffffffc2c1fffffffffffffffffffe0fffd707fffffffff0b07fffffecf4060
  | 107 => 0xfffffffffffffffffff8a7fffc53fffffff85cf03fffffff859e07ffffffffffffffffffc03fffe01fffffffc2c281fffffffc28503ffffffffffffffffff9b5fffcdafffffff3c7c7cfffffff3c78f9ffffffffffffffffffcc0fffc607ffffff9e30307fffffe8e0060
  | 108 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83fff5c1fffffffffc2c1ffffffb3d0183ffffffffffffffffffe39ffff1cfffffffe17fd0fffffffe17fa1fffffffffffffffffff1cffff8e7fffffff0bfe87fffffff0bfd0
  | 109 => 0xffffffffffffffffffffbfffffdffffffffffcfbffffffffff9f7ffffffffffffffffffffdebff5effffffffffe7df67b7bfb3d4bbffffffffffffffffffffc1ffffe0fffffffffe160fffffffffc2c1fffffffffffffffffffe0fe07f07fffffffff0b07ffe103ffe120
  | 110 => 0xfffffffffffffffffffff8000003ffffffffffffc0020000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffcffffffffffff0fffffffffffe1ffffffffffffffffffffcaffd7e7fffffffffff859edefecf5ef0
  | 111 => 0xfffffffffffffffffffff90a0853ffffffffffffc4029402009407ffffffffffffffffffffe125091fffffffffffff43130ca1831c3fffffffffffffffffffff010808fffffffffffffa009805001821fffffffffffffffffffff0000007ffffffffffff8004000000000
  | 112 => 0xfffffffffffffffffffffd7fcadfffffffffffffecf6f7e24a967fffffffffffffffffffffeafb57ffffffffffffff64b7b3b257a7ffffffffffffffffffffff438a1cfffffffffffffb00bd05803d21fffffffffffffffffffff2b695bfffffffffffff892d2cc49528f
  | 113 => 0xfffffffffffffffffffffff03f83ffffffffffffffff081fff0907ffffffffffffffffffffff81fc1ffffffffffffffff840fff8483fffffffffffffffffffff5ffafffffffffffffffb3dbdfd9ebdfffffffffffffffffffffffaffd0e7ffffffffffffd9edefec01ed0
  | 114 => 0x3fffffffffffffffffffffff8ffcffffffffffffffffff07ffff61fffffffffffffffffffffff6ffbfffffffffffffffff3cffff3af
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xb648d4a804a83b1025a4dac8d46454b048d4a45489a55066a4bb5c52e574bb56d2e5a48abad066a4bb56d1e5a4bb4d52e5d4dac8d2e5748b351066a4
  | 4, 0 => 0xbb48d2e7e2eaddaa0973e1696ed50479f0b4b9ca83e9065a5dac55d883352d7646ec419a96ed5091a8c8abb591c11066a5a84e1d883352dda46a14b9156ed5496be14ab76aa4b52e6a5bb56e8097352dbe46eb419a96ed5b7dad8d4bb591a5cb6455af48dd883352ddab6fb5a9696b7237aa0cd4b509e3b1066a5bb56df6c42d2ed64708419a97775b6f1e8b4b76b8cd12e6a5bb48d2e7f2daddab6fa5b9a96ed504b9f4acb75adbed065a5b1c8d2a83352ddaa0d6549156a1236ea9500b76a823cfa565
  | 4, 1 => 0xb748dd883352ed646fb5d9656a13876200d4bbba8379407d5ddddab6982d2ddabf354b9a96a14076204d4b76a82a52e455bad41529822aed624d6419a96ed5b7c1e8b4b7691ae52e455bac8d729822addaa1234b95d6ed5054a3c8abb59a3ed506a5dac59ac83352dcebcfb5b9a9763507620cb4b509dbed026a5ddd41fca93d2ddab6fa419696ed5b7dadccebb589a5d066a5afc8dd882352ddaa0f8501f57775496b794abbbbb56d205a5bb5413a9722add6b6fb5b9a977750869e8b4bbbadbd9065a5
  | 4, 2 => 0x16d91bb1066a5a848d4a9222adae46d4419a97775b7b2dcd4bb591a5d065d5dacd24697352eeea10e3d15976b2351a0cd4b5d91bb1006a5
  | 5, 0 => 0xbb54246d663115aeb5091a41066a6c7d5246fb419a9b775b7b20cd4566ddddaa0983e169aa1237da0cda6a6bb57646fa419a9aed508d3ed06646ce541f68335151b7776ae3ed6e6a6d0d7646fb419a9b735b91be9066a6ce56e44fb419a9aed507daa9065a6bb54152984199daed50902a530456d8d4246f7419a9aed5091b1530456bb54246a54b115b3950a03e8f86a6bad525afb419a9aeb5ba03ed066a6bf5424697419a9b2f5091bed066a6e3ddab6fb5b9a9aed509abb1066a6e3d864698419a9aed5091a5cfe6a6bb541f07c3d169aed5098bb106566ddddaa0a94e115aed5091bb106656
  | 5, 1 => 0xbb48dd8b9419a9b835b91bd9066a6ddddab6fb3d169aed4591b59066a6bb5525afb621a9aed5ba03ed886a6ddd6e80f63e1a9aed236b2e5066a6bb4ce46ec419a9b77237b20cd45c6ddd421afb41969b7776adbed6e6a6b9d7670fb419a9b435091bb1026a6c7d4270fb419a9aed508e3b1066a6e2dda46b94c115b775b9d3ed066a6bb54246ec63115b215096be9066a6bb54246ec41969b39507da0cb4586ddd525ade3d1a9b6b6a91b5d066a6ddd6e80de3d1a9aed50973ed06566ddddaa0a948115b435e91bed026a6bb56df68335155aed5ba03ed5c6a6dac8df6832d965b6b237db10b6456
  | 5, 2 => 0xddd6df6de5b9a9aed508d3ed065a6bb53a46ec419a9aed508fbb1066a6bb541d8a9419a9b9376adbed065a6bb541aca9419a9aed4291a5d066a6bb54246a541939aed5089a5d066a6d854246fb419a9aed507d2a506456e0ddab6fb5b9a9b215091b59066a6cdd6e46fb419a9b8b9ca83ed065a6bb57246fa419a9b43507da04d4566d05424697419a9aed5b7dadcd4536dde72b6fb5b9a9b77507db0952456e35da46b94c115aed4f91bb1066a6dad8e4697419a9b8b76a82a530456bb57e46973f1a9b7776a93ed065a6dad42469735115aed5b7dadd686a6c7d7646fb419a9aed50803b1066a6
  | 5, 3 => 0xbb5ae46d1419a9aed5054a60cc456bb5422cd6419a9aed507d2dcf86a6bb54e46fa419a9aa1237620d026a6ddd41fcfb54a0db8f7691ae530456d8d41d88335159b3576a83ed065a6bb48e0eec419a9aeb507dac106566dad4246e1419a9aed5ba03e8f86a6ce56e46fa419a9aeb507da0cf85a6dddd9f6b7591a9aed4f8d3ed066a6d954246d6419a9aed5091a3cac456bb48d729833115aed507d20cd43d6ddddaa92d7fb19aed338d3ed066a6ddd4246a549915ae75091bed4a806ce541f6f841969aed5096bb1066a6e3da646d7419a9b6b2387a5d066a6bb541f0a94c115aed5b7d20cd4566
  | 5, 4 => 0xe2ddab6fb41969aa12376395066a6dc56e46fb419a9aed5591bb1066a6ce54280fa419a9aed507dad4f85a6d054246d6419a9aed5f91bb0fc6a6bb541f0a93d115aed7187a5d066a6bb57e46d63f1a9aed5081359066a6bb541f6c43e169b397087bed066a6bb54a46f9419a9b6b234ba0cd45b6e3e72a0fb41969b435091bb1046a6c8542469735115aed4a91bb1066a6ddddaa0903e959b775b7dadd666a6dddda46b148115b8f76a82a530456bb5424683350e5b0b5091be5066a6ddd41bc7c3d169aed5091a5cac456bb5422897419a9aed509a3ed506a6bb56df6832d161b39507da0ccc5a6
  | 5, 5 => 0xbb542469834115b77b5adbed6e6a6e05daa0a94c115aed50a025cf86a6ce5424697419a9aa1237db95066a6bad425afb63115aed5090bed6e456c354246fb419a9aed5b7dbe1065a6bb542868a419a9aed5054a612c456d45424697419a9b6b2387bb1066a6d0d4246ec401a9aed5991a5d065b6bb5ceb6fb5b9a9b6b2387b59066a6bb541f4833e959aeb507db1952456ddddaa0a94c115aed5091c15064a6bb48d4297419a9b817691ae530456dadbe46ec419a9aed5089359066a6ddddaa8ff54a0dae75091bed48836ddbed78b954915aa1237639d066a6bb48d72984b115aed5096a5cd4456
  | 5, 6 => 0xbb56df68333169aa1237620d046a6a83ed78a94199daed5091a5d065d6bb54269234b9a9aed507daad06566bb54246d8419a9b215491bed06696ce541f68333959aed5091a8d066a6cb54246e1419a9aed508e3ed06616ddd41bca94c115b7776a83fd58836bb58e4691419a9b1f5091bed8c456b9d424698401a9b77b9adbed065a6e0e72a0fb41969aa1234ba55066a6bb542469f4ba0db6b6b91b59066a6d8dcea0fb5b915aa1236b351066a6bb55246fa63115b7776aa2a530456bb54246fb5d965aed5054a9d30456bb54246ee419a9b775ba03d9066a6bb5524697419a9b7776adbed8c5a6
  | 5, 7 => 0xbb5525afa419a9aed5ba03e9066a6a848de4ec419a9aed7187bb1066a6bb5427afb54915b77507dba9065a6dacf61efb3e1a9b635091b85066a6ddddaa92d7da95b7776adbed6e5a6ddddaa0ac4c115b77235ca6126456dac8dd8833516db43509c3ed006a6d75424697419a9b3f5091bb1066a6e3ddab6fb41969b6b5091b39066a6ddd421cfb41959b6b236b20cd45b6bb5525afb419a5b215491be9066a6bb54246ef419a9b779ca83ed6e456db55246fb419a9aed50a5b25066a6bb54246a54b915aed237dae506616c9d424697419a9aa13991b59066a6bb54246fa5b915b6b1a87bed066a6
  | 5, 8 => 0xddd41bca93d115aed507daa1065a6bb51646fb41965aed237dae506596bb48df6c45c915aeb5b7da0cd4566bb541f6ae41969aed5991bb1065b6e4ddab6fb5b9a9aa11e7da0d026a6bb54246d641979aed2361ae530456bb56646d64196db015091a5d066a6ddddab4fb41969b775054a6126456c7d425afb419a9aed5b9fbed066a6bb5be46dc419a9aed5091a5cfa6a6bb541f07d3d159b775091b0930456dad7e4697419a9aa1237620d006a6d654246d6419a9aeb507daa506456d0d7646fb401a9aed5091c25064c6bb541f6af41959b39509f3ed066a6bb53a46fb41985aed507daa506616
  | 5, 9 => 0xd8d4246fb41995aed5b7da0cce566bb542628f41959aeb507dadcf86a6dbd5246fa419a9aed73a82a530456bb5424708419a9aed507dad552456bb54a46fa419a9b77b591ae530456e0ddab6fb41969aed507daa506596bb541f6c454915aeb5ba03ecf86a6bb4cdf6a8419a9b779cadbed065a6c554246fb419a9aed5061aa530456d8d41f68330959aed504ea5d066a6bb55246ec419a9aeb507da0cd43d6bb54280ec3e1a9aed6891bb1066a6bb5ce46b94c115aed5b91a5d066a6d2d424697419a9aed5491b59066a6d8d4280ec419a9b2d5091bed06656ddddaa0983e959b395091b59066a6
  | 5, 10 => 0xbb54246e3419a9b7776a83ed3c836bad424683350e9aed467daa1066a6bb5426a97419a9b7776adadd206a6bb542468f41969aed5098a5d06566a848dd8e9419a9aeb5091a60d4456dded646982d915aed5496be0f46a6bb56e80f83d1a9aed5091a5cb6456d754246d6419a9b395088bed066a6bb542469b35115b7776adbed6e456ddddabcfb5b9a9b7776aa48dfeb76bb5424697441a9aed5b7dad4d4566dded6a0a94c115aa12891bed066a6ba54246cf419a9b275091b59066a6bb56e40fb5b9a9b6b6291a61066a6ddddaa0903e169b777691ae930456ddd6df6de41969b7723893d9066a6
  | 5, 11 => 0xbb54246e0419a9aed5091b192e456bad4246c64c115aed5e91be9066a6bb542469741969b7750a03d8f86a6a848df6e9419a9b095091bed066a6a848dd8eb419a9b435e91bed066a6bad41f6833e959b8b76adbed6e6a6ddc8d78b94c115aed5191be9066a6bb552469735115b2d508fbed066a6ddddaa92d4c1a9aed5091b35066a6ddddab7404c1a9b375091bb1066a6dad7e46ec419a98015091bb1006a5bb541f4b041959ae75e7da0cd4566ddddaa0db54915b6b5f91b59066a6bb541f4833e169b375e91bed066a6e2d6e46f6419a9ae7507dadd026a6bb541f6b73e19daa12360a5d066a6
  | 5, 12 => 0xdde42a0a94c115aed73adbed065a6bb54246ec41991b215091a5d066a6cad4246fb419a9b777696ae530456bb5424699419a9aed507db10fa566ddee6b6fb5b9a9b77a991ae530456ddddaa0d754915aed5091c11066a6dddd972a94c115b63507da0cd4526a848df6ec401a9b63508fbed066a6ddd41bc7d3d159b779091ae530456bbd4246d6419a9aeb5491bed8c456bb56df6f85b9a9aed3391a5d066a6a848df4c65e115b77505e2a530456ddddab7407da7daed5054a3d066a6bb56e46ec419a9b37507da0cd4566ddddaa0fb501f5b7790a83fd52836bb56e46d6419a9ae75085bed06566
  | 5, 13 => 0xbb51a4697419a9aed5091a892e836bb5425afa63115b6b0f7daa1066a6bb5425a97419a9aed23902e530456a83e978a9419a9b77b5adbed065a6bb48e06d6419a9aed5b7dadcd4666ce541f48335159b315091bed006a6dac8df6833096daed507d31952456cb54246f7419a9aeb5091bed6e456bdd4246d6419a9aed508abb1066a6bb541f6b53e959b777691ae538456bb5415297419a9aeb5054a61066a6c854246fa63115b1f5091bb1066a6
  | 6, 0 => 0xddddaa1314820cacf76a83edf083350f5f7f76a9c8df683353ddaa1238bbed066a7a848e40fb7320cd4fbbbb54a54fb419a9f7776aa3ed8ca922bd4246fb7520cd4667bb54283237da0cd4f76a83ed8ca953915f7776a84b58c9822bddad75091b59066a7e2ddaa0fb5b9f0d4fc5bb54e46fb419a9c0173aec8df6833535daa1237fb1986457ddddaa9234c20cd4fbbb2d41f6a9419a9f8176a83ed8ca922beeeed50a0260f86a7dde42a9237db188afbbce5424698419a9f77505e2a53083353f1f215096bed066a7ddddaa12d7db188af87bb54246e1419a9f8190a848df6c622beeeed5ba83ed6e6a7bb5424720419a874fbebb54246e2419a9eed5b7dbe1066a2b3ddaa1237db85066a7
  | 6, 1 => 0xdde42a0fb54a0cd4f76b9d4246ff63115f7776aa4b5f6c622beef6f5491bfd066a7bb5424697419f8d4fbbbb5525afb41969eed5091b59067c353ddaa1237da0cc2567bb56e80fb7c1f0d4f9cadc8df6f8419a9f7776a835d5283353dcea1237db19006a7ddddaa9407d9f0d4fbbce55246fb419a9f8176a84b5f6c622bf02ed5096bed065a7ddede47107da0cd4fa1a848df6e7419a9f6b5091b5daa83353ddaa1237db91066a7bb541f6a9419988afbbdcd6df68335159f839ca83ed066a2b3eeeed5091a7d30837dde42a1236ba0cd4f76a850246ec419a9f77765caa53083353eeeed71a83ed6e457bb54259237db188af9ca83ed066a2b14df6b5091bed8cc322beeeed5091a40d4457
  | 6, 2 => 0xe0e72a1407d9f0d4fbbdcc8df68335171f8f5091a612683353f16ed5091a60d4457ddddaa0fb5baa48afbbbb54a80fb419a9f7776adbed60832b3eeeecfb5bac4f86a7bb54259237da0cacfbbbb56df6833e169f215091bed066a30bf1eed507daa506457bb56df68335198acfbbc854246fb5b915eed5091a5d066a0a3ddaa11a87bed066a7ceddaa1237da0cd4fbbbb5525afb3d1a9eed507dbe16e7c353eeeed5ba03ecf46a7df5daa12367a0cd4f76adcf646fb3e1a9f8776a84e1f683353ed6e75091bed8c457006eeb7237b20cd4d73a848df6be419a9f6b73a848df6832d3dd9f6b954a9d066a7bb54246ec419f0d4f76a850e4697419a9eed5091c818c9822beeea0fb6f31952457
  | 6, 3 => 0xddddaa1307da0cacfb5c3d4246fb419a9f2d5091bed066a30bddaa13d87becf86a7ddc8df683361acd4f7da848df6c3419a9f695091bed0680353eeeed5096bed6e457e4ddab7407da0cd4fbbbb56df68335069f7776a84c5da832b3ddaa1237dba1066a7c854259237da0cd4f76a848dd8833516df2d73adc8df683353ddaa0fb419a8cc3d7ddddaa92d7da0cacf7691c817298419a9f8b9ca8501f683353f07735b91bed066a7bb54247097620cd4fc3bb57646fb419a9f6b5091c69f683353ddaa1236b20cd45b7ddddaa1234820cb4fc0bb5425afb41959f3576adc8df683353f16ed5091a0cd43a7bb55247207db188ae00ddddab6fb5b9a9b77b9add01f67c353eeea12d7db798c457
  | 6, 4 => 0xbb54253236720cd4f76a84f64698419a9f8f76a83ed066a1ebf0aed507da0cfa567dad427b237d9f0d4fc5bb541f6833e959f2573a848df6832d3eeeed5b7da0cd45a7ddddab8fb419a8acf76b2541f6a9419a9f7776a83ed52833abed6e75091b5d066a7ddddab7237dadcd4f90b9d4246ff419a9f7776a84b5f6c621beef215496bed066a7ddddabb387da0cd4fbbdbd4246fb63115eed50a0469f683353ddab7407d9f0d4667ce56e46fb419a8ccfbba83edd48335159eed73a83ed60832b3eeeed507db1958457e0642a12d7da0cd4fbbbb48d729841915eed5091a5d066a183eeeed5b7dadcd4567ddddaa0fb5620cb4f76b9d41f6833e169c0176a848dc2831836d6a0fb61aa5066a7
  | 6, 5 => 0xddddaa0fb5620cacfbbbb5423afb63115eed73a84b5fe83353e42a923903ed066a7ce5427b237da0cd4fb5cd54246fb419a9f8b5091b5da483353eeed35091b5d066a7df616a1237da0cd4fbbbb541529841915eed5091bed6a5622bf12ed5e91bed066a7005daa097419a80cdbbbb54246983e9a9f4976a848df683353eef6b507dac106567ddddaa0fb54a0c8af76a848e40fb5b915f3950a03edf083353f16ed5091b1930457bb5424afb61a0cd4fbbdad41f6833e169f6b73a83ed5283353ddaa0fb5b9f0d4667bb54246fb41964acf76a848df6c42b115f6976a848d3083353ddaa12054a61066a7ddd6e46fb7b20cd4f76b8d4246ec419a9c01a1a848df6813535dabf5091a5d066a7
  | 6, 6 => 0xcd5daa1407da0cd4f73a83ede48335159eed507daa54e8322bddaa1234ba0cd44e7bb55246ff419a8ccfbebb54a46fb419a9f7776add01f6b0353eeeed5391bed6e6a7bb541f6f8419f4acfc0bb541f6a941915eed5091bb18c83353802ed5091b39066a60065aa1237620cd4dc7bb541f6b73e1a9eed507dab9066a2b3f16ed5491bed8c457ddddaa0a94820cd4f76a848dd8dc419a9f6b73a84b5f683353ec6a1237da0cd4617bb48df6c661ae48af76a848dacc6419a9f7750a03edd47c353eeeed5091bb58c457c854246fb621a88afb4bb54280fb3e1a9eed72a848dac83353ddaa93d91bed066a7ddddaa12376a0cb4fb5a848d308335199f8b5091af13083353eef6f5491bed8c457
  | 6, 7 => 0xddd41f6de54a0c8afbbbb54246b94c115f3950a03ed066a333ddaa92d95bed066a7bb56df68335158a6f8ebb55246fb419a9f779cadbed066a2b3e86a1237dbc9066a7bb541f6c661aa48af76a848d066a330e9f2d73a84c5f6832b3eeeed507da0cd43d7bb5425afb419a8b2f76a84b5f6c435115f215091bed8cc322bddaa1234c1a8cc457bb5ce46fb632e48afbba848dfec65e115f7776adc8d3083353eeeed1d7dae5066a7bb5525b207da0cd4fbbbb541f6c63e959f859ea848df683353eeeed507db316e457be5daa1237da0cd4f76a848dac8335015f7776a848d6e9022bddaa1234ba0cd4067bb54246d6419a894f76a83ed508335159f6b50a03ecf86a333eeeed547daa506457
  | 6, 8 => 0xbb5cea0fb632a48afc7bb5424683350e9f7976a8c8df683353ddaa12d7db1986457bb54246ec419f8d4fc0bb541f683350f5f7776a848df6451b3802ed5091a0cd4146bb54247204820cd4e00d8d4246ec419a9b8f76a848d306a22be42e75091bed8c457e0e32a1237da0cd4f5091bedcc8335199f8b76a848df6b722bdcea1237da0cd42f7dde32a9237da0cd4fbbbb541f6833b969eed5091b59067e353eef6f5096bed066a7ddddaa1497daa48af8ca848df6833514df435091bed0680353eef1950a03ecf86a7005daa123419a814dc5bb5415298419a9eed66a848df6c622bf06ed5b7da0cd4567e0632a1237da0cd4f76aa48df6f863115eed50a03ed5c7c353e72a1237dab9066a7
  | 6, 9 => 0xddddaa3237db188af76a848d8c9833115eed5091c15ac83353eeeed507fb1952457bb55246fb6220cd4f76a848df68335141f779cadd01f67c353eeeed507d9f0f45a7bb541f683350f478fb5bc54246fb419a9f775091a411a83353ddaa1407db10f86a7ce54246fb6220cd4fa1bb5424698419a9eed5091bed066a253eef215091bfd8c457bb54246fb6720cd4fbbadbedbc8335159f2d5091bedd883353eeeed5091bc58c457bb541f6833e998acfc7ce54280fb419a9f218daa48df683353dd9f6c35caa5066a7de5f6a1237da0cd4f76b15424698419a9f9176aa48df6c622beeeed5076aa5066a7ddddaa0fb5b9f0d4f76a848dd88335029f7776aa3ed066a1ebf17215491bed066a7
  | 6, 10 => 0xbb55aa1317da0cacfbcbb5424afb419a9eed507dadcf86a29beef39507dadcf86a7ddddaa7407d9f0d4fbbce54e46fb419a9f4376a8501f67c353f16ed5496bed066a7e2ddab7407da0cd4f76acd424697419a9eed737dae55283353eef295b91bed066a7e05daa7237da0cd4f76a848df6f85b915f77507db79066a1ebeeeed507dab106457c1ddaa1237da0cd4fbbbb5424698441a9f7776a84b5da83353eef6b507db1952457dddf6a1237db188af76b9d425afb63115f8376add01f67c353f07395b91bed066a7ddedea92d7da0cd4f73a84e1f683401a9f2d73a848df6c622bed6a1236225d066a7bb541f6b75a1f0d4fbba848df6c65e915f2d73a848df6832d3ddaa13191a5d066a7
  | 6, 11 => 0xddddaa1257db188af76a848d1e8335159eed66a83ed5283353dda46b94c20cd4667bb54246ec419a860fbbdad425afb63115f3973a8501f67c353eeeb7407db78f86a7b9d7646fb41a00d4e00dddda46b94c115b2d5091c69f683353ddab15091a61066a7dde42a1237fa0cacfc7bb54246c64c115eed509948dac83353e3ea1237da0d006a7bb55246fb631988af90aa48df6f8419a9eed70a848df6c622beeeed5091a60b6457ddddaa0fb5b9f4acf76a848dac83350c1f7776a84b5fec622bf06ed507dadcf86a7dad4246984b20cd4fc1bb54e46fb419a9f777691bc57283353eeeed5096bfd065a7dddda46fb5bac48afa1bb55246fb419a9f8f76a83ed067d2b3ddaa1237da0cd45f7
  | 6, 12 => 0xddddaa12d7fa0cacfa3bb54246fb419a9c01bbbb541f6831a365ae75091b5d066a7ddddaa0f154a0cd4e00bb541ac8335019aed237db0d728322bddaa92d7dbe1066a7bb55ea1237da0cb4f76add01f6f8419a9f7596a848df683353ec6e75091bed8c457bb54246984b1a88af76a848e40ff63115eed58a8501f67c353e72b15091bed066a7ddd424afb5e20cd4f76afd4246ec419a9f8b76a848d2083353eeea0fb6f2dcf86a7ddd41f683350fc7afc8c855246fb419a9eed50a3c8dac83353e5b0f5091bed066a7e3d4246bc4c20cd4f76afd4246d6419a9f635091bedd883353f1ea1236bb49066a7dddf646fb5ca0cd4f76a83ed066a200f5f7776a84c530832b3ddaa1236225cd4457
  | 6, 13 => 0xdad4246fb41968b0e00dde72a0fb41969b7776aa48d066a1d3eeeed508dbed065a7e45daa92d7da0cd4f76b9d41f6cc41969f777da83ed5283353eeeb7237dba9066a7ddddaa9237fb1906f76a848df6b733115f77237db1978b922be5ae7507daa5066a7bb5424f237da0cd4fc0bb5424683350e9f7776aa48d306a22bed6a13d91b59066a7ddddaa1317dadc8afbbbb545f6a9419a9eed5091bed066a27beeeed5496bed8c6a7bb56e7b237da0cd4f76a82a5308335199f7776add01f6c6353eeeed257dae5066a7ddddaa1237db1892e00ddddaa0a94c115b2173a84b5f683353802ed507620cd4066e05daa1234c1a88afbba848e0cd2419a9f6b5091c81f6c622beeeed5498bed06567
  | 6, 14 => 0xbb54246c64c2588afbad8d4246fb419a9eed237da0cd42712bf1eed5091bed6e457e2ddaa5237da0cd4fbbbb48d6290419a9f8f76a82a53083353eeeed5091aa530457dde16a5237da0cd4fbbaa48df6e6419a9eed5091bb1066a033e5ae75096bed066a7d8e1ea1237da0cd4f76b8541f6a9419a9f6776a848dd883353ddaa0fb61aa506457bb5427b236ca0cd4fbbdcd6e80fb419a9f7776a848d30832d3eeeed5091bed80457e0e72a1407da0cd4f77a84f646fb419a9f3596a848df683353e42a9237da0cd4667bb5424697419a81ef90b854246fb419a9eed5091a5d066a2b3802ed5091b3906306bb48df683371acd4fbbc85425aff419a9eed5091a5d066a103eeeed507da0cac347
  | 6, 15 => 0xddddaa0ff54a0c8afa1cdd4246fb419a9f775096bed8cbc22beeeed507daa530457bb54247187da0cd4fb5a8481f6a9419a9eed5091a0cd4401d3dda46fb419a8803e7bb541f6b056a0cacfbbbb3ed8cb954915c01a1a848df6803535daa0fb419f0b4587ddddaa923632608afbbc656e46fb419a9f6373a83ed5283353dcea13691bed066a7bb56e46fb5720cd4f76b9d41f6a941915f7765a848d3083353f02ed5091b1930457bb54246ec419a8c2fbbc848df6c65c915eed5496bed066a333ddab7407da0cd4667c854247207fa0cd4fbbbb55246fb41969eed5091bed887d353eef395091bed8c457bb541f6833e958a6f76a8481f6b041959f77507db1978a922bf176f5491bed066a7
  | 6, 16 => 0xd9ddaa11a7da0cd4fbbbb54262fb5b90df7776add41f6832d3ddab35091b59066a7da5daa1317da0cacfbbbb54246fb5b915eed5096cadfe83353e3aed5091bfd066a7bb54263237620cd4fbbbb54202ed419a9f7750a03edd483353ddaa1235c25d066a7bb54246fb41984b6fbbc8541f6c654915f7776a848d3080353ddab7237db11066a7bb5424690419a8ccfbbadc8dec833e1a9f7790a848d3083353eeeed2d7db1972457bb5ceb6fb419a8acfbbbb5424683350edf77b5a83ed528322bddaa12d903fd066a7ddd41f6b7599f0d4fc0bb55246fb63115f77507db79067d2b3eef6376a83ed6e457ddbed78b954a0cd4fbba848d066a1f8e9f77237da0cd43f1f3dda46b94c259066a7
  | 6, 17 => 0xdad4262fb41998acfb5d0d4246ec419a9f7776aa3ed5283353f16ed507dac106567bb54246fb5bad08afc7bb5424690419a9f7776a84b53083353dda47207db1972457dad4246fb5720cd4fbbce541f6a9419a9f775491bedbcc622bf16ed507da0cf85a7d0ddaa12379a0cd4fbbc85425afb63115eed5091bb19283353ddaa0a94c259066a7dde42a12d7da0cb4f76acd4246ec419a9f778ca848dfe83353eeeed5b7dadcf86a7bb5421efb5420cd4fbbc654e46fb419a9f4376adc8df683353ddaa12353261066a7ddddaa123481588afbbc854280fb3e1a9f2d78a848df683353ed71d5091bed066a7bb5cea0fb419a87af76a848d066a1d0e1ee75091bed0678353eeeed5491b5d066a7
  | 6, 18 => 0xe2ddabd237da0cd4f73a848df6bf419a9f7776a8501f6b022bddaa13d91bed8c457bb5425d237da0cd4f76a848d2e8a419a9f77237daf1728322be42a123903ed8c457bb5cea0fb5b9f0d4f76a848df6c7419a9f8190aa48df683353ddaa1407dab9066a7d8dcea0fb5ba0cd4fbbbb55246fb5b915f6b5091b0d3083353f16ed5191bed066a7dded6a0fb419a87af76a848df6b729915f6b5091bed5083353f02ed5091bed6e457c8636a1237fa0cd4f76a82a54e98419a9f5576a848dd883353ddae75ba03ecf86a7ce5ceb7237da0cd4f76a848df6df419a9eed5091b59066a2cbeeeed507fa0cd43d7ddddaa12f7da0cacfbba848d309335115f6373a83ed065622bddaa1234ba0cd4457
  | 6, 19 => 0xbb54246ec419a898fb5a848df68333169eed5091b59066a103eeeed507db18f85a7bb54246fb4196cb2f76a848df6c42d915f77b5a83ed6e7c353eeeed507d9f0d4247bb54246c34c1a88af76a848dd88335001eed5091bfd8c6622beeea1237db796e457ddddab8fb419f4acfb5b9d424698419a9f3950903ed066a2b3ddaa92c91bed066a7bb54246fb64a0cd4f76a83edf0b041959f438fa848df683353eeeed5391bfd066a7005daa1234ba0c60d76a83edf0833e169eed5091bed8c8330bddaa12491bed066a7d0ddaa1237da0cc8fb4bb54246fb63115eed50903ed8ca922beef215096bed06567bb54280fb5420cd4fbbc654262fb41959f6976a848df6832d3ddaa1237db11106a7
  | 6, 20 => 0xbb5425b2b7db188af76a852e46ec419a9f1d76a848df6c622bddaa1317dad506567dde72a0fb5ba0cd4f76a848d4a97419a9eed5091a5d066a023dda40fb5caa5066a7dadcea1407d9f0d4fbba83ed78a941915f7776a83ed527a22bddaa12383355066a7bb54246db61a0cd4f76a848dd88335159f7776a820cd43d1d3f06ed5ba03ed066a7dddd9f683350f87af76a84c5f6c441959eed73aa48dfe83353ddaa1237620cd4207bb54246e1419a860fbbce541f6832b115eed5096c81f6c622b802ed5091a5cd4206ddd4246c64c24c8afbbce56e80fb419a9f6b5091bed8c6622bf16a1237db1978457bb54246d6419a8acf76b554246d7419a9c01bbbb56df6832d3702ed5496bed066a7
  | 6, 21 => 0xbb541f6b041998acfbbbb549f68335159eed5091b19869822beef6b5091a60d4457bb54246fb419a898fbbbb541f6a941989f7776a83ed8c451ebf17215091bed8c457bb5427afb54a0cd4f76a83ed067c33169eed5091c69d883353eef3d5c91bed066a7bb58ea1234ba0cd4f76aa48df6c435115eed5091a411c83353ddaa1234820cd4537c85427b237da0cd4fbb91ae53093419a9f775496bedbc83353ed2ed5091b5d066a7dee16a1237da0cd4fbbadd01f6de419a9f7776a84ddf67c353eeeed5b91bed8c457dde32a1237db188af76b9d424683350e9f77767dae5528322beeeed5398bed06567d0ddaa1317da0cacfbbbb541f6ac419a9eed5091ad12083353ddae75091a60d4457
  | 6, 22 => 0xddddaa11d4c20cd4fb4bb5425afb419a9f7776a8501f6b021bddaa1237dad5065a7e4ddab6fb419a8acfbba82a53093419a9f6b507daa5066a333ed6a1317da0cac537dd5daa1237620cd4f76a84f646d63e1a9f8b507daf15283353ddae7507da0cfa567c85425b207da0cd4f73a848df6803d1a9eed58a84c5f6832b3ddaa14d91bb1066a7e2e72a0fb419a8acf76a848df6c641965eed5091bed1883353ddaa1237db11065a7bb54246fb6820cd4fbbc8541f6a941915eed50a43ed5083353ef6ed5291bed066a7c5ddaa1237da0cd4fb5a848dae8335199f77b5a848d066a1d3f16ed507db1952457c854246ff419a8ccfbbbb56e80fb3b9a9f218da848df6c622bed2ed507daa5066a7
  | 6, 23 => 0xddddaa140769f0d4fbbbb541f6b041969eed507dbe18ca922bf036f5491bed066a7bb541f6cc41968b0fbbc856e46fb419a9f6b5096bed066a333eef6b507da0cfa567ddd4246fb5bacc8af90a848df6f863115f4376a8471f683353eeeed5091b4d066a7bb542470f4ba0cd4f9cccd4280fb3e1a9c017691a5d066a0235daa12d7fa0cd4667bb54234fb419a8acfa1bb54246f0419a9f215096cadf683353eeeed5391bed8c457d0ddaa1237db188af7691b0d7298419a9f777da8c8df683353eeeed507dadcf85a7d0ddaa1237da0cb4fc7bb541f6b041959f8b76a84b5f6c622bddae75091b1930457006d6a1234ba0cd4dc7bb541f6833e169f775491bede883353ddaa9237db1986457
  | 6, 24 => 0xbb54246fb5a9a886f76ac54246fb41969eed5091b698883353eeefb5092bed066a7bb54246d76220cd4fb4d8d41f68335159f4f73a83ed5283353e3aed5096bed066a7e4ddab7407d9f0d4fc9ce56e46fb419a9eed5091b59a283353e5b1d5091bed066a7e2ee6b7237da0cd4fb5a848df683379a9f7776a8c95f683353ddaa1237620cd4457bb5ce46b94c20cd4f7691bed68b1419a9c0176a848d2e6a22b6ef21507da0cd43d7dddf6a1237e20cd4f5091c81f6ea419a9f7776a848d2883353e72a0fb7c20cd4567ddddaa92376a0cd4fc5ce54280fb3e1a9f777691a0cd43e1d3eeeed5191bf1066a7ddddab6fb54a0cd4fbbdad4246c64c115eed73aa48df6c622bddaa1236b20cd4457
  | 6, 25 => 0xcd5daa0fb419a8acfbbbb541f6b041959f8b90a84b5f683353802ed5091b5906306ddddaa0fb5b9f4d4e00b9d7a46fb419a9b775091a0cd43a1bbec6e7507da0cd41a7ddddaa1257e20cd4fbbd7d5246fb419a9f4376a848dae83353eeeed5091a69066a7bb54246d665a0cd4fc7a848df6c65e115eed50a048d2e83353e46e75098bed06567bb59aa1234c20cd4fbbc65425afb419a9f4396a848dd883353e26ed5091bed066a7ce542471a7da0cd4fbbbb54280fb54915f215091bed8883353dda46fb632e4cc457da54246fb41a04d4f76a8481f6a941915f8b76aec8df683353ddaa12d7dbe18c457ddddaa9237fb188af76ac54246fb63115eed5061aa53083353ddaa13d7d9f0d4567
  | 6, 26 => 0x5daa123761a840dbbbb5464698419a9f7776adbed065622bec71d5091bed066a7c85cea9237da0cd4fbbbb579f68335159f775091bedccc622beeeed5491bfd06567ce5427b237d9f0d4f76a83ed8ca933115c0176a848dac6a1035daa1237da0cd4607bb5425afb6220cd4fbbbb542888b419a9f7776a83ed6e81353ddaa1234ba0cf86a7d0ddaa0fb54a0cd4fbbbd54246d7419a9eed73a848df6b722beeeed5091b6d8c457ddd4246bc4c1a88af90a848df6c633115eed5b903ed066a2b3802ed5091bb106306ddee6a1407d9f0d4f76b9d415298419a9f3950a03edf07c353e431b5096bed066a7bb541f6b554a0cd4f73af48df683409a9f7790a9c8df683353eeeed5091b188a3a7
  | 6, 27 => 0xcd5daa1407d9f0d4fbbc855246ff419a9f2158a848df683353f1f215091bed8c457dad4246fb419a8c2f7ea848df6c4419a9f7776adbed6e83353f06ed507dac106567d8e86a1237620cd4f76a848dd88335011f77b5a848df6b722bddacf5091a5d066a7c15daa1237da0cd4fbbbb54e5afb419a9f4376a84b5f683353f06ed507da0cf85a7ddddaa1234c1588af76a848df69735115eed58a848dae83353ddaa0fb5820cac537dde72a0fb5820cacfbbdad415298419a9eed50903ed066a1ebeeefb5091a61066a7bb54246d6419a808fbba848d6690419a9f2d73a848d3083353eef39507da0cf85a7ddddaa1237fadc8afbbbb48d729835115f775091b6d7883353e72a0fb419a8cc567
  | 6, 28 => 0x5daa12370a0cd4d73a83ed068135159f7790a848d306a22bf1f39507da0cd4567dad41f6a953a0cd4f76b9d525afb419a9eed73add01f683353ddaa12c91bfd066a7e2ddaa0fb54a0c8afbbce541f68335069f2d73aa48df683353eeeed507d9f4f4567ddddab7197da0cd4f9ba848df683409a9f8576ae48df683353dd9f6b954a0cd4667e2ddab9237da0cd4f76a851e46fb41965f2d73a8501f67c353eef195091bf5066a7ce56e47207da0cd4f76a848d2e833516df7776a85319483353ddae15091a61066a7bb562a0fb54a0cd4fc7bb541f6c654915f7790a84c5f6832b3ddaa1237da29066a7dddda46db5ca0cd4f76a848d2e91419a9eed5096bed8c6622be42a12d7dbe1066a7
  | 6, 29 => 0xddddaa0fb5b9f08afbbbb48d8cb94c115c0176a848d066a063686a1237da0d026a7bb5c6a1234ba0cd4fbbbb541b6a9419a9f6373a848d3083353eef39507da0cd45a7d8e86a0fb419a8acf76a83ed6a7c35159f777fa848d3083353eeeed5491bed6e6a7ddddaa92d7fa0cd4f76ac5425afb419a9f8f76a84b5f6c622be72e15091bed066a7bb542470c6ba0cd4fbbb2d4246fb63115eed50a448d2e83353e72a1407d9f0d4667bb54240fb5b9f0d4fbba848d8cbc4c115f77507db7960832b3eeeed5054a60d4457dad4259237da0cd4fc7a83ed78a9419a9f7790a848d066a1d3eeeed5091c19064b7e2d42469849a0cd4fbba83edbc833e169f7776a84953083353eef215091bfd8c837
  | 6, 30 => 0xe2ddaa0fb419a87af76aa48e40ff419a9f215096bed066a333ddaa12387b59066a7dde42a1237db188ae00bb48dac8335011b7776a83ed065a163eef215091bed065a7ddddaa7237ea0cd4fbfc654246fb419a9f77235e2e530833538036b5091bb1066a6e3e72a1407d9f0d4f76a83edf0a941915f7776a84b5066a1d3eeeed5091b5d8c457ddddaa1238520c9afbbcf541f6833e959eed5091b59066a063eeeed5096bfd8c837ddd5246fb632f08af76b9d424690419a9f7776a83ed066a0dbe72a12087bed066a7006d6a1236b20cd4d76b7d4246ec419a9f7776a84b5306a22bed6a12390261066a7bb54246a84ba0cd4fc0a848df6c65e115eed5091b39066a183f16ed5b7da0cd4567
  | 6, 31 => 0x1c5bb56e80fb3e1a9f8b9cadc8df683353eeec35091a61066a7dadcea1317da0cacfbbc2d4254fb419a9f7776adc8dda83353ddaa12390260d4457ddddaa0c654a608afb5a848df68335165f6b5091bed886a22beef6b5091a41066a7ddd425afb7320cd4f76a83ed988333169f77237dacd6283353eef215091b1930457dad4253237da0cd4faabb54246fb41985eed5091c3dd883353ddaa1237fb10d4457ddddaa0fb632a48ae00bb48dd88335011b7776a83ed52832d3eeeed505ba40f86a7b9d4246fb419e4d4f9cccd6e46fb419a9f77237da0cd42612bec6e75491bed066a7
  | 7, 0 => 0xbb5cea1237da11066a8ddddaa0fb419f0ac458006ef3950a03ecf86a7ddddab7407da0cf86a8ddd4246c65e261066a8ddd4246fb5e2a5066a8005daa0fb6220cd4067ddddaa9237da0cd4568006eea1234c20cd4017ddddaa9237da0cd4208dde72a1237da0cd4568bb5424d237da0cd41f8bb54247207da0cd4288ddddaa1407d9f0d4208dde72a1237da0cd4208bb54240fb419f0d4568006eea0fb418c00c017bb5cea12d7da0cd4458cb5cea1237da0cd4458d0ddaa1237da0cd4308ddddaa1237db1952458ddec6ed5491bed066a8bb54246fb582b5066a8006eeed5096bed8c457ddddaa1237dac106458ddddaa1237db19065a8ddddaa0fb54a0cd40e80061eed5091bed06307bb54247207da0cd42a8006eeed5b7da0cd4067ddddaa1234c20cd4568006eea0fb5e2a5066a7
  | 7, 1 => 0xd8dcea1237da0cd4458bb5cea1407da0cf86a8ddddaa1197da0cf86a8bb54246fb6220cd4068ddddaa1236bb19066a8ce54247207da0cf86a8bb54247207da0cd40e8ddddaa1317da0cac308ddddaa0fb54a0cd4128005daa1237da0cb4587bb54246fb6320ccc4580065ae75091bed06307006eea9237da0cd4017ddddaa1238335d066a800686ed507da0cd4067ddddaa0fb5ba0cf86a8006eeed5d91bed066a7006eea1407d9f0d4017bb54246fb419c0dc6a8005daa13d91b59066a7ddddaa1234c20cd4138ddddaa1237da0cd40d8ddddaa1237da0cd4298ddddaa13791bed066a8006ef735b91bed066a7005daa123903ec60207005daa123903ed8c457ddddaa12d91bed8c458bb55246fb419a8cc458ddddaa1237dadcd4458ddddaa1317dadd06568006eea0fb350800c017
  | 7, 2 => 0xddddaa1237db188a308ddddaa1237da0cb4308ddddab9237da0cfa6a8ddddaa1237da0cd4428bb541f6c654a9d066a8ddddaa14091bb5066a8005daa1207daa5066a7006c6e75091bed06307ddddaa1237dac106438d0ddaa1237da0cd4618ddd4246fb419a850268ddddaa1234c20cd445800642a123903ed066a7ddddaa12d7db19066a8dde42a12d91bed066a8bb54246fb419a8cc438c0dcea1237da0cd4208ddddaa1237dadd065a8ddddaa0c654a61066a8bb54246fb419a8cc358ddddaa1237daf9066a8d0ddaa1237da0cd4068d9e86ed5091bed066a8bb5427b237da0cd4598bb54293237db0d066a8ddddaa1237da0ce04580065ae75091becd4207ddddaa1237db19006a8ddddaa12f91bed066a8005dab7237da0cd4667006ef215096bed066a7dde42a1237db19066a8
  | 7, 3 => 0xdde8aed5491bed066a80063aed5091bed066a7ddeaeed5091bed8c458006eeed507db188a067d0ddaa13191bed066a8dde4aed5091bed065a8dde8aed50a03ecf86a8bb542472063261066a8006eeed5091a6106307bb54247207daa5066a8dde42a1237da0cac458bb54246fb419a8cc418ddddaa1237dadcd4438bb54247207da0cd42c8ddddaa12376a0cf86a8ddddaa1237db1906758006eea1234c24d066a7ddddaa12d7da0cb4458ddddaa1237da0cc4568bb54263237db11066a8bb5427b237da0cd4568ddddaa1407d9f0d4458dde72a1237da0cd4458006c6e75091becd4207006eeed507daa506457bb5cea1317da0cd4568dde8aed5091a61066a8bb5427b237da0cd4208006eeed5c91bed066a7dde5aed5b91bed066a8ce666a1237da0cf86a8ddddaa1237da0cd41e8
  | 7, 4 => 0x5daa12361a61066a7d5686ed5091bed066a8bb5cea1237da0cd45a8dde42a1237da0cd4308006eeed507da0cd43d7ddddaa1237120cd4308005daa1237daa1066a7ddddaa12d7da0cac458bb54246fb5820cd4668ddddaa1236ba0cd4308005daa0fb419bcd4067ddddaa1234c22d066a8006eeed5491bed06307ddddaa1237da0cd4318006eeed50a03ecf8307006ef395091bed06307005daa1317da0ccc56700686ed5091bb1066a7ddddaa0fb5baa5066a8ddddaa1237da0cd42d8006eeed5091a60d4207005daa1237dab9066a7006eeed507da0cd4487ddddaa1236326106458ddddaa1237daa506458bb5cea1237da0cd41a8ddddaa1237da0cd4188ddddaa1237da0cd4108006eeed5b7da0cd4567006eeed507d8c040067ddddaa14c91bb5066a8bb54246fb6330cd4458
  | 7, 5 => 0xbb54246fb6220cd4208ddddaa12d7da0cd4308ddddaa1237da0cd43d8005dae75091a61066a7ddddaa923883ed066a8ddddaa0fb5820cf8568bb54246fb419a83e1a8dde16a1237da0cd42c8bb54247207da0cac458bb54246fb419a8cc288cb5cea14091bed066a8bb541f6833e1a8cc568005dae7507da0c60067ddddaa1237da0ce26a8006eeed5ba03ecf86a7006ef395b91bed066a7dde42a12d7da0cd4458ddddaa1237da0cd4488bb5cea1237da0cfa6a8006eeed5491becd4207ddddab7237da0cd4568dde32a1237da0cd4568ddddaa0fb54a0cd4308ddddaa9237db1906458ddeb6ed5091b5d066a8bb54246fb419a8cc2a8006ef395091becd4207ddddab7237da0cd4208ddddaa1237db188a068ddddaa1237da25066a8bb5cea1237db18d4458005cea1237da0d006a7
  | 7, 6 => 0x5dae750a03ecf86a7ddddaa9237da0cd4438ddddaa0fb419f0d41a8bb54246fb5aa0cd4568c854247207da0cd4458ddddaa5237da0cd42c8bb54246fb419a8a6438ddddaa1407d9f0d4438dde72a1237da0cd4438cb5cea1237da0cf86a8bb56e47207da0cf86a8ddddaa1237da0cb4338005daa1237da0cd4057005daa1237d99860207ddddaa14991bed8c458ddeaeed507daa5066a8d0ddaa1237da0cd4008005daa1237db18cc457bb5cea1237da0cd4178bb54247207dadd066a8ddddaa123853b5066a8005daa1237da0ccc5a7005dae7507d9a840067bb54246fb6220cd40f8cd5daa1237da0cf86a8bb54246fb6220cd4568dde5aed5098bed06568006eeed507dadcf86a7006eeed5391bed066a7006ef21507da0cd4067bb54246fb419a8a6358006eeb7237da0cd4017
  | 7, 7 => 0xbb5425b207da0cd4458dddf6a1237da0cd40e800606e75091becd4207ddddaa0fb5820cd4568006eeed50953ed062c7ddddaa3237da0cd40e8ddddaa0fb54a0cd4068006eeed5091a0cd40b7ddddaa0fb419f0d45a8ddddaa13191bed8c458ddddaa1237dadcf86a8dde42a1237da0cd4068ddddaa12376b29066a8006eeed5091bed06337ce54246fb419f0d4668bb54246fb419a8cc0e8bb54246fb419c0d4668006eeed5091bec8a0e7dde42ed5091bed8c458ddddaa1237da0cd42b8ddddaa12376b19066a8ddd4293237daf1066a8ddddaa0fb5b9f0d4568ddddaa7237da0cd4568d0ddaa1237da0cd4568ddddaa1237dadd06458ddddaa1237da0cd42f8005dae75491bed066a7ddddaa11d7db19066a8d0ddaa1237da0cd4208ddddaa12367a0cd4308bb5427b237da0cd4458
  | 7, 8 => 0x2ed5091a5d066a6bb5cea1237da21066a8bb54246fb419a82e168ddddaa1497daa5066a8005daa0fb54a0cd4667005daa1317da0cac537ddddaa14091a61066a8ddddab7237da0cd4458dde32a1237da0cd4458ddddaa1257da0cd40e8005daa13d91becd420700642a1237da0cd4667006ef3950a03ed066a7ddddaa1408dbed066a8bb541f6c661aa5066a8bb5425b2b7da0cd4458c75daa1237da0cd4458ddddaa1317da0cac208ddddaa1237da0cd4118bb54253237da0cd4308005daa1236ba0cd4667006eeed5091a0cd43a7d0ddaa1238d3ed066a8005daa13d91bed06307ddddaa1387da0d006a8dde5aed5091bed8c458bb54246fb419a83e178dde5aed5091bed065a8006eeed5091a60d4457005daa0fb350803e067ddddaa9237da0cd4418ddddaa1235ba41066a8
  | 7, 9 => 0xddddaa3237db19066a8dde72a0fb419f0d4568ddddaa1237da19066a8dde5aed5091b5d066a8bb54246c64c20cd4668006eeed5091b1930457bb54246fb54a0cd4668ddec6ed5091bed8c458bb54246fb419a882408ddddaa1317daa5066a8bb54246fb6220cd4458ddddab7237da0cd45c8ddddaa94091bed066a8005daa12d7da0cd4667bb54246fb419a8cc2c8dde16a1237da0cd4308ddddaa12378b19066a8ddddaa1234c20cf86a8dde42a13191bed066a8006eeed507da0cfa567ddd4246fb632f0d4458dde8aed5b91bed066a8c8636a1237da0cd4458bb5cea1237da0cea6a8bb5cea0fb632a5066a8006eea1317da0cac017ddddaa0fb419a88a3d8ddddaa1237da0cd42e8dde72ed50a03ecf86a8ddddaa1407dac0f86a8dde72a1237dac1066a8ddddabb237da0d006a8
  | 7, 10 => 0x6eeed507da0cd4127dde7aa1237da0cfa6a8ddddaa1236ba0cd44b8005daa1237db1106307bb54246fb419d4d41f8bb54246fb6330d06458006eeed5491bed8c457ddddaa12376a0cd4308006eeed5b91becd4207ddddaa1234c20cd40e8ddddaa1237da0cf66a8dde5aed507daa5066a8c8dcea1237da0cd4568ddddaa7237da0cd4458d0ddaa1237da0cd4458ddddaa9237da0cf86a8006eea1235e261066a7ddddaa1237da0cc6458ddddaa5237da0cd4308ddddaa1237db18ac458006eea1236bb49066a7dde42ed5096bed066a8ddd4246fb419a8823f8005daa1237da0cde6a7ddddaa1237db188a208dddf6a1237db19066a8ddddaa1237da0cb4208cb5cea1237db19066a8ddddaa1407d9f0d4288dde72a1237da0cd4288006eeed5b91bed06307bb541f6833e1a8ac538
  | 7, 11 => 0xddddaa1317dadd066a8dde42a1237da0cd4568ddddaa1237da0cd407800686ed5091becd4207dde42a1237da0cd4208006eeed5054a61066a7005dae75b91bed066a7ddec6ed507daa5066a8ddddaa13691bed066a8ddddaa12d7db18d4458ddddaa1237da0cd4128ddddab7237da0cd4438dde32a1237da0cd4438ddddaa1236ba0cd4208c3ddaa1237da0cd4308bb54246fb41998ac458ddddaa1317da0cac458006eeed5076a0cd4067d8dcea1237db19066a8bb5cea1237db190645800686ed5091bed06307ddee6b7237da0cf86a8005daa1237db10d4207ddddaa0fb632a4d4458ddddaa1237da0cd4328dde5aed5096bed066a8006eea1237d8c040017ddddaa1257db19066a8006eea1237db188a017bb5cea9237da0cd4458006eea1237da0cb4017dde42a1237db18d4458
  | 7, 12 => 0xddd41f6c65e2a5066a8ddddaa1237da0cb4458bb54246c64c259066a8006eea0fb54a0cd4017ddddaa1237da1d066a8ddddaa12d7da0cd4208005daa12c91bed066a7ddddaa12354a61066a8bb54247207db18d4458bb5cea1237da0cd4438ddddaa1237dadcac458ddddaa1237da0cd4218005daa0fb54a9d066a7ddddaa1267da0cd41a8006eea1236ba0cd4017ddddaa1237db01066a8ddddaa12376a0cd4068006ef215491bed066a7ddddaa1237da0cd4478ddddaa1318cbed066a8bb5cea1237da0cd4358c854246fb419a8cc458ddddaa0fb54a0cd4568bb56e46fb419f0d4668dde8aed5098bed06568ddddaa0fb54a0cd4208005daa1237da0cd4617bb54246fb5ba0cd4668ddddaa123419a88a3a8006eeed5091bed6e457ddddaa0fb419a8ac2c8bb54247207da0cd41a8
  | 7, 13 => 0xddddaa1237da0cea17800002ed5091bb1066a6dde72ed5b91bed066a8ddddab7237dac1066a8bb5cea1237da0cd4418005daa1207d9a840067dde8aed5091bed8c458bb54246fb4220cd4668dde8aed5091bed065a8ddec6ed507da0cac458006eea12d7da0cd401700002ed5091b59066a6ddddaa1237da0cd4448005daa12390261066a7bb54246fb54a9d066a8006eeed5091bed8c417006eeed5098bed06357006eeed5496bed066a7006eeed5ba03ed066a7ddddaa9237db19066a8005daa1207da0c60067bb54246fb419a8b4588bb5425afb419a8cc458006eeed5098becac207006eeed237da0cd4027bb5427b237da0cf86a8ddddaa1407db18f86a8dde72a1237db19066a8ddddaa0fb419a8823d8ddddaa7237da0cd4438cb5cea1237da0cd4308ddddaa1237da0ce66a8
  | 7, 14 => 0xcb5cea1237da0cd4068bb54281237db11066a8ddddaa1234820cd4568dde32a1237da0cf86a8bb54246fb5720cf86a8bb5cea1237dac1066a8ddddaa1236ba0cd4458006eeed5091becb4207ddddab7237da0cd4288d8dcea1237da0cd4308bb54280fb419f0d4668ddddab6fb419f0d4568ddddaa13091bed066a8005dae75098bed06567ddddaa1237dafd066a8ddddaa1237da0cd4518ddddaa1317da0cac438005daa1237da0cd4597005daa1237db10d4457ddddaa13191bb5066a8006eeed5091a41066a7ddddaa1237da0c8a178005daa923903ed066a7ddddaa92d91bed066a80065ae7507da0cd4067005daa12991bed066a700672a123903ed066a7ddec6ed507dadd066a8ddddaa1317da0cac358bb54246fb419a850278ddddaa1237da0cea568bb54247207da0cd4178
  | 7, 15 => 0x6ef6f5491bed066a7005dae75091bed065a7006ef215091bed06307006eeed5091b8906307ddddaa1237db188a438dde42a9237da0cd4458ddddaa1237da20d42a8bb54247207da21066a8ddddaa123419a8823a8bb54246fb61a0cd40e8006eeed5291bed066a7005daa1237da0cd40f7006eeed5091b5d06307dde72b7237da0cf86a8dde8aed507daa5066a8bb54246fb6220cf86a8ddddaa1234c20cd4308bb54246fb5ba0cd4538d0ddaa14091bed066a8bb5cea1237da0cd4288005daa1236bb55066a7006eeed5091bed062d7bb5cea0fb419f0d4568005daa1237da0cd4007ddddaa9237da0cac458dde8aed5091b5d066a8005daa1237db1986457bb54246fb5bad1066a8bb54246fb41958a6458ddd4246fb632f106458ddddaa0fb54a0cd4458bb5cea1237da0cd42a8
  | 7, 16 => 0xddddaa0fb632a506458ce5cea1237da0cf86a8bb5427b237da0cd4058bb5cea1237da0cd40e8ddddaa12376a0cd4208bb5cea1237da0ce06a8ddddaa1237db18fa6a8ddeaeed5091a61066a8006eeed504c20cd4067ddddaa1237da0cd4228006ef215091becd4207dde42a1237db1906458dde8aed5096bed066a8ddddaa1237da0ce46a8ddddaa9237da0cd4308005e2ed507da0cd4067bb54259237da0cd4458006eeed5091b5cd4207ddddaa14491a61066a8bb54247207da0cea6a8ddddaa1407d9f0d4308bb54240fb632a5066a8dde72a1237da0cd4308bb54262fb419a8cc568ddddaa7237da0cf86a8d0ddaa1237da0cf86a8006eeed507daa506307ddddaa1237db1906628005dae75091bec60207ddddaa1407dac1066a8bb5427b237db19066a8005dae75091bed8c457
  | 7, 17 => 0xbb54246fb622a1066a8ddddaa1237da0cd4158dde42a1237da0cd4438ddddaa1237da0cec6a8005dae75091b5d066a7005daa1237d8c0401f7006eeed5091b3d06307ddddaa1234c20cd4068006eeed5096becd4207ddddaa12d7db1906458006eeed547da0cd4067005daa0fb61aa5066a70061eed5091bed066a7006ef39507da0cd4067bb54291237db11066a8ddddaa1237da0cd41d8bb54246fb419a8cc1a8ddddaa1317da0cd41a8ddddaa1237db188a418ddddaa12376a0cd44d8cb5cea13191bed066a8006eeed5096bed06307ddd4246c64c24d066a8ddddaa1237da15066a8ddd4246fb419c0d86a8ddddaa92d7da0cd4458006eeed237da0cd4037005daa1238d3ed066a7ddddaa1237da0cd4238ddddaa12376a0cd4568006eeed507daa4d4207ddddaa1237d9a88a2a8
  | 7, 18 => 0xdde46ed5098bed06568ddddaa12a7da0cd42c8dde42a1237da0cd4418005daa12991bed06307005dae75096bed066a7bb5cea1237da0cd42c8005dab723903ed066a7006eeed5191bed066a7ddddaa14991a61066a8ddddaa12d7da0cd4438005daa1234c20cd4667ddddaa1237da0cd43380066aed5091bed066a7dde9eed507daa5066a8ddddaa14091bed8c458005daa0fb4199860067bb54247207db1906458ddddaa9237da0cd4068bb54246c661a61066a8006eeed507dac106567bb54246fb61aa5066a8dde72a1407da0cf86a8006eeed507da0cf85a7005dae7507daa5066a7ddddaa1237da0cd41c8bb54246fb419f4d4668bb54246fb631a8cc458005daa13d91becf86a7ddddab7237db19066a8bb55247207da0cd4458bb54246fb419a8cc5a8ddddaa12376a0cd4098
  | 7, 19 => 0xbb5428f3d91bed066a8006ef0b5091bed06307bb54262fb419a8ac538006eea1237db1978457ddddaa12376a0cd4458ddddaa12d7da0cd4418ddddaa1237db19106a8ddedea9237da0cd4458bb54247207da0cd4438ddddaa13191a61066a8ddd4246fb5bacd066a8cb5cea1237da0cd4568005daa9237da0cd4667ddddabd237da0d026a8cb5cea1237da0cd4208bb5427b237da0cd4308005daa1407d9f0d466700672a1237da0cd4667d0ddaa1237db19066a8bb54246fb419a834198006872d5091bed066a7bb54247207da0cd4358006eeed5e91bed066a7ddec6ed507da0cd41a8ddddaa1237dac106568ddddaa1237db18f8458bb5cea12363261066a8bb5cea1237daa5066a8ddddaa1237da0cd4088bb54246fb419a8cc178ddddaa1237db21066a8005daa0fb3519840067
  | 7, 20 => 0xddddaa0fb54a0cf86a8005e2ed5091bed066a7006eeed5091a0cd4137ddddab7237da0cd4308ddddaa0fb41a04d4568dde42a1237da0cf86a8006eeed5091bb506307bb5cea1237da0cac458d8dcea1237da0cd4208dde5aed5491bed066a8ddddaa12363260d4458006c7435091bed066a7006eeed5091a0cd4097dde9aed5091a61066a8dde5aed50a03ecf86a8bb54247207da0cd4418006eeed5291bed06307ddddaa1317db1906568ddddaa0fb419f4d4568ddddaa1407daa5066a8ddd4246fb5e20cd40e8005daa13d7da0cd4067ddddaa1407da0cd42c8dde42a14091bed066a8ddddaa93191bed066a8ddddaa1237da0cd4468005cea1237da0d026a7dde5aed5091a61066a8ddddaa0fb582a5066a8006c6e7507da0cd4567ddddaa1237db188a0e8dde42ed5491bed066a8
  | 7, 21 => 0xddddaa1234c20cd4208005daa1234c259066a7bb54246fb419d4e86a8bb54246fb6220cd4308006eeed50a03ecd4287006ef39507da0cd4567bb54247207dac1066a8ddddaa11b7da0cd4568ddec6ed5091a61066a8ddddaa9237db18d4458c85cea1237da0cd4458bb54246fb419d4d4668bb541f6c654a0cd4668006eeed507db1952457bb5ceb7237da0cf86a8006eeed5091bb4d4207005daa1236225d066a7bb5cea1237dadd066a8ddddaa1236db19066a8006ef215091bed8c457ddddaa1236ba0cd40b8bb54246fb4420cd4668
  | 8, 0 => 0x6ef1176a848df6831846eeed50a048df683350c277776a848df683350c055200ddddaa1237da0cea6a8006eeed507db1952833540037776a84c646fb418c200176b9d4246fb419a80d000ddddaa1237da21066a800002ed5091becd466103eef4576a84c646fb419aa77796bb54246fb419a88b200005daa1237da0ccc307006eea1237da0cd45600c0000176b9d41f68335019c01bba848df68335080031bbbb54255237da0cd4309ddddaa13191bed066a22c802ed5091c81f6833e1aa37776a848df6c6419a81d200bb54246fb419a8ac538006eea1237db1978833540037776a848df66a1001a37790bb54246fb419a88b3bbbb54246fb419a8ac209ddddaa1237da0cd4200bc80001bbbb55246fb419a9c01bbbb54246fb418c00d000bb54246fb419a8cc458000037776a8501f67c35380001bbce54246fb419a9c0176b9d4246fb419a861000ddddaa1238dbed066a8
  | 8, 1 => 0x2ed5091bed8883353802ed50a048df6833519a00000ddd4246fb418c002e00ddddaa1237da0cd4358006eeed5091becd4561040037776a848df66a1005e001bbbb541f683381a80d000006eeed5b91bed066a7006ef6376a848df66a1040037776a848df6832b0c2001bbbb54246fb418c041000ddddaa1237db1906458006ef6376a848df683184003775091bed066a22806001bbbb541f6833e1a80d1bbd15daa1237da0cd4569005dae75098c8df6833546ef4576a848df6833508240176a848e40fb6320cd5000ddddaa9237da0cd4458dde06ed5091bed066a104eeeed5091bed066a2b11677776a848df6833511441200ddddaa1237d9a8401a8ddddaa1237db1952833548037796bb54246fb3508200000bb5427b237da0cd4fbbbb54246fb419f0d4309ddec6ed5091bed066a22ceeeed5091bed067535082401bbcb5daa1237da0c61000ddddaa13191becd4208
  | 8, 2 => 0x6eeed5091bed066a1440037776a83ed067c3515a001bbc0ddaa1237d9a841000dde8aed5091bed0630800002ed50903ed066a033eeeed5091bed8c833501a401bbbb54246fb3511441000ddddaa1237da0cd42a8005daa1237da0cd4200fc0037776a848df6b0419aa001bbbb54246fb3a9a8411bbcb5daa1237da0cf86a9006eeed5091bed064518400001bbbb54262fb41959f77abbb54246fb6320cd5200ddddaa0fb6320cd4068005daa123903ed066a1846ef4576a848df6833511677796bb54281237da0cd5200ddddaa1237da0cd4418006eeed5091bed1083184002ed73a848df6833515a00176b9d4246fb419a8411bbbb54246fb419a8ac439006eeed5091bed068035400001a1bb54246fb419a9f7776a848df683350c059200bb54246fb419f0d4668ddddaa1237db19066a184eeeed5091bed066a2b0d640000ddd4246fb3508002e00ddddaa1237da0cd4438
  | 8, 3 => 0x37776a84b5f6833538037776a848df683350b237776a850246fb419a88b200ddddaa12a91bed06308006eeed507da11066a0346eeed5091bed066a1801a40000ddddaa0fb54a0cd4e00005dae75091becd4207000037790a848df683353eef2376a848df6833515a40000ddddaa1236ba0cd4fbbcb5daa1237db19066a900002ed73a848df683183eeeed5091bed066a22906401bbbb541f683350c00d000ddd4246fb419f0d4018ddddaa13191bed8c83354803779ca848df6833e1aa001bbbb54246fb419a81d000ddddaa1237da0ce06a8006eea14091bed066a00c6eeed5091bed067c3515a40176b9d4246fb419a88b1bbbb54246fb419f0d4209ddddaa1237da0cd44521ceeeed50a4c8df6c6419aa40000ddddaa1237d8c040e00bb54246fb6320cd4668000037776a848df6c622b80001bbbb54246fb41969f7776a850246fb419a841200dde8aed5091becd4208
  | 8, 4 => 0x5dae750a048df6833546eeed509348df68335082401bbcb5daa0fb419a80d000ddddaa1238cbed066a8006ef215091bed066a22c0037776adc8df6833e1aa001bbbb54246fb5ba0cd5000ddddaa1237da0cd4628005daa1237da0cd4660340037776a848df67c35082001bbbb54246fb419588b1bbcb5daa1237da0cd4309dde22ed5091bed066a1848037776a848df6833e0c2001bbbb54281237d9a841000bb54247207da0cd4568005daa123903ed066a1040000176a83ed066a33019c01bba848df6c6419a8031bbbb54263237da0cd4309dde8aed5091bed067c3548037776a850246fb418c2001bbbb54246fb418c0551bbbb54246fb6320cd456900002ed5091becd4200fbeeeed5091bed067c35116777a2bb54281237da0cd53bbbb54246fb6320cd4209005daa1237da0cd4661840037776a848d8c98419aa377b1bb54246fb6320cd5200ddddaa1237daa5066a8
  | 8, 5 => 0x2ed5091c81f66a103eeeed5091bed1083350c240176a848df6c661a0cd51bbcb5daa13191bed066a900002ed5091c81f683183eeeed5091bed066a1001a40000ddd41f6833501802fbbce5daa1237da0cf86a9ddddaa1237dac1067c3548037776a848df6833518e001bbbb54246fb631a841000ddddaa1407da0cf86a8006eeed507da0cd4560340037776a848df683180b2001bbbb54246fb6320c61000ddddaa0fb419a840068005daa123903ed066a22c6eeed5096c8df68335116401bba848df683350c003000bb54263237da0cd4668dde8aed5091bed8c833548037776a848df684419aa00000ddddaa12376a0cd4fbbcb5daa1237da0cd4069ddddaa1237da0cd456184eeeed5091bed066a18082401bbbb5425afb419a88b1bbbb54246fb6320cd4459005dae75091bed067c3546eeed5091bed067c3510e777b1bb54246fb419a8613bbbb54246fb5ba0cd4569
  | 8, 6 => 0x37776a83ecd420033eef4576a848df6833501a40000ddddaa1234c20cd4e00ddddaa1237da0d026a8ddddaa14091bed8c8335480001bbbb541f68318019c01bbd8ddaa0fb419a8ad1bbbb54246fb419a88a069006eeed5091bed067d3540037776a848df66a18082001bba84c646fb419a803000dde8aed507da0cd4068006eeed5091bed8c6a22c0037776a848df6833516a37796bb54246fb419a8ad3bbbb54246fb419a8401a9dde5aed5091bed066a10480001b1b9d4246fb419a9c01bbbb541f683351140d000ddddaa12691becd4208006eeed5091bed066a0d46eeed5098c8df68335082777a2bb54246fb419a861200bb54246fb419a8cc568006eef376a83ed066a0346eeed5091bed066a228c2401bbbb54262fb419a8ad000bb54246fb419a8cc208005dae75091bed8c833540000196b9d4246fb419a9c01bba848df68335018031bbbb54246fb419f0d4289
  | 8, 7 => 0x6ef6376a848df6833508277776a848df6c6419f0d5200ddddaa1237da0cd4178
  | 9, 0 => 0xddddaa1237da0cd4568ddddaa1237da0cd4208ddec6ed5091bed066a8dde5aed5091bed066a8ddddaa13191bed066a8005daa1237da0cd4667ddddaa1237da0cd4068006eeed507da0cd4067ddddaa1237da0cd4308005daa123903ed066a7ddddaa1237db19066a8ddddaa1237da0cf86a8ddddaa14091bed066a8005dae75091bed066a7006eeed5091becd4207006eeed5091bed06307dde8aed5091bed066a8ddddaa1237da0cd4458006eea1237da0cd4017
  | 10, 0 => 0x6eeed5091bed066a7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xec419d8ae8d13771d069494ca2e0872a8676ec605f0892c44c08605a42ca70133a282cac3804a9073717a7053562068f
  | 4, 0 => 0xe9cc2fd8e3e8231ce3adfe34e0c31ef2df29f245deab4aaade456238d43100fad407e989d382daffd2a6a3ebc75c5bfac7334489c679224fc250cd4cbd67f2fcb717483eb56963adb2019aceb0709994a9f98da29fbab2169d01ed409a221c7a96d37a4794a916a690c3b5068b71f9918b16b0f1871a7a4e7fda8c207d3aba197c69d67b7bbbfb9c69dbc7ee67b36e8b6665d33c6007f44f5fcac4965be8848d56c10b06450bf96a44a9acba41950d52417c8b2140bfaf3c37e50c0935f5cc422e1ee6b42d3d068c2cc7040d29df36c228ae9708263ef5111ec0ac371a3d21001761615b16915abd142e64351043d1a70fc30b2a0a02e96b03b7bbf2024e3087
  | 4, 1 => 0xf9fad8fff6880358f527047ef41162c0f3094c10f24c3541f15eeac8f0df4591ecf4e77d
  | 5, 0 => 0x208bd11d2000a52e1f2e3bbc1ea15d991e3b44001e22c1cf1da552f21da440b01d6a29821cc719611b56089f1a6523aa187c9d5f186c8dc61755da931716f23216611877158ed60d151aaf6b14956f601470ef08145e38a3144d592f14451a021434d6fe140c009f139a9a31135585e81335a59713121b8a12bac402129c02f012331efe1232d2f4111ca8b30f6173b50edd8d870ec259da0de7814e0c64d95e0c3c00720bd302520b2d925a0b2d3d6b0af1473b0ac1d9630a6558c009443e7f0882f2af085cc2cf084f7e3b081e076405d07e9f05b7fc6e05a597a2054fd01904fd3825037a6a1303188dd302a9e7e8025a3f2d021da462021c692600204c14
  | 5, 1 => 0x4ab14516477a50834678c3884644f5ff462d5f5f45f7a8ff45750a21451602604428546a428a087441e48e1f41457eb240c1a30c40254aef401cb2e93ff76ce93f33442d3dc4dc533d7b41913b87ffd33aa5ab8339a9d33538f31c0f37a96eae36d1b51636abe175361adcdf35ad54e032f1db3d32acc6f731e6384c31e16bb23112d15d2eb034342df369272d8ca4352d60761d2abd13a12a78e5b029c39a6229903042298397c4280608a727e352b627dcb93027ad292b27a42f24276a620a2676e64d261d8f182611b65a25af965d2578ceee24ff7dcb24cca08823859727236e3b442335bd772310781e22706b62213e52cf21096101209cc3dc209b83e1
  | 5, 2 => 0x7247413f723eb8d071a7ec137130266371278e5d6ff942e06fa484c46e4e7a436e368ef86e22206a6dd566346dbc59766d25b3fb6b663fd56b487fcb699bdf726932c7bf687eaf6867e0b5f16757a601675292e56587c59b6581f5af64d34713645b126562e4564961bb099261939b0261630b2760f7cf5d60e7b4766044b6925f71a5955f20a59b5f1d92655f0961125d2799525cf0a1ce5be39ecb5bc9f0fc5acf448b5a9db2b658e2608f58cd39925862324a57145d0656e2cbb9566bc887561f4bf3555e0599552c1b4a54385f745397fd6c536bd04d523ccf9151eaa7604ff78f684f587dec4e7447794d6833814d2f65324cc96e464c657c2e4baef516
  | 5, 3 => 0x95475f0e952edcdd9505bf0993572b9492fda11b918670d9917dec8a916aa24c9131448b9008b6bb8f83cf228f69eb518f2541658ed39c3f8e5d2da28e3348358e268f7e8d47afb68cda67478c3db0f88b7afae48a2ec3c68a0e720789bfffd9899a3b9289600fa38952f63888844dd9884396658835e4b485ca744885a5850183b638a182e920d282b75bdc826ac75a81adb08b80ef17198081133780625f9c804abaaa8040c0db7f5057957f0f6eee7e0040987d72f8807b9cc6c97af0aed87a313c2779b2b0c978feccfe77cb6f3a77ca9c6376dc462d75fc8d1075652e8774b4b99973cbe03473499e667331317a731a9f9c72aee4e0728d30687279aebd
  | 5, 4 => 0xb97b7dbfb851fe35b783f7d6b6ce1590b6a212c0b62036fab5a0705bb565a72cb3eaf804b257830bb1061089b0f5f8bab0d737a8b0ae6a80afcc6e5faea22647ae88f58fac43d23fac20d126ab8cad36ab46a946aa32f2c6a9e99f41a9e5d65ca94b91faa92ed1e8a8fdedbaa85f18d9a775c595a7613308a74ff620a6f976cea6e94cd7a6d333e5a51e70a3a42153baa40292a8a26a8b43a25b1df3a2555850a193bc48a0b6456a9f7853b69f6f2d3f9f6dc7e39e28e9c19d1e05329c3e90519b83544d9b817e839b451ca09b1cd6fd9acca7c699dff6e699afedb398d39b04987d1e0e986c7247981a858896e95ae596d25c7b962105e095ebe5e39558f2d9
  | 5, 5 => 0xdcecc042dc61368ddc381f1cdbfe73b3dbb7762ada8a6423da3c3586d96945a9d94e2de7d94484bfd869d582d6484e3cd6438442d6152e40d5de0af8d4cd8b29d4b69f3dd4a4a4a5d49e1d0cd3b0a310d2696691d0fb7f05d0bc5f21d0b974a2d035bea5cf81d624cf6e4d58ce999b32ce6c3a3acd4225f8ccb58882cc1ac704cbfa8a8ccbce6836cb787840caf871c2cac0f135ca20be37c9d7427cc9642b84c9639841c93ba638c9175e2dc83350e3c81aceb2c557478cc42f1613c3ece7e9c384a66fc1c74364c15a8fb8bfa22b24bf7a352dbf63c028bf2c280bbed6e7e4be7835e2be157ed6bc56cf44bb2705e2bb2594d3baa9d442ba3c28b6ba2383c8
  | 5, 6 => 0xffdcb407ff1c2658ff1b6533fdc884b2fcf3dc02fc6f997ffc46c959fb681029fadcfeb0fa8ce148f9da2827f9cb83a0f71dbe21f6ce8670f668a7f8f65393d9f64118f8f5c74e86f5630a67f547c426f4a6fd3ff47de5cef402c9ebf3cabe1ff319f086f25c1f18f2259432f1db40baf1cd264cf15de6cef148ab91f0d49ae3f0895970ef637633ed1b10caeb49ffd7e911080be88aac7ce816bc3de6e7d5e0e6e6b012e6454b86e562d66ce53dd92ae4f8c911e4b0b0a4e40102a7e3182942e2e14315e2c6c991e1e84ac6e161a462e130ae77e10919e4df00ba59ddbcf464
  | 6, 0 => 0x101c598a0f90707b0f687b6f0f2972dc0f261ea90ebebb0c0eb4559b0e9025600e8cb9430e84213d0d910d0f0d80f89f0d57725c0d4eda560d44874e0c9ac6eb0c78f03a0c1d6d680c1831940c0612ff0bded9410bd96a650b25869a0aec2e4e0ac5508a09e519cf098704500968be1a09492c3708f863c708da09b708ce56e008cdc4bb081141890810215407b673560796fce9072e5023071b9cac06fc840606a43c310680edf20662c161063dc17705fbe97e05e452de05ca1e3005b40bc005aec25304fd57c204f7a88b0451b84e044fe02704492048038e258703014cc802ef2e2002727bce022bec0601a0341a00b4cd36008ab0ea0048da0600034b1e
  | 6, 1 => 0x21119c482109fc4a20f4f93720df67d420a67fbb209577a320872ffa207e361e20313e681f9e30911ef1c60b1eecb4321ec336641e86bcaf1e12be561da559c01d1e9dd31ce595c41cde8cd11c789bde1c5510721c33b3931bd81ee91b9f2c421b210f611afaa9b21af34cd21aa64c2e1a7a2e201a6523aa1a1d49a2199cdbd3196965d7193f101118b986eb18697a261831575b17e4962917ab16dd174e0e7216ff4e9b165d051416540d29164f301e15dcf23d15659ad615208bea1507004b14bddc6814bae8b414ac645314a266831360abad12f1e01b12ecca4a12b66e7212890fa8125edd80120cae0f11f20fa4119be6081181e7f811747412114ffd10
  | 6, 2 => 0x3089adfe303cac1d302315f02ff4384d2ff42e7e2fb1f3292f9f6c752f94d7322f8bf3082f2aaee42e9cd9b32e74c15e2e47f0c02e3e68e82da1ab682c69bd342bb71ba32b8fe8cf2b8f07a62b65f30a2b1baea52b1bab6b2afc35242a407c8a2a2d2b412a0e6a2f29f4842e29ba3ac429a44ce02989c57c29452b0b291168fd28f1943e2854167b2815b09d27b9cb6627b086722797a9702793626d275551d82723134726f03197261b92a725a52c2425570c4a250a7aa824ead63724e2859c246dc96a2449e1d224245efb2420d17a2418397423ad2a75235dcc2322d38b9a22be917b225609e42240d342222f70572229cb37220fba5a214e273a211fd069
  | 6, 3 => 0x4264c95641b8fe5541231fdd411f8cc440ffa75240fe518f40c8dfe3402b5d143f938eb73eeadf3a3e4817f23d7d9c223d09ae523ceaed403cc7d2323cae0d323c9b4e723c8862c33c5063d33badcdcf3b0cd3953a9fb2983a9f0db63a2bf91539f6138d396541cc3959d7c23939d9603917107338f9ed8138df77d1383068f237fe333b37a04cf73795ba38372b1ec8371683df371640d536e742de367b640436482445360c74d13590abb0356e1a903535a5a634b0d3673481d78f346bad183410967633d39b4b334913e7330f43ee32bee9b732a91b4331f109b231eed11431d251f8319d34373198c90f3159d089314510b13136c7c830de35f330c32f21
  | 6, 4 => 0x50364aa14faa86164f78670d4f55e68c4f3367164f1c07ba4f0cbf204ee1d6fe4e9d0af74dfcec444debc2ae4dd65d114dcdc50b4d668d434cd73e254c8a2a074c8957c84c62e2524c50e2de4be7b5084bdc3c7c4b9376ba4b78815e4b04b0694aff5c6f4a88812c4a7bc31e4a3497c64a18beec4a0dfd1c49f6e97149e5b745496ff372495b361749441b5347e06d7a47df978747d2f55047d15459479764d5476f27ea474ff05d471e640f46a436ed464c26df45cd0eed458167c745664c9b454ddea84542095144f8071a44dc8747447f4d91441f040c43f9390f43f0d4a343cb5d2943abb9bc437b0553432cca254329ea87431c27ed42c5b6cc42bd1ec6
  | 6, 5 => 0x5c77c2bf5bfdfc185bc0cc055b1ba7c85afa4c205ac8c3465abf74665aa6c18f5a8f2d5d5a7dede55a66d3725a57b5ea5a404c6b5a1adcf35a161de059686a9158b040245896321a58809f1e5878d977582eba965812bbb357a2c54f579054725778d0bb5778bdd25758d6ba56f904ec56d38cbb566c4751564c9359564ab87455fbd4fb558593715563319f552c6a30551d6b965514d390550f3d4c54fe528d54e5d05c54e465ff54e115245479704c5456817a5431e29c542b49d553e857e0536a18db529bc71852817689527be48351f18bbd51bcd2355170a9625168115c5155d49651484414514522fb510198ca50bcfc4350a98f03509b629850529e4c
  | 6, 6 => 0x6c160b256b8737786b3c6eeb6b2bd7eb6b0e68936ac0d4c96a37526f69efb53769eb3f2569c5fad3699340ba698ae9ad695b51cb69187aca68ff9ce368f9eaae68eb0fc8687c11536867b46368065bb567fb720967f04cc867edd98467e8e47167592c9b675292e56736dc626701699e66dba8c26693eba965da75f7658b777d6558e7b3652898fc64b93d5c6433e0ad642d7bba6419d93163d3b5fd63aecd626399440563964b316372d373635f6db262f0162562b47800620065f361f7cded61f005a861cae1db6160a6e260c66c9f607e05245ff5cd4b5faabccf5f98b0d35f931fdc5ee3516e5e6b2d955e54565e5d62ad6f5cb03f6b5c85bd6f5c78de34
  | 6, 7 => 0x806ab2d27ed6411b7eb4c47d7e6dd01d7e4298047e203ca97df5c4e57dcea2787d4edb4a7c60c4837c211d107c1917707bfc15c77bef80287ba534647b655dc37ac462517a84bfb879ddd0dd79d821a679b41243799507fe7942e599792a6368782e822d77dec22377c30dab7722e07b76fef1917681d3a87667e5ba7659063f75ec8f09758d1e2a75540a20743651b073a1eb8372b2cbd67260a3a572447b8572315252721e9e9e71f3523e71d7c87071b2fb8a70c665d070b4624070a85afd6f895d626f26db906ed908156e95cccb6e72f7c56e5d8e1c6e40a7b26e2a4a516e01731e6dfaa94b6dde2fc66dd433e46d3f65b56d1ccf7c6c9c8ffe6c838a09
  | 6, 8 => 0x91137cf290f3f1e390ce4938907352a090427a8c901590cb90156ded8fbf55f78f8308a88f68a72d8f3630398f2540d78f1da6b88eb68bc18e8460238e3255bb8e0ccb5e8d9ddedd8d8828888d33adbb8d29fffc8d13d7e28d0de8d18cf3b12c8cd1ccb88ca582ae8c8ba0cd8c5e99668c4b40378c3c59a68c37e4338b7740388af3a76c8ae6b7df8ac98b738ab64e7089d13958899e3d358959d6a489389b6f890c172a8858288a86fa9ba086b85fb7867f396b8669acfe8622683285d5089685a539ee855799b984fcd2a584ada3468482d8b4840881238390b0c983471d75831f6b8f82dddbb482622c9181edb91b81d9076c81c38a9e819c6831815db0bb
  | 6, 9 => 0xa36b1d32a366c798a26e786fa22d49ffa21c3f4ca1fd7e3aa1f25412a1ed45bea1778eeea1331323a0ea8a04a04beae8a03d4c559fdcae3f9f9f9cae9f7526129f5cfd689f23cd759ef05c2a9eb4bf7b9e79fc6d9dd5bbac9d89286c9d6a2d219d4b323d9cce44619c93faf79c6cae259c475eac9c24d9c49c2483fe9c206bdb9bb567329b8b8e7d9b2e73c99b2dd6ae9afa73679ae2710a9aa80d0099c83e7298e66301989a96dc9857e5e197cf48ba9672895596178a849600498495cc21bf9557314894e8afe893fb1e9a93f3966393b2cb3e93a72dbf92fd3c7892c6b7f192be1feb92837e12926987b792313351921969bc91724d00914c9e05913cd9a8
  | 6, 10 => 0xb4b7e5acb49724feb47407d2b45fe4bab443ba77b4146887b3caef96b3b9bd6ab3739d60b369d3e3b325ec7eb3228ea5b2cfb68eb28441a6b2207429b0c7ef03b0a7e0dbafdfe796afc8d5aeafbd0213afb8d00fafb0537daf41ac27af2a2406af21e4cdad90c5b1ad7590c9ad5170b7ad43426dac863826ac21b9a7ab53f3a9aaf392e9aadd940aaad257b4aa98d1b6aa35fc1ea9c8f27da8dfcdfba8051ca9a7855e48a77cb200a756dc5ca7164634a709e01ea697a8a4a67edbfba67a3b50a657b98ea60a6232a5bc6a56a55608dca514fe0fa51010cea4e0d9baa4c473ffa46ec5e4a416510ea41087fba3b7f626a3b01837a3a6954ca38e7b03a3708129
  | 6, 11 => 0xc6bdc0eac6304547c535f4c4c4cb34dbc4ca31dfc4a42e33c4a32d70c38e1404c2a4e9d8c26a383fc23c903dc20ec11bc20e4241c1b1cfbac1a4bd8bc17d2f79c0d6edd0c09fe983c06d9d16c04e7bc0c0404d76bfe52984bfcb4db3bfbc51fdbf968d13bf283c89bed258b2be506c8dbded783fbdda2ac0bdc0ed72bd79c1e0bd62ebeabd60e9d6bd2a1be0bcec1c5cbce3cd3dbcb48c96bc564eadbc363207bc31ec7fbc16c39abbfdbcd8ba8222f3ba5ae3e7ba35859eba346b14b9b069c8b9911ba6b9262e4db8ab0ce8b85dacd8b781bb39b77e7944b77602f7b7431ddcb7268b4cb6ff45adb69cb6c2b68579efb6649431b5f906e8b54c8783b5140b13
  | 6, 12 => 0xd4b0c210d490280ed44c62dfd44be4ded42b44bed3e11095d3d9e86ad3d37a3dd3c10d16d3bb0c1ed32f0b28d29dbd3cd27ed605d26ce00fd12ba0f1d0b35c69d0a14520cfb48a42cf82a66ccf4fc9eacf123507cef6bd7cce817768cdf567fbcdab3df5cda8c73dcd9e74cdcd82d387cd3c19b5cd31761dccb9ce84ccaf5559cc950bf2cc87b5bacc40f607cc0cc5d1cbf62aedcbdbe960cbc24c4fcb64fd29cb27ac7acb1f1474caef6f1fcaed4defcae430eaca734719ca5184b5c9f65286c9c18e3fc99b6ea0c964bda9c944f9c3c93ad614c8c67202c87ea40ec841967bc81acaefc7d4fae3c79d3f08c77f94f8c76feab8c75c5d9ec756269bc70ec219
  | 6, 13 => 0xe2f4a14de2b623e2e2ab804ae26ea753e26644aee24bce50e23d3fa9e207bd94e19cf123e19946d9e177d25be1317bd4e11a8763e0e12135e0d2f2ebe0b9abcbe089c56ce07ffae1e02033cfdfda9ac1dfa3d352dfa22450df6f47bcdf17cb8adeb1b66cde8428f3de6b62c8de55c189de51d464de44c4baddde3721ddd5aeb2dd7decdddd5c8a6edd175459dd0798a6dcd030c8dcaaa0addbf2a4c3daf23c19daea9c90daca0cfbda965c70d99ce351d99a12b0d94a4139d9335203d8e26d2ad8861428d88093d9d86be14ad865f438d84be5f1d7fe5076d7a6e039d733754bd7025ad3d696333fd68575b8d5df2cf8d5dba371d5ca2dbdd5c885edd5107510
  | 6, 14 => 0xf17adea6f1413d9ef12c8cc0f11d470af0d04c9ef0abbaeaf085ad7fef4e0e4def4df275ef175b6aeeeab952eeb56acaedcebf2aedc41b92ed87429bed46f6eeed40e0feecb79110ec5a453cec198defec0a6a86eb485ed5eb3dd5c1eb1969baead56de9eab2a6c1ea8a7f3dea866bccea049d02e9efc3f8e99e028ce9394f77e8e80de6e89236ede84dad35e846058fe80d2fa4e7e8cc10e7d049dfe7af6ff2e79a4635e796ed06e7711cd6e7543f97e6837340e6725d7de64ffbc2e63b2eade62dd9cce627cfd9e61412d1e5f90506e5e22770e5cd43d1e5cb2473e5a6deebe5773ccfe53a63d8e4d987cfe474872de3d715eae3a52ad9e316ebbee2fcddb4
  | 6, 15 => 0xffdc3e6effd3a668ffbb89c8ffb96369ffa40256febc6c6ffe77fb2efe15e29efe034a8ffde4897dfd571176fc854a38fc1aee52fbfdddecfb4a2619fb030810faf5b934fac7bb1ffabe8b86faa24f5dfa5e3669f9f88efaf9d45979f9d29a09f9b07b3ff99bcc3bf98b678df960c6b4f8e071dbf890f5ebf7e02ab2f7d692d8f776a5fcf74393faf72cd275f7259bf9f6e38a61f6b98087f6a6f11df689e4ccf64ac10af5a31a85f54b465df4f8e407f48c5e49f4879c46f451eabff44e18e3f44b2065f445d33ff3cfaf29f3bf60b0f3bc8daff366487df300b5c4f28f7351f22a24c2f19b0ab9f1985f31
  | 7, 0 => 0x183b10cd1783e52116370e8215e0100e15c142a21595c2b2156a3fbe153f1a5715061590143c75ff140f0ed4135de8db12b0e1e2122ceb0d122707a911f0daeb11bb4a3b1153d7dd1124a38e11205588104452cf0fe0a3c90f8420790f3d26b50f0106580eca37970e00e0d10de116c00d8be33f0d65140a0d6481e50d1c33200ce56e3c0ccaef9b0bf1d0510bd12fdb0bbe5b1a0b0c7ae60aee276e0a057bbf09ab27d408c3dbf7089fd9b4089f95160828d4000766d1f2075e39ec075a7b7b06d1bb8e069875500620c616061fea2b059437fd057c9398043d4e1202ef2e2002e0ba900228c48d020bae4a019680780185cb270110de3900ffc1b1001a9246
  | 7, 1 => 0x348fba6c34850440345ab6b3344342de3431b53533848e783332b06731ea7057319b8e583138902330b5abcb2ff301122f60bc212e8395232e7007b12e4bc83a2e2172702d6e644c2d4b9b0e2cf8d4fa2caacfe72c071b9c2bfe83962bc2ab242bb71ba32ba6a5182b8a005e2b69301f2a4aaf3a2a03ea61296416812941aa55283c2560279264fd272bbf1d270e2a5826f6ea3726b93b782646a7832578339224dc62a724d9b04e24c0de43245e6b93237aeafe23652a65235b20ed230e3e0720a08d6f1fb7cc8b1e8bdee31e594e301e50098b1d18f0491bda004b1b643f671b536f0a1a94425019a8606d197224aa1907dc8419048e301869384d184c8f1d
  | 7, 2 => 0x4942c6ac48cecad5486f84c24803191947f2a15e475eb21f4728801847047aea46dff9c4465ee604460f8d5f45908d7f4529acd34515633a43f913dc43f07bd643922edc42712677417095bb40ebbff840a71d3f409ede064081ec1240609e8540551eb93fbbdd2b3f861ded3f657d773f352b7e3eea1cbf3ea3b0213e95c4e53e26b45e3e22da833df9efbe3db62f8d3d7d9c223d60212f3c2189743bce47133ba658743b2ae3123acdbf9a3aa231613aa148663965b23c39443e61393ba65b3939e7cc391a5cbd38a753a03800f4be37e605ea37a97382377f3dd7375ae47736a904433642ce77362d5bd2361792c835b5349f350c99a434cbeafb34c74b66
  | 7, 3 => 0x59bc7cd5595aeaaa58c871705856fee3583aa1e6579fa98e577af2305725804e5708ed1a564df06a550aa78c54af35ab548d78cd5417208853cbd4b653a051c25359e034530297df529562f85294fadf5264cd595227c60d51e30b9951cb74f951bd46af51765934515778a65108d32750b2a862507ba6e750361bf2500979c94fabc9224f5fcdb84f51cbd34f12d5f84ea3e18d4e8ec8b74e30f31c4e02c3b34dfa2bad4dc659984d9d063d4d818a6e4d256f7e4d00499b4caf83244ca07d654c58b12e4c36f2d54c29766b4c05e5144bba6bb84b8d32724b7424654aa7a9cc4aa6e8144a8466744a3943fd4a18beec4a01284c49bd4d0b497c034549528362
  | 7, 4 => 0x70ac46e6707c7b257054cce270250cb87020825b6f82c8786f6ea2276f5099bd6efde6bd6e93b71c6de310566d70d98a6d52ecea6cc9984a6cb9a7276c61634d6c5db14d6c03ff156bc7fa976bb47ede6b9ba2696b315bec6a282a9e6a1cf36b69e5efb76987dcfe68a692b166f6cb4966b0a071669ade206692461a668059686613e31965cdf3eb6525ff0364f549d6647cb987645c9ce1644d32dc6405c72163fd87e863e121ac6391142061b0fd0260fb623f60a002b260098afc5fcf36045fadfacf5f9ad7135f756e6e5f5663135f25b0875ec3219c5e4b8a895d469c8e5d39701f5d364f065d0f280c5c8c8ea35c864f945c59d6065c4490c359cfd407
  | 7, 5 => 0x89610c0d89538c1188f1a7ad88a38ae88811ec4987c88f2a87aa74a78796606f875689ce86b604f58672fb6a86016f3885f92fff85869fce855d574d85160bc8843b20bd83d58b4783d569f782b4f54b8259135681cf9069816aaaad7e6926327dea766a7dc8f47b7d4e3ecd7cedbf047c84e8077c31c9b67bdb27a47b9d69ad7b8112ca7b7ad1117b7598db7b20331b7b02a50c78d890907888828677ce6dc9778d617876ec27657607700f757c15b8752d60ab752a1edb751bf0917509b92374fb0b61745b97b473ebb11a73d981e473bc41e37328086d72cbac767299b1f37297e21c7267880271ee21b971bb1f4071536bb0714ad3aa7142e9e670b34294
  | 7, 6 => 0x9f2269149ecd5bf79eaf4bf69e9989a59e98e7899e982bea9e63c0919e3f87c59dba002e9d3dca109d178d7c9be5cb8a9b72c6079b27209e9b25831e9aefa05999b78c50991b27fb9902a5ca98fe7ecb984db45898034cd497f28ed997c2bb1497b3d94f97af0d4b97a174c69798dcc09786fdd39725c6f29724bfb096f28bd796dde1ff968e6b6396628b4e94caaeb994299f2a932a879192fbd8c392ba77ca91c7b7a691b4247e916889e290edc85690339a7e8fad9f5f8f73a5b98f0bc9108ec773e78e028cb38dddbd3a8da73fa48cff34a78cd9f3918c1f48968bd318418b66b5888adda8ce8a8caf888a3bf71889ec182b899e3d35896a4d968966d5fc
  | 7, 7 => 0xba75dbadba3318e9b9ef58b8b9994a5ab933d3ddb92b8342b8fa71a1b8f1fb70b8cc834db869d37eb7bec0f1b7938941b7640c3db6bf05e7b6a98743b588a3d8b562652db55eac2db50ab7dab504cc7bb43e9c6eb43a1de9b43673f6b20bb068b1679b79b1527e43b1007491b0b876d1b038c0ddaface793af7df278ae61c3a2ae1dc5ceadd1d79fad47c8fdaba31b6aaa77fd93aa4c3eebaa26e978aa1605baa9521735a93f0a67a8ddfeaaa883beb0a8000f10a7dfce43a77cba88a64051cca636c8d4a629b569a60af457a5e038d3a57d7c50a4bdf210a42cdaaca40d109ba32bdd2ea32972eaa2c738a1a263b560a181d8fda0791c289f52c52e9f4d7df0
  | 7, 8 => 0xcf35a9ffcef3967bceadde0acea4c281cdcb96fecc8be1b3cc6f451dcc5b6b4bcb526b92cac74a1fca6f3cb9c9463b43c9306724c9099aaec9007beac894de74c79ce800c6c1fcf5c61896e8c5a1a5d9c5368abac507f400c4e4c229c4adb45ec48bbd94c4441e8ac4395fc9c3fe89c3c3db4fa5c36bca4dc3058ccfc2e4fa1dc27a6b5cc271bb2dc25ff97cc2463839c22a2a85c1ffc6abc18e2560c180f680c16982abc11ce4a0c039d04abfaeaed7bef66606be7edff3be681f3bbe5764c5be24cf52bdae83cfbd5e3df5bd40faf0bd0b1536bd09f73cbd027d30bd00bea1bccfb25dbcc18413bcbb153dbc449e1abba63012bba4700ebba3d2f3badcd94c
  | 7, 9 => 0xe8a5747fe89a8c78e82373b6e7d4cb94e6ca742fe6ab3c5de5eb8390e59ed23ce4d82c03e3743037e31ae61de2c21c34e262ecb0e1bb59c8e1807c6ce10d7363e105e2abe0fd4aa5e0b649bbe06ded2be05b43b1e0233c2cdfd23ca0dfc4a648df8210aededdbf48dec668d2de14889edd8d91a0dd838ff4dd03dc07dcce3deedca48874dc0178bbdb92a115db8f8c3edb6f7ec1db5f8d9edace7c2cd9e8f72dd9d5c2f1d9c67952d95d32a2d7ddf75dd7d85e03d7b3785ad726f30fd683c65cd5d8fcd0d5612559d4ea0417d490280ed43823e3d3c9ec50d3421645d3229ffed2e2a991d2caaf44cffdc9aacfd6f14ccfa0204bcf55d13bcf540947cf41068a
  | 7, 10 => 0xffbe21e9ff9f3b95ff2b1764fee709f0fe84e19ffdadf114fd704670fd529187fc76d98afc4f595bfb7fda08fb770cf4fb400940faa24f5dfa78feb8fa520e86f92803a4f8e1dd8ff8dbf07df7d692d8f77cceacf7280d74f72385faf623571ef5b58256f509c0bbf48362f8f457c975f40796f4f3bbf23ff39ac723f36248e1f3499f4df2758e68f2462d75f2143535f2053edcf1bcef0ef024da45efd579e7ef7b55b3ef6cb9c1ef3e2a81ed1490e1ecb7bec1eca0fd3cec79ea45ec5ca9ddebb9d2e0ea5c8ed3ea11b4fce9ea7e4be9c5e798e8c15cd3
  | 8, 0 => 0x42ba19c741015d393e9dade73e3190923c3cbf563c0c633c3b66303d38dcd09237b3d72f35f247c434b0a7fc33e7513631695f9d31608b2230c4797b2fe0b9ca2ece410b2e9f1a022e76dd162d6425a12c91b97a28b524ff277385372625bb48260a344225998c7824e0833a24bd5bfd242c3cd821d7fc3b1f4f14e61eb12ddc1e32c8bd1d068fc41bc10fb61b4f4f561b184ba21866b64a17b57c1f17004fd6149a3047125528501211f2210e4fb8b50e01e1400cc3937f0cc041780c5049be0b2993850a82176e0a3be3dd08d6a123084ac7d9079868f0077106130414db5503e47f3b023b2f12014df15e011295f000de250d00d58d0700bc7601007a2d7a
  | 8, 1 => 0x8ca1daac8c91e9898c02962a888972e9864bd7ce8514c8338454fbe9834016be81893f64811e8cb67efdf2e97dac4b4b7cf59f2c7af43a037a22df9379061ea476c3ecaf73a417187378942473322296714f526b705ab8816fb87c676f1918b96e0f76f86d257f696cd88bfd6cacef1a6c0f35376b6574d467624c8066c6fe03663728666568cfe164b99d7b607c86715fe79b045fab27c35f9b69385f941f8d5bfde45e5b7e9ad659ffe03c59b785a35950f1a659122a2e54d0b2f854b93f2353e07d86533f63ac5200b96a4fcb43744f66692a4c59d2854b1832bd4ab0cd164a86f0f049f2fa0248bed9b248b8297248b221a545fbdd3f44e8257942e68069
  | 8, 2 => 0xd6641e43d32d3fffd17670d6d127b6c5d019a6b1cf7084efce6ba23ace62e738ce4d24e7ccf977facb35c262c8b6410cc5c03c17c4f802ddc4eb4ad0c47e9c4fc2dc83ecc2bcb9dbc26484bcc0285a94bed9bcd6be17ca27bba17da0ba0ef1d9b9b91e99b8777ed1b7cad13bb7ae280bb75e0fe9b5b50a7ab5303672b1de8627afa743b0af74ec45af1d0939ae5a6d11acb235f3abab5aa3aa14397aa9482536a90f95a8a740fcbaa4ee4e2aa315ebbba1f99f92a0f685289f8a30819f7dda0a9e3c3a429e1dad089cfae44c9c2d8d1f9ae4f72e993fb8ef97fa38e1944f7e299425c85f93b96263932e2af5930dde6192168f8a8ff8c4bd8fc696028f46e489
  | 8, 3 => 0xff8bf32eff53bb8dfd5bd256fca68050fb3c6364f9357504f7aafeebf79cef54f65c08bef5dbaa56f410ce99f2a2f1a6f09f62d2f0764fc6f04a7ac4efd60c0cef2c4ba9eeb3483fedfdd747ed71a877ed121a3ee91ee5f9e79cd046e7752a62e68949dbe4435d46ddb3ec0eddab8c32dd17c87bdcd90103dc724c46db52d591daf7cf87d95d8adad905b277
  | 9, 0 => 0xfd8c2e70fc4a8ea8f9034649e6e8fb92e0009cf6d5e99f61c8e7d80abdf5ef6ab1eed1ec97b38d5d8c85317c68906bd460d99f9b448f85d8347272a92e27fb1728166d1d20ead85206379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfaa4cd1df098a5f8eabc7359d0fb7f05a704e98388dd831f88295d536e242732512346c24f3aeac64d2a9b200ad37644
  | 5, 0 => 0x462a2b1444af158d417763c54035407f4014c5843e65417a3e32b1843ad3946139b52fc43986d9cb36b3eca63697c1fa356e1a9034b206923406e5cd32c5c47331d6718d311ef54730f622572ecbf9fc2e889cf32dae32982aa041b42a94b99829452b0b26037e822474179522836e20214736e121420a292030ebdc1ae61d951a92f2541949c53d1845d89017cb649d17ab61e716fdff9d16b94ec816a7267115d23b261490c7331473e7a410f8e9590ef5cd550e9edbb00e772a260e2bb7e90d1a1d7e0d02dbda0b8f99b90a51fab30a0f5feb099b19f606f1c57f06ef468706b3898905b3d32c046c04500422f1de01e6a91101dbbf7a00cd60ed0092d9a6
  | 5, 1 => 0x802d3ce37edebc2f7ec016b67eb50c0f7e70a0df7dd0cdc17d92d7927d549d547c7476f47c2904107c211d107b39a7367932648a78e6d21f7529b796750714437455b6a96fe1fe576f654c0d6ef085b66e1c1a436e17e6f66d937bb16d558e266cba35806cadc4336c6e1eb66b8737786b3b4cc16aeff54869d5b96a67adf79a67916fdf67632c806613e31965f8f72e65eacba862a113036033cbdf5ecb2f385e6457965d2738d95d07ee4059fbb79859ae56625973008658a06e77587b073157c3c4af5673d22f54746ece5433af6b53caae6b535ac6664feeab574e0ee1864d4dbc424d36da544c8793444c1bc8434a4432aa49ea4148469e4dd1465cf53f
  | 5, 2 => 0xc3c9e4bbc22298d4c11a9840c0fd0f43c05fa4d9babe73a1ba54db8db8cdb97db808284ab6b67ef0b5d27baab5cf70a2b4941b50b47abb42b376b07db3388168b2da5117b0b75624add52c3daba23b1fab30964daadf4c78aa3df7dba9e85991a9e1073ba915fdf4a9027f76a7a1e51da7020ed4a5922736a38e7b03a36520eda2843592a1920678a0e78ed8a0dd24eea0c7f6a99fde32689ecd5bf79e8f9e899cadb65c9be5cb8a9affe08599d01e9a99b7a846970005de96c17b55958c8d6695188b25950c2fcc94b6326f9107cf3a90a41a84906f9b278de7ce7b8d8ae7c28d3bfa8a8a9be1b3896b00438844110b8741601b862025c984583029833876ea
  | 5, 3 => 0xff95bb99ff3613f5fe81f903fe5dc5d0fdf6abf0fc8334e7fc8137bff9573150f7e5dfc7f5f763eaf5d7bc28f40f0b5cf2b0cd46f10a528defba8ce7efa5839fee04a16cedd7c0b2ed780842ebb3498debad3ff4eaa068a9e9f135e5e9435ea4e8e80de6e8c2a3cde7bb8945e5fecd65e2645d58e22dcb0ae1d97976e19aae9be0126b5cde749ffcde271b5add1cb50fdb3d5e89dac0cea2d92427e8d8c48bdbd81acb78d7a5293bd7942e4ad6613a5ad5bdb148d3afb3d5d1df8050d10fe609d0e1a118d0d3792bced5bc77cd5b804ccc330f08ca1db642c9e7ed0bc964bda9c8895359c7a0ea1dc716a680c6bb830ec63cc88bc5c780d2c4d40962
  | 6, 0 => 0xc0cd30a0bf95a900bf930db0bd1a5b30b83f60e0b337e3b0b2ae6350b1d113a0a726cd80a4c9eb90a01dee709e7d7fb095011e909437fc2089ecf7d08987df1087460f20867710908163e520807dcf607f05d1007751d87071a4e7a0710357e06fd896206e1509806c8b30b06bb142606b7d49c06ad0a8a068c6506067362c9065e785706369ddb052155a30514139904f6de8504a35b64047fe7b70479614c0441023303e1cf1f03ac7bcd038ace320347b48a03193bb502f1c97402ed0dd902d25e4a028ca357024e065f02456dbd023b2f120235748901a080580165b932010c547600e0bf4800de250d00d58d0700bc680f0092bcfa008daac900260cef
  | 6, 1 => 0x1933a8e418fc4ef718c24ac518ac485f18455ee817d02f6c1721233616ecb6fb16dcd03d16bb61a8168d34ae15e56f6615ddebd215cf6e3b15aded7d1579ba17155d295b14d75fc11494cdb314795a8a143c75ff1427a7ec14139a0013e6511313ceae7e13c88a4a13b753de13b5770d139de9d11384ca561311df8712dafe6b11de35f811c4d55e1167c2c011583d40110aa9ac10eabc3310e68f79105a485c0fb2c4980fa1ef290f21fb120f0106580ef04c040ea638db0e604fd20e6011890e5e6e0d0e4fbdac0e49300e0e0797b70de7ee610ddb5b4c0dc6b10e0d85a1c50d6d47520d57206e0d1112f90cd104d10c8bf1e50c7162280c64a4c40c1fffba
  | 6, 2 => 0x2a4aaf3a2a28e5ea2a27a5142a1e2e3f2a168c8529dbd1ac298da42d298529e228c57a8028b69b42288847d4287ef64028716df42868f7ee2849bee827a925c227433a5f27180a4c26efe67726a2350f266f3b9f264779b42646a7832633d0e726047a34253b981424e55a2324e0833a24ae8e842305187722d2d15122bcdc9a223eb6f021fbc780216dd25b203b7fc92030ebdc1fd755891fa5511f1f7b54b41f0e79bd1ef06e7e1eda36871ed839b31ea428901e6a7fd81e5bd3001e596fe01e1a88d21dc0cf431d3797631cd7ac401c7488231c0255d01befc3371ba0f1aa1b54d3561b39d3fc1ae3f0061a8ba0ee1a17e08a19fcf91c19620212195cfd57
  | 6, 3 => 0x376713fd36cfe3ed36a26fa9361f160d35b4ef06359d2eae3578dbd7356ccbbd352feadc34fd071b34f8136034ea59f3348b3901345e3eb0341126ab33e637d933d2e0d733bc239e339a37f0337bdfba32db200932ac70dc3283cc81324fe07c322623a33204ec0431cc2520317a474d30d43c2b30c34c3c30a3ba24302fa577302d090d301e0f67301c17872ffcc6842fca35fb2fb23be32fb1b5422fab66b62f1e74292efc744c2eadb3112e9fe0b52e9dfcb32e2172702e1635af2df43c502d13af252d0a9c992cc60aee2ca056832c868f912c6b5b302c4cecb12c4ca9ef2c0becc12b6249572b52daee2aea23b22ada05052aab460e2a7d555a2a71dc5e
  | 6, 4 => 0x45a9afa44571d01b453d2afd450bd1a044f5971544d8010a442c65394427434544257ec6441806e044075a2d43dcae5843d0fd92436c158e4335dd80433229c0431e632942c5656c42ba19c7425b312a424018c841c5b16d411fc77d411ea21e40fe034340f85ced40e7a80740a9d5ee3ff811d83fee07c83fd55ee13f98386c3f0945f73ec3bccd3e932fde3dc9ca063dc245813d668c8a3d5ff2c63d5deeb33d2f32293cf455363cb6771c3c81a9703c2189743b4aabf43b2018cf3b1780c93b12165e3af8fd843af451643a3e4b2b3a3d5c0b3a13011939fd99ce39e6e50139c64e5939bb59c438dcd09238d4915938d2e8ba389ac45a3805890837f4ee0e
  | 6, 5 => 0x52261ebe519e9b22518a4b6f5165c13d515ff7f1511311d250f5a56b509c4f8750451c395044a22650244ab34fff8f974fee39f84fe7957f4f4b12cc4f30a2284ee8365b4ee1a0614e7eb3974e7e30d04e5721354e54dc874df990ba4df316f04d38781e4d0d143b4cb5f39a4ca926d94c7b95294c56ed5d4c36f2d54be606b74bdfa8184b8d32724b7901414b32b1f34b0294114af014714ab247674ab0d3b44aad5cd04a7578f24a58d3ae4a17cf5749f2fa024944875c493ed9324924340348756c294770f75b4768db41474aaeba4748894b47423afe472c6e6c46f7353f46ed1d4b46e3c3654676462c462e59a8462dad084625c1a245cf646745c6cc61
  | 6, 6 => 0x60c85cf760aed5ff60ab3cc460917ac36088ee506088e2bd60731b10605b70a05ffc039e5fb667855fa2b0365f72f4995f1e15eb5ec17ecc5e9bff2f5e6d80955e4356655df151c35dceaa6d5d8c0e705cb644ad5c8791bd5c6787475b8200745acb8ec75a4c0c6059b06c8b59a5d30259949d125943c9f55928065f5923aba559122a2e58e8caba58d8f4125897053057cecf5257c3c4af57942e6f57846da5575f2ac85747b15b573afce8570a7eaf56c3b57a56a975bc56a718e85692a9da565afb74563d433a55ae8d8a5591bc3c55892436556395e6554b9aff5522c8ff551b402a5506a54654b4a03553e3ff8153c6c20252cf3727529b63a05299cc0e
  | 6, 7 => 0x6cc9984a6c811e296c1e4b176c0f35376bd18c5c6bb47ede6bae5add6b9539866b8542e46b7582b16b6574d46b3845b06b18687d6abc9ad46aa2ab926a41f3d16a4185146a2e6f876955479f69394d6e690407fb68ffe54c68f2748d6890992a6857c7fa6809fcd867b680da678feeda6767634d66df390466bb9061665976d56621ceba65a76c73655b1de7651d05e964e8dce364dcef93647cb987646d7d7d645c9ce16425d572640c923a63e5c37e63d148d563b4f0ba6367835c63485ac363211d2a62fc9aa062fa32c762e4a08862d73ce462b5ad4f62a0b8ab6252da3d623ae025622965b361ee84c86188df57612ae6d26120742660fc761360fb623f
  | 6, 8 => 0x7b70afe27b64d1f27b5b70a57b4261527b2a673a7b0a4a947afcdba67aefbbfc7a09130179941a697986cabd7972ccf1795a04f67918534f78e06c3978b5490e788cf4e87888828677edd3cc77d2428f778056e97759a7ea76cfc8ee76b3474776afe787768995e9764e2b64763df8a375eb585275bace0274eb7de974419373742512657420d232739be7fc738716f4731ec4547312b1ca72c688287299ba6c7299b1f37278fbc87272d5a2724f8c4c7209b22b72094e6471eb99b471b26c707187782071502878706aef1f701d9c926ff9a76d6fc14a6f6f82c8786f37b4bc6f0bc1d16ed08f646ea18d4e6e8d7e9e6e64406a6dd7c3236d4836df6cf70f5a
  | 6, 9 => 0x881c1ae587ecdfcf87a2356e8756b75c8723381686efc56086537a2c864b44aa862486bd8614dd3485c4580f85b3853f8586d199856d4056854a2b2885225ce78509811484dc37ae84b7f62b8454fbe984078c1983f21327838f4015837745fd830e130e829c9a338294022d8282f797825caddd82526658824dc06d820a841481c3e83a819563628192aef681893f648140b08481333106805af2698035a4f1802d0ceb8028f8067ff81f577f7534ac7f289bf47efdf2e97ef21b9a7eda2d2c7e99c12e7e383d267e01a5837e00c56f7dce0fec7d96327b7d95e3e37d6616b57d3d11077d2e5bb87cef16857ca3bb6a7c31674d7bdaa2c77bbf607f7b72253b
  | 6, 10 => 0x930f4ce193057b17925355bd921bfab29218d6d192089edd91cc916f91c47a68919baa36919a23989129d852909fef9b907b5f97905c30c2903ea03190339a7e8ff475c68fb1f6188f9f6e9c8f0f9e398f00d4ea8ef974b98ecaf9058eb279668eaa55178e7c1c1f8e5908108e244bfc8dacde508da02ef68d9067c18d0ce5598cd3b2178ca1daac8c97fff98c9192788c691c458c5afd628c06e5f88be474d88bca46878b8073508b537a7b8b41d8808af939408af0aadf8af03bec8abec27a8a8e9ddc8a8caf888a7084728a48659c89dfba7389c6772e89bf03d289b728fe89534c1789475fa68932cf7388c639b28895f028887ec20d884c5fc48830cba5
  | 6, 11 => 0x9f889a309f3e0b5b9f2730109f03f1019ec45cfe9ea691319ea5eb849e98e2ee9e5a309e9e58225a9e4318729e0369889dd755899db9d28b9d82a7dc9d4670cb9d1a9afa9d0929689cfdbcdd9cf4ace69cf12b2f9c8c436f9c2d18fd9bf714ce9b5e61d39b0c63689ae1aafb9add51bb9aade1689a9d994b9a540b8399d56f33998ce800997feb7c98cecc619890264898686e7397fc358897f2b56197e67e8f97cc7c5797b585f0976db0f69749aab696f12c98967e4b33962f9ef695e920d695bce50e95525d2f952de17794bc1f55949b37c6949505379473553e9471fe51943bbe9394253dbb9417782794092bc99406f6e493ff4b4593eef2d893749ec2
  | 6, 12 => 0xae0298baadfa00b4ade37bebadc5c15dadb361d5ad69a344ad0cd731acfbf5b2acd9c059ac5d6b42ac5b7e5aac391f8fac0dd527abd47df5abcd4768ab1c6ee8aabc60fcaa65e207aa3f93dba9b52638a9a98676a9a7970ea99cd849a9944043a98bbfd1a967d9e5a8fceb68a8d73860a7c6ef03a7a88cfda79c1549a754b673a73fc387a6e14831a6b22625a69ef860a69e6149a662ebefa65b2901a629b569a5c14aa5a57d7c50a577ff1ea51832b4a47c9c94a46c2177a37e350ea32972eaa31eeee7a30457aca20ec07da20c3de0a1cd06eba1abed6ba13a5d3ba127c94da11c86f1a0fb32a3a0d2174ea0bbe2ada0a61997a07120afa061801d9fd3fe54
  | 6, 13 => 0xbdaa03b1bd5ba88cbd476838bd2c4d86bcd7631cbcb8a20abc27cb2bbc22b419bbcbf5e7bbc43c80bbc07c23bba17da0bb1c2105bada885fbab3f65fba75dbadba3318e9ba10b4cbb9ef58a9b9ec4abbb9d7209db99ca6edb98d4856b940f955b9076d3bb8c57fe4b84b904eb8345076b7bec0f1b767f7dab749b7b3b71e9ff1b6e11a60b6b91be3b69e2476b69b7a78b627bf59b6263981b5f67266b55c11deb4a266efb44b97a0b3acf5d5b36df07db3352357b296fc1eb2936c0bb28294cfb26870fbb1efcf5cb1e05175b14d11a1b0f2b1f2b056b42eb0347324afc90654afa243aeaf74a25baf5fa2bfaf430ec7af126b48af05258aae7c2fb5ae30c823
  | 6, 14 => 0xc9797ed9c9721725c9306724c9191326c8be7b96c88fc78dc865d68dc83d4bb6c8185711c7fc8932c7f7a1cdc7ae2244c7121984c6ebf053c6b528e4c698458bc67a7ebec65b9f52c6522ce9c647a3f2c6460798c5fe6d12c5fbf0b1c5f6d6cec5eda109c5b8905fc5738c41c56902ecc54f5c33c4f5fd47c4c9f68ec449e73ec3fe89c3c3ef3243c3c8af76c3803d2cc36cec89c3645483c3438988c289e5f8c2100694c1f51bfbc15873cac157446ac156e752c1376678c12aa823c0fdef10c0cc1e30c06ba938c0531b9bc04c61e1c04a281ac0190c03bff9fa3ebfd08d8cbfb123bdbf969676bf797856bf67daeabeed1e15bee4860fbe8d7bf6be2eb7a7
  | 6, 15 => 0xd69ef550d62ba03ed60ee24dd5d47b70d5ba57a3d545c278d4f9fec6d4e952a3d4d7c08bd49cb2a9d48c1675d437e8a4d40817e9d3421645d3229ffed2acaf19d225a7cbd22183b1d1b239b8d1a3d9bfd1931a06d18a86ffd14d33edd1486609d121e751d0e0c69cd0ba3a00d0915700d0893162d07099f0d0131e0acfe0ea95cfbcc97bcf26e112ceff9811ceab3532ce6c6ea4ce4896adce41a3fcce3a56e4ce244310ce119600cde738b6cda90c2bcda54efacd8ef63fcd676543cd352502cd269673ccc81e84cc89fea2cc5b248dcc3c5ad4cbfd6bd8cbc28aedcbb16f28cb57b357cb3ace55cb18ca8acadc46d4caae37adca268a03c9fe502cc9f5f6d6
  | 6, 16 => 0xe23c6b7ee1a9bec7e19b83cee13c951ae13a1e11e12e8dece1279d92e105752fe0e29c46e09f529ae0424fe4e03d25c5e0129a0edff3e8f6dfde14d7dfd183e7df982fcadf5da842df5791e9deb291b0deb1489fde9ad100de7950a2ddb952f3dd73979bdd33c682dd03c1f8dcc8f7acdcc4a536dca4c594dc82eab5dc5ddc05dc4eefa2dc449352dc02bc25dba43849db8a9b84db6f7ec1db6a595ddaf7cf87dad09f54dac63cf3daac3776da5c3b8fda01bbfed9be4ef4d99e3a7cd9955094d994abbfd95d32a2d9190732d9089318d8eea9e0d8eb9031d8e7da48d869aa12d8668689d828d3ded7bb299fd7ac3d46d799a914d6e6526dd6e11f28d6d27df7
  | 6, 17 => 0xeebaa48cee9ccffbee8d8b62ee860bb6ee710317ede7b03fed788d11ed5abd63ed23e9faed121a3eed052ea0ecf41e85ec8d3a07ec840e46ec553062ebf2d3e6ebee9c35ebeb9be8eb93c062eb66b51beae5e7e4eabcf4b8eaac02c2ea80d140ea6546f6ea635cd0ea377365ea18e51be9ea7e4be9d04db1e9cbb0e8e9510575e9070bc8e8c1be9ee872a552e85f24cae7ecdb23e7e99442e7caa4dbe72b0b31e6849effe6678f80e62a6f4be6238e37e614ab5fe601443fe5f16807e5eb15ace5eabf76e50dfdb9e4dc7b13e4afc83fe4ac77d6e4894055e4750bc6e43845b8e408519fe3d48af3e3587f8ee31f5927e2ec0947e2a5f2c4e26d2b5be24538af
  | 6, 18 => 0xfe5572cdfdbf60ddfdadf114fd85bb9dfd60959efcfd40d2fcf6275bfcd732d2fc8334e7fc632897fc21a5a0fb90e76efb6fb05bfb6b980efb2d3175fac5eff8fac38946fa27f609f93a8820f9357504f928947bf9109a63f8ea6285f8ea0863f89625a9f7e5ad3df7cb8a76f7b3905ef766866ff75025d5f6ebc99af67fea53f623571ef5ca7533f5c1e1c3f57bf818f52780a0f510e39af4de54a1f47dc03df44a068af3b0200ff3894892f3506474f2b434e9f26eacfef22a6cddf21d2c74f1e307d9f1db1746f1c525bdf1b3f985f17c29dff178f903f0cd0e22f096a4e0f090b58af077b2b5f022da6def9cf93def53d557ef2c191fef28c3f6ef22d34b
  | 6, 19 => 0xff9f3b95ff0a3441ff021739fee09803feb9d0f1
  | 7, 0 => 0x5e763d105d9f95c05ca8db805c3c61405b79fab05b0601d05729e82051ae2ba0519c0860517a4a204fa076204e12b2d04b4e6bf0479614c046fa4e504418157043a422b04306bc70416f18d040e5ca103bcb68103970073038261c4037075f903589f770333514c02fea29902f6ff5402f6bdba02e72ec402dd382602d5249702d4a02002beaa2f02b4293c025736bc0253a54402456dbd022465be01edcea001a08058019864510165cd220142a01c01261d090121ba5c010c5476010bb3f800fa8a5300f8c1d300f5797100e92ace00d58d0700cb500b00c4bf4d00c1af4a00bc760100ad12f300a41fd500a225d600a04d52004f0170003f9ea0003a4b1b
  | 7, 1 => 0xc695fd50c5b3b640c5084dd0c45a8e90c26da150c1a0b680c17d9380c14031d0c02c6d90be9696d0bdcb1600bae6e060baa8f740ba6f52d0b8dd8be0b6a42ba0b21ff070b03c3f60b020e310af343440acd43f10ac51be10aab51a80a6f21b50a33f17909c2242e09ba5c6e09b0a0c60987a686096e0fc309509f590931534e0912149808d6a12308c535f908c2bdde08a871ba089d831b087460f208633ce4084f293207e1879e07df95230795015b0780d8d607689e260738107f0716d488070f36df06de271c06b9f93e06af7e9106a2691b069fe7d60683b9bf066a1b820662bcf806379493063402370630ca33062751b70613710f06025e5705f5be68
  | 7, 2 => 0x1277ff8c1271c3a612695448124bda2f123896cb121f1f3011dd088d11b739e311aa6f0111a227a2118db2fb1185bfaa11851af511820746114f1f101137879a110559af10dcb8b310bfac2010a55084108cedc11063fa4e104340dc10285f1f0fa466610f7bcae00f6223ca0f4f8a680f47387c0f37a50f0f3011120f1f3e6d0f11656e0f0a67c00ef2969a0ee6bf570ec9baea0eba8bd70eaf9bbb0ea873c90e846b4a0e58ac9e0e55ba930e4d228d0e26a0940debaf2e0dd917640da7baf50d9fd3b80d7a25d00d5c42390d57206e0d41eecb0d37565d0d2d8d550d1b59f10d09b6710cf07fe60cdbd8c80cdb07540c93ad5b0c9088400c8958090c7e686a
  | 7, 3 => 0x1801efba17d83dbb17c043a317b57c1f17b1f1c8179bdcc8179630f717901b1b178bd2c0176f46e0176a23b41761c568173f755d173258121727db2d171680931709ad0e1708316517004fd616e3b8f116a8683016768c211670cf4e163b78b316079d0916029b2515f15f4d15b4df81159d7ce51594ee9e158a62ff15777e8b15691a6115578c6c154276db1534abcd1523ce30152170c7151b8098151a965714f554c014f4850c14f34f9c1497a0d414785ddc1477b0641409800913e77f8513b1062013af2a19138826351384ebaf137b12c6137923ba136649921365d18313542e03131112d212f558c012eabd0012e846a912bb919d12b56f1b12a98699
  | 7, 4 => 0x204e2fcc1fd77d1e1fb992581fafd28b1f8c092d1f899b8d1f844ed61f791b291f74ed491f6dcaa01f485aef1f31ef861f1830501f0fc1d51f02c0cf1eeb40381ed885701ec56b851ea79a7d1e7f65b11e78d77a1e6fac3f1e506b3d1dfdda1a1dc3ba691dab4daf1da945201d9b6f391d39464f1d0e58a51cf0450f1c0fb0121bfc68651bf330b41be5aca01bc71c0f1b9e45131b9739241b8aa6961b774a1f1b4f4f561b45eba31b393b941b184ba21b13ec551acd65131ab619121a9964fe1a5ee8db1a4a58311a17e08a19b9ac9d19a760591982ce6b19720283193e88851938e03818f654ba18e8dcc518c3fe3f18c24ac51884a51d1866c46f184e3ab7
  | 7, 5 => 0x273eaf502721cb32271a21b12719332c26e5195426d6009026d4c668269f64dc2692a893263175e0261c8af82612403d26090c9525ef66c425b89ca625b7fb6a254ad6c1252fd3c52521cb5125156080250fe317250edc4324fd666824f1dc5024d30d2024c34f0c24b8cf0f24b0c4c324a6bd2b24924a432459c9cf23a5cf952371413223686717233548a0231b8bc522d39def22692853224d26ce221cac2a221a52f8220eac6a21c09a4621bcc22f218e0d4a218b6748214e5566214bfa732149abef21479d8b212fc5212116c0d220ef9e8320ead85220ea64b320e3dc9020dd868720da6ce0208fd632208e0ee320788fb42073288b205fb82a20572024
  | 7, 6 => 0x2d6425a12d2bfbf52d2201172d0dfb732d099dd22cb0dc142ca6a8922c8b27a72c859eb52c6d937b2c354b052c0d0d922bda3aec2bc881942baa81232b7c0ac72b5fd8122b47ddfa2b34244c2b2b8c462b1f33502b15b3992ae19a892ae0a1192ac965be2ac391f72aaeae8e2aa0af7a2a9d36902a9b7af42a3a9f572a27c4f42a0c7e2a2a0a18f02a07838229fc7cac29eb283829e9720629deba5f29dde4ea295e02f5295005fc2935c26228c9a50d28bbb68f289b2dc0289354e4287ed537285487992851f6ac283b92c02821e7c028166d1d28121b1128102e7927f33bd727f25fc927bf14ae278ed9b7275cc192274ffa9b274e78bd27489f662745f895
  | 7, 7 => 0x31c5f95531bae0bb31b892ed319fef483196582f3192220f318a9cad31898a09314651d0313c38bc312a0c8c30fba6b330cacdcd30bed6bb30aeedac308b9f773089f6f63080ea3a307b96f3304b1733300666d23003d5853001bbfd2ffc75482ff7b87a2fde05202fbcdeb42fb006292fa1e2102f8823db2f8741aa2f8039f42f71c4952f702c282f5bbeb62f3f4a722f154d282f0cbb1b2eff9d632ec88e662e9386462e8533da2e7e54a32e6ccff22e6cc0122e6329d22e62fab82e626dd82e4b3d9a2e44113b2e3db3692e36469d2e27fb172e24edf62dc2ffaf2db468492dadfd892dac58022da4f14d2d8c863a2d8519242d7e94e42d6b35722d673779
  | 7, 8 => 0x37b97ecf37a386fc377515f73773e23b37731399376c3164372e9e20372dcec33705802736f22eaf36ed612f36ddb69236a2da9e3692db13368d6cd23688a9f936832b3f368093a4366df367366308693650565c3600468c35f91a3b35ea5c8235b4163c35996528358e02a3358d8134358b58c3356580d43556360a351f056b350f82d734d68d1334c8c68d34b4342534b2962934a63f75349a537e3473a707347272a9344be16c342e4ebe33e1339633c019b533b718ac33ad47123399827b3387090133715c58336a91f43360dfd0332c6ab7332a186132ee024532d9f34132c0e166326bc64b325478cc32223f9631ff734f31fcfd0931f4f8b531d5bb67
  | 7, 9 => 0x3e094d703dfe63583df485a33dc5c7fd3daf3eaf3d721bb83d6c69f63d4d6f4e3d08e3e43cf9542d3cea84683cad51bc3c323a253c1e35183c015fe63bc17d5c3bbc1ac53bbb62063b9f909d3b9c92c13b9802db3b8e30ed3b6227353b5ade583b3ad9213b32a6d33b1a13d13b12165e3b0fa0343b071d553ae11d7b3adbe3ab3ac7e8ea3ab634183aa116f03a91b6c33a7d97693a6357ef3a59baf43a40db203a351e7a3a20e7b33a07d3cc39d2f99c39bb85c739b2781b39aad1393993994639856ee639726dca3950d91f392bae5638e5eb7a38e354d638d4915938c37ce838bf665938a75a58387d5445384d475f3844973d3843e397381ed65a37e20975
  | 7, 10 => 0x4411d35443fae52a43eb415443d5c10943b050ca43aa3ea943aa0fef43a177e9439179024385de324329f23242e6806942939bb4428207a1427d6dca42575083424f224241fe3cda41fb78cd41ea082f41d70fd741ca50e041b873c841a1242d415b7dc4414f4d10413bce02412ccfbe4122dddc41031e4d40c42bc6409798c3408d48c04066bafa405f8ffa4038267b401d7b9b4018e2f53fd4a0693fccfe753fcbd8653fbce55c3fb464903fb3f2ac3fb06ee53f4ebf883f3a3ff23f2277093f1cb0923eff340f3ee324f73edd061a3eda31d93ec8a8c23ec7cbd73eb4a19a3e8b6b1b3e7c44a53e74f88c3e59d41d3e3caa643e37bc7f3e3190923e0c398b
  | 7, 11 => 0x48a2f4b04885053e487f15554875141b4872d57b48652374483f57ee47e2ad1447bc68df47afa1324783caae47530e97475281cd47320090471c73d1471b7cc1470e3ad34705e0cf46d0bc0b46b286c4469c5148467c0d4f4678a300465de7254656b542465633a246546618464d83a9464b421b4616af5145fb7e4d45d70f9f45bfa83a45bb241c45b30bca4598ab3b457beebe456ca6d445672824455e04c34558f6c1455183d5454ce68c45248ac94508800244fe3b4944f6175b44ed7f5544ad6e6744a94e6b44a7c37244a5626c4499e044448f85d84489a33b4486c548448488264464668144621657445601c5444d69bf4438705b4437a3c3442bd06c
  | 7, 12 => 0x4fa3311c4f9f60904f8b9e8b4f8a7e454f8494114f7270914f52a6254f47d18f4f145b194f13f8f84eeafc7c4ee8a1504ec8ec124e41bcd54e359de44dff654b4dccae254dc7518c4dc417684db6dd784db53f7c4d98e0874d86b8534d566a8e4d3c07334d3bd9974d37ef764d345e884d1b339d4d1125cd4cd18b764cbd25904cb4ec5e4ca84fc04c70030f4c2b7f104c28b95f4c1ce4cb4bdbef4f4bb00a364b7ef8fc4b3c05114b39d0d04b2a0f1b4b28d3ed4b1832bd4addeafa4ac48e834ab247674aa64d304a94fee94a82eae24a7c86cc4a73be304a60c1844a48585c4a2c340849a8b5ff498c5e80496428fd4948197a49205e34490c796648c74cea
  | 7, 13 => 0x55711f9d556b744055683a255541f1965535677c552fd42c5501d5bb54ff5a4854df3e4554c64f76548722f054866cec548015765471a31a54690b1454288f31541cc958540873d853e07d8653df941c53759118537308f55334e5fc532fcc97531e5a6352c8c6de52ac70c7529923c8523fc59f523ab863522ac29d5223e930521bf6f45209c74f5200237351f2523251ece33051d2c73851cab99c51af35be51a9e77c5193cd3b5182a4025173234e5167e68a510f0a2a510979bc50fe25d750e9fb4350cf3ce150a5a1bc50930e11508b0a3c50649d0c506089ed505e15ef504c18ab5044ee1d503599f550235995500b95ea5000e45c4fcb43744faf28a7
  | 7, 14 => 0x5adfb81d5ad962665acb8e025ac7c3ef5ac70a6c5abe72665ab1303f5aa1f55a5a9e916f5a9db1c25a6e9e215a68acd25a585e865a44902b5a43350a5a35f7ba5a209ca259fdd49e59da89f059942e1c597bfda75967c77a594eb5f85903771758ec2b1658b7ba3358b69bff58b17bcf58960b27586cc134585e63af5858655f5853c2a05848532e583b100f58375ac2583291825829d8165820a4d657f2228157d0d42357cb02fc57c7050457af0aec57a814875783094d5770a0785766865b5748e8895735801357350e9457258ef057186bee56eec64156a749b2568f65af564cd9c555fd894f55f33a1155e775ba55c62d1f55a43007557c0a0a55753779
  | 7, 15 => 0x6034ff90600975c15fff0ed95fe0a44f5fc7d0f35fc392f65f941f8d5f7dd13d5f65d7255f581cda5f49b9a65f2076b75f1e56515ee828f15ee70a415ec6f8e15ebc944c5eae6f565e9bff2f5e82a44c5e712e4e5e488e1d5e4157175e3c9a135e3c2b935e19f3c05e10a89f5e074c985ded19a75de0a86b5dca37115d974a875d93293a5d8c0e705d7e6cf35d7df7975d6ccf8e5d3f84265d1424495d114ab75d0b8c435ccfec2f5c9d26665c755f0a5c6eff7f5c6667795c38c5495c3001845c2f84695c2414715bfde45e5bf0bba25be870625bc633535ba64b865b945d275b8a8df65b80d3265b7e9ad65b787ea25b52fb1e5b113d475b106d935aeb2bc2
  | 7, 16 => 0x66b6030866a94fe06678f127666cbebd66407b766637286666294ddb6622be8f6621ceba65f7640c65eaea4965e4294a65dc17ac65d976a065b4390c65a5514f6585c91d657c0a99653181d3652b4fc865242f4d651d05e964d607d364b3b930649d28a5646e80116469f7f4645dfdf36450fe14644522a0642412066414bb5563f1019863ed11ef63c13ef463b4f0ba638801d3637b7199636fbee0635e966563220d046307803862ae91ef62a54f1b62773867625bac94623bace4622efa9a62276e4661c5e07061bf121c61a2c38c6173ff8861576c00614e254661349ea3611cb6e1610f31ef6105122060d99f9b60d178bc60b0364960a0a7b56044be6e
  | 7, 17 => 0x6ccb7af66cc1ea9f6cbb5ed46cacef1a6c882f616c73c56d6c6e429e6c62900a6c38737f6c358fb16c2cfa436c24124e6c2153df6c12a7fd6bed4adf6bcc73d46bbcbd7b6b7890566b6574d46b2ef8c96b1249cd6b0bdf7f6af3c6c16ad983a46aaa59d26aa7eca66a8e2b396a86f9d96a3d97a36a35b2da69f3b24e69e0932769d0aa0569c1b81c69bfd6786996d3856996076469748d1f697308a8696333406959f25f693cae1c6918e85f690bf2ad68f8758868f6305c68c6c4ca68a770b86895608568906bd468585ff268546df167df3f5967dd1ac667cdae5667c371a467ac6e1c678e8535678dc56267672e7367578a8a67443a31673fab47670b870a
  | 7, 18 => 0x73811ae5737b06fd737894247375d04a73686ffd734079ed73322296732fc1817328e47c73257ecf73193a7172f1e0c872e8524672e5c50272e0656772b0593372ab92117273dc3b724aa2e0722c48897212fac57201c3787194813271947caa713b3be570a31d35706f9ba1705d4dd47059c24a702b0ab96fbfd7e16f9af79a6f8f11456f81f3916f76106d6f61181a6f4f4a856f4e85816f4633c96ef6cc8e6eedc6ab6eed10646eeb5ed26eeb23946ee585176ed9e4fc6eb550d36ea6d95a6e904fff6e4406486e42b25f6e39e2e66e37f3da6e0e48506e0a03796dce75cf6dcb4ca36db8e44d6d6fb2026d6487ed6d6313fe6d5782426d4216746d07ac77
  | 7, 19 => 0x7a6bd4a37a1bcf4779faf4b979def904796b02587963b203795440097951c4cd7918dfa579080dca78fb506d78f9e04078f69b6378eed5bc78ee127878d3a26a7893bd4b785ac62d7853db4a781e48b97811327f7810250577fac49f77ce83c377bb80ea7784a832774989007745db5a7739ef277729fe0476edc17876e095df76a6677e769548b77681b81e76648e657645b8e77641cd407640edbf763f000a763416e5761fbe0c760f422c75de5ed475b388a2754ae50f7544d04d753d9d23751961a7750ea52174d6b0aa74c8dca674a7dee1747d9968746ba51073fb28e373dbca9d73dade8773aebdec73adfbcd73a7ace573a4171873a18ccc738c8e06
  | 7, 20 => 0x81dc845d81bbf03681b4f33f81a2796681893f64811bac9e8116827680fd060280dae26280d90ef380bcff7780b05374809e2e08809785c5808eedbf8084b6e680715dac80697ac68056386b8046089c803db63a8025060b7f7af2987f55d0537f4aa3967f4457d27ee37cda7ecaac9d7e9f03847e99c12e7e39bb1e7e0903ce7dff087b7d65c4db7d5fabb07d4f0a2f7d2f20517ce4d6197ce3ae547cca044c7cbec3257cba18607cb256a97c820a7a7c54ad4a7c47855c7c34f9187c167d947c1502c27bc621ba7bafe2927ba20e8c7b725d927b4336137b2c9c837b096ce47b014f6d7af3ea2a7ae8783a7ae75c337ac227fc7ac1bb6f7a90d9387a7d9501
  | 7, 21 => 0x887e6a608867d581880c531687f609b987df8fc887c9c2d387be5b03877cfac6875f1b0487338d5d872be2c6870caae686d20c1586c83f9686a7d63186a479d9869e05b086662a1a86540f028650723c8631f67f860c449285bc624b85b0b0d7858f1477858604a98562da11851b1c9684f96f7784d4621e84caa3ea84c3f6cd84b1ad6c849eb2bc84996b9e846961218454fbe98448f02184429ce584262c2c840a0b1783f1de8983cfb495839416c78390f12f8388527d838639b0837296e5837139aa835a9ccd82ebe61c82e34e1682db924682bce2ea8280f215825e76a2823f576f822c5c5d8228e0da8217bcd082165faa82132287820d19388202398e
  | 7, 22 => 0x8e1631b88e0aec508ddb50cd8db5be488d6b51fc8d6ad6ba8d3d7b4d8d1ad4d68ceca9948cd8c9c38cbee4e48ca741cc8ca1daac8c91e9898c85317c8c704e9f8c6253df8c5c22788c1648998c1646748bde98928bc0e65c8bab09cc8b91f68c8b90c8548b7bbfbe8b769f868b7327b88b67eb1c8b37070b8b0ce3ba8af0aadf8ae707f18a8847bb8a804f088a4ecccc8a2641d78a1a36338a093cff89dfd04989c6273089c4f5be89c0860789bbb13c89ac86e08987a09589875e868982ea8f896fe2d4895da1b289565d628954be74892609d889244e11891abdf28913fcfe88e0429088dca28c88ceeab788ab6f8e88a2890088a12208889ae865889184d1
  | 7, 23 => 0x950489d794ac4df594949d409482bc1f947e89c7946c27599460a94a93e039b193ce5b6593bb4a7693b5c98e93b462bb93a34cdf9393617993905ad593893a0a9383977f9356ab3a9349e673930e0f5192eef80d92c5b5f192a0108f9252db5c9240b8179238cd52922a4c8b92168f8a920b840291cbf2bd91a91af991a49ac79198aec5917d4003911f0b21911df74390e230c690ce47de90a534389092b3a09070a0cb90303d079015062a8ff8c4bd8ff8b8248ff841128feec8c28fe33f328fdb5a058fbe14da8f8662a58f806c208f4a3bfd8f46e4898f39a2b98ef416438eaddcf08ea0edc58e822aaf8e70f3af8e5ee0a68e4f43cf8e41a7ee8e1f01a0
  | 7, 24 => 0x9b8e0b029b85279e9b5d07cc9b1379f29b11eefb9b02a99c9aeaa0c49ac0158f9a93aeed9a2e885999fcc70299edc47199e1472999a35079999caa859962ede899549505994f7afe99431d07993a42ea9910201d98ff47a198f2818c98dd581898daf25f98bc2b9598961743988b2fa9988693469863d011982c87879829103e98274bf39802e64297fbfdf497cfa42f97cd55f097cb7a5497b38d5d979e5bba979a17989793c34c978d1d619780f264974a4a6e9724bbae97143a4097040c7c96f733da96efabca96e2772996da8aaa967774079657cfba964d010d962455ce960b25b896088c6c95e2937f95d346d895c7b1a995ab3be69594b38f9512cfce
  | 7, 25 => 0xa26f773ea26bd914a262e5b6a2608616a258ea28a247b094a23ffcf8a1f88e06a1e91c7aa1da4ce1a1cc8f28a1be13d7a166c7dda135736ba10ad281a0e2f2f3a0da5aeda0ba0d73a091be98a08c63d1a078ffeba0425836a02cfc659fba07899f87a5dd9f814a4e9f774fc09f5f5ee89f21622b9ef9d1619ef0fdaa9ef019039ee3cc629ed7abdf9ed10ad89eb59e859eb478ef9e98e2ee9e8094ff9e750f609e603bd39e4af4399e3c3a429e3520dd9e0ad9409df9cae89df5556b9d51689a9d2a1c7c9d1ee0ed9ce94e449cd6c0c89cc332399cb06eaf9c8a06e69c3c9f569c1971d69c18a2e59c1440d99bde15109bc93b3e9bc7b3b89bae16749b97a2e1
  | 7, 26 => 0xa891bebea7f6bf96a7dbe306a7db36e4a7cce589a7a4d89aa785876aa76ded01a76ca66aa70770aaa6dfec6aa6b33aa8a6a9e8f7a69b3c7ba63cbc7ca639921ba6359b34a6336a6ca628f93ea5f4923ca5ed592aa5cadef5a5c4a36da59021a5a583d474a541990ea53aaf19a539a35fa538a58ba52df270a501b807a4f71b7ba4d83195a49b7b2fa499e3f2a47edaa3a47c058ca46cee23a44422e4a43c5cdba43367aba417a909a4115382a40f88a4a3f48e6aa3ed6193a3e3e16ca3dc037aa3d68f06a3af11c1a3aca6b3a3a7f6f7a35854f4a34f885fa3435103a33f973ca2f1c7e3a2e65570a2d25f96a2cfd0a7a2ba9f04a2aedddaa2a94d78a28f6472
  | 7, 27 => 0xadddeba3adc1b947adac4067ad890b6ead833de1ad832282ad81ab2ead801850ad7f7afbad213598ad0db2fcacd993e5acc8976facc4c8a2acb235f3acb075e2aca7dddcac80e19eac784998ac6e05deac236dc9abdfc83aabcdda4aabca0e88abba12acabb9369eabab5aa3ab875d01ab79b9f2ab7121ecab6f8b4fab38ee70ab36d8f9ab0f763baad37612aab0a21daa98a20eaa788568aa720086aa6763d3aa675951aa62013caa548de8aa494e65aa3c7373aa3241b9aa315f39aa2c0377aa14397aaa0323bba9f0609da9f04727a9ed9174a9e7c897a9d4e243a90f95a8a9076dbca903e65aa8fcc1e0a8ec3f60a8dc3755a8c43d3da8afdea2a899eece
  | 7, 28 => 0xb3d0dacbb3c9f28db3b2543ab3a11f75b38e297db3768a53b35e934bb3582ffcb34e5587b32a6e9db30f4034b30108c2b2fb0f8db2e580d1b2dedc73b2de56d2b2d1b6e3b2a1b714b270da5bb24e1c9ab2425dd6b23f3350b23d3c66b225ababb214861ab20a1b41b208cfc9b1eed1ecb1c72e4bb1bed4e8b1732ed7b1100626b0ebbf54b0c87b79b0743332b05e5a3fb04b5376b0380906b035523cb0347324b0329ef9b0272785b00fa022afe6703dafd2b635afb1efebaf9cecbfaf8711efaf7d6722af43a758af392ba4af332f37aedd518caedb2019aea83e2eae935fd8ae861c38ae5b68c1ae4a3758ae46cbcdae315fb6adfc8e5eadee9cb7ade0a06f
  | 7, 29 => 0xbb15e986bb1153afbaea91a1bab81c7eba9380bfba878c7cba7ef476ba69b173ba68066dba0192a8b9bff110b9645d03b93efce8b9307575b922f029b921bb61b903b6b5b8b571b5b8a560e0b889aae2b886b512b8831a24b87e425eb82db93ab81f6c9eb7fffb06b7edbd88b7e4856db7cad13bb7c1302ab7a5259ab7918c75b76db4b3b75ac5fbb7404680b7078f21b6a4f04ab6958c70b689ed4eb687f52db678b77ab630e7cfb62b87bdb5e96c33b5e8992fb5a5c65cb58d36cab5831793b548296ab54627e5b5277cf2b5189f96b508f8ebb503604bb4e9e7f5b4e354d3b4cb5abbb4a304a0b44b97a0b43a1e25b426979ab3f2cd03b3ddcabeb3d77984
  | 7, 30 => 0xc018e0d8c00b6930bff5d2e9bff2045dbfd87955bfd53d73bfbd435bbf9e2ac4bf79ed46bf666772bf332651bf1ee73cbf17ab5ebef3fbd0bef3de9cbee2e226bed95624becd91b6be8296b9be800f14be7c1aa0be1e59a4be17ca27be10bd8cbe0d633fbdf5ef6abdf52dcbbde0fb67bdd7b282bdbad392bda090b9bd8abe12bd88763bbd55d7aebd4440a6bd440303bd426507bd39449fbd36970dbd360887bce93a9cbcc14f9fbcb8b799bc98b988bc8076ecbc719643bc6fcd22bc5d580cbc553187bc464e2ebc442b1abc32fae8bc31745dbc191cc2bbe99810bbba325fbbaef544bba8e04abba45626bb9bfbddbb9b2778bb92ffdfbb787576bb5f77d5
  | 7, 31 => 0xc5a131b2c573872cc54e5a33c538b4f6c5081ac4c5011c1cc4dc8913c4b22123c4a247bfc498b9edc48f0fb0c48b029bc4868440c46c1396c4624078c4552a46c44e2c32c449b075c446ad1ec42df26bc3e8ca5dc3dbaaf1c3d312ebc3d2edcdc3993a17c37a6b43c33f09fac32c5363c3053673c2fc9e6dc2fa08d1c2f73149c2eaabcbc2d62eb4c2cfeaf1c2ce75a8c29e62c8c28e7de9c275cfa1c2737a7fc2590856c23ea452c2202a69c209d88ec2098c9cc1fbe081c1def2d7c1d5b07cc1c9ddcbc1ac9eb0c1712ee8c124079dc0efae25c0e09edac0cbde1ec0c2cc66c0c1e72dc0b867d6c08cf551c06f4fbdc06afee8c0551c35c0381085c01af5ec
  | 7, 32 => 0xcb69326ecb61ed55cb52294acb0dd2e1cb0bb7bccac17df6cac0d02ccaa15cabca9792e0ca7ea801ca3d6e5fc9f3926bc9e7ed0bc9e3fc9ac9c8526dc9b2acbac9ac5abac99dfd20c96e90dcc9494d65c940621dc93246e4c9106f86c8ef3d1bc8e7d80ac8e178ebc8757159c86cee37c869666fc84b4898c8453473c843c18ac821e41ec809945fc7fab82fc7ef77bdc7daad2dc7ccd8a1c7ad12f3c7a95d8ec7a2a315c7a00fa9c79b7410c792118dc771157ec75fd3fcc75e376dc75a6015c73a25b7c720e6cbc70d4d10c6f64f46c6d6fdd5c6c1715cc6bcfd31c654f163c65468dcc64dfafec626b1a9c5fbf0b1c5f81a96c5f46d07c5c1b846c5bdc6f9
  | 7, 33 => 0xd20d3eddd1fa8119d1ef991dd1b9a983d1763c27d13aec74d13931f3d0b9ccfad0974a8bd0922019d076ca1bd0611855d056e379d0494fc1d019b764d00ae15bcfb9db81cf7ad979cf6dc58ecf4ce4bdcf40ba25cf2bf07dcf16dbc4cf0a744fcf038553ceff9811cef5f65dceeaa4e5ce7b1203ce7a99cace79413ace791e3cce787eeece5fbaf8ce594cf7ce575219ce0f4bffce0bbd9ccdf2becacdc65d2ecdb1ea23cd76834ccd719b92cd716590cd2bef0ecd2b9e66cd139f2fcd0a89c4ccedc630cce52e2accced479cc94f2aacc8f09ddcc4e9a7ccc24536acc1f3327cc173070cbfa0c05cbebd04ccbe61789cbe0b43fcbaab100cb71ca74cb6d84f0
  | 7, 34 => 0xd98a319fd97d6980d958914ed92584edd8e6d848d8e19e78d8ce41c3d8cb8ae6d8c18c93d886799ed7de099ed7d2bc89d79f52c8d778e880d76cab41d768c2edd75716a5d750d571d743b827d73279e8d6fb7634d6f59265d6ee025fd6e7c976d6e11f28d6d7880fd6d60847d6c9e4bed6c838add6c141add699f7c4d692a7d6d67d32acd662998bd6622fb0d64f8305d64e4e91d63cd693d62dd692d6168731d60367f4d5e99f61d5c79e67d5791be3d568c523d5634330d52fda92d508bacdd4cf3452d4c577dad4c5115cd4af6387d4324abdd42e6faad421f110d3fb834ed33d3138d31cf7b1d2e37a68d2de6d40d268bc96d24f2b53d248aa41d238cffd
  | 7, 35 => 0xe0ef112fe0a1eb18e09f07a3e08f5981e08afb25e073bed1e06027bae04f5b11e0311f7fe02656b6e0009cf6dfe5d65bdf63eebfdf575d0fdf567410df4903acdf04fd3bdef9d15adeeb9f71ded0f130de8656ebde60ccfdde3de148de35e965de33fee5de271b5addd45057ddbf3ea0dd839e8cdd7bb30add3b0621dd1a19d6dd131c61dcd1f2a7dc9f35f8dc7f8d4adc724c46dc480f84dc2e910fdc2c01e4dbe29d24dbcf903ddbbadb0ddba43849db91d9d1db89332bdb8408b9db7d7db0db7224c3db3ded82db1feb3ddb19abe4daf85211dab94a89da8ecd5bda80fdb6da6e2087da2073abda17dba5d9d04b42d9c46024d9c31aead9aa06f4d99da9d1
  | 7, 36 => 0xe7752a62e73e94cbe73e0e15e73a5ec4e72079afe70794a0e6f99355e6e8fb92e6d9d113e6c75464e69d68b2e68ac00be67ab2bfe674f5c5e6616761e62a6f4be5e98886e5e2f4bde5ccaf69e5aca22ae5abf109e5a40a24e5640771e50b4892e507a2b1e4e6d436e4e38db6e4b4cb75e4af2167e49c7d86e49693bee4819bd0e47f8d23e47b6fd2e46b7eafe4560231e4138e94e3cd897fe3bcbcdce3afc4dfe3a725ade3799fcee3786577e3587f8ee3277f24e310d590e2d3b84ae2d24b33e2ade116e29814c1e2977cfee28c34dde254b33ae2497b21e2431366e1e523c5e1ce700fe193f53de17e72fae15571dbe1430925e138c8abe0f7a935e0f41d39
  | 7, 37 => 0xedcdaa5deda77262eda4312eed7335e3ed5813cbed4e817fed11cbf6ecc5eafbec789c8aec73681dec67248cec557aa2ec475a7bec44ce26ec388732ec300be1ebff5d85ebf7cb4bebea2429ebcf73f9ebcc5557ebc895efeb763988eb713981eb6da182eb583d20eb4b0fa9eb2ff5b9eb1ed58ceb14483aeb1241f5eae9456aeaafa0aeea55f624ea4ee0faea4945afea48c333ea3275d9ea15b0c1e9fe6699e9fd9857e9f1eb04e9f024b0e9ae1479e970a04ce9680846e9475033e919e897e8feffc1e8f05f7ae8e32128e8d7d9e8e8bbf88fe8728577e85d9883e832b51ee8242633e8241e89e805f7eae7f3e6d1e7e7ebb8e7de091ee7d259e3e77bc78f
  | 7, 38 => 0xf45771e4f386aeb6f379ffa3f345ed46f3380bdcf337f411f31ff9f9f3053592f2e2dc54f2cf32d9f2a2f1a6f29ccda5f27d152af2658af6f2486b57f239fd3ef23987b5f2336e45f215052ff212bb56f2008344f1fca6d6f1e08101f1cc7cfaf1bbca93f1a8b73df18f1919f13e54c0f11c57ebf10bb1f8f0fa1840f0f0245df0eaab34f0b6c293f0a55b26f0786fdaf061d6adf0559d3bf03a1abff023c18ff00c1648f00af416efe5197aefca7bc8efb7f138efb6a2d1efaea7f3efa60fedef8ee701ef897ed9ef2c4ba9ef23b0dceefb3766eef1a751eebaa48ceeb4fe94eea76493ee6b6440ee378177ee1cf646ee1b4b3fedfbb6caedf608faedcf7893
  | 7, 39 => 0xf9ecc352f9d6c24cf9ae877af9a6e734f9a1e559f9945c23f916f814f9034649f8f65aabf8c9a960f8a07337f892e2e9f886cc74f870af13f8523662f831f83df815c94bf8067981f7f7cb08f7f0e6f8f7e316d2f7e1130df7d65d9cf7b9e375f7b99884f7897856f780e050f76d5bcff75c4eb2f7576f30f739571ef72450d7f71c5d18f70e8561f7013a25f6e01146f6cb9ebcf6accfe8f698521ef6567301f621de59f615cf68f60f3460f6030f85f5f7422ef5dbaa56f5c1e1c3f5c179bcf5ab179df59f3c29f59d7b1ff590d7fff5527f0df5463eaef5435171f537094af4dc66ebf4bffb24f47c268df47993d9f4775148f46199c1f4609118f45c7512
  | 7, 40 => 0xffde372cffc209fcff90244aff7064bdff576639ff195a58ff12fdd6fec9aafbfeb753a1fe86355efe7af69dfe6d6882fe620a05fe39be47fe22d815fe22d1d8fe0e587ffd9ec7cffd8c2e70fd8608c1fd5bd256fd281126fd100ac7fd051fd3fce78e65fcc7e350fcc4392dfcc0b715fcb174f7fc94a001fc8b5f48fc661f1afc4a8ea8fc25822efc140678fbe055a2fbdc93d4fbda5676fb4a053dfb3a5b6dfb34881dfb03e1f8fb03d5c8faeea425fac51437fab4984dfa952992fa80d879fa7962a4fa75d93dfa73bcc6fa5a84f5fa488ef3fa3bd091fa2b653afa14bb24fa0b4cd9f9fcfa6e
  | 8, 0 => 0xde931140db4c1470da7baf50d7fac5e0d2ca1b70cffca580cfa1c960cee175b0c7c5c2c0c5fb4c20c3e92340bd7b74b0bd00dad0bb3c2ec0b82eccd0b64fd180b172fa80a6ce5cb0a427b4609ebdb2b09c8671209b2d4370978f91909200b3008f86c73089539ba0872c606085e1272083e2abb0836a7ac082ff145078d0bbc076a49b50709cbf706ed10b306b6973e0686559d066a8eaf0644431b0511463204fe9eb403d23f180343aaee0339774902e8104d02cb4b3502b61992020de1b8016dcc220158bbbb0130edf9010c547601045c7a00de6d8100cd92f600c1da4c00b899dd00b084d1008213cc00731478006abfe40046e71f00173af1000f2a58
  | 8, 1 => 0x1bcc21c51b3864871b28d11a1adf64641ad129241a83070a1a3925431a2beea61a0be9831a0191af19f04e921986c9dc19617c19193d86ec18c00f9218b58a431884d96617ded4c917d98272179cf8941792595d176cee1517419b011722cc2d16e7228116e6f00316714a3616358f381609184815cf8490158359ff15777e8b155f3bce149f3611148bf6d11462bca9145468ef1439dc231433286513c3b9c8137204e11350c6a7132c00b913104e3e12f83c5b12db873b12ae819812ab254911ac073d11a2a76411675b7b11448ad510b499f8109f26fb1050b23c1024013e0fbb5b380fb0f3fc0e92f28b0e6aa2b70e43a6a20e417f3f0e3bbc5e0e24d128
  | 8, 2 => 0x2b00ede02af4fe912aedf6af2ab77d3a2a9d5e432a7df1cd2a60d84a2a15803629b7434b29b4e67429860cfb292a725a290dad4228b69d8d274ffa9b2680f0ed26090c9525b927b0251dd74624e2373224a90a002478b27c2473966624188f442410105423d7257f23cfd49523c969c6237879ae235b4fbf2342f58f23372a76230adf9f2307ac9e2300b10122e9eb6b22d0bd6922cc87d8228e34cd226ff6e22239d343222ca4be216ebe182163d27c2113b80e20c16d3020788fb4203da2e62017e1021f8c092d1f46ec6e1f0a87241eeb40381e09e31c1dd1d4761d7eef7d1d7e0a4a1d2354dc1d0dc18d1cf87dfd1cbcca2d1c8006ca1c59441b1c10c6ce
  | 8, 3 => 0x3bb6621b3bae0abf3b9177683ab3211d3a5455dd3a2fa8e23a1bee3939e982553990075439126c7e38c5fb0b388c1fed384527ab383f06d13827ee0d37da321c379886053751041d36eb9195367185c235b69fa735976d0c3549db8934dbfd2034ce7dfc34a00cf7347c53183477f59b341c5afa340a3bd033ff95e233fc92fb336008be332e02c53324113b32ceb8d4321f9e9d31e3fe8931e092cf31a832a4319a6640317a79d3314651d031068c8b30dc582130270e302f9ab8592f626d3d2e61ab732e402b722e06a5692dc334872d21dd342d17b1c32cfe8baa2ce940be2c89ff622c7b3ab82c536ffa2c2ea6ad2b8df1b82b6d45022b57d1a32b403180
  | 8, 4 => 0x4804d5fc47d0ea5e4798003a476e174c47561d34472e7e7747283cfd4726c7da46d85e8846b914f54690d291465818dd46332378462e98eb46248687452200974510a4ff44d5a8ca44890725444c45294404551e4399162f435ac195431eface43078f8a42e35aba4279d604424f224241d2ba7241a420be4179ed884179bcf24156acdf411e225141040b2840f323c340d1e0f140c5c8ed4093c6ec406c6b6f406280f6405819524026722e4020f0204003b0793fc26b603f6e3bb83f1d96c23f16798a3ed789053ec41ad03ec290b83e3944cd3e1548593daf50223d1b38973cd7defb3cab3b713c8c6c9d3c7b23013c369c323c34df3a3bfafc1e3bcf312b
  | 8, 5 => 0x546ba13c543b0203542423ce53f405c653cb4be353a4418f538572bb533331dd5328804f52ec2ba852df7c0652cf270752caad67529923c852791923521d7e825213f08251f39fd2519ed554516d1ac9513fcb925122e71350dcdb6f509dfff5502359954faa22814f82b7604f3e2dc94eff9c054ef289aa4ee2bc574eac42e24e9b85bb4e87b64d4e5a13424da98e344d5ee8f14d25b47e4c45d5dd4bbe377f4b90ba874b71b4164b351fe64b20205c4b185ace4b11b40a4b0b20564af599194aad6eae4a7578f24a4f86e14a4bf2a349fa797b49f9e12749af714b496bcee649555fd049037f7548e733bc48b258ef48a9effc48a138c248938a1b48685c0e
  | 8, 6 => 0x6231f3bb620e5e0561c86f056190b62a617824c86105122060f664b360a608e660a2010460658b22602079f25fd269615fb9fdae5f3bbf1d5edbf8195ebb67595eb2743b5dfabd505dd164a65d918e7d5c51b5f85c3ff5205b99bfbe5b945d275b6696ce5b3d338b5b010d7c5ab618ce5ab113415a4409815a11183859da9ec359c22dac59868d9859291b81591d08e258ca6a1f58c8d45758c343a45894d29f58808de4585579655844edd0583f1ae457db691a57c7efc4577513cf5760eeba5757fb865718d6e356e422a95651ed8f5633740755b0186455a30019557537795565c3965555550855394585550538a854fda571549420bb54868b3e546f16ef
  | 8, 7 => 0x6dd1fc7e6dcb0d2d6db70c7b6d6e766c6d3f51516cef759b6c9eb5a46c4845716c2e5f6b6c078e116bd1d05a6b98395b6b8e49d56b6efd486ae257ff6ad983a46ac452016abd067b6a9e37a76a8f7eed6a6fc41c6a27a2076998abfb6927da9b691c4c0168fdbfec68f6bca168eca5f068c0b16068a3ec4867daac3967c29c5a678dbf05677f119867082afa66ee380766e7c14d66a25c4a6656f2b565c7801a65a7f1b465266fab652528ee6502caa0649363da648737326462b50a645cca886437c939641b0421641118f56410b2bd640412ce63c32e8063b8310f63b6c334639e79876347fd20633a1494631ce292630997f96303779762d8b2b4626d93cf
  | 8, 8 => 0x7d20d78e7ce5377a7c8277537c7bb2c47c0fb5dd7c03ef607bd2882e7b803d507b65c4107b55b4627b493b557b1107587ad3bdb179d919fc79c4b23d797593ea79544009793ff9c278dbb97978c46d7878bf78cd78bca701788a64f777ea4f6177cd118577c61958779f56d977874d4e778056e977623a57773e5d8b771d45f776e411327608015a759e6f8175545f4b7537ad5b751961a774ec57d074ea29927492c59d748a949b745eaf4e744c5cc77415e3527400d1937363f53472903af6723fed657212fac571fa139a71a56517719fd7cf71892d897187782071869643715c1a0770f5dbfb70f3e5f970de5ed77099da54708e54b06ef8ac436e0c1890
  | 8, 9 => 0x88e3b4d688daa72c88c5758988a77826889f072c888994d1888204a788553b9e884897f5884555a28829c9218811fef18810e07688076290875b70ba871d45c08706f82d86edc97886e8295986afaf73868410438601903d85f0f54b85544cfb85225ce784cb029c84abef3184677c8a844c6c598410cc4583e2842f83bfafce83a7478f83a0e0fa839a5b0b8339980b82a0e46782913f7981ff527c81f2489081dd16ed8193b2e780f3754e80cf09a480a60626805b32b880537a45801d00d080056adc7ff002437f99ef7f7f599c087f3e19877efc41e87efbdaf17eda2d2c7e584fb77e2ce4147e2214977e10142d7dfe730f7d56af557d458f287d27c8ce
  | 8, 10 => 0x9908142f98e72545984d4e8398472a3c983eef02982265519810b0c79793c34c97383e0897188d8f961930219614807695f304e19525ea329517c59f950be9fd94f7792d9429c94c93a68aae937b7d71934af00d92e66b139299023c928bb8239275bb0c925756259208561491b0c616918d9c9d916943e1913dc06e91341b44912708dd90f3fe1890d52f4490a871e5907b5f97906cd1d190034d1b8ffb37228f63c2f08ed411f98e8c43ab8e8444958e5b58088decd2e58cb9acb98c8dea528c7af5e38c4c07cf8c1f5b428be55dee8bdcf9e08ba359878b4562e58b31208a8b0ee9708a5dfa538a3401928a225a3f8a05908d8a02fe1089b8d5898912d886
  | 8, 11 => 0xa55cca38a4f191e9a4a602daa4517c53a3a58a7da36c5929a332df2fa330d7a2a2fe22daa2f89961a2cc2624a268a012a25e27d1a22a26a8a227ae5ca219cce5a21581d9a1f94084a1efe624a1943298a0c58514a0bf54d2a0a4390aa0926301a089e500a05d76a8a020604aa0108010a002903a9fb5a3069fa6f5999f9478ea9f8186e09f68a8679f161c089eff3b5c9e27089f9e0f73929d90fc569d73e40d9d34bf6a9cb190d59c8a990b9c86e6679c76cc119c691afe9c4f5c8e9be3c7889be095859b9120009b8041769af4f1e39adfc0409a921ed19a8aff7699fc660d99b818a899aa046599a79b599982eaf0998160d8995c7e079947bc7a994468d6
  | 8, 12 => 0xb2d2d6a2b2c8d7a1b2b407ceb2acadb8b249875ab1eed1ecb1da5124b17ca0f9b17b00d7b0f56c2bb06ee884b06e6befb035bc26b0354eefb02493b6b020f96fb01fa369afc408c8af49d023af347d0eaf2bedffaee2f3eeae6cc2dcae613b10ae19ea50adfadfd9ade15bcfad7f7afbacc67250aca85e22ac3eaf1eac103e19ac08488cac06c499abab84c4aba741d7ab9bab8fab887303ab66030cab5c56b6aab81ef7aa94425daa3fce94aa242e2ca9e68176a963e5a7a946866da92eeb01a9100cf8a9015c32a8ec3f60a88e03e5a856acc2a834aa9da82953faa829402da7ed4b39a7cfcdd5a7412e11a71401f5a69e6a00a63c6279a603838ba5def07c
  | 8, 13 => 0xc053e708c02b4a30c01a211ebff50283bfe9b94bbfe0fc02bfd55b2dbfb33fd6bf48148cbf2edc2ebf100d5abec66fd8bea81983be7eb6ccbe71a00ebe0d633fbda02a29bd392e7ebd0f9ed7bd013231bcfff9b9bcd3fec3bc87d7f0bc6a7a0dbc23e9e1bc00cc2dbb6a7d89bb664d64bb60d124bb354a2ebb2a57afbac8c868bac284fab9e25203b96f5902b942eb94b90bd2f0b8e4649cb8c595c8b8b334c1b850a93fb82db93ab7ca3328b7b85af0b73595dfb735207ab68033b8b6032389b5fc03abb5f3f617b5d464eeb5b1ac12b4e670dbb4cd6360b482eac9b47e50d6b43b8b8cb42bd361b3ede505b37fec85b376b375b3270dbab326933db2f89cb5
  | 8, 14 => 0xcf511c5ecf4bef5dcef68fb3ced11fdccea57d58ce2cc8fdcc8d94e3cc69bd2ccc464840cc293c90cc0e228bcbecae11cbda1862cbc6697ecae6eb23cae5db97ca98b171ca40dfcbca0818b7c9fd13e2c9f2e714c9ca4098c99bcf93c95bff45c9351a77c8e7d80ac89c7f9fc888a0d0c85ea5f9c85a2fcbc81fd3d7c81f031ec81b3b03c80e3117c76c50f9c710b930c7027fbac6de340fc6b17d96c6800fbec5415871c512e76cc4c66b10c4ba2247c48acafcc448e690c4214646c404dde1c3e7cb06c396ebb0c31187b3c2c75249c29e5fdac2795133c21abf25c1b73913c1965639c149ce2ac13753f0c0efa638c0d480dec0a0eae3c089b454c06a00fa
  | 8, 15 => 0xdee2234fdedc869ede944f64de545d02dda5b298dd84ae39dd778287dce1acd9dcce02e4dc887696dc6a7cd2dc6412d0dc480f84dbcb7fabdb9cb090db2b6a15daaed263da943fc1da905ee0da7f783fda41b0e6d9fce9a7d9cab7a8d9a671bad99765f8d92b03e7d91cca71d8c830d5d8327811d73a36a7d6ce7d0ed67d32acd6622fb0d64eeca0d5e4be76d5b97e78d58cdd46d4b5409dd4a39d1dd477408fd4208965d3c4eec4d3b929aed3a829acd3833d98d2bcbad8d279f976d275a6bbd2491cbdd24735b6d2461d6ed24594e7d181100dd1706509d128a8add0cb39fad0b224b7d09d23cad0990183d03adc80d0362e71d00ae15bd004750ecffd0e34
  | 8, 16 => 0xea15b0c1ea0b25a9e9c78d06e9bc3b74e9a79f97e9763f82e919e897e8e80eabe8bb30b8e8ac9d5be89d74d2e87f90a4e8696b27e849cc8ce82442ebe8160beee7d3c92fe7d16286e7cae9a3e7b2ef8fe77a5f36e732a277e72ff55ae70ad7efe6e2a323e6ca4e6ce66e16dbe66bffcfe65f5231e65118bbe612be26e5ccaf69e599c291e53efb9de4d4cd9be4bda4a7e45ec6a2e45822c9e439958fe3f997afe3e85e36e39b5ac4e396119de348632de342017ce311e9b8e3016284e2e760aae2df2e6ae2d24b33e2a2ceeee2334baae1ffb00fe1bfd48ce1adf2dee110da6ae0c0605de0a42080e0930053e0152f3adf9585bddf79e331df766d26df46d827
  | 8, 17 => 0xf63adbedf606c43af5c32c37f5c1e1c3f57eb712f56b327ef566aea4f5081cf4f5081779f4babccef4547f45f4260e40f3e98c99f3b6c504f3adec85f39e85fbf39b6382f38e5f5bf34cd559f34467cff3380bdcf32e0685f2aa1284f1c76d4bf191ebe5f146191bf12580fbf0cfa90ef0b02ae4f08585f2f061ee99f0559d3bf04f0c7deff21729ef8d2283ef2b7e2fef10c195eefcef24eee6c193eea9ec6ceea04ff0ee4528b4ee1bda18edf608faeda1c168ed28ea7aed28a780ecfa7975ecaf472cec974d14ec6d350cec5cb156ebc412aeeb960920eb7e7db9eb773a4ceb3a2fb7eb1b118eeb13f301eae0c1d8ea9e2ce3ea73f7f8ea3d7e83ea2a6018
  | 8, 18 => 0xffccff60ffc21532ff8b4189ff823013ff29201cff10122aff061810fe49a1c1fdf1af4ffda2f005fd96a945fd79f870fd68515efc4a8ea8fc3801bbfbe1d7bdfb931d6ffb025962faec6371fa660d3ffa379c3afa2d26f0f99bd50cf8d49b18f8bba07ef8154f0df802b2b3f7b9b46cf7988980f76ff88df75eae62f727eb1ef6cffd84f6ae4aa9f699840f
  | 9, 0 => 0xf8a07337f7c0f4dcf5c1e1c3e49264a9e059f63eddcf75e4d5db65ebcf043061c1fff3ebc1d182e6c055872ab8bf67a7b81f6c9eb7e8f329b1a50c55b1418643af6b4932a85a4709a1649e549ed41d53979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d2757b427b672e5f966151ff5460f664b351f7e0ff51bc40eb5152bc354faac7224d9b76e942e3220139d9d4113939be7b388dcca529120b742675dec51c0587e8154374e00c6f8f7606716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xe002104140000003a10402050010820a0000001c0042082800841050000000f85540810004208280000007
  | 5, 0 => 0xb855408118260102904402050000000e0000001f2042900520c5205c6aa0408002104140000003e00c5206c400440600210416a062902621452040008020a002104140042082800000050000000f481048148220100621452060018820b95310808000000380084105c018a40c0000001c0000001600c52060010820a000000158a62102800000070010820b41210814000000380000007c428a40948104814000000380000007002a0208003104140042082800000070010820a0000001c0042082d2002205002a0209855408031820901314c4201c2a90400002104158a62102a1040205c2aa04080000001c0042082e2145204
  | 5, 1 => 0xc428a40d885148130aa8102650852000000000e41100816806290280084105c018a405403148140020082d20022050010820a0000001720a290253440205c428a40c0000001e906290280000007c428a40d503148118a6210100000007a608240b8c10480a9062902801051046298840a002104158260102d20c5205c2a90401483148140042081e3550204c4082404002104170aa010062145206002a0209855408100000003a10402050018820b480088140000002d3041205002a020800000008822010280084103a018a40a003104169001102d048420500000004000000140000003d2002205c018a40d80314818000000380000007
  | 5, 2 => 0xf8851481a9a20102e2145206c428a40c0000001f0062903530412050000000e0000001c0000003e4145204a400440a0000001e9062902800000070000000a0021040c0042082d20022050000000f41210815082010280084105c428a40c00100417106290164145204c428a4080000001c006288200084105a608240b8810480a90209028008410520880405403148140042081e2041202c428a4080021040c0042082801501040000000e0000001c0000003800c4105a608240b885148180042082d20022050010820b885148100000002b04c0205001082078851481b0aa8102621452064208040a0000000b0aa810000000007
  | 5, 3 => 0x14800881710a2902621452060000000e0000001c00a808252041205c6880404841008171062901000000050000000e0000001f182090100000002c2aa04080021040e902090280000005c418a404c53108080000003800000076298840b8800880c0042082800000070000000e0000001c000000380084105a408240a841008171aa8102000000050000000e411008169820902d204120520880405803148080000003800841050000000e002104140000003800000070000000b8550080000a808262105204a408240a00540412982090280000005420804060021040f10a2903621452060000000e00000015826010100084105
  | 6, 0 => 0xc018a4078d10080a9820902d204120500000006c531080b2a62101000000040000000e411008000042082800000070008020a0000001f222010100006105000000094d10081400a8082000000030010820a00540410004208280000005c418a4040000000c82201028000000300000005881048080000003800841050000000e812008000020082e2041203000802039510080b1020901800000030018020c00100417182090162041202c88804020000001718209008010510400210208000084140001082800000040000000e000000180000001800000020000000795100808000000200000006c418a4020021041400a6080e4440201
  | 6, 1 => 0x2088040000500418000000280084105c69084000000001d8260101520412050010820a0031441800010828014010400000008005404100084082001051040000000a0000001c0000003800c1105002802080000001c82201018000000500000004004144100000002e30412030000000948008814004208280140104c4082406005404040000001000000050008020a002104140042082800c5106c8880405941048040020881000000070000000a003144131a2010080000003c418a406003004169020902800000030000000c0000001c000000280000007c60824060000001000000018000e10500280209481048148220101000c4105
  | 6, 2 => 0xe0000001c006008110440202000000078d100808002008290440203ca0824000000001c0042081e44c42020010820a0000001f2820900000841050000000a000000140000003e21452040020a200c1300807182090162105201002a02080000001c0000002800000032088040b8c1048080000001800401050018a2080000001c000000380084105000000040000001b106290180145106a608240a000000140000003800000050000420400104414000000300000007002a02038131080b10a290100006105208804018d10080c00a0082304c02030010820a005004040000003d20412050000000c0000001c004208290440205
  | 6, 3 => 0x10820a00000014822010280000003a608240a0003840800a0082000000050000000e0003841400a8082600c5203a408240a0031441482201028008410562988406003144100042082d20c5205001082060010041400a8082304c0202002a0200003004140000001800841050000000400018417108290090440203a818a408000000080000001801451040000000e0000001c0060082d41012000000000c4110080f22201000000000720880407901048000000001e00c5203c60824060000001c8220102800061050028a20d812108031820901800c41050018a20c0021041400a2883500c52050028020800038408006008280000006
  | 6, 4 => 0x8020b8810480c00a8082530412056298840a005204000062882000000070010820a001004171020901801401040018020c0000001c0000001644c420200290208003104140000001800000070020a209504248029a2010280000002208804020000001d8a62102800841050018a2080021040c00000016544020200000006005004040062082800000030010820a0000000f1082900800401050000000d4c10481400620828015010400188206004144118a62101800c410500000003885148080062882621052010001c20a0000001400a808200000002c488040000008414000000380000006a608240b80314805826010180000005
  | 6, 5 => 0x29820c00210417182090080084105a408240a005404100062082800000060020a2080021040f1062901304c02050000000ec1300814000000163440203a608240a0000001b1020901800841050018820a000000188220100800841050020a2000000001c0060881000000020018020d4c104814822010100000007002a020800500410000000380040105208804078c10480c000000263440202a018a40a000000030062901e34402030000000600210414006288280000002c60824060000001c000000352041205000000078c10480c0000003b04c02030010820b8c10480f2020900b14c4201c4082405913108058a62101800c4105
  | 6, 6 => 0xa0000001c0020882b14c42030000000e003104140000003800000030000000ec130080c00a008200150104c8082400005004180000000904402030010820b8831480c000000380000003a820240200310414000000380002105c408240400540410000000390440200a82024038c104804000000252041205000000098810480c000000380002102000000040054041000000018000000700108207901048000042082800841050020a208005004100020882e21452040010820a000000140000003a1484200c8908400001004140000003d204120500000002005144180000003d20c520500000002003104170aa810252041205
  | 6, 7 => 0x280209855408100062082904402000000000e000000118260102e34402030028a20d8810480c000000200000007002802080000001400620828014010400180204c130080c0042082800000020000000a000184080042082e2041202c018a404000000140000003800000050000c20b911008071020901b14c42050000000c0000000c00000010000000200298202000184171820901000c51050028020800414413102090080000005c888040400000011826010163041203000000004110081400a8082104402050000000c005404100001082d00c5205a018a40a0000001c0000003800000070010820a0000001c006008300105104
  | 6, 8 => 0x1481048140000001d3041205a608240ac13008169820902800000020018a209855208008220101000c41050000000e0000001c002008280000002c4082404411008048220101e2041201000000024110080c0062082e3041203002802080021041400a808200105106a418a40b80314808000000080000002c620a402002104140060881000000030000000f4810481400a2883600c52030001c2064110080c822010100085100c018a406000000171020900644c42020000000a000084140042082b04c02050000000a0000001c8220100620c5203c428a40950434804006208080000002629884060000001c00a2883000c5106
  | 6, 9 => 0x9951008080000003000841050000000400000014000108280000004c428a40800008414002008280041102a090840b9110480000a4080000000030000000f812108008220101e2041200002a0208005404129a20102d344020500280200c53108072262100e04062020000000e0000001f1020901800000020000000e00414413222010100000006c2aa04000000001b0aa8102314c4202ca988404003004080062082800841050008020a000000100062881000000030000000c0010440a8062902800000070000000e0000001400a608300000005a418a40a0000000e9020902b14c42050000000e0000001c00a0082000c0106
  | 6, 10 => 0xf8d10080800030828000e1056098040a0000001b1820901000000000000000f483148140000003000c510400000008005004198a62101e30412020010820a0000000b182090190440205ca88040400540410006288262145202c60824058810480c0042082800000070008220a0010040b1a42100000841050008020a000000100000003e20412030000000e000000158260101800000060000000e0000001c000000390440203c6082406000000100000003630412030020a2080010040c006288200140104002a020241100814000000380000003c418a40400038414008288000000005c40824078831480c006288200145104
  | 6, 11 => 0xf4d1008140042082904402030010820b8554080000a808200000003c018a4060000001c0007082b04c02030010820a0000000c0082883000000050000000600310417182090180000007a408240a411008140062882615482000000000e004144100000002800021020000000e0000001c0001082800000070008020a005404100000003800000070010820a000000140000002800000070000000a004144130aa010000105104a608240a000000180000003800000050000000e003144140082882520c52050000000c002104140000002800000020018a20c0000001c0000002800000040028020800104402902090280000001
  | 6, 12 => 0x4290840191210800008288220480200a408240a005404040060083000000050000000e002104140042082800c01050000000f8d10080c0082882001401040010820a0000001c0000003801401040008020a005144198a62101800c4105001082079110080a906290280084105000000020000001f0aa610080000003c020a4034c1048140000000e154c2010020a2000000001c00070828004010300000009852008000000000800000060000000f4031481400000038000210300280202002104140042082d30412050000000e00210414002008280006102002a0208411008140042082800401050000000a0000001e902090280000003
  | 6, 13 => 0x420b4c1048140000001000000030008020a001004140000002e20412030028020d4010480000a2882000000060000000e0000001c000000280000007002a02080000001c0000003520412050000420a003144118260101d304120520880404c130080c8220101e44c42020000000e0041441b1820901e20c5201208804060000001d8a62101e44c42010010820a0000000c0000003b14c42050000000e000000140000003800c01060010820a000000131020901001501042088040a0000001800000030000e1050000000f8031480c0000003000c5106a688040a005004071a20100000841050000000e00540410000000365080200
  | 6, 14 => 0xe005404100001081e21452020018020d855408040060882800000070000000e411008140042082904402054208040a002104140000003304c02030008020a0000001c00a008200150104c018a40c005404100000001621452020000000e000000148220102d00c5205002a0208003104140000003800c5106001882078831480e90209028014010062988406003104140000003d20c5205000000040000001c8220101d20c5205c2a80403481048140062882000411050000000e00100414000000165440202c8880405802148000000003e20412030000000f8d10080c0062882314c420562988405953108098260102800c4105
  | 6, 15 => 0x20a2080000000a9820902800c41050028a20c003104080000003104402016098040a0000000400200828000000200000006000000131820901000000070000000e0000001c0060082e20c5202c6880406411008171820901000841050010820b403148140000002e30412030000000a000184169020902800c41050018a2098c10480c0000001615502010000000e00540413286010080084105c40824020030041400420828000000520880404003144080000003000c51042088040a000000140042082800401050000000e411008148220101e155020100280208005404130062901800c0106a608240a00000014004288000000007
  | 6, 16 => 0x1802040000000c0000003800401050010820a0000001f1820901e2041202ca08240400540412982090280000004000000094c1048140001082b14c42030020a2080021040c0000003800c5104c418a4060000001c0000003d30412050000000a0000001800a60809044020500000008001004170aa0100800021020000000e00000014000708100000006002a02080054041082201010000000560980402005304180062082800401050000c20a005404131820901904402030000000f401048030aa8100e2041200000000098031480c00a8082304c02020000000b8810480c0001082800401010000000641100804000000280040105
  | 6, 17 => 0x60000001c0000002800c41050000000a0000001c000000200000007c018a40200000014000000380000003000000058831480f1a20101800000070010820a002104171020901904402020020a20d80314808822010080000005002a0209911008040082882000c4105002a02094c1048140042880001051060010820a00540411826010180000000000000074c10481400a2883500c52050018820a000084140000002000000050000c20b8d2108000060082e30412020018a208000000140020082800061050000000b95310808000000300000002c608240600314410000000065440202ca9884058810480400a008200084103
  | 6, 18 => 0xc418a4040000000c0060083000000030001c20a0000001c0000001e2041202002a020800000008006288280084105208804060000001c0000001e00c5203a418a40b8d10080c0020881000411000000000e0000001c0000002000000050010820b855008018a62102b14c42050000000e411008032262101000000070001c2060051441800000006344020120880406001004140000003801501040000000f8c10480800a00820000000500000004000384140000002534402050000000f8c10480c0000001001501000000000e0041441800a0082000000070000000b9531080a9020902e20c52030010820b8c1048040000003800c5104
  | 6, 19 => 0x65041200a00804020000001a982090280000007
  | 7, 0 => 0xc080c403802148000000003e1109200c2a804038c1048070aa8100000c51040000000e000000170aa410061540200609804040000000c008288000000003c88804040030040c0000003630412016298840a0010041400a4080634842000029a2040000001c0020882e140e2020000000a0003840d8a621010000e102ca988404000000180000003d200620000000000000000118260100e14c020100000007850088072220100644402010018020a000000180000001e20c52020d1084004110080b18201015000e2010000000c1601880824011000000000500004204005304069001100000000000028020980314808000000380000002
  | 7, 1 => 0x42038d1008040000002e4440201c8880401855408000000001104402020018a2098c00880800208810684020260980402812008000000003600c52020008220200300408000308180000006001882020000001f1020900000000060000000e000184080000002000c51030000000a0000001b084090000002105000000080030040834401000000000600000008000000180000002000000050018a2060030040b222010000006103a818a4020000001800010818014c1010900c4000000000ea080900000000060000420000018408822010061141202c6082404000000140000003000061050000000f8c10480400a608080000004
  | 7, 2 => 0xa00000018000000100006103000000078d2108000001082e20412010000000a0000840d0a42100000000070018820a00000014006208180000005c60824020000000ea060900800000040002c204005404070aa0100000c0105c68804020001841718209010000e1050000420b50310804000000200145104c608240200000017102090000006105c2a80401940188071a20101000c010300000008003104158a62101654c420200000008411008140007081800000040000000b88100802982010080000004a018a40a000000132020900800021030500440185540804000000100000006a8212401911008080060082e2440200
  | 7, 3 => 0xa01824020010041400200828000e1022088040588414804000000152040200429084001a3008080001082e04c4202c4880401884148040062082800000060000000d8031480b0a01100001051040000000c0031440c0000002000000060000000b855408030a0710080084100000822060000001000420828000000400000006003144140000002800000070000000841100804000000100040105609804040000000c0003081800c01050000000b803148070003100620c5202c2a98402000584080000002000021020000000c000000140000002000061030500c4014000880400608818000000700082200c1300806a0201000000a100
  | 7, 4 => 0x28020800000010000000180000000000000080000001c0060082e20412020000420600000014000000200000007a001c40350404803106290100000004002a0208000084148220100904402010000420b504048000062081e00c5201a82024038d21080000070818000a1000001c20a003104158860100b04c0201c2a804018021480000208818000000600000000000000100000002e1002202c080c400003004150240100620412000000000b482008029820100d30022010d0804000000001c000000310440201000000000000001c00a6080e3041202000000078d2108031a20100000000040000000a0021041400a008080006103
  | 7, 5 => 0x8220ac53108080062082800c4105000000080000001b2242100000c41020000000b4c1048140000001604842000000000c00000018822010080000003002a0208005404110240100000021050000c20b803148040001082800c11030000000c000184158020100800000070000000a000000171820901204802000001c20a0031440f0aa8100000c5104c2a80400000000080000000800000060d188405480288000000002634402000008020b8d1008080000002b10c0202ca00c4020054040400620828015010100000008001004000000003d300620100000009483148158a62100a0040200000000080003840d0a4210064484200
  | 7, 6 => 0x802039510080800a808080000006a800c4020031040f1a2010106880200c4082404005004000020081800000030000000a0000001a98011008000e1030000c20a000184158a62100e44c4201001882060000001800000028000000700000009855008040020082e20c520200280201911008040000002e1002200c2aa04014003880400000020480e20100000005881048070a6010080000007a8108401941048042401100868c0201030044040003840f0aa8100000000070001c20b911008030aa4100000000050000000a000000131062900d30022012088040400000014822010000000005000000060010040b006290100148100
  | 7, 7 => 0xc408240000000014000000300000005c418a402c53108070aa0100e44c4201000042040000001ea084900644402000d10840000414410000000380002101a82124000030040c0000003801401040018020a0000000c2c0710121080200c6082405504348040000003000000050000000d8d2108032a6210104806201002a020800000010342090100006103c081c404411008040c011000000000500000008000000029a20102e21012002088040a00038417006290080040102a818040200540412980310090440200000042018c404804000000200002105c2804400000084080000002e0085200c20044018c1008040003081e3041201
  | 7, 8 => 0xc8880404000000130042900000000000000c206060088031020900541012000000000f5040480718209008000000720880400003004140003082d4101201ca08240000540400000708180000006000000000000001f004290000000007c68804020000001000a2881500c02010000000e000000180000002e11012010000000c0000000f0aa41000008110060980402000000100000003000000020000c201400188058a621010000000500000006000000140001080800000040008020a00000013122010000000005a8082402000000180000000644c42020028020800514409024010000000004c6082403810188029803100800c4105
  | 7, 9 => 0xd8c1048040000002e040a2000010820a000000072a201010000e102c8880400003004140020880000411000000000a003144131020900801401010018820a0000001c0001081001011000001c20600000014000000162105201002a020000100414000000280000001000000080000840f1062901644c4202a821240085210800000000100000005000000081a100804000000300000002208804000000000c0000002800411050001c20a00000010000000200040103000000080000840c00a0082204802000000000a005404100000003615502010008220788314804000108110440202c68804040000001c822010000002103
  | 7, 10 => 0xc6880401803148040020082d4081200c8880400c13008058a62100e44c420184900400000000140003081e20402002088040a0000000c006008180000006000000060000000f1062900800061020000000e0000001400a008000000007000000080000840c000308180000005a018240200104414000108280000005a000c4000000000c00a808063041202000802060000000f1020900000c5103c88824020001840c0007080800c11030000000d8c0188071a2010080000005a80044000000001800a008080000001a0004400003104140003081644c420100000009481008000000002000000042088040591210800344010006841200
  | 7, 11 => 0xa821a4038d10080800a08816300220200000009810288000007081304c02010000000641100804006208180000004c6082402000000100003081800000050001c207803148040001081d30412050000000b88104800000000362105201c40824020000000b22621016114d202c688040381310804000000280000001002802098810480b1a20100000000050018220a00000016a00310000000007c2a984024110080000a0080800411050000000a000000110a42100644842000001c20a003004170042900604062000000000e000000088220100644402010000000a0000000b0aa410021484200c890840000500404000000100140104
  | 7, 12 => 0xd8d1008040000003e34842000000000c0010440c0000000000000066098040a0010440c006288262041200c48804018d1008001c01100b14c4201c4082403951008080000000801091000018020d9110080000608818000e1030008220b8c10080800a8082000000050000c206000000140000002e040e201000000060000841400a0080000000062088040191100803102090100000004c010a400000000100020082e30412020000000a0001840800000026304120100000008000384048220100304c0201c21824020001840c00a808200148100c200440200000018000000380000006a82124000000001800a808210440201
  | 7, 13 => 0xa001044000000001e5041200c000c403881048069862100e11412020d100401881048040020882801401010700c402c531080b2a62101001401042088040400000014000108100040103c400c40000000013282090080000005c408240400000013222010100000004001002000050041000000008000000400000008000000180007081800000040700440200000014000000300000005a80804020001840f1882900d00c52050008020b881048040000002800061000000000c1a3108040020881e30412020000000d8810480000a8082630402020018020a0e00880b0aa810000000004a4100400c4300804342010064440200
  | 7, 14 => 0x208804034c104817222010062440200629884059531080aa080900e14802000018a20400540410342090000000005c018a404000000180060081e00c52010d080404000000171020900620402000018020a00000014822010150080200a0080402c53108040000002e2440200a80044020030041b1a42100000000040000000c0003840f00629008380620100188204005404131a209008380220200000008000084140062882800c510500280202000000140c01100800000050000000d891008000000002e20022000008220b8d100800822010083806202ca00c40180314804000000200000001a008040000000011002010000000003
  | 7, 15 => 0xa810a4000000001000208828015010400000008411008070801100000c41050018820a00304408000000200000007a808240188404802a001100800411050000000d40300804000000080002102c68804000003840b222010083806202c89884020000840c3420900800c0103001882060001840b0207100e20412000010820a0000000e806010080000006a000c4020030040d0a4210054041201c89084019131080700629010015010462988403913108040003082800c510300000001911008080003081304c02050001c20600304414004208280000006a61884020000001702421000004110360980404c1300808000000180012100
  | 7, 16 => 0x800100404342010000002105002822041a2108028001100800000050000000d853008080000002e24402000008020748100802a080900e44402000020220200500402a003100e0145202ca8044040000000b0aa8100e2105201a801c40388104802902090280000000002a020000000018000000300006103ca0824020000001400420828000000400298202000000040000002615402010000000a00300414000000280000004000000054c3108070aa0100620412010000000c000184140060880e44402000008220200000012a08090000040105000042061a10480000000028000000460080405943008040000002d000a200
  | 7, 17 => 0xa821a4020031040f1220100000411022088040b400188050a421006304120200000004000000180000003800c5103c8880402c5310814008288262040200000802060010440c0000002000c510200180206000000000000003000000040000000400000010000108280006103c6282404000000080000003d00022010000c20681200800000000380040105c418a40385540800000000080000006c6880402000000100060881e54c4202c2a9040181310808000000380101101ca880404000000130aa41005400e2012088040180214800000b08100000006c2a9840391310808006088180006103c2aa040200210417180310080000004
  | 7, 18 => 0xa000000043420900000c5105002a02098d210800000000200000004c080c4038c1048040001081e30412010000000a003104098860101000000060000c20a000384150a421006048420000000008000000148220100e30412020000000a0000001728601008000e105c888040340018805024010000006103a801c402801008000000000800c1103000000040050041000a8082000000042088040b8c1048040000002000000040000000f850088040003082800000040000000f403148170840900000000060000000a4110080b1a20100620c5201c6880400000000180000003e00c52020000000d90104800000108280000005
  | 7, 19 => 0x4001044030a07101630412010000000e0001840c0000003000c01050000000800000008000000080002103a6082403881048040060082800000044090040000534408000000200002105c210240000018414000000300150104002802098851480b0a60100e4440200c68804038c0088040001081800000040000000800038414000000210440202c010a40184008802804290063484200000802060000000c00010818684020007004404002104140000002e44402010000000400000014000000300000005c29004000000840c00a6080800000050008020a0031040c3462101634402020000000f91210800822010000006105
  | 7, 20 => 0xa418a40a000000140000000800000050000000d9531080b0aa4100620c5202c2a984020010041400000010000610300080206c531080722621008000e103c2a98402000000171a201008014c10162988403881048000000002304c0202001802020001840c002088180000004c420a402000000180020082800061010000000c00038414000000280000003c2a804001a2108000060081001051002088040185530806802010052084200c690840000000014000000321080200c010a40000000000000000000006102c6880403881048080062082800401030000000988104804006008180006101000000080043440710209008480a200
  | 7, 21 => 0x2802000000001f1082900800121010010820a000000140001082800000060000000b4c104814008288200150101c2a8040000000012a060900800c01032088040000100417182090153041201c2a80400000000100003082800000040002c205855008040003081800000060000000a000484040000003000000050008020a003004158a621010000e103c40824000000001f102090165080200a8202403881048040000001800000070000000b951008080c011000004110500004206001044158a62101000c4105000042004110080000200816244020000000008000000140001081634402000001c20780214802802010080040105
  | 7, 22 => 0x420b855408000001081800000050000420b85540800000000053440205001802078d1008030aa81008000000600000009880088000020880644c4202609804040000001b202090063002202ca8804044110080400030818010510420880400852108000007081e44842000000000e0000840c000708180000004c010a4000000000000000010580e2020d082400000000132020900e040a20060980402001004040000002000061030028a204000000040000002800000040008020a411008080000003800000050000c2000000001c000000300140104a408240b8053480a9820902e140a2000000420394300804822010063440200
  | 7, 23 => 0xc4082401853008040000002000000060018220a000000100003082e01052010018a206000000100003082800000030000420a00000018000000300000003002902000000001d0a4210000002105000822079131080b0a0110010440202a4004400001004140000002000021020000000800000013006290100040105a818a40200000018006008280000004000042079110080000010818480a2000000000a00000010000000280041100000000080031440b0801101000000040000000a000084098020100d3440205a000440388104800002088100150104c420a4018d100808006008280040103002902000000001a804010062041202
  | 7, 24 => 0xe0031040c000000100150100a408240b88104800000000263040201c2a80402120088040020881000061050000000b912108000000002000000030000000d5031080400a8080620412020000000a0003841718809008000e103a018a402c13008080000002d20062000000420a0010440c0000002e1101200c4082405880188000000001000411030000000800000008000000100000005c40804000000001000600828000e101c88804020000001c000000280006105c68804040001840c000000300041102a8202401850088080000002d410d2010d180402000184080000002620c520262988404000000168003100e3484200
  | 7, 25 => 0xc003104171a20100800000060008020388104804000000380006103c6880404000000170aa810080140101002a0208000000132220100314c42020018820a0000001e8062100800000060900c4020010040800000006008520000080202000000180000003104402020008220a0000001c00a808261540200c4082400001004140003082e00c5202c2a804020000000c000000180000003a6004403855008040003081000411050000000c0000001aa080900e244020040900401504048000007081e30412012088040200100415024010000006103c018a4020000000b0242100304c02010010820a0000000c000108180000004
  | 7, 26 => 0x2a02080054041000000028000e1030008020a1a10080400000030014510240900401504048031020900801051010000000c0000001c0060082e210520100000002c13008070aa810062041200c2aa04020031440c000000200000000c2aa04038831480b0082900e14c02010018a2060010440c006008180084105c4082404000184170aa610086840200000000098d210800000000300000007a81804020000001c0000003d00402000018a20800000014000000280000005c408240000210417282090080000003c600c40589100800000000362002200a800c402000000000062081800000046298840a0001840c0020080800c1103
  | 7, 27 => 0xc8880404000000100000002001501010008020a000000180062081d400220000004204003004140000002000000050000000c000084072220100314c42050018820ac531080b2a6210100000005c48804000000001b102090080002102a6004402411008080062080868c420162988404003104140000003000000020028a20980314808000308280080100c6082404c130080b108290080150101a601c402000000180060082800000070008220a00000007102090000000005c29004000010040d8a62100e34402020000420b9131080400828808000e102000000018d1008000000003000000040000420a000084170a07100800c4105
  | 7, 28 => 0x4000184080000000e5080200c229a404c53108071062900e04c420162988402000000140003080e1548200609804058d10080b102090080150101002a02080050040400a0080e20c5202a40824000e00880b2220100800401050000c20600300417100310000002100000000054d300808000108100000006609804020001841400000028015010000080206000184169820900800000060028020841100802a086900800021010000000b8831480400a288210440200c010a400c010080aa08490054006200c010a4004110080708609010000e105c21824040000001000000028000e105c018a402000000180000002800c4101
  | 7, 29 => 0x2a0201504048000000003d0084200c2a98402c53108040062082904402000000000a00000003004290065080200c000c404411008072262101541092000901c4020000001c342010083806202c018a4020a00880318209010000610200000008000000100000003800c4103c48804014c03880718209016010d201c20044020000000c0001081e5440202002802080000001800a0082000000010000000a00018404006008280000004c2aa04004110080400428800000000540900400005404100000002e2041202c60824020000001800030828000e1050001c20ac13008040000002d41012000000000a00540404000000365006201
  | 7, 30 => 0xca00c401913108080020082e34402020000000c000384140007082801401040008220600008408006288200000005c420a4020030440c0000002800000060000c2060a0188030a011000000000600280203911008080000002068c42010000000c000000102c0110100000006c2a804038d100800004208280006103000042078d100806a02090080084100621804020000840f084090000000002a8202402c531080b2a621016148020020880405941048040020082e3145202c89084000000001400010816204120100000002000000100000003000c5106000000080000840c0020082a00402000018020548104816980710080000005
  | 7, 31 => 0xc88804018810480b0062901000000070018020b91100800000000181802201409004000000001c000000300002105a0082403501008031a20100644402010000000e000000198260102e504120220880402c53108072262100800061030000000f8d210803006290080150101429084019121080000000028000000100000007804248000000002801501040018220600000014004288061540201c6908400003104171a20101000000070000000f40314804000000200000007c418a4020030040c002088280000007050044000000001800a008210440200c2900400000000140062881800c01050000c2060000001400a8082000c0103
  | 7, 32 => 0xc8908400000000143420900800c4105c081c40200300404000000180000003000042068120080000a0082000000060000000a00000012a080900d00c4201c2aa04020000001c0020081801501040001c2060000000b0aa01000004010300000008000084158260100e204120003004402000384088220100000c41030000000c411008040003082e00062000028020188104800000000254080200000000024110080700429005404020160980402000000100060081800000070500c4018c1048040000003e00c52010000000c060088080000002800c5105a8212400005404070880900000000022088040400008417102090000000001
  | 7, 33 => 0xc600c40395100808000000200140100c6082402000000040000002e2440200002a0208000384168001100634402000000000d85540803122010000000004a408240b8d00880b1a20100800000010000000c00018417000310000000003a821a4020000000800000035400a200a418a40a0000840f222010100000004c48804000031440c00000020000000100080200003104170aa61008000000700000009855008040000001000c01060000000b5042480000828826155020142908401912108031a20100001401000000000e0010040ea060100e20c52010000000c0000001400000028000000600000008000000110a421000000e102
  | 7, 34 => 0x8020a00104408000000364440201c418a4040000001c0000001b04c020100082207500088048220100000c410520880400000000140000003a108020000082206005404108220102e0406202c6082405802148000060882800000030000000b883148040060882800c010200000007400188028062902e500620100000008000000140000002630412020000000d911008018a62101000c41030018020a000000080000001800c41050008020a00000012804090010440201a8004403850288000003081e15502010001c2079110080800a8080001051040001c2040000000f0a01101000411050010820a00414400000308180000004
  | 7, 35 => 0xc890840000310414000000000002105c40824010d3008070aa4100630412010018a2040001840c0000002630412014290840000000010000000180000005c28144000010040b080110154006201000000080010040f1820901000c510300000008000000140000002e4440200c8880402411008030860900e4440201c6880405802148000062882800c01030000c2040000001b1820900a0480200a821a4020000001400a0082000000060000420a005404100007082e3440200ca8804040001840d826010154006201000000080000001f1062900e40412012088040285210803224210000000003c018a4038d100804000000200000003
  | 7, 36 => 0xc400c4000e0188040000002e1402202c6082403855208000000001000000050000c20a000084172a20101634402020000000f8810480800a8082000000040008220b81018800000000321484200c408240191210800000000100040103ca00c401502148000001081800000030000000e0000000c000000280000006c89884058d1008071801100800c41050000000b881048040000002204802000018020a0010040c0000003800000000000000185530804342090100000005a8004402003144040000003e2002200c68804000000840b0886900800841050008220785008800000000262440200c4082404001044010a4210003802201
  | 7, 37 => 0x20880403401048040000001e00c5202c88804018c1048040003082800000040008020a0010441400a408000084105c48804000000000c002088181802202ca00c40200500410000000280000005c2a80402411008058a62100800c0103c898840350100800006088180000004c018a4020041441318829008000000309004400003044080062080800000040000000f48314814000000200000004a61804020031440e80011008000000362988403913108072220101000000030000000e000184140062082e2440200a600c402001044140000003e34402010010a200001044171020900e00062010018820585530807102090080000004
  | 7, 38 => 0x420a8120080000000016404120100000006000184140003082e1550201c8082402000000100000002000c11050000000e41100800000108180000007c010a400000000140000002000000050008220a00000019024010000000004000000080031040e804290000141102000000080000001c2403100615482000001c2060000840c0003081d00412000000000a000184080062881e204120100000009881008031020900104402020000000f940188058a62100e44c42010000000d4c1048140000002000000060000000c000000180000001d400e2010000000b4010480400a40801044020200082204c1300808000000300140104
  | 7, 39 => 0x4000000068007100d400e20140080400000000198260101000000040000000e00000018000000280006103c6082403891008000062080e24402000000000c005144131a20100000c4103000000040000001a9a20102801501040000000885210803224210000000005000822034c30080702421000015010020880404000000140003081800021032088040241100803106290080000004000000094c0188070aa010060085200a001c4020000001000000006204120000280200000384140003081000000030000000a00000008000308186841201002a0209913108080000002800c0105000000080030041400a088163484200
  | 7, 40 => 0x20081e01052000000000a00000013222010100105100002802098c10080b1062900800000072088040188414804000108161540200c400c4018552080312201000000000600000008003104170003100000000060001c20b40100806a040100300402010000000a0000840c0000003000000050000000a0000000c000308000000002a408240a001044080007081800000070000000e0000001f10209016348420000000008c13008140000002800021030000000c1600880aa080900650c02010000000188314808000000200000005208804041a300808002088180000003
  | 8, 0 => 0x4202000184000000002000021010000000a000284000003080000000030018a2040002840000208808000210200000008000384040020080800000040001c202003104140000001800c5101000042020000001400000028000000500080204003104080001080000000050000000a0000001400828800015010100004200000000140000002801501000000000c004044000060881000000060000000a000000180000002800000020000000a0000001000628828000a1000001420000414400000000200000003000802000031440800000020000e1010000000a000184080003080000000040018020a00018404000000100150100
  | 8, 1 => 0xc20000008414006208080002100000000060031440400000028000a100000000060050040000070808000e1010028020000000014000108080140101002122000003840800000028000000500082204005304040020880800411000000000a004144040000001800021020001c202000384040000000000000060000000c001004040003080000c410500000008002004000062081000000030018a202003044080062081000000030000c200001044000082880801011000000000800310404004288000000006001822020054040000208800000000500080202000000140020881000000030008220200008400004008000002100
  | 8, 2 => 0x2022000000001400620828008410000004202000000100080880000000050000000a0040440400050800000e105000000080000000c0000001801501010000000c00048400000508000000004002a020000038404006208100081100001082000031440400600810004010500102200000084000003080800000040000000a000000180042880000401020001c2040030440400030810000000400188202000000100020881000401050000000a000384040000002000021010018820200038408000000280006101000000080000001000a8080000021000000000a000084140040080000021010018a20400018408000000200000006
  | 8, 3 => 0x80000001800608808000000300014200001044040042880000c11020000000a0000001000000028000000500004200000000040020881000c110100080200000184140000002800061020000000a00104404000000200000005000000080021040000050800000a1000001c20a00000014000000200002102002a02020000001400420800000000600280200005004040000003000021010008020000500404000108100002105001802040000840800030810000a1000008220a00300404000000280140101001822020000001000030808008510000082204000000140000002800000050018820200214400000000280040102
  | 8, 4 => 0x82200000000140082880000000050000000a0010040800000018000000400004204004244000000001800000040000000400104404000000280006100000042040000840000030808000000400000008000000180000001801011000000000800404404008088080000003001082000020040000000020000000500000008000000140040080000851000000000a005304040000001800401000000c200003004040000002000000050001c204000184000000002000411010000c2020000840000000028000000600080204000000000007080801091000000000800008404000108000109100001022000000001000000020010d101
  | 8, 5 => 0x4204001004080003080800061000000420a000000100005080001481000018820200000014000708100000004000000080000001000000028000000500000002000084080020080800811000000000c003104040000003000c410200000008003144040020880800000040000000800300408002088280041100000000080000001400000028000210000108200000000140000000000000020010220000314404006088280006100000000080001840400000018000e1020018020200000000000908000000005000000080000001000090800000610100000004000484040000002000000040010820000038404000508000041102
  | 8, 6 => 0x24202003044080009080800000000000420400000014000000280140101000000080001840000000028000e1050018220200210400000108080000001000042000003840800070810000210200000008005004000000000800000060000000a00000014000108080006102002982020000001000000028014810000100200003004040000002000c01010000000a000000080020881000411000000c200000000140003080800000030000c202000000100060081000c4101000000040010440000a0080800000040000c2040000001400a00808000000300180202000000100084880000000050000000800434404000000180000005
  | 8, 7 => 0x42040000000c00030800000210000202200003004040020880000000000020a200000000080000002000021010020a200003104140082880800000040001c20a000000100040880000c41020000000a00000014000708100000003001002000000000c00000028000e1020018020a000000100003080000061020000c20a0001841400070808000610000000006004044040000002000411000001c204000184040000000800401000000000a000084040020080000000050000000a0000001000a8080000000010000000800520400006288280040101000000020000000c0000003000000050008220a00008404006288100012100
  | 8, 8 => 0x8020000100404000108000040101000000060001840400000028000e1010000000800104404000108080000005000802040003840800208810000a1000000000c002104000040080000401010000000800434404000308000006100002902000000001400070808008510000000002000084080003080800411010000000a003104080020080000000040000000a000000080001080800c1102000822040003840800000008000210500004200000000100000001800061020000420000000010000708080101101000042000021440000000028000000500080204005204000001080800000030000000800038404004008000040101
  | 8, 9 => 0x60000001400000028015010000000008000284000000002800411000000000800000014004008000084100000042040054040000a8080800c51020000c20200000014000308000000003002982020000840400090808000000000000006000384080001080000000040020a200004144040000002000000040020a202000000140007080800061010000c200000384040000002800000040018220a00018404000708080000003001002000021440000070828000a1000018220400000018006008100000004001082000000001400a0080800000030000c204000084080000001800000030000420000300404006008080000003
  | 8, 10 => 0xa00500404000000200000005000000080000001400a00800000000400014200000084000042880000000030000000c00000010000000100000004000142000031440800000028000a1000000000a0031040400608808000000500180204001004000001080000000050018a2020050040000000020000610200000006000484040000002800061000000000a000184040003080801011010008220a003104080000002000411020000c20400000014002008000012100000802000001840400200828000e1010000c20000304408000000200002100000142000000840000000020000210100014200000000100001080800c1101
  | 8, 11 => 0xc202002144000000002800851000018a20200104404002088000000004001822020010040800a08810010110000000008000284000040880000061020021a20200500400000000180000005002a020000008404002008080000005002a02020000000c00a8080800000050000c200000184140003082800021000000000c003004140003080000021050000c20a00028400006008100000002000822000000000c00200800000210100004202005404040003081000c1102001882040000000c0000002000000040000000a0000001400000028000210200004200003044040000001800000050000000a000084140000001800c4101
  | 8, 12 => 0x20a2020010440800000028000000500024200000084000000002800000050000000a0000001000000028000000500004204000000100060080800801000000000a00000014000908080000006002802000001840400828800000000500100200003144040001080800021020001c2020021040000000020008110000108200001044000000002000401010000000a001004000000001800c41010000c20400204400000000280000005002022020000000c0000002800c0102002022000002840000000020000e10100000000000000100000001800000050000c204004144040020080000411000018020200000014000708100006100
  | 8, 13 => 0x40040440000408800000e1020018020a000000140020881000801000000c202000184040003080000000050000c20a0000001800030800000000600000006001044040042880000000060000000a000000100000002000c5101001882040043440400000018000e10100000008000000080084880000061000018a2040000000c00600810008110000100200000084040001080000c5101000000060001840800030800000e10100180202005204000003081001401000000000a000184040020081000c41010029a20400008414000000200002100000000060001840400010810000e1010000000800000014000000200101100
  | 8, 14 => 0x82202005404040000002800c110100014200000084080020081000851000000000a000000100062882800000040000000200038414000708100150100001822020000000c0000002800401010000000a00000010004008000006102000242020000001000010800000610200024200000184000040080000061010000000a0000001000000028000000500202200000184000000002000000000000000800424400004208000140101001882020054040400620808000610000080200000000140001081000401050000420000310408000b0810001210000000002000084080000002000401020001c20a000000100060080800c4101
  | 8, 15 => 0x40000000c000000180000001001002000001840400050800000000400080204000000100020080000061000000000c005204000000003001481000000000a0010040400420800014c1010000c204002104000001081000411010001420000000014008488000000005000042040000840400400800000000400000008000184140000003001011010000c2000000000c000508000006102001082000031041400000028000000400080202004144000000000800000050000000200048400004288000109100002022020000840000828808000000500000008001044000000003000000040000000a00000010000108280041100
  | 8, 16 => 0x8000084080000002800000060000420000100404000000180000005000822000000001000000020004110100014200003104040060080800411010021a2020000840400000020000000000000008003004040000002000061010000c202000084040020881000000050000000a0004840000000028000000600180204000084080000002800000000008220200018408000708100145102000802020043440400828800004010500000008001004000000001000c51020018220a0000001400010808014c101001822040000001400000020000000400004202000000100062880800061020001420000048400000000200000004
  | 8, 17 => 0xa0000840000628810000000000082202005004000001080000811000002420200008404000000280105100002902000000001000a608080000004000042040030041400000020014c101000000060021040000000028000000400000000000384080001080800121010010220000008414000000300006102000042000001840000a60808000e102000802000030040400000020000e1010000000a00000014000308080000006002a0202001004080000001800401000000000a000000140000000000c01010000000a000000100020080000851000000000a000184040082880800000030018820400000014008288000000005
  | 8, 18 => 0x3004080000002000c010200102200000184140001080800061000000c20400104400002008080000005001882040000001400030800000e1020000000a00000010000000280000004000042040000840000200800000e1010000000c000084000020880000000020008220a000000140003080800000050000000a00018414004088000006100
  | 9, 0 => 0x28000000200000000000000040000000800000020000000000000000000000100000000000000000000000400000028000000000000004000000000000000800000010000000400000004000000280000002000000040000000400000000000000000000004000000040000000000000000000000a00000000000000080000001000000040000000400000008000000000000000000000040000001000000010000000400000000000000000000000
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
  | 3 => 12
  | 4 => 73
  | 5 => 440
  | 6 => 1019
  | 7 => 694
  | 8 => 227
  | 9 => 19
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 12
  | 5 => 255
  | 6 => 1221
  | 7 => 2618
  | 8 => 1187
  | 9 => 46
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 9), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 9), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 9), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 458, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 432 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 444 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_444 : ∀ i, 444 ≤ i → i < 456 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 458 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 456 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 458 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 (range_split tagChecked_144 tagChecked_156))) (range_split (range_split tagChecked_168 tagChecked_180) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))))) (range_split (range_split (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276))) (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 (range_split tagChecked_324 tagChecked_336)))) (range_split (range_split (range_split tagChecked_348 tagChecked_360) (range_split tagChecked_372 (range_split tagChecked_384 tagChecked_396))) (range_split (range_split tagChecked_408 tagChecked_420) (range_split tagChecked_432 (range_split tagChecked_444 tagChecked_456))))))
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 73 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 73 → dat.check 4 i = true := (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split (range_split z4_36 z4_48) (range_split z4_60 z4_72)))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 440 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 8 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 440 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204))))) (range_split (range_split (range_split (range_split z5_216 z5_228) (range_split z5_240 z5_252)) (range_split (range_split z5_264 z5_276) (range_split z5_288 (range_split z5_300 z5_312)))) (range_split (range_split (range_split z5_324 z5_336) (range_split z5_348 (range_split z5_360 z5_372))) (range_split (range_split z5_384 z5_396) (range_split z5_408 (range_split z5_420 z5_432))))))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1019 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 1008 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1019 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 z6_72) (range_split z6_84 (range_split z6_96 z6_108)))) (range_split (range_split (range_split z6_120 z6_132) (range_split z6_144 (range_split z6_156 z6_168))) (range_split (range_split z6_180 (range_split z6_192 z6_204)) (range_split z6_216 (range_split z6_228 z6_240))))) (range_split (range_split (range_split (range_split z6_252 z6_264) (range_split z6_276 (range_split z6_288 z6_300))) (range_split (range_split z6_312 z6_324) (range_split z6_336 (range_split z6_348 z6_360)))) (range_split (range_split (range_split z6_372 z6_384) (range_split z6_396 (range_split z6_408 z6_420))) (range_split (range_split z6_432 (range_split z6_444 z6_456)) (range_split z6_468 (range_split z6_480 z6_492)))))) (range_split (range_split (range_split (range_split (range_split z6_504 z6_516) (range_split z6_528 (range_split z6_540 z6_552))) (range_split (range_split z6_564 z6_576) (range_split z6_588 (range_split z6_600 z6_612)))) (range_split (range_split (range_split z6_624 z6_636) (range_split z6_648 (range_split z6_660 z6_672))) (range_split (range_split z6_684 (range_split z6_696 z6_708)) (range_split z6_720 (range_split z6_732 z6_744))))) (range_split (range_split (range_split (range_split z6_756 z6_768) (range_split z6_780 (range_split z6_792 z6_804))) (range_split (range_split z6_816 (range_split z6_828 z6_840)) (range_split z6_852 (range_split z6_864 z6_876)))) (range_split (range_split (range_split z6_888 z6_900) (range_split z6_912 (range_split z6_924 z6_936))) (range_split (range_split z6_948 (range_split z6_960 z6_972)) (range_split z6_984 (range_split z6_996 z6_1008)))))))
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
private theorem z7_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_684 : ∀ i, 684 ≤ i → i < 694 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 10 684 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 694 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156)))) (range_split (range_split (range_split z7_168 (range_split z7_180 z7_192)) (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240))) (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)) (range_split (range_split z7_300 z7_312) (range_split z7_324 z7_336))))) (range_split (range_split (range_split (range_split z7_348 (range_split z7_360 z7_372)) (range_split (range_split z7_384 z7_396) (range_split z7_408 z7_420))) (range_split (range_split z7_432 (range_split z7_444 z7_456)) (range_split (range_split z7_468 z7_480) (range_split z7_492 z7_504)))) (range_split (range_split (range_split z7_516 (range_split z7_528 z7_540)) (range_split (range_split z7_552 z7_564) (range_split z7_576 z7_588))) (range_split (range_split (range_split z7_600 z7_612) (range_split z7_624 z7_636)) (range_split (range_split z7_648 z7_660) (range_split z7_672 z7_684))))))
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
private theorem z8_216 : ∀ i, 216 ≤ i → i < 227 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 227 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96)))) (range_split (range_split (range_split z8_108 z8_120) (range_split z8_132 (range_split z8_144 z8_156))) (range_split (range_split z8_168 z8_180) (range_split z8_192 (range_split z8_204 z8_216)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 7 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
def target (x : Fin 7 → Bool) : Bool := (312082531822700054286692258478090143880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114816

theorem PEqualNP.Outside.L_meta_114816 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822700054286692258478090143880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822700054286692258478090143880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822700054286692258478090143880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822700054286692258478090143880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114816.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
