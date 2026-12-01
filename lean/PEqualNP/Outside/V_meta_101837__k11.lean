import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101837__k11_aux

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
def dom : Nat := 0x40004000400040004000400040004000
def goal : Nat := 0x40004000400000004000000000000000
def roots : List Nat := [340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (30, 62), (30, 94), (46, 62), (46, 110), (78, 94), (78, 110), (14, 62), (14, 94), (14, 110), (30, 126), (46, 126), (78, 126),
  (14, 126)]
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
def dom : Nat := 0x40400000404000004040000040400000
def goal : Nat := 0x40400000400000004000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction1
namespace Restriction2
def dom : Nat := 0x40404040000000004040404000000000
def goal : Nat := 0x40404000000000004000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0x40404040404040400000000000000000
def goal : Nat := 0x40404000400000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff00ff00ff00, 56), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0x40404040404040404040404040404040
def goal : Nat := 0x40404000400000004000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (30, 62), (30, 94), (46, 62), (46, 110), (54, 62), (54, 118), (78, 94), (78, 110), (86, 94), (86, 118), (102, 110), (102, 118),
  (6, 62), (6, 94), (6, 110), (6, 118), (30, 126), (46, 126), (54, 126), (78, 126), (86, 126), (102, 126), (6, 126)]
def dictW : Nat → Nat
  | 0 => 0x800080008000808080808080808080010001000100010001000100010001000002020202020200000202020202020000040400000404040404040404040400000808000008080000080800000808000000001010101010101010101010100000000020202020000000002020202000000000000000004040404040404040
  | 1 => 0x80008000800080000000000000000001000100000000000100010000000000020002000000000000000000000000000400000004000000040000000400000008000000080000000000000000000000100000000000000010000000000000000020202000202020002020200020202000400040404040400040004040404040
  | 2 => 0x80808080808080800000000000000001010101000000000101010100000000020202020000000000000000000000000404000004040000040400000404000008080000080800000000000000000000101000000000000010100000000000002020000000000000000000000000000040004000400040004000400040004000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd5f9997fcffecf9e1c7f03f
  | 1 => 0xeffe7fd3fcc3dffe7effcff
  | 2 => 0x3f7ffe7dfff3
  | 3 => 0x10018008003000000010003
  | 4 => 0x2006001000c0000000b00cf
  | 5 => 0x701f809830f100600150333
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x891000c55c010a1001015
  | 1 => 0x1346a022880032e500549d
  | 2 => 0xfe4285fc40540675400ab62
  | 3 => 0xfecb95fd5277fa2447f3157
  | 4 => 0xff56c5fe68d7fc5107f75df
  | 5 => 0xffdfd5ff7af7fe7547fbb77
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xbc9cc4ace504ad1ee4b4dec4
  | 4, 0 => 0x5e860a5ed47316d5a4e0a0bc0614bda7282ded2831414804097b51ec505ec61a5ed48096f5a41ca0b50c04bda9022ded482d6f69c18b7b52085b52707adeb494141680c097b52305bda9052ded481d6f4941cb7b51ee5bda904aded48156f6a41ab6ad20f5
  | 5, 0 => 0x2f680d2f6a4e0a0b52004bda9062ded5a41417b52097b520e505e900a5ed4941417b50c97b520f5
  | 6, 0 => 0xbda904
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xebeffa39d2a3f56140014e911e731cec
  | 4, 0 => 0xf843ead3f13f78cdd7f373f5bf7df391b9e7c7b4b5200e48af27d16da839a4c5922bebd7844cb78a8406e6af81d5c9b372ae3c656807923e6278b50a6195f7ae614777265c6a7d3a490fd27146752ba93cab186b390c05c92ec45473274520e419b8f0fa176445b80a8f65b3093162a0
  | 5, 0 => 0xefaf8e64e2588cffdf596c40dd90d3938a42787985f928335c9c4fb255c78d6034ffe63d287585a613967baa
  | 6, 0 => 0x85f92833
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 2, 0 => 0xef6dad37e7be88f1c22061c08560f5e361708965512f84333805c8b937e705ca36e8585134880c152169c538101ddd8e
  | 3, 0 => 0xfdb82024eb7c2492e3a134ecd9c541b5d6b17f8ad673af7fd1720d09c835501dc0aee02abeaacd43bdf24ad3bdac5a089e5a2b5698ab98229403de6d85f928338125f19d79b1e9b471dfcca6718510ca648fc9c860d9f1715fa8b38d542375ac53cc0e6248c7f72e3d36845e3750a03337428c2f2d0d7cf12aa09d7426b943cc1fc09f711f499b0c1defe0d51d22a167192faf651732fcc40987d0d30625f9de04e47872
  | 4, 0 => 0xff4a3fdcf60398f8f0cba326efaf8e64ee07d590eb6a07ebe8f0b380e68e122fe25fc374e2588cffdf596c40dd90d393dc28f925d2e25241cf84aeb0c72711b9c3fa4bd7c1091408bf33ad07bdb781d2b8f81b3db0e2d1a2ab93530eaa86f962a3ae4bab96d49f268cb054768a42787988720c57882635d685f92833830ad663752fca94668161446427d7cb5f9db92b5c9c4fb25b3894e255c78d604fa4d6bb47b8d2ac3b0fe0b534ffe63d32a646a92975e389287585a622721ffb13967baa11ecbdaf0df8a92c0080b442
  | 5, 0 => 0xee07d590eb6a07ebe68e122fcf84aeb0c72711b9bf33ad07b0e2d1a2aa86f96232a646a911ecbdaf
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 2, 0 => 0x900944
  | 3, 0 => 0xaef15041e50293c684e1
  | 4, 0 => 0x227287205cc50494404e198118
  | 5, 0 => 0xc8449
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 4), (Restriction1.dom, Restriction1.roots, Restriction1.goal, 4), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 4), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 24, 5, 127, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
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
private theorem tagChecked : ∀ i, 0 ≤ i → i < 24 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → dat.check 5 i = true := z5_0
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
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 7 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction4
namespace Restriction5
def dom : Nat := 0x44444444444444444444444444444444
def goal : Nat := 0x44444400400000004000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85404201893882594751592058335816335424, 58, 62)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0x80008000800080008000800080008000
def goal : Nat := 0x80008000800000008000000000000000
def roots : List Nat := [340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (31, 63), (31, 95), (47, 63), (47, 111), (79, 95), (79, 111), (15, 63), (15, 95), (15, 111), (31, 127), (47, 127), (79, 127),
  (15, 127)]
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
def dom : Nat := 0x80800000808000008080000080800000
def goal : Nat := 0x80800000800000008000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0x80808080000000008080808000000000
def goal : Nat := 0x80808000000000008000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0x80808080808080800000000000000000
def goal : Nat := 0x80808000800000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff00ff00ff00, 56), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0x80808080808080808080808080808080
def goal : Nat := 0x80808000800000008000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (31, 63), (31, 95), (47, 63), (47, 111), (55, 63), (55, 119), (79, 95), (79, 111), (87, 95), (87, 119), (103, 111), (103, 119),
  (7, 63), (7, 95), (7, 111), (7, 119), (31, 127), (47, 127), (55, 127), (79, 127), (87, 127), (103, 127), (7, 127)]
def dictW : Nat → Nat
  | 0 => 0x80008000800080808080808080808000800080008000800080008000800080000080808080808000008080808080800000808000008080808080808080808000008080000080800000808000008080000000008080808080808080808080800000000080808080000000008080808000000000000000008080808080808080
  | 1 => 0x8000800080008000000000000000000080008000000000008000800000000000800080000000000000000000000000008000000080000000800000008000000080000000800000000000000000000000800000000000000080000000000000000080808000808080008080800080808000800080808080800080008080808080
  | 2 => 0x8080808080808080000000000000000080808080000000008080808000000000808080800000000000000000000000008080000080800000808000008080000080800000808000000000000000000000808000000000000080800000000000008080000000000000000000000000000080008000800080008000800080008000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd5f9997fcffecf9e1c7f03f
  | 1 => 0xeffe7fd3fcc3dffe7effcff
  | 2 => 0x3f7ffe7dfff3
  | 3 => 0x10018008003000000010003
  | 4 => 0x2006001000c0000000b00cf
  | 5 => 0x701f809830f100600150333
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x891000c55c010a1001015
  | 1 => 0x1346a022880032e500549d
  | 2 => 0xfe4285fc40540675400ab62
  | 3 => 0xfecb95fd5277fa2447f3157
  | 4 => 0xff56c5fe68d7fc5107f75df
  | 5 => 0xffdfd5ff7af7fe7547fbb77
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xace504b4dec4ad1ee4bc9cc4
  | 4, 0 => 0xbda9182ded39416f6a410b7b4e0c505a030202900812d49c1eb7b5205505e030a5ab49c16d5a41eb7b520d5bd69072ded48296f6a404b7b4a0c5bda8f72ded4811416a18097a4a0e5bda904a82f630d017a18297b52075bd69282ded47316f6a3d8b7b520b5
  | 5, 0 => 0x5ed49c16f6a41cb7b520f505ed4325ed5a41417b52097b52505bda906282d4801017b40680bd2014
  | 6, 0 => 0xbda904
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xaaec44739688136029d5ff750873e2df
  | 4, 0 => 0xfee4c2dff89ca2cdf74c120af6b16e65f3d51034eed83125e7cef79fd24341bdd2169246bd238e829c60938e9750404289ff5a7a8901465f8806d40a7afe76f877865dcf69bc59825aac198859bac71e3f26361f3dea7aa938ed9b9a2cb4201e25e73d6c1aab2cee11830c590a693515
  | 5, 0 => 0xd1edc093ba52e634b12ac59f91571ff8867f5c827decbbf3563ac926544f94be4741b5832a8016a425833795
  | 6, 0 => 0x7decbbf3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 2, 0 => 0xd0e9c23cc18efe41bf041fcaa8e1c88c88cecad787b544fa6e7d741c54b1125c4fe608c740748a351e9c6ceb02f79142
  | 3, 0 => 0xf7cc67d1f590aab5f1e1a984e5b5f0a3e1080835deb17ca0d5972f76d1513e72d13b69d9c73ba675b86b5604acd633c9a148298fa09de53a9d9667219b0614e68ecf2ce483221f0f820413cd7df28a3b7decbbf3713bc07b6fe3512a6aee34625f83cc4950a155834ec5c89231a4887c2f7520172d8218b82521c78422a745e11e9a20961dc116d0194064e312d5e2800cb34778090b239107f1e3c902b03df3004791c5
  | 4, 0 => 0xfe1d1808f7c8ac34eef887e9e60b5433e124e068dc347662dc1f419ddb36cdb7d1edc093d119c9fac931a994c66c9ba6c3c80dc8bee27febba52e634b12ac59fb0cab088aae341fda00cacd197aa7f2c943b5ddc91571ff88d9d10ac8d866f5d867f5c827decbbf37d257e7172d225de7081aae46cdca27d68d962da681b3ece649e882361064d2c5e6963de563ac926544f94be523f08734ebf0a7b4741b58343dbd28b39d29fd933664efd2ff860df2a8016a42583379523f168cd17927e9b151aa2ab0761b209036826d3
  | 5, 0 => 0xdc1f419ddb36cdb7d119c9fa68d962da649e882361064d2c5e6963de4ebf0a7b23f168cd0761b209
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 2, 0 => 0x845081
  | 3, 0 => 0x23c79372754080a265306
  | 4, 0 => 0x174194840850a29c3640e35801
  | 5, 0 => 0x64d80
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 4), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 4), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 4), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 24, 5, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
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
private theorem tagChecked : ∀ i, 0 ≤ i → i < 24 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → dat.check 5 i = true := z5_0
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
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 7 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction10
namespace Restriction11
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888800880000008000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170808403787765189503184116671632670848, 59, 63)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0x44004400440044004400440044004400
def goal : Nat := 0x44004400400000004000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85071889824256592437383528925949345792, 58, 62)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0x88008800880088008800880088008800
def goal : Nat := 0x88008800880000008000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170143779648513184874767057851898691584, 59, 63)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0x44000000440000004400000044000000
def goal : Nat := 0x44000000400000004000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xcc000000cc000000cc000000cc000000
def goal : Nat := 0xcc000000c8000000c000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(180775007468838520060420522336136986624, 90, 91)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def goal : Nat := 0xcc00cc00c8000000c000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (27, 91), (30, 62), (30, 94), (31, 63), (31, 95), (42, 106), (43, 107), (46, 62), (46, 110), (47, 63), (47, 111), (58, 62),
  (58, 122), (59, 63), (59, 123), (74, 106), (75, 91), (75, 107), (78, 94), (78, 110), (79, 95), (79, 111), (90, 91), (90, 94),
  (90, 122), (10, 62), (10, 63), (10, 91), (10, 94), (10, 95), (10, 106), (10, 107), (10, 110), (10, 111), (10, 122), (10, 123),
  (27, 127), (30, 127), (31, 127), (42, 127), (43, 127), (46, 127), (47, 127), (58, 127), (59, 127), (74, 127), (75, 127), (78, 127),
  (79, 127), (90, 127), (10, 127)]
def dictW : Nat → Nat
  | 0 => 0xcc00cc00000000000000000000000000cc000000cc000000cc000000cc000000cc000000cc000000cc00000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000000000008800880088008800880088008800880000000000cc00cc0000000000cc00cc000000000000000000cc00cc00cc00cc00
  | 1 => 0xcc00cc00cc00cc00cc00cc0000000000cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x30c0000780f005554000cd9967f03fffffc00fc1ffffe007fff
  | 1 => 0x861c00701e07d0c0000e03c0018660003c079e
  | 2 => 0xffe0007ffff81f00000ffc00001f8000007fe0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffe66d785f3dfffeab1cd996400001c6a800a8000006002a8a
  | 1 => 0xfffff8255aac1ffff0ff55ea7ffffe1feabd4fffff336bc2f9e
  | 2 => 0x1ffffffffffffffffffcffeabafffffc72affea
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x75424
  | 4, 0 => 0xa76425985425986325
  | 5, 0 => 0xa98642698642160864205986420609642159876426
  | 6, 0 => 0x986425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x75dac52e
  | 4, 0 => 0xf7a2f0443809eefd089f29a2
  | 5, 0 => 0xb9d21a13b7ca673d6d1ed63c17ba6b210bf81668053238a7
  | 6, 0 => 0x70f37cbc
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe7bf4ca0e08ca1aab88b005a9e4a1d6c70f37cbc70539c5b040d11df
  | 5, 0 => 0xf6ae9e02f5589a99f1390b08e6fe0ecdd0a2ba96c8f5b261b2003235adc8be2ea989ff5ca8a5c839a4146c62909ab55a8ab5bb727bd113bb70f37cbc5c9192685281818e50f180924b72435f4559a56f437616b441600f853d911ccc3b13fccd2a28228c27ef88ca22be683e219734eb164802630ee5e250
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x14c8
  | 5, 0 => 0xc6403ba32bae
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
def facts : List SliceFact := [(Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 5), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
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
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def goal : Nat := 0xcccc0000c8000000c000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0x8080808080808080000000000000000
def goal : Nat := 0x8080800080000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff00ff00ff00, 56), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0x8080808080808080808080808080808
def goal : Nat := 0x8080800080000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343370285909272428544, 27, 91)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def goal : Nat := 0xc0c0c00080000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 90, 91)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0x44444444000000004444444400000000
def goal : Nat := 0x44444400000000004000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(85404201873997879458524113294466220032, 58, 62)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0x44444444444444440000000000000000
def goal : Nat := 0x44444400400000000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction21.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xcccccc00c80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(181483929024500513837294860457631285248, 90, 91)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xcccccc00c8000000c000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (27, 91), (30, 62), (30, 94), (31, 63), (31, 95), (42, 106), (43, 107), (46, 62), (46, 110), (47, 63), (47, 111), (50, 114),
  (51, 115), (54, 62), (54, 118), (55, 63), (55, 119), (58, 62), (58, 122), (59, 63), (59, 123), (74, 106), (75, 91), (75, 107),
  (78, 94), (78, 110), (79, 95), (79, 111), (82, 114), (83, 91), (83, 115), (86, 94), (86, 118), (87, 95), (87, 119), (90, 91),
  (90, 94), (90, 122), (98, 106), (98, 114), (99, 107), (99, 115), (102, 110), (102, 118), (103, 111), (103, 119), (2, 62), (2, 63),
  (2, 91), (2, 94), (2, 95), (2, 106), (2, 107), (2, 110), (2, 111), (2, 114), (2, 115), (2, 118), (2, 119), (2, 122),
  (2, 123), (27, 127), (30, 127), (31, 127), (42, 127), (43, 127), (46, 127), (47, 127), (50, 127), (51, 127), (54, 127), (55, 127),
  (58, 127), (59, 127), (74, 127), (75, 127), (78, 127), (79, 127), (82, 127), (83, 127), (86, 127), (87, 127), (90, 127), (98, 127),
  (99, 127), (102, 127), (103, 127), (2, 127)]
def dictW : Nat → Nat
  | 0 => 0xcc00cc00cc000000cc00cc00cc000000cc000000cc00cc00cc00cc00cc0000000000cccccccccccccccccccccccc00000000cccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000cc00cc00cc00cc00cc00cc0000000000c0c0c0c0c0c0c0c0c0c0c0c00000000000000000cccccccccccccccc
  | 1 => 0xcc0000cccc000000cc0000cccc00000000cccccccccccccccccccccccccccc0000cccccccccccc0000cccccccccccc0000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccccccccccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000cccccccc000000000000cc00cc00cc00cc00cc00cc00cc00
  | 2 => 0xcccccc00cccccc00cccccc00cccccc00cccccc00cccccc000000000000000000cccccc0000000000cccccc0000000000cc00cccccccccc00cc00cccccccccc00cc00cccccccccc000000000000000000cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc
  | 3 => 0x88008800880088000000000000000000880000008800000088000000880000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00cc000c00cc000c00cc000c00cc0000cccccccccccccc00cccccccccccccc00cccccc00cccccccccccccccccccccc
  | 4 => 0x88cc88cc88cc88cc88cc88cccccccccc8888cccc8888cccc8888cccc8888cccc888888888888888888888888888888888888888888888888000000000000000088880000888800008888000088880000888800008888000000000000000000008800880088008800880088008800880088008800880088008000000080000000
  | 5 => 0xc0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c0000000000000c000c000ccccccccc000c000ccccccccc000c000c000c000ccccccccccccccccc000c000c000c000c000c000c000c000c000c000c000c000c000c00000000000c0000000c0000000c0000000c0000000c0000000c0000000c000000000000000
  | 6 => 0xc0c0c0c0c0c0c0c0c0000000c0000000c0c0c0c0c0c00000c0c0c0c000000000c0c0c0c0c0c00000c0c0000000000000c0c0c0c0c000c000c000c000c000c000c0c0c0c0c0000000c0c0c0c0c0000000c0c0c0c0000000000000000000000000c0c0c000c0c0c000c0c0c000c0c00000c0c00000ccccccccc0c00000cccccccc
  | 7 => 0xc8000000c8000000c8000000c8000000c8000000c8000000c0000000c0000000c0c0ccccc0c0ccccc0c0ccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c0c0c0000000000000c0c0c0c0c0c0c0c0c000c00000000000
  | 8 => 0xc888c000c888c000c000c000c000c000c8888888c8888888c0000000c0000000c8880000c8880000c8880000c8880000c8880000c8880000c0000000c0000000c800c800c800c800c800c80000000000c800c800c800c8000000000000000000c8008800c8008800c8008800c8008800c8008800c8008800c0000000c0000000
  | 9 => 0xc8c88888c8c88888c8c8888800000000c8c88888c8c888880000000000000000c8c80000c8c80000c8c80000c8c80000c8c80000c8c80000c8c8000000000000c888c888c888c888c888c888c888c888c888c888c888c888c888c88888888888c888c888c888c8880000000000000000c888c000c888c000c888c000c888c000
  | 10 => 0xcc00000088000000cc00000088000000cc00000000000000cc00000000000000cc000000000000000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c8c8888888888888888888888888c8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c0c8c88888c8c88888c8c88888c8c88888
  | 11 => 0xcc00cc0000000000cccccccccccccccccc00cc0000000000cc00cc0000000000cc00cc00000000000000000000000000cc000000cccccccccc000000cccccccccc000000cc000000cccccccccccccccccc000000cc000000cc000000cc000000cc000000cc000000cc00000000000000cc000000cc0000000000000000000000
  | 12 => 0xcc00cc00c000c000c000c00000000000cc00cc00c0000000cc00cc00c0000000cc00cc00c0000000c0000000c0000000cc00cc0088008800cc00cc0088008800cc00cc00880088008800880088008800cc00cc00880088008800880000000000cc00cc00880088000000000000000000cc00cc0088000000cc00cc0088000000
  | 13 => 0xcc00cc00cc000000cc00cc0000000000cc00cc00cc000000cc00000000000000cc00cc00c800c800c800c80000000000cc00cc00c800c8000000000000000000cc00cc00c8008800cc00cc00c8008800cc00cc00c8008800c8008800c8008800cc00cc00c8008800c0000000c0000000cc00cc00c8000000c0000000c0000000
  | 14 => 0xccc0cc00c0c00000c0c00000c0c00000cc88cc8888888888cc88cc8888888888cc00cc00cccccccc00000000cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc0000000000cc00cc00cc00cc00cc00000000000000cc00cc00cc00cc00c0000000c0000000cc00cc00cc00cc000000000000000000
  | 15 => 0xcccc000088880000c8c8000088880000cccc0000888800008888000000000000cccc0000888800000000000000000000cccc000000000000cccc000000000000cccc0000000000000000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c0c0ccc0cc00ccc0cc00c0c00000c0c00000
  | 16 => 0xcccc0000c8c800000000000000000000cccc0000c8880000cccc0000c8880000cccc0000c8880000c8880000c8880000cccc0000c8880000c0000000c0000000cccc0000c0c00000c0c00000c0c00000cccc0000c0000000c0000000c0000000cccc000088880000cccc000088880000cccc000088880000cccc000000000000
  | 17 => 0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc000000000000cccc0000cccc0000cc00000000000000cccc0000cccc0000c0000000c0000000cccc0000cccc00000000000000000000cccc0000cc000000cccc000000000000cccc0000cc000000cc00000000000000cccc0000c8c80000c8c80000c8c80000
  | 18 => 0xccccc000ccccc000c000c000c000c000ccccc000c888c000c000c000c000c000ccccc000c000c000ccccc000c000c000ccccc000c000c000c000c000c000c000cccc888888888888cccc888888888888cccc888888888888cccc000000000000cccc8888888888888888888888888888cccc8888888888880000000000000000
  | 19 => 0xcccccc00cc00cc00cc00cc00cc00cc00cccccc00cc0000000000000000000000cccccc0000000000cccccc0000000000cccccc0000000000cc00000000000000cccccc00000000000000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 20 => 0xcccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccc0000cccccc00cccccc00cccccc00cc00cc00cccccc00cccccc000000000000000000cccccc00cccc0000cccc0000cccc0000cccccc00cccc0000cc00cc0000000000cccccc00cc00cc00cccc000000000000
  | 21 => 0xcccccccc88888888c000c00080008000cccccccc888888888888888888888888cccccccc888888880000000000000000cccccccc00000000cccccccccccccccccccccccc00000000cccccccc00000000cccccccc00000000cc00000000000000cccccccc00000000c0c0000000000000cccccccc00000000c000c00000000000
  | 22 => 0xccccccccc000c000c000c000c000c000ccccccccc000c000c000c00000000000ccccccccc000c0000000000000000000ccccccccc0000000c0000000c0000000ccccccccc0000000c000000000000000cccccccc88888888cccccccc88888888cccccccc88888888c8c8888888888888cccccccc88888888c888c88888888888
  | 23 => 0xccccccccc888c888ccccccccc888c888ccccccccc888c888c888c888c888c888ccccccccc8888888c0000000c0000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ccccccccc0c00000ccccccccc0c00000ccccccccc0c00000c0c00000c0c00000ccccccccc0c000000000000000000000ccccccccc000c000ccccccccc000c000
  | 24 => 0xcccccccccc000000cc000000cc000000cccccccccc0000000000000000000000ccccccccc8c8c8c8c8c8c8c8c8c8c8c8ccccccccc8c88888ccccccccc8c88888ccccccccc8c88888c8c88888c8c88888ccccccccc8c88888c0c00000c0c00000ccccccccc8c888880000000000000000ccccccccc8c80000c0c00000c0c00000
  | 25 => 0xcccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccccccc0000cccccccc00000000cccccccccc00cc00cccccccc00000000cccccccccc00cc00cc00cc00cc00cc00cccccccccc00cc00cc00cc0000000000cccccccccc000000cccccccccc000000
  | 26 => 0xcccccccccccccccccccccccc00000000cccccccccccccccccccc000000000000cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000cccccccccccccccccc000000cc000000ccccccccccccccccc0c00000c0c00000ccccccccccccccccc000c000c000c000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x87fc00ffffc03fffe0001f043f0fe00000380ffe07ff0330ccc00000078f01e79e8003ffffffc000001fffff
  | 1 => 0x43c0fe00000380fe007ff003f0fe00000000ffe07ff87ffffffffc03fffffffff07ffff0000003fffffffe0
  | 2 => 0xf83c0fffffffc00fe007fff83c0f1fffffc00fe007e07803ff00003fc0001fffe0043f0fe00000380ffe07ff
  | 3 => 0x7c0f0e000003ff001f81ffffffffffffffffffffffffffc0fffffffffffe007fff83fffffffffc00fffffff
  | 4 => 0x7ffc0000003fffffe00000fbc3ffffffffc7f01ffffffbc0f0ffffffc7f001f81ffbc0f01fffffc7f001f800
  | 5 => 0xfbfcff1fffffc7ffe1ffe07bfc0000003fc7ffe000007800ff00003fc00001ffe0fffcf0ffffffffffe1f81f
  | 6 => 0x9ccf333fffc3f870fe1861043f0f200000380ffe07e1fffcffffffffffffe1fffffbffffffffffc7ffffffff
  | 7 => 0x2800000000000cc00000000200a000000000180019ffcff33ffffffff0fff861fcff3f3ffffff87ffe1fe1
  | 8 => 0x282a0a0000006601990190280000000000660000000002a0aa00000000cd80659002800800000000cc00018
  | 9 => 0xfbeafaffffffc7fcd9fe5ffabeafbfffffc66ff997f952aaaaa00033066cd9965952a800000033066cc00000
  | 10 => 0x300cc00000000f00079e00300c000000000f000780000000c00000000000001e0000000000000000000000
  | 11 => 0x300c0c00000078001e01e0300c0000000078001e00087fc0cffffc03fffe0079f8033ffffffc0000f1fffff
  | 12 => 0x6000ccc0003c000001e79e60000000003c00000000000330ccc00000078f01e79e87fcc0ffffc03fffe1e01f
  | 13 => 0x633000c0003c078f00001e6300cc00003c078001e7806300c000003c078001e00060300cc0003c000f00079e
  | 14 => 0x6330ccc0003c078f01e79e6330cc00003c078f01e7806330c000003c078f01e00063300c00003c078f000780
  | 15 => 0x200e00000000018001f000000c00000000000001efb3ccfffffffc78fe1e7fffb3ccfdfffffc78fe1e7fe
  | 16 => 0x3a0e000000000fd807c0003800000000000fc00000002a0ae00000000cd8065f002800c00000000cc0001e
  | 17 => 0x2b00cc00000066f00079e52a800c00033066cc0001e0282a0e00000066019901f028000c00000066000001e
  | 18 => 0x52baaee00033066fd997df52baaea00033066fd997d952b800000033066fc0000002b2ace00000066f19979f
  | 19 => 0x53aaea00003307ecd9f64053a80000003307ecc000000382e0e0000007e019f01f0382e000000007e019f000
  | 20 => 0x73b8ccc0003f07efc1e79e72aaaaa0003f066cd9965963b0ccc0003c07ef01e79e53aaeae0003307ecd9f65f
  | 21 => 0x300a0000000001e001900030000000000001e0000000000000000000000000073baeee0003f07efd9f7df
  | 22 => 0x8403ffffffc038001fffff040300e0000038001e001f04030000000038001e00000400000000003800000000
  | 23 => 0x8003ffffffc000001fffff00030f00000000001e07e0000000000000000000000087ff00ffffc03ffffe001f
  | 24 => 0x2a0aa00000000cd80659002a0a000000000cd80640002800000000000cc0000000030fa0000000001e07f9
  | 25 => 0x300c000000000f00078000030fc0000000001e07fe000000c00000000000001e002b0fa00000000cde07f9
  | 26 => 0x2b0fe00000000cde07ff002a0ae00000000cd8065f002800c00000000cc0001e000000c00000000000001e
  | 27 => 0x4030f00000038001e07e004030000000038001e0000003a0e000000000fd807c0003800000000000fc00000
  | 28 => 0x43f0f000000380ffe07e0043f00000000380ffe0000043c00c00000380fe0001e043c00000000380fe00000
  | 29 => 0x300c0c00000078001e01e52abafa00033066cdf97f987fc00ffffc03fffe0001f043f0fe00000380ffe07ff
  | 30 => 0x673fcfe0003c3f8fffe7ff6330ccc0003c078f01e79e073cc0c000003f8fe1e01e
  | 31 => 0x282e0a00000066019f0190282a0000000066019900002800000000006600000000003f000000000001ff800
  | 32 => 0x300c0c00000078001e01e000000c00000000000001e0283f0a0000006601ff8190283f000000006601ff800
  | 33 => 0x3800000000007e00000000283f0e0000006601ff81f0282a0e00000066019901f028000c00000066000001e
  | 34 => 0x7c0000000003ff00000000403f000000038001ff80004030000000038001e00000382e0e0000007e019f01f
  | 35 => 0x7c3f0e000003ff01ff81f07c3f00000003ff01ff80007c3000000003ff01e000007c000c000003ff000001e
  | 36 => 0x52abfaa00033066cdffe5952abf0000033066cdff80052aaaaa00033066cd9965952a800000033066cc00000
  | 37 => 0x7f00cc000003fff00079e02b00cc00000066f00079e0033fcc00000000f1fff9e00300cc00000000f00079e
  | 38 => 0x67f3fce0003c3fff1fff9f67f3fcc0003c3fff1fff9e6330ccc0003c078f01e79e
  | 39 => 0x43f0fe00000380ffe07ff04000000000038000000000003ff00000000001fffe000030000000000001e0000
  | 40 => 0x7fc000000003fffe0000007c3f0e000003ff01ff81f07c30f0000003ff01e07e0043ff0000000380ffff800
  | 41 => 0x78000000003fc00000000007ffffe000003fffffffff07ffffe000003fffffffff07ffffe000003fffffffff
  | 42 => 0x7803ff00003fc0001fffe078030000003fc0001e00007800c000003fc00001e00078000c00003fc000000780
  | 43 => 0x7aa80c80003fc66cc007987aaaaaa0003fc66cd996597aa80000003fc66cc00000f803ffffffffc0001fffff
  | 44 => 0x78000000003fc0000000007aabffa0003fc66cdffff97aaaeaa0003fc66cd9f6597aaaaea0003fc66cd997d9
  | 45 => 0x78300cc0003fc00f00079e78300c00003fc00f00078078300000003fc00f000000780000c0003fc00000001e
  | 46 => 0x7b03ffc0003fc7801ffffe7b00c0c0003fc78001e01e7b000000003fc7800000007833ffc0003fc00f1ffffe
  | 47 => 0x7abbffe0003fc66fdfffff7abaaee0003fc66fd997df7aa800c0003fc66cc0001e7b30ccc0003fc78f01e79e
  | 48 => 0x7baaeae0003fc7ecd9f65f7ba8c0c0003fc7ecc1e01e7ba80000003fc7ecc000007b80c0c0003fc7e001e01e
  | 49 => 0x7c0300e0003ff8001e001f7c000000003ff8000000007bbaeee0003fc7efd9f7df7babffe0003fc7ecdfffff
  | 50 => 0x7c3fff00003ff80fffffe07c3f0fe0003ff80ffe07ff7c3f0f00003ff80ffe07e07c03ffe0003ff8001fffff
  | 51 => 0xfffc00ffffffffffe0001f7ffc0000003fffffe000007fc3ffe0003ffff01fffff7fc3ff00003ffff01fffe0
  | 52 => 0x7fff0f00003ffffffe07e07fff00e0003ffffffe001f7ffcc0c0003fffffe1e01e7ffc0cc0003fffffe0079e
  | 53 => 0x7fffff00003fffffffffe07ffff000003ffffffff8007fff0fe0003ffffffe07ff
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7001aa54000150000000007c01aa54aa29f0000000006c012850aa29e0000000000c000000aa28a
  | 1 => 0x7f155aafe005750000000078d5400aaaa7ea0000000007c01aa54aa29f0000000007c01aa54aa29f
  | 2 => 0x7815400aa00560000000007815400aa005600000000078d5400aaaa7ea000000007fd55aafeaa7ff
  | 3 => 0x7872a9ff5415815000000007fd55aafeaa7ff000000007f155aafe005750000000078d5400aaaa7ea
  | 4 => 0x7872a9ff54158150000000780ea85500bfa8a00000007802a855001580000000007802a8550015800
  | 5 => 0x7f83fc55aa15d6000000007f83fc55aa15d6000000007f83fc55aa15d6000000007872a9ff5415815
  | 6 => 0x199903e870f41861000000187915682af4056100000007ff3fdfffe15d7500000007f8ffc55aabffea
  | 7 => 0xfffffff055110a2cd00451fffffff005800a245882190000001f992bed70f5586100000019f917e87af41d61
  | 8 => 0xfffffff505a20e64599219fffffff505220e64511011fffffff055910a2cd88659fffffff055910a2cd88659
  | 9 => 0xfffffff7d5bb8f7cd9de59fffffff57db74e6ef99779fffffff555b30e6cd99659fffffff555330e6cd11451
  | 10 => 0xffffffe066d4128f0aa79effffffe066d4128f0aa79effffffe006c012850aa29effffffe006c012850aa29e
  | 11 => 0xffffffe606e817850be29effffffe606e817850be29effffffe067d41aaf4aa79fffffffe066d4128f0aa79e
  | 12 => 0xffffffe666fc178f0be79effffffe6603c050a014500ffffffe666fc178f0be79effffffe607e81fa54be29f
  | 13 => 0xffffffe666fc178f0be79effffffe666fc178f0be79effffffe666fc178f0be79effffffe666fc178f0be79e
  | 14 => 0xffffffe666fc178f0be79effffffe666fc178f0be79effffffe666fc178f0be79effffffe666fc178f0be79e
  | 15 => 0xfffffff007c01aa55aa29ffffffff007c01aa55aa29fffffffe67efd578fabe7feffffffe67efd578fabe7fe
  | 16 => 0xfffffff077d51aafdaa7dffffffff077151aafd00555fffffff057d11aaddaa6dffffffff057d11aaddaa6df
  | 17 => 0xfffffff567f61eef5bb79ffffffff557f31eeddbb6dffffffff507e21ee55bb29ffffffff507e21ee55bb29f
  | 18 => 0xfffffff577f71eefdbb7dffffffff577f71eefdbb7dffffffff577371eefd11555fffffff567f61eef5bb79f
  | 19 => 0xfffffff757fb1feddbf6dffffffff7573b1fedd15455fffffff707ea1fe55bf29ffffffff707ea1fe55bf29f
  | 20 => 0xfffffff777ff1fefdbf7dffffffff775bf0f6ed9d759fffffff767fe1fef5bf79ffffffff757fb1feddbf6df
  | 21 => 0xfffffff805c02a245ea29bfffffff800c020001ea28afffffff800002000140000fffffff777ff1fefdbf7df
  | 22 => 0xfffffff807c03aa55ea29ffffffff807c03aa55ea29ffffffff807c03aa55ea29ffffffff807003aa5540015
  | 23 => 0xfffffff878d5600abea7eafffffff878d5600abea7eafffffff87815600ab40560fffffff807c03aa55ea29f
  | 24 => 0xfffffff87d956a2efc8779fffffff87d956a2efc8779fffffff87d156a2ef40571fffffff87dd56a2efea7fb
  | 25 => 0xfffffff87ed5728fbea7fefffffff87ed5728fbea7fefffffff87ed5728fbea7fefffffff87dd56a2efea7fb
  | 26 => 0xfffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87fd57aaffea7ff
  | 27 => 0xfffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87f157aaff40575
  | 28 => 0xfffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87fd57aaffea7fffffffff87f157aaff40575
  | 29 => 0xfffffffe7efd778fbfe7fefffffffd7df76e6effb7fbfffffff87f157aaff40575fffffff87fd57aaffea7ff
  | 30 => 0xffffffff802aa550155800fffffffe7ffd7fafffe7fffffffffe7efd778fbfe7fefffffffe7ffd7fafffe7ff
  | 31 => 0xffffffff85eaaf745ffa9bffffffff85aaaf745dda19ffffffff852aaf74555811ffffffff80eaa5501ffa8a
  | 32 => 0xffffffff86eab7d51ffa9effffffff86eab7d51ffa9effffffff85eaaf745ffa9bffffffff85eaaf745ffa9b
  | 33 => 0xffffffff872abff5555815ffffffff87eabff55ffa9fffffffff87eabff55ffa9fffffffff87eabff55ffa9f
  | 34 => 0xffffffff872abff5555815ffffffff87eabff55ffa9fffffffff87eabff55ffa9fffffffff87eabff55ffa9f
  | 35 => 0xffffffff87eabff55ffa9fffffffff87eabff55ffa9fffffffff87eabff55ffa9fffffffff87eabff55ffa9f
  | 36 => 0xffffffffd5fbaf7cdffedbffffffffd5fbaf7cdffedbffffffffd5bbaf7cddde59ffffffffd53baf7cd55c51
  | 37 => 0xffffffffe7febfff5fff9fffffffffe7febfff5fff9fffffffffe6feb7df1fff9effffffffe6feb7df1fff9e
  | 38 => 0xfffffffff83fe55ab55d60ffffffffe7febfff5fff9fffffffffe7febfff5fff9fffffffffe6feb7df1fff9e
  | 39 => 0xffffffffffffffffffffffffffffffff3ffffff55d75fffffffff8ffe55abfffeafffffffff8ffe55abfffea
  | 40 => 0xffffffffff3ffffff55d75ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 41 => 0xfffffffff83fe55ab55d60ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 42 => 0xfffffffff8ffe55abfffeafffffffff8ffe55abfffeafffffffff8ffe55abfffeafffffffff8ffe55abfffea
  | 43 => 0xfffffffffdffef7efffffbfffffffffdbfef7efddf79fffffffffd3fef7ef55d71fffffffff8ffe55abfffea
  | 44 => 0xfffffffffefff7dfbffffefffffffffdffef7efffffbfffffffffdffef7efffffbfffffffffdffef7efffffb
  | 45 => 0xfffffffffefff7dfbffffefffffffffefff7dfbffffefffffffffe3ff7dfb55d74fffffffffefff7dfbffffe
  | 46 => 0xfffffffffefff7dfbffffefffffffffefff7dfbffffefffffffffe3ff7dfb55d74fffffffffefff7dfbffffe
  | 47 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7dfbffffe
  | 48 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffff55d75ffffffffffffffffffffff
  | 49 => 0xffffffffffffffffffffffffffffffff3ffffff55d75ffffffffffffffffffffffffffffffffffffffffffff
  | 50 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0xffffffffff3ffffff55d75ffffffffff3ffffff55d75ffffffffffffffffffffffffffffffffffffffffffff
  | 52 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 53 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xa98b6b3ab8b683a88f6c3a98b6a3aba33e3ce9d3e3ab8b693ab8c6c3
  | 3, 0 => 0xab8b71404a88f70484ab9e29254ceab84744b38e74254c1ab8f714b7ab85704b48e74254ab8b71414bea88f704c1a98f744ab8c70484ab968f704c0ab8b744ab8b61294bfa88f704ab8c70474c2ab8b744cea886744ce7c60294ab8b703e4a78e632b4bdab8f704ab97704547b6e3b254ce7c5e3e4cea98f6a4bfab8c704d0ab86704a88f70454baab87744a78f622a4
  | 3, 1 => 0x9b593b2549e563b254ab8b704649c583b254c69d29254ab8b65214ab8b70444bca78f6d4a78f6d3b4bca788734a788733b4
  | 4, 0 => 0xb8a88f70255a78b80743b5a78f73503b5c3baab8b745a7a6593b255a78e744c3b5d1ab8b74415a7918e743b5ab8b7465255ce7c5e3f3b5aba88f704b5ab8d76703b5b4ab8f70255a78f734a3b500a88f704b4a78d76743b5a78f7329255ceab8c74455a78f73542f5bbab8b71255a78e7e743b5c5bca78e745cea98f74415c5a78e743b5ab8b7471505ab8b70291f5a78e74633b5ab8b7029245a7988f73255ceab8f61295baa98b74255a78e8374255
  | 4, 1 => 0xab8b703f3b5ab7d705a3b5baa78e74255ab8c702b235b1a98b742f5a7a15a3b255a78f73633b5ceab8170295a78f744f2f5a78f733c255baab8b74225aaa6583b255ab7d74702f5aba1702f255a78f8373255a78f7367255a799742e255afab8f702b5a7a1742f255ceb7ab8f635aea78f732b5a78e7434255a7a2733b255cd7b723b255a98f8b74505baab8b74245ce7c5e291e5a88f744b495a78f6e3b255c77c703b255a78f73523b5baaeab8b745
  | 4, 2 => 0xca8e5d3b255b5ab8c74255d1c4ab8b745aa8f703b1e5baab8b74215ce7b6f2f255aba98f744e5ab8b712f205ab8b70573b5cebaab8174500a98f744e4a78f734a2a5a78b7c74515a78f7331255a7928b743b5cea97f742f5cec4a98f745cebaab8f6a5a78f733b265a79a732f255a78f73542b5ab8b70291e5c6a6563b255ab948f70255a7918f733b5ceab8c74445b2ab8b70295ab8c74704b5a78e744b2b5ceab8274235a88f704b255aa8b7429255
  | 4, 3 => 0xab8b71504a78f734d3b5cec3a98f745a78e7428255a78e743d255ce7c5e5a535a789733b255adab8b74295baab8f744e5a88f702b235ceab9774455bca78e74545ab8c702b1f5ab8b7874505a08b5e3b255c67c7429255a78f733b275d6a78f632b5a78e744d3b5ab8b70452b5d48a5d3b255baa78f73255ab8b81702b5cebfab8c745bcaea78e745a78e7435255a78e74502f5ab8b705a515bab2ab8b745a78a702b255a78f74433b5a7a5593b255
  | 4, 4 => 0xaea78f732f5c6aba629255a78f73542a5b2a98b742f5a78f5e423b5ab908f723b5cea981742f5a78f734b3b5ab8b7150255aea78f732a5a78f7973255d6b48f74255a78e7425015bc8e7432255ceab8c642b5a98b742f225baab8b74505b2ab8c702b5ab8b705a535c1baab8f745b6a78f73255ab8f7d702b5a78b7c74535
  | 5, 0 => 0xceab8f787450600a78f3b25115cea08f5e3b256a78e743b25056d6a78f7429256ce7c5e583b256a77c705a3b256ab8f8b704b2b6a78f733b2a25600ab8b702925500ceab8c744b5aba78b7429256a78f705e2f256ceaba08f2b256a78f7473543b6b2ab8f8b702b6a78f733b32256a78f76705e3b6008f733b25055a78f8b7436256bca78f7473256aa8f705a3b256ceab8f777425600a78f732f255d2ab8b7429256ab8d745d3b256c9a78f733b256aea78f8e743b6cba78f702b256a78e743b251b6a78e745d3b256a7998e743b256
  | 5, 1 => 0xceab8f744b2d6aba08b743b256c6ab8f7429256ceb7ab8f70256ceb2a88f742b600a78f732b255cecb8f5d2b256b2aba78b742f6ceab8f8274256ceab8e7429256ceb7ab8f744b6d6aea78f742b6ceab9f918f3b600baab8b74255a78f735d3b256ceb7b2ab8f746ab8f8c702b256a78a74703b256ceab8f7674386a78e743b250b6d0b8ab8f70256ceaba98f745068b7c705e3b25600cea98f74505d3ab8f76703b6a78e743b2f256ceb8ab8c74256a78e74593b256d3a78f76743b6ab8b7c702b25600d0ab8f704b5d2ab8f703b1e6
  | 5, 2 => 0xa78b7c743b246ce7c5e5a543b6d6baa78f74256cec87c7429256caa78e743b256cec77c743b256a7a18f743b256aea78b7c743b6baaba78b74256ceb8a88f74256ceb7a88f74256a78f743b25046ceab8d76743b6ce8a745d3b256ceb4ab8f74256d1b9ab8f742568f7b705e3b25600aea78e743b5a78f705e3b236a78e745a3b256ce7c5e5a3b246b5ab8f702b256ab8f7b702b256ab8d705e3b256ce8b7c6f3b256a78e7a743b256a78d745e3b256ce7c5d5a3b256a78f733b2f256a78e743b25106a78f74732a256ceaeab8f74016
  | 5, 3 => 0xceab8f734a2a6cebeb7ab8f746a77c74583b256ab978f702b256ce7c5e5a3b1e6ab8b705a543b6a7a48e743b256ceb27c5e5a3b6c7ab8b743b256aeaba78f702b6ceab8e744b2b6aba78b74502f6aa8f74583b256ceb2ab8b74296d1b2ab8b742f600ab8c702b255a78b7c74543b6ceaba15a3b256ab8b705a3b1f6a78b7c743b226ab8b705a3b246ab8b70563b256bca78b7c74256a78f74732f256a78f7c702b256a78b74563b25600a78e74543b5a78f74593b256d6a78f744b2b6ab8b5d5a3b256ceab8f3b2508600bca78e74255
  | 5, 4 => 0xab8b705a29256d6a78f7425016ceaa8f7429256c67c745a3b256ce7c5e5a29256ceab8e7428256ceb0a88f742b600a7733b250a500a78f732a255cebaaeab8f746ce937c5e5a3b600a78e74251b5ceaba27974256ab8b705a3b1e6ceab8f7471506bca78e743b256b2ab8b705a3b6aba98b742f25600a98b742f255ceab8e74502f6ceab8a702b256b2a78b7c743b6b7ab8f702b256c68f74563b256ceb2ab8f712f6ceaa8f743b1e6ceab8f2b25076ceab8b7029256
  | 6, 0 => 0xceb8ab8f702b25700ceab743b250b600ceab733b250a6cea78f74563b25700ceab8f732a256ceab8f5d5a3b25700d68f743b25056ceaba88f742b257d3ab8f745d3b257ceab8f745d2f25700cea88f742b256ceab8f743b2515700d6a78f742f25600ab8b742f25006ceab8f743b250e7cebaaba78f7425700a78f74733b25600aba78b742f256ceab8b5e5a3b25700d6a78f3b2510600ce8f74251d036ceab8b705a3b257ceab8f743b250f7cecb8f745d3b257ceab8f8e742b257ceb9ab8f742f257ceab8f742505017ceab8f7c723b25700ceb7ab8f74256ceab8f74553b257ceab8b745e2f257ceccab8b742f257
  | 6, 1 => 0xceab8f7c7439257d1cebbab8f74257a78f7c74703b25700ceab742f250c6ceab8b745a29257ceab8f743b25137ceab8f702b25127ceab8b7b742f25700ab8f742925006ceab8f742925177ceab8f745b3b257d6a78f745d3b257cec8ab8f7429257cec7ab8f743b257ceab8f74302f257ceaba2745d3b257ceab8f743b25027ceab8f745a33257ceab8f742f2505700ceab8e742f256cea78f705e3b25700ce3b25100a036ceab8f742b250c7ab8f7b74703b257ceab8f745829257ceab8f745f3b257ceab8f74662f25700ceab702b250a6ceab8f70563b257ceab8f743b25067ceab8f8b6f3b257ceaba78f702b257
  | 6, 2 => 0xa78e743b255ceab8f743b25167ceab8f8b702b257ceab8e74593b25700ab3b25100a006d6ceab8f7429257ceab7c5e5a3b257aba78f74583b25700ce7c5e5a3b256ceab8f702b25037cea77c745a3b257ceab8f705e2f257ceab8f74562925700ce8f702b25036ceab8f743b2509700ceab8b742925600d1ab8b742f256d3a78f745e3b257cea78f745e2f257ceab8f8b743625700ce8f2f2510036cecb8f705e3b257ceaa8f745a3b257ceab958f742b257ceab8f745a3a257d5ab8b7c743b257d2ab8f74583b25700ceab8f732f256d6a78f743b2505700ceab8f251c106ceab8f78742f25700ab8f74251d006
  | 6, 3 => 0xceab8f742f25147ceaba18f743b257d2ceab8f7429257c6ab8f745a3b257008f742f250300600ceab743a250a6ceab8f743b25197ceab8e745a3b257ceab7c745a2925700ab8f2f2510006ceab8f75743b257cec88f74563b257ceab8f74732a257ceaba78f7425017d6a78f745a3b257ceab8f70582b257cebaab8f742f25700ab8b705a3b256aba78b745a3b257ceab8f745c3b257ceab8f742c2b25700ab8b74702f256ce8f7c745d3b257aba78b7c743b25700743b250a03006d2ab8b745a3b257ceab8f743b2518700a78b7c743b256ceab8f8c742b257ceab8e743b250b700ceab8f712f256ce8b7c745e3b257
  | 6, 4 => 0xceab8f74292503700ce8f742925036ab8b7c74703b257ceab7c74583b257ceab8f745a37257aba78f74702f257cec87c745a3b257cba78f74703b25700ceab8f74251a6ceab8f743b250b7ceab8f742925007ceab8f74593b25700ceab8b74251c6ceaba78f7429257
  | 7, 0 => 0xaba78f8b743b25700ab8f743b250300700008f743b2503006ceab8f8b745e3b258ceab8f8b74703b25800cfce8f743b250370000ab8f742f25006ceab8f745a3b25008ceaba78f7b743b25800ce8f745e3b2503700ceab8f705a3b257ceaba78f745a3b258ceab8f8b74583b25800ceab8f743b250d700ceab7c745a3b25700ceab8f742b2503700ceab8f745e2f25700d6ceab743b250a7ceab8f7c743b2500800ceab8f74702f2570000ce8f742b25036ceaba78f7c743b258cecbab8f74703b258d2ceab8f745a3b25800cea78f7c743b257ceab8f8b743b25038ceab8f7c743b250d800ce8f8b743b2503700d1ceab8f742f257ceab8f8b743b250c80000ab743b250a00600aba78f743b25007
  | 7, 1 => 0xceab8f742f2500700ceaba78f742f25700ab8f745a3b25007ceab8f745a3b251780000ceab3b25100a600ceab8f74583b257d3ceab8f745e3b258cec8ab8f745a3b25800ceab8f745d3b2570000d6a78f743b256ceab8f7c745e3b258ceab8f745a583b258ceab8f745e563b25800ce8f7c745e3b2570000ceab8f74251d60000ceab8f742925600ceab743b250a00700ceaba7743b250a700ab8f745e3b25007ceab8f745a3b2503800cebbab8f742f25700ce8f745a3b2503700ceab8f745a292570000ceab8f743a25600ceab8f743b2512700d6ceab8f742f25700ceab8f74733b2570000ceab8b742f25600ceab8f7c3b25107ceab8f745e5d3b258ceab8f74705d3b25800ab8f8b743b25007
  | 7, 2 => 0xacab8f743b25007ceaba78f743b2505800ceab74703b250a700ceab8f74563b2570000ceab8f2f25106d6ceab8f745a3b258ceab8f745a563b258ceaba78f8b743b25800ceab8f743b2517700ceab8b7c743b257ceab8f743b250300800ceab743b250a03700ce8f743b25030070000ce743b250a03600cea78f743b2503700ceab8f743b250570000ceab8e743b25600ab8f8b74703b257
  | 8, 0 => 0xceab8f745a3b257d6ceab8f743b25700ab8f743b25006ceab8f745e3b257ceab8f8b743b257ceab8f743b2503700ce8f743b2503600ceab8f742f256ceab8f743b2500700ceab743b250a6ceaba78f743b257
  | 9, 0 => 0xceab8f743b256
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xedf471d381262c7e69aedbb069568ce9494fae254336538a2cbb69752472ab4a
  | 3, 0 => 0xfb4605cff957bebfedcc4593ed759a4aceb561e8c1a829b0b1d8cd19adee3213ad02e1ebaaab9cf5a9c04ccda5e5ebdfa53620d5977452a896706555953d4dc98514ad8483a8b45f81c85d997f8afd9d74036524668b5cac5ff9f06f5f871d285f468b575b9c0f2456478de3519afc0748edbeb548bb1ef74337cad23d28bf863475f73e2d9dc0212c81b0d326f4a2cf188a388112bbdbc5110b5d7d0b03ecea08b16b2406bdda040481d7a8
  | 4, 0 => 0x35fdb23e350ad9d23385d4a53226da0a314f6b413121d83630d9542e306cc72d2fc27b7c2fa88ce42edcb7622cbaf1142c7ddf2a2bc049d12bbd97f22bb2d0332b0e3054292cbc9a2894dd8e2855078225fb947a25d6353323b8d7b522abd3fb20cce2e21e8d7e311bcd288c1bb115f01b6a680d1adbd00a1aaaf24218fb202717f48c2c17af74e916a31c771609cccd153f569c14b82aec1486342a12b84774127b0baa115f2b39115b7c3e1159ba70114f59df0f0bf4310e7ceaca0e2e4e2d0dcea54b0db5f0f90cc5b6280bbdfacb0b5dba4c0b4016d80a66fba10a54c6b00912823b0810b28a05ede0ea05b7e66705830b0905015e000300af7c00d224ae
  | 4, 1 => 0x9643f82a922178d68c307a728762a54982f4fce5810f81fe7fca851b7dc539207c200bc177630a7076c2670e758e9c867515faf57155cc6370b1957a6b05801b6ad5fd2d692de3976736059266d846bd608f5b985e7147e95bb38b2e5b4c13b85aa4d0f959a0af0b58ee9fb956da874a560420e355ee42a1553678f453757d4f506963e35051fc2f5028d9b64fda353b4e63b05c4d0a865a4bbffbfe4a5607034a0a05fc49425ef748e16a8a480e417c47d2dafb47c539c747b63adc463da9764609a12d45fa7cfc453ea32b429f71c240e56007406baf913fb81e323e8ad4233da3bab83d84f4723d2e89193c0f44753bf487ef3a48304c39a5e1593999269c
  | 4, 2 => 0xf1dbea9bddd4b21bd8910cedd37452ead1f0ccf8d08c341dc6b290fec5895acec16ceeb9bda74160b881d45fb68049f2b45a3b40af04da42ad267ccdac4ce969aaf94889aa33d184a5ae090399c9fde398f46c6396e13a8896a65cb4
  | 5, 0 => 0x3f53a72f3a8c602a3a4011ec3a29246c39b0b82539687c983636b11d345bdbb831cb4ab8304f54852fd398332fc80d8f2f63c7cc2c6808452c50981e2bf8323629a9f47627662c4d2621ad8325e131eb247e105a23fe87a2237fa1f7211ff62e1f383b7f1dd53c2d1cf912011ccf566f1c0ccf3c1be282fb1b066ef81aecfa711abb1b3f1a1db7b81a16e45619a3ec0c179b1e60172985f216054ea315b601f3148c06361392707b1381709f134595ac12d81b1c1279c55a125d49b311da9bf610852d63103ad9640d0f2f4b0cc7d5450bcbb66c0b93716406a684780548d2b904abebd20331b6b90320adbf02cbbc610205f90d01962673016524da004033be
  | 5, 1 => 0x957a63fa955a128d93982e2492b66a8b8ea2dab38de506118d5fe3ac8b65b43b8af1c93a8a971d7c8960aa6d8951035e892650e5876f3f5486f8da4f8097b8e67edd59c27e8dfab47ae664b179d52570788d988e78546e06784bc67b78175cca77dbaf59752901c374a34c5e71aab66d70ac7448700b49a86f079c426e11b9176985ec3f69467f0c683dc0fe66a83c496679620e651c86456470229863f38e3563e8384a6235426761ac2d4f605781735b9a70ab5b96e45d5b90101a5b0baa075a3d9ae859b980d1573045ba55b8e42e53ef118952d9a0cf52a07bec529256775227d2734fa627fa4f66ea344a3606b348c0af71476f688743e2b38f4334d59e
  | 5, 2 => 0xfc24ebbae9122799e2fe7578dddb3242d78664b5d4cec7c7d2267482d13a5ca4d114297ec2606f03be51bb74be1e49bbbb84df19b34161b8b277d117b18995cfb0043b40acb6cbc0a9d83a4ca65ac237a35a651fa0fc8ef19ce9e07a9c237e039b62f29e9a1aeb7695d41a9f95a0318a
  | 6, 0 => 0x4c5a47f64a1e80344953990548722cdb4665a1f5451b84d644898c2f4169fa7b3ec1ab1f3e46db663b76919b361d113335e2ce1a345718163219528e2f53a2d82e3e4b082c56abbc2922650e27c981f327aee5a525f6fd4425a4124a24186598231d1a17230a6261226d69d521ba171521b9bce221b6dd78216264442011c6a91f80b6a11f1678d71ea67f221e8e509f1e804bfc1970988416dba86012f330fb111037c810e39ddc10149f870fb2842d0f154bce0ee44ac00d9718f30d4d87260ae066440abfc31a09ac9fa10958cacf08ada3750875e3b107c38be707ae9ac904fb676203ab0fb8031f40d9026961ef025c1998022e1e58011fa4f900febd90
  | 6, 1 => 0xb2e9c41fb1dc4516ae113aaead15c413ac21f46ea5b65faea5a0c034a32506aca1612f659db64e149c27779697c63a31914ed60d8e21edc18a70d0878683fc38867c2a5f866822a2861b47d3810ef0af7f9d41847ddb27fa7d8451157a3f07c778137e5977819df977670bd97760765373eaaab1734d546971c6da006dc058326d2668ef6c06868a6a4c44676a3b78ed69a7d7ff650740de64a82d1162d2bff561c99b9d615643f9604604de60443d9a5fa97b265e77b2855ddb1a825dd326b65d5cc1b15d456b435d18d1575a33f7c35a057359570f3a8755d4279f557507eb55205a7c55193bb95439161b52b4f5374e5bd8654d9875a74cd8ae394c5e7e30
  | 6, 2 => 0xfdef61d8fb10d064ed5a6ca7e10450a2dce9e10adcb2e5ccd97dee70d37de2b9d1cb9ea1c828b467c0cf6c2ebf16d8ebbec67253bcaae488
  | 7, 0 => 0xb849999cb42511f6b1975d46b11c8d8db010e163ad6050ffaab18dc1a8b88041a3aca756a1de554897f6777395f2cc3e95bf02e39517e5ff92c78794852ab483843b238780169be174d732dc70c513ff70b024d66de6828b6dbd2fc26c8ddf3d6b65e0f65c816e4c584c88c2554d5424539e9c254f7ef82b4e483c3b4abf8fca469b082441c98f5c3eeafde83cfaea033bc42e1339b447aa363bd88d33a51e55330ac1c7312658212fcd717e2f8096af2f1afec22c807e442ba4664d29893925287732c62872f83727c8de49274076d626aaa7b123a456a320ea053720e6ecd520c5c52f09ed46830936b977070eb50f06c2108d06081fa8022d62780085120c
  | 7, 1 => 0xf444043ef36b9e8df33200c1e9ecb20ee41f5778d7dcf305d27f2d4dc8a8c933c88a124ec4cc98d1c3d7506bc15b1931c0f8bef7be7c87bdbcd43751bbeb6e88ba928b6db9b66d04
  | 8, 0 => 0xf80066aaef4a77c6c904e207bb403c409128992e883298c08554074c7ca4e1f14b12a31648966bdc46ee1b70
  | 9, 0 => 0xf6deb6b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xbdc23e35b43d2684b1d4f7a2abbb9d07999d39719643f82a8c6c4f508be92a7d78ad1bc176385fde74502f556e25c4a4630175e9530dc7654c929e304c675e914ac9b7b848e16a8a467943954224a0dd3f3bbac23d98cd973d15a8c43c0b46423b9796e6397ff0c636e62036343a7d863245be242a0a115e213bd469185ccf5e11c254890e7ceaca0c95bfee02b28391
  | 4, 0 => 0x5ec8ba085eaa9cce59b980d155730b4d54fde19954b04320523b94034ed15ea84a8c4d7f49a0fd574713497b46f2cb68451e61d543d623034109ef16409c1cbb3ec648d63df302f93cfcb3e23aa75533394701d5392aa7de3758a5993078b16b2c68084528697a90276277c527447ad025e3b9d923711121234678212300f62522289e4c2221f61921b6edd4211ff62e206126c61fa0da3b1badf3751b9b93ba1b371f821b0f53ea19af1348199a93c51851b93917009c4e16ebf22b16a9840a14cff0361381709f12a27df20f4b81a40e26e92e0c5f80510b3af50b084bda59080e16dd0548d2b902ab91010290581002327fbe01d7d5ee015419ec005bef36
  | 4, 1 => 0xd57ef20ad2e1d3cdd114297ec029a6c2bf685057bc2b29dfb998137bb94ef5bcb8e1164ab6370af6b611cf44b60d7cf9ad2b0562ab355100aad2393fa9d83a4ca53fdb35a3f36baea394995f9dba623b9aca81b29a3a11ff9a0bf4b099ffa805997c833298b0059b96c2818d963f5cba93f29a1590e78818908aabd98ff6d37d8d81d69f870d535086ed477785d84d2184d3bf3384b4872d81d4367f8097b8e67f67e4387e9b2c927e4e11ef7ccc022d7c4dd7e07bc73f9f7b42a338783a02c576c22a3c74a34c5e7420278b7318cdff6f9b180c6f17f3396edbfe6e6e5eb8b86e11b9176d2668ef6c7cc8fc66ea6af2649741ed62dd6af16121862b5f4bdedb
  | 4, 2 => 0xf548b703eaf79dbce9787c71e8fdd67ddab29045
  | 5, 0 => 0x1eaa10f41e804bfc1dc4b2471d608fe31d189bd91c4abdce1c4253241ae415f31ac21a031a3a0a651a1f9d4219eef7df19b9a0eb19aa9c28194508f316754df215e83754149cd2501449bf041363e03d12573dc71211183610dee8ba10d8d81b10a5c1e810593b9310149f870f6deb6b0f4f841e0f09d2be0ef561690e7509fe0e4f4f2e0e00daa70d784cf60d3472370d320be70ca712040bbcc45c0b4426400a1e176c08c10cc808ba78f7084bdd73084b0de90827642d079aee04058152d204e1604404ccaa4c049ab4640444165b043f20d0041c12e60321cc8502cc85a402a579f50269d417025c1998023a157301e419fd01cd88c401a507e8016e2d71
  | 5, 1 => 0x4519b67b44da6b2343e42d0843c284c542ad711841e06c0641c5fb6d407bf4133fcd812b3f2c28a83eaa672e3da913253d8c1e223c470e0c3b5ada603b4c52323b0c40203aba84623a71cedc38a2735d3863c03a38520f7b3848077b38344c9635eef2b9357d0d7e3566e10533ab113d32c5a8a8323fba1931ad81313152f7203110f3e52e0570b62d109a792cdc0e5b2ccdfe772cbb6b312ca0c36f2c9bcebf2be5fb5b2bb724d52b5d676a2b020be02ae9ed6e2ae5895c2ad450eb29ef39f529aa27c5290f0e55289cac7926afdeaa25eb8bbc25b326bc2571403624d009922457c1af2431fabd2391c6892355fb242130a4e120e32d701ec0fca11eb58a13
  | 5, 2 => 0x6d41ac606d2668ef6ca3441c6c8ddf3d6b9df0926a7218ed6a0778d26907b638672b5a77671b35c665eb9e8f65e2944365309dc4648a8c1a6487372e644a18ad63ec4fec6348583862ab791a621d1a7861e6149861b557926078394c6047d5d35fd170ce5f1f93b25de10bc35dd3b8585c7933185c6b20845bc35bba5b930bac5aa2b30c59d19e2d583199ce570d8e43570a4d3356566a55554d54245535bf5b549a9fdc538f43885321ea8d52b4f537527eb9c051659a91510e52f050aa64424ff89ca24f6124f04edbe72b4eccb1da4e795f924e4ede814c56afa04c48ecbd49de80a249cb963349a0fd57481c649a477033cd46bc4aaa462f658745f5097f
  | 5, 3 => 0xab8e7f48ab606729ab4fd8f9aaa4a210aa34be7fa6246383a319a72aa21c659ea1de5548a1ad031aa0f1e7b1a0e19fcd9fcc42ed9fa7b6819ac1d3a199cda47c998f698899671e5397239aea94f2ec16928f114191d037799164d55290f6a39d90297b868f54481a8c75b6a68aac65cc8a68d660881377b187b87bc7875693c88660fa8c852ab48384e2776084369d8c836f9b0582078d0f81424d6a807e8139804fd7177faa3bcc7f5869c87d35e4847c6790457c510dd57b0200817a5753107a4cac9278092d8775637ad57539313f74c9f3e6747391f97438922672596a0971c6da0071bdcc657173c6b4709d6f937004fa6370009de66f7452536e86e07b
  | 5, 4 => 0xf968c7cef8b4faabf7cdb64af15c87eaf0581a44e5a7f33ce5255f14e08781a2df8d4415df440fedddb62b3edd243e65dbee01f5d9cb2d8cd9776e49d7ebb845d3f2baf2d0611f63cfeb4bebceb7945ec7f2cd0dc6bc2d8ec6b1ba46c54aaf48c48348d4c44143b9c274efb4c223fbd5c1da74e9c0c9ca13bff78c1abde31636bc4820ecbbb0345cbb8b54c7ba928b6db8acc353b896aa90b8421fabb73a195fb6799432b60bf8c2b5a9e921b3eb3abcb203646bb0dac106af13c748ad11c84cad049f17acf1ef1eabcfb02a
  | 6, 0 => 0xebc16450e81f9f40e64eb920e465c240e108f700dbef7b80dbb70160d58dd110d4e519a0d4caba70d1977ee0cbc815b0c2158ef0c13f6f20be8b4580be85a250bb093120b8c970a0b8a6c390b33c3e50adbd72d0a8e3c550a4063ec09dba9e609af53e409aa45e7095de14108be97ec0889370f0838cf420819a83707b72a1307a60e4e0779a6c806f17a6506ec7f1d06e56246068fb354066efd41064c761605e0031f05aaa59b05601047055843e2054f11e90529848a04debb6604c156f204954f1203fe688a03cc55c40389aa1d032aa59f0307753102cc6b2c0294207d02514d24024edc85020141ad0113347f0108c22f00f829ce0072dd1f006f9c0f
  | 6, 1 => 0x1bbeb8e51baeaf111af9ed161a9ca8b21a9747851a8185411a51a6781a1f9d4219e0c21619de387a19a886a5197df36f1965ecc218eec89718d01d9d18bc25ed186faea7186030121823d8af17cdaa6e17c85c17178947ef1765375d17648adc1729742216ffa70616fc376816c5f1241691a027166a95711609153f16055c1915bc3a701533e821152b2a681486a5e91484b7611459b42e142b10191388caac13324798131b46a412eb3b1b12782fe712678d4e122daf4211f3dd4211e0d47311dd82e8117b22ba115695ed1151cff1114fc46b110ce91410fce3c910d28fab0fba18be0fab44f10f7468890f6deb6b0f579a9a0f47e31f0f1a174f0ec399a1
  | 6, 2 => 0x280399112781be7a276c2b9f273adddf26ed638a2624d5d925e27c72258d01de2526aa6024c7475b2464c937245893ac244bb38d2441b77024364e4f2432791624290a8f242745ec23ea47f22399030b236bd0562352536d2343206e22c89eb322a4cd7a21fb048621f2e76a21e9782b21c8fa1821c84f6221b115572185c9112154b8a82122b65c21158909210b106a20648efa2047815a201fcd341fe52d9a1fd8e6871f4f92761f4c50e61f4680911f05a7e41f00ac3b1ea5f4301e64316f1e5fc4661e1d00611dc9dc391d8639d91d47d7e91d31dfda1d03c64b1cfe2eb61cf5021a1ccd95081cbcb5891ca95fb21c2716701c23b6dc1beaa3901bcd5a0b
  | 6, 3 => 0x36b2070636ac47c0364e12cc35dc930935d594c835c108d43529e07f352983be34e8136c347f6223344bfcdc34466a2b33fd61b33380db7d335738c2332e20063327edf8332149bc32bd16c632a29d573291819232383e66314eb8603134450d311b2a1f311073d43105224f3104135f30fd05583078a74e305e292b2fdde3972f96cdbe2f9653bc2f82048b2f7a5e322f6230d72f0a941d2dbd170c2d3eb5d32d2322e82c38ee112c03450d2bc97b162bc0df482bb660102bb37e432b77c40e2b3dfff32b0fa4d92a7cc9892a3744342a31166429a9837a29893925292b8b8d28e24dd428bdb8a428972106286418f628614e79284cc5112842a89e282476cf
  | 6, 4 => 0x485ad66947f68b9747eb1cb2479809664786584c4772ca1046ee1b7046e737c246d6ded546bc4aaa46a707234674d1e54667e15745c875ab45aa7bd0452f5053450347bb44a01a534427227d430977e842c16d4642a1a3d3427625d24230394f41c64ab041c4ab4e4133f64c41320bce40d6a9b340bca54e3f09e8273ee619da3e99cbcc3e443d333daa8de43d56a5d13d4fbc503d14adeb3c7b56583c6a7ce73c59514f3c4d39303c12e46f3b9e83ab3b96da8f3b6c5d7f3abec5e03ab9d31d3aad0da23a53d5d73a2d419139876c6d38c07e1038a037eb389ea81a38369489381763ee37c6a4e0374a54ed3740679036fcc81b36ed8f6436ba77b336b9d5a7
  | 6, 5 => 0x561c96e2561911775613386e55c64e4e55407eeb552bfd7554d38c0e54b12dbc547ae1aa546b2e895422264c539a22a3536d766c535d33c95340b3765325434452cde99f528d28865263d46e52134b645206d6e25201b5465137fb1a51123c6050dc8f74508bdd654fbdd5b64f525caa4f49d7f84f241f4b4f22167f4f0248f14ea6e4384e7fd70b4e7c265b4e6a4cdc4e5969a64e379fd24e17eb934db0a61d4dac563c4da00e644d4319894d02f54a4cffb7724cbbb07f4c6a6b984c5e83984c4d20704b84e13c4b48c3c34b4342f04b12a3164a87ce954a71feae4a15a25049ec1f7f4981bc044945f6f0493c1eed490fb74148a64fc848966bdc487038b6
  | 6, 6 => 0x69b6e04c6978f1ba696eef206937f9d368fbc098688716866866140a67f9622667ae75b0675e139c6744c493672b5a776716fdc36664dc426662a19865563820654ec8ad65472533652e2052652db0ac64e39674632e511d62d59ac261f828b461e2cc3661c95ca9617c00c56153bb1860e6a5ff5ff6b82e5fe423055fe2a5ae5fd7f12b5fc96c315f73b41b5f6d0b935eef72235eb355295dcd57835dcb166e5d8b56e25cf45d1f5ca6b0945c75f53c5b8d8d4e5b2ba2e05abfc44d5a95eabc5a7b8f9f59c161bb5995557459698a1c587da5635879162457c20341578b7a355723a8945700b7c056ede18956b7e3b056a1bdbc5694e3e7568548075644d5ec
  | 6, 7 => 0x7bee376c7b7193347b3b3f0a7a70a02b7a1933727a07f13d79d76b7b79d2495b79caa8bf7935f76878b6be88788f26b278630086785704f977ebe22c779604b177502a6f774e0f867748fc3b769bcd36766df9bf766649df764e70527613cd7c75f58e7275e308e874e51fc87429820973c75a8673b1aa497355c04f72e2c46572dd62b4720d3fd871ff794271e71f2e71cc4d6771766ddb7123240070d678cc707223bf705e5831703720c27004fa6370043e8b6fa580ac6f7545916f6458fe6efa36a16ea1f4e66e94601f6e76fc656e54a48c6e1aff236dbd2fc26d7a8fac6d06d9676c1eb27d6c1633726b9651dd6b458e286b415eab6b2a94ec6accb261
  | 6, 8 => 0x9128992e91230cdd90fa1d209076c40890701bc2903fbf388fe2deb48f94e7e38f5303ea8f489cb08f321deb8eef22ba8e716d2a8e5747ac8dfcbbb58cee27538cb14f198c572a838c1dac918be8156e8a52b6f48a268a6f89dc4bb889d1e94789089e1b88b874b0883298c0882c862487facd1e87e9c960873d5beb8713d1ab86e2fed2863f5774861d86ea85a6db3d85a3aead8554074c84ecfd80845e145384205a028320f58e8306cada82878e03828400c7823b1f8a820bc46682078d0f81e8a160818aa05680a4be54806516377fe470e87f1bd6067efc6de87e966cfb7df66d007dc120117dbbb1107d9445237cb0dacf7ca4e1f17c2754e07bf6c39c
  | 6, 9 => 0xa708730aa64a87e2a49c6838a497f77ea48f7eb6a4412dfaa40e0f42a3f338fba3aca756a3763b47a308acb6a2f6431da2c9a570a287b63aa27920fea271f2caa236574fa1de930ea12f7dcea11c7047a0fb6606a0b829d89f85c6eb9e5d9df79e3b23f49df8649f9d723c769d3636679d124a789ccd476e9cc94b239c94c96e9c62366f9c4c1a8f9b314e679ac05caf9a966ed89a6f17c89a199a749a16d80199d3dcf999c4132999b774ca982ae96597d3010797b3c00f97ad214497594860970d1fd5962cd1ef9629f7db95d21d429501f99494db8b0594d5f4679460f06293a1b346932258b59310e79492abcced9213e95691b605239177975d91504f86
  | 6, 10 => 0xbeb3fe9dbe5334f4be3106e2be1896c6bdb4eb5dbd832416bd004daebced3366bcd6beb0bc2b8c68bbeb6e88bb403c40bb0b8597baaf883aba928b6dba6d9549ba07be08b9e13abeb99a63b9b849999cb7de3b6bb78dc4d2b78c63f3b702a94ab6f20ebdb69276dcb597f9e9b50bd7d6b4dd346eb451abe2b33020aab2ada8f8b2a33352b22d4662b203f399b201dacfb1cfad87b1731a6eb0a1fda9b053555caf766f1aaf523716aec6cd21ae34af13ae10e474ad6050ffad19b2e6acb80159ac73a5a2abdbe2f0ab372678aaf00ee3aaa3372faa994e2baa6f0f88aa1784efa95b38b7a949daf5a87e866aa83296e8a8275702a7e40428a7d35422a79ac2ed
  | 6, 11 => 0xe4937e8ce35285a2e273fb1ee1dc2723e15c92a2e0879c83decc2fe1dd2cea28dd10a70bdca6dabddca397c5dc1227fadacc9ef3dacc062ada79787cda399015d9feece1d9efc3b0d9acfa01d90d8c57d739be84d6fc699dd6601d07d644cd64d4f2cc9fd4842f46d318de4bd31536ded0dbbd83d006f5bdcf0db022cee886f8cd15becaccecef64cc497c40ca3cffb4ca10b813c9f0322fc9d7f101c99391cac904e207c8ed0a2bc88f9a7ac74147eec6ff085ec5f96b2cc5dd5ba3c4e3abd2c47b8d04c3d3fbbec3ce2bc9c37b187dc36851f7c2a2927cc20f6edcc1dfb477c152ee6ac152194cc1335073c0cb1048c0b66d41bfc40108bf6a463bbf419c37
  | 6, 12 => 0xff71086afefe491afd3b2267fc7fe9c6f8ebb6d2f80066aaf5de211df5cf0c1bf5635164f539aea2f3ca04a5f2d63614f2262aecf1edc54ef1a005d6f169957df0eb7331ef68acccef4a77c6ef146ac0eefcf24deeba289eedc9ce4cecff4418ec605160eabcf29fe9ecb20ee7671bd9e6418228e5878726e5528c92
  | 7, 0 => 0x1e77a11e1dc9f1341cef93e91ca256441aef7a1a1a96c99a1a56377819fcc2d319fc0ec119c3c4d019388c59191f7b8818e69064183f01571834345616bc551f162980ad15c03f3c154ed3251532ac9e151404b312ef5f1012b6ebed1156bc3611461fdd106c723510593b9310054b6d0f6deb6b0f043c690ece8f7d0e6390ea0e1fceb50e0448840d8de0c10d166d570c98e4410c381d0c0b581e760b01611c0a8808e60a68c25a0a5955e409f95ea209729319096500fa08c0e48a08be97ec089dca3f0864dae607df770207ae2942072e1ef6071be4df071acd2e0663814005899afd049fada503fe688a03ec2d7a02f75d390286cb030251870f008db2c6
  | 7, 1 => 0x3675efab3602da8a35d987c135d1b6303404e9953381335232d71fd1328b51b231d0819c3128e71b2fe120332f1524092e3403152e250cc12df3bf012d9a56b62d9262212d7302d52c09735c2bbc988d2b4074582b162ae72afebb992aef2f712acd6dd92aa640a82a7cc989296dda7b28c43d1e28b149e42877821628202a25281add3f2816910227eb9b2827cabac927973430277a8df42729f9dc271becb226cf1de126caa7cb25d9f10e259856b2255ba2ae25127a0a24d9a5c0243d5b3e23ec165723dbbe1a23d7779323a6332323a4f94522df6b7422bab1c7221c0d6421f051c421c84f62219c7f482183f5d721371b081fae5d0e1eec79971eca009c
  | 7, 2 => 0x4d31daf74cfbc03e4cc575d74c6a6b984b8b9d404b12a3164acba7e94aa744e54a7f89044a5acf57495b8056490f66064907283e48f8477648d7389847f3b2f947d96b9847a7fe90477c3de34767159a45777bbf4525055044e7657144c96d1c443bda89440f86f343cf2b5342b7ba52426b2e3741d76c6c415d4915410fb89a40c2ddcb409c9bfc404289e0404258924041148f3fd420fa3fa320353d3819023d0702223cf58f863cda32ff3cb458303c92d91e3c6f166c3c472a813c1a47c13bd046323b93ae313af0607c3abbe1c83aad0da239c1b9e43948c5443913915c39096df838e16bfe38ae23ba385471963829151d36e3287036dafba536a9ade5
  | 7, 3 => 0x6d0e4b2d6cd9091c6bf60b426bef0f7e6b98a1746b7198c66acab88a6ab8538e6ab257cb68e9c38768610f9168606a02680f251b67d3c65767c097de6770211065e4d85765dbd1256581d88e6571744e65375d30653093a764eab073643c87eb627b98586253acf4620c1eff61d2a47460faacbf5f9d06e45f4e82715edf9df25eaa29e15d749f8b5cbb856a5c6e87785b6020b5595cf9a4595b1d24591cb59058944b9457fb5637571661e256ede189565882035644d5ec5563c37b53d1184b53b8989453a078a55379f08f52e78c41528f8685513f3bd55102e79d509dfefe5092476c50134f4b50029c4f4faff9c44e6afedf4e6072fe4dbdca5b4d3b1cc2
  | 7, 4 => 0x8fc489ba8faf7c2f8fa527b18d7ca3838cd0eabb8c70242e8b5148508a1bb5e889bbea518966258388ab92ea887a47d7883298c087e13c9b873fb317873d247485cd0176859762ab8513a8a3850e23d083ba354a834e0f1a83433c638292d31b8235172f818345417ea4b3cd7e8dff197db87d147d1ddc1b7cf32a0b7be7418b7b3c45da7ab5a2107a94032b7a580eac79c72c8c79bb146d79b3b5457993f56e779604b1779173c777797d3877497e09769518277651c54d764e705275dc009675d03b7474aebbb4748476e573a858397363552f7232847a71566a7071113da871052589708a340e6fcbd06c6f1d29456eca57dd6eacaf6b6e54a48c6deaec80
  | 7, 5 => 0xb370cb03b2ada8f8b268a9a6b1ceb15eb1350c7ab0c0593ab005bbf5aef01feaaebfdd96ae966385ae7705a9ada59bb3ad65b22cabb7d211ab84a112ab53b98faa994e2baa289e4ea9f95c37a932b349a8e16e62a8af39e8a8a2fb4ea7ac6714a640fa8fa60416a8a581053ba4bce6bca3d2b77fa34de19fa2a273c7a1a916d99ff94b049fd7b2439dbffb4b9db347c29d7af8419d5b7b099d31cbd49cd2f9dc9c0a83e29bb32a9d9b9506d99b79b9939b6e0d829b1cc89b9a6f17c899f34e6c998e4ca898e89f5098a57c9d97e5fc3c97a7c4e0972acb4a971f01d196c1980395f3af1995893bd8939d484b9311b6569283b92591a193589135768d8fe24850
  | 7, 6 => 0xe3db45dae16fedb2df82609ade3c0a6bddfb0f96dcf7a7eddb5dd8f4da8025b5da191679d9bf5a14d92a798cd82e37ecd6e0c8a0d6868a85d64be818d356026cd2496642d1ca36d1d081c576d06c61eecfd1e069cf784908cf098341cdd138b5cccd50d9cc87f884cc2af1cdcb694165c993775ec97ddc31c8a2913bc6dbdffbc6264fedc5915ca5c3fd4e87c3ce732cc3ce2bc9c3c50e6ac2bd1fafc1cbd593c0260502bfb2c8c5bf616ca0bf01f78bbeed441fbee7f40ebec63edabd706109bbf29d78bbb9366abb4e292cbb2a57f3baed8049bad872bebac4b1ccb89fdd69b883b0bab7f9e14ab775cc7ab6ea9033b6077980b4e4e0e0b45f2914b409a873
  | 7, 7 => 0xff7d4a19fc01034dfbaabc05f9d9807cf99b982bf87960d4f6c75b35f69237f4f5a3a664f2c514f0f2a0faa5f204d68af09660fdefc371f0ef264516ee0d43c6edf4ac5aecab6c29ea25dc96e9b6eb03e7d9e6afe7715cc0e74893f8e6534e82e492cb4ce46a0284
  | 8, 0 => 0xf1edaa76ef9bbcade9b6eb03dd93d4aecee3513bcb772d34c01cbea9a3dda8ef7cdef90f794029356e83e6a36432fa986065cc375c928a114e1732a64213c569390a0409316993822cbc57e619bf0bd016eaceda115708930fe6e5950f6deb6b0c4efb4e0942adc601936157
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0xf0831480a8a80101d15002030008220d084108140000003800411060000000ec130080a8a8010200000007a2a004080000001d0840101c10c1207a2a004090c4008150840101d2041203a408240c0000001e8a6010352041203a408240c0000001e0062901420c1207a608240d4c10481a9820903420c5202a608240d0c4108140000003d3041206
  | 4, 0 => 0xd0d43080c0000003800000038420840a0000001c0000003800000020018220e0000001c0000003c2104205a090840c0000001e1082102c10c1202000000090c4208140040083800401070000000708410814006088180040107a2a184090c42081618429010008010700108206001004080000003800000068620840a0000001c00000038010c105a098840c0030441c0042082000000070000000f08410814006208300084104a098840d0d43080c00000038000000760980404004204161a86102000000070010020e0000001c000000380084103a8182408003104180000003800c11070010820741310818000000200000007
  | 4, 1 => 0xe0000001c004208300000007001002060030440c00608838008010300000006c53108080060881d20c12040000000f084108140000003800c41060000000e003044100000003000801078620840b0c410814002088180000007001002060000001c0000003800c1103000822070132080a8242103000841030000000e0040040c0062083420c12020000000e0040040c0020882000841060000000e0040040c0040081801001040000000c002104180082883000000070000000e0000001c0020881c31082050000000e003004180040083800000030020a20c000000180000003001011060008020e00000008008008180000006
  | 4, 2 => 0x70008020f41310818006088200000004
  | 5, 0 => 0x18820c00210418000000380000007000000070c4208161a8610180084106000000040000000c0000003000c41060010820c0020041c004208300085102001802040000000c0000002000000020000000f041008040000001000000040010820c00000008008608280000000649904040010041c00600810000000100000000000000100020083b20c42020008020f0d43080c00000020010c105000000040000000a0820100800000040021020a0020041c0042082520402010018820d083148080000003800801070000000c002004040000001800000030010820c000000120264101000841060000000f0d430810000000380000005
  | 5, 1 => 0x82080402003104180000003800401010000000d08200804000000380040107a40804020010040a0860901420842030021820a0010041d926410180000007000000020000000c0084082d31052030008020e00000008000000180000007001082080020040400840828000000000000006003104080042083420842030010020f0d43080e1a86101800000070000000ec83108080042081c350c2040018820c0021040c006208300000007a2a184060000001c0000002800000070000000b4843480c000000300000000000000080000001800000030000000780990405043048080000002400c5202868804040031041a1a8610200000007
  | 5, 2 => 0xc00000018000000180000005000000040031041800000038000000700000004004204140020083801081050008020e002104100086082800401010018820c0000000e9086901800401020000000e1232080800000013104020262988404002004040042082410402010000000400310418008608280080107001082060021040e1042102000000048420840a001004040000002000000030020820b0d4308100042083000c41060018820c0020041c0020080d40c9203620804050d4308100082082800000030000000c0000001c0000002c20c52020000000e0031040800000038004010786a184020000000d826010100000000
  | 5, 3 => 0x80204000000028a86101800841040021020a002004040000001000000070000000c0000000c0000003d210d2040000000e0000001c0000002310c0202001802040000001c00000008000000700000006000000061a8610180040102641804040000000c0000001b10402020010020e0010041c0000001000c4106841084060000001400000038008410386a184080000000c00420835110920362180404000000018a6210100000004821824040020041c0042083000000040020820b484348100000000c20c52020000000e0000001e1042102310c02020020820b481008069082902000000070000000cc43008080000001b0040202
  | 5, 4 => 0x14c42480e8886901c25082030000000e004104150820101000c410600080204000000068886902520402010000000a00420414000000232484203a4a184060010041e0864901510c92030000000f05320808000000342084203000000000000001e1082102800000008610840400000014000000080000007000000000020041c0000001000000030000000c0000000c00000005110d2010000000200430414000000000000005809904040010041e888690243108205a888040200000018000000380000007
  | 6, 0 => 0x6004204140007081540c4201001922040000001d0003100c30c8201001902080010040400000020001210300000004000000180003081000c81030000000e0042040e086490100084104001902080000001000640810000000700102204120288040084080000000070001c202003004080003081000000070018820c0000001c0042082000c4102001082080000001000828820000000700180204000384068042100800000020000000c002104100040080800c81040000000600000018004208000000003000000055032080400000030000000200000004003204100000002000121030300440400200404000000200104105
  | 6, 1 => 0x180204000284080009081800801020021020800000001926410100000006090804020000000c0000003430c42010018020400028408000508100000007002182060000001c00000038000000500188202000000000005081028402010000000c0000000c008408253084200002082020e018806082010084840201860804020000001c00000028000a1020000000e0003840c0040083d30842010700c4000000000618641000000000500100203041008040040083c3040201002182060003840c0062081000841030008020e0000000400000030010c1030b100402002104181403101000000000000000e000000140000003800c1102
  | 6, 2 => 0xc0021040e1042102000c01020021020800000018008688180012101a8190402000184080000003800000078210840000000018004208300000007090144000000001d9062101000000060018820c004204100042082000021020900c4000032040e084210000040107000000080000001990421010000000284190402000000182c42100c310420000108208121008080040080800000020000000a000000180020081000061020010020e0000001c2c6410000084100000802040000001d9042100540c8200000142080000001c0005081800000060b208400000000140000002c10c4201071004020000001c00070810000a102
  | 6, 3 => 0x10820c00000019926410100012104000000080002841000620830000a1010001c206000000000000002800000040b190402000000180000003c310820100000006c82108040000002800000070018820c0021041000000018000a1020008020212038800006208300000000001082060000001ea24010080000002000000030821080c0000003001081040010820600000014000000100000005000000060021040e88869018480a2010000000ec4300808000708203806200001082060032040c00000030000000500218206004204100005081000000020000000e003144080000003000000060001c2040021041a186410080080101
  | 6, 4 => 0xe0000001400000018000000464188404003104080000003000c8104a221a4060000000c0064082530842010901c40200000014000000000012101002182060021040c00000020000000486190400004204140000003000c9102000142060000000c0020081000c0102090144000000001800420810000000300182204000000040000002000c01020000000a000284000000002000000030000000c00000018000000280012103001882020000001c0000002800121040000000d082108100000000001081038621040000310418000000300000001000000060003840e084210080040107000000080043440c008408080040102
  | 6, 5 => 0xb190402000000080007082000c4102641084020004840c00620810000a10300188204002104181c20100800c41060000000e0021040000860818380620200000002c93208080060081310802010000000e0000001c000000180084103821004020021040400200810000000400014208003044080062083410c920200192204000000182c641000000000400000006c831080a188410080000007821924040032040c000000200000006001802040000001400000030000000700192206000284080040080800841040000000c003144100000003000000050000000e000184080000003800c01028621040000028408000000200000005
  | 6, 6 => 0x21020b5131080400000038008010186108404120388040042082000000010001c20600320408000000300000002002182020000001c0000003000000000901c401511008040000003544842000000000a000000140042881400c9202000802040000001400000024350c2030901c401081008042c8210000040102091004034443480400420818000000400210208000000180000001000000060b2084000042040e0842100000401070000000a00200404000000080000003861884020003840c0042081410842016410840000430414006208100012103001902080e1008040001081000000030000000a00000014000000380000007
  | 6, 7 => 0x10820c0043440c004008080000004000142080043441000000018000000700000004000000140000002000c41060000000c0021040400090800000000500080204000000140062081000000060000000a0043040c0000003800c81030010020e003104040007081000000060000000e0000001c0000001059042010000000c0000000000840818000e10100000004000484000000001000000030b1884000004840e1884100800000070000000e0000001400840828001210400014200000000100000002000000070000000c0042040000200810590c2000000000e0002840c0062083000000030021020904324808008608200000007
  | 6, 8 => 0x80031041800000028010810300182205503108041c0510100000007000000080000001c00000038000000686a18402000000140086082000000060018a20400038408000000280000005a8108400000000080000003000000030b1904020000001c0000003b20842010b2104030821080d9062100000841030018820400028408004008380108100000802040000001c0001081324c8202001082060004840c00000038000000309014402000000140020081000000030000000e0000000c0005081800000060019020600000018000000380000007000000060003840c00840808480e2000000000e0000000a1a8610180000001
  | 6, 9 => 0x621004020032040a086210043080202a61084020000000000000030000a100002182060043040400000010000000664990404000000080020081000c41020500c401502108000000003540c82010021a2090c200806a04210003806200001902080003840800090818000000082192404004344100000001320c42010021820a0000000a1a8610180000007000802040000001800000028000000400190204000484100007082540c420009080402003104180003081500842010000000f003248080000003d40c42000b2084034843480c00840808008010100190208000000058840100800851020018820400320404008608180000007
  | 6, 10 => 0x64188402002104100000003c34402010000000e0004840000000028000000609190404002004082c86100000000030000000e162108000000003000000040000000e0000001400000038000e102001922040a0188040084080000000058419040012200804000908080000007a810840200000018000508080000003001082020000001c0020081000841000000000a000000181c0510000000005001082040000001e9020100c21042000b2184000042040c0086082000000060000000f08410800000000380000007000000040000000c00070810000000386a18402000000142c8610080000006000000080020041c006208080012101
  | 6, 11 => 0x1082030841080400000038000e101002102080000001c0000002800401020000000c00000018000000153084200000000054843480c0060081540842000000000a001004081403100800000050002420750210804000000380002102001082000000001c00000010010c1030021a208162108040000002800000070000000c0000001a10641008000000000000002000384080000002800000050000000c000284040060081420c82000b2184000e02880400000018000000700212206001004080000003000000060b2184020000000e9086900800000070000000e0043040e108210080000007001082060000000c00070820480e201
  | 6, 12 => 0x1c0000003000000060021020a001004080000001800121000000000e1621080000000008000000764990404162108040086082320c4201a61084020000001c000908000000006001082080010040814031000000e1040000000e000000000000003000c81030000000ec93208082c8610080000007
  | 7, 0 => 0x2082000004840000000000000a1020000000e0000000800400810000e10200000006000284080009080000000060000000e0000000c00000018000a10000024200003204040042080000000020000000e000000100000002000000030000000e0000001c000000100000007000000000000000c00820800000000300190200000000040000003800121030000000c002004080001081000c0102000242060000001400000030000e1040000000e00000008000000180000007000000060000000c000908200012100000000060000001800070820010c10300000004000284000000003000000000000000c00210410002008100084102
  | 7, 1 => 0x1c204000284080000002800000000000000e004304040009080000841040000000600000010000708100000000000000040000001c0000003800000060001c204000484000060081000c81020001c2040001840800000020000000600190200002104000000003000c81020000c204002004080003080000000040000000c0000001c00000030001210000004204003004080000000800c810200000004000000180062080800c4102000242060000001c0042080000c81020000000c00410400000000280000007000000080002840c0000001800000040000000e0000001800420808000000300218206003104000062081000c8100
  | 7, 2 => 0xc0004840c0042080000000060002420000000018000000300000006000142060000000c00090808000a1000000000a00100408000000380012100001902040003840c000000180000007000142000000000c00000030000e1030000000e0000001c00860800000000400014206000000100007080000000030000000c003204100000001000c9102002182060000001c00000030000000600190208000384100000003000000020000000e0000001c0000000000000040000000c0000000800000020000a1000000000e0000001c00000038010c10000000006000284080000001000000060000000c00038400000000200084100
  | 7, 3 => 0x2420000210408000000080080102002082000042040c0000000000c010200014204004304000000003000000070000000e00028408000000280000000000142000000000c000508100040102000000080000001c0000003800000070001c20600000008000000380084100000000000003840c008408000000004002182000003840800000030000000400000006000000080000002000000070000000c000000100020081000841030000000e0000001c0007081000000020000000e00018400000000380006102000242020000001c00620800000000400000008000284040042080000801020021820200000018000000200000003
  | 7, 4 => 0x2000384040000003800000020001c20200100408006408100000007000242000000001c0000003800121030000000e000000140005080000000070000000e0043040000000038000000600192204004204000000002800000060001c2000000001c0000003800841030002420000000008006208100000006000142000000000c000908000000007000000080000001000070810010c1000000000a000000100007080000c41000000000c000000180000003800000030000000c000484040009080000c410200000008000284040062081000000060000000c004304040000003000000000000000400000008000000300000004
  | 7, 5 => 0x80000000c000508000000007000802040000001c00000028000e1010021a2060000001c0084080000000020018820000038400000708100000006000000060000001800000030000e1020000000c000000100000000800061020010020200000018000000380000007000000060004840c000000380080102001922040004840000000018000000400190208000284000000002800000040001c2040000001c0000001800c4102001002040000001c0000003000000020000c204000000100084080800c81020000000200048400000000080104100000000000000000c0084080001081030000000e00420400004208000000006
  | 7, 6 => 0x600000018000708100040101000000080000001c0064081000000030000000e0000001c0005081000401020000000e0000001800050810000e1020000000600324408000908080040102002102000000001c0000003800000060000000c000000180000003800000060021a20600048400000000280000007001082000000001c0007080001081000000000c0042040c0062080800000070000000e0000001c0064081000000030000000e00000018008408000000007000000060000001c000000100012100000000020000001c0084080801041000000000c000384000000001800000030000c20400048400006408100084100
  | 7, 7 => 0x420808000000100024200000384080000003800841000021a2020000001800050810000a102000242020000001c0000000000000070000000e0000001c000000080000002001082000000000c000000100000007000142040004840000050810000a102
  | 8, 0 => 0x8000000100000003000000000000000c00000000000000200000004000000080000000000000020000000000000008000000000000000000000000000000400000000000000000000004000000040000001800000000000000000000000000000180000000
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
  | 2 => 8
  | 3 => 43
  | 4 => 151
  | 5 => 156
  | 6 => 142
  | 7 => 82
  | 8 => 11
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 36
  | 4 => 133
  | 5 => 307
  | 6 => 799
  | 7 => 474
  | 8 => 27
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 8), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 8), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 7), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 6), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 215, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff000000ff000000ff000000ff00, 8)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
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
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 215 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 204 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 215 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 8 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → dat.check 2 i = true := z2_0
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
private theorem z3_36 : ∀ i, 36 ≤ i → i < 43 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 36 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 43 → dat.check 3 i = true := (range_split (range_split z3_0 z3_12) (range_split z3_24 z3_36))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 151 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 151 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60))) (range_split (range_split z4_72 (range_split z4_84 z4_96)) (range_split (range_split z4_108 z4_120) (range_split z4_132 z4_144))))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 156 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144))))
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
private theorem z6_132 : ∀ i, 132 ≤ i → i < 142 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 132 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 142 → dat.check 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 82 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 10 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 82 → dat.check 7 i = true := (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → dat.check 8 i = true := z8_0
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
def goal : Nat := 0xffffff00ea000000c000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893536750770770699685945414569164, 60, 62)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (340282346710948352123733987621397856256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101837__k11_aux

theorem PEqualNP.Outside.V_meta_101837__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346710948352123733987621397856256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346710948352123733987621397856256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101837__k11_aux.upper, PEqualNP.Outside.V_meta_101837__k11_aux.lower⟩
